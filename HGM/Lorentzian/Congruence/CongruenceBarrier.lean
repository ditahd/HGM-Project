import HGM.Lorentzian.Vertical.OrbitBridge

/-!
# Part II, §11.1: Congruence Separating Hyperplanes in Degrees 5 and 7

This module formalizes unconditionally:

- **Lemma 6.1 (`congruence_separator_two_reflections`)**: The 7-condition Congruence Separating-Hyperplane
  Certificate Lemma, proving infinite index in `IntOrthGroup G` via word-length induction on
  `⟨J, X⟩` combined with hyperbolic escape `h = s_v s_w` (`c = 2 M₀ / N > 2`).
- **Proposition 6.2 (`congruence_barrier_A1_1_1_4_B2_12`)**: Unconditional Lorentzian signature, Zariski density, and
  thinness of `(Φ₁³ Φ₄, Φ₂ Φ₁₂)` (`A1.1.1.4_B2.12`) on `⟨-1⟩ ⊕ A₂ ⊕ A₂` with singleton mod-4 orbit `|O| = 1`.
- **Proposition 6.3 (`congruence_barrier_A1_1_1_3_B2_12`)**: Unconditional Lorentzian signature, Zariski density, and
  thinness of `(Φ₁³ Φ₃, Φ₂ Φ₁₂)` (`A1.1.1.3_B2.12`) on `ℤ ⊕ D₄*` with 12-class mod-`(4,8⁴)` orbit (`24` signed).
- **Proposition 6.4 (`congruence_barrier_M2_3_5`)**: Unconditional Lorentzian signature, Zariski density, and
  thinness of `M₂(3, 5) = (Φ₁³ Φ₃, Φ₂ Φ₈)` (`A1.1.1.3_B2.8`) on the Hurwitz lattice `ℤ ⊕ ℋ` via Lemma 6.1
  with 12-class mod-4 orbit (`24` signed).
- **Proposition 6.5 (`congruence_barrier_A1_18_B2_3_12`)**: Unconditional Lorentzian signature, Zariski density, and
  thinness of `(Φ₁ Φ₁₈, Φ₂ Φ₃ Φ₁₂)` (`A1.18_B2.3.12`) on `U ⊕ A₁ ⊕ A₂ ⊕ A₂` with singleton mod-2 radical orbit
  `|O| = 1` (`432 > 288`, zero enumeration).
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.OrbitBridge
open scoped BigOperators

namespace HGM.Lorentzian.CongruenceBarrier

private theorem matBilin_cast {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    matBilin ℚ G (castVec ℚ u) (castVec ℚ v) = (matBilin ℤ G u v : ℚ) := by
  simp only [matBilin, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, castVec,
    Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_id]

private theorem cyclotomic_4_real : Polynomial.cyclotomic 4 ℝ = X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h]; ring

private theorem cyclotomic_8_real : Polynomial.cyclotomic 8 ℝ = X ^ 4 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (n := 2) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h]; ring

private theorem cyclotomic_9_real : Polynomial.cyclotomic 9 ℝ = X ^ 6 + X ^ 3 + 1 := by
  have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (n := 1) Nat.prime_three
  norm_num [Finset.sum_range_succ] at h
  rw [h]; ring

private theorem eq_one_of_intMatMul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j : Fin n, intMatMul A B i j = if i = j then 1 else 0) : A * B = 1 := by
  ext i j; rw [← intMatMul_eq_mul, h i j, Matrix.one_apply]

private theorem isom_of_intMatMul {n : ℕ} {G M : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j : Fin n, intMatMul (intMatMul M.transpose G) M i j = G i j) :
    M.transpose * G * M = G := by
  ext i j; rw [← intMatMul_eq_mul, ← intMatMul_eq_mul, h i j]

private theorem refl_eq_of_int {n : ℕ} {G M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ}
    (hG : G.transpose = G) {m : ℤ} (hm : (m : ℚ) ≠ 0)
    (h : ∀ i j : Fin n, m * M i j = m * (if i = j then 1 else 0) + 2 * v i * (G.mulVec v j)) :
    ∀ x : Fin n → ℚ,
      (M.map (Int.castRingHom ℚ)).mulVec x =
        x + ((2 * matBilin ℚ G (castVec ℚ v) x / (m : ℚ)) • castVec ℚ v) := by
  intro x
  ext i
  have hrow : ∀ j : Fin n,
      (M i j : ℚ) =
        (if i = j then (1 : ℚ) else 0) + 2 * (v i : ℚ) * ((G.mulVec v j : ℤ) : ℚ) / (m : ℚ) := by
    intro j
    have hij := congrArg (Int.cast : ℤ → ℚ) (h i j)
    push_cast at hij
    have hsplit : (m : ℚ) * (M i j : ℚ) =
        (m : ℚ) * ((if i = j then (1 : ℚ) else 0) +
          2 * (v i : ℚ) * ((G.mulVec v j : ℤ) : ℚ) / (m : ℚ)) := by
      rw [mul_add, mul_div_cancel₀ _ hm]
      by_cases h' : i = j
      · simp only [if_pos h'] at hij ⊢; linarith
      · simp only [if_neg h'] at hij ⊢; linarith
    exact mul_left_cancel₀ hm hsplit
  have hbil : matBilin ℚ G (castVec ℚ v) x = ∑ j : Fin n, ((G.mulVec v j : ℤ) : ℚ) * x j := by
    simp only [matBilin, Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Matrix.map_apply,
      castVec, Int.coe_castRingHom]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    have hsym : G b a = G a b := by
      have := congrArg (fun N : Matrix (Fin n) (Fin n) ℤ => N a b) hG
      exact this
    rw [hsym]; push_cast; ring
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, castVec, hbil]
  calc ∑ j : Fin n, (M i j : ℚ) * x j
      = ∑ j : Fin n, ((if i = j then (1 : ℚ) else 0) * x j +
          (2 * (v i : ℚ) / (m : ℚ)) * (((G.mulVec v j : ℤ) : ℚ) * x j)) := by
        apply Finset.sum_congr rfl; intro j _; rw [hrow j]; ring
    _ = (∑ j : Fin n, (if i = j then (1 : ℚ) else 0) * x j) +
          (2 * (v i : ℚ) / (m : ℚ)) * (∑ j : Fin n, ((G.mulVec v j : ℤ) : ℚ) * x j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = x i + 2 * (∑ j : Fin n, ((G.mulVec v j : ℤ) : ℚ) * x j) / (m : ℚ) * (v i : ℚ) := by
        have hdelta : (∑ j : Fin n, (if i = j then (1 : ℚ) else 0) * x j) = x i := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hdelta]; ring

private theorem zmod2_mulVec_of_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (hM : ∀ i : Fin n, (M.mulVec v i : ZMod 2) = (v i : ZMod 2))
    (r : Fin n → ℤ) (hr : ∀ i : Fin n, (r i : ZMod 2) = (v i : ZMod 2)) :
    (fun i => (M.mulVec r i : ZMod 2)) = (fun i => (v i : ZMod 2)) := by
  ext i
  rw [← hM i]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hr]

private theorem cyclotomic_12_real : Polynomial.cyclotomic 12 ℝ = X ^ 4 - X ^ 2 + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 12 by decide) ℝ
  have hdiv : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three,
    cyclotomic_4_real, Polynomial.cyclotomic_six] at hprod
  have hne : (X - 1 : ℝ[X]) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) * (X ^ 2 - X + 1)))) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 2) h0; norm_num at this
  apply mul_left_cancel₀ hne
  calc (X - 1 : ℝ[X]) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) * (X ^ 2 - X + 1)))) *
        Polynomial.cyclotomic 12 ℝ
      = (X - 1) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) * ((X ^ 2 - X + 1) *
          Polynomial.cyclotomic 12 ℝ)))) := by ring
    _ = X ^ 12 - 1 := hprod
    _ = _ := by ring

private theorem cyclotomic_18_real : Polynomial.cyclotomic 18 ℝ = X ^ 6 - X ^ 3 + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 18 by decide) ℝ
  have hdiv : Nat.divisors 18 = {1, 2, 3, 6, 9, 18} := by decide
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three,
    Polynomial.cyclotomic_six, cyclotomic_9_real] at hprod
  have hne : (X - 1 : ℝ[X]) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 - X + 1) * (X ^ 6 + X ^ 3 + 1)))) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 2) h0; norm_num at this
  apply mul_left_cancel₀ hne
  calc (X - 1 : ℝ[X]) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 - X + 1) * (X ^ 6 + X ^ 3 + 1)))) *
        Polynomial.cyclotomic 18 ℝ
      = (X - 1) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 - X + 1) * ((X ^ 6 + X ^ 3 + 1) *
          Polynomial.cyclotomic 18 ℝ)))) := by ring
    _ = X ^ 18 - 1 := hprod
    _ = _ := by ring

/-! ### 1. Lemma 6.1: Congruence Separating-Hyperplane Certificate Lemma -/

/-- Helper: applying a matrix `IntOrthGroup G` element to an integer vector `castVec ℚ r` matches
integer matrix-vector multiplication `M.mulVec r`. -/
private theorem matToIntOrth_castVec {n : ℕ} {G M : Matrix (Fin n) (Fin n) ℤ}
    {g : IntOrthGroup G}
    (hg : ∀ x : Fin n → ℚ, g.val x = (M.map (Int.castRingHom ℚ)).mulVec x)
    (r : Fin n → ℤ) :
    g.val (castVec ℚ r) = castVec ℚ (M.mulVec r) := by
  rw [hg (castVec ℚ r)]
  ext i
  simp [castVec, Matrix.mulVec, dotProduct]

/-- Helper: reflection in a vector `u` with `Q(u, u) = -N` (`N > 0`) acts by
`s_u(x) = x + (2 Q(u, x) / N) u`. -/
private theorem refl_bilin_self {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (u : Fin n → ℚ) (N : ℚ) (hN : N ≠ 0) (huu : matBilin ℚ G u u = -N) (x : Fin n → ℚ) :
    matBilin ℚ G (x + ((2 * matBilin ℚ G u x / N) • u)) u = -matBilin ℚ G x u := by
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huu,
    (matBilin_isSymm ℚ hG).eq u x]
  field_simp [hN]
  ring

private theorem refl_bilin_other {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (u v : Fin n → ℚ) (N M₀ : ℚ) (huv : matBilin ℚ G u v = M₀) (x : Fin n → ℚ) :
    matBilin ℚ G (x + ((2 * matBilin ℚ G u x / N) • u)) v =
      matBilin ℚ G x v + (2 * M₀ / N) * matBilin ℚ G x u := by
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huv,
    (matBilin_isSymm ℚ hG).eq u x]
  ring

/-- **Lemma 6.1 (Congruence Separating-Hyperplane Certificate Lemma, hyperbolic escape)**:
Working in signature `(1, n-1)` (`Q = matBilin ℚ G`, so `B = -Q`), if `X, J ∈ IntOrthGroup G`
preserve `L_root ⊆ ℤⁿ`, `X p = p`, `J² = I`, `Q(v, v) = Q(w, w) = -N < 0`, `Q(p, v) > 0`,
`Q(p, w) > 0`, `Q(v, w) = M₀ > N`, a quotient map `π : ℤⁿ → Q_fin` has a `Γ`-invariant subset `O`
containing `π(v)` disjoint from the crossing set
`S_cross = {r ∈ L_root : Q(r, r) = -N, Q(p, r) > 0, Q(Jp, r) ≤ 0}`, and `s_v, s_w ∈ IntOrthGroup G`,
then `⟨J, X⟩` has infinite index in `IntOrthGroup G`. -/
theorem congruence_separator_two_reflections {n : ℕ} {Q_fin : Type*}
    (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (X_mat Xinv_mat J_mat : Matrix (Fin n) (Fin n) ℤ)
    (X J : IntOrthGroup G)
    (hX : ∀ x, X.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hXinv : ∀ x, X⁻¹.val x = (Xinv_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ : ∀ x, J.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ2 : J * J = 1)
    (L_root : Set (Fin n → ℤ))
    (hL_X : ∀ r ∈ L_root, X_mat.mulVec r ∈ L_root)
    (hL_Xinv : ∀ r ∈ L_root, Xinv_mat.mulVec r ∈ L_root)
    (hL_J : ∀ r ∈ L_root, J_mat.mulVec r ∈ L_root)
    (p v w : Fin n → ℤ) (hvL : v ∈ L_root)
    (N M₀ : ℤ) (hN : 0 < N) (hM₀ : N < M₀)
    (hXp : X_mat.mulVec p = p)
    (hvv : matBilin ℤ G v v = -N)
    (hww : matBilin ℤ G w w = -N)
    (hpv : 0 < matBilin ℤ G p v)
    (hpw : 0 < matBilin ℤ G p w)
    (hvw : matBilin ℤ G v w = M₀)
    (π : (Fin n → ℤ) → Q_fin) (O : Set Q_fin)
    (hvO : π v ∈ O)
    (hO_X : ∀ r ∈ L_root, π r ∈ O → π (X_mat.mulVec r) ∈ O)
    (hO_Xinv : ∀ r ∈ L_root, π r ∈ O → π (Xinv_mat.mulVec r) ∈ O)
    (hO_J : ∀ r ∈ L_root, π r ∈ O → π (J_mat.mulVec r) ∈ O)
    (hcross : ∀ r ∈ L_root, matBilin ℤ G r r = -N → 0 < matBilin ℤ G p r →
      matBilin ℤ G (J_mat.mulVec p) r ≤ 0 → π r ∉ O)
    (s_v s_w : IntOrthGroup G)
    (hsv : ∀ x, s_v.val x = x + ((2 * matBilin ℚ G (castVec ℚ v) x / (N : ℚ)) • castVec ℚ v))
    (hsw : ∀ x, s_w.val x = x + ((2 * matBilin ℚ G (castVec ℚ w) x / (N : ℚ)) • castVec ℚ w)) :
    (Subgroup.closure ({J, X} : Set (IntOrthGroup G))).index = 0 := by
  let Γ : Subgroup (IntOrthGroup G) := Subgroup.closure ({J, X} : Set (IntOrthGroup G))
  have hJ_inv : J⁻¹ = J := inv_eq_of_mul_eq_one_left hJ2
  have hX_p_Q : X.val (castVec ℚ p) = castVec ℚ p := by
    rw [matToIntOrth_castVec hX p, hXp]
  have hXinv_p_Q : X⁻¹.val (castVec ℚ p) = castVec ℚ p := by
    have h1 : X.val (X⁻¹.val (castVec ℚ p)) = X.val (castVec ℚ p) := by
      rw [hX_p_Q]; change (X * X⁻¹).val (castVec ℚ p) = castVec ℚ p; rw [mul_inv_cancel]; rfl
    exact X.val.injective h1
  -- Step 1: Word-length induction showing every `g ∈ Γ` preserves `L_root`, `O`, and `Q(p, ·) > 0`
  -- on `(-N)`-roots in `L_root ∩ π⁻¹(O)` (both `g` and `g⁻¹`).
  let InvPred (g : IntOrthGroup G) : Prop :=
    ∀ r ∈ L_root, matBilin ℤ G r r = -N → π r ∈ O → 0 < matBilin ℤ G p r →
      (∃ r' ∈ L_root, g.val (castVec ℚ r) = castVec ℚ r' ∧
        matBilin ℤ G r' r' = -N ∧ π r' ∈ O ∧ 0 < matBilin ℤ G p r') ∧
      (∃ r'' ∈ L_root, g⁻¹.val (castVec ℚ r) = castVec ℚ r'' ∧
        matBilin ℤ G r'' r'' = -N ∧ π r'' ∈ O ∧ 0 < matBilin ℤ G p r'')
  have hStepJ : InvPred J := by
    intro r hrL hrr hrO hpr
    have hJr_norm : matBilin ℤ G (J_mat.mulVec r) (J_mat.mulVec r) = -N := by
      apply Int.cast_injective (α := ℚ)
      rw [← matBilin_cast, ← matToIntOrth_castVec hJ r, J.property.1,
        matBilin_cast, hrr]
    have hJr_pos : 0 < matBilin ℤ G p (J_mat.mulVec r) := by
      by_contra hle
      push_neg at hle
      have heq : matBilin ℤ G (J_mat.mulVec p) r = matBilin ℤ G p (J_mat.mulVec r) := by
        apply Int.cast_injective (α := ℚ)
        rw [← matBilin_cast, ← matBilin_cast,
          ← matToIntOrth_castVec hJ p, ← matToIntOrth_castVec hJ r]
        have hJ_self : matBilin ℚ G (J.val (castVec ℚ p)) (castVec ℚ r) =
            matBilin ℚ G (castVec ℚ p) (J.val (castVec ℚ r)) := by
          have h1 := J.property.1 (castVec ℚ p) (J.val (castVec ℚ r))
          have hJJ : J.val (J.val (castVec ℚ r)) = castVec ℚ r := by
            change (J * J).val (castVec ℚ r) = castVec ℚ r; rw [hJ2]; rfl
          rw [hJJ] at h1; exact h1
        exact hJ_self
      rw [← heq] at hle
      exact hcross r hrL hrr hpr hle hrO
    have hw : ∃ r' ∈ L_root, J.val (castVec ℚ r) = castVec ℚ r' ∧
        matBilin ℤ G r' r' = -N ∧ π r' ∈ O ∧ 0 < matBilin ℤ G p r' :=
      ⟨J_mat.mulVec r, hL_J r hrL, matToIntOrth_castVec hJ r, hJr_norm, hO_J r hrL hrO, hJr_pos⟩
    exact ⟨hw, hJ_inv ▸ hw⟩
  have hStepX : InvPred X := by
    intro r hrL hrr hrO hpr
    have hXr_norm : matBilin ℤ G (X_mat.mulVec r) (X_mat.mulVec r) = -N := by
      apply Int.cast_injective (α := ℚ)
      rw [← matBilin_cast, ← matToIntOrth_castVec hX r, X.property.1,
        matBilin_cast, hrr]
    have hXr_pos : 0 < matBilin ℤ G p (X_mat.mulVec r) := by
      have heq : matBilin ℤ G p (X_mat.mulVec r) = matBilin ℤ G p r := by
        apply Int.cast_injective (α := ℚ)
        rw [← matBilin_cast, ← matBilin_cast, ← matToIntOrth_castVec hX r]
        conv_lhs => rw [← hX_p_Q]
        exact X.property.1 (castVec ℚ p) (castVec ℚ r)
      omega
    have hXinvr_norm : matBilin ℤ G (Xinv_mat.mulVec r) (Xinv_mat.mulVec r) = -N := by
      apply Int.cast_injective (α := ℚ)
      rw [← matBilin_cast, ← matToIntOrth_castVec hXinv r, X⁻¹.property.1,
        matBilin_cast, hrr]
    have hXinvr_pos : 0 < matBilin ℤ G p (Xinv_mat.mulVec r) := by
      have heq : matBilin ℤ G p (Xinv_mat.mulVec r) = matBilin ℤ G p r := by
        apply Int.cast_injective (α := ℚ)
        rw [← matBilin_cast, ← matBilin_cast, ← matToIntOrth_castVec hXinv r]
        conv_lhs => rw [← hXinv_p_Q]
        exact X⁻¹.property.1 (castVec ℚ p) (castVec ℚ r)
      omega
    exact ⟨⟨X_mat.mulVec r, hL_X r hrL, matToIntOrth_castVec hX r, hXr_norm, hO_X r hrL hrO, hXr_pos⟩,
      ⟨Xinv_mat.mulVec r, hL_Xinv r hrL, matToIntOrth_castVec hXinv r, hXinvr_norm,
        hO_Xinv r hrL hrO, hXinvr_pos⟩⟩
  have hInvAll : ∀ g ∈ Γ, InvPred g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hStepJ
      · rcases Set.mem_singleton_iff.mp hx with rfl; exact hStepX
    | one =>
      intro r hrL hrr hrO hpr
      exact ⟨⟨r, hrL, rfl, hrr, hrO, hpr⟩, ⟨r, hrL, rfl, hrr, hrO, hpr⟩⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      intro r hrL hrr hrO hpr
      constructor
      · obtain ⟨r₂, hr₂L, h2eq, h2n, h2O, h2p⟩ := (ih₂ r hrL hrr hrO hpr).1
        obtain ⟨r₁, hr₁L, h1eq, h1n, h1O, h1p⟩ := (ih₁ r₂ hr₂L h2n h2O h2p).1
        refine ⟨r₁, hr₁L, ?_, h1n, h1O, h1p⟩
        change g₁.val (g₂.val (castVec ℚ r)) = castVec ℚ r₁
        rw [h2eq, h1eq]
      · obtain ⟨r₁, hr₁L, h1eq, h1n, h1O, h1p⟩ := (ih₁ r hrL hrr hrO hpr).2
        obtain ⟨r₂, hr₂L, h2eq, h2n, h2O, h2p⟩ := (ih₂ r₁ hr₁L h1n h1O h1p).2
        refine ⟨r₂, hr₂L, ?_, h2n, h2O, h2p⟩
        rw [_root_.mul_inv_rev]
        change g₂⁻¹.val (g₁⁻¹.val (castVec ℚ r)) = castVec ℚ r₂
        rw [h1eq, h2eq]
    | inv g _ ih =>
      intro r hrL hrr hrO hpr
      have h := ih r hrL hrr hrO hpr
      exact ⟨h.2, by simpa only [inv_inv] using h.1⟩
  have hΓ_pos : ∀ g ∈ Γ, 0 < matBilin ℚ G (g.val (castVec ℚ p)) (castVec ℚ v) := by
    intro g hg
    obtain ⟨r'', _, hreq, _, _, hpos⟩ := (hInvAll g hg v hvL hvv hvO hpv).2
    have hpair : matBilin ℚ G (g.val (castVec ℚ p)) (castVec ℚ v) =
        matBilin ℚ G (castVec ℚ p) (castVec ℚ r'') := by
      rw [← hreq]
      have h1 := g⁻¹.property.1 (g.val (castVec ℚ p)) (castVec ℚ v)
      have h2 : g⁻¹.val (g.val (castVec ℚ p)) = castVec ℚ p := by
        change (g⁻¹ * g).val (castVec ℚ p) = castVec ℚ p; rw [inv_mul_cancel]; rfl
      rw [h2] at h1; exact h1.symm
    rw [hpair, matBilin_cast]
    exact_mod_cast hpos
  -- Step 2: Hyperbolic escape `h = s_v * s_w` with `c = 2 M₀ / N > 2`.
  let h : IntOrthGroup G := s_v * s_w
  let c : ℚ := 2 * (M₀ : ℚ) / (N : ℚ)
  have hNQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hM₀Q : (N : ℚ) < (M₀ : ℚ) := by exact_mod_cast hM₀
  have hc2 : 2 < c := by
    dsimp only [c]; rw [lt_div_iff₀ hNQ]; linarith
  let a : ℕ → ℚ := fun k => -matBilin ℚ G ((h ^ k).val (castVec ℚ p)) (castVec ℚ v)
  let b : ℕ → ℚ := fun k => matBilin ℚ G ((h ^ k).val (castVec ℚ p)) (castVec ℚ w)
  have hvvQ : matBilin ℚ G (castVec ℚ v) (castVec ℚ v) = -(N : ℚ) := by
    rw [matBilin_cast, hvv]; simp
  have hwwQ : matBilin ℚ G (castVec ℚ w) (castVec ℚ w) = -(N : ℚ) := by
    rw [matBilin_cast, hww]; simp
  have hvwQ : matBilin ℚ G (castVec ℚ v) (castVec ℚ w) = (M₀ : ℚ) := by
    rw [matBilin_cast, hvw]
  have hwvQ : matBilin ℚ G (castVec ℚ w) (castVec ℚ v) = (M₀ : ℚ) := by
    rw [(matBilin_isSymm ℚ hG).eq, hvwQ]
  have ha_rec : ∀ k, a (k + 1) = -a k + c * b k := by
    intro k
    dsimp only [a, b, c]
    have hstep : (h ^ (k + 1)).val (castVec ℚ p) = s_v.val (s_w.val ((h ^ k).val (castVec ℚ p))) := by
      rw [pow_succ']; rfl
    rw [hstep, hsv, refl_bilin_self hG (castVec ℚ v) (N : ℚ) hNQ.ne' hvvQ,
      hsw, refl_bilin_other hG (castVec ℚ w) (castVec ℚ v) (N : ℚ) (M₀ : ℚ) hwvQ]
    ring
  have hb_rec : ∀ k, b (k + 1) = -b k + c * a (k + 1) := by
    intro k
    rw [ha_rec k]
    dsimp only [a, b, c]
    have hstep : (h ^ (k + 1)).val (castVec ℚ p) = s_v.val (s_w.val ((h ^ k).val (castVec ℚ p))) := by
      rw [pow_succ']; rfl
    rw [hstep, hsv, refl_bilin_other hG (castVec ℚ v) (castVec ℚ w) (N : ℚ) (M₀ : ℚ) hvwQ,
      hsw, refl_bilin_self hG (castVec ℚ w) (N : ℚ) hNQ.ne' hwwQ,
      refl_bilin_other hG (castVec ℚ w) (castVec ℚ v) (N : ℚ) (M₀ : ℚ) hwvQ]
    ring
  have ha0 : a 0 < 0 := by
    dsimp only [a]; rw [pow_zero]; change -matBilin ℚ G (castVec ℚ p) (castVec ℚ v) < 0
    rw [matBilin_cast]; have : (0 : ℚ) < (matBilin ℤ G p v : ℚ) := by exact_mod_cast hpv
    linarith
  have hb0 : 0 < b 0 := by
    dsimp only [b]; rw [pow_zero]; change 0 < matBilin ℚ G (castVec ℚ p) (castVec ℚ w)
    rw [matBilin_cast]; exact_mod_cast hpw
  have hgrow : ∀ k : ℕ, 1 ≤ k → 0 < a k ∧ a k < b k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · have h1 := ha_rec 0; have h2 := hb_rec 0
        have ha1_gt : b 0 < a 1 := by nlinarith
        exact ⟨by linarith, by nlinarith⟩
      · obtain ⟨hak, hlt⟩ := ih hkpos
        have h1 := ha_rec k; have h2 := hb_rec k
        have ha1_gt : b k < a (k + 1) := by nlinarith
        exact ⟨by linarith, by nlinarith⟩
  -- Step 3: Conclude `h^k ∉ Γ` for all `k ≥ 1`, hence `Γ.index = 0`.
  apply index_eq_zero_of_tail_escape Γ h 1 le_rfl
  intro k hk hmem
  have hpos := hΓ_pos (h ^ k) hmem
  have hak := (hgrow k hk).1
  dsimp only [a] at hak
  linarith

/-! ### 2. Proposition 6.5: `A1.18_B2.3.12` (`f = Φ₁ Φ₁₈`, `g = Φ₂ Φ₃ Φ₁₂`) -/

section PropA1_18_B2_3_12

private def g28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![ 0, -1,  0,  0,  0,  0,  0],
     ![-1,  0,  0,  0,  0,  0,  0],
     ![ 0,  0, -2,  0,  0,  0,  0],
     ![ 0,  0,  0, -2,  1,  0,  0],
     ![ 0,  0,  0,  1, -2,  0,  0],
     ![ 0,  0,  0,  0,  0, -2,  1],
     ![ 0,  0,  0,  0,  0,  1, -2] ]

private def g28_inv : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![  0, -18,  0,   0,   0,   0,   0],
     ![-18,   0,  0,   0,   0,   0,   0],
     ![  0,   0, -9,   0,   0,   0,   0],
     ![  0,   0,  0, -12,  -6,   0,   0],
     ![  0,   0,  0,  -6, -12,   0,   0],
     ![  0,   0,  0,   0,   0, -12,  -6],
     ![  0,   0,  0,   0,   0,  -6, -12] ]

private def X28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![ 3, -3,  2,  1,  4,  1,  1],
     ![-2,  3, -2, -2, -2, -1, -1],
     ![-1,  1, -1, -1, -1,  0,  0],
     ![-1,  1,  0, -1, -1,  0, -1],
     ![-1,  1,  0, -1, -1, -1,  0],
     ![ 0,  1,  0,  0, -1,  0,  0],
     ![-2,  3, -2, -1, -3, -1, -1] ]

private def X28_inv : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![ 3, -3,  2,  1,  1, -1,  5],
     ![-2,  3, -2, -1, -1,  2, -4],
     ![-1,  1, -1,  0,  0,  1, -2],
     ![-2,  2, -2, -1, -1,  1, -3],
     ![-2,  3, -2, -1, -1,  1, -4],
     ![-1,  1,  0,  0, -1,  1, -2],
     ![-1,  1,  0, -1,  0,  1, -2] ]

private def J28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![ 3, -4,  4,  2,  2,  2,  2],
     ![-4,  3, -4, -2, -2, -2, -2],
     ![-2,  2, -3, -1, -1, -1, -1],
     ![-2,  2, -2, -2, -1, -1, -1],
     ![-2,  2, -2, -1, -2, -1, -1],
     ![-2,  2, -2, -1, -1, -2, -1],
     ![-2,  2, -2, -1, -1, -1, -2] ]

private def sv28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![1, 0,  0, 0, 0, 0, 0],
     ![0, 1,  0, 0, 0, 0, 0],
     ![0, 0, -1, 0, 0, 0, 0],
     ![0, 0,  0, 1, 0, 0, 0],
     ![0, 0,  0, 0, 1, 0, 0],
     ![0, 0,  0, 0, 0, 1, 0],
     ![0, 0,  0, 0, 0, 0, 1] ]

private def sw28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![ 4, -1,   4, 0, 0, 0, 0],
     ![-9,  4, -12, 0, 0, 0, 0],
     ![-6,  2,  -7, 0, 0, 0, 0],
     ![ 0,  0,   0, 1, 0, 0, 0],
     ![ 0,  0,   0, 0, 1, 0, 0],
     ![ 0,  0,   0, 0, 0, 1, 0],
     ![ 0,  0,   0, 0, 0, 0, 1] ]

private def B28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![ 0,  0, -1,  0,  0, -1,  1],
     ![ 1, -1,  3, -1,  1,  1,  0],
     ![ 1, -1,  0,  2,  1,  0,  1],
     ![-2,  2, -3, -2, -1,  0, -2],
     ![ 1,  0,  2,  1, -1, -1,  1],
     ![ 1, -2,  1,  0,  2,  2,  1],
     ![-1,  1, -1,  0, -1, -1, -1] ]

private def p28 : Fin 7 → ℤ := ![6, -6, -3, -2, -4, -2, -4]
private def v28 : Fin 7 → ℤ := ![0, 0, 1, 0, 0, 0, 0]
private def w28 : Fin 7 → ℤ := ![1, -3, -2, 0, 0, 0, 0]
private def delta28 : Fin 8 → ℤ := ![1, -2, 1, 1, -1, -1, 2, -1]
private def negF28 : Fin 8 → ℤ := ![1, 1, 0, 1, 1, 0, 1, 1]
private def q28 : Fin 7 → ℤ := ![2, 3, 5, 7, 8, 8, 8]

/-- Canonical triple for `A1.18_B2.3.12` (`f = Φ₁ Φ₁₈`, `g = Φ₂ Φ₃ Φ₁₂`, `d = 7`). -/
def triple_A1_18_B2_3_12 : HGM.Triple :=
  mkCycTriple [18] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem g28_symm : g28.transpose = g28 := by decide

private theorem crossing_A1_18_B2_3_12 (r : Fin 7 → ℤ)
    (hrr : matBilin ℤ g28 r r = -2)
    (hpr : 0 < matBilin ℤ g28 p28 r)
    (hJpr : matBilin ℤ g28 (J28.mulVec p28) r ≤ 0)
    (hmod : ∀ i : Fin 7, (r i : ZMod 2) = (v28 i : ZMod 2)) : False := by
  have hpar : ∀ i : Fin 7, r i % 2 = if i = 2 then 1 else 0 := by
    intro i
    have hi := hmod i
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r i) (v28 i) 2).mp hi
    fin_cases i <;> (simp [v28] at hk ⊢; omega)
  let r0 := r 0; let r1 := r 1; let r2 := r 2; let r3 := r 3
  let r4 := r 4; let r5 := r 5; let r6 := r 6
  have ha_eq : matBilin ℤ g28 p28 r = 6 * r0 - 6 * r1 + 6 * r2 + 6 * r4 + 6 * r6 := by
    simp [matBilin, Matrix.toBilin'_apply', g28, p28, dotProduct, Matrix.mulVec,
      Fin.sum_univ_succ, r0, r1, r2, r4, r6]; ring
  have hb_eq : -matBilin ℤ g28 (J28.mulVec p28) r =
      -6 * r0 + 6 * r1 - 6 * r2 - 6 * r3 - 6 * r5 := by
    simp [matBilin, Matrix.toBilin'_apply', g28, J28, p28, dotProduct, Matrix.mulVec,
      Fin.sum_univ_succ, r0, r1, r2, r3, r5]; ring
  have hrr_eq : -matBilin ℤ g28 r r =
      2 * r0 * r1 + 2 * r2 ^ 2 + 2 * r3 ^ 2 - 2 * r3 * r4 + 2 * r4 ^ 2 +
        2 * r5 ^ 2 - 2 * r5 * r6 + 2 * r6 ^ 2 := by
    simp [matBilin, Matrix.toBilin'_apply', g28, dotProduct, Matrix.mulVec,
      Fin.sum_univ_succ, r0, r1, r2, r3, r4, r5, r6]; ring
  have ha_ge : 6 ≤ matBilin ℤ g28 p28 r := by
    have h0 := hpar 0; have h1 := hpar 1; have h2 := hpar 2
    have h4 := hpar 4; have h6 := hpar 6
    simp at h0 h1 h2 h4 h6; omega
  have hb_ge : 6 ≤ -matBilin ℤ g28 (J28.mulVec p28) r := by
    have h0 := hpar 0; have h1 := hpar 1; have h2 := hpar 2
    have h3 := hpar 3; have h5 := hpar 5
    simp at h0 h1 h2 h3 h5; omega
  set ar := matBilin ℤ g28 p28 r
  set br := -matBilin ℤ g28 (J28.mulVec p28) r
  have hsos : 144 * (-matBilin ℤ g28 r r) - (ar ^ 2 + 10 * ar * br + br ^ 2) =
      12 * (6 * (2 * r0 - r1 + 2 * r2 + r3 + r4 + r5 + r6) ^ 2 +
            2 * (3 * r1 - 2 * r2 - r3 - r4 - r5 - r6) ^ 2 +
            (4 * r2 - r3 - r4 - r5 - r6) ^ 2 +
            3 * (2 * r3 - r4 - 2 * r5 + r6) ^ 2 +
            9 * (r4 - r6) ^ 2) := by
    rw [hrr_eq, ha_eq, hb_eq]; ring
  have hge432 : 432 ≤ ar ^ 2 + 10 * ar * br + br ^ 2 := by nlinarith only [ha_ge, hb_ge]
  have hle288 : ar ^ 2 + 10 * ar * br + br ^ 2 ≤ 288 := by
    have hrr2 : -matBilin ℤ g28 r r = 2 := by omega
    rw [hrr2] at hsos
    nlinarith only [hsos, sq_nonneg (2 * r0 - r1 + 2 * r2 + r3 + r4 + r5 + r6),
      sq_nonneg (3 * r1 - 2 * r2 - r3 - r4 - r5 - r6),
      sq_nonneg (4 * r2 - r3 - r4 - r5 - r6),
      sq_nonneg (2 * r3 - r4 - 2 * r5 + r6),
      sq_nonneg (r4 - r6)]
  omega

private theorem prop_6_5_A1_18_B2_3_12_index :
    ∃ (X J : IntOrthGroup g28),
      (∀ x, X.val x = (X28.map (Int.castRingHom ℚ)).mulVec x) ∧
      (∀ x, J.val x = (J28.map (Int.castRingHom ℚ)).mulVec x) ∧
      (Subgroup.closure ({J, X} : Set (IntOrthGroup g28))).index = 0 := by
  let X : IntOrthGroup g28 := matToIntOrth X28 X28_inv
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let J : IntOrthGroup g28 := matToIntOrth J28 J28
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sv : IntOrthGroup g28 := matToIntOrth sv28 sv28
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sw : IntOrthGroup g28 := matToIntOrth sw28 sw28
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  have hX : ∀ x, X.val x = (X28.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hXinv : ∀ x, X⁻¹.val x = (X28_inv.map (Int.castRingHom ℚ)).mulVec x := by
    intro x
    apply X.val.injective
    have h1 : X.val (X⁻¹.val x) = x := by
      change (X * X⁻¹).val x = x; rw [mul_inv_cancel]; rfl
    rw [h1, hX, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : X28 * X28_inv = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hJ : ∀ x, J.val x = (J28.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hJ2 : J * J = 1 := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change J.val (J.val x) = x
    rw [hJ, hJ, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : J28 * J28 = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hsv : ∀ x, sv.val x = x + ((2 * matBilin ℚ g28 (castVec ℚ v28) x / (2 : ℚ)) • castVec ℚ v28) :=
    refl_eq_of_int g28_symm (m := 2) (by norm_num) (by decide +kernel)
  have hsw : ∀ x, sw.val x = x + ((2 * matBilin ℚ g28 (castVec ℚ w28) x / (2 : ℚ)) • castVec ℚ w28) :=
    refl_eq_of_int g28_symm (m := 2) (by norm_num) (by decide +kernel)
  let π : (Fin 7 → ℤ) → (Fin 7 → ZMod 2) := fun r i => (r i : ZMod 2)
  let target : Fin 7 → ZMod 2 := π v28
  refine ⟨X, J, hX, hJ, ?_⟩
  apply congruence_separator_two_reflections g28 g28_symm X28 X28_inv J28 X J hX hXinv hJ hJ2
    Set.univ (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    p28 v28 w28 trivial 2 4 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) π {target} rfl
    (fun r _ hr => zmod2_mulVec_of_eq X28 v28 (by decide +kernel) r (fun i => congrFun hr i))
    (fun r _ hr => zmod2_mulVec_of_eq X28_inv v28 (by decide +kernel) r (fun i => congrFun hr i))
    (fun r _ hr => zmod2_mulVec_of_eq J28 v28 (by decide +kernel) r (fun i => congrFun hr i))
    (fun r _ hrr hpr hJpr hrO => crossing_A1_18_B2_3_12 r hrr hpr hJpr (fun i => congrFun hrO i))
    sv sw hsv hsw

private theorem rec28 : ∀ k : Fin 7,
    (∑ j : Fin (k.val + 1), delta28 ⟨j.val, by omega⟩ * q28 ⟨k.val - j.val, by omega⟩) =
      delta28 ⟨k.val, by omega⟩ + negF28 ⟨k.val, by omega⟩ := by decide +kernel

private def S_syl_28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![1, -3,  1,  -7, -11,  -1,   3],
     ![0,  2, -9,  15,  10, -10,  -5],
     ![0,  0,  5, -23,  10,  10,  -2],
     ![0,  0,  0,  12, -30,  10,   5],
     ![0,  0,  0,   0,  19, -31,   2],
     ![0,  0,  0,   0,   0,  20, -11],
     ![0,  0,  0,   0,   0,   0,   7] ]

private def Sinv_syl_28 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![ ![7980, 11970, 19950, 27930, 31920, 31920, 31920],
     ![   0,  3990,  7182,  8778,  7980,  6384,  6384],
     ![   0,     0,  1596,  3059,  3990,  3857,  3192],
     ![   0,     0,     0,   665,  1050,  1295,  1260],
     ![   0,     0,     0,     0,   420,   651,   903],
     ![   0,     0,     0,     0,     0,   399,   627],
     ![   0,     0,     0,     0,     0,     0,  1140] ]

private def d_syl_28 : Fin 7 → ℤ := ![2, -10, -60, -228, -380, -420, -42]

/-- **Proposition 6.5 (The pair `(Φ₁ Φ₁₈, Φ₂ Φ₃ Φ₁₂)`, `A1.18_B2.3.12`)**:
Lorentzian of signature `(1, 6)`, Zariski dense in `O(Q)`, and unconditionally thin. -/
theorem congruence_barrier_A1_18_B2_3_12 :
    triple_A1_18_B2_3_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_18_B2_3_12.modelComplexBasis triple_A1_18_B2_3_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_18_B2_3_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_18_B2_3_12 (cycProdZ [18]) (cycProdZ [3, 12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) := by
  have hodd : Odd triple_A1_18_B2_3_12.d := ⟨3, rfl⟩
  have hΔ : (polyOfVec delta28).map (Int.castRingHom ℝ) = triple_A1_18_B2_3_12.delta := by
    have hk2 : triple_A1_18_B2_3_12.kappa2 = 1 := by
      simp [triple_A1_18_B2_3_12, mkCycTriple, HGM.Triple.kappa2, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.delta, HGM.Triple.g, hk2]
    simp [triple_A1_18_B2_3_12, mkCycTriple, cycProdDefect_poly, cycProdR, Polynomial.cyclotomic_three,
      cyclotomic_12_real, polyOfVec, delta28, Fin.sum_univ_succ]
    ring
  have hN : (polyOfVec negF28).map (Int.castRingHom ℝ) = -(triple_A1_18_B2_3_12.f.comp (-X)) := by
    have hk1 : triple_A1_18_B2_3_12.kappa1 = 1 := by
      simp [triple_A1_18_B2_3_12, mkCycTriple, HGM.Triple.kappa1, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.f, hk1]
    simp [triple_A1_18_B2_3_12, mkCycTriple, cycProdDefect_poly, cycProdR, cyclotomic_18_real,
      polyOfVec, negF28, Fin.sum_univ_succ]
    ring
  have hsig : triple_A1_18_B2_3_12.HasLorentzSignature 1 :=
    hasLorentzSignature_of_sylvester triple_A1_18_B2_3_12 hodd rfl delta28 negF28 q28 hΔ hN rfl rec28
      S_syl_28 Sinv_syl_28 7980 (by decide) d_syl_28 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have hLor : triple_A1_18_B2_3_12.Lorentzian :=
    ⟨mkCycTriple_admissible [18] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide),
      hodd, hsig, by decide⟩
  have hq1 : triple_A1_18_B2_3_12.orthogonalForm triple_A1_18_B2_3_12.e (triple_A1_18_B2_3_12.system.X triple_A1_18_B2_3_12.e) = 3 := by
    have h := orbit_moments_eq triple_A1_18_B2_3_12 hodd rfl delta28 negF28 q28 hΔ hN rfl rec28 1 (by decide)
    simpa [q28] using h
  have hδ : 2 < |triple_A1_18_B2_3_12.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e triple_A1_18_B2_3_12 hodd, hq1]; norm_num
  have hdense := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two triple_A1_18_B2_3_12 hodd hδ
  obtain ⟨X, J, hX, hJ, hidx⟩ := prop_6_5_A1_18_B2_3_12_index
  have hG_nd : (matBilin ℚ g28).Nondegenerate :=
    matBilin_nondegenerate_of_inv (G_inv := g28_inv) (d := 18) (by decide) g28_symm (by decide)
  refine ⟨hLor, hdense, ?_⟩
  exact thin_of_intOrth_JX_index_eq_zero (n := 7) (by decide) triple_A1_18_B2_3_12 hodd rfl
    (cycProdZ [18]) (cycProdZ [3, 12])
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)
    hdense g28 hG_nd X28 J28 X J hX hJ hidx 1 1 1 (by decide) (by decide) (by decide)
    B28 delta28 negF28 q28 hΔ hN rfl rfl rec28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PropA1_18_B2_3_12

/-! ### 3. Proposition 6.2: `A1.1.1.4_B2.12` (`f = Φ₁³ Φ₄`, `g = Φ₂ Φ₁₂`) -/

section PropA1_1_1_4_B2_12

private def g4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  0,  0,  0,  0],
     ![0, -2,  1,  0,  0],
     ![0,  1, -2,  0,  0],
     ![0,  0,  0, -2,  1],
     ![0,  0,  0,  1, -2] ]

private def g4_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![9,  0,  0,  0,  0],
     ![0, -6, -3,  0,  0],
     ![0, -3, -6,  0,  0],
     ![0,  0,  0, -6, -3],
     ![0,  0,  0, -3, -6] ]

private def X4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, 0,  0, 0, 0],
     ![0, 0,  0, 1, 0],
     ![0, 0,  0, 0, 1],
     ![0, 1, -1, 0, 0],
     ![0, 1,  0, 0, 0] ]

private def X4_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, 0, 0,  0, 0],
     ![0, 0, 0,  0, 1],
     ![0, 0, 0, -1, 1],
     ![0, 1, 0,  0, 0],
     ![0, 0, 1,  0, 0] ]

private def J4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![15, 16, -8, 12,  0],
     ![-8, -9,  4, -6,  0],
     ![ 0,  0, -1,  0,  0],
     ![-8, -8,  4, -7,  0],
     ![-4, -4,  2, -3, -1] ]

private def sv4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 5,  6, -6, 0, 0],
     ![-2, -2,  3, 0, 0],
     ![ 2,  3, -2, 0, 0],
     ![ 0,  0,  0, 1, 0],
     ![ 0,  0,  0, 0, 1] ]

private def sw4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 5, -6,  6, 0, 0],
     ![ 2, -2,  3, 0, 0],
     ![-2,  3, -2, 0, 0],
     ![ 0,  0,  0, 1, 0],
     ![ 0,  0,  0, 0, 1] ]

private def B4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 1, -4,  4,  4,  0],
     ![ 0,  8, -4, -8,  0],
     ![-1, -4, -4,  0,  4],
     ![ 0, -4,  8,  8, -8],
     ![ 1,  4, -4, -4,  4] ]

private def p4 : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
private def v4 : Fin 5 → ℤ := ![2, -1, 1, 0, 0]
private def w4 : Fin 5 → ℤ := ![2, 1, -1, 0, 0]
private def delta4 : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]
private def negF4 : Fin 6 → ℤ := ![1, 3, 4, 4, 3, 1]
private def q4 : Fin 5 → ℤ := ![2, 4, 9, 16, 23]

/-- Canonical triple for `A1.1.1.4_B2.12` (`f = Φ₁³ Φ₄`, `g = Φ₂ Φ₁₂`, `d = 5`). -/
def triple_A1_1_1_4_B2_12 : HGM.Triple :=
  mkCycTriple [4] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem g4_symm : g4.transpose = g4 := by decide

private theorem eisenstein_norm_forbidden_fin :
    ∀ (a b : Fin 11),
      let x : ℤ := (a.val : ℤ) - 5
      let y : ℤ := (b.val : ℤ) - 5
      let k : ℤ := x ^ 2 - x * y + y ^ 2
      ¬(k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18) := by
  decide +kernel

/-- No integer pair `(a, b)` satisfies `a^2 - a*b + b^2 = k` for `k ∈ {2, 5, 6, 8, 10, 11, 14, 15, 17, 18}`. -/
private theorem eisenstein_norm_forbidden (a b k : ℤ) (h : a ^ 2 - a * b + b ^ 2 = k)
    (hk : k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18) :
    False := by
  have hk18 : k ≤ 18 := by omega
  have ha : -5 ≤ a ∧ a ≤ 5 := by
    have h4 : 3 * a ^ 2 ≤ 4 * k := by nlinarith [sq_nonneg (a - 2 * b)]
    constructor <;> nlinarith
  have hb : -5 ≤ b ∧ b ≤ 5 := by
    have h4 : 3 * b ^ 2 ≤ 4 * k := by nlinarith [sq_nonneg (b - 2 * a)]
    constructor <;> nlinarith
  have hfin := eisenstein_norm_forbidden_fin ⟨(a + 5).toNat, by omega⟩ ⟨(b + 5).toNat, by omega⟩
  have hax : (((a + 5).toNat : ℤ) - 5) = a := by omega
  have hby : (((b + 5).toNat : ℤ) - 5) = b := by omega
  dsimp only at hfin
  rw [hax, hby, h] at hfin
  exact hfin hk

private theorem prop_6_2_A1_1_1_4_B2_12_index :
    ∃ (X J : IntOrthGroup g4),
      (∀ x, X.val x = (X4.map (Int.castRingHom ℚ)).mulVec x) ∧
      (∀ x, J.val x = (J4.map (Int.castRingHom ℚ)).mulVec x) ∧
      (Subgroup.closure ({J, X} : Set (IntOrthGroup g4))).index = 0 := by
  let X : IntOrthGroup g4 := matToIntOrth X4 X4_inv
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let J : IntOrthGroup g4 := matToIntOrth J4 J4
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sv : IntOrthGroup g4 := matToIntOrth sv4 sv4
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sw : IntOrthGroup g4 := matToIntOrth sw4 sw4
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  have hX : ∀ x, X.val x = (X4.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hXinv : ∀ x, X⁻¹.val x = (X4_inv.map (Int.castRingHom ℚ)).mulVec x := by
    intro x; apply X.val.injective
    have h1 : X.val (X⁻¹.val x) = x := by change (X * X⁻¹).val x = x; rw [mul_inv_cancel]; rfl
    rw [h1, hX, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : X4 * X4_inv = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hJ : ∀ x, J.val x = (J4.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hJ2 : J * J = 1 := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x; change J.val (J.val x) = x
    rw [hJ, hJ, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : J4 * J4 = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hsv : ∀ x, sv.val x = x + ((2 * matBilin ℚ g4 (castVec ℚ v4) x / (2 : ℚ)) • castVec ℚ v4) :=
    refl_eq_of_int g4_symm (m := 2) (by norm_num) (by decide +kernel)
  have hsw : ∀ x, sw.val x = x + ((2 * matBilin ℚ g4 (castVec ℚ w4) x / (2 : ℚ)) • castVec ℚ w4) :=
    refl_eq_of_int g4_symm (m := 2) (by norm_num) (by decide +kernel)
  let π : (Fin 5 → ℤ) → ZMod 4 := fun r => (r 0 : ZMod 4)
  refine ⟨X, J, hX, hJ, ?_⟩
  apply congruence_separator_two_reflections g4 g4_symm X4 X4_inv J4 X J hX hXinv hJ hJ2
    Set.univ (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    p4 v4 w4 trivial 2 10 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) π {(2 : ZMod 4)} (by decide)
    (fun r _ hr => by
      change (r 0 : ZMod 4) = 2 at hr
      change ((X4.mulVec r 0 : ℤ) : ZMod 4) = 2
      simp [X4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hr])
    (fun r _ hr => by
      change (r 0 : ZMod 4) = 2 at hr
      change ((X4_inv.mulVec r 0 : ℤ) : ZMod 4) = 2
      simp [X4_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hr])
    (fun r _ hr => by
      change (r 0 : ZMod 4) = 2 at hr
      change ((J4.mulVec r 0 : ℤ) : ZMod 4) = 2
      have h0 : J4.mulVec r 0 = 15 * r 0 + 16 * r 1 - 8 * r 2 + 12 * r 3 := by
        simp [J4, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
      rw [h0]; push_cast; rw [hr]
      have h16 : (16 : ZMod 4) = 0 := by decide
      have h8 : (8 : ZMod 4) = 0 := by decide
      have h12 : (12 : ZMod 4) = 0 := by decide
      rw [h16, h8, h12]; norm_num; decide)
    -- Crossing-set disjointness (`t^2 + 30tb + b^2 ≤ 448` + Eisenstein bounds):
    (fun r _ hrr hpr hJpr hrO => by
      change (r 0 : ZMod 4) = 2 at hrO
      have ht_mod : r 0 % 4 = 2 := by
        have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (r 0) 2 4).mp (by simpa using hrO)
        omega
      let t := r 0; let x1 := r 1; let x2 := r 2; let y1 := r 3; let y2 := r 4
      have hpr_eq : matBilin ℤ g4 p4 r = t := by
        simp [matBilin, Matrix.toBilin'_apply', g4, p4, dotProduct, Matrix.mulVec,
          Fin.sum_univ_five, t]
      have hb_eq : -matBilin ℤ g4 (J4.mulVec p4) r = -15 * t - 16 * x1 + 8 * x2 - 12 * y1 := by
        simp [matBilin, Matrix.toBilin'_apply', g4, J4, p4, dotProduct, Matrix.mulVec,
          Fin.sum_univ_five, t, x1, x2, y1]; ring
      have hrr_eq : -matBilin ℤ g4 r r =
          -t ^ 2 + 2 * (x1 ^ 2 - x1 * x2 + x2 ^ 2) + 2 * (y1 ^ 2 - y1 * y2 + y2 ^ 2) := by
        simp [matBilin, Matrix.toBilin'_apply', g4, dotProduct, Matrix.mulVec,
          Fin.sum_univ_five, t, x1, x2, y1, y2]; ring
      set b := -matBilin ℤ g4 (J4.mulVec p4) r
      have ht_ge : 2 ≤ t := by omega
      have hb_mod : b % 4 = 2 := by omega
      have hb_ge : 2 ≤ b := by omega
      have hsos : 224 * (-matBilin ℤ g4 r r) - (t ^ 2 + 30 * t * b + b ^ 2) =
          16 * (3 * (2 * x1 - x2 - 2 * y1) ^ 2 + 21 * x2 ^ 2 + 7 * (y1 - 2 * y2) ^ 2) := by
        rw [hrr_eq, hb_eq]; ring
      have hle448 : t ^ 2 + 30 * t * b + b ^ 2 ≤ 448 := by
        have hrr2 : -matBilin ℤ g4 r r = 2 := by omega
        rw [hrr2] at hsos
        nlinarith only [hsos, sq_nonneg (2 * x1 - x2 - 2 * y1), sq_nonneg x2, sq_nonneg (y1 - 2 * y2)]
      have hcases : (t = 2 ∧ (b = 2 ∨ b = 6)) ∨ (t = 6 ∧ b = 2) := by
        have ht_le : t ≤ 6 := by nlinarith only [hle448, ht_ge, hb_ge]
        have hb_le : b ≤ 6 := by nlinarith only [hle448, ht_ge, hb_ge]
        have hnot66 : ¬(t = 6 ∧ b = 6) := by rintro ⟨ht6, hb6⟩; rw [ht6, hb6] at hle448; omega
        omega
      set k1 := x1 ^ 2 - x1 * x2 + x2 ^ 2
      set k2 := y1 ^ 2 - y1 * y2 + y2 ^ 2
      have hk1_nn : 0 ≤ k1 := by nlinarith only [sq_nonneg (2 * x1 - x2), sq_nonneg x2]
      have hk2_nn : 0 ≤ k2 := by nlinarith only [sq_nonneg (2 * y1 - y2), sq_nonneg y2]
      have hA_bd : (2 * x1 - x2) ^ 2 ≤ 4 * k1 := by nlinarith only [sq_nonneg x2]
      have hB_bd : 3 * y1 ^ 2 ≤ 4 * k2 := by nlinarith only [sq_nonneg (y1 - 2 * y2)]
      have hrr2 : -matBilin ℤ g4 r r = 2 := by omega
      have h2k : 2 * (k1 + k2) = t ^ 2 + 2 := by
        rw [hrr_eq] at hrr2; dsimp only [k1, k2]; linarith
      rcases hcases with ⟨ht2, hb26⟩ | ⟨ht6, hb2⟩
      · have hsum3 : k1 + k2 = 3 := by rw [ht2] at h2k; omega
        have hnot2 : k1 ≠ 2 := fun h => eisenstein_norm_forbidden x1 x2 2 h (Or.inl rfl)
        have hnot2' : k2 ≠ 2 := fun h => eisenstein_norm_forbidden y1 y2 2 h (Or.inl rfl)
        have hlin : -8 * (2 * x1 - x2) - 12 * y1 ≥ 32 := by rw [ht2] at hb_eq; omega
        have hk03 : (k1 = 0 ∧ k2 = 3) ∨ (k1 = 3 ∧ k2 = 0) := by omega
        rcases hk03 with ⟨h0, h3⟩ | ⟨h3, h0⟩
        · have hA0 : 2 * x1 - x2 = 0 := by nlinarith only [hA_bd, h0]
          have hB2 : y1 ^ 2 ≤ 4 := by nlinarith only [hB_bd, h3]
          nlinarith only [hlin, hA0, hB2]
        · have hB0 : y1 = 0 := by nlinarith only [hB_bd, h0]
          have hA2 : (2 * x1 - x2) ^ 2 ≤ 12 := by nlinarith only [hA_bd, h3]
          nlinarith only [hlin, hB0, hA2]
      · have hsum19 : k1 + k2 = 19 := by rw [ht6] at h2k; omega
        have hlin : 2 * (2 * x1 - x2) + 3 * y1 = -23 := by rw [ht6, hb2] at hb_eq; omega
        have hk1_le : k1 ≤ 19 := by omega
        -- Check each `k1 ∈ 0..19`: either forbidden Eisenstein norm or `|2A| + |3B| ≤ 22 < 23`.
        have hk_ok : k1 = 0 ∨ k1 = 3 ∨ k1 = 7 ∨ k1 = 12 ∨ k1 = 16 ∨ k1 = 19 := by
          by_contra hbad
          have hforb :
              (k1 = 2 ∨ k1 = 5 ∨ k1 = 6 ∨ k1 = 8 ∨ k1 = 10 ∨ k1 = 11 ∨ k1 = 14 ∨ k1 = 15 ∨ k1 = 17 ∨ k1 = 18) ∨
              (k2 = 2 ∨ k2 = 5 ∨ k2 = 6 ∨ k2 = 8 ∨ k2 = 10 ∨ k2 = 11 ∨ k2 = 14 ∨ k2 = 15 ∨ k2 = 17 ∨ k2 = 18) := by
            omega
          rcases hforb with h1 | h2
          · exact eisenstein_norm_forbidden x1 x2 k1 rfl h1
          · exact eisenstein_norm_forbidden y1 y2 k2 rfl h2
        rcases hk_ok with h0 | h3 | h7 | h12 | h16 | h19
        · have hA0 : 2 * x1 - x2 = 0 := by nlinarith only [hA_bd, h0]
          have hB2 : y1 ^ 2 ≤ 25 := by nlinarith only [hB_bd, hsum19, h0]
          nlinarith only [hlin, hA0, hB2]
        · have h1 : -3 ≤ 2 * x1 - x2 ∧ 2 * x1 - x2 ≤ 3 :=
            ⟨by nlinarith only [hA_bd, h3], by nlinarith only [hA_bd, h3]⟩
          have h2 : -4 ≤ y1 ∧ y1 ≤ 4 :=
            ⟨by nlinarith only [hB_bd, hsum19, h3], by nlinarith only [hB_bd, hsum19, h3]⟩
          omega
        · have h1 : -5 ≤ 2 * x1 - x2 ∧ 2 * x1 - x2 ≤ 5 :=
            ⟨by nlinarith only [hA_bd, h7], by nlinarith only [hA_bd, h7]⟩
          have h2 : -4 ≤ y1 ∧ y1 ≤ 4 :=
            ⟨by nlinarith only [hB_bd, hsum19, h7], by nlinarith only [hB_bd, hsum19, h7]⟩
          omega
        · have h1 : -6 ≤ 2 * x1 - x2 ∧ 2 * x1 - x2 ≤ 6 :=
            ⟨by nlinarith only [hA_bd, h12], by nlinarith only [hA_bd, h12]⟩
          have h2 : -3 ≤ y1 ∧ y1 ≤ 3 :=
            ⟨by nlinarith only [hB_bd, hsum19, h12], by nlinarith only [hB_bd, hsum19, h12]⟩
          omega
        · have h1 : -8 ≤ 2 * x1 - x2 ∧ 2 * x1 - x2 ≤ 8 :=
            ⟨by nlinarith only [hA_bd, h16], by nlinarith only [hA_bd, h16]⟩
          have h2 : -2 ≤ y1 ∧ y1 ≤ 2 :=
            ⟨by nlinarith only [hB_bd, hsum19, h16], by nlinarith only [hB_bd, hsum19, h16]⟩
          omega
        · have hB0 : y1 = 0 := by nlinarith only [hB_bd, hsum19, h19]
          have h1 : -8 ≤ 2 * x1 - x2 ∧ 2 * x1 - x2 ≤ 8 :=
            ⟨by nlinarith only [hA_bd, h19], by nlinarith only [hA_bd, h19]⟩
          omega)
    sv sw hsv hsw

private theorem rec4 : ∀ k : Fin 5,
    (∑ j : Fin (k.val + 1), delta4 ⟨j.val, by omega⟩ * q4 ⟨k.val - j.val, by omega⟩) =
      delta4 ⟨k.val, by omega⟩ + negF4 ⟨k.val, by omega⟩ := by decide +kernel

private def S_syl_4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, -2,   1,  -52,  -51],
     ![0,  1, -14,  133,   80],
     ![0,  0,   6, -172,   19],
     ![0,  0,   0,   70, -112],
     ![0,  0,   0,    0,   61] ]

private def Sinv_syl_4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![12810, 25620, 57645, 102480, 147315],
     ![    0, 12810, 29890,  49105,  64050],
     ![    0,     0,  2135,   5246,   8967],
     ![    0,     0,     0,    183,    336],
     ![    0,     0,     0,      0,    210] ]

private def d_syl_4 : Fin 5 → ℤ := ![2, -6, -210, -12810, -2928]

/-- **Proposition 6.2 (The pair `(Φ₁³ Φ₄, Φ₂ Φ₁₂)`, `A1.1.1.4_B2.12`)**:
Lorentzian of signature `(1, 4)`, Zariski dense in `O(Q)`, and unconditionally thin. -/
theorem congruence_barrier_A1_1_1_4_B2_12 :
    triple_A1_1_1_4_B2_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_B2_12.modelComplexBasis triple_A1_1_1_4_B2_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_12 (cycProdZ [4]) (cycProdZ [12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) := by
  have hodd : Odd triple_A1_1_1_4_B2_12.d := ⟨2, rfl⟩
  have hΔ : (polyOfVec delta4).map (Int.castRingHom ℝ) = triple_A1_1_1_4_B2_12.delta := by
    have hk2 : triple_A1_1_1_4_B2_12.kappa2 = 1 := by
      simp [triple_A1_1_1_4_B2_12, mkCycTriple, HGM.Triple.kappa2, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.delta, HGM.Triple.g, hk2]
    simp [triple_A1_1_1_4_B2_12, mkCycTriple, cycProdDefect_poly, cycProdR, cyclotomic_12_real,
      polyOfVec, delta4, Fin.sum_univ_succ]
    ring
  have hN : (polyOfVec negF4).map (Int.castRingHom ℝ) = -(triple_A1_1_1_4_B2_12.f.comp (-X)) := by
    have hk1 : triple_A1_1_1_4_B2_12.kappa1 = 3 := by
      simp [triple_A1_1_1_4_B2_12, mkCycTriple, HGM.Triple.kappa1, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.f, hk1]
    simp [triple_A1_1_1_4_B2_12, mkCycTriple, cycProdDefect_poly, cycProdR, cyclotomic_4_real,
      polyOfVec, negF4, Fin.sum_univ_succ]
    ring
  have hsig : triple_A1_1_1_4_B2_12.HasLorentzSignature 1 :=
    hasLorentzSignature_of_sylvester triple_A1_1_1_4_B2_12 hodd rfl delta4 negF4 q4 hΔ hN rfl rec4
      S_syl_4 Sinv_syl_4 12810 (by decide) d_syl_4 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have hLor : triple_A1_1_1_4_B2_12.Lorentzian :=
    ⟨mkCycTriple_admissible [4] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hodd, hsig, by decide⟩
  have hq1 : triple_A1_1_1_4_B2_12.orthogonalForm triple_A1_1_1_4_B2_12.e (triple_A1_1_1_4_B2_12.system.X triple_A1_1_1_4_B2_12.e) = 4 := by
    have h := orbit_moments_eq triple_A1_1_1_4_B2_12 hodd rfl delta4 negF4 q4 hΔ hN rfl rec4 1 (by decide)
    simpa [q4] using h
  have hδ : 2 < |triple_A1_1_1_4_B2_12.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e triple_A1_1_1_4_B2_12 hodd, hq1]; norm_num
  have hdense := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two triple_A1_1_1_4_B2_12 hodd hδ
  obtain ⟨X, J, hX, hJ, hidx⟩ := prop_6_2_A1_1_1_4_B2_12_index
  have hG_nd : (matBilin ℚ g4).Nondegenerate :=
    matBilin_nondegenerate_of_inv (G_inv := g4_inv) (d := 9) (by decide) g4_symm (by decide)
  refine ⟨hLor, hdense, ?_⟩
  exact thin_of_intOrth_JX_index_eq_zero (n := 5) (by decide) triple_A1_1_1_4_B2_12 hodd rfl
    (cycProdZ [4]) (cycProdZ [12])
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)
    hdense g4 hG_nd X4 J4 X J hX hJ hidx 4 1 1 (by decide) (by decide) (by decide)
    B4 delta4 negF4 q4 hΔ hN rfl rfl rec4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PropA1_1_1_4_B2_12

/-! ### 4. Proposition 6.3: `A1.1.1.3_B2.12` (`f = Φ₁³ Φ₃`, `g = Φ₂ Φ₁₂`) -/

section PropA1_1_1_3_B2_12

private def g10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![2,  0,  0,  0,  0],
     ![0, -2,  0,  0, -1],
     ![0,  0, -2,  0, -1],
     ![0,  0,  0, -2, -1],
     ![0, -1, -1, -1, -2] ]

private def g10_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![4,  0,  0,  0,   0],
     ![0, -8, -4, -4,   8],
     ![0, -4, -8, -4,   8],
     ![0, -4, -4, -8,   8],
     ![0,  8,  8,  8, -16] ]

private def X10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  0,  0,  0,  0],
     ![0,  0,  0, -1,  0],
     ![0, -1,  0,  0,  0],
     ![0, -1,  0, -1, -1],
     ![0,  1,  1,  1,  1] ]

private def X10_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  0,  0,  0, 0],
     ![0,  0, -1,  0, 0],
     ![0,  0,  0,  1, 1],
     ![0, -1,  0,  0, 0],
     ![0,  1,  1, -1, 0] ]

private def J10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 7,  6, -2, -2,  2],
     ![-4, -4,  1,  1, -1],
     ![ 4,  3, -2, -1,  1],
     ![ 4,  3, -1, -2,  1],
     ![-4, -3,  1,  1, -2] ]

private def sv10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 5,  2,  2, 0, 0],
     ![-6, -2, -3, 0, 0],
     ![-6, -3, -2, 0, 0],
     ![-4, -2, -2, 1, 0],
     ![ 8,  4,  4, 0, 1] ]

private def sw10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 5, -2, -2, 0, 0],
     ![ 6, -2, -3, 0, 0],
     ![ 6, -3, -2, 0, 0],
     ![ 4, -2, -2, 1, 0],
     ![-8,  4,  4, 0, 1] ]

private def B10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 1,  0,  0, -2, -2],
     ![ 0,  0, -2,  4,  2],
     ![-1, -2,  2, -2,  0],
     ![ 0,  2,  2,  0,  0],
     ![ 1,  0, -2,  0,  0] ]

private def p10 : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
private def v10 : Fin 5 → ℤ := ![2, -3, -3, -2, 4]
private def w10 : Fin 5 → ℤ := ![2, 3, 3, 2, -4]
private def delta10 : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]
private def negF10 : Fin 6 → ℤ := ![1, 2, 1, 1, 2, 1]
private def q10 : Fin 5 → ℤ := ![2, 3, 5, 8, 11]

/-- Signed 24-element congruence orbit `O₁₂ ∪ (-O₁₂)` in `(ℤ mod 4) × (ℤ mod 8)⁴` for `A1.1.1.3_B2.12` (Table 7). -/
private abbrev Q10 := ℤ × ℤ × ℤ × ℤ × ℤ

private def orb10 : List Q10 :=
  [ (2, 0, 3, 5, 6), (2, 0, 5, 3, 2), (2, 1, 2, 7, 6), (2, 1, 7, 2, 0),
    (2, 2, 1, 3, 6), (2, 2, 3, 1, 4), (2, 2, 3, 3, 0), (2, 3, 0, 5, 6),
    (2, 3, 2, 3, 4), (2, 3, 2, 5, 0), (2, 3, 3, 2, 4), (2, 3, 5, 0, 2),
    (2, 3, 5, 2, 6), (2, 5, 0, 3, 2), (2, 5, 3, 0, 6), (2, 5, 3, 6, 2),
    (2, 5, 5, 6, 4), (2, 5, 6, 3, 0), (2, 5, 6, 5, 4), (2, 6, 5, 5, 0),
    (2, 6, 5, 7, 4), (2, 6, 7, 5, 2), (2, 7, 1, 6, 0), (2, 7, 6, 1, 2) ]

private def act10 (M : Matrix (Fin 5) (Fin 5) ℤ) (q : Q10) : Q10 :=
  let (q0, q1, q2, q3, q4) := q
  let s0 : ℤ := (M 0 0 * q0 + M 0 1 * q1 + M 0 2 * q2 + M 0 3 * q3 + M 0 4 * q4) % 4
  let s (i : Fin 5) : ℤ :=
    (M i 0 * q0 + M i 1 * q1 + M i 2 * q2 + M i 3 * q3 + M i 4 * q4) % 8
  (s0, s 1, s 2, s 3, s 4)

private def pi10 (r : Fin 5 → ℤ) : Q10 :=
  (r 0 % 4, r 1 % 8, r 2 % 8, r 3 % 8, r 4 % 8)

private theorem pi10_mulVec_eq (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hdiv : ∀ i : Fin 5, i ≠ 0 → 4 ∣ M i 0) (r : Fin 5 → ℤ) :
    pi10 (M.mulVec r) = act10 M (pi10 r) := by
  have hmod8 : ∀ i : Fin 5, i ≠ 0 →
      (M.mulVec r i) % 8 =
        (M i 0 * (r 0 % 4) + M i 1 * (r 1 % 8) + M i 2 * (r 2 % 8) +
          M i 3 * (r 3 % 8) + M i 4 * (r 4 % 8)) % 8 := by
    intro i hi
    obtain ⟨c, hc⟩ := hdiv i hi
    have hmul : M.mulVec r i = M i 0 * r 0 + M i 1 * r 1 + M i 2 * r 2 + M i 3 * r 3 + M i 4 * r 4 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [hmul, hc]
    have hq0 : 4 * (r 0 / 4) + r 0 % 4 = r 0 := Int.mul_ediv_add_emod (r 0) 4
    have hq1 : 8 * (r 1 / 8) + r 1 % 8 = r 1 := Int.mul_ediv_add_emod (r 1) 8
    have hq2 : 8 * (r 2 / 8) + r 2 % 8 = r 2 := Int.mul_ediv_add_emod (r 2) 8
    have hq3 : 8 * (r 3 / 8) + r 3 % 8 = r 3 := Int.mul_ediv_add_emod (r 3) 8
    have hq4 : 8 * (r 4 / 8) + r 4 % 8 = r 4 := Int.mul_ediv_add_emod (r 4) 8
    have hdiff :
        (4 * c * r 0 + M i 1 * r 1 + M i 2 * r 2 + M i 3 * r 3 + M i 4 * r 4) -
        (4 * c * (r 0 % 4) + M i 1 * (r 1 % 8) + M i 2 * (r 2 % 8) +
          M i 3 * (r 3 % 8) + M i 4 * (r 4 % 8)) =
        8 * (2 * c * (r 0 / 4) + M i 1 * (r 1 / 8) + M i 2 * (r 2 / 8) +
          M i 3 * (r 3 / 8) + M i 4 * (r 4 / 8)) := by
      linear_combination -(4 * c * hq0 + M i 1 * hq1 + M i 2 * hq2 + M i 3 * hq3 + M i 4 * hq4)
    omega
  have hmod4 : (M.mulVec r 0) % 4 =
      (M 0 0 * (r 0 % 4) + M 0 1 * (r 1 % 8) + M 0 2 * (r 2 % 8) +
        M 0 3 * (r 3 % 8) + M 0 4 * (r 4 % 8)) % 4 := by
    have hmul : M.mulVec r 0 = M 0 0 * r 0 + M 0 1 * r 1 + M 0 2 * r 2 + M 0 3 * r 3 + M 0 4 * r 4 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [hmul]
    have hq0 : 4 * (r 0 / 4) + r 0 % 4 = r 0 := Int.mul_ediv_add_emod (r 0) 4
    have hq1 : 8 * (r 1 / 8) + r 1 % 8 = r 1 := Int.mul_ediv_add_emod (r 1) 8
    have hq2 : 8 * (r 2 / 8) + r 2 % 8 = r 2 := Int.mul_ediv_add_emod (r 2) 8
    have hq3 : 8 * (r 3 / 8) + r 3 % 8 = r 3 := Int.mul_ediv_add_emod (r 3) 8
    have hq4 : 8 * (r 4 / 8) + r 4 % 8 = r 4 := Int.mul_ediv_add_emod (r 4) 8
    have hdiff :
        (M 0 0 * r 0 + M 0 1 * r 1 + M 0 2 * r 2 + M 0 3 * r 3 + M 0 4 * r 4) -
        (M 0 0 * (r 0 % 4) + M 0 1 * (r 1 % 8) + M 0 2 * (r 2 % 8) +
          M 0 3 * (r 3 % 8) + M 0 4 * (r 4 % 8)) =
        4 * (M 0 0 * (r 0 / 4) + 2 * M 0 1 * (r 1 / 8) + 2 * M 0 2 * (r 2 / 8) +
          2 * M 0 3 * (r 3 / 8) + 2 * M 0 4 * (r 4 / 8)) := by
      linear_combination -(M 0 0 * hq0 + M 0 1 * hq1 + M 0 2 * hq2 + M 0 3 * hq3 + M 0 4 * hq4)
    omega
  unfold pi10 act10
  exact Prod.ext hmod4 (Prod.ext (hmod8 1 (by decide)) (Prod.ext (hmod8 2 (by decide))
    (Prod.ext (hmod8 3 (by decide)) (hmod8 4 (by decide)))))

/-- Canonical triple for `A1.1.1.3_B2.12` (`f = Φ₁³ Φ₃`, `g = Φ₂ Φ₁₂`, `d = 5`). -/
def triple_A1_1_1_3_B2_12 : HGM.Triple :=
  mkCycTriple [3] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem g10_symm : g10.transpose = g10 := by decide

private theorem l10_y234_cases (y2 y3 y4 : ℤ)
    (hsq : y2 ^ 2 + y3 ^ 2 + y4 ^ 2 = 2) (hlin : y2 + y3 - y4 = 2) :
    (y2 = 0 ∧ y3 = 1 ∧ y4 = -1) ∨ (y2 = 1 ∧ y3 = 0 ∧ y4 = -1) ∨
      (y2 = 1 ∧ y3 = 1 ∧ y4 = 0) := by
  have hy4_eq : y4 = y2 + y3 - 2 := by omega
  have h1 : (y2 - 1) ^ 2 + (y3 - 1) ^ 2 + (y2 + y3 - 1) ^ 2 = 1 := by
    rw [hy4_eq] at hsq; linarith
  have hy2 : y2 = 0 ∨ y2 = 1 ∨ y2 = 2 := by
    have hlo : 0 ≤ y2 := by nlinarith only [h1, sq_nonneg (y3 - 1), sq_nonneg (y2 + y3 - 1)]
    have hhi : y2 ≤ 2 := by nlinarith only [h1, sq_nonneg (y3 - 1), sq_nonneg (y2 + y3 - 1)]
    omega
  have hy3 : y3 = 0 ∨ y3 = 1 ∨ y3 = 2 := by
    have hlo : 0 ≤ y3 := by nlinarith only [h1, sq_nonneg (y2 - 1), sq_nonneg (y2 + y3 - 1)]
    have hhi : y3 ≤ 2 := by nlinarith only [h1, sq_nonneg (y2 - 1), sq_nonneg (y2 + y3 - 1)]
    omega
  rcases hy2 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl <;>
    (try (norm_num at h1; omega)) <;> omega

private theorem crossing_A1_1_1_3_B2_12 (r : Fin 5 → ℤ)
    (h4 : r 4 % 2 = 0) (_h123 : (r 1 + r 2 + r 3) % 2 = 0)
    (hrr : matBilin ℤ g10 r r = -4)
    (hpr : 0 < matBilin ℤ g10 p10 r)
    (hJpr : matBilin ℤ g10 (J10.mulVec p10) r ≤ 0)
    (hrO : pi10 r ∈ orb10)
    (ht_mod : r 0 % 4 = 2) : False := by
  let t := r 0; let x1 := r 1; let x2 := r 2; let x3 := r 3; let x4 := r 4
  have hpr_eq : matBilin ℤ g10 p10 r = 2 * t := by
    simp [matBilin, Matrix.toBilin'_apply', g10, p10, dotProduct, Matrix.mulVec,
      Fin.sum_univ_five, t]
  have hJpr_eq : -matBilin ℤ g10 (J10.mulVec p10) r =
      -14 * t - 12 * x1 + 4 * x2 + 4 * x3 - 4 * x4 := by
    simp [matBilin, Matrix.toBilin'_apply', g10, J10, p10, dotProduct, Matrix.mulVec,
      Fin.sum_univ_five, t, x1, x2, x3, x4]; ring
  have hrr_eq : -matBilin ℤ g10 r r =
      -2 * t ^ 2 + 2 * x1 ^ 2 + 2 * x2 ^ 2 + 2 * x3 ^ 2 + 2 * x4 ^ 2 +
        2 * (x1 + x2 + x3) * x4 := by
    simp [matBilin, Matrix.toBilin'_apply', g10, dotProduct, Matrix.mulVec,
      Fin.sum_univ_five, t, x1, x2, x3, x4]; ring
  let b : ℤ := -7 * t - 6 * x1 + 2 * x2 + 2 * x3 - 2 * x4
  have hb_ge : 2 ≤ b := by omega
  have hb_mod : b % 4 = 2 := by omega
  have ht_ge : 2 ≤ t := by omega
  have hsos : 48 * (-matBilin ℤ g10 r r) - 2 * (t ^ 2 + 14 * t * b + b ^ 2) =
      8 * (3 * (x1 + x2 + x3 + x4) ^ 2 + 2 * (2 * x2 - x3 + x4) ^ 2 + 6 * (x3 + x4) ^ 2) := by
    rw [hrr_eq]; dsimp only [b]; ring
  have hle96 : t ^ 2 + 14 * t * b + b ^ 2 ≤ 96 := by
    have hrr4 : -matBilin ℤ g10 r r = 4 := by omega
    rw [hrr4] at hsos
    nlinarith only [hsos, sq_nonneg (x1 + x2 + x3 + x4), sq_nonneg (2 * x2 - x3 + x4), sq_nonneg (x3 + x4)]
  have ht2 : t = 2 := by
    have hcases : t = 2 ∨ 6 ≤ t := by omega
    rcases hcases with h | h
    · exact h
    · nlinarith only [hle96, hb_ge, h]
  have hb2 : b = 2 := by
    have hcases : b = 2 ∨ 6 ≤ b := by omega
    rcases hcases with h | h
    · exact h
    · nlinarith only [hle96, ht_ge, h]
  let y4 := x4 / 2
  have hx4_eq : x4 = 2 * y4 := by omega
  let y1 := x1 + y4; let y2 := x2 + y4; let y3 := x3 + y4
  have hy_sq : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 = 6 := by
    have hrr4 : -matBilin ℤ g10 r r = 4 := by omega
    rw [hrr_eq, ht2, hx4_eq] at hrr4
    dsimp only [y1, y2, y3]; nlinarith only [hrr4]
  have hy_lin : -3 * y1 + y2 + y3 - y4 = 8 := by
    have : -7 * t - 6 * x1 + 2 * x2 + 2 * x3 - 2 * x4 = 2 := hb2
    dsimp only [y1, y2, y3] at *; omega
  have hy1 : y1 = -2 := by
    have hbd : -2 ≤ y1 ∧ y1 ≤ 2 :=
      ⟨by nlinarith only [hy_sq, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4],
       by nlinarith only [hy_sq, sq_nonneg y2, sq_nonneg y3, sq_nonneg y4]⟩
    have hsum_bd : (y2 + y3 - y4) ^ 2 ≤ 3 * (y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
      nlinarith only [sq_nonneg (y2 - y3), sq_nonneg (y2 + y4), sq_nonneg (y3 + y4)]
    nlinarith only [hy_sq, hy_lin, hbd.1, hbd.2, hsum_bd]
  have hy234_sq : y2 ^ 2 + y3 ^ 2 + y4 ^ 2 = 2 := by nlinarith only [hy_sq, hy1]
  have hy234_lin : y2 + y3 - y4 = 2 := by omega
  rcases l10_y234_cases y2 y3 y4 hy234_sq hy234_lin with ⟨hy2, hy3, hy4⟩ | ⟨hy2, hy3, hy4⟩ | ⟨hy2, hy3, hy4⟩ <;>
    (have hr0 : r 0 = 2 := ht2
     have hr1 : r 1 = y1 - y4 := by omega
     have hr2 : r 2 = y2 - y4 := by omega
     have hr3 : r 3 = y3 - y4 := by omega
     have hr4 : r 4 = 2 * y4 := hx4_eq
     simp only [pi10, hr0, hr1, hr2, hr3, hr4, hy1, hy2, hy3, hy4] at hrO
     exact (by decide +kernel : _ ∉ orb10) hrO)

private theorem prop_6_3_A1_1_1_3_B2_12_index :
    ∃ (X J : IntOrthGroup g10),
      (∀ x, X.val x = (X10.map (Int.castRingHom ℚ)).mulVec x) ∧
      (∀ x, J.val x = (J10.map (Int.castRingHom ℚ)).mulVec x) ∧
      (Subgroup.closure ({J, X} : Set (IntOrthGroup g10))).index = 0 := by
  let X : IntOrthGroup g10 := matToIntOrth X10 X10_inv
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let J : IntOrthGroup g10 := matToIntOrth J10 J10
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sv : IntOrthGroup g10 := matToIntOrth sv10 sv10
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sw : IntOrthGroup g10 := matToIntOrth sw10 sw10
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  have hX : ∀ x, X.val x = (X10.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hXinv : ∀ x, X⁻¹.val x = (X10_inv.map (Int.castRingHom ℚ)).mulVec x := by
    intro x; apply X.val.injective
    have h1 : X.val (X⁻¹.val x) = x := by change (X * X⁻¹).val x = x; rw [mul_inv_cancel]; rfl
    rw [h1, hX, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : X10 * X10_inv = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hJ : ∀ x, J.val x = (J10.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hJ2 : J * J = 1 := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x; change J.val (J.val x) = x
    rw [hJ, hJ, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : J10 * J10 = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hsv : ∀ x, sv.val x = x + ((2 * matBilin ℚ g10 (castVec ℚ v10) x / (4 : ℚ)) • castVec ℚ v10) :=
    refl_eq_of_int g10_symm (m := 4) (by norm_num) (by decide +kernel)
  have hsw : ∀ x, sw.val x = x + ((2 * matBilin ℚ g10 (castVec ℚ w10) x / (4 : ℚ)) • castVec ℚ w10) :=
    refl_eq_of_int g10_symm (m := 4) (by norm_num) (by decide +kernel)
  let L_root : Set (Fin 5 → ℤ) := {r | r 4 % 2 = 0 ∧ (r 1 + r 2 + r 3) % 2 = 0}
  have horb_X : ∀ q ∈ orb10, act10 X10 q ∈ orb10 := by decide +kernel
  have horb_Xinv : ∀ q ∈ orb10, act10 X10_inv q ∈ orb10 := by decide +kernel
  have horb_J : ∀ q ∈ orb10, act10 J10 q ∈ orb10 := by decide +kernel
  have horb_t2 : ∀ q ∈ orb10, q.1 = 2 := by decide +kernel
  refine ⟨X, J, hX, hJ, ?_⟩
  apply congruence_separator_two_reflections g10 g10_symm X10 X10_inv J10 X J hX hXinv hJ hJ2
    L_root
    (fun r ⟨h4, h123⟩ => by
      simp only [L_root, Set.mem_setOf_eq, X10, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
      omega)
    (fun r ⟨h4, h123⟩ => by
      simp only [L_root, Set.mem_setOf_eq, X10_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
      omega)
    (fun r ⟨h4, h123⟩ => by
      simp only [L_root, Set.mem_setOf_eq, J10, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at *
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
      omega)
    p10 v10 w10 (by simp [L_root, v10]) 4 20 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) pi10 {q | q ∈ orb10} (by decide +kernel)
    (fun r _ hr => by rw [pi10_mulVec_eq X10 (by decide)]; exact horb_X _ hr)
    (fun r _ hr => by rw [pi10_mulVec_eq X10_inv (by decide)]; exact horb_Xinv _ hr)
    (fun r _ hr => by rw [pi10_mulVec_eq J10 (by decide)]; exact horb_J _ hr)
    (fun r ⟨h4, h123⟩ hrr hpr hJpr hrO =>
      crossing_A1_1_1_3_B2_12 r h4 h123 hrr hpr hJpr hrO (horb_t2 (pi10 r) hrO))
    sv sw hsv hsw

private theorem rec10 : ∀ k : Fin 5,
    (∑ j : Fin (k.val + 1), delta10 ⟨j.val, by omega⟩ * q10 ⟨k.val - j.val, by omega⟩) =
      delta10 ⟨k.val, by omega⟩ + negF10 ⟨k.val, by omega⟩ := by decide +kernel

private def S_syl_10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, -3,  1,  -1,  -5],
     ![0,  2, -9,   3,   8],
     ![0,  0,  5, -11,   1],
     ![0,  0,  0,   6, -12],
     ![0,  0,  0,   0,   7] ]

private def Sinv_syl_10 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![210, 315, 525, 840, 1155],
     ![  0, 105, 189, 294,  357],
     ![  0,   0,  42,  77,  126],
     ![  0,   0,   0,  35,   60],
     ![  0,   0,   0,   0,   30] ]

private def d_syl_10 : Fin 5 → ℤ := ![2, -10, -60, -84, -56]

/-- **Proposition 6.3 (The pair `(Φ₁³ Φ₃, Φ₂ Φ₁₂)`, `A1.1.1.3_B2.12`)**:
Lorentzian of signature `(1, 4)`, Zariski dense in `O(Q)`, and unconditionally thin. -/
theorem congruence_barrier_A1_1_1_3_B2_12 :
    triple_A1_1_1_3_B2_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_B2_12.modelComplexBasis triple_A1_1_1_3_B2_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_B2_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_B2_12 (cycProdZ [3]) (cycProdZ [12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) := by
  have hodd : Odd triple_A1_1_1_3_B2_12.d := ⟨2, rfl⟩
  have hΔ : (polyOfVec delta10).map (Int.castRingHom ℝ) = triple_A1_1_1_3_B2_12.delta := by
    have hk2 : triple_A1_1_1_3_B2_12.kappa2 = 1 := by
      simp [triple_A1_1_1_3_B2_12, mkCycTriple, HGM.Triple.kappa2, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.delta, HGM.Triple.g, hk2]
    simp [triple_A1_1_1_3_B2_12, mkCycTriple, cycProdDefect_poly, cycProdR, cyclotomic_12_real,
      polyOfVec, delta10, Fin.sum_univ_succ]
    ring
  have hN : (polyOfVec negF10).map (Int.castRingHom ℝ) = -(triple_A1_1_1_3_B2_12.f.comp (-X)) := by
    have hk1 : triple_A1_1_1_3_B2_12.kappa1 = 3 := by
      simp [triple_A1_1_1_3_B2_12, mkCycTriple, HGM.Triple.kappa1, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.f, hk1]
    simp [triple_A1_1_1_3_B2_12, mkCycTriple, cycProdDefect_poly, cycProdR, Polynomial.cyclotomic_three,
      polyOfVec, negF10, Fin.sum_univ_succ]
    ring
  have hsig : triple_A1_1_1_3_B2_12.HasLorentzSignature 1 :=
    hasLorentzSignature_of_sylvester triple_A1_1_1_3_B2_12 hodd rfl delta10 negF10 q10 hΔ hN rfl rec10
      S_syl_10 Sinv_syl_10 210 (by decide) d_syl_10 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have hLor : triple_A1_1_1_3_B2_12.Lorentzian :=
    ⟨mkCycTriple_admissible [3] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hodd, hsig, by decide⟩
  have hq1 : triple_A1_1_1_3_B2_12.orthogonalForm triple_A1_1_1_3_B2_12.e (triple_A1_1_1_3_B2_12.system.X triple_A1_1_1_3_B2_12.e) = 3 := by
    have h := orbit_moments_eq triple_A1_1_1_3_B2_12 hodd rfl delta10 negF10 q10 hΔ hN rfl rec10 1 (by decide)
    simpa [q10] using h
  have hδ : 2 < |triple_A1_1_1_3_B2_12.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e triple_A1_1_1_3_B2_12 hodd, hq1]; norm_num
  have hdense := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two triple_A1_1_1_3_B2_12 hodd hδ
  obtain ⟨X, J, hX, hJ, hidx⟩ := prop_6_3_A1_1_1_3_B2_12_index
  have hG_nd : (matBilin ℚ g10).Nondegenerate :=
    matBilin_nondegenerate_of_inv (G_inv := g10_inv) (d := 8) (by decide) g10_symm (by decide)
  refine ⟨hLor, hdense, ?_⟩
  exact thin_of_intOrth_JX_index_eq_zero (n := 5) (by decide) triple_A1_1_1_3_B2_12 hodd rfl
    (cycProdZ [3]) (cycProdZ [12])
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)
    hdense g10 hG_nd X10 J10 X J hX hJ hidx 4 1 4 (by decide) (by decide) (by decide)
    B10 delta10 negF10 q10 hΔ hN rfl rfl rec10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PropA1_1_1_3_B2_12

/-! ### 5. Proposition 6.4: `M₂(3, 5)` (`A1.1.1.3_B2.8`, `f = Φ₁³ Φ₃`, `g = Φ₂ Φ₈`) via Lemma 6.1 -/

section PropA1_1_1_3_B2_8

private def g11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![4,  0,  0,  0,  0],
     ![0, -2,  0,  0, -1],
     ![0,  0, -2,  0, -1],
     ![0,  0,  0, -2, -1],
     ![0, -1, -1, -1, -2] ]

private def g11_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![4,   0,   0,   0,   0],
     ![0, -16,  -8,  -8,  16],
     ![0,  -8, -16,  -8,  16],
     ![0,  -8,  -8, -16,  16],
     ![0,  16,  16,  16, -32] ]

private def X11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, 0, 0,  0,  0],
     ![0, 0, 0, -1, -1],
     ![0, 1, 0, -1,  0],
     ![0, 0, 1, -1,  0],
     ![0, 0, 0,  2,  1] ]

private def X11_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  0, 0, 0,  0],
     ![0,  1, 1, 0,  1],
     ![0,  1, 0, 1,  1],
     ![0,  1, 0, 0,  1],
     ![0, -2, 0, 0, -1] ]

private def J11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![3, -1, -1, -1, -2],
     ![0, -1,  0,  0,  0],
     ![0,  0, -1,  0,  0],
     ![0,  0,  0, -1,  0],
     ![4, -1, -1, -1, -3] ]

private def sv11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 5,  2, 0, -2,  1],
     ![ 0,  1, 0,  0,  0],
     ![ 4,  2, 1, -2,  1],
     ![ 8,  4, 0, -3,  2],
     ![-8, -4, 0,  4, -1] ]

private def sw11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 5, -2, 0,  2, -1],
     ![ 0,  1, 0,  0,  0],
     ![-4,  2, 1, -2,  1],
     ![-8,  4, 0, -3,  2],
     ![ 8, -4, 0,  4, -1] ]

private def B11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1,  2,  0,  0,  1],
     ![0, -2,  2,  0,  0],
     ![0,  0, -2,  2,  0],
     ![0,  0,  0, -2,  0],
     ![1,  0,  0,  0, -1] ]

private def p11 : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
private def v11 : Fin 5 → ℤ := ![1, 0, 1, 2, -2]
private def w11 : Fin 5 → ℤ := ![1, 0, -1, -2, 2]
private def delta11 : Fin 6 → ℤ := ![1, -1, 0, 0, 1, -1]
private def negF11 : Fin 6 → ℤ := ![1, 2, 1, 1, 2, 1]
private def q11 : Fin 5 → ℤ := ![2, 3, 4, 5, 6]

/-- Signed 24-element mod-4 orbit in `(ℤ mod 4)⁴` (dropping `t`) for `M₂(3, 5)` (Table 8). -/
private abbrev Q11 := ℤ × ℤ × ℤ × ℤ

private def orb11 : List Q11 :=
  [ (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 1, 1), (0, 2, 1, 2),
    (0, 2, 3, 2), (0, 2, 3, 3), (0, 3, 2, 2), (0, 3, 2, 3),
    (1, 0, 2, 1), (1, 0, 2, 2), (1, 2, 3, 1), (1, 3, 1, 0),
    (1, 3, 1, 1), (1, 3, 2, 1), (2, 0, 2, 1), (2, 0, 2, 3),
    (2, 1, 3, 1), (2, 3, 1, 3), (3, 0, 2, 2), (3, 0, 2, 3),
    (3, 1, 2, 3), (3, 1, 3, 0), (3, 1, 3, 3), (3, 2, 1, 3) ]

private def act11 (M : Matrix (Fin 5) (Fin 5) ℤ) (q : Q11) : Q11 :=
  let (q1, q2, q3, q4) := q
  let s (i : Fin 5) : ℤ :=
    (M i 1 * q1 + M i 2 * q2 + M i 3 * q3 + M i 4 * q4) % 4
  (s 1, s 2, s 3, s 4)

private def pi11 (r : Fin 5 → ℤ) : Q11 :=
  (r 1 % 4, r 2 % 4, r 3 % 4, r 4 % 4)

private theorem pi11_mulVec_eq (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hdiv : ∀ i : Fin 5, i ≠ 0 → 4 ∣ M i 0) (r : Fin 5 → ℤ) :
    pi11 (M.mulVec r) = act11 M (pi11 r) := by
  have hcoord : ∀ i : Fin 5, i ≠ 0 →
      (M.mulVec r i) % 4 =
        (M i 1 * (r 1 % 4) + M i 2 * (r 2 % 4) + M i 3 * (r 3 % 4) + M i 4 * (r 4 % 4)) % 4 := by
    intro i hi
    obtain ⟨c, hc⟩ := hdiv i hi
    have hmul : M.mulVec r i = M i 0 * r 0 + M i 1 * r 1 + M i 2 * r 2 + M i 3 * r 3 + M i 4 * r 4 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    rw [hmul, hc]
    have hq1 : 4 * (r 1 / 4) + r 1 % 4 = r 1 := Int.mul_ediv_add_emod (r 1) 4
    have hq2 : 4 * (r 2 / 4) + r 2 % 4 = r 2 := Int.mul_ediv_add_emod (r 2) 4
    have hq3 : 4 * (r 3 / 4) + r 3 % 4 = r 3 := Int.mul_ediv_add_emod (r 3) 4
    have hq4 : 4 * (r 4 / 4) + r 4 % 4 = r 4 := Int.mul_ediv_add_emod (r 4) 4
    have hdiff :
        (4 * c * r 0 + M i 1 * r 1 + M i 2 * r 2 + M i 3 * r 3 + M i 4 * r 4) -
        (M i 1 * (r 1 % 4) + M i 2 * (r 2 % 4) + M i 3 * (r 3 % 4) + M i 4 * (r 4 % 4)) =
        4 * (c * r 0 + M i 1 * (r 1 / 4) + M i 2 * (r 2 / 4) + M i 3 * (r 3 / 4) + M i 4 * (r 4 / 4)) := by
      linear_combination -(M i 1 * hq1 + M i 2 * hq2 + M i 3 * hq3 + M i 4 * hq4)
    omega
  unfold pi11 act11
  exact Prod.ext (hcoord 1 (by decide)) (Prod.ext (hcoord 2 (by decide))
    (Prod.ext (hcoord 3 (by decide)) (hcoord 4 (by decide))))

/-- Canonical triple for `A1.1.1.3_B2.8 = M₂(3, 5)` (`f = Φ₁³ Φ₃`, `g = Φ₂ Φ₈`, `d = 5`). -/
def triple_A1_1_1_3_B2_8 : HGM.Triple :=
  mkCycTriple [3] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem g11_symm : g11.transpose = g11 := by decide

private theorem m2_cross_t1_ok :
    ∀ (a b d : Fin 7),
      let u1 : ℤ := (a.val : ℤ) - 3
      let u2 : ℤ := (b.val : ℤ) - 3
      let u4 : ℤ := (d.val : ℤ) - 3
      let u3 : ℤ := 6 - u1 - u2 - u4
      u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 12 →
      (u1 - u4) % 2 = 0 →
      (u2 - u4) % 2 = 0 →
      (u3 - u4) % 2 = 0 →
      (((u1 - u4) / 2) % 4, ((u2 - u4) / 2) % 4, ((u3 - u4) / 2) % 4, u4 % 4) ∉ orb11 := by
  decide +kernel

private theorem crossing_A1_1_1_3_B2_8 (r : Fin 5 → ℤ)
    (hrr : matBilin ℤ g11 r r = -2)
    (hpr : 0 < matBilin ℤ g11 p11 r)
    (hJpr : 0 ≤ -matBilin ℤ g11 (J11.mulVec p11) r)
    (hrO : pi11 r ∈ orb11) : False := by
  let t := r 0; let x1 := r 1; let x2 := r 2; let x3 := r 3; let x4 := r 4
  have hpr_eq : matBilin ℤ g11 p11 r = 4 * t := by
    simp [matBilin, Matrix.toBilin'_apply', g11, p11, dotProduct, Matrix.mulVec,
      Fin.sum_univ_five, t]
  have hJpr_eq : -matBilin ℤ g11 (J11.mulVec p11) r =
      -12 * t + 4 * x1 + 4 * x2 + 4 * x3 + 8 * x4 := by
    simp [matBilin, Matrix.toBilin'_apply', g11, J11, p11, dotProduct, Matrix.mulVec,
      Fin.sum_univ_five, t, x1, x2, x3, x4]; ring
  have hrr_eq : -matBilin ℤ g11 r r =
      -4 * t ^ 2 + 2 * x1 ^ 2 + 2 * x2 ^ 2 + 2 * x3 ^ 2 + 2 * x4 ^ 2 +
        2 * (x1 + x2 + x3) * x4 := by
    simp [matBilin, Matrix.toBilin'_apply', g11, dotProduct, Matrix.mulVec,
      Fin.sum_univ_five, t, x1, x2, x3, x4]; ring
  let a := 4 * t
  let b := -12 * t + 4 * x1 + 4 * x2 + 4 * x3 + 8 * x4
  have ha_ge : 4 ≤ a := by omega
  have hb_nn : 0 ≤ b := by omega
  have hb_mod : b % 4 = 0 := by omega
  have hsos : 96 * (-matBilin ℤ g11 r r) - 3 * (a ^ 2 + 6 * a * b + b ^ 2) =
      16 * ((3 * x1 - x2 - x3) ^ 2 + 2 * (2 * x2 - x3) ^ 2 + 6 * x3 ^ 2) := by
    rw [hrr_eq]; dsimp only [a, b]; ring
  have hle64 : a ^ 2 + 6 * a * b + b ^ 2 ≤ 64 := by
    have hrr2 : -matBilin ℤ g11 r r = 2 := by omega
    rw [hrr2] at hsos
    nlinarith only [hsos, sq_nonneg (3 * x1 - x2 - x3), sq_nonneg (2 * x2 - x3), sq_nonneg x3]
  have hb0 : b = 0 := by
    have hcases : b = 0 ∨ 4 ≤ b := by omega
    rcases hcases with h | h
    · exact h
    · nlinarith only [hle64, ha_ge, h]
  have ht12 : t = 1 ∨ t = 2 := by
    have hge : 1 ≤ t := by omega
    have hle : t ≤ 2 := by nlinarith only [hle64, hb0, hge]
    omega
  let u1 := 2 * x1 + x4; let u2 := 2 * x2 + x4; let u3 := 2 * x3 + x4; let u4 := x4
  have hu_sq : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 8 * t ^ 2 + 4 := by
    have hrr2 : -matBilin ℤ g11 r r = 2 := by omega
    rw [hrr_eq] at hrr2; dsimp only [u1, u2, u3, u4]; linarith
  have hu_sum : u1 + u2 + u3 + u4 = 6 * t := by dsimp only [u1, u2, u3, u4, b] at hb0 ⊢; omega
  rcases ht12 with ht1 | ht2
  · have hu_sq1 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 = 12 := by rw [ht1] at hu_sq; linarith
    have hu_sum1 : u1 + u2 + u3 + u4 = 6 := by rw [ht1] at hu_sum; linarith
    have hu3_eq : u3 = 6 - u1 - u2 - u4 := by omega
    have hbd1 : -3 ≤ u1 ∧ u1 ≤ 3 := ⟨by nlinarith only [hu_sq1, sq_nonneg u2, sq_nonneg u3, sq_nonneg u4],
      by nlinarith only [hu_sq1, sq_nonneg u2, sq_nonneg u3, sq_nonneg u4]⟩
    have hbd2 : -3 ≤ u2 ∧ u2 ≤ 3 := ⟨by nlinarith only [hu_sq1, sq_nonneg u1, sq_nonneg u3, sq_nonneg u4],
      by nlinarith only [hu_sq1, sq_nonneg u1, sq_nonneg u3, sq_nonneg u4]⟩
    have hbd4 : -3 ≤ u4 ∧ u4 ≤ 3 := ⟨by nlinarith only [hu_sq1, sq_nonneg u1, sq_nonneg u2, sq_nonneg u3],
      by nlinarith only [hu_sq1, sq_nonneg u1, sq_nonneg u2, sq_nonneg u3]⟩
    have hpar1 : (u1 - u4) % 2 = 0 := by dsimp only [u1, u4]; omega
    have hpar2 : (u2 - u4) % 2 = 0 := by dsimp only [u2, u4]; omega
    have hpar3 : (u3 - u4) % 2 = 0 := by dsimp only [u3, u4]; omega
    have hfin := m2_cross_t1_ok ⟨(u1 + 3).toNat, by omega⟩ ⟨(u2 + 3).toNat, by omega⟩
      ⟨(u4 + 3).toNat, by omega⟩
    have h1 : (((u1 + 3).toNat : ℤ) - 3) = u1 := by omega
    have h2 : (((u2 + 3).toNat : ℤ) - 3) = u2 := by omega
    have h4 : (((u4 + 3).toNat : ℤ) - 3) = u4 := by omega
    dsimp only at hfin
    rw [h1, h2, h4, ← hu3_eq] at hfin
    have hnot := hfin hu_sq1 hpar1 hpar2 hpar3
    have hr1 : r 1 = (u1 - u4) / 2 := by dsimp only [u1, u4, x1]; omega
    have hr2 : r 2 = (u2 - u4) / 2 := by dsimp only [u2, u4, x2]; omega
    have hr3 : r 3 = (u3 - u4) / 2 := by dsimp only [u3, u4, x3]; omega
    have hr4 : r 4 = u4 := rfl
    have hpi : pi11 r = (((u1 - u4) / 2) % 4, ((u2 - u4) / 2) % 4, ((u3 - u4) / 2) % 4, u4 % 4) := by
      simp [pi11, hr1, hr2, hr3, hr4]
    rw [hpi] at hrO
    exact hnot hrO
  · have hsq0 : (u1 - 3) ^ 2 + (u2 - 3) ^ 2 + (u3 - 3) ^ 2 + (u4 - 3) ^ 2 = 0 := by
      rw [ht2] at hu_sq hu_sum; linarith
    have hu1 : u1 = 3 := by nlinarith only [hsq0, sq_nonneg (u2 - 3), sq_nonneg (u3 - 3), sq_nonneg (u4 - 3)]
    have hu2 : u2 = 3 := by nlinarith only [hsq0, sq_nonneg (u1 - 3), sq_nonneg (u3 - 3), sq_nonneg (u4 - 3)]
    have hu3 : u3 = 3 := by nlinarith only [hsq0, sq_nonneg (u1 - 3), sq_nonneg (u2 - 3), sq_nonneg (u4 - 3)]
    have hu4 : u4 = 3 := by nlinarith only [hsq0, sq_nonneg (u1 - 3), sq_nonneg (u2 - 3), sq_nonneg (u3 - 3)]
    have hr1 : r 1 = 0 := by dsimp only [u1, u4, x1] at hu1 hu4 ⊢; omega
    have hr2 : r 2 = 0 := by dsimp only [u2, u4, x2] at hu2 hu4 ⊢; omega
    have hr3 : r 3 = 0 := by dsimp only [u3, u4, x3] at hu3 hu4 ⊢; omega
    have hr4 : r 4 = 3 := hu4
    simp only [pi11, hr1, hr2, hr3, hr4] at hrO
    exact (by decide +kernel : (0 % 4, 0 % 4, 0 % 4, 3 % 4) ∉ orb11) hrO

private theorem prop_6_4_M2_3_5_index :
    ∃ (X J : IntOrthGroup g11),
      (∀ x, X.val x = (X11.map (Int.castRingHom ℚ)).mulVec x) ∧
      (∀ x, J.val x = (J11.map (Int.castRingHom ℚ)).mulVec x) ∧
      (Subgroup.closure ({J, X} : Set (IntOrthGroup g11))).index = 0 := by
  let X : IntOrthGroup g11 := matToIntOrth X11 X11_inv
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let J : IntOrthGroup g11 := matToIntOrth J11 J11
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sv : IntOrthGroup g11 := matToIntOrth sv11 sv11
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  let sw : IntOrthGroup g11 := matToIntOrth sw11 sw11
    (eq_one_of_intMatMul (by decide +kernel)) (eq_one_of_intMatMul (by decide +kernel))
    (isom_of_intMatMul (by decide +kernel))
  have hX : ∀ x, X.val x = (X11.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hXinv : ∀ x, X⁻¹.val x = (X11_inv.map (Int.castRingHom ℚ)).mulVec x := by
    intro x; apply X.val.injective
    have h1 : X.val (X⁻¹.val x) = x := by change (X * X⁻¹).val x = x; rw [mul_inv_cancel]; rfl
    rw [h1, hX, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : X11 * X11_inv = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hJ : ∀ x, J.val x = (J11.map (Int.castRingHom ℚ)).mulVec x := fun _ => rfl
  have hJ2 : J * J = 1 := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x; change J.val (J.val x) = x
    rw [hJ, hJ, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmul : J11 * J11 = 1 := eq_one_of_intMatMul (by decide +kernel)
    rw [hmul, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hsv : ∀ x, sv.val x = x + ((2 * matBilin ℚ g11 (castVec ℚ v11) x / (2 : ℚ)) • castVec ℚ v11) :=
    refl_eq_of_int g11_symm (m := 2) (by norm_num) (by decide +kernel)
  have hsw : ∀ x, sw.val x = x + ((2 * matBilin ℚ g11 (castVec ℚ w11) x / (2 : ℚ)) • castVec ℚ w11) :=
    refl_eq_of_int g11_symm (m := 2) (by norm_num) (by decide +kernel)
  have horb_X : ∀ q ∈ orb11, act11 X11 q ∈ orb11 := by decide +kernel
  have horb_Xinv : ∀ q ∈ orb11, act11 X11_inv q ∈ orb11 := by decide +kernel
  have horb_J : ∀ q ∈ orb11, act11 J11 q ∈ orb11 := by decide +kernel
  refine ⟨X, J, hX, hJ, ?_⟩
  apply congruence_separator_two_reflections g11 g11_symm X11 X11_inv J11 X J hX hXinv hJ hJ2
    Set.univ (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    p11 v11 w11 trivial 2 10 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) pi11 {q | q ∈ orb11} (by decide +kernel)
    (fun r _ hr => by rw [pi11_mulVec_eq X11 (by decide)]; exact horb_X _ hr)
    (fun r _ hr => by rw [pi11_mulVec_eq X11_inv (by decide)]; exact horb_Xinv _ hr)
    (fun r _ hr => by rw [pi11_mulVec_eq J11 (by decide)]; exact horb_J _ hr)
    (fun r _ hrr hpr hJpr hrO => crossing_A1_1_1_3_B2_8 r hrr hpr (by omega) hrO)
    sv sw hsv hsw

private theorem rec11 : ∀ k : Fin 5,
    (∑ j : Fin (k.val + 1), delta11 ⟨j.val, by omega⟩ * q11 ⟨k.val - j.val, by omega⟩) =
      delta11 ⟨k.val, by omega⟩ + negF11 ⟨k.val, by omega⟩ := by decide +kernel

private def S_syl_11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![1, -3, -1, -1, -1],
     ![0,  2, -6,  0,  0],
     ![0,  0,  5, -7,  0],
     ![0,  0,  0,  6, -8],
     ![0,  0,  0,  0,  7] ]

private def Sinv_syl_11 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![210, 315, 420, 525, 630],
     ![  0, 105, 126, 147, 168],
     ![  0,   0,  42,  49,  56],
     ![  0,   0,   0,  35,  40],
     ![  0,   0,   0,   0,  30] ]

private def d_syl_11 : Fin 5 → ℤ := ![2, -10, -60, -84, -112]

/-- **Proposition 6.4 (The group `M₂(3, 5)`, `A1.1.1.3_B2.8`)**:
Lorentzian of signature `(1, 4)`, Zariski dense in `O(Q)`, and unconditionally thin via Lemma 6.1. -/
theorem congruence_barrier_M2_3_5 :
    triple_A1_1_1_3_B2_8.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_B2_8.modelComplexBasis triple_A1_1_1_3_B2_8.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_B2_8.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_B2_8 (cycProdZ [3]) (cycProdZ [8])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) := by
  have hodd : Odd triple_A1_1_1_3_B2_8.d := ⟨2, rfl⟩
  have hΔ : (polyOfVec delta11).map (Int.castRingHom ℝ) = triple_A1_1_1_3_B2_8.delta := by
    have hk2 : triple_A1_1_1_3_B2_8.kappa2 = 1 := by
      simp [triple_A1_1_1_3_B2_8, mkCycTriple, HGM.Triple.kappa2, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.delta, HGM.Triple.g, hk2]
    simp [triple_A1_1_1_3_B2_8, mkCycTriple, cycProdDefect_poly, cycProdR, cyclotomic_8_real,
      polyOfVec, delta11, Fin.sum_univ_succ]
    ring
  have hN : (polyOfVec negF11).map (Int.castRingHom ℝ) = -(triple_A1_1_1_3_B2_8.f.comp (-X)) := by
    have hk1 : triple_A1_1_1_3_B2_8.kappa1 = 3 := by
      simp [triple_A1_1_1_3_B2_8, mkCycTriple, HGM.Triple.kappa1, cycProdDefect_natDegree]; decide
    rw [HGM.Triple.f, hk1]
    simp [triple_A1_1_1_3_B2_8, mkCycTriple, cycProdDefect_poly, cycProdR, Polynomial.cyclotomic_three,
      polyOfVec, negF11, Fin.sum_univ_succ]
    ring
  have hsig : triple_A1_1_1_3_B2_8.HasLorentzSignature 1 :=
    hasLorentzSignature_of_sylvester triple_A1_1_1_3_B2_8 hodd rfl delta11 negF11 q11 hΔ hN rfl rec11
      S_syl_11 Sinv_syl_11 210 (by decide) d_syl_11 (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have hLor : triple_A1_1_1_3_B2_8.Lorentzian :=
    ⟨mkCycTriple_admissible [3] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hodd, hsig, by decide⟩
  have hq1 : triple_A1_1_1_3_B2_8.orthogonalForm triple_A1_1_1_3_B2_8.e (triple_A1_1_1_3_B2_8.system.X triple_A1_1_1_3_B2_8.e) = 3 := by
    have h := orbit_moments_eq triple_A1_1_1_3_B2_8 hodd rfl delta11 negF11 q11 hΔ hN rfl rec11 1 (by decide)
    simpa [q11] using h
  have hδ : 2 < |triple_A1_1_1_3_B2_8.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e triple_A1_1_1_3_B2_8 hodd, hq1]; norm_num
  have hdense := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two triple_A1_1_1_3_B2_8 hodd hδ
  obtain ⟨X, J, hX, hJ, hidx⟩ := prop_6_4_M2_3_5_index
  have hG_nd : (matBilin ℚ g11).Nondegenerate :=
    matBilin_nondegenerate_of_inv (G_inv := g11_inv) (d := 16) (by decide) g11_symm (by decide)
  refine ⟨hLor, hdense, ?_⟩
  exact thin_of_intOrth_JX_index_eq_zero (n := 5) (by decide) triple_A1_1_1_3_B2_8 hodd rfl
    (cycProdZ [3]) (cycProdZ [8])
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)
    hdense g11 hG_nd X11 J11 X J hX hJ hidx 2 1 1 (by decide) (by decide) (by decide)
    B11 delta11 negF11 q11 hΔ hN rfl rfl rec11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PropA1_1_1_3_B2_8

end HGM.Lorentzian.CongruenceBarrier
