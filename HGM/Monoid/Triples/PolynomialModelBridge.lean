import HGM.Monoid.Main
import HGM.Monoid.Products.Cancellation
import HGM.Monoid.Products.TripleProductsFinite
import HGM.Monoid.Products.ProductsFiniteReachable
import HGM.Core.Reversible.RealizationCones

/-! # Polynomial model bridge, Bézout coupling, and cancellation embedding

Formalizes the literal polynomial space `ℝ[x]_{<d}` (`Polynomial.degreeLT ℝ d`) of Sections 2
and 4 of Part I:

1. **Literal Polynomial Model (`SpectralPair.polySystem`)**: Eq. (2.2)–(2.3), Lemma 2.3 (all
   operator identities, explicit inverses `A⁻¹, B⁻¹`, and monomial basis matrices), integer
   preservation for integral triples, response agreement `P.polySystem.response = T.system.response`,
   and `HGM.Triple.polyToModel : degreeLT ℝ T.d ≃ₗ[ℝ] T.ModelSpace`.
2. **Bézout Map (`prop:bezout`)**: `unshearedBezoutMap` is Ψ. Precomposing it with `shearEquiv` gives
   `bezoutMap : ℝ[x]_{<d₁} × ℝ[x]_{<d₂} →ₗ[ℝ] ℝ[x]_{<D}` intertwining all 7 coupled operations,
   exact kernel dimension `dim ker Ψ = deg gcd(q₁, p₂)` (including link to `Cancellation.finrank_boundedKernel`),
   bijectivity iff `gcd(q₁, p₂) = 1`, and exact sheared-vector return formulas (Eq. (4.4)).
3. **Cancellation Embedding (`lem:cancel-embed`)**: `ι_r(v) = (r / r(1)) * v` embedding `ℝ[x]_{<d}`
   into `ℝ[x]_{<D}` and intertwining all 7 operations.
4. **Lift Cones (`cor:lifts`)**: explicit Bézout and unsheared lift cones (`liftBezoutCone` and
   `liftUnshearedCone`) for any finite-order positive base triple, with doubled period `2n` and
   linear separation (`Separated`).
-/

noncomputable section

open Polynomial Finset

namespace HGM.Monoid.PolynomialModelBridge

open HGM HGM.ConeSystems HGM.Coupled

/-! ### 1. Degree-bounded polynomials, spectral pairs, and truncation -/

/-- Helper characterizing `Polynomial.degreeLT ℝ D` by vanishing of coefficients `≥ D`. -/
theorem mem_degreeLT_iff_coeff {D : ℕ} {p : ℝ[X]} :
    p ∈ Polynomial.degreeLT ℝ D ↔ ∀ k : ℕ, D ≤ k → p.coeff k = 0 := by
  rw [Polynomial.mem_degreeLT]
  constructor
  · intro hp k hk
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hp (by exact_mod_cast hk))
  · intro hk
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]
      by_contra hge
      push_neg at hge
      exact (Polynomial.leadingCoeff_ne_zero.mpr hp0) (hk p.natDegree hge)

theorem natDegree_lt_of_mem_degreeLT {D : ℕ} (hD : 0 < D) {v : ℝ[X]}
    (hv : v ∈ Polynomial.degreeLT ℝ D) : v.natDegree < D := by
  by_cases hv0 : v = 0
  · simpa [hv0] using hD
  · exact Nat.cast_lt.mp ((Polynomial.degree_eq_natDegree hv0).symm ▸ (Polynomial.mem_degreeLT.mp hv))

theorem eq_sum_range_of_mem_degreeLT {D : ℕ} {v : ℝ[X]} (hv : v ∈ Polynomial.degreeLT ℝ D) :
    v = ∑ k ∈ Finset.range D, C (v.coeff k) * X ^ k := by
  ext n
  rw [Polynomial.finset_sum_coeff]
  by_cases hn : n < D
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro hm; exfalso; exact hm (Finset.mem_range.mpr hn)
  · rw [mem_degreeLT_iff_coeff.mp hv n (by omega), Finset.sum_eq_zero]
    intro k hk
    have := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

private theorem poly_eq_sum_range (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    p = ∑ k ∈ Finset.range N, C (p.coeff k) * X ^ k :=
  eq_sum_range_of_mem_degreeLT (Polynomial.mem_degreeLT.mpr (by
    by_cases hp0 : p = 0
    · subst hp0; exact WithBot.bot_lt_coe N
    · rw [Polynomial.degree_eq_natDegree hp0]; exact Nat.cast_lt.mpr hN))

theorem mul_mem_degreeLT {D₁ D₂ : ℕ} {v r : ℝ[X]}
    (hv : v ∈ Polynomial.degreeLT ℝ D₁) (hr : r.natDegree ≤ D₂) :
    v * r ∈ Polynomial.degreeLT ℝ (D₁ + D₂) := by
  apply mem_degreeLT_iff_coeff.mpr
  intro k hk
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => v.coeff a * r.coeff b)]
  refine Finset.sum_eq_zero ?_
  intro a _
  by_cases ha1 : D₁ ≤ a
  · rw [mem_degreeLT_iff_coeff.mp hv a ha1, zero_mul]
  · have hb : D₂ < k - a := by omega
    have hr0 : r.coeff (k - a) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hb)
    rw [hr0, mul_zero]

theorem top_coeff_mul_monic {D m : ℕ} {v r : ℝ[X]}
    (hv : v ∈ Polynomial.degreeLT ℝ D) (hD : 0 < D)
    (hr_mon : r.Monic) (hr_deg : r.natDegree = m) :
    (v * r).coeff (D + m - 1) = v.coeff (D - 1) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => v.coeff a * r.coeff b)]
  have hmem : D - 1 ∈ Finset.range (D + m - 1 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (D - 1)]
  · have hsub : D + m - 1 - (D - 1) = m := by omega
    rw [hsub, ← hr_deg, Polynomial.coeff_natDegree, hr_mon.leadingCoeff, mul_one]
  · intro a _ hne
    by_cases ha : D ≤ a
    · rw [mem_degreeLT_iff_coeff.mp hv a ha, zero_mul]
    · have hb : m < D + m - 1 - a := by omega
      have hr0 : r.coeff (D + m - 1 - a) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hr_deg]; exact hb)
      rw [hr0, mul_zero]
  · intro h; exact (h hmem).elim

/-- `x^D v(1/x)` for `v ∈ ℝ[x]_{<D}`, written directly as `∑_{k < D} v_k x^{D - k}`. -/
def revTrunc (D : ℕ) (v : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range D, C (v.coeff k) * X ^ (D - k)

/-- Shifted reversal `x^{D-1} v(1/x) = ∑_{k < D} v_k x^{D - 1 - k}` (lies in `degreeLT ℝ D`). -/
def shiftRevTrunc (D : ℕ) (v : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range D, C (v.coeff k) * X ^ (D - 1 - k)

@[simp] theorem coeff_revTrunc_zero (D : ℕ) (v : ℝ[X]) :
    (revTrunc D v).coeff 0 = 0 := by
  rw [revTrunc, Polynomial.finset_sum_coeff, Finset.sum_eq_zero]
  intro k hk
  have hkD : k < D := Finset.mem_range.mp hk
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

@[simp] theorem coeff_revTrunc_of_le {D i : ℕ} (v : ℝ[X]) (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (revTrunc D v).coeff i = v.coeff (D - i) := by
  rw [revTrunc, Polynomial.finset_sum_coeff, Finset.sum_eq_single (D - i)]
  · rw [Nat.sub_sub_self hiD, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro k hk hne
    have hkD : k < D := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

@[simp] theorem coeff_revTrunc_of_gt {D i : ℕ} (v : ℝ[X]) (hDi : D < i) :
    (revTrunc D v).coeff i = 0 := by
  rw [revTrunc, Polynomial.finset_sum_coeff, Finset.sum_eq_zero]
  intro k hk
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

theorem revTrunc_add (D : ℕ) (u v : ℝ[X]) :
    revTrunc D (u + v) = revTrunc D u + revTrunc D v := by
  unfold revTrunc
  simp_rw [Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

theorem revTrunc_smul (D : ℕ) (r : ℝ) (v : ℝ[X]) :
    revTrunc D (r • v) = r • revTrunc D v := by
  unfold revTrunc
  simp_rw [Polynomial.coeff_smul, smul_eq_mul, map_mul, mul_assoc, ← smul_eq_C_mul,
    ← Finset.smul_sum]

theorem revTrunc_C_mul (D : ℕ) (a : ℝ) (v : ℝ[X]) :
    revTrunc D (C a * v) = C a * revTrunc D v := by
  simpa only [Polynomial.smul_eq_C_mul] using revTrunc_smul D a v

theorem revTrunc_sum (D : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    revTrunc D (∑ i ∈ s, f i) = ∑ i ∈ s, revTrunc D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revTrunc]
  | @insert a s ha ih => rw [Finset.sum_insert ha, revTrunc_add, ih, Finset.sum_insert ha]

@[simp] theorem coeff_shiftRevTrunc_of_lt {D i : ℕ} (v : ℝ[X]) (hi : i < D) :
    (shiftRevTrunc D v).coeff i = v.coeff (D - 1 - i) := by
  rw [shiftRevTrunc, Polynomial.finset_sum_coeff, Finset.sum_eq_single (D - 1 - i)]
  · rw [Nat.sub_sub_self (by omega), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro k hk hne
    have hkD : k < D := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

@[simp] theorem coeff_shiftRevTrunc_of_ge {D i : ℕ} (v : ℝ[X]) (hi : D ≤ i) :
    (shiftRevTrunc D v).coeff i = 0 := by
  rw [shiftRevTrunc, Polynomial.finset_sum_coeff, Finset.sum_eq_zero]
  intro k hk
  have hkD : k < D := Finset.mem_range.mp hk
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

theorem shiftRevTrunc_mem_degreeLT (D : ℕ) (v : ℝ[X]) :
    shiftRevTrunc D v ∈ Polynomial.degreeLT ℝ D := by
  apply mem_degreeLT_iff_coeff.mpr
  intro k hk
  exact coeff_shiftRevTrunc_of_ge v hk

/-- Key shift-reversal identity `x * shiftRevTrunc D v = revTrunc D v`. -/
theorem X_mul_shiftRevTrunc (D : ℕ) (v : ℝ[X]) :
    X * shiftRevTrunc D v = revTrunc D v := by
  ext i
  cases i with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, coeff_revTrunc_zero]
  | succ i =>
    rw [mul_comm, Polynomial.coeff_mul_X]
    by_cases hiD : i < D
    · rw [coeff_shiftRevTrunc_of_lt v hiD, coeff_revTrunc_of_le v (by omega) (by omega)]
      congr 1; omega
    · rw [coeff_shiftRevTrunc_of_ge v (by omega), coeff_revTrunc_of_gt v (by omega)]

theorem eval_one_eq_sum_range {D : ℕ} {v : ℝ[X]} (hv : v ∈ Polynomial.degreeLT ℝ D) :
    v.eval 1 = ∑ k ∈ Finset.range D, v.coeff k := by
  conv_lhs => rw [eq_sum_range_of_mem_degreeLT hv]
  rw [Polynomial.eval_finset_sum]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem eval_one_revTrunc {D : ℕ} {v : ℝ[X]} (hv : v ∈ Polynomial.degreeLT ℝ D) :
    (revTrunc D v).eval 1 = v.eval 1 := by
  unfold revTrunc
  rw [Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  exact (eval_one_eq_sum_range hv).symm

private theorem coeff_rec_of_reverse {m : ℕ} {ν : ℝ} {r : ℝ[X]}
    (hν_sq : ν * ν = 1) (hr_deg : r.natDegree = m) (hr_rec : r.reverse = C ν * r)
    {i : ℕ} (hi : i ≤ m) :
    r.coeff (m - i) = ν * r.coeff i := by
  have h := congrArg (fun p : ℝ[X] => p.coeff (m - i)) hr_rec
  dsimp only at h
  rw [Polynomial.coeff_reverse, hr_deg, Polynomial.revAt_le (Nat.sub_le m i),
    Nat.sub_sub_self hi, Polynomial.coeff_C_mul] at h
  have hmul := congrArg (ν * ·) h
  dsimp only at hmul
  rw [← mul_assoc, hν_sq, one_mul] at hmul
  exact hmul.symm

private theorem revTrunc_X_pow_mul_rec {D m j : ℕ} {ν : ℝ} {r : ℝ[X]}
    (hj : j < D) (hν_sq : ν * ν = 1) (hr_deg : r.natDegree = m) (hr_rec : r.reverse = C ν * r) :
    revTrunc (D + m) (X ^ j * r) = C ν * X ^ (D - j) * r := by
  ext i
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hi0 : i = 0
  · subst hi0
    rw [coeff_revTrunc_zero, if_neg (by omega), mul_zero]
  · by_cases hiDm : i ≤ D + m
    · rw [coeff_revTrunc_of_le _ (by omega) hiDm, Polynomial.coeff_X_pow_mul']
      by_cases h1 : D - j ≤ i
      · rw [if_pos h1]
        by_cases h2 : i ≤ D + m - j
        · rw [if_pos (by omega)]
          have hsub : D + m - i - j = m - (i - (D - j)) := by omega
          rw [hsub, coeff_rec_of_reverse hν_sq hr_deg hr_rec (by omega)]
        · have hr0 : r.coeff (i - (D - j)) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hr_deg]; omega)
          rw [if_neg (by omega), hr0, mul_zero]
      · rw [if_neg h1, mul_zero]
        by_cases h2 : j ≤ D + m - i
        · have hr0 : r.coeff (D + m - i - j) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hr_deg]; omega)
          rw [if_pos h2, hr0]
        · rw [if_neg h2]
    · rw [coeff_revTrunc_of_gt _ (by omega)]
      by_cases h1 : D - j ≤ i
      · have hr0 : r.coeff (i - (D - j)) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hr_deg]; omega)
        rw [if_pos h1, hr0, mul_zero]
      · rw [if_neg h1, mul_zero]

theorem revTrunc_mul_of_rec {D m : ℕ} {ν : ℝ} {r v : ℝ[X]}
    (hv : v ∈ Polynomial.degreeLT ℝ D) (hν_sq : ν * ν = 1)
    (hr_deg : r.natDegree = m) (hr_rec : r.reverse = C ν * r) :
    revTrunc (D + m) (v * r) = C ν * revTrunc D v * r := by
  conv_lhs => rw [eq_sum_range_of_mem_degreeLT hv, Finset.sum_mul, revTrunc_sum]
  have hstep : ∀ k ∈ Finset.range D,
      revTrunc (D + m) (C (v.coeff k) * X ^ k * r) = C ν * (C (v.coeff k) * X ^ (D - k)) * r := by
    intro k hk
    have hkD : k < D := Finset.mem_range.mp hk
    rw [mul_assoc, revTrunc_C_mul, revTrunc_X_pow_mul_rec hkD hν_sq hr_deg hr_rec]
    ring
  rw [Finset.sum_congr rfl hstep]
  unfold revTrunc
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Monomial basis `(1, x, ..., x^{D-1})` of `Polynomial.degreeLT ℝ D`. -/
def monomialBasis (D : ℕ) : Module.Basis (Fin D) ℝ (Polynomial.degreeLT ℝ D) :=
  Module.Basis.ofEquivFun
    { toFun := fun v i => (v : ℝ[X]).coeff i.val
      invFun := fun f => ⟨∑ i : Fin D, C (f i) * X ^ i.val, by
        apply mem_degreeLT_iff_coeff.mpr
        intro k hk
        rw [Polynomial.finset_sum_coeff, Finset.sum_eq_zero]
        intro i _
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]⟩
      left_inv := fun v => by
        apply Subtype.ext
        ext k
        rw [Polynomial.finset_sum_coeff]
        by_cases hk : k < D
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hne
            have hval : i.val ≠ k := fun h => hne (Fin.ext h)
            rw [Polynomial.coeff_C_mul_X_pow, if_neg hval.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_zero, mem_degreeLT_iff_coeff.mp v.property k (by omega)]
          intro i _
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      right_inv := fun f => by
        ext i
        dsimp only
        rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          have hval : i.val ≠ j.val := fun h => hne (Fin.ext h).symm
          rw [Polynomial.coeff_C_mul_X_pow, if_neg hval]
        · intro h; exact (h (Finset.mem_univ _)).elim
      map_add' := fun u v => by ext i; simp
      map_smul' := fun r v => by ext i; simp }

theorem finrank_degreeLT (D : ℕ) :
    Module.finrank ℝ (Polynomial.degreeLT ℝ D) = D := by
  rw [(monomialBasis D).repr.finrank_eq, Module.finrank_finsupp_self, Fintype.card_fin]

@[simp] theorem monomialBasis_apply {D : ℕ} (i : Fin D) :
    ((monomialBasis D i : Polynomial.degreeLT ℝ D) : ℝ[X]) = X ^ i.val := by
  ext k
  by_cases hk : k < D
  · have hk' : (monomialBasis D).repr (monomialBasis D i) ⟨k, hk⟩ =
        (((monomialBasis D i : Polynomial.degreeLT ℝ D) : ℝ[X]).coeff k) :=
      Module.Basis.ofEquivFun_repr_apply _ _ _
    rw [(monomialBasis D).repr_self i, Finsupp.single_apply] at hk'
    rw [← hk', Polynomial.coeff_X_pow]
    by_cases hki : k = i.val
    · have hi' : i = ⟨k, hk⟩ := Fin.ext hki.symm
      rw [if_pos hi', if_pos hki]
    · have hi' : i ≠ ⟨k, hk⟩ := fun h => hki (congrArg Fin.val h).symm
      rw [if_neg hi', if_neg hki]
  · rw [mem_degreeLT_iff_coeff.mp (monomialBasis D i).property k (by omega),
      Polynomial.coeff_X_pow, if_neg (by omega)]

/-- A monic reciprocal spectral pair `(f, g, ν)` of degree `D ≥ 1`, without assuming
coprimality of `(f, g)` (so uncancelled product pairs `(f₁ f₂, g₁ g₂, d₁ + d₂)` qualify). -/
structure SpectralPair (D : ℕ) where
  f : ℝ[X]
  g : ℝ[X]
  ν : ℝ
  ν_eq_pow : ν = (-1 : ℝ) ^ D
  hd_pos : 0 < D
  f_monic : f.Monic
  g_monic : g.Monic
  f_deg : f.natDegree = D
  g_deg : g.natDegree = D
  f_rec : f.reverse = C ν * f
  g_rec : g.reverse = g
  f_at_one : f.eval 1 = 0
  g_at_one : g.eval 1 ≠ 0

namespace SpectralPair

variable {D : ℕ} (P : SpectralPair D)

theorem ν_sq : P.ν * P.ν = 1 := by
  rw [P.ν_eq_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem f_ne_zero : P.f ≠ 0 := P.f_monic.ne_zero
theorem g_ne_zero : P.g ≠ 0 := P.g_monic.ne_zero

theorem ν_eq_one_or_neg_one : P.ν = 1 ∨ P.ν = -1 := by
  have h : (P.ν - 1) * (P.ν + 1) = 0 := by nlinarith [P.ν_sq]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

theorem coeff_f_rec {i : ℕ} (hi : i ≤ D) : P.f.coeff (D - i) = P.ν * P.f.coeff i :=
  coeff_rec_of_reverse P.ν_sq P.f_deg P.f_rec hi

theorem coeff_g_rec {i : ℕ} (hi : i ≤ D) : P.g.coeff (D - i) = P.g.coeff i := by
  have h := coeff_rec_of_reverse (one_mul 1) P.g_deg (by simpa using P.g_rec) hi
  simpa using h

@[simp] theorem g_coeff_top : P.g.coeff D = 1 := by
  calc
    P.g.coeff D = P.g.coeff P.g.natDegree := by rw [P.g_deg]
    _ = 1 := by rw [Polynomial.coeff_natDegree, P.g_monic.leadingCoeff]

@[simp] theorem f_coeff_top : P.f.coeff D = 1 := by
  calc
    P.f.coeff D = P.f.coeff P.f.natDegree := by rw [P.f_deg]
    _ = 1 := by rw [Polynomial.coeff_natDegree, P.f_monic.leadingCoeff]

@[simp] theorem g_coeff_zero : P.g.coeff 0 = 1 := by
  have h := P.coeff_g_rec (Nat.zero_le D)
  rw [Nat.sub_zero, P.g_coeff_top] at h
  exact h.symm

@[simp] theorem f_coeff_zero : P.f.coeff 0 = P.ν := by
  have h := P.coeff_f_rec (Nat.zero_le D)
  rw [Nat.sub_zero, P.f_coeff_top] at h
  have hmul := congrArg (P.ν * ·) h
  dsimp only at hmul
  rw [mul_one, ← mul_assoc, P.ν_sq, one_mul] at hmul
  exact hmul.symm

/-- Recurrence denominator `Δ(t) = g(-t)`. -/
def delta : ℝ[X] := P.g.comp (-X)

theorem delta_natDegree : P.delta.natDegree = D := by
  rw [delta, Polynomial.natDegree_comp, P.g_deg, Polynomial.natDegree_neg, Polynomial.natDegree_X,
    mul_one]

@[simp] theorem delta_coeff_zero : P.delta.coeff 0 = 1 := by
  rw [delta, HGM.coeff_comp_neg_X_real]
  simp [P.g_coeff_zero]

theorem delta_ne_zero : P.delta ≠ 0 := by
  intro h
  have h0 := P.delta_coeff_zero
  rw [h, Polynomial.coeff_zero] at h0
  exact zero_ne_one h0

theorem delta_coeff_rec {i : ℕ} (hi : i ≤ D) :
    P.delta.coeff (D - i) = P.ν * P.delta.coeff i := by
  rw [delta, HGM.coeff_comp_neg_X_real, HGM.coeff_comp_neg_X_real,
    P.coeff_g_rec hi, P.ν_eq_pow]
  have hpow : (-1 : ℝ) ^ (D - i) = (-1 : ℝ) ^ D * (-1 : ℝ) ^ i := by
    calc
      (-1 : ℝ) ^ (D - i) = (-1 : ℝ) ^ (D - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℝ) ^ (D - i + i) * (-1 : ℝ) ^ i := by rw [pow_add]; ring
      _ = (-1 : ℝ) ^ D * (-1 : ℝ) ^ i := by rw [Nat.sub_add_cancel hi]
  rw [hpow]
  ring

/-- Product pair `(f₁f₂, g₁g₂, ν₁ν₂)` on `d₁ + d₂`, without cancelling common factors. -/
def productPair {D₁ D₂ : ℕ} (P₁ : SpectralPair D₁) (P₂ : SpectralPair D₂) :
    SpectralPair (D₁ + D₂) where
  f := P₁.f * P₂.f
  g := P₁.g * P₂.g
  ν := P₁.ν * P₂.ν
  ν_eq_pow := by rw [P₁.ν_eq_pow, P₂.ν_eq_pow, pow_add]
  hd_pos := Nat.add_pos_left P₁.hd_pos D₂
  f_monic := P₁.f_monic.mul P₂.f_monic
  g_monic := P₁.g_monic.mul P₂.g_monic
  f_deg := by rw [Polynomial.natDegree_mul P₁.f_ne_zero P₂.f_ne_zero, P₁.f_deg, P₂.f_deg]
  g_deg := by rw [Polynomial.natDegree_mul P₁.g_ne_zero P₂.g_ne_zero, P₁.g_deg, P₂.g_deg]
  f_rec := by
    rw [Polynomial.reverse_mul_of_domain, P₁.f_rec, P₂.f_rec, Polynomial.C_mul]
    ring
  g_rec := by
    rw [Polynomial.reverse_mul_of_domain, P₁.g_rec, P₂.g_rec]
  f_at_one := by simp [P₁.f_at_one]
  g_at_one := by simp [P₁.g_at_one, P₂.g_at_one]

/-! ### 2. Literal operators, Lemma 2.3, and `RankOneSystem (degreeLT ℝ D)` -/

private theorem mul_X_sub_top_mem (hd : 0 < D) {M : ℝ[X]}
    (hM_mon : M.Monic) (hM_deg : M.natDegree = D)
    {v : ℝ[X]} (hv : v ∈ Polynomial.degreeLT ℝ D) :
    X * v - C (v.coeff (D - 1)) * M ∈ Polynomial.degreeLT ℝ D := by
  apply mem_degreeLT_iff_coeff.mpr
  intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hM_top : M.coeff D = 1 := by
    calc
      M.coeff D = M.coeff M.natDegree := by rw [hM_deg]
      _ = 1 := by rw [Polynomial.coeff_natDegree, hM_mon.leadingCoeff]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · have hXv : (X * v).coeff D = v.coeff (D - 1) := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, mul_comm X v, Polynomial.coeff_mul_X]
    rw [hXv, hM_top, mul_one, sub_self]
  · have hXv : (X * v).coeff k = 0 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, mul_comm X v, Polynomial.coeff_mul_X]
      exact mem_degreeLT_iff_coeff.mp hv (k - 1) (by omega)
    have hM0 : M.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hM_deg]; exact hgt)
    rw [hXv, hM0, mul_zero, sub_zero]

private theorem reflect_sub_const_mem {v : ℝ[X]} (_hv : v ∈ Polynomial.degreeLT ℝ D) :
    revTrunc D v - C (v.coeff 0) * P.g ∈ Polynomial.degreeLT ℝ D := by
  have hd := P.hd_pos
  apply mem_degreeLT_iff_coeff.mpr
  intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [coeff_revTrunc_of_le v hd (le_refl D), Nat.sub_self, P.g_coeff_top, mul_one, sub_self]
  · have hg0 : P.g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P.g_deg]; exact hgt)
    rw [coeff_revTrunc_of_gt v hgt, hg0, mul_zero, sub_zero]

/-- Multiplication by `x` modulo `f`: `A v = x v - v_{D-1} f`. -/
def polyA : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toFun v := ⟨X * (v : ℝ[X]) - C ((v : ℝ[X]).coeff (D - 1)) * P.f,
    mul_X_sub_top_mem P.hd_pos P.f_monic P.f_deg v.property⟩
  map_add' u v := by apply Subtype.ext; simp [mul_add]; ring
  map_smul' r v := by apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]; ring

/-- Multiplication by `x` modulo `g`: `B v = x v - v_{D-1} g`. -/
def polyB : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toFun v := ⟨X * (v : ℝ[X]) - C ((v : ℝ[X]).coeff (D - 1)) * P.g,
    mul_X_sub_top_mem P.hd_pos P.g_monic P.g_deg v.property⟩
  map_add' u v := by apply Subtype.ext; simp [mul_add]; ring
  map_smul' r v := by apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]; ring

/-- Negated shift `X = -B`. -/
def polyXMap : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D := -P.polyB

/-- Reversal `E v = x^D v(1/x) - v_0 g`. -/
def polyE : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toFun v := ⟨revTrunc D (v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g,
    P.reflect_sub_const_mem v.property⟩
  map_add' u v := by apply Subtype.ext; simp [revTrunc_add]; ring
  map_smul' r v := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Polynomial.smul_eq_C_mul, revTrunc_C_mul,
      Polynomial.coeff_C_mul, Polynomial.C_mul]
    ring

/-- Explicit inverse `A⁻¹ v = (v - ν v₀ f) / x`. -/
def polyA_inv : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toFun v := ⟨Polynomial.divX ((v : ℝ[X]) - C (P.ν * (v : ℝ[X]).coeff 0) * P.f), by
    apply mem_degreeLT_iff_coeff.mpr
    intro k hk
    have hf0 : P.f.coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P.f_deg]; omega)
    rw [Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      mem_degreeLT_iff_coeff.mp v.property (k + 1) (by omega), hf0, mul_zero, sub_zero]⟩
  map_add' u v := by
    apply Subtype.ext
    ext k
    simp only [Submodule.coe_add, Polynomial.coeff_divX, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  map_smul' r v := by
    apply Subtype.ext
    ext k
    simp only [SetLike.val_smul, Polynomial.coeff_divX, Polynomial.coeff_sub,
      Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_C_mul, RingHom.id_apply]
    ring

/-- Explicit inverse `B⁻¹ v = (v - v₀ g) / x`. -/
def polyB_inv : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toFun v := ⟨Polynomial.divX ((v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g), by
    apply mem_degreeLT_iff_coeff.mpr
    intro k hk
    have hg0 : P.g.coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P.g_deg]; omega)
    rw [Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      mem_degreeLT_iff_coeff.mp v.property (k + 1) (by omega), hg0, mul_zero, sub_zero]⟩
  map_add' u v := by
    apply Subtype.ext
    ext k
    simp only [Submodule.coe_add, Polynomial.coeff_divX, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  map_smul' r v := by
    apply Subtype.ext
    ext k
    simp only [SetLike.val_smul, Polynomial.coeff_divX, Polynomial.coeff_sub,
      Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_C_mul, RingHom.id_apply]
    ring

/-- Explicit inverse `X⁻¹ = -B⁻¹`. -/
def polyX_inv : Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ D := -P.polyB_inv

@[simp] theorem polyA_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyA v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      X * (v : ℝ[X]) - C ((v : ℝ[X]).coeff (D - 1)) * P.f := rfl

@[simp] theorem polyB_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyB v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      X * (v : ℝ[X]) - C ((v : ℝ[X]).coeff (D - 1)) * P.g := rfl

@[simp] theorem polyXMap_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyXMap v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      C ((v : ℝ[X]).coeff (D - 1)) * P.g - X * (v : ℝ[X]) := by
  change -((P.polyB v : Polynomial.degreeLT ℝ D) : ℝ[X]) = _
  rw [polyB_val]
  ring

@[simp] theorem polyE_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyE v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      revTrunc D (v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g := rfl

@[simp] theorem polyA_inv_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyA_inv v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      Polynomial.divX ((v : ℝ[X]) - C (P.ν * (v : ℝ[X]).coeff 0) * P.f) := rfl

@[simp] theorem polyB_inv_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyB_inv v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      Polynomial.divX ((v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g) := rfl

@[simp] theorem polyX_inv_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polyX_inv v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      -Polynomial.divX ((v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g) := rfl

@[simp] theorem polyB_coeff_zero (v : Polynomial.degreeLT ℝ D) :
    ((P.polyB v : Polynomial.degreeLT ℝ D) : ℝ[X]).coeff 0 = -(v : ℝ[X]).coeff (D - 1) := by
  simp [polyB_val, P.g_coeff_zero]

@[simp] theorem polyA_coeff_zero (v : Polynomial.degreeLT ℝ D) :
    ((P.polyA v : Polynomial.degreeLT ℝ D) : ℝ[X]).coeff 0 = -P.ν * (v : ℝ[X]).coeff (D - 1) := by
  simp only [polyA_val, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
    P.f_coeff_zero, zero_sub]
  ring

@[simp] theorem polyE_coeff_zero (v : Polynomial.degreeLT ℝ D) :
    ((P.polyE v : Polynomial.degreeLT ℝ D) : ℝ[X]).coeff 0 = -(v : ℝ[X]).coeff 0 := by
  simp [polyE_val, P.g_coeff_zero]

theorem polyA_inv_comp (v : Polynomial.degreeLT ℝ D) : P.polyA_inv (P.polyA v) = v := by
  apply Subtype.ext
  ext k
  rw [polyA_inv_val, Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    P.polyA_coeff_zero, P.polyA_val, Polynomial.coeff_sub, mul_comm X (v : ℝ[X]),
    Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
  have h : P.ν * (-P.ν * (v : ℝ[X]).coeff (D - 1)) = -(v : ℝ[X]).coeff (D - 1) := by
    calc
      P.ν * (-P.ν * (v : ℝ[X]).coeff (D - 1))
        = -(P.ν * P.ν) * (v : ℝ[X]).coeff (D - 1) := by ring
      _ = -(v : ℝ[X]).coeff (D - 1) := by rw [P.ν_sq]; ring
  rw [h]
  ring

theorem polyA_comp_inv (v : Polynomial.degreeLT ℝ D) : P.polyA (P.polyA_inv v) = v := by
  have hd := P.hd_pos
  apply Subtype.ext
  ext k
  rw [polyA_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyA_inv_val,
    Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hD : D - 1 + 1 = D := by omega
  rw [hD, mem_degreeLT_iff_coeff.mp v.property D (le_refl D), P.f_coeff_top, mul_one, zero_sub]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, P.f_coeff_zero, zero_sub]
    calc
      -(-(P.ν * (v : ℝ[X]).coeff 0) * P.ν)
        = (P.ν * P.ν) * (v : ℝ[X]).coeff 0 := by ring
      _ = (v : ℝ[X]).coeff 0 := by rw [P.ν_sq, one_mul]
  | succ k =>
    rw [mul_comm X _, Polynomial.coeff_mul_X, Polynomial.coeff_divX, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    ring

theorem polyB_inv_comp (v : Polynomial.degreeLT ℝ D) : P.polyB_inv (P.polyB v) = v := by
  apply Subtype.ext
  ext k
  rw [polyB_inv_val, Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    P.polyB_coeff_zero, P.polyB_val, Polynomial.coeff_sub, mul_comm X (v : ℝ[X]),
    Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
  ring

theorem polyB_comp_inv (v : Polynomial.degreeLT ℝ D) : P.polyB (P.polyB_inv v) = v := by
  have hd := P.hd_pos
  apply Subtype.ext
  ext k
  rw [polyB_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul, polyB_inv_val,
    Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  have hD : D - 1 + 1 = D := by omega
  rw [hD, mem_degreeLT_iff_coeff.mp v.property D (le_refl D), P.g_coeff_top, mul_one, zero_sub]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, P.g_coeff_zero]
    ring
  | succ k =>
    rw [mul_comm X _, Polynomial.coeff_mul_X, Polynomial.coeff_divX, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    ring

theorem polyX_inv_comp (v : Polynomial.degreeLT ℝ D) : P.polyX_inv (P.polyXMap v) = v := by
  change -P.polyB_inv (-P.polyB v) = v
  rw [map_neg, P.polyB_inv_comp, neg_neg]

theorem polyX_comp_inv (v : Polynomial.degreeLT ℝ D) : P.polyXMap (P.polyX_inv v) = v := by
  change -P.polyB (-P.polyB_inv v) = v
  rw [map_neg, P.polyB_comp_inv, neg_neg]

theorem polyE_involutive (v : Polynomial.degreeLT ℝ D) : P.polyE (P.polyE v) = v := by
  have hd := P.hd_pos
  apply Subtype.ext
  ext i
  by_cases hiD : D ≤ i
  · rw [mem_degreeLT_iff_coeff.mp (P.polyE (P.polyE v)).property i hiD,
      mem_degreeLT_iff_coeff.mp v.property i hiD]
  · cases i with
    | zero =>
      simp [polyE_val, P.g_coeff_zero]
    | succ i =>
      rw [polyE_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul, P.polyE_coeff_zero,
        coeff_revTrunc_of_le _ (by omega) (by omega), polyE_val, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, coeff_revTrunc_of_le _ (by omega) (by omega),
        Nat.sub_sub_self (by omega), P.coeff_g_rec (by omega)]
      ring

theorem polyE_polyB_eq_shiftRevTrunc (v : Polynomial.degreeLT ℝ D) :
    ((P.polyE (P.polyB v) : Polynomial.degreeLT ℝ D) : ℝ[X]) = shiftRevTrunc D (v : ℝ[X]) := by
  have hd := P.hd_pos
  ext i
  by_cases hiD : D ≤ i
  · rw [mem_degreeLT_iff_coeff.mp (P.polyE (P.polyB v)).property i hiD,
      coeff_shiftRevTrunc_of_ge _ hiD]
  · cases i with
    | zero =>
      rw [polyE_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_revTrunc_zero,
        P.polyB_coeff_zero, P.g_coeff_zero, coeff_shiftRevTrunc_of_lt _ hd]
      simp
    | succ i =>
      rw [polyE_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul, P.polyB_coeff_zero,
        coeff_revTrunc_of_le _ (by omega) (by omega), polyB_val, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, coeff_shiftRevTrunc_of_lt _ (by omega)]
      have hpred : D - (i + 1) = (D - 1 - (i + 1)) + 1 := by omega
      rw [hpred, mul_comm X _, Polynomial.coeff_mul_X, ← hpred, P.coeff_g_rec (by omega)]
      ring

theorem polyB_inv_polyE_eq_shiftRevTrunc (v : Polynomial.degreeLT ℝ D) :
    ((P.polyB_inv (P.polyE v) : Polynomial.degreeLT ℝ D) : ℝ[X]) = shiftRevTrunc D (v : ℝ[X]) := by
  ext k
  rw [polyB_inv_val, Polynomial.coeff_divX, P.polyE_coeff_zero, polyE_val]
  have hsimp : revTrunc D (v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g -
      C (-(v : ℝ[X]).coeff 0) * P.g = revTrunc D (v : ℝ[X]) := by
    rw [Polynomial.C_neg]; ring
  rw [hsimp, ← X_mul_shiftRevTrunc D (v : ℝ[X]), mul_comm X _, Polynomial.coeff_mul_X]

theorem polyE_polyB (v : Polynomial.degreeLT ℝ D) :
    P.polyE (P.polyB v) = P.polyB_inv (P.polyE v) := by
  apply Subtype.ext
  rw [P.polyE_polyB_eq_shiftRevTrunc, P.polyB_inv_polyE_eq_shiftRevTrunc]

theorem polyE_polyX (v : Polynomial.degreeLT ℝ D) :
    P.polyE (P.polyXMap v) = P.polyX_inv (P.polyE v) := by
  change P.polyE (-P.polyB v) = -P.polyB_inv (P.polyE v)
  rw [map_neg, P.polyE_polyB]

/-- Distinguished vector `e = (g - f) / g(1)`. -/
def poly_e : Polynomial.degreeLT ℝ D :=
  ⟨C (P.g.eval 1)⁻¹ * (P.g - P.f), by
    apply mem_degreeLT_iff_coeff.mpr
    intro k hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [P.g_coeff_top, P.f_coeff_top, sub_self, mul_zero]
    · have hg0 : P.g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P.g_deg]; exact hgt)
      have hf0 : P.f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P.f_deg]; exact hgt)
      rw [hg0, hf0, sub_zero, mul_zero]⟩

@[simp] theorem poly_e_val :
    ((P.poly_e : Polynomial.degreeLT ℝ D) : ℝ[X]) = C (P.g.eval 1)⁻¹ * (P.g - P.f) := rfl

@[simp] theorem poly_e_coeff_zero :
    ((P.poly_e : Polynomial.degreeLT ℝ D) : ℝ[X]).coeff 0 = (P.g.eval 1)⁻¹ * (1 - P.ν) := by
  simp [poly_e_val, P.g_coeff_zero, P.f_coeff_zero]

/-- Observation functional `c(v) = v(1)` as a `Module.Dual`. -/
def poly_cDual (D : ℕ) : Module.Dual ℝ (Polynomial.degreeLT ℝ D) where
  toFun v := (v : ℝ[X]).eval 1
  map_add' u v := by simp
  map_smul' r v := by simp [Polynomial.smul_eq_C_mul]

private theorem poly_cDual_e : poly_cDual D P.poly_e = 1 := by
  change ((P.poly_e : Polynomial.degreeLT ℝ D) : ℝ[X]).eval 1 = 1
  rw [poly_e_val, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    P.f_at_one, sub_zero, inv_mul_cancel₀ P.g_at_one]

theorem polyE_e : P.polyE P.poly_e = P.ν • P.poly_e := by
  have hd := P.hd_pos
  apply Subtype.ext
  ext i
  rw [SetLike.val_smul, Polynomial.coeff_smul, smul_eq_mul]
  by_cases hiD : D ≤ i
  · rw [mem_degreeLT_iff_coeff.mp (P.polyE P.poly_e).property i hiD,
      mem_degreeLT_iff_coeff.mp P.poly_e.property i hiD, mul_zero]
  · cases i with
    | zero =>
      rw [P.polyE_coeff_zero, P.poly_e_coeff_zero]
      calc
        -((P.g.eval 1)⁻¹ * (1 - P.ν))
          = (P.g.eval 1)⁻¹ * (P.ν - 1) := by ring
        _ = (P.g.eval 1)⁻¹ * (P.ν - P.ν * P.ν) := by rw [P.ν_sq]
        _ = P.ν * ((P.g.eval 1)⁻¹ * (1 - P.ν)) := by ring
    | succ i =>
      rw [polyE_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        coeff_revTrunc_of_le _ (by omega) (by omega), P.poly_e_coeff_zero,
        poly_e_val, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        P.coeff_g_rec (by omega), P.coeff_f_rec (by omega)]
      calc
        (P.g.eval 1)⁻¹ * (P.g.coeff (i + 1) - P.ν * P.f.coeff (i + 1)) -
            (P.g.eval 1)⁻¹ * (1 - P.ν) * P.g.coeff (i + 1)
          = (P.g.eval 1)⁻¹ * (P.ν * P.g.coeff (i + 1) - P.ν * P.f.coeff (i + 1)) := by ring
        _ = P.ν * ((P.g.eval 1)⁻¹ * (P.g.coeff (i + 1) - P.f.coeff (i + 1))) := by ring

private theorem poly_cDual_E (v : Polynomial.degreeLT ℝ D) :
    poly_cDual D (P.polyE v) = -poly_cDual D (P.polyX_inv v) := by
  change ((P.polyE v : Polynomial.degreeLT ℝ D) : ℝ[X]).eval 1 =
    -((P.polyX_inv v : Polynomial.degreeLT ℝ D) : ℝ[X]).eval 1
  rw [polyE_val, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    eval_one_revTrunc v.property, polyX_inv_val, Polynomial.eval_neg]
  have h0 : ((v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g).coeff 0 = 0 := by
    simp [P.g_coeff_zero]
  have hmulX : X * Polynomial.divX ((v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g) =
      (v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * P.g := by
    ext k
    cases k with
    | zero => rw [Polynomial.coeff_X_mul_zero, h0]
    | succ k => rw [mul_comm X _, Polynomial.coeff_mul_X, Polynomial.coeff_divX]
  have hev := congrArg (Polynomial.eval (1 : ℝ)) hmulX
  rw [Polynomial.eval_mul, Polynomial.eval_X, one_mul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C] at hev
  linarith

/-- Linear equivalence `polyXEquiv` for `polyXMap`. -/
def polyXEquiv : Polynomial.degreeLT ℝ D ≃ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toLinearMap := P.polyXMap
  invFun := P.polyX_inv
  left_inv := P.polyX_inv_comp
  right_inv := P.polyX_comp_inv

/-- Linear equivalence `polyEEquiv` for `polyE`. -/
def polyEEquiv : Polynomial.degreeLT ℝ D ≃ₗ[ℝ] Polynomial.degreeLT ℝ D where
  toLinearMap := P.polyE
  invFun := P.polyE
  left_inv := P.polyE_involutive
  right_inv := P.polyE_involutive

/-- The literal `RankOneSystem (degreeLT ℝ D)` associated to `P : SpectralPair D` (Eq. (2.2)–(2.3)). -/
def polySystem : RankOneSystem (Polynomial.degreeLT ℝ D) where
  ν := P.ν
  ν_sq := P.ν_sq
  X := P.polyXEquiv
  E := P.polyEEquiv
  e := P.poly_e
  c := poly_cDual D
  E_involutive := P.polyE_involutive
  reverse v := by
    change P.polyE (P.polyXMap (P.polyE v)) = P.polyX_inv v
    rw [P.polyE_polyX, P.polyE_involutive]
  c_E := P.poly_cDual_E
  c_e := P.poly_cDual_e
  E_e := P.polyE_e

@[simp] theorem polySystem_ν : P.polySystem.ν = P.ν := rfl
@[simp] theorem polySystem_e : P.polySystem.e = P.poly_e := rfl
@[simp] theorem polySystem_c_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.c v = (v : ℝ[X]).eval 1 := rfl
@[simp] theorem polySystem_X_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.X v = P.polyXMap v := rfl
@[simp] theorem polySystem_X_symm_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.X.symm v = P.polyX_inv v := rfl
@[simp] theorem polySystem_E_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.E v = P.polyE v := rfl
@[simp] theorem polySystem_B_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.B v = P.polyB v := by
  apply Subtype.ext
  change ((-(P.polyXMap v) : Polynomial.degreeLT ℝ D) : ℝ[X]) = _
  rw [Submodule.coe_neg, polyXMap_val, polyB_val]
  ring

@[simp] theorem polySystem_h_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.h v = (v : ℝ[X]).coeff 0 * P.g.eval 1 - (v : ℝ[X]).eval 1 := by
  rw [RankOneSystem.h_eq_neg_c_E, polySystem_E_apply, polySystem_c_apply, polyE_val,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_one_revTrunc v.property]
  ring

@[simp] theorem polySystem_μ_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.μ v = (v : ℝ[X]).coeff 0 * P.g.eval 1 := by
  rw [RankOneSystem.μ_apply, polySystem_h_apply, polySystem_c_apply]
  ring

@[simp] theorem polySystem_φ_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.φ v = -((v : ℝ[X]).coeff 0 * P.g.eval 1) := by
  change -(P.polySystem.c v + P.polySystem.h v) = _
  rw [polySystem_c_apply, polySystem_h_apply]
  ring

@[simp] theorem polySystem_U_val (v : Polynomial.degreeLT ℝ D) :
    ((P.polySystem.U v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      (v : ℝ[X]) - C ((v : ℝ[X]).coeff 0) * (P.g - P.f) := by
  rw [RankOneSystem.U_apply, Submodule.coe_add, SetLike.val_smul, Polynomial.smul_eq_C_mul,
    polySystem_φ_apply, polySystem_e, poly_e_val, ← mul_assoc, ← C_mul]
  have hmul : -((v : ℝ[X]).coeff 0 * P.g.eval 1) * (P.g.eval 1)⁻¹ = -(v : ℝ[X]).coeff 0 := by
    calc
      -((v : ℝ[X]).coeff 0 * P.g.eval 1) * (P.g.eval 1)⁻¹
        = -(v : ℝ[X]).coeff 0 * (P.g.eval 1 * (P.g.eval 1)⁻¹) := by ring
      _ = -(v : ℝ[X]).coeff 0 := by rw [mul_inv_cancel₀ P.g_at_one, mul_one]
  rw [hmul, Polynomial.C_neg, neg_mul, ← sub_eq_add_neg]

@[simp] theorem polySystem_A_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.A v = P.polyA v := by
  apply Subtype.ext
  simp only [RankOneSystem.A_apply, Submodule.coe_neg, P.polySystem_U_val, polySystem_X_apply,
    polyXMap_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul, P.g_coeff_zero,
    Polynomial.coeff_X_mul_zero, sub_zero, mul_one, polyA_val]
  ring

theorem polySystem_A_symm_apply (v : Polynomial.degreeLT ℝ D) :
    P.polySystem.A.symm v = P.polyA_inv v := by
  apply P.polySystem.A.injective
  rw [P.polySystem.A.apply_symm_apply, polySystem_A_apply, polyA_comp_inv]

/-- Lemma 2.3 monomial basis action for `polyB` (shift companion matrix). -/
theorem polyB_monomialBasis {i : Fin D} :
    ((P.polyB (monomialBasis D i) : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      if i.val + 1 < D then X ^ (i.val + 1) else X ^ D - P.g := by
  rw [polyB_val, monomialBasis_apply, Polynomial.coeff_X_pow]
  by_cases hi : i.val + 1 < D
  · rw [if_pos hi, if_neg (by omega), map_zero, zero_mul, sub_zero, pow_succ']
  · have heq : i.val = D - 1 := by omega
    rw [if_neg hi, if_pos heq.symm, map_one, one_mul, heq, ← pow_succ', show D - 1 + 1 = D by omega]

/-- Lemma 2.3 monomial basis action for `polyA` (companion matrix). -/
theorem polyA_monomialBasis {i : Fin D} :
    ((P.polyA (monomialBasis D i) : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      if i.val + 1 < D then X ^ (i.val + 1) else X ^ D - P.f := by
  rw [polyA_val, monomialBasis_apply, Polynomial.coeff_X_pow]
  by_cases hi : i.val + 1 < D
  · rw [if_pos hi, if_neg (by omega), map_zero, zero_mul, sub_zero, pow_succ']
  · have heq : i.val = D - 1 := by omega
    rw [if_neg hi, if_pos heq.symm, map_one, one_mul, heq, ← pow_succ', show D - 1 + 1 = D by omega]

/-- Lemma 2.3 monomial basis action for `polyE`. -/
theorem polyE_monomialBasis {i : Fin D} :
    ((P.polyE (monomialBasis D i) : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      if i.val = 0 then X ^ D - P.g else X ^ (D - i.val) := by
  rw [polyE_val, monomialBasis_apply, Polynomial.coeff_X_pow]
  have hrev : revTrunc D (X ^ i.val) = X ^ (D - i.val) := by
    unfold revTrunc
    rw [Finset.sum_eq_single i.val]
    · simp
    · intro k _ hne; simp [Polynomial.coeff_X_pow, hne]
    · intro h; exfalso; exact h (Finset.mem_range.mpr i.isLt)
  rw [hrev]
  by_cases h0 : i.val = 0
  · simp [h0]
  · simp [h0, Ne.symm h0]

@[simp] theorem polySystem_c_monomialBasis (i : Fin D) :
    P.polySystem.c (monomialBasis D i) = 1 := by
  simp [monomialBasis_apply]

@[simp] theorem polySystem_μ_monomialBasis (i : Fin D) :
    P.polySystem.μ (monomialBasis D i) = if i.val = 0 then P.g.eval 1 else 0 := by
  rw [polySystem_μ_apply, monomialBasis_apply, Polynomial.coeff_X_pow]
  by_cases h : i.val = 0
  · rw [if_pos h, if_pos h.symm, one_mul]
  · rw [if_neg h, if_neg (Ne.symm h), zero_mul]

/-! ### 2b. Integer lattice preservation (Lemma 2.3(b)) -/

/-- A polynomial has integer coefficients iff it lies in the range of `ℤ[X] → ℝ[X]`. -/
def HasIntCoeffs (p : ℝ[X]) : Prop := ∃ q : ℤ[X], q.map (Int.castRingHom ℝ) = p

theorem HasIntCoeffs.zero : HasIntCoeffs 0 := ⟨0, by simp⟩
theorem HasIntCoeffs.one : HasIntCoeffs 1 := ⟨1, by simp⟩

theorem HasIntCoeffs.add {p q : ℝ[X]} (hp : HasIntCoeffs p) (hq : HasIntCoeffs q) :
    HasIntCoeffs (p + q) := by
  rcases hp with ⟨p', rfl⟩
  rcases hq with ⟨q', rfl⟩
  exact ⟨p' + q', by simp⟩

theorem HasIntCoeffs.sub {p q : ℝ[X]} (hp : HasIntCoeffs p) (hq : HasIntCoeffs q) :
    HasIntCoeffs (p - q) := by
  rcases hp with ⟨p', rfl⟩
  rcases hq with ⟨q', rfl⟩
  exact ⟨p' - q', by simp⟩

theorem HasIntCoeffs.neg {p : ℝ[X]} (hp : HasIntCoeffs p) : HasIntCoeffs (-p) := by
  rcases hp with ⟨p', rfl⟩
  exact ⟨-p', by simp⟩

theorem HasIntCoeffs.mul {p q : ℝ[X]} (hp : HasIntCoeffs p) (hq : HasIntCoeffs q) :
    HasIntCoeffs (p * q) := by
  rcases hp with ⟨p', rfl⟩
  rcases hq with ⟨q', rfl⟩
  exact ⟨p' * q', by simp⟩

theorem HasIntCoeffs.pow {p : ℝ[X]} (hp : HasIntCoeffs p) (n : ℕ) : HasIntCoeffs (p ^ n) := by
  induction n with
  | zero => simp [HasIntCoeffs.one]
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem HasIntCoeffs.X : HasIntCoeffs (Polynomial.X : ℝ[X]) := ⟨Polynomial.X, by simp⟩

theorem HasIntCoeffs.coeff {p : ℝ[X]} (hp : HasIntCoeffs p) (k : ℕ) :
    HasIntCoeffs (C (p.coeff k)) := by
  rcases hp with ⟨p', rfl⟩
  exact ⟨Polynomial.C (p'.coeff k), by simp⟩

theorem HasIntCoeffs.revTrunc {p : ℝ[X]} (hp : HasIntCoeffs p) (D : ℕ) :
    HasIntCoeffs (PolynomialModelBridge.revTrunc D p) := by
  rcases hp with ⟨p', rfl⟩
  refine ⟨∑ k ∈ Finset.range D, Polynomial.C (p'.coeff k) * Polynomial.X ^ (D - k), ?_⟩
  unfold PolynomialModelBridge.revTrunc
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.coeff_map]

theorem HasIntCoeffs.divX {p : ℝ[X]} (hp : HasIntCoeffs p) :
    HasIntCoeffs (Polynomial.divX p) := by
  rcases hp with ⟨p', rfl⟩
  refine ⟨Polynomial.divX p', ?_⟩
  ext k
  simp [Polynomial.coeff_divX]

theorem polyA_preserves_int (hf : HasIntCoeffs P.f) {v : Polynomial.degreeLT ℝ D}
    (hv : HasIntCoeffs (v : ℝ[X])) :
    HasIntCoeffs ((P.polyA v : Polynomial.degreeLT ℝ D) : ℝ[X]) :=
  (HasIntCoeffs.X.mul hv).sub ((hv.coeff (D - 1)).mul hf)

theorem polyB_preserves_int (hg : HasIntCoeffs P.g) {v : Polynomial.degreeLT ℝ D}
    (hv : HasIntCoeffs (v : ℝ[X])) :
    HasIntCoeffs ((P.polyB v : Polynomial.degreeLT ℝ D) : ℝ[X]) :=
  (HasIntCoeffs.X.mul hv).sub ((hv.coeff (D - 1)).mul hg)

theorem polyX_preserves_int (hg : HasIntCoeffs P.g) {v : Polynomial.degreeLT ℝ D}
    (hv : HasIntCoeffs (v : ℝ[X])) :
    HasIntCoeffs ((P.polyXMap v : Polynomial.degreeLT ℝ D) : ℝ[X]) :=
  (P.polyB_preserves_int hg hv).neg

theorem polyE_preserves_int (hg : HasIntCoeffs P.g) {v : Polynomial.degreeLT ℝ D}
    (hv : HasIntCoeffs (v : ℝ[X])) :
    HasIntCoeffs ((P.polyE v : Polynomial.degreeLT ℝ D) : ℝ[X]) :=
  (hv.revTrunc D).sub ((hv.coeff 0).mul hg)

theorem polyB_inv_preserves_int (hg : HasIntCoeffs P.g) {v : Polynomial.degreeLT ℝ D}
    (hv : HasIntCoeffs (v : ℝ[X])) :
    HasIntCoeffs ((P.polyB_inv v : Polynomial.degreeLT ℝ D) : ℝ[X]) :=
  (hv.sub ((hv.coeff 0).mul hg)).divX

theorem polyA_inv_preserves_int (hf : HasIntCoeffs P.f)
    {v : Polynomial.degreeLT ℝ D} (hv : HasIntCoeffs (v : ℝ[X])) :
    HasIntCoeffs ((P.polyA_inv v : Polynomial.degreeLT ℝ D) : ℝ[X]) := by
  have hνc : HasIntCoeffs (C P.ν) := by
    rcases P.ν_eq_one_or_neg_one with h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have hc : HasIntCoeffs (C (P.ν * (v : ℝ[X]).coeff 0)) := by
    simpa [Polynomial.C_mul] using hνc.mul (hv.coeff 0)
  exact (hv.sub (hc.mul hf)).divX

theorem g_eval_one_smul_poly_e_preserves_int (hf : HasIntCoeffs P.f) (hg : HasIntCoeffs P.g) :
    HasIntCoeffs ((P.g.eval 1 • P.poly_e : Polynomial.degreeLT ℝ D) : ℝ[X]) := by
  rw [SetLike.val_smul, Polynomial.smul_eq_C_mul, poly_e_val, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ P.g_at_one, C_1, one_mul]
  exact hg.sub hf

/-! ### 2c. Canonical Cayley–Hamilton, transfer series, and `Triple.polyToModel` -/

private theorem mk_quot_g_injective {v : Polynomial.degreeLT ℝ D}
    (h : Ideal.Quotient.mk (Ideal.span {P.g}) (v : ℝ[X]) = 0) : v = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  apply Subtype.ext
  rw [Submodule.coe_zero]
  by_contra hv0
  have hq0 : q ≠ 0 := fun hq_z => hv0 (by simpa [hq_z] using hq)
  have hdeg_mul : (P.g * q).natDegree = P.g.natDegree + q.natDegree :=
    Polynomial.natDegree_mul P.g_ne_zero hq0
  have hdeg_v : (v : ℝ[X]).natDegree < D :=
    natDegree_lt_of_mem_degreeLT P.hd_pos v.property
  rw [hq, hdeg_mul, P.g_deg] at hdeg_v
  omega

private theorem polyB_pow_quot (k : ℕ) (v : Polynomial.degreeLT ℝ D) :
    Ideal.Quotient.mk (Ideal.span {P.g}) (((P.polyB ^ k) v : Polynomial.degreeLT ℝ D) : ℝ[X]) =
      (Ideal.Quotient.mk (Ideal.span {P.g}) X) ^ k *
        Ideal.Quotient.mk (Ideal.span {P.g}) (v : ℝ[X]) := by
  have hg0 : Ideal.Quotient.mk (Ideal.span {P.g}) P.g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P.g))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, polyB_val, map_sub, map_mul, map_mul, hg0,
      mul_zero, sub_zero, ih, pow_succ']
    ring

private theorem aeval_polyB_g (v : Polynomial.degreeLT ℝ D) :
    Polynomial.aeval P.polyB P.g v = 0 := by
  apply P.mk_quot_g_injective
  have hsum : Polynomial.aeval P.polyB P.g v =
      ∑ k ∈ Finset.range (D + 1), P.g.coeff k • ((P.polyB ^ k) v) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, P.g_deg]
    simp [LinearMap.sum_apply, Module.algebraMap_end_apply]
  rw [hsum]
  simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Polynomial.smul_eq_C_mul, map_sum,
    map_mul, polyB_pow_quot]
  have hg0 : Ideal.Quotient.mk (Ideal.span {P.g}) P.g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P.g))
  calc
    ∑ k ∈ Finset.range (D + 1),
        Ideal.Quotient.mk (Ideal.span {P.g}) (C (P.g.coeff k)) *
          ((Ideal.Quotient.mk (Ideal.span {P.g}) X) ^ k *
            Ideal.Quotient.mk (Ideal.span {P.g}) (v : ℝ[X]))
      = (∑ k ∈ Finset.range (D + 1),
          Ideal.Quotient.mk (Ideal.span {P.g}) (C (P.g.coeff k)) *
            (Ideal.Quotient.mk (Ideal.span {P.g}) X) ^ k) *
          Ideal.Quotient.mk (Ideal.span {P.g}) (v : ℝ[X]) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl ?_; intro k _; ring
    _ = Ideal.Quotient.mk (Ideal.span {P.g}) P.g *
          Ideal.Quotient.mk (Ideal.span {P.g}) (v : ℝ[X]) := by
        congr 1
        conv_rhs => arg 2; rw [poly_eq_sum_range P.g (D + 1) (by rw [P.g_deg]; omega)]
        simp only [map_sum, map_mul, map_pow]
    _ = 0 := by rw [hg0, zero_mul]

private theorem aeval_polyXMap_delta (v : Polynomial.degreeLT ℝ D) :
    Polynomial.aeval P.polyXMap P.delta v = 0 := by
  have hcomp : Polynomial.aeval P.polyXMap (P.g.comp (-X)) = Polynomial.aeval P.polyB P.g := by
    rw [Polynomial.aeval_comp]
    have harg : Polynomial.aeval P.polyXMap (-X : ℝ[X]) = P.polyB := by
      rw [map_neg, Polynomial.aeval_X]
      change -(-P.polyB) = P.polyB
      exact neg_neg P.polyB
    rw [harg]
  rw [delta, hcomp, P.aeval_polyB_g]

private theorem poly_qSeq_recurrence (m : ℕ) (hm : D ≤ m) :
    ∑ k ∈ Finset.range (D + 1), P.delta.coeff k • ((P.polySystem.X ^ (m - k)) P.poly_e) = 0 := by
  have h1 : ∑ k ∈ Finset.range (D + 1), P.delta.coeff k • ((P.polySystem.X ^ (m - k)) P.poly_e) =
      ∑ j ∈ Finset.range (D + 1), P.delta.coeff (D - j) • ((P.polySystem.X ^ (m - D + j)) P.poly_e) := by
    rw [← Finset.sum_range_reflect (fun k => P.delta.coeff k • ((P.polySystem.X ^ (m - k)) P.poly_e))
      (D + 1)]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjD : j ≤ D := by have := Finset.mem_range.mp hj; omega
    have hidx : D + 1 - 1 - j = D - j := by omega
    have hexp : m - (D - j) = m - D + j := by omega
    rw [hidx, hexp]
  rw [h1]
  have h2 : ∑ j ∈ Finset.range (D + 1), P.delta.coeff (D - j) • ((P.polySystem.X ^ (m - D + j)) P.poly_e) =
      P.ν • (P.polySystem.X ^ (m - D)) (Polynomial.aeval P.polyXMap P.delta P.poly_e) := by
    have haev : Polynomial.aeval P.polyXMap P.delta P.poly_e =
        ∑ j ∈ Finset.range (D + 1), P.delta.coeff j • ((P.polySystem.X ^ j) P.poly_e) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, P.delta_natDegree]
      simp only [LinearMap.sum_apply, Module.End.mul_apply]
      refine Finset.sum_congr rfl ?_
      intro j hj_range
      rw [Module.algebraMap_end_apply]
      congr 1
      clear h1 hj_range
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]
        rfl
    rw [haev, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjD : j ≤ D := by have := Finset.mem_range.mp hj; omega
    rw [P.delta_coeff_rec hjD, ← smul_smul, map_smul, ← LinearEquiv.mul_apply, ← pow_add]
  rw [h2, P.aeval_polyXMap_delta, map_zero, smul_zero]

/-- In `ℝ[t][x]` (outer `Polynomial.X` = `x`, inner `X` = `t`), `(1 + x t)` divides
`ν Q(-t) - (-t)^K Q(x)` for any reciprocal polynomial `Q` of degree `K`. -/
private theorem rev_poly_sub_div_one_add_X (K : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree = K) {ν : ℝ}
    (hν_sq : ν * ν = 1) (hQ_rec : Q.reverse = C ν * Q) :
    ∃ W : Polynomial ℝ[X],
      (1 + C X * Polynomial.X) * W =
        C (C ν * Q.comp (-X)) - C ((-X) ^ K) * Q.map (C : ℝ →+* ℝ[X]) := by
  have hcomp_deg : (Q.comp (-X)).natDegree < K + 1 := by
    rw [Polynomial.natDegree_comp, hQ, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    omega
  have hLHS : C (C ν * Q.comp (-X)) =
      ∑ k ∈ Finset.range (K + 1), C (C (Q.coeff k) * (-X) ^ (K - k)) := by
    have h1 : C ν * Q.comp (-X) =
        ∑ j ∈ Finset.range (K + 1), C (ν * Q.coeff j) * (-X) ^ j := by
      conv_lhs => rhs; rw [poly_eq_sum_range (Q.comp (-X)) (K + 1) hcomp_deg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [HGM.coeff_comp_neg_X_real]
      have hneg : (-X : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) * X ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow, C_pow, C_neg, C_1]
      rw [hneg, C_mul, C_mul]
      ring
    rw [h1, map_sum (Polynomial.C : ℝ[X] →+* Polynomial ℝ[X])]
    rw [← Finset.sum_range_reflect (fun k => C (C (Q.coeff k) * (-X) ^ (K - k))) (K + 1)]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjK : j ≤ K := by have := Finset.mem_range.mp hj; omega
    have hidx : K + 1 - 1 - j = K - j := by omega
    rw [hidx, Nat.sub_sub_self hjK, coeff_rec_of_reverse hν_sq hQ hQ_rec hjK]
  have hRHS : C ((-X) ^ K) * Q.map (C : ℝ →+* ℝ[X]) =
      ∑ k ∈ Finset.range (K + 1),
        C (C (Q.coeff k) * (-X) ^ (K - k)) * (C (-X) * Polynomial.X) ^ k := by
    conv_lhs => rhs; rw [poly_eq_sum_range Q (K + 1) (by omega), Polynomial.map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkK : k ≤ K := by have := Finset.mem_range.mp hk; omega
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    calc
      C ((-X) ^ K) * (C (C (Q.coeff k)) * Polynomial.X ^ k)
        = C (C (Q.coeff k)) * (C ((-X) ^ (K - k)) * C ((-X) ^ k)) * Polynomial.X ^ k := by
          rw [← map_mul, ← pow_add, Nat.sub_add_cancel hkK]; ring
      _ = C (C (Q.coeff k) * (-X) ^ (K - k)) * (C (-X) * Polynomial.X) ^ k := by
          rw [mul_pow, ← map_pow, map_mul]; ring
  refine ⟨∑ k ∈ Finset.range (K + 1),
      C (C (Q.coeff k) * (-X) ^ (K - k)) *
        ∑ m ∈ Finset.range k, (C (-X) * Polynomial.X) ^ m, ?_⟩
  rw [hLHS, hRHS, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  have h1 : (1 + C X * Polynomial.X : Polynomial ℝ[X]) = (1 : Polynomial ℝ[X]) - C (-X) * Polynomial.X := by
    rw [map_neg]; ring
  have hgeom : ((1 : Polynomial ℝ[X]) - C (-X) * Polynomial.X) *
      ∑ m ∈ Finset.range k, (C (-X) * Polynomial.X : Polynomial ℝ[X]) ^ m =
      (1 : Polynomial ℝ[X]) - (C (-X) * Polynomial.X) ^ k := by
    have hmul := geom_sum_mul (C (-X) * Polynomial.X : Polynomial ℝ[X]) k
    calc
      ((1 : Polynomial ℝ[X]) - C (-X) * Polynomial.X) *
          ∑ m ∈ Finset.range k, (C (-X) * Polynomial.X) ^ m
        = -((∑ m ∈ Finset.range k, (C (-X) * Polynomial.X) ^ m) *
            (C (-X) * Polynomial.X - 1)) := by ring
      _ = -((C (-X) * Polynomial.X) ^ k - 1) := by rw [hmul]
      _ = (1 : Polynomial ℝ[X]) - (C (-X) * Polynomial.X) ^ k := by ring
  rw [h1]
  calc
    ((1 : Polynomial ℝ[X]) - C (-X) * Polynomial.X) *
        (C (C (Q.coeff k) * (-X) ^ (K - k)) *
          ∑ m ∈ Finset.range k, (C (-X) * Polynomial.X) ^ m)
      = C (C (Q.coeff k) * (-X) ^ (K - k)) *
          (((1 : Polynomial ℝ[X]) - C (-X) * Polynomial.X) *
            ∑ m ∈ Finset.range k, (C (-X) * Polynomial.X) ^ m) := by ring
    _ = C (C (Q.coeff k) * (-X) ^ (K - k)) *
          ((1 : Polynomial ℝ[X]) - (C (-X) * Polynomial.X) ^ k) := by rw [hgeom]
    _ = C (C (Q.coeff k) * (-X) ^ (K - k)) -
          C (C (Q.coeff k) * (-X) ^ (K - k)) * (C (-X) * Polynomial.X) ^ k := by ring

/-- Exact polynomial identity `(1 + t) * Δ(t) * polySystem.response = ν f(-t)`. -/
theorem one_add_X_mul_delta_mul_polySystem_response :
    (1 + PowerSeries.X) * (P.delta : PowerSeries ℝ) * P.polySystem.response =
      ((C P.ν * P.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
  have hd := P.hd_pos
  let qSeq : ℕ → Polynomial.degreeLT ℝ D := fun n => (P.polySystem.X ^ n) P.poly_e
  let Pseq : ℕ → Polynomial.degreeLT ℝ D := fun m =>
    ∑ k ∈ Finset.range (min m D + 1), P.delta.coeff k • qSeq (m - k)
  have hP0 : Pseq 0 = P.poly_e := by simp [Pseq, qSeq, P.delta_coeff_zero]
  have hP_ge : ∀ m, D ≤ m → Pseq m = 0 := by
    intro m hm
    simpa [Pseq, qSeq, min_eq_right hm] using P.poly_qSeq_recurrence m hm
  let cScalar : ℕ → ℝ := fun m => ((Pseq m : Polynomial.degreeLT ℝ D) : ℝ[X]).coeff (D - 1)
  have hP_step : ∀ m, m < D →
      (Pseq (m + 1) : ℝ[X]) + X * (Pseq m : ℝ[X]) =
        C (P.delta.coeff (m + 1)) * (P.poly_e : ℝ[X]) + C (cScalar m) * P.g := by
    intro m hm
    have hmin1 : min (m + 1) D = m + 1 := min_eq_left (by omega)
    have hmin0 : min m D = m := min_eq_left (by omega)
    have hsplit : Pseq (m + 1) =
        P.delta.coeff (m + 1) • qSeq 0 +
          ∑ k ∈ Finset.range (m + 1), P.delta.coeff k • qSeq (m - k + 1) := by
      simp only [Pseq, hmin1]
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl ?_
        intro k hk
        have hk' : k ≤ m := by have := Finset.mem_range.mp hk; omega
        rw [show m + 1 - k = m - k + 1 by omega]
    have hP0_sum : Pseq m = ∑ k ∈ Finset.range (m + 1), P.delta.coeff k • qSeq (m - k) := by
      simp only [Pseq, hmin0]
    have hq_succ : ∀ k, (qSeq (k + 1) : ℝ[X]) + X * (qSeq k : ℝ[X]) =
        C ((qSeq k : ℝ[X]).coeff (D - 1)) * P.g := by
      intro k
      have hqx : qSeq (k + 1) = P.polyXMap (qSeq k) := by
        simp [qSeq, pow_succ', LinearEquiv.mul_apply]
      rw [hqx, polyXMap_val]
      ring
    have hq0 : (qSeq 0 : ℝ[X]) = (P.poly_e : ℝ[X]) := rfl
    rw [hsplit, Submodule.coe_add, SetLike.val_smul, Polynomial.smul_eq_C_mul, hq0]
    rw [hP0_sum]
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Polynomial.smul_eq_C_mul,
      Finset.mul_sum, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        C (P.delta.coeff k) * (qSeq (m - k + 1) : ℝ[X]) +
          X * (C (P.delta.coeff k) * (qSeq (m - k) : ℝ[X])) =
        C (P.delta.coeff k * (qSeq (m - k) : ℝ[X]).coeff (D - 1)) * P.g := by
      intro k _
      calc
        C (P.delta.coeff k) * (qSeq (m - k + 1) : ℝ[X]) +
            X * (C (P.delta.coeff k) * (qSeq (m - k) : ℝ[X]))
          = C (P.delta.coeff k) * ((qSeq (m - k + 1) : ℝ[X]) + X * (qSeq (m - k) : ℝ[X])) := by
            ring
        _ = C (P.delta.coeff k) * (C ((qSeq (m - k) : ℝ[X]).coeff (D - 1)) * P.g) := by
            rw [hq_succ (m - k)]
        _ = C (P.delta.coeff k * (qSeq (m - k) : ℝ[X]).coeff (D - 1)) * P.g := by
            rw [C_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm]
    simp only [cScalar, hP0_sum, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul,
      Polynomial.smul_eq_C_mul, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      map_sum, C_mul, Finset.sum_mul]
  let φC : ℝ →+* ℝ[X] := C
  let QPoly : Polynomial ℝ[X] :=
    ∑ m ∈ Finset.range D, (Pseq m : ℝ[X]).map φC * C (X ^ m)
  let Csum : ℝ[X] := P.delta + ∑ j ∈ Finset.range D, C (P.g.eval 1 * cScalar j) * X ^ (j + 1)
  have hQ_ident : C (C (P.g.eval 1)) * ((1 + C X * Polynomial.X) * QPoly) =
      P.g.map φC * C Csum - P.f.map φC * C P.delta := by
    have htele : (1 + C X * Polynomial.X) * QPoly =
        (Pseq 0 : ℝ[X]).map φC +
          ∑ m ∈ Finset.range D,
            ((Pseq (m + 1) : ℝ[X]) + X * (Pseq m : ℝ[X])).map φC * C (X ^ (m + 1)) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ m ∈ Finset.range D, C X * Polynomial.X * ((Pseq m : ℝ[X]).map φC * C (X ^ m)) =
          ∑ m ∈ Finset.range D, (X * (Pseq m : ℝ[X])).map φC * C (X ^ (m + 1)) := by
        refine Finset.sum_congr rfl ?_
        intro m _
        rw [Polynomial.map_mul, Polynomial.map_X, pow_succ, map_mul]
        ring
      rw [hshift]
      have hrange_succ_shift : ∀ (f : ℕ → Polynomial ℝ[X]),
          ∑ m ∈ Finset.range D, f m = f 0 + ∑ m ∈ Finset.range (D - 1), f (m + 1) := by
        intro f
        have h : ∑ m ∈ Finset.range ((D - 1) + 1), f m = f 0 + ∑ m ∈ Finset.range (D - 1), f (m + 1) := by
          rw [Finset.sum_range_succ', add_comm]
        rwa [Nat.sub_add_cancel hd] at h
      have hrange_succ_top : ∀ (f : ℕ → Polynomial ℝ[X]),
          ∑ m ∈ Finset.range D, f m = ∑ m ∈ Finset.range (D - 1), f m + f (D - 1) := by
        intro f
        have h : ∑ m ∈ Finset.range ((D - 1) + 1), f m = ∑ m ∈ Finset.range (D - 1), f m + f (D - 1) :=
          Finset.sum_range_succ f (D - 1)
        rwa [Nat.sub_add_cancel hd] at h
      have hdrop : QPoly = (Pseq 0 : ℝ[X]).map φC +
          ∑ m ∈ Finset.range (D - 1), (Pseq (m + 1) : ℝ[X]).map φC * C (X ^ (m + 1)) := by
        dsimp [QPoly]
        rw [hrange_succ_shift, pow_zero, C_1, mul_one]
      have hfull : ∑ m ∈ Finset.range D, (Pseq (m + 1) : ℝ[X]).map φC * C (X ^ (m + 1)) =
          ∑ m ∈ Finset.range (D - 1), (Pseq (m + 1) : ℝ[X]).map φC * C (X ^ (m + 1)) := by
        rw [hrange_succ_top (fun m => (Pseq (m + 1) : ℝ[X]).map φC * C (X ^ (m + 1))),
          show D - 1 + 1 = D by omega, hP_ge D (le_refl D), Submodule.coe_zero,
          Polynomial.map_zero, zero_mul, add_zero]
      rw [hdrop, add_assoc, ← hfull, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Polynomial.map_add, add_mul]
    have hstep2 : ∀ m ∈ Finset.range D,
        ((Pseq (m + 1) : ℝ[X]) + X * (Pseq m : ℝ[X])).map φC * C (X ^ (m + 1)) =
          (P.poly_e : ℝ[X]).map φC * C (C (P.delta.coeff (m + 1)) * X ^ (m + 1)) +
            P.g.map φC * C (C (cScalar m) * X ^ (m + 1)) := by
      intro m hm
      rw [hP_step m (Finset.mem_range.mp hm), Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, C_mul, C_mul]
      ring
    rw [htele, Finset.sum_congr rfl hstep2, Finset.sum_add_distrib, hP0]
    have hdelta_sum : P.delta = C (P.delta.coeff 0) +
        ∑ m ∈ Finset.range D, C (P.delta.coeff (m + 1)) * X ^ (m + 1) := by
      conv_lhs => rw [poly_eq_sum_range P.delta (D + 1) (by rw [P.delta_natDegree]; omega)]
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    rw [mul_add, mul_add]
    have hge : C (C (P.g.eval 1)) * (P.poly_e : ℝ[X]).map φC = P.g.map φC - P.f.map φC := by
      rw [poly_e_val, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, ← mul_assoc,
        ← C_mul, ← map_mul, mul_inv_cancel₀ P.g_at_one, map_one, C_1, one_mul]
    have hpart1 :
        C (C (P.g.eval 1)) * (P.poly_e : ℝ[X]).map φC +
          C (C (P.g.eval 1)) * ∑ m ∈ Finset.range D,
            (P.poly_e : ℝ[X]).map φC * C (C (P.delta.coeff (m + 1)) * X ^ (m + 1)) =
        (P.g.map φC - P.f.map φC) * C P.delta := by
      rw [hge, Finset.mul_sum]
      have hsum1 : ∑ m ∈ Finset.range D,
          C (C (P.g.eval 1)) * ((P.poly_e : ℝ[X]).map φC * C (C (P.delta.coeff (m + 1)) * X ^ (m + 1))) =
          (P.g.map φC - P.f.map φC) * C (∑ m ∈ Finset.range D, C (P.delta.coeff (m + 1)) * X ^ (m + 1)) := by
        rw [map_sum (Polynomial.C : ℝ[X] →+* Polynomial ℝ[X]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_assoc, hge]
      rw [hsum1]
      conv_rhs => rw [hdelta_sum, P.delta_coeff_zero, map_add, map_one, map_one, mul_add, mul_one]
    have hpart2 :
        C (C (P.g.eval 1)) * ∑ m ∈ Finset.range D,
            P.g.map φC * C (C (cScalar m) * X ^ (m + 1)) =
        P.g.map φC * C (∑ j ∈ Finset.range D, C (P.g.eval 1 * cScalar j) * X ^ (j + 1)) := by
      rw [map_sum (Polynomial.C : ℝ[X] →+* Polynomial ℝ[X]), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.C_mul]; ring
    calc
      C (C (P.g.eval 1)) * ((P.poly_e : ℝ[X]).map φC) +
          (C (C (P.g.eval 1)) * ∑ m ∈ Finset.range D,
            (P.poly_e : ℝ[X]).map φC * C (C (P.delta.coeff (m + 1)) * X ^ (m + 1)) +
          C (C (P.g.eval 1)) * ∑ m ∈ Finset.range D,
            P.g.map φC * C (C (cScalar m) * X ^ (m + 1)))
        = (C (C (P.g.eval 1)) * ((P.poly_e : ℝ[X]).map φC) +
            C (C (P.g.eval 1)) * ∑ m ∈ Finset.range D,
              (P.poly_e : ℝ[X]).map φC * C (C (P.delta.coeff (m + 1)) * X ^ (m + 1))) +
            C (C (P.g.eval 1)) * ∑ m ∈ Finset.range D,
              P.g.map φC * C (C (cScalar m) * X ^ (m + 1)) := by ring
      _ = (P.g.map φC - P.f.map φC) * C P.delta +
            P.g.map φC * C (∑ j ∈ Finset.range D, C (P.g.eval 1 * cScalar j) * X ^ (j + 1)) := by
          rw [hpart1, hpart2]
      _ = P.g.map φC * C Csum - P.f.map φC * C P.delta := by
          dsimp [Csum]
          rw [map_add]
          ring
  have hCsum : Csum = C P.ν * P.f.comp (-X) := by
    obtain ⟨Wg, hWg⟩ := rev_poly_sub_div_one_add_X D P.g P.g_deg (one_mul 1) (by simpa using P.g_rec)
    obtain ⟨Wf, hWf⟩ := rev_poly_sub_div_one_add_X D P.f P.f_deg P.ν_sq P.f_rec
    have hWg' : C ((-X) ^ D) * P.g.map φC = C P.delta - (1 + C X * Polynomial.X) * Wg := by
      dsimp only [φC]
      have h1 := hWg
      simp only [C_1, one_mul] at h1
      change (1 + C X * Polynomial.X) * Wg = C P.delta - C ((-X) ^ D) * P.g.map C at h1
      calc
        C ((-X) ^ D) * P.g.map C
          = C P.delta - (C P.delta - C ((-X) ^ D) * P.g.map C) := by ring
        _ = C P.delta - (1 + C X * Polynomial.X) * Wg := by rw [← h1]
    have hWf' : C ((-X) ^ D) * P.f.map φC =
        C (C P.ν * P.f.comp (-X)) - (1 + C X * Polynomial.X) * Wf := by
      dsimp only [φC]
      calc
        C ((-X) ^ D) * P.f.map C
          = C (C P.ν * P.f.comp (-X)) -
              (C (C P.ν * P.f.comp (-X)) - C ((-X) ^ D) * P.f.map C) := by ring
        _ = C (C P.ν * P.f.comp (-X)) - (1 + C X * Polynomial.X) * Wf := by rw [← hWf]
    let W := C ((-X) ^ D) * C (C (P.g.eval 1)) * QPoly + Wg * C Csum - Wf * C P.delta
    have hLW : (1 + C X * Polynomial.X) * W =
        C (P.delta * (Csum - C P.ν * P.f.comp (-X))) := by
      have hQmul := congrArg (fun x => C ((-X) ^ D) * x) hQ_ident
      dsimp only at hQmul
      calc
        (1 + C X * Polynomial.X) * W
          = C ((-X) ^ D) * (C (C (P.g.eval 1)) * ((1 + C X * Polynomial.X) * QPoly)) +
              (1 + C X * Polynomial.X) * Wg * C Csum -
              (1 + C X * Polynomial.X) * Wf * C P.delta := by dsimp [W]; ring
        _ = C ((-X) ^ D) * (P.g.map φC * C Csum - P.f.map φC * C P.delta) +
              (1 + C X * Polynomial.X) * Wg * C Csum -
              (1 + C X * Polynomial.X) * Wf * C P.delta := by rw [hQmul]
        _ = (C ((-X) ^ D) * P.g.map φC + (1 + C X * Polynomial.X) * Wg) * C Csum -
              (C ((-X) ^ D) * P.f.map φC + (1 + C X * Polynomial.X) * Wf) * C P.delta := by ring
        _ = C P.delta * C Csum - C (C P.ν * P.f.comp (-X)) * C P.delta := by
            rw [hWg', hWf']; ring
        _ = C (P.delta * (Csum - C P.ν * P.f.comp (-X))) := by
            rw [← map_mul, ← map_mul, ← map_sub]; congr 1; ring
    have hW0 : W = 0 := by
      by_contra hne
      have hcoeff1 : (1 + C X * Polynomial.X : Polynomial ℝ[X]).coeff 1 = X := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by decide), zero_add,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
      have hL_ne : (1 + C X * Polynomial.X : Polynomial ℝ[X]) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun q : Polynomial ℝ[X] => q.coeff 1) h0
        dsimp only at h1
        rw [hcoeff1, Polynomial.coeff_zero] at h1
        exact Polynomial.X_ne_zero h1
      have hdegL : (1 + C X * Polynomial.X : Polynomial ℝ[X]).natDegree = 1 := by
        apply le_antisymm
        · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [hcoeff1]
          exact Polynomial.X_ne_zero
      have hdeg_lhs : ((1 + C X * Polynomial.X) * W).natDegree = 1 + W.natDegree := by
        rw [Polynomial.natDegree_mul hL_ne hne, hdegL]
      have hdeg_rhs : (C (P.delta * (Csum - C P.ν * P.f.comp (-X)))).natDegree = 0 :=
        Polynomial.natDegree_C _
      rw [hLW, hdeg_rhs] at hdeg_lhs
      omega
    rw [hW0, mul_zero, ← C_0] at hLW
    have hprod : P.delta * (Csum - C P.ν * P.f.comp (-X)) = 0 :=
      Polynomial.C_injective hLW.symm
    rcases mul_eq_zero.mp hprod with hd0 | hsub
    · exact absurd hd0 P.delta_ne_zero
    · exact sub_eq_zero.mp hsub
  have hev := congrArg (Polynomial.eval (1 : ℝ[X])) hQ_ident
  have heval_map : ∀ p : ℝ[X], (p.map φC).eval (1 : ℝ[X]) = C (p.eval 1) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
    | monomial n a => simp [φC]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, heval_map, P.f_at_one, C_0, zero_mul, sub_zero,
    QPoly, Polynomial.eval_finset_sum] at hev
  have hev_lhs :
      C (P.g.eval 1) * ((1 + X) * ∑ m ∈ Finset.range D, C (P.polySystem.c (Pseq m)) * X ^ m) =
        C (P.g.eval 1) * (C P.ν * P.f.comp (-X)) := by
    simpa [hCsum] using hev
  have hCg : C (P.g.eval 1) ≠ 0 := Polynomial.C_ne_zero.mpr P.g_at_one
  have hpoly : (1 + X) * ∑ m ∈ Finset.range D, C (P.polySystem.c (Pseq m)) * X ^ m =
      C P.ν * P.f.comp (-X) := mul_left_cancel₀ hCg hev_lhs
  have hps_sum :
      (((∑ m ∈ Finset.range D, C (P.polySystem.c (Pseq m)) * X ^ m : ℝ[X]) : PowerSeries ℝ)) =
        (P.delta : PowerSeries ℝ) * P.polySystem.response := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (P.delta : PowerSeries ℝ).coeff a * P.polySystem.response.coeff b)]
    have hcoeff_sum :
        (∑ m ∈ Finset.range D, C (P.polySystem.c (Pseq m)) * X ^ m).coeff n = P.polySystem.c (Pseq n) := by
      rw [Polynomial.finset_sum_coeff]
      by_cases hn : n < D
      · rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
        · intro hm; exfalso; exact hm (Finset.mem_range.mpr hn)
      · rw [hP_ge n (by omega), map_zero, Finset.sum_eq_zero]
        intro m hm
        have := Finset.mem_range.mp hm
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    rw [hcoeff_sum]
    have hsub :
        ∑ k ∈ Finset.range (n + 1),
            (P.delta : PowerSeries ℝ).coeff k * P.polySystem.response.coeff (n - k) =
          ∑ k ∈ Finset.range (min n D + 1), P.delta.coeff k * P.polySystem.c (qSeq (n - k)) := by
      simp only [qSeq, RankOneSystem.coeff_response, polySystem_e, Polynomial.coeff_coe]
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left n D) 1))
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1 hk2
      have hkD : D < k := by
        rcases le_total n D with hnD | hDn
        · rw [min_eq_left hnD] at hk2; omega
        · rw [min_eq_right hDn] at hk2; omega
      have hd0 : P.delta.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [P.delta_natDegree]; exact hkD)
      rw [hd0, zero_mul]
    rw [hsub]
    simp only [Pseq, map_sum, map_smul, smul_eq_mul]
  have hps := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) hpoly
  simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    hps_sum, mul_assoc] using hps

/-- Coincidence with `(P.delta : PowerSeries ℝ) * P.polySystem.response` via `Triple.responseSeries`. -/
theorem polySystem_response_eq_of_triple (T : Triple)
    (P : SpectralPair T.d) (hf : P.f = T.f) (hg : P.g = T.g) (hν : P.ν = T.nu) :
    P.polySystem.response = T.system.response := by
  have hP := P.one_add_X_mul_delta_mul_polySystem_response
  have hT1 := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) T.responseNumerator_mul
  have hT2 := T.delta_mul_responseSeries
  have hdelta_eq : P.delta = T.delta := by simp [SpectralPair.delta, Triple.delta, hg]
  have hT_id : (1 + PowerSeries.X) * (P.delta : PowerSeries ℝ) * T.responseSeries =
      ((C P.ν * P.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    calc
      (1 + PowerSeries.X) * (P.delta : PowerSeries ℝ) * T.responseSeries
        = (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) * T.responseSeries) := by
          rw [hdelta_eq, mul_assoc]
      _ = (1 + PowerSeries.X) * (T.responseNumerator : PowerSeries ℝ) := by rw [hT2]
      _ = ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
          simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
            using hT1
      _ = ((C P.ν * P.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by rw [hf, hν]
  have hzero : ((1 + PowerSeries.X) * (P.delta : PowerSeries ℝ)) *
      (P.polySystem.response - T.responseSeries) = 0 := by
    rw [mul_sub, hP, hT_id, sub_self]
  have hfactor_ne : (1 + PowerSeries.X : PowerSeries ℝ) * (P.delta : PowerSeries ℝ) ≠ 0 := by
    apply mul_ne_zero
    · intro h0
      have hc := congrArg (PowerSeries.coeff 0) h0
      simp at hc
    · intro h0
      have hc := congrArg (PowerSeries.coeff 0) h0
      simp [Polynomial.coeff_coe, P.delta_coeff_zero] at hc
  rcases mul_eq_zero.mp hzero with hf0 | hsub0
  · exact absurd hf0 hfactor_ne
  · rw [T.system_response]
    exact sub_eq_zero.mp hsub0

end SpectralPair

end HGM.Monoid.PolynomialModelBridge

/-! ### 2d. `HGM.Triple.spectralPair`, integer preservation, and `HGM.Triple.polyToModel` -/

namespace HGM.Triple

open Polynomial HGM HGM.Monoid.PolynomialModelBridge

/-- Canonical `SpectralPair T.d` attached to any `T : Triple`. -/
def spectralPair (T : Triple) : SpectralPair T.d where
  f := T.f
  g := T.g
  ν := T.nu
  ν_eq_pow := rfl
  hd_pos := T.dimension_pos
  f_monic := T.f_monic
  g_monic := T.g_monic
  f_deg := T.f_natDegree
  g_deg := T.g_natDegree
  f_rec := T.f_reverse
  g_rec := T.g_reverse
  f_at_one := T.f_eval_one
  g_at_one := T.g_eval_one_ne_zero

@[simp] theorem spectralPair_f (T : Triple) : T.spectralPair.f = T.f := rfl
@[simp] theorem spectralPair_g (T : Triple) : T.spectralPair.g = T.g := rfl
@[simp] theorem spectralPair_ν (T : Triple) : T.spectralPair.ν = T.nu := rfl

theorem f_hasIntCoeffs {T : Triple} (hp : SpectralPair.HasIntCoeffs T.p.poly) :
    SpectralPair.HasIntCoeffs T.f := by
  rw [Triple.f]
  exact ((SpectralPair.HasIntCoeffs.X.sub SpectralPair.HasIntCoeffs.one).pow T.kappa1).mul hp

theorem g_hasIntCoeffs {T : Triple} (hq : SpectralPair.HasIntCoeffs T.q.poly) :
    SpectralPair.HasIntCoeffs T.g := by
  rw [Triple.g]
  exact ((SpectralPair.HasIntCoeffs.X.add SpectralPair.HasIntCoeffs.one).pow T.kappa2).mul hq

theorem polySystem_response_eq (T : Triple) :
    T.spectralPair.polySystem.response = T.system.response :=
  SpectralPair.polySystem_response_eq_of_triple T T.spectralPair rfl rfl rfl

/-- Unique coordinate isomorphism `ℝ[x]_{<d} ≃ₗ[ℝ] V_T` between the polynomial model and
the sequence model (Section 2). -/
def polyToModel (T : Triple) :
    Polynomial.degreeLT ℝ T.d ≃ₗ[ℝ] T.ModelSpace :=
  HGM.Realization.equivOfFinrankEq T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank])

@[simp] theorem polyToModel_e (T : Triple) :
    T.polyToModel T.spectralPair.poly_e = T.e :=
  HGM.Realization.equivOfFinrankEq_e T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank])

@[simp] theorem polyToModel_X (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.polyToModel (T.spectralPair.polyXMap v) = T.modelX (T.polyToModel v) :=
  HGM.Realization.equivOfFinrankEq_X T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_E (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.polyToModel (T.spectralPair.polyE v) = T.modelE (T.polyToModel v) :=
  HGM.Realization.equivOfFinrankEq_E T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_c (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.system.c (T.polyToModel v) = T.spectralPair.polySystem.c v :=
  HGM.Realization.equivOfFinrankEq_c T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_h (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.system.h (T.polyToModel v) = T.spectralPair.polySystem.h v :=
  HGM.Realization.equivOfFinrankEq_h T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_φ (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.system.φ (T.polyToModel v) = T.spectralPair.polySystem.φ v :=
  HGM.Realization.equivOfFinrankEq_φ T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_U (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.polyToModel (T.spectralPair.polySystem.U v) = T.system.U (T.polyToModel v) :=
  HGM.Realization.equivOfFinrankEq_U T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_A (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.polyToModel (T.spectralPair.polyA v) = T.system.A (T.polyToModel v) := by
  simpa only [SpectralPair.polySystem_A_apply] using
    HGM.Realization.equivOfFinrankEq_A T.spectralPair.polySystem T.system
      T.system_reachable T.system_observable rfl T.polySystem_response_eq
      (by rw [finrank_degreeLT, T.model_finrank]) v

@[simp] theorem polyToModel_B (T : Triple) (v : Polynomial.degreeLT ℝ T.d) :
    T.polyToModel (T.spectralPair.polyB v) = T.system.B (T.polyToModel v) := by
  simpa only [SpectralPair.polySystem_B_apply] using
    HGM.Realization.equivOfFinrankEq_B T.spectralPair.polySystem T.system
      T.system_reachable T.system_observable rfl T.polySystem_response_eq
      (by rw [finrank_degreeLT, T.model_finrank]) v

theorem polySystem_reachable (T : Triple) :
    T.spectralPair.polySystem.reachable = ⊤ :=
  HGM.Realization.reachable_eq_top_of_finrank_eq T.spectralPair.polySystem T.system
    T.system_reachable T.system_observable rfl T.polySystem_response_eq
    (by rw [finrank_degreeLT, T.model_finrank])

end HGM.Triple

namespace HGM.Monoid.PolynomialModelBridge

open HGM HGM.ConeSystems HGM.Coupled

/-! ### 3. Bézout Map `Ψ` and Proposition 4.2 (`prop:bezout`) -/

section Bezout

variable {D₁ D₂ : ℕ} (P₁ : SpectralPair D₁) (P₂ : SpectralPair D₂)

/-- Linear shearing automorphism `(v₁, v₂) ↦ (v₁, v₂ + c₁(v₁) e₂)` on `ℝ[x]_{<d₁} × ℝ[x]_{<d₂}`. -/
def shearEquiv :
    (Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) ≃ₗ[ℝ]
      (Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) where
  toFun p := (p.1, p.2 + P₁.polySystem.c p.1 • P₂.poly_e)
  invFun p := (p.1, p.2 - P₁.polySystem.c p.1 • P₂.poly_e)
  map_add' p q := by apply Prod.ext <;> (simp [map_add, add_smul]; try abel)
  map_smul' r p := by ext <;> simp [map_smul, smul_add, smul_smul]
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp] theorem shearEquiv_apply (v₁ : Polynomial.degreeLT ℝ D₁) (v₂ : Polynomial.degreeLT ℝ D₂) :
    shearEquiv P₁ P₂ (v₁, v₂) = (v₁, v₂ + P₁.polySystem.c v₁ • P₂.poly_e) := rfl

@[simp] theorem shearEquiv_symm_apply (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    (shearEquiv P₁ P₂).symm (v₁, u) = (v₁, u - P₁.polySystem.c v₁ • P₂.poly_e) := rfl

private theorem unshearedBezout_mem (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f + C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X]) ∈
      Polynomial.degreeLT ℝ (D₁ + D₂) := by
  apply Submodule.add_mem
  · have h1 : C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) ∈ Polynomial.degreeLT ℝ D₁ := by
      simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₂.g.eval 1)⁻¹ v₁.property
    exact mul_mem_degreeLT h1 (le_of_eq P₂.f_deg)
  · have h2 : C (P₁.g.eval 1)⁻¹ * (u : ℝ[X]) ∈ Polynomial.degreeLT ℝ D₂ := by
      simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₁.g.eval 1)⁻¹ u.property
    rw [add_comm D₁ D₂]
    have hm := mul_mem_degreeLT h2 (le_of_eq P₁.g_deg)
    have heq : C (P₁.g.eval 1)⁻¹ * (u : ℝ[X]) * P₁.g =
        C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X]) := by ring
    rwa [heq] at hm

/-- Bézout map of Proposition 4.2, `Ψ(v₁, u) = (v₁ f₂)/g₂(1) + (g₁ u)/g₁(1)`. -/
def unshearedBezoutMap :
    Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂ →ₗ[ℝ] Polynomial.degreeLT ℝ (D₁ + D₂) where
  toFun p := ⟨C (P₂.g.eval 1)⁻¹ * (p.1 : ℝ[X]) * P₂.f +
      C (P₁.g.eval 1)⁻¹ * P₁.g * (p.2 : ℝ[X]), unshearedBezout_mem P₁ P₂ p.1 p.2⟩
  map_add' p q := by apply Subtype.ext; simp [mul_add, add_mul]; ring
  map_smul' r p := by apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]; ring

/-- The Bézout map in coupled coordinates, `(v₁, v₂) ↦ Ψ(v₁, v₂ + c₁(v₁) e₂)`. -/
def bezoutMap :
    Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂ →ₗ[ℝ] Polynomial.degreeLT ℝ (D₁ + D₂) :=
  (unshearedBezoutMap P₁ P₂).comp (shearEquiv P₁ P₂).toLinearMap

@[simp] theorem unshearedBezoutMap_val (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    ((unshearedBezoutMap P₁ P₂ (v₁, u) : Polynomial.degreeLT ℝ (D₁ + D₂)) : ℝ[X]) =
      C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f + C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X]) := rfl

@[simp] theorem bezoutMap_val (v₁ : Polynomial.degreeLT ℝ D₁) (v₂ : Polynomial.degreeLT ℝ D₂) :
    ((bezoutMap P₁ P₂ (v₁, v₂) : Polynomial.degreeLT ℝ (D₁ + D₂)) : ℝ[X]) =
      C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f +
        C (P₁.g.eval 1)⁻¹ * P₁.g * ((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X])) := by
  simp [bezoutMap, unshearedBezoutMap, shearEquiv, Polynomial.smul_eq_C_mul]

theorem bezoutMap_eq_unsheared (v₁ : Polynomial.degreeLT ℝ D₁) (v₂ : Polynomial.degreeLT ℝ D₂) :
    bezoutMap P₁ P₂ (v₁, v₂) = unshearedBezoutMap P₁ P₂ (shearEquiv P₁ P₂ (v₁, v₂)) := rfl

theorem bezoutMap_e :
    bezoutMap P₁ P₂ (coupled P₁.polySystem P₂.polySystem).e = (P₁.productPair P₂).polySystem.e := by
  apply Subtype.ext
  change ((bezoutMap P₁ P₂ (P₁.poly_e, 0) : Polynomial.degreeLT ℝ (D₁ + D₂)) : ℝ[X]) =
    ((P₁.productPair P₂).poly_e : ℝ[X])
  rw [bezoutMap_val, Submodule.coe_zero, zero_add]
  have hc1 : P₁.polySystem.c P₁.poly_e = 1 := P₁.polySystem.c_e
  rw [hc1, SpectralPair.poly_e_val, SpectralPair.poly_e_val, SpectralPair.poly_e_val]
  simp only [SpectralPair.productPair, Polynomial.eval_mul, mul_inv, map_mul, map_one, one_mul]
  ring

theorem bezoutMap_c (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.c (bezoutMap P₁ P₂ p) =
      (coupled P₁.polySystem P₂.polySystem).c p := by
  rcases p with ⟨v₁, v₂⟩
  change ((bezoutMap P₁ P₂ (v₁, v₂) : Polynomial.degreeLT ℝ (D₁ + D₂)) : ℝ[X]).eval 1 =
    P₁.polySystem.c v₁ + P₂.polySystem.c v₂
  rw [bezoutMap_val]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, P₂.f_at_one, mul_zero,
    zero_add, SpectralPair.poly_e_val, Polynomial.eval_sub, inv_mul_cancel₀ P₂.g_at_one,
    sub_zero, mul_one, SpectralPair.polySystem_c_apply]
  have h1 : (P₁.g.eval 1)⁻¹ * P₁.g.eval 1 = 1 := inv_mul_cancel₀ P₁.g_at_one
  calc
    (P₁.g.eval 1)⁻¹ * P₁.g.eval 1 * ((v₂ : ℝ[X]).eval 1 + (v₁ : ℝ[X]).eval 1)
      = 1 * ((v₂ : ℝ[X]).eval 1 + (v₁ : ℝ[X]).eval 1) := by rw [h1]
    _ = (v₁ : ℝ[X]).eval 1 + (v₂ : ℝ[X]).eval 1 := by ring

private theorem polyB_unsheared_eq (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polyB (unshearedBezoutMap P₁ P₂ (v₁, u)) =
      unshearedBezoutMap P₁ P₂
        (P₁.polyB v₁,
          P₂.polyB u - (P₁.polySystem.c v₁ + P₁.polySystem.c (P₁.polyXMap v₁)) • P₂.poly_e) := by
  have hd1 := P₁.hd_pos
  have hd2 := P₂.hd_pos
  have htop_f : (C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f).coeff (D₁ + D₂ - 1) =
      (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]).coeff (D₁ - 1) := by
    have hv : C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) ∈ Polynomial.degreeLT ℝ D₁ := by
      simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₂.g.eval 1)⁻¹ v₁.property
    rw [top_coeff_mul_monic hv hd1 P₂.f_monic P₂.f_deg, Polynomial.coeff_C_mul]
  have htop_g : (C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X])).coeff (D₁ + D₂ - 1) =
      (P₁.g.eval 1)⁻¹ * (u : ℝ[X]).coeff (D₂ - 1) := by
    have hc : C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X]) =
        (C (P₁.g.eval 1)⁻¹ * (u : ℝ[X])) * P₁.g := by ring
    have hu : C (P₁.g.eval 1)⁻¹ * (u : ℝ[X]) ∈ Polynomial.degreeLT ℝ D₂ := by
      simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₁.g.eval 1)⁻¹ u.property
    rw [hc, add_comm D₁ D₂, top_coeff_mul_monic hu hd2 P₁.g_monic P₁.g_deg, Polynomial.coeff_C_mul]
  have hc_sum : P₁.polySystem.c v₁ + P₁.polySystem.c (P₁.polyXMap v₁) =
      P₁.g.eval 1 * (v₁ : ℝ[X]).coeff (D₁ - 1) := by
    simp only [SpectralPair.polySystem_c_apply, SpectralPair.polyXMap_val,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_mul]
    ring
  apply Subtype.ext
  rw [SpectralPair.polyB_val, unshearedBezoutMap_val, unshearedBezoutMap_val,
    Polynomial.coeff_add, htop_f, htop_g, hc_sum]
  simp only [SpectralPair.productPair, Submodule.coe_sub, SetLike.val_smul,
    Polynomial.smul_eq_C_mul, SpectralPair.polyB_val, SpectralPair.poly_e_val]
  have hg1 : (P₁.g.eval 1)⁻¹ * P₁.g.eval 1 = 1 := inv_mul_cancel₀ P₁.g_at_one
  have hmul_cancel : C (P₁.g.eval 1)⁻¹ * C (P₁.g.eval 1) = 1 := by
    rw [← C_mul, hg1, C_1]
  simp only [Polynomial.C_add, Polynomial.C_mul]
  calc
    X * (C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f + C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X])) -
        (C (P₂.g.eval 1)⁻¹ * C ((v₁ : ℝ[X]).coeff (D₁ - 1)) +
          C (P₁.g.eval 1)⁻¹ * C ((u : ℝ[X]).coeff (D₂ - 1))) * (P₁.g * P₂.g)
      = C (P₂.g.eval 1)⁻¹ * (X * (v₁ : ℝ[X]) - C ((v₁ : ℝ[X]).coeff (D₁ - 1)) * P₁.g) * P₂.f +
          C (P₁.g.eval 1)⁻¹ * P₁.g *
            (X * (u : ℝ[X]) - C ((u : ℝ[X]).coeff (D₂ - 1)) * P₂.g) -
          (C (P₁.g.eval 1)⁻¹ * C (P₁.g.eval 1)) * P₁.g *
            (C ((v₁ : ℝ[X]).coeff (D₁ - 1)) * (C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f))) := by
        rw [hmul_cancel]; ring
    _ = C (P₂.g.eval 1)⁻¹ * (X * (v₁ : ℝ[X]) - C ((v₁ : ℝ[X]).coeff (D₁ - 1)) * P₁.g) * P₂.f +
          C (P₁.g.eval 1)⁻¹ * P₁.g *
            (X * (u : ℝ[X]) - C ((u : ℝ[X]).coeff (D₂ - 1)) * P₂.g -
              C (P₁.g.eval 1) * C ((v₁ : ℝ[X]).coeff (D₁ - 1)) * (C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f))) := by
        ring

theorem bezoutMap_X (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.X (bezoutMap P₁ P₂ p) =
      bezoutMap P₁ P₂ ((coupled P₁.polySystem P₂.polySystem).X p) := by
  rcases p with ⟨v₁, v₂⟩
  rw [bezoutMap_eq_unsheared, bezoutMap_eq_unsheared, shearEquiv_apply]
  change -((P₁.productPair P₂).polyB
      (unshearedBezoutMap P₁ P₂ (v₁, v₂ + P₁.polySystem.c v₁ • P₂.poly_e))) =
    unshearedBezoutMap P₁ P₂
      (P₁.polyXMap v₁, P₂.polyXMap v₂ + P₁.polySystem.c v₁ • (P₂.poly_e + P₂.polyXMap P₂.poly_e) +
        P₁.polySystem.c (P₁.polyXMap v₁) • P₂.poly_e)
  rw [polyB_unsheared_eq, ← map_neg (unshearedBezoutMap P₁ P₂)]
  congr 1
  apply Prod.ext
  · rfl
  · simp only [map_add, map_smul]
    rw [show P₂.polyXMap v₂ = -P₂.polyB v₂ from rfl,
      show P₂.polyXMap P₂.poly_e = -P₂.polyB P₂.poly_e from rfl]
    change -(P₂.polyB v₂ + P₁.polySystem.c v₁ • P₂.polyB P₂.poly_e -
        (P₁.polySystem.c v₁ + P₁.polySystem.c (P₁.polyXMap v₁)) • P₂.poly_e) = _
    simp only [smul_add, smul_neg, add_smul, neg_sub]
    abel

theorem bezoutMap_X_symm (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.X.symm (bezoutMap P₁ P₂ p) =
      bezoutMap P₁ P₂ ((coupled P₁.polySystem P₂.polySystem).X.symm p) := by
  apply (P₁.productPair P₂).polySystem.X.injective
  rw [(P₁.productPair P₂).polySystem.X.apply_symm_apply, bezoutMap_X,
    (coupled P₁.polySystem P₂.polySystem).X.apply_symm_apply]

theorem bezoutMap_E (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.E (bezoutMap P₁ P₂ p) =
      bezoutMap P₁ P₂ ((coupled P₁.polySystem P₂.polySystem).E p) := by
  rcases p with ⟨v₁, v₂⟩
  have hE1 : P₁.polySystem.c (P₁.polyE v₁) =
      P₁.polySystem.c v₁ - (v₁ : ℝ[X]).coeff 0 * P₁.g.eval 1 := by
    rw [SpectralPair.polySystem_c_apply, SpectralPair.polySystem_c_apply, SpectralPair.polyE_val,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_one_revTrunc v₁.property]
  apply Subtype.ext
  change ((P₁.productPair P₂).polyE (bezoutMap P₁ P₂ (v₁, v₂)) : ℝ[X]) =
    ((bezoutMap P₁ P₂ (P₂.ν • P₁.polyE v₁, P₂.polyE v₂) : Polynomial.degreeLT ℝ (D₁ + D₂)) : ℝ[X])
  rw [SpectralPair.polyE_val, bezoutMap_val, revTrunc_add]
  have h1 : revTrunc (D₁ + D₂) (C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f) =
      C P₂.ν * C (P₂.g.eval 1)⁻¹ * revTrunc D₁ (v₁ : ℝ[X]) * P₂.f := by
    rw [mul_assoc (C (P₂.g.eval 1)⁻¹), revTrunc_C_mul]
    have hm := revTrunc_mul_of_rec v₁.property P₂.ν_sq P₂.f_deg P₂.f_rec
    rw [hm]
    ring
  have h2 : revTrunc (D₁ + D₂)
      (C (P₁.g.eval 1)⁻¹ * P₁.g * ((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X]))) =
      C (P₁.g.eval 1)⁻¹ * P₁.g *
        revTrunc D₂ ((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X])) := by
    have hcomm : C (P₁.g.eval 1)⁻¹ * P₁.g * ((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X])) =
        C (P₁.g.eval 1)⁻¹ * (((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X])) * P₁.g) := by
      ring
    rw [hcomm, revTrunc_C_mul, add_comm D₁ D₂]
    have hmem : (v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X]) ∈ Polynomial.degreeLT ℝ D₂ :=
      Submodule.add_mem _ v₂.property
        (by simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₁.polySystem.c v₁) P₂.poly_e.property)
    have hm := revTrunc_mul_of_rec hmem (one_mul 1) P₁.g_deg (by simpa using P₁.g_rec)
    rw [hm, C_1, one_mul]
    ring
  have h2rev : revTrunc D₂ ((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X])) =
      revTrunc D₂ (v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * revTrunc D₂ (P₂.poly_e : ℝ[X]) := by
    rw [revTrunc_add, revTrunc_C_mul]
  have hEe2 : revTrunc D₂ (P₂.poly_e : ℝ[X]) =
      C P₂.ν * (P₂.poly_e : ℝ[X]) + C ((P₂.poly_e : ℝ[X]).coeff 0) * P₂.g := by
    have hE := congrArg Subtype.val P₂.polyE_e
    rw [SpectralPair.polyE_val, SetLike.val_smul, Polynomial.smul_eq_C_mul] at hE
    linear_combination hE
  have hcoeff0 :
      (C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f +
          C (P₁.g.eval 1)⁻¹ * P₁.g * ((v₂ : ℝ[X]) + C (P₁.polySystem.c v₁) * (P₂.poly_e : ℝ[X]))).coeff 0 =
        (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]).coeff 0 * P₂.ν +
          (P₁.g.eval 1)⁻¹ * ((v₂ : ℝ[X]).coeff 0 + P₁.polySystem.c v₁ * (P₂.poly_e : ℝ[X]).coeff 0) := by
    simp [P₂.f_coeff_zero, P₁.g_coeff_zero]
  rw [h1, h2, h2rev, hEe2, hcoeff0, bezoutMap_val]
  simp only [SetLike.val_smul, Polynomial.smul_eq_C_mul, SpectralPair.polyE_val, map_smul,
    smul_eq_mul, hE1, SpectralPair.productPair, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
  have hmul1 : C (P₁.g.eval 1)⁻¹ * C (P₁.g.eval 1) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ P₁.g_at_one, C_1]
  have hg2c : C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f) = (P₂.poly_e : ℝ[X]) := rfl
  have he0 : C ((P₂.poly_e : ℝ[X]).coeff 0) = C (P₂.g.eval 1)⁻¹ * (1 - C P₂.ν) := by
    rw [P₂.poly_e_coeff_zero, Polynomial.C_mul, Polynomial.C_sub, C_1]
  rw [← hg2c]
  calc
    C P₂.ν * C (P₂.g.eval 1)⁻¹ * revTrunc D₁ (v₁ : ℝ[X]) * P₂.f +
        C (P₁.g.eval 1)⁻¹ * P₁.g *
          (revTrunc D₂ (v₂ : ℝ[X]) +
            C (P₁.polySystem.c v₁) *
              (C P₂.ν * (C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f)) +
                C ((P₂.poly_e : ℝ[X]).coeff 0) * P₂.g)) -
        (C (P₂.g.eval 1)⁻¹ * C ((v₁ : ℝ[X]).coeff 0) * C P₂.ν +
          C (P₁.g.eval 1)⁻¹ *
            (C ((v₂ : ℝ[X]).coeff 0) + C (P₁.polySystem.c v₁) * C ((P₂.poly_e : ℝ[X]).coeff 0))) *
          (P₁.g * P₂.g)
      = C (P₂.g.eval 1)⁻¹ * (C P₂.ν * (revTrunc D₁ (v₁ : ℝ[X]) - C ((v₁ : ℝ[X]).coeff 0) * P₁.g)) *
            P₂.f +
          C (P₁.g.eval 1)⁻¹ * P₁.g *
            ((revTrunc D₂ (v₂ : ℝ[X]) - C ((v₂ : ℝ[X]).coeff 0) * P₂.g) +
              C P₂.ν * C (P₁.polySystem.c v₁) * (C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f))) -
          (C (P₁.g.eval 1)⁻¹ * C (P₁.g.eval 1)) * C P₂.ν * C ((v₁ : ℝ[X]).coeff 0) * P₁.g *
            (C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f)) := by
        rw [hmul1]; ring
    _ = C (P₂.g.eval 1)⁻¹ * (C P₂.ν * (revTrunc D₁ (v₁ : ℝ[X]) - C ((v₁ : ℝ[X]).coeff 0) * P₁.g)) *
            P₂.f +
          C (P₁.g.eval 1)⁻¹ * P₁.g *
            ((revTrunc D₂ (v₂ : ℝ[X]) - C ((v₂ : ℝ[X]).coeff 0) * P₂.g) +
              (C P₂.ν * (C (P₁.polySystem.c v₁) - C ((v₁ : ℝ[X]).coeff 0) * C (P₁.g.eval 1))) *
                (C (P₂.g.eval 1)⁻¹ * (P₂.g - P₂.f))) := by
        ring

theorem bezoutMap_h (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.h (bezoutMap P₁ P₂ p) =
      (coupled P₁.polySystem P₂.polySystem).h p := by
  rw [RankOneSystem.h_apply, RankOneSystem.h_apply, bezoutMap_X_symm, bezoutMap_c]

theorem bezoutMap_φ (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.φ (bezoutMap P₁ P₂ p) =
      (coupled P₁.polySystem P₂.polySystem).φ p := by
  rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply, bezoutMap_c, bezoutMap_h]

theorem bezoutMap_U (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.U (bezoutMap P₁ P₂ p) =
      bezoutMap P₁ P₂ ((coupled P₁.polySystem P₂.polySystem).U p) := by
  rw [RankOneSystem.U_apply, RankOneSystem.U_apply, map_add, map_smul, bezoutMap_e, bezoutMap_φ]

theorem bezoutMap_A (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.A (bezoutMap P₁ P₂ p) =
      bezoutMap P₁ P₂ ((coupled P₁.polySystem P₂.polySystem).A p) := by
  rw [RankOneSystem.A_apply, RankOneSystem.A_apply, map_neg, bezoutMap_X, bezoutMap_U]

theorem bezoutMap_B (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.B (bezoutMap P₁ P₂ p) =
      bezoutMap P₁ P₂ ((coupled P₁.polySystem P₂.polySystem).B p) := by
  rw [RankOneSystem.B_apply, RankOneSystem.B_apply, map_neg, bezoutMap_X]

theorem bezoutMap_observation (p : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.observation (bezoutMap P₁ P₂ p) =
      (coupled P₁.polySystem P₂.polySystem).observation p := by
  ext n
  rw [RankOneSystem.observation_apply, RankOneSystem.observation_apply]
  have hz_pos : ∀ (k : ℕ) (q : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂),
      ((P₁.productPair P₂).polySystem.X ^ k) (bezoutMap P₁ P₂ q) =
        bezoutMap P₁ P₂ (((coupled P₁.polySystem P₂.polySystem).X ^ k) q) := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, bezoutMap_X]
  have hz_neg : ∀ (k : ℕ) (q : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂),
      ((P₁.productPair P₂).polySystem.X.symm ^ k) (bezoutMap P₁ P₂ q) =
        bezoutMap P₁ P₂ (((coupled P₁.polySystem P₂.polySystem).X.symm ^ k) q) := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        ih, bezoutMap_X_symm]
  have hz : ∀ k : ℤ, ∀ q : Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂,
      ((P₁.productPair P₂).polySystem.X ^ k) (bezoutMap P₁ P₂ q) =
        bezoutMap P₁ P₂ (((coupled P₁.polySystem P₂.polySystem).X ^ k) q) := by
    intro k q
    cases k with
    | ofNat m => simpa using hz_pos m q
    | negSucc m =>
      have h1 : (P₁.productPair P₂).polySystem.X ^ Int.negSucc m =
          (P₁.productPair P₂).polySystem.X.symm ^ (m + 1) := by
        rw [zpow_negSucc, ← inv_pow]; rfl
      have h2 : (coupled P₁.polySystem P₂.polySystem).X ^ Int.negSucc m =
          (coupled P₁.polySystem P₂.polySystem).X.symm ^ (m + 1) := by
        rw [zpow_negSucc, ← inv_pow]; rfl
      rw [h1, h2]
      exact hz_neg (m + 1) q
  rw [hz n p, bezoutMap_c]

/-- Sheared-coordinate return formulas (Eq. (4.4) of Part I). -/
theorem bezoutMap_unsheared_X (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.X (unshearedBezoutMap P₁ P₂ (v₁, u)) =
      unshearedBezoutMap P₁ P₂
        (P₁.polySystem.X v₁, P₂.polySystem.X u + P₁.polySystem.μ (P₁.polySystem.X v₁) • P₂.poly_e) := by
  have h : unshearedBezoutMap P₁ P₂ (v₁, u) =
      bezoutMap P₁ P₂ ((shearEquiv P₁ P₂).symm (v₁, u)) := by
    rw [bezoutMap_eq_unsheared, LinearEquiv.apply_symm_apply]
  rw [h, bezoutMap_X, bezoutMap_eq_unsheared]
  congr 1
  simp only [shearEquiv_symm_apply, shearEquiv_apply, coupled_X_apply, Prod.mk.injEq, true_and,
    SpectralPair.polySystem_e, sub_eq_add_neg, map_add, map_neg, map_smul, smul_add]
  have hμ : P₁.polySystem.μ (P₁.polySystem.X v₁) =
      P₁.polySystem.c (P₁.polySystem.X v₁) + P₁.polySystem.c v₁ := by
    rw [RankOneSystem.μ_apply, RankOneSystem.h_X]
  rw [hμ, add_smul]
  abel

theorem bezoutMap_unsheared_X_symm (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.X.symm (unshearedBezoutMap P₁ P₂ (v₁, u)) =
      unshearedBezoutMap P₁ P₂
        (P₁.polySystem.X.symm v₁,
          P₂.polySystem.X.symm u - P₁.polySystem.μ v₁ • P₂.polySystem.X.symm P₂.poly_e) := by
  have h : unshearedBezoutMap P₁ P₂ (v₁, u) =
      bezoutMap P₁ P₂ ((shearEquiv P₁ P₂).symm (v₁, u)) := by
    rw [bezoutMap_eq_unsheared, LinearEquiv.apply_symm_apply]
  rw [h, bezoutMap_X_symm, bezoutMap_eq_unsheared]
  congr 1
  change (P₁.polySystem.X.symm v₁,
      P₂.polySystem.X.symm (u - P₁.polySystem.c v₁ • P₂.poly_e) -
        P₁.polySystem.c (P₁.polySystem.X.symm v₁) •
          (P₂.poly_e + P₂.polySystem.X.symm P₂.poly_e) +
        P₁.polySystem.c (P₁.polySystem.X.symm v₁) • P₂.poly_e) =
    (P₁.polySystem.X.symm v₁,
      P₂.polySystem.X.symm u - P₁.polySystem.μ v₁ • P₂.polySystem.X.symm P₂.poly_e)
  rw [map_sub, map_smul, RankOneSystem.μ_apply, RankOneSystem.h_apply]
  rw [add_smul, smul_add]
  congr 1
  abel

theorem bezoutMap_unsheared_E (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.E (unshearedBezoutMap P₁ P₂ (v₁, u)) =
      unshearedBezoutMap P₁ P₂
        (P₂.ν • P₁.polySystem.E v₁, P₂.polySystem.E u - (P₂.ν * P₁.polySystem.μ v₁) • P₂.poly_e) := by
  have h : unshearedBezoutMap P₁ P₂ (v₁, u) =
      bezoutMap P₁ P₂ ((shearEquiv P₁ P₂).symm (v₁, u)) := by
    rw [bezoutMap_eq_unsheared, LinearEquiv.apply_symm_apply]
  rw [h, bezoutMap_E, bezoutMap_eq_unsheared]
  congr 1
  simp only [shearEquiv_symm_apply, shearEquiv_apply, coupled_E_apply, Prod.mk.injEq,
    map_sub, map_smul]
  refine ⟨rfl, ?_⟩
  rw [← SpectralPair.polySystem_e P₂, P₂.polySystem.E_e, P₁.polySystem.c_E, RankOneSystem.μ_apply,
    RankOneSystem.h_apply]
  simp only [SpectralPair.polySystem_ν, SpectralPair.polySystem_e, smul_eq_mul, smul_smul,
    mul_add]
  module

theorem bezoutMap_unsheared_U (v₁ : Polynomial.degreeLT ℝ D₁) (u : Polynomial.degreeLT ℝ D₂) :
    (P₁.productPair P₂).polySystem.U (unshearedBezoutMap P₁ P₂ (v₁, u)) =
      unshearedBezoutMap P₁ P₂
        (v₁ + (P₂.ν * P₁.polySystem.φ v₁ + P₂.polySystem.φ u) • P₁.poly_e,
          u + (P₂.ν * P₁.polySystem.φ v₁ + P₂.polySystem.φ u) • P₂.poly_e) := by
  have hφ : (P₁.productPair P₂).polySystem.φ (unshearedBezoutMap P₁ P₂ (v₁, u)) =
      P₂.ν * P₁.polySystem.φ v₁ + P₂.polySystem.φ u := by
    rw [SpectralPair.polySystem_φ_apply, unshearedBezoutMap_val, Polynomial.coeff_add,
      Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      Polynomial.mul_coeff_zero]
    simp only [SpectralPair.productPair, Polynomial.eval_mul, Polynomial.coeff_C_zero,
      P₂.f_coeff_zero, P₁.g_coeff_zero, SpectralPair.polySystem_φ_apply]
    have hg1 : (P₁.g.eval 1)⁻¹ * P₁.g.eval 1 = 1 := inv_mul_cancel₀ P₁.g_at_one
    have hg2 : (P₂.g.eval 1)⁻¹ * P₂.g.eval 1 = 1 := inv_mul_cancel₀ P₂.g_at_one
    calc
      -(((P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]).coeff 0 * P₂.ν +
            (P₁.g.eval 1)⁻¹ * 1 * (u : ℝ[X]).coeff 0) * (P₁.g.eval 1 * P₂.g.eval 1))
        = -(((P₂.g.eval 1)⁻¹ * P₂.g.eval 1) * (v₁ : ℝ[X]).coeff 0 * P₂.ν * P₁.g.eval 1 +
            ((P₁.g.eval 1)⁻¹ * P₁.g.eval 1) * (u : ℝ[X]).coeff 0 * P₂.g.eval 1) := by ring
      _ = -(1 * (v₁ : ℝ[X]).coeff 0 * P₂.ν * P₁.g.eval 1 +
            1 * (u : ℝ[X]).coeff 0 * P₂.g.eval 1) := by rw [hg2, hg1]
      _ = P₂.ν * -((v₁ : ℝ[X]).coeff 0 * P₁.g.eval 1) +
            -((u : ℝ[X]).coeff 0 * P₂.g.eval 1) := by ring
  rw [RankOneSystem.U_apply, hφ]
  have he12 : (P₁.productPair P₂).polySystem.e = unshearedBezoutMap P₁ P₂ (P₁.poly_e, P₂.poly_e) := by
    apply Subtype.ext
    rw [SpectralPair.polySystem_e, SpectralPair.poly_e_val, unshearedBezoutMap_val,
      SpectralPair.poly_e_val, SpectralPair.poly_e_val]
    simp only [SpectralPair.productPair, Polynomial.eval_mul, mul_inv, Polynomial.C_mul]
    ring
  rw [he12, ← map_smul, ← map_add]
  rfl

/-- Exact kernel equivalence `degreeLT ℝ (deg gcd(g₁, f₂)) ≃ₗ[ℝ] ker(unshearedBezoutMap)`. -/
def unshearedBezoutKerEquiv :
    Polynomial.degreeLT ℝ (EuclideanDomain.gcd P₁.g P₂.f).natDegree ≃ₗ[ℝ]
      LinearMap.ker (unshearedBezoutMap P₁ P₂) :=
  let D₀ : ℝ[X] := EuclideanDomain.gcd P₁.g P₂.f
  let g₁' : ℝ[X] := P₁.g / D₀
  let f₂' : ℝ[X] := P₂.f / D₀
  have hD0_dvd_g : D₀ ∣ P₁.g := EuclideanDomain.gcd_dvd_left _ _
  have hD0_dvd_f : D₀ ∣ P₂.f := EuclideanDomain.gcd_dvd_right _ _
  have hD0_ne : D₀ ≠ 0 := by intro h0; exact absurd (by simpa [h0] using hD0_dvd_g) P₁.g_ne_zero
  have hg_fac : D₀ * g₁' = P₁.g := EuclideanDomain.mul_div_cancel' hD0_ne hD0_dvd_g
  have hf_fac : D₀ * f₂' = P₂.f := EuclideanDomain.mul_div_cancel' hD0_ne hD0_dvd_f
  have hg1'_ne : g₁' ≠ 0 := by intro h0; exact P₁.g_ne_zero (by rw [← hg_fac, h0, mul_zero])
  have hf2'_ne : f₂' ≠ 0 := by intro h0; exact P₂.f_ne_zero (by rw [← hf_fac, h0, mul_zero])
  have hcop : IsCoprime g₁' f₂' := by
    refine ⟨EuclideanDomain.gcdA P₁.g P₂.f, EuclideanDomain.gcdB P₁.g P₂.f, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P₁.g P₂.f
    apply mul_left_cancel₀ hD0_ne
    calc
      D₀ * (EuclideanDomain.gcdA P₁.g P₂.f * g₁' + EuclideanDomain.gcdB P₁.g P₂.f * f₂')
        = (D₀ * g₁') * EuclideanDomain.gcdA P₁.g P₂.f + (D₀ * f₂') * EuclideanDomain.gcdB P₁.g P₂.f := by
            ring
      _ = P₁.g * EuclideanDomain.gcdA P₁.g P₂.f + P₂.f * EuclideanDomain.gcdB P₁.g P₂.f := by
            rw [hg_fac, hf_fac]
      _ = D₀ := hbez.symm
      _ = D₀ * 1 := (mul_one D₀).symm
  have hg1'_deg : g₁'.natDegree + D₀.natDegree = D₁ := by
    rw [add_comm, ← Polynomial.natDegree_mul hD0_ne hg1'_ne, hg_fac, P₁.g_deg]
  have hf2'_deg : f₂'.natDegree + D₀.natDegree = D₂ := by
    rw [add_comm, ← Polynomial.natDegree_mul hD0_ne hf2'_ne, hf_fac, P₂.f_deg]
  let kerFun : Polynomial.degreeLT ℝ D₀.natDegree → LinearMap.ker (unshearedBezoutMap P₁ P₂) :=
    fun r =>
      ⟨(⟨C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) * g₁', by
          have hr' : C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) ∈ Polynomial.degreeLT ℝ D₀.natDegree := by
            simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₁.g.eval 1)⁻¹ r.property
          have hmem : C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) * g₁' ∈
              Polynomial.degreeLT ℝ (D₀.natDegree + g₁'.natDegree) :=
            mul_mem_degreeLT hr' le_rfl
          rwa [add_comm, hg1'_deg] at hmem⟩,
        ⟨-(C (P₂.g.eval 1)⁻¹ * (r : ℝ[X]) * f₂'), by
          have hr' : -(C (P₂.g.eval 1)⁻¹ * (r : ℝ[X])) ∈ Polynomial.degreeLT ℝ D₀.natDegree := by
            apply Submodule.neg_mem
            simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (P₂.g.eval 1)⁻¹ r.property
          have hmem : -(C (P₂.g.eval 1)⁻¹ * (r : ℝ[X])) * f₂' ∈
              Polynomial.degreeLT ℝ (D₀.natDegree + f₂'.natDegree) :=
            mul_mem_degreeLT hr' le_rfl
          rw [add_comm, hf2'_deg] at hmem
          rwa [← neg_mul]⟩), by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        rw [unshearedBezoutMap_val, Submodule.coe_zero]
        calc
          C (P₂.g.eval 1)⁻¹ * (C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) * g₁') * P₂.f +
              C (P₁.g.eval 1)⁻¹ * P₁.g * -(C (P₂.g.eval 1)⁻¹ * (r : ℝ[X]) * f₂')
            = C (P₂.g.eval 1)⁻¹ * (C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) * g₁') * (D₀ * f₂') +
                C (P₁.g.eval 1)⁻¹ * (D₀ * g₁') * -(C (P₂.g.eval 1)⁻¹ * (r : ℝ[X]) * f₂') :=
              congrArg₂ (· + ·) (by rw [hf_fac]) (by rw [hg_fac])
          _ = 0 := by ring⟩
  LinearEquiv.ofBijective
    { toFun := kerFun
      map_add' := fun r s => by
        apply Subtype.ext
        simp only [Submodule.coe_add]
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, kerFun] <;> ring
      map_smul' := fun a r => by
        apply Subtype.ext
        simp only [SetLike.val_smul]
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, kerFun,
            Polynomial.smul_eq_C_mul, RingHom.id_apply] <;> ring }
    (by
      constructor
      · intro r s hrs
        apply Subtype.ext
        have h1 : C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) * g₁' = C (P₁.g.eval 1)⁻¹ * (s : ℝ[X]) * g₁' :=
          congrArg (fun x : LinearMap.ker (unshearedBezoutMap P₁ P₂) => ((x.1.1 : Polynomial.degreeLT ℝ D₁) : ℝ[X])) hrs
        have h2 : C (P₁.g.eval 1)⁻¹ * (r : ℝ[X]) = C (P₁.g.eval 1)⁻¹ * (s : ℝ[X]) :=
          mul_right_cancel₀ hg1'_ne h1
        exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero P₁.g_at_one)) h2
      · rintro ⟨⟨v₁, u⟩, hker⟩
        rw [LinearMap.mem_ker] at hker
        have hv_eq := congrArg Subtype.val hker
        rw [unshearedBezoutMap_val, Submodule.coe_zero] at hv_eq
        have heq0 : D₀ * (C (P₁.g.eval 1) * (v₁ : ℝ[X]) * f₂' + C (P₂.g.eval 1) * (u : ℝ[X]) * g₁') = 0 := by
          have hsc := congrArg (C (P₁.g.eval 1 * P₂.g.eval 1) * ·) hv_eq
          simp only [mul_zero] at hsc
          have hg1 : C (P₁.g.eval 1) * C (P₁.g.eval 1)⁻¹ = 1 := by
            rw [← C_mul, mul_inv_cancel₀ P₁.g_at_one, C_1]
          have hg2 : C (P₂.g.eval 1) * C (P₂.g.eval 1)⁻¹ = 1 := by
            rw [← C_mul, mul_inv_cancel₀ P₂.g_at_one, C_1]
          calc
            D₀ * (C (P₁.g.eval 1) * (v₁ : ℝ[X]) * f₂' + C (P₂.g.eval 1) * (u : ℝ[X]) * g₁')
              = C (P₁.g.eval 1) * (C (P₂.g.eval 1) * C (P₂.g.eval 1)⁻¹) * (v₁ : ℝ[X]) * (D₀ * f₂') +
                  C (P₂.g.eval 1) * (C (P₁.g.eval 1) * C (P₁.g.eval 1)⁻¹) * (D₀ * g₁') * (u : ℝ[X]) := by
                rw [hg2, hg1]; ring
            _ = C (P₁.g.eval 1 * P₂.g.eval 1) *
                  (C (P₂.g.eval 1)⁻¹ * (v₁ : ℝ[X]) * P₂.f +
                    C (P₁.g.eval 1)⁻¹ * P₁.g * (u : ℝ[X])) := by
                rw [C_mul, hg_fac, hf_fac]; ring
            _ = 0 := hsc
        have hsum0 : C (P₁.g.eval 1) * (v₁ : ℝ[X]) * f₂' + C (P₂.g.eval 1) * (u : ℝ[X]) * g₁' = 0 :=
          (mul_eq_zero.mp heq0).resolve_left hD0_ne
        have hdvd_mul : g₁' ∣ (C (P₁.g.eval 1) * (v₁ : ℝ[X])) * f₂' :=
          ⟨-(C (P₂.g.eval 1) * (u : ℝ[X])), by linear_combination hsum0⟩
        have hdvd_v1 : g₁' ∣ C (P₁.g.eval 1) * (v₁ : ℝ[X]) :=
          hcop.dvd_of_dvd_mul_right hdvd_mul
        rcases hdvd_v1 with ⟨r0, hr0⟩
        have hr0_deg : r0 ∈ Polynomial.degreeLT ℝ D₀.natDegree := by
          rw [Polynomial.mem_degreeLT]
          by_cases hr00 : r0 = 0
          · simp [hr00]
          · rw [Polynomial.degree_eq_natDegree hr00, Nat.cast_lt]
            have hdeg_lhs : (C (P₁.g.eval 1) * (v₁ : ℝ[X])).natDegree < D₁ := by
              rw [Polynomial.natDegree_C_mul P₁.g_at_one]
              exact natDegree_lt_of_mem_degreeLT P₁.hd_pos v₁.property
            have hdeg_rhs : (g₁' * r0).natDegree = g₁'.natDegree + r0.natDegree :=
              Polynomial.natDegree_mul hg1'_ne hr00
            rw [hr0, hdeg_rhs] at hdeg_lhs
            omega
        refine ⟨⟨r0, hr0_deg⟩, ?_⟩
        apply Subtype.ext
        have hv1_eq : C (P₁.g.eval 1)⁻¹ * r0 * g₁' = (v₁ : ℝ[X]) := by
          apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr P₁.g_at_one)
          calc
            C (P₁.g.eval 1) * (C (P₁.g.eval 1)⁻¹ * r0 * g₁')
              = (C (P₁.g.eval 1) * C (P₁.g.eval 1)⁻¹) * (g₁' * r0) := by ring
            _ = g₁' * r0 := by rw [← C_mul, mul_inv_cancel₀ P₁.g_at_one, C_1, one_mul]
            _ = C (P₁.g.eval 1) * (v₁ : ℝ[X]) := hr0.symm
        have hu_eq : -(C (P₂.g.eval 1)⁻¹ * r0 * f₂') = (u : ℝ[X]) := by
          rw [hr0] at hsum0
          have hg1'_eq0 : g₁' * (r0 * f₂' + C (P₂.g.eval 1) * (u : ℝ[X])) = 0 := by
            linear_combination hsum0
          have hr_eq0 : r0 * f₂' + C (P₂.g.eval 1) * (u : ℝ[X]) = 0 :=
            (mul_eq_zero.mp hg1'_eq0).resolve_left hg1'_ne
          apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr P₂.g_at_one)
          calc
            C (P₂.g.eval 1) * -(C (P₂.g.eval 1)⁻¹ * r0 * f₂')
              = -(C (P₂.g.eval 1) * C (P₂.g.eval 1)⁻¹) * (r0 * f₂') := by ring
            _ = (-1) * (r0 * f₂') := by rw [← C_mul, mul_inv_cancel₀ P₂.g_at_one, C_1]
            _ = C (P₂.g.eval 1) * (u : ℝ[X]) := by linear_combination -hr_eq0
        apply Prod.ext <;> apply Subtype.ext
        · exact hv1_eq
        · exact hu_eq)

/-- Exact kernel equivalence `degreeLT ℝ (deg gcd(g₁, f₂)) ≃ₗ[ℝ] ker(bezoutMap)`. -/
def bezoutKerEquiv :
    Polynomial.degreeLT ℝ (EuclideanDomain.gcd P₁.g P₂.f).natDegree ≃ₗ[ℝ]
      LinearMap.ker (bezoutMap P₁ P₂) :=
  (unshearedBezoutKerEquiv P₁ P₂).trans
    { toFun := fun ⟨p, hp⟩ => ⟨(shearEquiv P₁ P₂).symm p, by
        rw [LinearMap.mem_ker, bezoutMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp hp⟩
      invFun := fun ⟨p, hp⟩ => ⟨shearEquiv P₁ P₂ p, by
        rw [LinearMap.mem_ker]
        exact LinearMap.mem_ker.mp hp⟩
      map_add' := fun p q => by apply Subtype.ext; simp [map_add]
      map_smul' := fun r p => by apply Subtype.ext; simp [map_smul]
      left_inv := fun ⟨p, hp⟩ => by apply Subtype.ext; simp
      right_inv := fun ⟨p, hp⟩ => by apply Subtype.ext; simp }

/-- Kernel dimension formula in Proposition 4.2 (`dim ker Ψ = deg gcd(g₁, f₂)`). -/
theorem bezoutMap_ker_finrank :
    Module.finrank ℝ (LinearMap.ker (bezoutMap P₁ P₂)) =
      (EuclideanDomain.gcd P₁.g P₂.f).natDegree := by
  rw [← (bezoutKerEquiv P₁ P₂).finrank_eq, finrank_degreeLT]

/-- Link to `HGM.Cancellation.finrank_boundedKernel`: for any coprime quotients `(A, B)`,
`ker (bezoutMap P₁ P₂)` has the same dimension as `Cancellation.boundedKernel`. -/
theorem bezoutMap_ker_finrank_eq_boundedKernel (A B : ℝ[X])
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (bezoutMap P₁ P₂)) =
      Module.finrank ℝ (HGM.Cancellation.boundedKernel A B 1
        (EuclideanDomain.gcd P₁.g P₂.f).natDegree) := by
  rw [bezoutMap_ker_finrank]
  symm
  first
    | exact HGM.Cancellation.finrank_boundedKernel hAB hA hB one_ne_zero
    | exact HGM.Cancellation.finrank_boundedKernel A B 1
        (EuclideanDomain.gcd P₁.g P₂.f).natDegree hAB hA hB one_ne_zero

/-- Bijectivity criterion in Proposition 4.2: `Ψ` is bijective iff `gcd(g₁, f₂) = 1`. -/
theorem bezoutMap_bijective_iff :
    Function.Bijective (bezoutMap P₁ P₂) ↔ IsCoprime P₁.g P₂.f := by
  have hinj_iff : Function.Injective (bezoutMap P₁ P₂) ↔ IsCoprime P₁.g P₂.f := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, bezoutMap_ker_finrank]
    have hne : EuclideanDomain.gcd P₁.g P₂.f ≠ 0 := by
      intro h0
      have hd := EuclideanDomain.gcd_dvd_left P₁.g P₂.f
      rw [h0, zero_dvd_iff] at hd
      exact P₁.g_ne_zero hd
    constructor
    · intro hdeg
      have hdeg0 : EuclideanDomain.gcd P₁.g P₂.f = C ((EuclideanDomain.gcd P₁.g P₂.f).coeff 0) :=
        Polynomial.degree_le_zero_iff.mp (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hdeg)
      have hc0 : (EuclideanDomain.gcd P₁.g P₂.f).coeff 0 ≠ 0 := fun h0 => by
        rw [h0, C_0] at hdeg0
        exact hne hdeg0
      have hunit : IsUnit (EuclideanDomain.gcd P₁.g P₂.f) := by
        rw [hdeg0]
        exact isUnit_C.mpr hc0.isUnit
      have hbez := EuclideanDomain.gcd_eq_gcd_ab P₁.g P₂.f
      obtain ⟨u, hu⟩ := hunit
      refine ⟨u.inv * EuclideanDomain.gcdA P₁.g P₂.f,
        u.inv * EuclideanDomain.gcdB P₁.g P₂.f, ?_⟩
      calc
        (u.inv * EuclideanDomain.gcdA P₁.g P₂.f) * P₁.g +
            (u.inv * EuclideanDomain.gcdB P₁.g P₂.f) * P₂.f
          = u.inv * (P₁.g * EuclideanDomain.gcdA P₁.g P₂.f +
              P₂.f * EuclideanDomain.gcdB P₁.g P₂.f) := by ring
        _ = u.inv * (u : ℝ[X]) := by rw [← hbez, hu]
        _ = 1 := u.inv_mul
    · intro hcop
      have hunit : IsUnit (EuclideanDomain.gcd P₁.g P₂.f) :=
        EuclideanDomain.gcd_isUnit_iff.mpr hcop
      obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hunit
      rw [← hc, Polynomial.natDegree_C]
  have hdim : Module.finrank ℝ (Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) =
      Module.finrank ℝ (Polynomial.degreeLT ℝ (D₁ + D₂)) := by
    rw [Module.finrank_prod, finrank_degreeLT, finrank_degreeLT, finrank_degreeLT]
  constructor
  · intro hbij
    exact hinj_iff.mp hbij.injective
  · intro hcop
    have hinj := hinj_iff.mpr hcop
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Bijective Bézout equivalence whenever `gcd(g₁, f₂) = 1`. -/
def bezoutEquiv (hcop : IsCoprime P₁.g P₂.f) :
    (Polynomial.degreeLT ℝ D₁ × Polynomial.degreeLT ℝ D₂) ≃ₗ[ℝ]
      Polynomial.degreeLT ℝ (D₁ + D₂) :=
  LinearEquiv.ofBijective (bezoutMap P₁ P₂) ((bezoutMap_bijective_iff P₁ P₂).mpr hcop)

end Bezout

/-- Helper: `X - c` is coprime to any polynomial `P` with `P.eval c ≠ 0`. -/
theorem isCoprime_X_sub_C_of_eval_ne_zero {c : ℝ} {P : ℝ[X]} (hc : P.eval c ≠ 0) :
    IsCoprime (X - C c) P := by
  have hdvd : X - C c ∣ P - C (P.eval c) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-(C (P.eval c)⁻¹ * q), C (P.eval c)⁻¹, ?_⟩
  have heq : P - (X - C c) * q = C (P.eval c) := by
    rw [← hq]; ring
  calc
    -(C (P.eval c)⁻¹ * q) * (X - C c) + C (P.eval c)⁻¹ * P
      = C (P.eval c)⁻¹ * (P - (X - C c) * q) := by ring
    _ = C (P.eval c)⁻¹ * C (P.eval c) := by rw [heq]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]

private theorem isCoprime_of_dvd {a b x y : ℝ[X]} (h : IsCoprime a b) (hx : x ∣ a) (hy : y ∣ b) :
    IsCoprime x y := by
  rcases h with ⟨u, v, huv⟩
  rcases hx with ⟨a', rfl⟩
  rcases hy with ⟨b', rfl⟩
  exact ⟨u * a', v * b', by linear_combination huv⟩

/-- For triples `T₁, T₂`, `deg gcd(T₁.g, T₂.f) = deg gcd(T₁.q, T₂.p)`. -/
theorem triple_gcd_g_f_natDegree (T₁ T₂ : Triple) :
    (EuclideanDomain.gcd T₁.g T₂.f).natDegree =
      (EuclideanDomain.gcd T₁.q.poly T₂.p.poly).natDegree := by
  have h1 : IsCoprime ((X + 1 : ℝ[X]) ^ T₁.kappa2) T₂.f := by
    apply IsCoprime.pow_left
    have h := isCoprime_X_sub_C_of_eval_ne_zero (c := (-1 : ℝ)) T₂.f_eval_neg_one_ne_zero
    simpa [sub_neg_eq_add] using h
  have h2 : IsCoprime ((X - 1 : ℝ[X]) ^ T₂.kappa1) T₁.g := by
    apply IsCoprime.pow_left
    exact isCoprime_X_sub_C_of_eval_ne_zero T₁.g_eval_one_ne_zero
  have hdvd1 : EuclideanDomain.gcd T₁.g T₂.f ∣ EuclideanDomain.gcd T₁.q.poly T₂.p.poly := by
    have hdg : EuclideanDomain.gcd T₁.g T₂.f ∣ (X + 1 : ℝ[X]) ^ T₁.kappa2 * T₁.q.poly := by
      rw [← Triple.g]; exact EuclideanDomain.gcd_dvd_left T₁.g T₂.f
    have hdf : EuclideanDomain.gcd T₁.g T₂.f ∣ (X - 1 : ℝ[X]) ^ T₂.kappa1 * T₂.p.poly := by
      rw [← Triple.f]; exact EuclideanDomain.gcd_dvd_right T₁.g T₂.f
    apply EuclideanDomain.dvd_gcd
    · exact (isCoprime_of_dvd h1 dvd_rfl (EuclideanDomain.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_left hdg
    · exact (isCoprime_of_dvd h2 dvd_rfl (EuclideanDomain.gcd_dvd_left _ _)).symm.dvd_of_dvd_mul_left hdf
  have hdvd2 : EuclideanDomain.gcd T₁.q.poly T₂.p.poly ∣ EuclideanDomain.gcd T₁.g T₂.f := by
    apply EuclideanDomain.dvd_gcd
    · exact (EuclideanDomain.gcd_dvd_left _ _).trans (by rw [Triple.g]; exact dvd_mul_left _ _)
    · exact (EuclideanDomain.gcd_dvd_right _ _).trans (by rw [Triple.f]; exact dvd_mul_left _ _)
  have hne1 : EuclideanDomain.gcd T₁.g T₂.f ≠ 0 := by
    intro h0
    exact T₁.g_ne_zero (by simpa [h0] using EuclideanDomain.gcd_dvd_left T₁.g T₂.f)
  have hne2 : EuclideanDomain.gcd T₁.q.poly T₂.p.poly ≠ 0 := by
    intro h0
    exact T₁.q.ne_zero (by simpa [h0] using EuclideanDomain.gcd_dvd_left T₁.q.poly T₂.p.poly)
  exact le_antisymm
    (Polynomial.natDegree_le_of_dvd hdvd1 hne2)
    (Polynomial.natDegree_le_of_dvd hdvd2 hne1)

/-- Kernel dimension for actual triples: `dim ker(bezoutMap T₁ T₂) = deg gcd(q₁, p₂)`. -/
theorem triple_bezoutMap_ker_finrank (T₁ T₂ : Triple) :
    Module.finrank ℝ (LinearMap.ker (bezoutMap T₁.spectralPair T₂.spectralPair)) =
      (EuclideanDomain.gcd T₁.q.poly T₂.p.poly).natDegree := by
  rw [bezoutMap_ker_finrank, Triple.spectralPair_g, Triple.spectralPair_f,
    triple_gcd_g_f_natDegree]

/-- Exact coprimality equivalence `IsCoprime T₁.g T₂.f ↔ IsCoprime T₁.q.poly T₂.p.poly`. -/
theorem triple_isCoprime_g_f_iff (T₁ T₂ : Triple) :
    IsCoprime T₁.g T₂.f ↔ IsCoprime T₁.q.poly T₂.p.poly := by
  have h1 : IsCoprime ((X + 1 : ℝ[X]) ^ T₁.kappa2) T₂.f := by
    apply IsCoprime.pow_left
    have h := isCoprime_X_sub_C_of_eval_ne_zero (c := (-1 : ℝ)) T₂.f_eval_neg_one_ne_zero
    simpa [sub_neg_eq_add] using h
  have h2 : IsCoprime ((X - 1 : ℝ[X]) ^ T₂.kappa1) T₁.g := by
    apply IsCoprime.pow_left
    exact isCoprime_X_sub_C_of_eval_ne_zero T₁.g_eval_one_ne_zero
  constructor
  · intro hgf
    exact isCoprime_of_dvd hgf
      (by rw [Triple.g]; exact dvd_mul_left _ _)
      (by rw [Triple.f]; exact dvd_mul_left _ _)
  · intro hqp
    have h1q : IsCoprime ((X + 1 : ℝ[X]) ^ T₁.kappa2) T₂.p.poly :=
      isCoprime_of_dvd h1 dvd_rfl (by rw [Triple.f]; exact dvd_mul_left _ _)
    have hgp : IsCoprime T₁.g T₂.p.poly := by
      rw [Triple.g]; exact IsCoprime.mul_left h1q hqp
    have h2q : IsCoprime T₁.q.poly ((X - 1 : ℝ[X]) ^ T₂.kappa1) :=
      isCoprime_of_dvd (IsCoprime.symm h2) (by rw [Triple.g]; exact dvd_mul_left _ _) dvd_rfl
    have h12 : IsCoprime ((X + 1 : ℝ[X]) ^ T₁.kappa2) ((X - 1 : ℝ[X]) ^ T₂.kappa1) :=
      isCoprime_of_dvd h1 dvd_rfl (by rw [Triple.f]; exact dvd_mul_right _ _)
    have hg_x1 : IsCoprime T₁.g ((X - 1 : ℝ[X]) ^ T₂.kappa1) := by
      rw [Triple.g]; exact IsCoprime.mul_left h12 h2q
    rw [Triple.f]
    exact IsCoprime.mul_right hg_x1 hgp

/-! ### 4. Cancellation Embedding `ι_r` and Lemma 4.3 (`lem:cancel-embed`) -/

section CancelEmbed

private theorem eval_reverse_neg_one (r : ℝ[X]) :
    r.reverse.eval (-1) = (-1 : ℝ) ^ r.natDegree * r.eval (-1) := by
  have hrev_deg : r.reverse.natDegree < r.natDegree + 1 := by
    have hle : r.reverse.natDegree ≤ r.natDegree :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [Polynomial.coeff_reverse]
        dsimp [Polynomial.revAt]
        rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    omega
  conv_lhs => rw [poly_eq_sum_range r.reverse (r.natDegree + 1) hrev_deg]
  conv_rhs => rhs; rw [poly_eq_sum_range r (r.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => r.reverse.coeff k * (-1 : ℝ) ^ k) (r.natDegree + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ r.natDegree := by have := Finset.mem_range.mp hj; omega
  have hidx : r.natDegree + 1 - 1 - j = r.natDegree - j := by omega
  rw [hidx, Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self hj']
  have hpow : (-1 : ℝ) ^ (r.natDegree - j) = (-1 : ℝ) ^ r.natDegree * (-1 : ℝ) ^ j := by
    calc
      (-1 : ℝ) ^ (r.natDegree - j) = (-1 : ℝ) ^ (r.natDegree - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℝ) ^ (r.natDegree - j + j) * (-1 : ℝ) ^ j := by rw [pow_add]; ring
      _ = (-1 : ℝ) ^ r.natDegree * (-1 : ℝ) ^ j := by rw [Nat.sub_add_cancel hj']
  rw [hpow]; ring

theorem even_natDegree_of_reverse_eval_neg_one {r : ℝ[X]}
    (hrec : r.reverse = r) (hne : r.eval (-1) ≠ 0) : Even r.natDegree := by
  have h := congrArg (Polynomial.eval (-1 : ℝ)) hrec
  rw [eval_reverse_neg_one] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow, neg_one_mul] at h
  exact hne (by linarith)

/-- Spectral pair `P` multiplied by a reciprocal polynomial factor `r` of even degree `m`. -/
def SpectralPair.cancelPair {D m : ℕ} (P : SpectralPair D) (r : ℝ[X])
    (hr_mon : r.Monic) (hr_deg : r.natDegree = m)
    (hr_rec : r.reverse = r) (hr_even : Even m) (hr_one : r.eval 1 ≠ 0) :
    SpectralPair (D + m) where
  f := P.f * r
  g := P.g * r
  ν := P.ν
  ν_eq_pow := by rw [P.ν_eq_pow, pow_add, hr_even.neg_one_pow, mul_one]
  hd_pos := Nat.add_pos_left P.hd_pos m
  f_monic := P.f_monic.mul hr_mon
  g_monic := P.g_monic.mul hr_mon
  f_deg := by rw [Polynomial.natDegree_mul P.f_ne_zero hr_mon.ne_zero, P.f_deg, hr_deg]
  g_deg := by rw [Polynomial.natDegree_mul P.g_ne_zero hr_mon.ne_zero, P.g_deg, hr_deg]
  f_rec := by
    rw [Polynomial.reverse_mul_of_domain, P.f_rec, hr_rec]
    ring
  g_rec := by rw [Polynomial.reverse_mul_of_domain, P.g_rec, hr_rec]
  f_at_one := by simp [P.f_at_one]
  g_at_one := by simp [P.g_at_one, hr_one]

/-- Cancellation embedding `ι_r(v) = (r / r(1)) * v : ℝ[x]_{<D} →ₗ[ℝ] ℝ[x]_{<D+m}` (Lemma 4.3). -/
def cancelEmbed {D m : ℕ} (r : ℝ[X]) (hr_deg : r.natDegree = m) :
    Polynomial.degreeLT ℝ D →ₗ[ℝ] Polynomial.degreeLT ℝ (D + m) where
  toFun v := ⟨C (r.eval 1)⁻¹ * (v : ℝ[X]) * r, by
    have hv : C (r.eval 1)⁻¹ * (v : ℝ[X]) ∈ Polynomial.degreeLT ℝ D := by
      simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (r.eval 1)⁻¹ v.property
    exact mul_mem_degreeLT hv (le_of_eq hr_deg)⟩
  map_add' u v := by apply Subtype.ext; simp [mul_add, add_mul]
  map_smul' a v := by apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]; ring

@[simp] theorem cancelEmbed_val {D m : ℕ} (r : ℝ[X]) (hr_deg : r.natDegree = m)
    (v : Polynomial.degreeLT ℝ D) :
    ((cancelEmbed r hr_deg v : Polynomial.degreeLT ℝ (D + m)) : ℝ[X]) =
      C (r.eval 1)⁻¹ * (v : ℝ[X]) * r := rfl

theorem cancelEmbed_injective {D m : ℕ} {r : ℝ[X]} (hr_deg : r.natDegree = m)
    (hr_ne : r ≠ 0) (hr_one : r.eval 1 ≠ 0) :
    Function.Injective (cancelEmbed (D := D) r hr_deg) := by
  intro u v huv
  apply Subtype.ext
  have h1 := congrArg Subtype.val huv
  simp only [cancelEmbed_val] at h1
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hr_one)) (mul_right_cancel₀ hr_ne h1)

section Intertwining

variable {D m : ℕ} (P : SpectralPair D) (r : ℝ[X])
  (hr_mon : r.Monic) (hr_deg : r.natDegree = m)
  (hr_rec : r.reverse = r) (hr_even : Even m) (hr_one : r.eval 1 ≠ 0)

theorem cancelEmbed_e :
    cancelEmbed r hr_deg P.poly_e = (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).poly_e := by
  apply Subtype.ext
  rw [cancelEmbed_val, SpectralPair.poly_e_val, SpectralPair.poly_e_val]
  simp only [SpectralPair.cancelPair, Polynomial.eval_mul, mul_inv, Polynomial.C_mul]
  ring

theorem cancelEmbed_c (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.c (cancelEmbed r hr_deg v) =
      P.polySystem.c v := by
  rw [SpectralPair.polySystem_c_apply, SpectralPair.polySystem_c_apply, cancelEmbed_val,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
  calc
    (r.eval 1)⁻¹ * (v : ℝ[X]).eval 1 * r.eval 1
      = ((r.eval 1)⁻¹ * r.eval 1) * (v : ℝ[X]).eval 1 := by ring
    _ = (v : ℝ[X]).eval 1 := by rw [inv_mul_cancel₀ hr_one, one_mul]

theorem cancelEmbed_B (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polyB (cancelEmbed r hr_deg v) =
      cancelEmbed r hr_deg (P.polyB v) := by
  have hd := P.hd_pos
  have hv' : C (r.eval 1)⁻¹ * (v : ℝ[X]) ∈ Polynomial.degreeLT ℝ D := by
    simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (r.eval 1)⁻¹ v.property
  have htop : (C (r.eval 1)⁻¹ * (v : ℝ[X]) * r).coeff (D + m - 1) =
      (r.eval 1)⁻¹ * (v : ℝ[X]).coeff (D - 1) := by
    rw [top_coeff_mul_monic hv' hd hr_mon hr_deg, Polynomial.coeff_C_mul]
  apply Subtype.ext
  rw [SpectralPair.polyB_val, cancelEmbed_val, cancelEmbed_val, SpectralPair.polyB_val, htop]
  simp only [SpectralPair.cancelPair, Polynomial.C_mul, mul_sub, sub_mul]
  ring

theorem cancelEmbed_X (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.X (cancelEmbed r hr_deg v) =
      cancelEmbed r hr_deg (P.polySystem.X v) := by
  change -((P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polyB (cancelEmbed r hr_deg v)) =
    cancelEmbed r hr_deg (-P.polyB v)
  rw [map_neg, cancelEmbed_B]

theorem cancelEmbed_X_symm (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.X.symm (cancelEmbed r hr_deg v) =
      cancelEmbed r hr_deg (P.polySystem.X.symm v) := by
  apply (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.X.injective
  rw [LinearEquiv.apply_symm_apply, cancelEmbed_X, LinearEquiv.apply_symm_apply]

theorem cancelEmbed_E (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.E (cancelEmbed r hr_deg v) =
      cancelEmbed r hr_deg (P.polySystem.E v) := by
  have hr0 : r.coeff 0 = 1 := by
    have h := coeff_rec_of_reverse (one_mul 1) hr_deg (by simpa using hr_rec) (Nat.zero_le m)
    have htop : r.coeff m = 1 := by
      calc
        r.coeff m = r.coeff r.natDegree := by rw [hr_deg]
        _ = 1 := by rw [Polynomial.coeff_natDegree, hr_mon.leadingCoeff]
    rw [Nat.sub_zero, htop, one_mul] at h
    exact h.symm
  apply Subtype.ext
  change ((P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polyE (cancelEmbed r hr_deg v) : ℝ[X]) =
    ((cancelEmbed r hr_deg (P.polyE v) : Polynomial.degreeLT ℝ (D + m)) : ℝ[X])
  rw [SpectralPair.polyE_val, cancelEmbed_val, cancelEmbed_val, SpectralPair.polyE_val]
  have hm := revTrunc_mul_of_rec (D := D) (m := m) (ν := 1)
    (show C (r.eval 1)⁻¹ * (v : ℝ[X]) ∈ Polynomial.degreeLT ℝ D by
      simpa only [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ (r.eval 1)⁻¹ v.property)
    (one_mul 1) hr_deg (by simpa using hr_rec)
  rw [hm, revTrunc_C_mul, C_1, one_mul]
  simp only [SpectralPair.cancelPair, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hr0,
    mul_one, Polynomial.C_mul, mul_sub, sub_mul]
  ring

theorem cancelEmbed_h (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.h (cancelEmbed r hr_deg v) =
      P.polySystem.h v := by
  rw [RankOneSystem.h_apply, RankOneSystem.h_apply, cancelEmbed_X_symm, cancelEmbed_c]

theorem cancelEmbed_φ (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.φ (cancelEmbed r hr_deg v) =
      P.polySystem.φ v := by
  rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply, cancelEmbed_c, cancelEmbed_h]

theorem cancelEmbed_U (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.U (cancelEmbed r hr_deg v) =
      cancelEmbed r hr_deg (P.polySystem.U v) := by
  rw [RankOneSystem.U_apply, RankOneSystem.U_apply, SpectralPair.polySystem_e,
    SpectralPair.polySystem_e, map_add, map_smul, cancelEmbed_e, cancelEmbed_φ]

theorem cancelEmbed_A (v : Polynomial.degreeLT ℝ D) :
    (P.cancelPair r hr_mon hr_deg hr_rec hr_even hr_one).polySystem.A (cancelEmbed r hr_deg v) =
      cancelEmbed r hr_deg (P.polySystem.A v) := by
  rw [RankOneSystem.A_apply, RankOneSystem.A_apply, map_neg, cancelEmbed_X, cancelEmbed_U]

end Intertwining

/-- Linear embedding of `(T₁.product T₂).degreeLT` into the uncancelled product
`T₁.spectralPair.productPair T₂.spectralPair` by multiplying by the cancelled common factor
`r = T₁.cancellation T₂`. -/
def tripleProductCancelEmbed (T₁ T₂ : Triple) :
    Polynomial.degreeLT ℝ (T₁.product T₂).d →ₗ[ℝ]
      Polynomial.degreeLT ℝ ((T₁.product T₂).d + (T₁.cancellation T₂).poly.natDegree) :=
  cancelEmbed (T₁.cancellation T₂).poly rfl

theorem tripleProductCancelEmbed_cancelPair (T₁ T₂ : Triple) :
    ((T₁.product T₂).spectralPair.cancelPair (T₁.cancellation T₂).poly
        (T₁.cancellation T₂).monic rfl (T₁.cancellation T₂).reciprocal
        (T₁.cancellation T₂).even_degree (T₁.cancellation T₂).at_one_ne_zero).f =
      (T₁.spectralPair.productPair T₂.spectralPair).f ∧
    ((T₁.product T₂).spectralPair.cancelPair (T₁.cancellation T₂).poly
        (T₁.cancellation T₂).monic rfl (T₁.cancellation T₂).reciprocal
        (T₁.cancellation T₂).even_degree (T₁.cancellation T₂).at_one_ne_zero).g =
      (T₁.spectralPair.productPair T₂.spectralPair).g := by
  constructor
  · change (T₁.product T₂).f * (T₁.cancellation T₂).poly = T₁.f * T₂.f
    rw [mul_comm, T₁.cancellation_mul_product_f T₂]
  · change (T₁.product T₂).g * (T₁.cancellation T₂).poly = T₁.g * T₂.g
    rw [mul_comm, T₁.cancellation_mul_product_g T₂]

end CancelEmbed

private def degreeLTCongr {m n : ℕ} (h : m = n) :
    Polynomial.degreeLT ℝ m ≃ₗ[ℝ] Polynomial.degreeLT ℝ n :=
  h ▸ LinearEquiv.refl ℝ (Polynomial.degreeLT ℝ m)

private theorem degreeLTCongr_val {m n : ℕ} (h : m = n) (v : Polynomial.degreeLT ℝ m) :
    ((degreeLTCongr h v : Polynomial.degreeLT ℝ n) : ℝ[X]) = (v : ℝ[X]) := by
  cases h
  simp [degreeLTCongr]

/-! ### 5. Lift Cones and Corollary 4.5 (`cor:lifts`) -/

section Lifts

/-- Local coordinate equivalence `degreeLT ℝ D ≃ₗ[ℝ] (Fin D → ℝ)` using the monomial basis. -/
def degreeLTCoords (D : ℕ) : Polynomial.degreeLT ℝ D ≃ₗ[ℝ] (Fin D → ℝ) :=
  (monomialBasis D).equivFun

scoped instance degreeLTNormedAddCommGroup (D : ℕ) :
    NormedAddCommGroup (Polynomial.degreeLT ℝ D) :=
  NormedAddCommGroup.induced _ _ (degreeLTCoords D).toAddMonoidHom (degreeLTCoords D).injective

scoped instance degreeLTNormedSpace (D : ℕ) :
    NormedSpace ℝ (Polynomial.degreeLT ℝ D) :=
  NormedSpace.induced ℝ (Polynomial.degreeLT ℝ D) (Fin D → ℝ) (degreeLTCoords D).toLinearMap

/-- Canonical isomorphism identifying `Coupled.constantFactor` on `ℝ` with the degree-1
polynomial model for `Triple.elementary`. -/
def elementaryEquiv : ℝ ≃ₗ[ℝ] Polynomial.degreeLT ℝ 1 where
  toFun r := ⟨C r, by
    apply mem_degreeLT_iff_coeff.mpr
    intro k hk
    simp [Polynomial.coeff_C, show k ≠ 0 by omega]⟩
  invFun p := (p : ℝ[X]).coeff 0
  map_add' r s := by apply Subtype.ext; simp
  map_smul' a r := by apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]
  left_inv r := by simp
  right_inv p := by
    apply Subtype.ext
    ext k
    cases k with
    | zero => simp
    | succ k => simp [mem_degreeLT_iff_coeff.mp p.property (k + 1) (by omega)]

@[simp] theorem elementaryEquiv_apply (r : ℝ) :
    ((elementaryEquiv r : Polynomial.degreeLT ℝ 1) : ℝ[X]) = C r := rfl

theorem elementaryEquiv_e :
    elementaryEquiv constantFactor.e = Triple.elementary.spectralPair.poly_e := by
  apply Subtype.ext
  rw [elementaryEquiv_apply, SpectralPair.poly_e_val, Triple.spectralPair_g,
    Triple.spectralPair_f, Triple.elementary_g, Triple.elementary_f,
    show constantFactor.e = (1 : ℝ) from rfl]
  have hev : ((X + 1 : ℝ[X]).eval 1) = 2 := by norm_num
  have hsub : (X + 1 : ℝ[X]) - (X - 1) = C 2 := by
    rw [map_ofNat]
    ring
  rw [hev, hsub, ← Polynomial.C_mul]
  norm_num

theorem elementaryEquiv_X (r : ℝ) :
    Triple.elementary.spectralPair.polySystem.X (elementaryEquiv r) =
      elementaryEquiv (constantFactor.X r) := by
  apply Subtype.ext
  change ((Triple.elementary.spectralPair.polyXMap (elementaryEquiv r) :
    Polynomial.degreeLT ℝ 1) : ℝ[X]) = C r
  rw [SpectralPair.polyXMap_val, Triple.spectralPair_g, Triple.elementary_g,
    show Triple.elementary.d - 1 = 0 by rfl, elementaryEquiv_apply, Polynomial.coeff_C_zero]
  ring

theorem elementaryEquiv_E (r : ℝ) :
    Triple.elementary.spectralPair.polySystem.E (elementaryEquiv r) =
      elementaryEquiv (constantFactor.E r) := by
  apply Subtype.ext
  change ((Triple.elementary.spectralPair.polyE (elementaryEquiv r) :
    Polynomial.degreeLT ℝ 1) : ℝ[X]) = C (-r)
  rw [SpectralPair.polyE_val, Triple.spectralPair_g, Triple.elementary_g,
    elementaryEquiv_apply, Polynomial.coeff_C_zero]
  have hrev : revTrunc Triple.elementary.d (C r) = C r * X := by
    change ∑ k ∈ Finset.range 1, C ((C r).coeff k) * X ^ (1 - k) = C r * X
    simp
  rw [hrev]
  simp only [Polynomial.C_neg]
  ring

theorem elementaryEquiv_c (r : ℝ) :
    Triple.elementary.spectralPair.polySystem.c (elementaryEquiv r) = constantFactor.c r := by
  simp [SpectralPair.polySystem_c_apply]

/-- With elementary first factor this is the paper’s lift `Ψ₊(z, v) = Ψ(z, v + z e_T)`. -/
def bezoutLiftEquiv (T : Triple) :
    (ℝ × Polynomial.degreeLT ℝ T.d) ≃ₗ[ℝ] Polynomial.degreeLT ℝ (1 + T.d) :=
  (elementaryEquiv.prodCongr (LinearEquiv.refl ℝ _)).trans
    (bezoutEquiv Triple.elementary.spectralPair T.spectralPair (by
      rw [Triple.spectralPair_g, Triple.spectralPair_f, Triple.elementary_g]
      have h := isCoprime_X_sub_C_of_eval_ne_zero (c := (-1 : ℝ)) T.f_eval_neg_one_ne_zero
      simpa [sub_neg_eq_add] using h))

/-- Shearing equivalence on `ℝ × ℝ[x]_{<d}` matching `(r, w) ↦ (r, w + r e_T)`. -/
def liftShearEquiv (T : Triple) :
    (ℝ × Polynomial.degreeLT ℝ T.d) ≃ₗ[ℝ] (ℝ × Polynomial.degreeLT ℝ T.d) where
  toFun p := (p.1, p.2 + p.1 • T.spectralPair.poly_e)
  invFun p := (p.1, p.2 - p.1 • T.spectralPair.poly_e)
  map_add' p q := by apply Prod.ext <;> (simp [add_smul]; try abel)
  map_smul' a p := by apply Prod.ext <;> simp [smul_add, smul_smul]
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp

/-- Bézout map `Ψ(r, u) = r * T.f / T.g(1) + ((x + 1)/2) * u` with elementary first factor. -/
def unshearedLiftMap (T : Triple) :
    (ℝ × Polynomial.degreeLT ℝ T.d) ≃ₗ[ℝ] Polynomial.degreeLT ℝ (1 + T.d) :=
  (liftShearEquiv T).symm.trans (bezoutLiftEquiv T)

theorem unshearedLiftMap_val (T : Triple) (r : ℝ) (u : Polynomial.degreeLT ℝ T.d) :
    ((unshearedLiftMap T (r, u) : Polynomial.degreeLT ℝ (1 + T.d)) : ℝ[X]) =
      C ((T.g.eval 1)⁻¹ * r) * T.f + C (2⁻¹ : ℝ) * (X + 1) * (u : ℝ[X]) := by
  change ((bezoutLiftEquiv T (r, u - r • T.spectralPair.poly_e) :
    Polynomial.degreeLT ℝ (1 + T.d)) : ℝ[X]) = _
  dsimp [bezoutLiftEquiv, bezoutEquiv]
  rw [bezoutMap_val]
  simp only [elementaryEquiv_apply, Triple.spectralPair_g, Triple.spectralPair_f,
    Triple.elementary_g, SpectralPair.polySystem_c_apply, Polynomial.eval_C, Submodule.coe_sub,
    SetLike.val_smul, Polynomial.smul_eq_C_mul]
  have hev1 : ((X + 1 : ℝ[X]).eval 1) = 2 := by norm_num
  change C (T.g.eval 1)⁻¹ * C r * T.f +
      C ((X + 1 : ℝ[X]).eval 1)⁻¹ * (X + 1) *
        ((u : ℝ[X]) - C r * (T.spectralPair.poly_e : ℝ[X]) +
          C r * (T.spectralPair.poly_e : ℝ[X])) = _
  rw [hev1, sub_add_cancel, C_mul]

theorem bezoutLiftEquiv_eq_unsheared (T : Triple) (r : ℝ) (w : Polynomial.degreeLT ℝ T.d) :
    bezoutLiftEquiv T (r, w) = unshearedLiftMap T (r, w + r • T.spectralPair.poly_e) := by
  dsimp [unshearedLiftMap, liftShearEquiv]
  simp

/-- The polynomial formula for `Ψ₊(z, v) = z e⁺ + (x + 1)v/2` in `eq:unsheared-lift`. -/
theorem bezoutLiftEquiv_val (T : Triple) (z : ℝ) (v : Polynomial.degreeLT ℝ T.d) :
    ((bezoutLiftEquiv T (z, v) : Polynomial.degreeLT ℝ (1 + T.d)) : ℝ[X]) =
      C z * C ((2 * T.g.eval 1)⁻¹) * ((X + 1) * T.g - (X - 1) * T.f) +
        C (2⁻¹ : ℝ) * (X + 1) * (v : ℝ[X]) := by
  rw [bezoutLiftEquiv_eq_unsheared, unshearedLiftMap_val]
  simp only [Submodule.coe_add, SetLike.val_smul, Polynomial.smul_eq_C_mul,
    SpectralPair.poly_e_val, Triple.spectralPair_f, Triple.spectralPair_g, mul_inv_rev, map_mul]
  have h : (2 : ℝ[X]) * C (2⁻¹ : ℝ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  linear_combination -C z * C (T.g.eval 1)⁻¹ * T.f * h

/-- The explicit Bézout lift cone `Ψ₊(oddEvenC ...)` in `ℝ[x]_{<1+d}`. -/
def liftBezoutCone (T : Triple) (C : PointedCone ℝ (Polynomial.degreeLT ℝ T.d)) :
    PointedCone ℝ (Polynomial.degreeLT ℝ (1 + T.d)) :=
  (HGM.Composition.oddEvenC constantFactor T.spectralPair.polySystem
    HGM.Composition.constantInvariant.Z C).map (bezoutLiftEquiv T).toLinearMap

/-- The cone in the original `Ψ` coordinates `{ (r, u) | 0 ≤ r ∧ u ∈ C ∧ -E_T u + (2r) e_T ∈ C }`. -/
def unshearedLiftCone (T : Triple) (C : PointedCone ℝ (Polynomial.degreeLT ℝ T.d)) :
    PointedCone ℝ (ℝ × Polynomial.degreeLT ℝ T.d) where
  carrier := {p | 0 ≤ p.1 ∧ p.2 ∈ C ∧
    -T.spectralPair.polySystem.E p.2 + (2 * p.1) • T.spectralPair.poly_e ∈ C}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ ⟨hr1, hu1, hE1⟩ ⟨hr2, hu2, hE2⟩
    refine ⟨add_nonneg hr1 hr2, C.add_mem hu1 hu2, ?_⟩
    have hsum : -T.spectralPair.polySystem.E (u₁ + u₂) +
        (2 * (r₁ + r₂)) • T.spectralPair.poly_e =
        (-T.spectralPair.polySystem.E u₁ + (2 * r₁) • T.spectralPair.poly_e) +
        (-T.spectralPair.polySystem.E u₂ + (2 * r₂) • T.spectralPair.poly_e) := by
      rw [map_add, mul_add, add_smul]
      abel
    change -T.spectralPair.polySystem.E (u₁ + u₂) + (2 * (r₁ + r₂)) • T.spectralPair.poly_e ∈ C
    rw [hsum]
    exact C.add_mem hE1 hE2
  smul_mem' := by
    rintro ⟨a, ha⟩ ⟨r, u⟩ ⟨hr, hu, hE⟩
    refine ⟨mul_nonneg ha hr, C.smul_mem ha hu, ?_⟩
    have hsm : -T.spectralPair.polySystem.E (a • u) + (2 * (a * r)) • T.spectralPair.poly_e =
        a • (-T.spectralPair.polySystem.E u + (2 * r) • T.spectralPair.poly_e) := by
      rw [map_smul, smul_add, smul_neg, smul_smul]; congr 2; ring
    change -T.spectralPair.polySystem.E (a • u) + (2 * (a * r)) • T.spectralPair.poly_e ∈ C
    rw [hsm]
    exact C.smul_mem ha hE

/-- The lifted cone `Ψ(unshearedLiftCone T C)` in `ℝ[x]_{<1+d}`. -/
def liftUnshearedCone (T : Triple) (C : PointedCone ℝ (Polynomial.degreeLT ℝ T.d)) :
    PointedCone ℝ (Polynomial.degreeLT ℝ (1 + T.d)) :=
  (unshearedLiftCone T C).map (unshearedLiftMap T).toLinearMap

theorem liftBezoutCone_eq_liftUnshearedCone (T : Triple) (hT : Even T.d)
    (C : PointedCone ℝ (Polynomial.degreeLT ℝ T.d)) :
    liftBezoutCone T C = liftUnshearedCone T C := by
  have hν : T.spectralPair.polySystem.ν = 1 := hT.neg_one_pow
  have hEe : T.spectralPair.polySystem.E T.spectralPair.poly_e = T.spectralPair.poly_e := by
    simpa only [hν, one_smul] using T.spectralPair.polySystem.E_e
  ext v
  simp only [liftBezoutCone, liftUnshearedCone, PointedCone.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨⟨r, w⟩, hw, rfl⟩
    have hmem := (HGM.Composition.firstLift_C T.spectralPair.polySystem C r w).mp hw
    refine ⟨(r, w + r • T.spectralPair.poly_e), ⟨hmem.1, hmem.2.1, ?_⟩,
      (bezoutLiftEquiv_eq_unsheared T r w).symm⟩
    have hEeq : -T.spectralPair.polySystem.E (w + r • T.spectralPair.poly_e) +
        (2 * r) • T.spectralPair.poly_e =
        -T.spectralPair.polySystem.E w + r • T.spectralPair.poly_e := by
      rw [map_add, map_smul, hEe, two_mul, add_smul]
      abel
    rw [hEeq]
    exact hmem.2.2
  · rintro ⟨⟨r, u⟩, ⟨hr, hu, hE⟩, rfl⟩
    refine ⟨(r, u - r • T.spectralPair.poly_e), ?_, ?_⟩
    · rw [HGM.Composition.firstLift_C]
      refine ⟨hr, by simpa using hu, ?_⟩
      have hEeq : -T.spectralPair.polySystem.E (u - r • T.spectralPair.poly_e) +
          r • T.spectralPair.poly_e =
          -T.spectralPair.polySystem.E u + (2 * r) • T.spectralPair.poly_e := by
        rw [map_sub, map_smul, hEe, two_mul, add_smul]
        abel
      rw [SpectralPair.polySystem_e, hEeq]
      exact hE
    · rw [bezoutLiftEquiv_eq_unsheared]; simp

/-- In positive even dimension the companion sends 1 to x, so its negative
cannot have antiperiod one. This does not require a cone certificate. -/
theorem poly_antiperiod_two_le (T : Triple) (hT : Even T.d) {n : ℕ}
    (hn_pos : 0 < n) (hX : T.spectralPair.polySystem.X.toLinearMap ^ n = -LinearMap.id) :
    2 ≤ n := by
  have hd2 : 2 ≤ T.d := by
    have hpos := T.dimension_pos
    obtain ⟨k, hk⟩ := hT
    omega
  by_contra hn2
  have hn1 : n = 1 := by omega
  rw [hn1, pow_one] at hX
  have hv := congrArg (fun f : Polynomial.degreeLT ℝ T.d →ₗ[ℝ] Polynomial.degreeLT ℝ T.d =>
    f (monomialBasis T.d ⟨0, T.dimension_pos⟩)) hX
  have hB : T.spectralPair.polyB (monomialBasis T.d ⟨0, T.dimension_pos⟩) =
      monomialBasis T.d ⟨0, T.dimension_pos⟩ := by
    have hx : T.spectralPair.polyXMap (monomialBasis T.d ⟨0, T.dimension_pos⟩) =
        -(monomialBasis T.d ⟨0, T.dimension_pos⟩) := by
      simpa using hv
    calc
      T.spectralPair.polyB (monomialBasis T.d ⟨0, T.dimension_pos⟩)
        = -(-T.spectralPair.polyB (monomialBasis T.d ⟨0, T.dimension_pos⟩)) := (neg_neg _).symm
      _ = -(T.spectralPair.polyXMap (monomialBasis T.d ⟨0, T.dimension_pos⟩)) := rfl
      _ = -(-(monomialBasis T.d ⟨0, T.dimension_pos⟩)) := by rw [hx]
      _ = monomialBasis T.d ⟨0, T.dimension_pos⟩ := neg_neg _
  have hBm := T.spectralPair.polyB_monomialBasis (i := ⟨0, T.dimension_pos⟩)
  rw [if_pos (by dsimp; omega)] at hBm
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1)
    ((congrArg Subtype.val hB).symm.trans hBm)
  simp only [monomialBasis_apply, Polynomial.coeff_X_pow] at hc
  norm_num at hc

theorem evenPhased_two_le (T : Triple) (hT : Even T.d) {n : ℕ}
    (L : EvenFiniteOrder T.spectralPair.polySystem.X.toLinearMap
      T.spectralPair.polySystem.U.toLinearMap T.spectralPair.polySystem.E.toLinearMap
      T.spectralPair.poly_e T.spectralPair.polySystem.c T.spectralPair.polySystem.h
      T.spectralPair.polySystem.φ n) : 2 ≤ n :=
  poly_antiperiod_two_le T hT L.antiperiod_pos L.antiperiod

/-- Transport any `OddFiniteOrder` certificate and its `Separated` property along a linear
isomorphism of finite-dimensional real normed spaces intertwining `X, U, E, e, c, h`. -/
def transportOddPhased {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {X₁ U₁ E₁ : V →ₗ[ℝ] V} {e₁ : V} {c₁ h₁ : V →ₗ[ℝ] ℝ}
    {X₂ U₂ E₂ : W →ₗ[ℝ] W} {e₂ : W} {c₂ h₂ : W →ₗ[ℝ] ℝ}
    {d₁ d₂ m : ℕ} (hd_eq : d₁ = d₂) (σ : V ≃ₗ[ℝ] W)
    (he : σ e₁ = e₂)
    (hX : ∀ v, σ (X₁ v) = X₂ (σ v))
    (hU : ∀ v, σ (U₁ v) = U₂ (σ v))
    (hE : ∀ v, σ (E₁ v) = E₂ (σ v))
    (hc : ∀ v, c₂ (σ v) = c₁ v)
    (hh : ∀ v, h₂ (σ v) = h₁ v)
    (P : OddFiniteOrder X₁ U₁ E₁ e₁ c₁ h₁ d₁ m) :
    OddFiniteOrder X₂ U₂ E₂ e₂ c₂ h₂ d₂ m :=
  have hX_pow : ∀ k : ℕ, ∀ v : V, σ ((X₁ ^ k) v) = (X₂ ^ k) (σ v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hX, ih]
  have himg : (P.C.map σ.toLinearMap : Set W) = σ '' (P.C : Set V) := by
    ext w; simp
  { dimension_at_least_three := hd_eq ▸ P.dimension_at_least_three
    dimension_odd := hd_eq ▸ P.dimension_odd
    period_pos := P.period_pos
    period := by
      ext w
      obtain ⟨v, rfl⟩ := σ.surjective w
      have hp := congrArg (fun f => σ (f v)) P.period
      simpa only [hX_pow, LinearMap.id_apply] using hp
    least_period := by
      intro k hk hp
      apply P.least_period k hk
      ext v
      apply σ.injective
      have hpv := congrArg (fun f => f (σ v)) hp
      simpa only [hX_pow, LinearMap.id_apply] using hpv
    C := P.C.map σ.toLinearMap
    closed_C := by
      rw [himg]
      exact (σ.toContinuousLinearEquiv.toHomeomorph.isClosed_image).mpr P.closed_C
    seed := by
      rw [← he]
      exact ⟨e₁, P.seed, rfl⟩
    c_C := by
      rintro _ ⟨v, hv, rfl⟩
      change 0 ≤ c₂ (σ v)
      rw [hc]
      exact P.c_C v hv
    h_C := by
      rintro _ ⟨v, hv, rfl⟩
      change 0 ≤ h₂ (σ v)
      rw [hh]
      exact P.h_C v hv
    negE_C_eq := by
      rw [himg]
      apply Set.Subset.antisymm
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hmem := P.negE_C_eq.subset ⟨v, hv, rfl⟩
        refine ⟨-E₁ v, hmem, ?_⟩
        calc
          σ (-E₁ v) = -(σ (E₁ v)) := map_neg σ (E₁ v)
          _ = -(E₂ (σ v)) := by rw [hE]
      · rintro _ ⟨v, hv, rfl⟩
        have hmem := P.negE_C_eq.symm.subset hv
        rcases hmem with ⟨u, hu, hu_eq⟩
        dsimp only at hu_eq
        refine ⟨σ u, ⟨u, hu, rfl⟩, ?_⟩
        calc
          (fun w => -E₂ w) (σ u) = -(E₂ (σ u)) := rfl
          _ = -(σ (E₁ u)) := by rw [← hE]
          _ = σ (-E₁ u) := (map_neg σ (E₁ u)).symm
          _ = σ v := congrArg σ hu_eq
    c_Y := by
      rintro k hk hkm _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change 0 ≤ c₂ ((X₂ ^ k) (σ v))
      rw [← hX_pow, hc]
      exact P.c_Y k hk hkm _ ⟨v, hv, rfl⟩
    h_Y := by
      rintro k hk hkm _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change 0 ≤ h₂ ((X₂ ^ k) (σ v))
      rw [← hX_pow, hh]
      exact P.h_Y k hk hkm _ ⟨v, hv, rfl⟩
    negU_Y := by
      rintro k hk hkm _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change -(U₂ ((X₂ ^ k) (σ v))) ∈ (P.C.map σ.toLinearMap : Set W)
      rw [← hX_pow, ← hU, ← map_neg]
      exact ⟨-(U₁ ((X₁ ^ k) v)), P.negU_Y k hk hkm _ ⟨v, hv, rfl⟩, rfl⟩ }

theorem transportOddPhased_separated {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {X₁ U₁ E₁ : V →ₗ[ℝ] V} {e₁ : V} {c₁ h₁ : V →ₗ[ℝ] ℝ}
    {X₂ U₂ E₂ : W →ₗ[ℝ] W} {e₂ : W} {c₂ h₂ : W →ₗ[ℝ] ℝ}
    {d₁ d₂ m : ℕ} (hd_eq : d₁ = d₂) (σ : V ≃ₗ[ℝ] W)
    (he : σ e₁ = e₂)
    (hX : ∀ v, σ (X₁ v) = X₂ (σ v))
    (hU : ∀ v, σ (U₁ v) = U₂ (σ v))
    (hE : ∀ v, σ (E₁ v) = E₂ (σ v))
    (hc : ∀ v, c₂ (σ v) = c₁ v)
    (hh : ∀ v, h₂ (σ v) = h₁ v)
    (P : OddFiniteOrder X₁ U₁ E₁ e₁ c₁ h₁ d₁ m) (hsep : P.Separated) :
    (transportOddPhased hd_eq σ he hX hU hE hc hh P).Separated := by
  have himg : ((transportOddPhased hd_eq σ he hX hU hE hc hh P).C : Set W) = σ '' (P.C : Set V) := by
    ext w; simp [transportOddPhased]
  have hint : interior ((transportOddPhased hd_eq σ he hX hU hE hc hh P).C : Set W) =
      σ '' interior (P.C : Set V) := by
    rw [himg]
    exact (σ.toContinuousLinearEquiv.toHomeomorph.image_interior (P.C : Set V)).symm
  have hX_pow : ∀ k : ℕ, ∀ v : V, σ ((X₁ ^ k) v) = (X₂ ^ k) (σ v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hX, ih]
  refine ⟨?_, ?_⟩
  · rcases hsep.1 with ⟨v, hv⟩
    rw [hint]
    exact ⟨σ v, v, hv, rfl⟩
  · intro k hk hkm
    have hphase_img : oddPhase X₂ ((transportOddPhased hd_eq σ he hX hU hE hc hh P).C : Set W) k =
        σ '' oddPhase X₁ (P.C : Set V) k := by
      rw [himg]
      ext y
      simp only [oddPhase, Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, hX_pow k u⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, (hX_pow k u).symm⟩
    have hint_k : interior (σ '' oddPhase X₁ (P.C : Set V) k) =
        σ '' interior (oddPhase X₁ (P.C : Set V) k) :=
      (σ.toContinuousLinearEquiv.toHomeomorph.image_interior _).symm
    rw [hint, hphase_img, hint_k]
    exact (Set.disjoint_image_iff σ.injective).mpr (hsep.2 k hk hkm)

theorem bezoutLiftEquiv_e (T : Triple) :
    bezoutLiftEquiv T (coupled constantFactor T.spectralPair.polySystem).e =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.e := by
  dsimp [bezoutLiftEquiv, bezoutEquiv]
  have he : (elementaryEquiv.prodCongr (LinearEquiv.refl ℝ (Polynomial.degreeLT ℝ T.d)))
      (coupled constantFactor T.spectralPair.polySystem).e =
      (coupled Triple.elementary.spectralPair.polySystem T.spectralPair.polySystem).e := by
    apply Prod.ext
    · exact elementaryEquiv_e
    · rfl
  change bezoutMap Triple.elementary.spectralPair T.spectralPair
    ((elementaryEquiv.prodCongr (LinearEquiv.refl ℝ _))
      (coupled constantFactor T.spectralPair.polySystem).e) = _
  rw [he]
  exact bezoutMap_e Triple.elementary.spectralPair T.spectralPair

theorem bezoutLiftEquiv_X (T : Triple) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).X p) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X (bezoutLiftEquiv T p) := by
  dsimp [bezoutLiftEquiv, bezoutEquiv]
  change bezoutMap Triple.elementary.spectralPair T.spectralPair
      (elementaryEquiv (constantFactor.X p.1),
        T.spectralPair.polySystem.X p.2 +
          constantFactor.c p.1 • (T.spectralPair.polySystem.e +
            T.spectralPair.polySystem.X T.spectralPair.polySystem.e)) =
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X
      (bezoutMap Triple.elementary.spectralPair T.spectralPair (elementaryEquiv p.1, p.2))
  rw [bezoutMap_X Triple.elementary.spectralPair T.spectralPair (elementaryEquiv p.1, p.2)]
  congr 1
  apply Prod.ext
  · exact (elementaryEquiv_X p.1).symm
  · dsimp only [coupled_X_apply, Prod.snd]
    rw [← elementaryEquiv_c p.1]

theorem bezoutLiftEquiv_E (T : Triple) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).E p) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.E (bezoutLiftEquiv T p) := by
  dsimp [bezoutLiftEquiv, bezoutEquiv]
  change bezoutMap Triple.elementary.spectralPair T.spectralPair
      (elementaryEquiv (T.spectralPair.polySystem.ν • constantFactor.E p.1),
        T.spectralPair.polySystem.E p.2) =
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.E
      (bezoutMap Triple.elementary.spectralPair T.spectralPair (elementaryEquiv p.1, p.2))
  rw [bezoutMap_E Triple.elementary.spectralPair T.spectralPair (elementaryEquiv p.1, p.2)]
  congr 1
  apply Prod.ext
  · simp only [coupled_E_apply, map_smul, elementaryEquiv_E]
  · rfl

theorem bezoutLiftEquiv_c (T : Triple) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c (bezoutLiftEquiv T p) =
      (coupled constantFactor T.spectralPair.polySystem).c p := by
  dsimp [bezoutLiftEquiv, bezoutEquiv]
  change (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c
      (bezoutMap Triple.elementary.spectralPair T.spectralPair (elementaryEquiv p.1, p.2)) = _
  rw [bezoutMap_c Triple.elementary.spectralPair T.spectralPair (elementaryEquiv p.1, p.2)]
  simp only [coupled_c_apply, elementaryEquiv_c]
  rfl

theorem bezoutLiftEquiv_h (T : Triple) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.h (bezoutLiftEquiv T p) =
      (coupled constantFactor T.spectralPair.polySystem).h p := by
  have hX_symm : ∀ q,
      bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).X.symm q) =
        (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X.symm
          (bezoutLiftEquiv T q) := by
    intro q
    apply (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X.injective
    rw [LinearEquiv.apply_symm_apply, ← bezoutLiftEquiv_X, LinearEquiv.apply_symm_apply]
  rw [RankOneSystem.h_apply, RankOneSystem.h_apply, ← hX_symm, bezoutLiftEquiv_c]

theorem bezoutLiftEquiv_φ (T : Triple) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.φ (bezoutLiftEquiv T p) =
      (coupled constantFactor T.spectralPair.polySystem).φ p := by
  rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply,
    bezoutLiftEquiv_c, bezoutLiftEquiv_h]

theorem bezoutLiftEquiv_U (T : Triple) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).U p) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.U (bezoutLiftEquiv T p) := by
  rw [RankOneSystem.U_apply, RankOneSystem.U_apply, map_add, map_smul,
    bezoutLiftEquiv_e, bezoutLiftEquiv_φ]

private theorem triple_lift_d_eq (T : Triple) : 1 + T.d = T.lift.d :=
  Nat.add_comm 1 T.d

private theorem mem_constant_oddInvariant_Z
    (K : HGM.ConeSystems.OddInvariant constantFactor.X.toLinearMap
      constantFactor.U.toLinearMap constantFactor.E.toLinearMap
      constantFactor.e constantFactor.c constantFactor.h) (r : ℝ) :
    r ∈ K.Z ↔ 0 ≤ r :=
  ⟨fun hr => K.c_Z r hr, fun hr => by
    have he : constantFactor.e = (1 : ℝ) := rfl
    have hr_eq : (r : ℝ) = r • constantFactor.e := by
      rw [he, smul_eq_mul, mul_one]
    rw [hr_eq]
    exact K.Z.smul_mem hr K.seed⟩

theorem liftProduct_polySystem_response_eq (T : Triple) :
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.response =
      T.lift.system.response := by
  rw [← T.lift.polySystem_response_eq]
  have hd_eq : Triple.elementary.d + T.d = T.lift.d := triple_lift_d_eq T
  let castEquiv : Polynomial.degreeLT ℝ (1 + T.d) ≃ₗ[ℝ] Polynomial.degreeLT ℝ T.lift.d :=
    degreeLTCongr hd_eq
  have hcast_g : (Triple.elementary.spectralPair.productPair T.spectralPair).g = T.lift.g := by
    simp [SpectralPair.productPair, Triple.lift_g, Triple.elementary_g]
  have hcast_e : castEquiv
      (Triple.elementary.spectralPair.productPair T.spectralPair).poly_e =
      T.lift.spectralPair.poly_e := by
    apply Subtype.ext
    rw [degreeLTCongr_val, SpectralPair.poly_e_val, SpectralPair.poly_e_val]
    simp [SpectralPair.productPair, Triple.lift_f, Triple.lift_g,
      Triple.elementary_f, Triple.elementary_g]
  have hcast_X : ∀ v, castEquiv
      ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X v) =
      T.lift.spectralPair.polySystem.X (castEquiv v) := by
    intro v
    apply Subtype.ext
    rw [degreeLTCongr_val, SpectralPair.polySystem_X_apply, SpectralPair.polySystem_X_apply,
      SpectralPair.polyXMap_val, SpectralPair.polyXMap_val,
      Triple.spectralPair_g, hcast_g, degreeLTCongr_val]
    have hcof := congrArg (fun d => (v : ℝ[X]).coeff (d - 1)) hd_eq
    dsimp only at hcof
    rw [hcof]
  have hcast_X_pow : ∀ k : ℕ, ∀ v, castEquiv
      (((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X ^ k) v) =
      (T.lift.spectralPair.polySystem.X ^ k) (castEquiv v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hcast_X, ih]
  have hcast_c : ∀ v, T.lift.spectralPair.polySystem.c (castEquiv v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c v := fun v => by
    simp only [SpectralPair.polySystem_c_apply, castEquiv, degreeLTCongr_val]
  ext n
  rw [RankOneSystem.coeff_response, RankOneSystem.coeff_response, SpectralPair.polySystem_e,
    SpectralPair.polySystem_e, ← hcast_c, hcast_X_pow, hcast_e]

theorem coupled_firstLift_response_eq (T : Triple) :
    (coupled constantFactor T.spectralPair.polySystem).response = T.lift.system.response := by
  rw [← liftProduct_polySystem_response_eq T]
  ext n
  rw [RankOneSystem.coeff_response, RankOneSystem.coeff_response]
  have hpow : ∀ k : ℕ, ∀ p : ℝ × Polynomial.degreeLT ℝ T.d,
      bezoutLiftEquiv T (((coupled constantFactor T.spectralPair.polySystem).X ^ k) p) =
        ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X ^ k)
          (bezoutLiftEquiv T p) := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, bezoutLiftEquiv_X, ih]
  rw [← bezoutLiftEquiv_c T, hpow, bezoutLiftEquiv_e]

/-- The polynomial realization used by the first lift is reachable in all dimensions. -/
theorem liftProduct_polySystem_reachable (T : Triple) :
    (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.reachable = ⊤ := by
  apply HGM.Realization.reachable_eq_top_of_finrank_eq _ T.lift.system
    T.lift.system_reachable T.lift.system_observable
  · change Triple.elementary.nu * T.nu = T.lift.nu
    rw [Triple.elementary_nu, Triple.lift_nu, neg_one_mul]
  · exact liftProduct_polySystem_response_eq T
  · rw [finrank_degreeLT, T.lift.model_finrank]
    exact Nat.add_comm 1 T.d

theorem coupled_firstLift_reachable (T : Triple) :
    (coupled constantFactor T.spectralPair.polySystem).reachable = ⊤ := by
  apply HGM.Realization.reachable_eq_top_of_finrank_eq
    (coupled constantFactor T.spectralPair.polySystem) T.lift.system
    T.lift.system_reachable T.lift.system_observable
  · change constantFactor.ν * T.spectralPair.polySystem.ν = T.lift.nu
    rw [show constantFactor.ν = (-1 : ℝ) from rfl, SpectralPair.polySystem_ν,
      Triple.spectralPair_ν, Triple.lift_nu]
    ring
  · exact coupled_firstLift_response_eq T
  · rw [Module.finrank_prod, Module.finrank_self, finrank_degreeLT, T.lift.model_finrank]
    change 1 + T.d = T.d + 1
    omega

/-- Corollary 4.5 (`cor:lifts`) in literal polynomial coordinates: given a closed even phased
certificate `L` on `T.spectralPair.polySystem` of least antiperiod `n` (with `Even T.d`), the lifted
polynomial cone `liftBezoutCone T L.C = liftUnshearedCone T L.C` yields a finite-order cone
certificate of doubled period `2 * n` on `ℝ[x]_{<1+d}`. -/
def lift_poly_oddPhased (T : Triple) (hT : Even T.d) {n : ℕ}
    (L : EvenFiniteOrder T.spectralPair.polySystem.X.toLinearMap
      T.spectralPair.polySystem.U.toLinearMap T.spectralPair.polySystem.E.toLinearMap
      T.spectralPair.poly_e T.spectralPair.polySystem.c T.spectralPair.polySystem.h
      T.spectralPair.polySystem.φ n) :
    OddFiniteOrder (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X.toLinearMap
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.U.toLinearMap
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.E.toLinearMap
      (Triple.elementary.spectralPair.productPair T.spectralPair).poly_e
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.h
      (1 + T.d) (2 * n) :=
  let hpos : constantFactor.PositiveOdd :=
    constantFactor.positiveOdd_of_oddInvariant rfl HGM.Composition.constantInvariant
  have hνT : T.spectralPair.polySystem.ν = 1 := hT.neg_one_pow
  have hn2 : 2 ≤ n := evenPhased_two_le T hT L
  have hd3 : 3 ≤ 1 + T.d := by
    have hpos_d := T.dimension_pos
    obtain ⟨k, hk⟩ := hT
    omega
  have hodd : Odd (1 + T.d) := by
    obtain ⟨k, hk⟩ := hT
    exact ⟨k, by omega⟩
  have hper : constantFactor.X.toLinearMap ^ n = 1 := by
    have hx : constantFactor.X.toLinearMap = 1 := LinearMap.ext fun _ => rfl
    rw [hx, one_pow]
  have hreach := coupled_firstLift_reachable T
  let σ : (coupled constantFactor T.spectralPair.polySystem).reachable ≃ₗ[ℝ]
      Polynomial.degreeLT ℝ (1 + T.d) :=
    (LinearEquiv.ofTop _ hreach).trans (bezoutLiftEquiv T)
  let P_reach := HGM.ProductsFiniteReachable.phased
    constantFactor T.spectralPair.polySystem rfl hνT hpos L hper hn2 (1 + T.d) hd3 hodd
  have he_reach : σ (HGM.ObservationCones.reachableSystem (coupled constantFactor T.spectralPair.polySystem)).e =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.e := by
    change bezoutLiftEquiv T (coupled constantFactor T.spectralPair.polySystem).e = _
    exact bezoutLiftEquiv_e T
  have hX_reach : ∀ v, σ ((HGM.ObservationCones.reachableSystem (coupled constantFactor T.spectralPair.polySystem)).X v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X (σ v) := by
    intro v
    change bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).X (v : _)) = _
    exact bezoutLiftEquiv_X T (v : _)
  have hU_reach : ∀ v, σ ((HGM.ObservationCones.reachableSystem (coupled constantFactor T.spectralPair.polySystem)).U v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.U (σ v) := by
    intro v
    change bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).U (v : _)) = _
    exact bezoutLiftEquiv_U T (v : _)
  have hE_reach : ∀ v, σ ((HGM.ObservationCones.reachableSystem (coupled constantFactor T.spectralPair.polySystem)).E v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.E (σ v) := by
    intro v
    change bezoutLiftEquiv T ((coupled constantFactor T.spectralPair.polySystem).E (v : _)) = _
    exact bezoutLiftEquiv_E T (v : _)
  have hc_reach : ∀ v, (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c (σ v) =
      (HGM.ObservationCones.reachableSystem (coupled constantFactor T.spectralPair.polySystem)).c v := by
    intro v
    exact bezoutLiftEquiv_c T (v : _)
  have hh_reach : ∀ v, (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.h (σ v) =
      (HGM.ObservationCones.reachableSystem (coupled constantFactor T.spectralPair.polySystem)).h v := by
    intro v
    exact bezoutLiftEquiv_h T (v : _)
  transportOddPhased rfl σ he_reach hX_reach hU_reach hE_reach hc_reach hh_reach P_reach

theorem lift_poly_oddPhased_C (T : Triple) (hT : Even T.d) {n : ℕ}
    (L : EvenFiniteOrder T.spectralPair.polySystem.X.toLinearMap
      T.spectralPair.polySystem.U.toLinearMap T.spectralPair.polySystem.E.toLinearMap
      T.spectralPair.poly_e T.spectralPair.polySystem.c T.spectralPair.polySystem.h
      T.spectralPair.polySystem.φ n) :
    (lift_poly_oddPhased T hT L).C = liftBezoutCone T L.C := by
  have hZ : (constantFactor.oddInvariantOrbitCone rfl
      (constantFactor.positiveOdd_of_oddInvariant rfl HGM.Composition.constantInvariant)).Z =
      HGM.Composition.constantInvariant.Z := by
    apply SetLike.ext
    intro r
    rw [mem_constant_oddInvariant_Z, mem_constant_oddInvariant_Z]
  ext w
  simp only [lift_poly_oddPhased, transportOddPhased, liftBezoutCone, PointedCone.mem_map,
    LinearEquiv.coe_coe, HGM.ProductsFiniteReachable.phased, HGM.ProductsFiniteReachable.cone]
  constructor
  · rintro ⟨u, hu, rfl⟩
    change (u : ℝ × Polynomial.degreeLT ℝ T.d) ∈
        HGM.Composition.oddEvenC constantFactor T.spectralPair.polySystem
          (constantFactor.oddInvariantOrbitCone rfl
            (constantFactor.positiveOdd_of_oddInvariant rfl HGM.Composition.constantInvariant)).Z L.C at hu
    rw [hZ] at hu
    exact ⟨(u : ℝ × Polynomial.degreeLT ℝ T.d), hu, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hmem : p ∈ (coupled constantFactor T.spectralPair.polySystem).reachable := by
      rw [coupled_firstLift_reachable T]; trivial
    refine ⟨⟨p, hmem⟩, ?_, rfl⟩
    change p ∈ HGM.Composition.oddEvenC constantFactor T.spectralPair.polySystem
      (constantFactor.oddInvariantOrbitCone rfl
        (constantFactor.positiveOdd_of_oddInvariant rfl HGM.Composition.constantInvariant)).Z L.C
    rwa [hZ]

theorem lift_poly_oddPhased_separated (T : Triple) (hT : Even T.d) {n : ℕ}
    (L : EvenFiniteOrder T.spectralPair.polySystem.X.toLinearMap
      T.spectralPair.polySystem.U.toLinearMap T.spectralPair.polySystem.E.toLinearMap
      T.spectralPair.poly_e T.spectralPair.polySystem.c T.spectralPair.polySystem.h
      T.spectralPair.polySystem.φ n) :
    (lift_poly_oddPhased T hT L).Separated := by
  dsimp [lift_poly_oddPhased]
  apply transportOddPhased_separated
  exact HGM.ProductsFiniteReachable.phased_separated
    constantFactor T.spectralPair.polySystem rfl hT.neg_one_pow
    (constantFactor.positiveOdd_of_oddInvariant rfl HGM.Composition.constantInvariant)
    L (by have hx : constantFactor.X.toLinearMap = 1 := LinearMap.ext fun _ => rfl; rw [hx, one_pow])
    (evenPhased_two_le T hT L) (1 + T.d)
    (by have := T.dimension_pos; obtain ⟨k, hk⟩ := hT; omega)
    (by obtain ⟨k, hk⟩ := hT; exact ⟨k, by omega⟩)

/-- Corollary 4.5 (`cor:lifts`): transporting `lift_poly_oddPhased` to `T.lift.ModelSpace` yields a
separated `T.lift.OddPhasedSystem (2 * n)` directly from the polynomial certificate `L`. -/
theorem lift_oddFiniteOrderSystem_from_poly (T : Triple) (hT : Even T.d) {n : ℕ}
    (L : EvenFiniteOrder T.spectralPair.polySystem.X.toLinearMap
      T.spectralPair.polySystem.U.toLinearMap T.spectralPair.polySystem.E.toLinearMap
      T.spectralPair.poly_e T.spectralPair.polySystem.c T.spectralPair.polySystem.h
      T.spectralPair.polySystem.φ n) :
    ∃ P : T.lift.OddPhasedSystem (2 * n), P.Separated := by
  have hd_eq : Triple.elementary.d + T.d = T.lift.d := triple_lift_d_eq T
  let hP := lift_poly_oddPhased T hT L
  have hsep := lift_poly_oddPhased_separated T hT L
  let castEquiv : Polynomial.degreeLT ℝ (1 + T.d) ≃ₗ[ℝ] Polynomial.degreeLT ℝ T.lift.d :=
    degreeLTCongr hd_eq
  have hcast_f : (Triple.elementary.spectralPair.productPair T.spectralPair).f = T.lift.f := by
    simp [SpectralPair.productPair, Triple.lift_f, Triple.elementary_f]
  have hcast_g : (Triple.elementary.spectralPair.productPair T.spectralPair).g = T.lift.g := by
    simp [SpectralPair.productPair, Triple.lift_g, Triple.elementary_g]
  have hcast_e : castEquiv
      (Triple.elementary.spectralPair.productPair T.spectralPair).poly_e =
      T.lift.spectralPair.poly_e := by
    apply Subtype.ext
    rw [degreeLTCongr_val, SpectralPair.poly_e_val, SpectralPair.poly_e_val]
    simp [SpectralPair.productPair, Triple.lift_f, Triple.lift_g,
      Triple.elementary_f, Triple.elementary_g]
  have hcast_X : ∀ v, castEquiv
      ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X v) =
      T.lift.spectralPair.polySystem.X (castEquiv v) := by
    intro v
    apply Subtype.ext
    rw [degreeLTCongr_val, SpectralPair.polySystem_X_apply, SpectralPair.polySystem_X_apply,
      SpectralPair.polyXMap_val, SpectralPair.polyXMap_val,
      Triple.spectralPair_g, hcast_g, degreeLTCongr_val]
    have hcof := congrArg (fun d => (v : ℝ[X]).coeff (d - 1)) hd_eq
    dsimp only at hcof
    rw [hcof]
  have hcast_c : ∀ v, T.lift.spectralPair.polySystem.c (castEquiv v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c v := fun v => by
    simp only [SpectralPair.polySystem_c_apply, castEquiv, degreeLTCongr_val]
  have hcast_E : ∀ v, castEquiv
      ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.E v) =
      T.lift.spectralPair.polySystem.E (castEquiv v) := by
    intro v
    apply Subtype.ext
    rw [degreeLTCongr_val, SpectralPair.polySystem_E_apply, SpectralPair.polySystem_E_apply,
      SpectralPair.polyE_val, SpectralPair.polyE_val,
      Triple.spectralPair_g, hcast_g, degreeLTCongr_val]
    have hrev := congrArg (fun d => revTrunc d (v : ℝ[X])) hd_eq
    dsimp only at hrev
    rw [hrev]
  have hcast_h : ∀ v, T.lift.spectralPair.polySystem.h (castEquiv v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.h v := fun v => by
    simp only [SpectralPair.polySystem_h_apply, Triple.spectralPair_g, hcast_g, castEquiv,
      degreeLTCongr_val]
  have hcast_φ : ∀ v, T.lift.spectralPair.polySystem.φ (castEquiv v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.φ v := by
    intro v
    rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply, hcast_c, hcast_h]
  have hcast_U : ∀ v, castEquiv
      ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.U v) =
      T.lift.spectralPair.polySystem.U (castEquiv v) := by
    intro v
    rw [RankOneSystem.U_apply, RankOneSystem.U_apply, map_add, map_smul,
      SpectralPair.polySystem_e, SpectralPair.polySystem_e, hcast_e, hcast_φ]
  let Q1 := transportOddPhased hd_eq castEquiv hcast_e hcast_X hcast_U hcast_E hcast_c hcast_h hP
  have hsep1 := transportOddPhased_separated hd_eq castEquiv hcast_e hcast_X hcast_U hcast_E hcast_c hcast_h hP hsep
  let σ2 := T.lift.polyToModel
  refine ⟨transportOddPhased rfl σ2 T.lift.polyToModel_e
    (fun v => T.lift.polyToModel_X v) (fun v => T.lift.polyToModel_U v)
    (fun v => T.lift.polyToModel_E v) (fun v => T.lift.polyToModel_c v)
    (fun v => T.lift.polyToModel_h v) Q1, ?_⟩
  exact transportOddPhased_separated rfl σ2 T.lift.polyToModel_e
    (fun v => T.lift.polyToModel_X v) (fun v => T.lift.polyToModel_U v)
    (fun v => T.lift.polyToModel_E v) (fun v => T.lift.polyToModel_c v)
    (fun v => T.lift.polyToModel_h v) Q1 hsep1

end Lifts

end HGM.Monoid.PolynomialModelBridge
