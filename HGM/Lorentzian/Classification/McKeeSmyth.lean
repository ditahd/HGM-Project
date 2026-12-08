import HGM.Lorentzian.Classification.McKeeSmythLattice
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Unconditional Proof of `HGM.Lorentzian.Classification.McKeeSmythExhaustive`

This module completes the unconditional proof of `[MS13, Theorem 1.1]`
(`HGM.Lorentzian.Classification.McKeeSmythExhaustive`) via the ADE root-lattice classification:

1. **Signed-permutation characteristic polynomials**:
   Computes the exact characteristic polynomial `X^N - C S` of a single `N`-cycle signed
   permutation and `(X^{c₁} - C S₁) * (X^{c₂} - C S₂)` of a 2-cycle signed permutation, and proves
   the 1-cycle ↔ 2-cycle switching identities under composition with a signed transposition
   (representing reflection `refl_{r₀}` in `A_m` and `D_m`).
2. **`A_m` (`m ≥ 9`) classification (`mcKeeSmyth_Am_ge_9`)**:
   Applies `aut_Am_classification` to `B₀`, uses the spanning orbit `{B₀^k e₀}` to force `1` or `2`
   cycles, relates `charpoly` on `AM_lat m` to `ℤ^{m+1}` via rational block conjugation, and matches
   every primitive interlacing pair to `seedPolyPair (.inl (.A m j)) negSign` with `Admissible`.
3. **`D_m` (`m ≥ 9`) classification (`mcKeeSmyth_Dm_ge_9`)**:
   Applies `aut_Dm_classification` to `B₀`, uses the spanning orbit `{B₀^k e₀}` to force `1` or `2`
   cycles, relates `charpoly` on `DM_lat m` to `ℤ^m` via rational conjugation, and matches every
   primitive interlacing pair to `seedPolyPair (.inl (.D m j)) negSign` with `Admissible`.
4. **Main theorem (`mcKeeSmythExhaustive_proved`)**:
   Combines `mcKeeSmyth_deg_le_8` (`m ≤ 8`) with `witt_rank_ge_9`, `mcKeeSmyth_Am_ge_9`, and
   `mcKeeSmyth_Dm_ge_9` (`m ≥ 9`) to prove `McKeeSmythExhaustive` unconditionally.
-/

noncomputable section

open Polynomial Matrix
open HGM.Blocks
open HGM.Core.RootLatticeADE
open HGM.Lorentzian
open HGM.Lorentzian.Classification
open scoped BigOperators Matrix

namespace HGM.Lorentzian.McKeeSmyth

/-! ### 1. Signed permutation matrices and 1-cycle / 2-cycle characteristic polynomials -/

/-- Matrix of a signed permutation `(σ, η)` acting as `(M *ᵥ x) t = η (σ.symm t) * x (σ.symm t)`. -/
def signedPermMat {N : ℕ} (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  fun i j => if σ j = i then η j else 0

lemma signedPermMat_mulVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ) (x : Fin N → ℤ)
    (t : Fin N) :
    (signedPermMat σ η *ᵥ x) t = η (σ.symm t) * x (σ.symm t) := by
  simp only [Matrix.mulVec, dotProduct, signedPermMat]
  rw [Finset.sum_eq_single (σ.symm t)]
  · simp
  · intro j _ hj
    have hne : σ j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma signedPermMat_map_mulVec {N : ℕ} (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ) (x : Fin N → ℂ)
    (t : Fin N) :
    ((signedPermMat σ η).map (Int.castRingHom ℂ) *ᵥ x) t =
      (η (σ.symm t) : ℂ) * x (σ.symm t) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, signedPermMat]
  rw [Finset.sum_eq_single (σ.symm t)]
  · simp
  · intro j _ hj
    have hne : σ j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact `charpoly` of a single-cycle signed permutation: `X ^ N - C S`. -/
lemma charpoly_single_cycle {N : ℕ} (hN : 1 ≤ N) (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ)
    (hη : ∀ i, η i = 1 ∨ η i = -1)
    (a : Fin N) (hcyc : Function.Bijective (fun k : Fin N => (σ ^ k.val) a))
    (hper : (σ ^ N) a = a) :
    (signedPermMat σ η).charpoly =
      X ^ N - C (∏ k : Fin N, η ((σ ^ k.val) a)) := by
  let S : ℤ := ∏ k : Fin N, η ((σ ^ k.val) a)
  have hS : S = 1 ∨ S = -1 := by
    have hprod : ∀ (s : Finset (Fin N)), (∏ k ∈ s, η ((σ ^ k.val) a)) = 1 ∨
        (∏ k ∈ s, η ((σ ^ k.val) a)) = -1 := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => exact Or.inl rfl
      | insert x s hx ih =>
        rw [Finset.prod_insert hx]
        rcases hη ((σ ^ x.val) a) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    exact hprod Finset.univ
  -- Choose the `N` distinct complex `N`-th roots of `S`
  let r : Fin N → ℂ := fun j =>
    if S = 1 then circleRoot (2 * Real.pi * j.val / N)
    else circleRoot (Real.pi * (2 * j.val + 1) / N)
  have hr_pow : ∀ j : Fin N, (r j) ^ N = (S : ℂ) := by
    intro j
    rcases hS with h1 | hm1
    · simp only [r, h1, ite_true, Int.cast_one]
      rw [← circleRoot_nsmul]
      have harg : (N : ℝ) * (2 * Real.pi * j.val / N) = j.val * (2 * Real.pi) := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        field_simp [hNne]
      rw [harg, circleRoot_nsmul, circleRoot, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, one_pow]
    · simp only [r, hm1, show (-1 : ℤ) ≠ 1 by decide, ite_false, Int.cast_neg, Int.cast_one]
      rw [← circleRoot_nsmul]
      have harg : (N : ℝ) * (Real.pi * (2 * j.val + 1) / N) = (2 * j.val + 1 : ℕ) * Real.pi := by
        have hNne : (N : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hNne]
      rw [harg, circleRoot_nsmul, circleRoot_pi, pow_succ, pow_mul]
      norm_num
  have hr_ne : ∀ j : Fin N, r j ≠ 0 := fun j => by
    unfold r; split_ifs <;> (unfold circleRoot; exact Complex.exp_ne_zero _)
  have hr_inj : Function.Injective r := by
    intro i j hij
    rcases hS with h1 | hm1
    · simp only [r, h1, ite_true] at hij
      have hNpos : (0 : ℝ) < N := by positivity
      have hi_lt : 2 * Real.pi * i.val / N < 2 * Real.pi := by
        rw [div_lt_iff₀ hNpos]; have : (i.val : ℝ) < N := by exact_mod_cast i.isLt
        nlinarith [Real.pi_pos]
      have hj_lt : 2 * Real.pi * j.val / N < 2 * Real.pi := by
        rw [div_lt_iff₀ hNpos]; have : (j.val : ℝ) < N := by exact_mod_cast j.isLt
        nlinarith [Real.pi_pos]
      have heq := circleRoot_injective_on ⟨by positivity, hi_lt⟩ ⟨by positivity, hj_lt⟩ hij
      have hval : (i.val : ℝ) = j.val := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have h1' : (2 * Real.pi * i.val : ℝ) = 2 * Real.pi * j.val := by
          exact (div_left_inj' hNpos.ne').mp heq
        exact mul_left_cancel₀ hpi h1'
      exact Fin.ext (by exact_mod_cast hval)
    · simp only [r, hm1, show (-1 : ℤ) ≠ 1 by decide, ite_false] at hij
      have hNpos : (0 : ℝ) < N := by positivity
      have hi_lt : Real.pi * (2 * i.val + 1) / N < 2 * Real.pi := by
        rw [div_lt_iff₀ hNpos]
        have : (2 * i.val + 1 : ℝ) < 2 * N := by
          have : i.val + 1 ≤ N := i.isLt; exact_mod_cast (show 2 * i.val + 1 < 2 * N by omega)
        nlinarith [Real.pi_pos]
      have hj_lt : Real.pi * (2 * j.val + 1) / N < 2 * Real.pi := by
        rw [div_lt_iff₀ hNpos]
        have : (2 * j.val + 1 : ℝ) < 2 * N := by
          have : j.val + 1 ≤ N := j.isLt; exact_mod_cast (show 2 * j.val + 1 < 2 * N by omega)
        nlinarith [Real.pi_pos]
      have heq := circleRoot_injective_on ⟨by positivity, hi_lt⟩ ⟨by positivity, hj_lt⟩ hij
      have hval : (i.val : ℝ) = j.val := by
        have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
        have h1' : Real.pi * (2 * i.val + 1) = Real.pi * (2 * j.val + 1) :=
          (div_left_inj' hNpos.ne').mp heq
        have h2' := mul_left_cancel₀ hpi h1'
        linarith
      exact Fin.ext (by exact_mod_cast hval)
  -- Express `X^N - C (S : ℂ) = ∏ j, (X - C (r j))`
  have hRHS : (X ^ N - C (S : ℂ) : ℂ[X]) = ∏ j : Fin N, (X - C (r j)) := by
    apply InterlacingData.monic_eq_prod_of_distinct_roots
    · exact Polynomial.monic_X_pow_sub_C _ (by omega)
    · exact Polynomial.natDegree_X_pow_sub_C
    · exact hr_inj
    · intro j; simp [hr_pow j]
  -- Now prove `(signedPermMat σ η).charpoly.map ℂ = ∏ j, (X - C (r j))` via explicit eigenvectors!
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← Matrix.charpoly_map, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom, hRHS]
  apply InterlacingData.monic_eq_prod_of_distinct_roots
  · exact Matrix.charpoly_monic _
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · exact hr_inj
  · intro j
    let e : Fin N ≃ Fin N := Equiv.ofBijective (fun k : Fin N => (σ ^ k.val) a) hcyc
    let pref : ℕ → ℤ := fun k => ∏ t ∈ Finset.range k, η ((σ ^ t) a)
    have hpref_succ : ∀ k, pref (k + 1) = pref k * η ((σ ^ k) a) := fun k =>
      Finset.prod_range_succ _ k
    have hpref_N : pref N = S := by
      unfold pref S
      rw [← Fin.prod_univ_eq_prod_range (fun k => η ((σ ^ k) a)) N]
    let v : Fin N → ℂ := fun t => (pref (e.symm t).val : ℂ) / (r j) ^ (e.symm t).val
    have hv_ne : v ≠ 0 := by
      intro h0
      have h := congrFun h0 a
      have ha0 : e.symm a = ⟨0, by omega⟩ := by
        apply e.injective; simp [e]
      simp [v, ha0, pref] at h
    apply InterlacingData.charpoly_eval_eq_zero_of_eigenvector _ v hv_ne (r j)
    ext t
    change ((signedPermMat σ η).map (Int.castRingHom ℂ) *ᵥ v) t = (r j • v) t
    rw [signedPermMat_map_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, v]
    obtain ⟨k, rfl⟩ := e.surjective t
    rw [Equiv.symm_apply_apply]
    by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ := Fin.ext hk0
      subst hk_eq
      have hsymm_a : σ.symm (e ⟨0, by omega⟩) = e ⟨N - 1, by omega⟩ := by
        apply σ.injective
        rw [Equiv.apply_symm_apply]
        change (σ ^ 0) a = σ ((σ ^ (N - 1)) a)
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show N - 1 + 1 = N by omega, hper]; rfl
      rw [hsymm_a, Equiv.symm_apply_apply]
      have hN1 : N = (N - 1) + 1 := by omega
      have hmul_pref : (η (e ⟨N - 1, by omega⟩) : ℂ) * (pref (N - 1) : ℂ) = (S : ℂ) := by
        change (η ((σ ^ (N - 1)) a) : ℂ) * (pref (N - 1) : ℂ) = (S : ℂ)
        rw [← Int.cast_mul, mul_comm, ← hpref_succ (N - 1), ← hN1, hpref_N]
      simp only [pow_zero, div_one, pref, Finset.range_zero, Finset.prod_empty, Int.cast_one, mul_one]
      have hmul_div : (η (e ⟨N - 1, by omega⟩) : ℂ) * ((pref (N - 1) : ℂ) / (r j) ^ (N - 1)) =
          (S : ℂ) / (r j) ^ (N - 1) := by
        rw [mul_div_assoc', ← hmul_pref]
      rw [hmul_div, ← hr_pow j]
      conv_lhs => rw [hN1, pow_succ]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ (hr_ne j))
    · let k' : Fin N := ⟨k.val - 1, by omega⟩
      have hsymm_k : σ.symm (e k) = e k' := by
        apply σ.injective
        rw [Equiv.apply_symm_apply]
        change (σ ^ k.val) a = σ ((σ ^ k'.val) a)
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show k'.val + 1 = k.val by dsimp [k']; omega]
      rw [hsymm_k, Equiv.symm_apply_apply]
      have hk_eq : k.val = k'.val + 1 := by dsimp [k']; omega
      have hmul_pref : (η (e k') : ℂ) * (pref k'.val : ℂ) = (pref k.val : ℂ) := by
        change (η ((σ ^ k'.val) a) : ℂ) * (pref k'.val : ℂ) = (pref k.val : ℂ)
        rw [← Int.cast_mul, mul_comm, hk_eq, ← hpref_succ]
      have hne_pow : (r j) ^ k'.val ≠ 0 := pow_ne_zero _ (hr_ne j)
      have hne_r : r j ≠ 0 := hr_ne j
      rw [mul_div_assoc', ← hmul_pref, hk_eq, pow_succ']
      field_simp [hne_pow, hne_r]

/-- Exact `charpoly` of a 2-cycle signed permutation: `(X ^ c₁ - C S₁) * (X ^ c₂ - C S₂)`. -/
lemma charpoly_two_cycles {N c₁ c₂ : ℕ} (hc1 : 1 ≤ c₁) (hc2 : 1 ≤ c₂)
    (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ) (hη : ∀ i, η i = 1 ∨ η i = -1)
    (a b : Fin N)
    (hper1 : (σ ^ c₁) a = a) (hper2 : (σ ^ c₂) b = b)
    (e : Fin c₁ ⊕ Fin c₂ ≃ Fin N)
    (he1 : ∀ k : Fin c₁, e (Sum.inl k) = (σ ^ k.val) a)
    (he2 : ∀ k : Fin c₂, e (Sum.inr k) = (σ ^ k.val) b) :
    (signedPermMat σ η).charpoly =
      (X ^ c₁ - C (∏ k : Fin c₁, η ((σ ^ k.val) a))) *
      (X ^ c₂ - C (∏ k : Fin c₂, η ((σ ^ k.val) b))) := by
  -- Define the cyclic permutations `σ₁` on `Fin c₁` and `σ₂` on `Fin c₂`
  let σ₁ : Equiv.Perm (Fin c₁) :=
    { toFun := fun k => ⟨(k.val + 1) % c₁, Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.val + c₁ - 1) % c₁, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => Fin.ext (by
        dsimp
        by_cases h : k.val + 1 < c₁
        · rw [Nat.mod_eq_of_lt h, show k.val + 1 + c₁ - 1 = k.val + c₁ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        · have hk : k.val + 1 = c₁ := by omega
          rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun k => Fin.ext (by
        dsimp
        by_cases h : k.val = 0
        · have hmod : (c₁ - 1) % c₁ = c₁ - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h, zero_add, hmod, show c₁ - 1 + 1 = c₁ by omega, Nat.mod_self]
        · have hmod : (k.val - 1) % c₁ = k.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show k.val + c₁ - 1 = (k.val - 1) + c₁ by omega, Nat.add_mod_right,
            hmod, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]) }
  let σ₂ : Equiv.Perm (Fin c₂) :=
    { toFun := fun k => ⟨(k.val + 1) % c₂, Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.val + c₂ - 1) % c₂, Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => Fin.ext (by
        dsimp
        by_cases h : k.val + 1 < c₂
        · rw [Nat.mod_eq_of_lt h, show k.val + 1 + c₂ - 1 = k.val + c₂ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        · have hk : k.val + 1 = c₂ := by omega
          rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun k => Fin.ext (by
        dsimp
        by_cases h : k.val = 0
        · have hmod : (c₂ - 1) % c₂ = c₂ - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h, zero_add, hmod, show c₂ - 1 + 1 = c₂ by omega, Nat.mod_self]
        · have hmod : (k.val - 1) % c₂ = k.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show k.val + c₂ - 1 = (k.val - 1) + c₂ by omega, Nat.add_mod_right,
            hmod, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]) }
  let η₁ : Fin c₁ → ℤ := fun k => η ((σ ^ k.val) a)
  let η₂ : Fin c₂ → ℤ := fun k => η ((σ ^ k.val) b)
  have hσ_e1 : ∀ k : Fin c₁, σ (e (Sum.inl k)) = e (Sum.inl (σ₁ k)) := fun k => by
    rw [he1, he1]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    change (σ ^ (k.val + 1)) a = (σ ^ ((k.val + 1) % c₁)) a
    by_cases h : k.val + 1 < c₁
    · rw [Nat.mod_eq_of_lt h]
    · have hk : k.val + 1 = c₁ := by omega
      rw [hk, Nat.mod_self, hper1]; rfl
  have hσ_e2 : ∀ k : Fin c₂, σ (e (Sum.inr k)) = e (Sum.inr (σ₂ k)) := fun k => by
    rw [he2, he2]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    change (σ ^ (k.val + 1)) b = (σ ^ ((k.val + 1) % c₂)) b
    by_cases h : k.val + 1 < c₂
    · rw [Nat.mod_eq_of_lt h]
    · have hk : k.val + 1 = c₂ := by omega
      rw [hk, Nat.mod_self, hper2]; rfl
  have hreidx : (signedPermMat σ η).submatrix e e =
      Matrix.fromBlocks (signedPermMat σ₁ η₁) 0 0 (signedPermMat σ₂ η₂) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, signedPermMat, Matrix.fromBlocks_apply₁₁,
          hσ_e1, e.apply_eq_iff_eq, Sum.inl.injEq]
        rw [he1]
      | inr j =>
        simp only [Matrix.submatrix_apply, signedPermMat, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, hσ_e2, e.apply_eq_iff_eq, reduceCtorEq, ite_false]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, signedPermMat, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, hσ_e1, e.apply_eq_iff_eq, reduceCtorEq, ite_false]
      | inr j =>
        simp only [Matrix.submatrix_apply, signedPermMat, Matrix.fromBlocks_apply₂₂,
          hσ_e2, e.apply_eq_iff_eq, Sum.inr.injEq]
        rw [he2]
  have hcp_reidx : (signedPermMat σ η).charpoly =
      ((signedPermMat σ η).submatrix e e).charpoly := by
    unfold Matrix.charpoly
    have hcm : ((signedPermMat σ η).submatrix e e).charmatrix =
        (signedPermMat σ η).charmatrix.submatrix e e := by
      ext x y
      simp only [Matrix.charmatrix, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, e.apply_eq_iff_eq]
      rfl
    rw [hcm]
    exact (Matrix.det_reindex_self e.symm (signedPermMat σ η).charmatrix).symm
  rw [hcp_reidx, hreidx, Matrix.charpoly_fromBlocks_zero₁₂]
  have hpow1 : ∀ t : ℕ, (σ₁ ^ t) ⟨0, by omega⟩ = ⟨t % c₁, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      apply Fin.ext; dsimp [σ₁]; rw [Nat.mod_add_mod]
  have hpow2 : ∀ t : ℕ, (σ₂ ^ t) ⟨0, by omega⟩ = ⟨t % c₂, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      apply Fin.ext; dsimp [σ₂]; rw [Nat.mod_add_mod]
  have hcp1 : (signedPermMat σ₁ η₁).charpoly = X ^ c₁ - C (∏ k : Fin c₁, η ((σ ^ k.val) a)) := by
    rw [charpoly_single_cycle hc1 σ₁ η₁ (fun k => hη _) ⟨0, by omega⟩
      (by
        have heq : (fun k : Fin c₁ => (σ₁ ^ k.val) ⟨0, by omega⟩) = id := by
          funext k; rw [hpow1]; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
        rw [heq]; exact Function.bijective_id)
      (by rw [hpow1]; exact Fin.ext (Nat.mod_self c₁))]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hpow1]; simp [η₁, Nat.mod_eq_of_lt k.isLt]
  have hcp2 : (signedPermMat σ₂ η₂).charpoly = X ^ c₂ - C (∏ k : Fin c₂, η ((σ ^ k.val) b)) := by
    rw [charpoly_single_cycle hc2 σ₂ η₂ (fun k => hη _) ⟨0, by omega⟩
      (by
        have heq : (fun k : Fin c₂ => (σ₂ ^ k.val) ⟨0, by omega⟩) = id := by
          funext k; rw [hpow2]; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
        rw [heq]; exact Function.bijective_id)
      (by rw [hpow2]; exact Fin.ext (Nat.mod_self c₂))]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hpow2]; simp [η₂, Nat.mod_eq_of_lt k.isLt]
  rw [hcp1, hcp2]

/-! ### 2. Orbit-covering dichotomy (1-cycle vs. 2-cycle) and signed-transposition switch -/

/-- Exact signed-transposition product:
`signedPermMat σ η * signedSwap a b s = signedPermMat (σ * swap a b) η'`. -/
lemma signedPermMat_mul_signedSwap {N : ℕ} (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ)
    (a b : Fin N) (hab : a ≠ b) (s : ℤ) :
    signedPermMat σ η *
      (Matrix.of fun i j : Fin N =>
        if i = a then (if j = b then s else 0)
        else if i = b then (if j = a then s else 0)
        else if i = j then 1 else 0) =
    signedPermMat (σ * Equiv.swap a b)
      (fun j => if j = a then s * η b else if j = b then s * η a else η j) := by
  ext i j
  simp only [Matrix.mul_apply, signedPermMat, Matrix.of_apply, Equiv.Perm.mul_apply]
  by_cases hja : j = a
  · subst j
    rw [Equiv.swap_apply_left, Finset.sum_eq_single b]
    · simp only [hab.symm, ite_false, ite_true]; split_ifs <;> ring
    · intro k _ hkb
      by_cases hka : k = a
      · simp [hka, hab]
      · simp [hka, hkb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hjb : j = b
    · subst j
      rw [Equiv.swap_apply_right, Finset.sum_eq_single a]
      · simp only [hab, ite_false, ite_true]; split_ifs <;> ring
      · intro k _ hka
        by_cases hkb : k = b
        · simp [hkb, hab.symm]
        · simp [hka, hkb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Equiv.swap_apply_of_ne_of_ne hja hjb, Finset.sum_eq_single j]
      · simp only [hja, hjb, ite_false, ite_true, mul_one]
      · intro k _ hkj
        by_cases hka : k = a
        · simp [hka, hjb]
        · by_cases hkb : k = b
          · simp [hkb, hab.symm, hja]
          · simp [hka, hkb, hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- If `orb_σ(a) ∪ orb_σ(b) = Fin N` (`a ≠ b`), then EITHER:
- (1-cycle): `∃ j, 1 ≤ j ∧ j < N`, `(charpoly f, charpoly (f * T)) = (X^N - S, (X^j - S₁)(X^(N-j) - S₂))` with `S₁ * S₂ = S` (and if `η` is constant `ε` and `s = 1`, `S = ε^N, S₁ = ε^j, S₂ = ε^(N-j)`), OR
- (2-cycle): `∃ j, 1 ≤ j ∧ j < N`, `(charpoly f, charpoly (f * T)) = ((X^j - S₁)(X^(N-j) - S₂), X^N - S₁*S₂)` (and if `η` is constant `ε` and `s = 1`, `S₁ = ε^j, S₂ = ε^(N-j)`). -/
lemma signedPerm_two_orbit_charpolys {N : ℕ} (hN : 2 ≤ N)
    (σ : Equiv.Perm (Fin N)) (η : Fin N → ℤ) (hη : ∀ i, η i = 1 ∨ η i = -1)
    (a b : Fin N) (hab : a ≠ b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hcover : ∀ t : Fin N, (∃ k : ℕ, (σ ^ k) a = t) ∨ (∃ k : ℕ, (σ ^ k) b = t)) :
    let T : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j =>
      if i = a then (if j = b then s else 0)
      else if i = b then (if j = a then s else 0)
      else if i = j then 1 else 0
    (∃ j : ℕ, 1 ≤ j ∧ j < N ∧ ∃ S₁ S₂ : ℤ, (S₁ = 1 ∨ S₁ = -1) ∧ (S₂ = 1 ∨ S₂ = -1) ∧
      ((∀ i, η i = η a) → s = 1 → S₁ = (η a) ^ j ∧ S₂ = (η a) ^ (N - j)) ∧
      (signedPermMat σ η).charpoly = X ^ N - C (S₁ * S₂) ∧
      (signedPermMat σ η * T).charpoly = (X ^ j - C S₁) * (X ^ (N - j) - C S₂)) ∨
    (∃ j : ℕ, 1 ≤ j ∧ j < N ∧ ∃ S₁ S₂ : ℤ, (S₁ = 1 ∨ S₁ = -1) ∧ (S₂ = 1 ∨ S₂ = -1) ∧
      ((∀ i, η i = η a) → s = 1 → S₁ = (η a) ^ j ∧ S₂ = (η a) ^ (N - j)) ∧
      (signedPermMat σ η).charpoly = (X ^ j - C S₁) * (X ^ (N - j) - C S₂) ∧
      (signedPermMat σ η * T).charpoly = X ^ N - C (S₁ * S₂)) := by
  classical
  intro T
  -- Minimal positive period of any `x : Fin N` under `σ`
  have hper_ex : ∀ x : Fin N, ∃ p : ℕ, 1 ≤ p ∧ (σ ^ p) x = x := fun x => by
    obtain ⟨u, v, hne, huv⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ ^ n) x)
    wlog hlt : u < v generalizing u v
    · exact this v u hne.symm huv.symm (by omega)
    refine ⟨v - u, by omega, ?_⟩
    apply (σ ^ u).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show u + (v - u) = v by omega, huv]
  let c₁ := Nat.find (hper_ex a)
  have hc1_spec : 1 ≤ c₁ ∧ (σ ^ c₁) a = a := Nat.find_spec (hper_ex a)
  have hc1_inj : ∀ i j : ℕ, i < c₁ → j < c₁ → (σ ^ i) a = (σ ^ j) a → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    have hper : (σ ^ (j - i)) a = a := by
      apply (σ ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, heq]
    exact Nat.find_min (hper_ex a) (by omega : j - i < c₁) ⟨by omega, hper⟩
  have horb_mod : ∀ x p, 1 ≤ p → (σ ^ p) x = x → ∀ k : ℕ, (σ ^ k) x = (σ ^ (k % p)) x := by
    intro x p hp hpx k
    have hdiv := (Nat.div_add_mod k p).symm
    have hmul : ∀ q : ℕ, (σ ^ (p * q)) x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpx, ih]
    conv_lhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply]
    rw [hmul]
  let σ' : Equiv.Perm (Fin N) := σ * Equiv.swap a b
  let η' : Fin N → ℤ := fun i => if i = a then s * η b else if i = b then s * η a else η i
  have hη' : ∀ i, η' i = 1 ∨ η' i = -1 := fun i => by
    dsimp [η']; split_ifs
    · rcases hs with h1 | h1 <;> rcases hη b with h2 | h2 <;> simp [h1, h2]
    · rcases hs with h1 | h1 <;> rcases hη a with h2 | h2 <;> simp [h1, h2]
    · exact hη i
  have hmulT : signedPermMat σ η * T = signedPermMat σ' η' :=
    signedPermMat_mul_signedSwap σ η a b hab s
  -- Dichotomy: is `b` in the `σ`-orbit of `a`?
  by_cases hb_in : ∃ k : ℕ, (σ ^ k) a = b
  · -- **Case 1: 1-cycle for `σ`, 2-cycle for `σ' = σ * swap a b`!**
    left
    obtain ⟨kb, hkb⟩ := hb_in
    let j := kb % c₁
    have hj_lt : j < c₁ := Nat.mod_lt kb (by omega)
    have hbj : (σ ^ j) a = b := by rw [← horb_mod a c₁ hc1_spec.1 hc1_spec.2 kb, hkb]
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      rw [this] at hbj; exact hab hbj
    -- Every `t : Fin N` lies in `orb_σ(a)`
    have hsurj_a : ∀ t : Fin N, ∃ k : Fin c₁, (σ ^ k.val) a = t := by
      intro t
      rcases hcover t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨⟨k % c₁, Nat.mod_lt _ (by omega)⟩, (horb_mod a c₁ hc1_spec.1 hc1_spec.2 k).symm⟩
      · rw [← hbj, ← Equiv.Perm.mul_apply, ← pow_add]
        exact ⟨⟨(k + j) % c₁, Nat.mod_lt _ (by omega)⟩, (horb_mod a c₁ hc1_spec.1 hc1_spec.2 (k + j)).symm⟩
    have hbij_c1 : Function.Bijective (fun k : Fin c₁ => (σ ^ k.val) a) :=
      ⟨fun x y h => Fin.ext (hc1_inj x.val y.val x.isLt y.isLt h), hsurj_a⟩
    have hc1_eq : c₁ = N := by
      have := Fintype.card_of_bijective hbij_c1
      simpa using this
    have hbij_N : Function.Bijective (fun k : Fin N => (σ ^ k.val) a) := by
      have heq : (fun k : Fin N => (σ ^ k.val) a) = (fun k : Fin c₁ => (σ ^ k.val) a) ∘ finCongr hc1_eq.symm := by
        funext k; rfl
      rw [heq]; exact hbij_c1.comp (finCongr hc1_eq.symm).bijective
    have hper_N : (σ ^ N) a = a := by
      have : σ ^ N = σ ^ c₁ := congrArg (σ ^ ·) hc1_eq.symm
      rw [this]; exact hc1_spec.2
    -- `charpoly (signedPermMat σ η) = X^N - C S`
    have hcp_f := charpoly_single_cycle (by omega) σ η hη a hbij_N hper_N
    -- Now compute the two cycles of `σ'` of lengths `j` and `N - j`!
    -- Cycle 1 of `σ'` starts at `a₁ := (σ ^ 1) a = σ a`: `(σ' ^ k) (σ a) = (σ ^ (k + 1)) a` for `0 ≤ k < j`, and `(σ' ^ j) (σ a) = σ a`!
    have hpow_c1 : ∀ k : ℕ, k < j → (σ' ^ k) (σ a) = (σ ^ (k + 1)) a := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hnea : (σ ^ (k + 1)) a ≠ a := fun h => by
          have := hc1_inj (k + 1) 0 (by omega) (by omega) (by simpa using h); omega
        have hneb : (σ ^ (k + 1)) a ≠ b := fun h => by
          rw [← hbj] at h; have := hc1_inj (k + 1) j (by omega) hj_lt h; omega
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hper_c1 : (σ' ^ j) (σ a) = σ a := by
      have hj_eq : j = (j - 1) + 1 := by omega
      rw [hj_eq, pow_succ', Equiv.Perm.mul_apply, hpow_c1 (j - 1) (by omega), ← hj_eq, hbj]
      simp [σ']
    -- Cycle 2 of `σ'` starts at `a`: `(σ' ^ 0) a = a`, `(σ' ^ k) a = (σ ^ (j + k)) a` for `1 ≤ k < N - j`, and `(σ' ^ (N - j)) a = a`!
    have hpow_c2 : ∀ k : ℕ, 1 ≤ k → k < N - j → (σ' ^ k) a = (σ ^ (j + k)) a := by
      intro k hk1
      induction k with
      | zero => omega
      | succ k ih =>
        intro hkl
        by_cases hk0 : k = 0
        · subst hk0
          simp only [zero_add, pow_one, σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          rw [← hbj, ← Equiv.Perm.mul_apply, ← pow_succ']
        · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          have hnea : (σ ^ (j + k)) a ≠ a := fun h => by
            have := hc1_inj (j + k) 0 (by omega) (by omega) (by simpa using h); omega
          have hneb : (σ ^ (j + k)) a ≠ b := fun h => by
            rw [← hbj] at h; have := hc1_inj (j + k) j (by omega) hj_lt h; omega
          simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.add_assoc]
    have hper_c2 : (σ' ^ (N - j)) a = a := by
      by_cases h1 : N - j = 1
      · rw [h1, pow_one]
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [← hbj, ← Equiv.Perm.mul_apply, ← pow_succ', show j + 1 = N by omega, hper_N]
      · have heq : N - j = (N - j - 1) + 1 := by omega
        rw [heq, pow_succ', Equiv.Perm.mul_apply, hpow_c2 (N - j - 1) (by omega) (by omega)]
        have hnea : (σ ^ (j + (N - j - 1))) a ≠ a := fun h => by
          have := hc1_inj (j + (N - j - 1)) 0 (by omega) (by omega) (by simpa using h); omega
        have hneb : (σ ^ (j + (N - j - 1))) a ≠ b := fun h => by
          rw [← hbj] at h; have := hc1_inj (j + (N - j - 1)) j (by omega) hj_lt h; omega
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show j + (N - j - 1) + 1 = N by omega, hper_N]
    -- Build bijection `e' : Fin j ⊕ Fin (N - j) ≃ Fin N`
    let f' : Fin j ⊕ Fin (N - j) → Fin N := fun x =>
      match x with
      | Sum.inl k => (σ' ^ k.val) (σ a)
      | Sum.inr k => (σ' ^ k.val) a
    have hf'_val : ∀ x : Fin j ⊕ Fin (N - j),
        f' x = match x with
          | Sum.inl k => (σ ^ (k.val + 1)) a
          | Sum.inr k => if k.val = 0 then a else (σ ^ (j + k.val)) a := by
      intro x
      cases x with
      | inl k => exact hpow_c1 k.val k.isLt
      | inr k =>
        by_cases hk0 : k.val = 0
        · simp [f', hk0]
        · simp [f', hk0, hpow_c2 k.val (by omega) k.isLt]
    have hf'_inj : Function.Injective f' := by
      intro x y hxy
      rw [hf'_val, hf'_val] at hxy
      cases x with
      | inl kx =>
        cases y with
        | inl ky =>
          have := hc1_inj (kx.val + 1) (ky.val + 1) (by omega) (by omega) hxy
          exact congrArg Sum.inl (Fin.ext (by omega))
        | inr ky =>
          by_cases hy0 : ky.val = 0
          · simp only [hy0, ite_true] at hxy
            have := hc1_inj (kx.val + 1) 0 (by omega) (by omega) (by simpa using hxy); omega
          · simp only [hy0, ite_false] at hxy
            have := hc1_inj (kx.val + 1) (j + ky.val) (by omega) (by omega) hxy; omega
      | inr kx =>
        cases y with
        | inl ky =>
          by_cases hx0 : kx.val = 0
          · simp only [hx0, ite_true] at hxy
            have := hc1_inj 0 (ky.val + 1) (by omega) (by omega) (by simpa using hxy); omega
          · simp only [hx0, ite_false] at hxy
            have := hc1_inj (j + kx.val) (ky.val + 1) (by omega) (by omega) hxy; omega
        | inr ky =>
          by_cases hx0 : kx.val = 0 <;> by_cases hy0 : ky.val = 0
          · exact congrArg Sum.inr (Fin.ext (by omega))
          · simp only [hx0, hy0, ite_true, ite_false] at hxy
            have := hc1_inj 0 (j + ky.val) (by omega) (by omega) (by simpa using hxy); omega
          · simp only [hx0, hy0, ite_true, ite_false] at hxy
            have := hc1_inj (j + kx.val) 0 (by omega) (by omega) (by simpa using hxy); omega
          · simp only [hx0, hy0, ite_false] at hxy
            have := hc1_inj (j + kx.val) (j + ky.val) (by omega) (by omega) hxy
            exact congrArg Sum.inr (Fin.ext (by omega))
    have hf'_bij : Function.Bijective f' :=
      (Fintype.bijective_iff_injective_and_card f').mpr
        ⟨hf'_inj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
    let e' := Equiv.ofBijective f' hf'_bij
    have hcp_ft := charpoly_two_cycles hj1 (by omega : 1 ≤ N - j) σ' η' hη' (σ a) a hper_c1 hper_c2 e'
      (fun _ => rfl) (fun _ => rfl)
    let S₁ : ℤ := ∏ k : Fin j, η' ((σ' ^ k.val) (σ a))
    let S₂ : ℤ := ∏ k : Fin (N - j), η' ((σ' ^ k.val) a)
    have hS1_pm : S₁ = 1 ∨ S₁ = -1 := by
      have : ∀ l : Finset (Fin j), (∏ k ∈ l, η' ((σ' ^ k.val) (σ a))) = 1 ∨
          (∏ k ∈ l, η' ((σ' ^ k.val) (σ a))) = -1 := fun l => by
        induction l using Finset.induction_on with
        | empty => exact Or.inl rfl
        | insert x l hx ih =>
          rw [Finset.prod_insert hx]
          rcases hη' ((σ' ^ x.val) (σ a)) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
      exact this Finset.univ
    have hS2_pm : S₂ = 1 ∨ S₂ = -1 := by
      have : ∀ l : Finset (Fin (N - j)), (∏ k ∈ l, η' ((σ' ^ k.val) a)) = 1 ∨
          (∏ k ∈ l, η' ((σ' ^ k.val) a)) = -1 := fun l => by
        induction l using Finset.induction_on with
        | empty => exact Or.inl rfl
        | insert x l hx ih =>
          rw [Finset.prod_insert hx]
          rcases hη' ((σ' ^ x.val) a) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
      exact this Finset.univ
    -- Product `S₁ * S₂ = ∏ t : Fin N, η' t = s^2 * ∏ t : Fin N, η t = ∏ k : Fin N, η ((σ^k) a)`!
    have hS_prod : S₁ * S₂ = ∏ k : Fin N, η ((σ ^ k.val) a) := by
      have h1 : S₁ * S₂ = ∏ t : Fin N, η' t := by
        rw [← Equiv.prod_comp e' η', Fintype.prod_sum_type]
        rfl
      have h2 : ∏ t : Fin N, η' t = ∏ t : Fin N, η t := by
        have hsplit : ∀ g : Fin N → ℤ, ∏ t : Fin N, g t =
            g a * (g b * ∏ t ∈ (Finset.univ.erase a).erase b, g t) := fun g => by
          rw [Finset.mul_prod_erase (Finset.univ.erase a) g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a)]
        rw [hsplit η', hsplit η]
        have hrest : ∏ t ∈ (Finset.univ.erase a).erase b, η' t =
            ∏ t ∈ (Finset.univ.erase a).erase b, η t := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have htb : t ≠ b := (Finset.mem_erase.mp ht).1
          have hta : t ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [η', hta, htb]
        rw [hrest]
        have ha' : η' a = s * η b := by simp [η']
        have hb' : η' b = s * η a := by simp [η', hab.symm]
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [ha', hb']
        linear_combination (η a * η b * ∏ t ∈ (Finset.univ.erase a).erase b, η t) * hs2
      have h3 : ∏ t : Fin N, η t = ∏ k : Fin N, η ((σ ^ k.val) a) :=
        (Equiv.prod_comp (Equiv.ofBijective _ hbij_N) η).symm
      rw [h1, h2, h3]
    have hconst : (∀ i, η i = η a) → s = 1 → S₁ = (η a) ^ j ∧ S₂ = (η a) ^ (N - j) := by
      intro hηc hs1
      have hη'c : ∀ i, η' i = η a := fun i => by
        dsimp [η']; split_ifs <;> simp [hs1, hηc]
      constructor
      · simp [S₁, hη'c]
      · simp [S₂, hη'c]
    refine ⟨j, hj1, by omega, S₁, S₂, hS1_pm, hS2_pm, hconst, ?_, ?_⟩
    · rw [hcp_f, hS_prod]
    · rw [hmulT, hcp_ft]
  · -- **Case 2: 2-cycle for `σ`, 1-cycle for `σ' = σ * swap a b`!**
    right
    let c₂ := Nat.find (hper_ex b)
    have hc2_spec : 1 ≤ c₂ ∧ (σ ^ c₂) b = b := Nat.find_spec (hper_ex b)
    have hc2_inj : ∀ i j : ℕ, i < c₂ → j < c₂ → (σ ^ i) b = (σ ^ j) b → i = j := by
      intro i j hi hj heq
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
      have hper : (σ ^ (j - i)) b = b := by
        apply (σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, heq]
      exact Nat.find_min (hper_ex b) (by omega : j - i < c₂) ⟨by omega, hper⟩
    have hdisj : ∀ (i j : ℕ), (σ ^ i) a ≠ (σ ^ j) b := by
      intro i j heq
      apply hb_in
      -- `(σ ^ j) b = (σ ^ i) a ⇒ b = (σ ^ (j * (c₂ - 1) + i)) a`
      have hmul : ∀ q : ℕ, (σ ^ (c₂ * q)) b = b := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hc2_spec.2, ih]
      refine ⟨j * (c₂ - 1) + i, ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, ← pow_add,
        show j * (c₂ - 1) + j = c₂ * j by
          have : c₂ = (c₂ - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring,
        hmul j]
    -- Build bijection `e : Fin c₁ ⊕ Fin c₂ ≃ Fin N`
    let f2 : Fin c₁ ⊕ Fin c₂ → Fin N := fun x =>
      match x with
      | Sum.inl k => (σ ^ k.val) a
      | Sum.inr k => (σ ^ k.val) b
    have hf2_inj : Function.Injective f2 := by
      intro x y hxy
      cases x with
      | inl kx =>
        cases y with
        | inl ky => exact congrArg Sum.inl (Fin.ext (hc1_inj kx.val ky.val kx.isLt ky.isLt hxy))
        | inr ky => exact (hdisj kx.val ky.val hxy).elim
      | inr kx =>
        cases y with
        | inl ky => exact (hdisj ky.val kx.val hxy.symm).elim
        | inr ky => exact congrArg Sum.inr (Fin.ext (hc2_inj kx.val ky.val kx.isLt ky.isLt hxy))
    have hf2_surj : Function.Surjective f2 := by
      intro t
      rcases hcover t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Sum.inl ⟨k % c₁, Nat.mod_lt _ (by omega)⟩, (horb_mod a c₁ hc1_spec.1 hc1_spec.2 k).symm⟩
      · exact ⟨Sum.inr ⟨k % c₂, Nat.mod_lt _ (by omega)⟩, (horb_mod b c₂ hc2_spec.1 hc2_spec.2 k).symm⟩
    let e := Equiv.ofBijective f2 ⟨hf2_inj, hf2_surj⟩
    have hsum_c : c₁ + c₂ = N := by
      have := Fintype.card_of_bijective e.bijective
      simpa [Fintype.card_sum] using this
    have hc2_eq : c₂ = N - c₁ := by omega
    -- `charpoly (signedPermMat σ η) = (X^c₁ - C S₁) * (X^c₂ - C S₂)`
    have hcp_f := charpoly_two_cycles hc1_spec.1 hc2_spec.1 σ η hη a b hc1_spec.2 hc2_spec.2 e
      (fun _ => rfl) (fun _ => rfl)
    -- Now prove `σ' = σ * swap a b` is a SINGLE `N`-cycle starting at `a`!
    have hpow_m : ∀ k : ℕ, k < N →
        (σ' ^ k) a =
          if k = 0 then a
          else if k ≤ c₂ then (σ ^ (k % c₂)) b
          else (σ ^ (k - c₂)) a := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [ite_true, Nat.succ_ne_zero, ite_false, show 1 ≤ c₂ by omega]
          simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          change (σ ^ 1) b = (σ ^ (1 % c₂)) b
          exact horb_mod b c₂ hc2_spec.1 hc2_spec.2 1
        · by_cases hkc2 : k < c₂
          · have hle1 : k ≤ c₂ := le_of_lt hkc2
            have hle2 : k + 1 ≤ c₂ := hkc2
            simp only [hk0, hle1, hle2, ite_false, ite_true, Nat.succ_ne_zero]
            rw [Nat.mod_eq_of_lt hkc2]
            have hnea : (σ ^ k) b ≠ a := (hdisj 0 k).symm
            have hneb : (σ ^ k) b ≠ b := fun h => by
              have := hc2_inj k 0 hkc2 hc2_spec.1 (by simpa using h); omega
            simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
            rw [← Equiv.Perm.mul_apply, ← pow_succ']
            exact horb_mod b c₂ hc2_spec.1 hc2_spec.2 (k + 1)
          · by_cases hkeq : k = c₂
            · subst hkeq
              simp only [hk0, le_refl, ite_false, ite_true, Nat.mod_self, pow_zero,
                Equiv.Perm.coe_one, id_eq, Nat.succ_ne_zero,
                show ¬ (c₂ + 1 ≤ c₂) by omega, Nat.add_sub_cancel_left]
              simp [σ']
            · have hgt : ¬ (k ≤ c₂) := by omega
              have hgt2 : ¬ (k + 1 ≤ c₂) := by omega
              simp only [hk0, hgt, hgt2, ite_false, Nat.succ_ne_zero]
              have hnea : (σ ^ (k - c₂)) a ≠ a := fun h => by
                have := hc1_inj (k - c₂) 0 (by omega) hc1_spec.1 (by simpa using h); omega
              have hneb : (σ ^ (k - c₂)) a ≠ b := hdisj (k - c₂) 0
              simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
              rw [← Equiv.Perm.mul_apply, ← pow_succ', show k - c₂ + 1 = k + 1 - c₂ by omega]
    have hper_m : (σ' ^ N) a = a := by
      have hstep : (σ' ^ N) a = σ' ((σ' ^ (N - 1)) a) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show N - 1 + 1 = N by omega]
      rw [hstep, hpow_m (N - 1) (by omega)]
      by_cases hc1_1 : c₁ = 1
      · have hN1_eq : N - 1 = c₂ := by omega
        rw [hN1_eq, if_neg (by omega), if_pos (le_refl _), Nat.mod_self]
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, σ', Equiv.Perm.mul_apply,
          Equiv.swap_apply_right]
        have := hc1_spec.2; rwa [hc1_1, pow_one] at this
      · have hgt : ¬ (N - 1 ≤ c₂) := by omega
        rw [if_neg (by omega), if_neg hgt]
        have hnea : (σ ^ (N - 1 - c₂)) a ≠ a := fun h => by
          have := hc1_inj (N - 1 - c₂) 0 (by omega) hc1_spec.1 (by simpa using h); omega
        have hneb : (σ ^ (N - 1 - c₂)) a ≠ b := hdisj (N - 1 - c₂) 0
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show N - 1 - c₂ + 1 = c₁ by omega, hc1_spec.2]
    have hbij_m : Function.Bijective (fun k : Fin N => (σ' ^ k.val) a) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro x y hxy
      dsimp only at hxy
      rw [hpow_m x.val x.isLt, hpow_m y.val y.isLt] at hxy
      by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
      · exact Fin.ext (by omega)
      · simp only [hx0, hy0, ite_true, ite_false] at hxy
        split_ifs at hxy with hyc
        · exact (hdisj 0 (y.val % c₂) hxy).elim
        · have := hc1_inj 0 (y.val - c₂) hc1_spec.1 (by omega) (by simpa using hxy); omega
      · simp only [hx0, hy0, ite_true, ite_false] at hxy
        split_ifs at hxy with hxc
        · exact (hdisj 0 (x.val % c₂) hxy.symm).elim
        · have := hc1_inj (x.val - c₂) 0 (by omega) hc1_spec.1 (by simpa using hxy); omega
      · simp only [hx0, hy0, ite_false] at hxy
        split_ifs at hxy with hxc hyc hyc
        · have hmod := hc2_inj (x.val % c₂) (y.val % c₂) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hxy
          by_cases hxlt : x.val < c₂ <;> by_cases hylt : y.val < c₂
          · rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod; exact Fin.ext hmod
          · have hyc2 : y.val = c₂ := by omega
            rw [Nat.mod_eq_of_lt hxlt, hyc2, Nat.mod_self] at hmod; omega
          · have hxc2 : x.val = c₂ := by omega
            rw [hxc2, Nat.mod_self, Nat.mod_eq_of_lt hylt] at hmod; omega
          · exact Fin.ext (by omega)
        · exact (hdisj (y.val - c₂) (x.val % c₂) hxy.symm).elim
        · exact (hdisj (x.val - c₂) (y.val % c₂) hxy).elim
        · have := hc1_inj (x.val - c₂) (y.val - c₂) (by omega) (by omega) hxy
          exact Fin.ext (by omega)
    have hcp_ft := charpoly_single_cycle (by omega) σ' η' hη' a hbij_m hper_m
    let S₁ : ℤ := ∏ k : Fin c₁, η ((σ ^ k.val) a)
    let S₂ : ℤ := ∏ k : Fin c₂, η ((σ ^ k.val) b)
    have hS1_pm : S₁ = 1 ∨ S₁ = -1 := by
      have : ∀ l : Finset (Fin c₁), (∏ k ∈ l, η ((σ ^ k.val) a)) = 1 ∨
          (∏ k ∈ l, η ((σ ^ k.val) a)) = -1 := fun l => by
        induction l using Finset.induction_on with
        | empty => exact Or.inl rfl
        | insert x l hx ih =>
          rw [Finset.prod_insert hx]
          rcases hη ((σ ^ x.val) a) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
      exact this Finset.univ
    have hS2_pm : S₂ = 1 ∨ S₂ = -1 := by
      have : ∀ l : Finset (Fin c₂), (∏ k ∈ l, η ((σ ^ k.val) b)) = 1 ∨
          (∏ k ∈ l, η ((σ ^ k.val) b)) = -1 := fun l => by
        induction l using Finset.induction_on with
        | empty => exact Or.inl rfl
        | insert x l hx ih =>
          rw [Finset.prod_insert hx]
          rcases hη ((σ ^ x.val) b) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
      exact this Finset.univ
    have hS_prod : ∏ k : Fin N, η' ((σ' ^ k.val) a) = S₁ * S₂ := by
      have h1 : ∏ k : Fin N, η' ((σ' ^ k.val) a) = ∏ t : Fin N, η' t :=
        Equiv.prod_comp (Equiv.ofBijective _ hbij_m) η'
      have h2 : ∏ t : Fin N, η' t = ∏ t : Fin N, η t := by
        have hsplit : ∀ g : Fin N → ℤ, ∏ t : Fin N, g t =
            g a * (g b * ∏ t ∈ (Finset.univ.erase a).erase b, g t) := fun g => by
          rw [Finset.mul_prod_erase (Finset.univ.erase a) g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a)]
        rw [hsplit η', hsplit η]
        have hrest : ∏ t ∈ (Finset.univ.erase a).erase b, η' t =
            ∏ t ∈ (Finset.univ.erase a).erase b, η t := by
          refine Finset.prod_congr rfl fun t ht => ?_
          have htb : t ≠ b := (Finset.mem_erase.mp ht).1
          have hta : t ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [η', hta, htb]
        rw [hrest]
        have ha' : η' a = s * η b := by simp [η']
        have hb' : η' b = s * η a := by simp [η', hab.symm]
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [ha', hb']
        linear_combination (η a * η b * ∏ t ∈ (Finset.univ.erase a).erase b, η t) * hs2
      have h3 : ∏ t : Fin N, η t = S₁ * S₂ := by
        rw [← Equiv.prod_comp e η, Fintype.prod_sum_type]; rfl
      rw [h1, h2, h3]
    have hconst : (∀ i, η i = η a) → s = 1 → S₁ = (η a) ^ c₁ ∧ S₂ = (η a) ^ (N - c₁) := by
      intro hηc _
      constructor
      · simp [S₁, hηc]
      · simp [S₂, hηc, hc2_eq]
    refine ⟨c₁, hc1_spec.1, by omega, S₁, S₂, hS1_pm, hS2_pm, hconst, ?_, ?_⟩
    · rw [hcp_f, ← hc2_eq]
    · rw [hmulT, hcp_ft, hS_prod]

/-! ### 3. Rational conjugation transferring `charpoly` from `AM_lat m` / `DM_lat m` to `ℤ^{m+1}` / `ℤ^m` -/

/-- If `M_ext : Matrix (Fin (m+1)) (Fin (m+1)) ℤ` restricts via `Φ : (Fin m → ℤ) ≃ₗ[ℤ] AM_lat m`
to `B : Matrix (Fin m) (Fin m) ℤ` and maps the all-ones vector to `ε • 1`, then
`M_ext.charpoly = B.charpoly * (X - C ε)`. -/
lemma charpoly_ext_Am {m : ℕ} (Φ : (Fin m → ℤ) ≃ₗ[ℤ] AM_lat m)
    (B : Matrix (Fin m) (Fin m) ℤ) (M_ext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (ε : ℤ)
    (hres : ∀ v : Fin m → ℤ, M_ext *ᵥ (Φ v).val = (Φ (B *ᵥ v)).val)
    (hone : M_ext *ᵥ (fun _ => 1) = ε • (fun _ => 1)) :
    M_ext.charpoly = B.charpoly * (X - C ε) := by
  -- Construct invertible change-of-basis matrix `P : Matrix (Fin (m+1)) (Fin m ⊕ Fin 1) ℚ`
  let Pmat : Matrix (Fin (m + 1)) (Fin m ⊕ Fin 1) ℚ := fun t col =>
    match col with
    | Sum.inl j => ((Φ (Pi.single j 1)).val t : ℚ)
    | Sum.inr _ => 1
  -- Rational inverse `Pinv : Matrix (Fin m ⊕ Fin 1) (Fin (m+1)) ℚ`:
  -- Notice `(m + 1) • Pi.single t 1 - (fun _ => 1) ∈ AM_lat m`!
  let projAM : Fin (m + 1) → AM_lat m := fun t =>
    ⟨fun k => (if k = t then (m + 1 : ℤ) else 0) - 1, by
      change ∑ k : Fin (m + 1), ((if k = t then (m + 1 : ℤ) else 0) - 1) = 0
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring⟩
  let Pinv : Matrix (Fin m ⊕ Fin 1) (Fin (m + 1)) ℚ := fun row t =>
    match row with
    | Sum.inl i => ((Φ.symm (projAM t)) i : ℚ) / (m + 1 : ℚ)
    | Sum.inr _ => (1 : ℚ) / (m + 1 : ℚ)
  have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hm1_ne' : (m + 1 : ℚ) ≠ 0 := by positivity
  -- Verify `Pmat * Pinv = 1`
  have hPPinv : Pmat * Pinv = 1 := by
    ext k t
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Pmat, Pinv,
      Matrix.one_apply]
    have hsum_Φ : ∑ j : Fin m, ((Φ (Pi.single j 1)).val k : ℚ) * ((Φ.symm (projAM t)) j : ℚ) =
        ((projAM t).val k : ℚ) := by
      have hZ : ∑ j : Fin m, (Φ.symm (projAM t)) j * (Φ (Pi.single j 1)).val k = (projAM t).val k := by
        have hdecomp : Φ.symm (projAM t) = ∑ j : Fin m, (Φ.symm (projAM t)) j • Pi.single j 1 := by
          ext i; simp [Pi.single_apply]
        have happ := congrArg (fun u => (Φ u).val k) hdecomp
        dsimp only at happ
        rw [LinearEquiv.apply_symm_apply, map_sum, Submodule.coe_sum, Finset.sum_apply] at happ
        rw [happ]
        refine Finset.sum_congr rfl fun j _ => by
          rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hQ := congrArg (Int.cast : ℤ → ℚ) hZ
      push_cast at hQ
      rw [← hQ]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hdiv : ∑ j : Fin m, ((Φ (Pi.single j 1)).val k : ℚ) * (((Φ.symm (projAM t)) j : ℚ) / (m + 1 : ℚ)) =
        ((projAM t).val k : ℚ) / (m + 1 : ℚ) := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, hsum_Φ]
    rw [hdiv, one_mul, ← add_div]
    simp only [projAM, Int.cast_sub, Int.cast_ite, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_zero]
    split_ifs <;> (field_simp [hm1_ne']; ring)
  -- Convert via `eIdx : Fin (m + 1) ≃ Fin m ⊕ Fin 1` to square matrices for `Matrix.charpoly_units_conj`
  let eIdx : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := (finSumFinEquiv (m := m) (n := 1))
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Pmat.submatrix id eIdx.symm
  let Uinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Pinv.submatrix eIdx.symm id
  have hUUinv : U * Uinv = 1 := by
    ext k t
    simp only [Matrix.mul_apply, U, Uinv, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp eIdx.symm (fun x => Pmat k x * Pinv x t)]
    exact congrFun (congrFun hPPinv k) t
  have hUinvU : Uinv * U = 1 := mul_eq_one_comm.mp hUUinv
  -- Compute `M_ext_ℚ * Pmat = Pmat * fromBlocks B_ℚ 0 0 ε_1`
  let blk : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℚ :=
    Matrix.fromBlocks (B.map (Int.castRingHom ℚ)) 0 0 (Matrix.of fun _ _ => (ε : ℚ))
  have hconj : (M_ext.map (Int.castRingHom ℚ)) * Pmat = Pmat * blk := by
    ext k col
    cases col with
    | inl j =>
      have h1 : ((M_ext.map (Int.castRingHom ℚ)) * Pmat) k (Sum.inl j) =
          ((M_ext *ᵥ (Φ (Pi.single j 1)).val) k : ℚ) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Pmat, Matrix.mulVec, dotProduct]
        push_cast; rfl
      have h2 : (Pmat * blk) k (Sum.inl j) = ((Φ (B *ᵥ Pi.single j 1)).val k : ℚ) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Pmat, blk,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
          add_zero, Matrix.map_apply]
        have hdecomp : B *ᵥ Pi.single j 1 = ∑ i : Fin m, (B i j) • Pi.single i 1 := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have happ := congrArg (fun u => (Φ u).val k) hdecomp
        dsimp only at happ
        rw [map_sum, Submodule.coe_sum, Finset.sum_apply] at happ
        rw [happ]; push_cast
        refine Finset.sum_congr rfl fun i _ => by
          rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_comm,
            Int.coe_castRingHom]
      rw [h1, h2, hres]
    | inr u =>
      have h1 : ((M_ext.map (Int.castRingHom ℚ)) * Pmat) k (Sum.inr u) =
          ((M_ext *ᵥ (fun _ => 1)) k : ℚ) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Pmat, Matrix.mulVec, dotProduct, mul_one]
        push_cast; rfl
      have h2 : (Pmat * blk) k (Sum.inr u) = (ε : ℚ) := by
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Pmat, blk]
      rw [h1, h2, hone]; simp
  -- Transfer `charpoly` via `Uinv * M_ext_ℚ * U = blk.submatrix eIdx.symm eIdx.symm`
  have hconjU : Uinv * (M_ext.map (Int.castRingHom ℚ)) * U = blk.submatrix eIdx.symm eIdx.symm := by
    have hMU : (M_ext.map (Int.castRingHom ℚ)) * U = U * blk.submatrix eIdx.symm eIdx.symm := by
      ext k t
      have hlhs : ((M_ext.map (Int.castRingHom ℚ)) * U) k t =
          ((M_ext.map (Int.castRingHom ℚ)) * Pmat) k (eIdx.symm t) := rfl
      have hrhs : (U * blk.submatrix eIdx.symm eIdx.symm) k t =
          (Pmat * blk) k (eIdx.symm t) := by
        simp only [Matrix.mul_apply, U, Matrix.submatrix_apply, id_eq]
        exact Equiv.sum_comp eIdx.symm (fun x => Pmat k x * blk x (eIdx.symm t))
      rw [hlhs, hrhs, hconj]
    rw [Matrix.mul_assoc, hMU, ← Matrix.mul_assoc, hUinvU, Matrix.one_mul]
  let uUnit : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)ˣ := ⟨U, Uinv, hUUinv, hUinvU⟩
  have hcp_Q : (M_ext.map (Int.castRingHom ℚ)).charpoly =
      (B.map (Int.castRingHom ℚ)).charpoly * (X - C (ε : ℚ)) := by
    have h1 : (M_ext.map (Int.castRingHom ℚ)).charpoly =
        (Uinv * (M_ext.map (Int.castRingHom ℚ)) * U).charpoly := by
      simpa [uUnit] using (Matrix.charpoly_units_conj' uUnit (M_ext.map (Int.castRingHom ℚ))).symm
    rw [h1, hconjU]
    have hreidx : (blk.submatrix eIdx.symm eIdx.symm).charpoly = blk.charpoly := by
      unfold Matrix.charpoly
      have hcm : (blk.submatrix eIdx.symm eIdx.symm).charmatrix =
          blk.charmatrix.submatrix eIdx.symm eIdx.symm := by
        ext x y
        simp only [Matrix.charmatrix, Matrix.submatrix_apply, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, eIdx.symm.apply_eq_iff_eq]
        rfl
      rw [hcm]
      exact Matrix.det_reindex_self eIdx blk.charmatrix
    rw [hreidx, Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    unfold Matrix.charpoly Matrix.charmatrix
    rw [Matrix.det_unique]
    simp
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, Polynomial.map_mul, ← Matrix.charpoly_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
  exact hcp_Q

/-- If `M_ext : Matrix (Fin m) (Fin m) ℤ` restricts via `Φ : (Fin m → ℤ) ≃ₗ[ℤ] DM_lat m`
to `B : Matrix (Fin m) (Fin m) ℤ`, then `M_ext.charpoly = B.charpoly`. -/
lemma charpoly_ext_Dm {m : ℕ} (Φ : (Fin m → ℤ) ≃ₗ[ℤ] DM_lat m)
    (B M_ext : Matrix (Fin m) (Fin m) ℤ)
    (hres : ∀ v : Fin m → ℤ, M_ext *ᵥ (Φ v).val = (Φ (B *ᵥ v)).val) :
    M_ext.charpoly = B.charpoly := by
  let Pmat : Matrix (Fin m) (Fin m) ℚ := fun t j => ((Φ (Pi.single j 1)).val t : ℚ)
  let twoSingle : Fin m → DM_lat m := fun t =>
    ⟨fun k => if k = t then 2 else 0, by
      change Even (∑ k : Fin m, if k = t then (2 : ℤ) else 0)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact ⟨1, by ring⟩⟩
  let Pinv : Matrix (Fin m) (Fin m) ℚ := fun i t => ((Φ.symm (twoSingle t)) i : ℚ) / 2
  have hPPinv : Pmat * Pinv = 1 := by
    ext k t
    simp only [Matrix.mul_apply, Pmat, Pinv, Matrix.one_apply]
    have hZ : ∑ j : Fin m, (Φ.symm (twoSingle t)) j * (Φ (Pi.single j 1)).val k = (twoSingle t).val k := by
      have hdecomp : Φ.symm (twoSingle t) = ∑ j : Fin m, (Φ.symm (twoSingle t)) j • Pi.single j 1 := by
        ext i; simp [Pi.single_apply]
      have happ := congrArg (fun u => (Φ u).val k) hdecomp
      dsimp only at happ
      rw [LinearEquiv.apply_symm_apply, map_sum, Submodule.coe_sum, Finset.sum_apply] at happ
      rw [happ]
      refine Finset.sum_congr rfl fun j _ => by
        rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hQ := congrArg (Int.cast : ℤ → ℚ) hZ
    push_cast at hQ
    have hdiv : ∑ j : Fin m, ((Φ (Pi.single j 1)).val k : ℚ) * (((Φ.symm (twoSingle t)) j : ℚ) / 2) =
        ((twoSingle t).val k : ℚ) / 2 := by
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      congr 1; rw [← hQ]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hdiv]
    simp only [twoSingle, Int.cast_ite, Int.cast_ofNat, Int.cast_zero]
    split_ifs <;> norm_num
  have hPinvP : Pinv * Pmat = 1 := mul_eq_one_comm.mp hPPinv
  have hconj : (M_ext.map (Int.castRingHom ℚ)) * Pmat = Pmat * (B.map (Int.castRingHom ℚ)) := by
    ext k j
    have h1 : ((M_ext.map (Int.castRingHom ℚ)) * Pmat) k j =
        ((M_ext *ᵥ (Φ (Pi.single j 1)).val) k : ℚ) := by
      simp only [Matrix.mul_apply, Matrix.map_apply, Pmat, Matrix.mulVec, dotProduct]; push_cast; rfl
    have h2 : (Pmat * (B.map (Int.castRingHom ℚ))) k j = ((Φ (B *ᵥ Pi.single j 1)).val k : ℚ) := by
      simp only [Matrix.mul_apply, Matrix.map_apply, Pmat]
      have hdecomp : B *ᵥ Pi.single j 1 = ∑ i : Fin m, (B i j) • Pi.single i 1 := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have happ := congrArg (fun u => (Φ u).val k) hdecomp
      dsimp only at happ
      rw [map_sum, Submodule.coe_sum, Finset.sum_apply] at happ
      rw [happ]; push_cast
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_comm,
          Int.coe_castRingHom]
    rw [h1, h2, hres]
  let uUnit : (Matrix (Fin m) (Fin m) ℚ)ˣ := ⟨Pmat, Pinv, hPPinv, hPinvP⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  have hsim : Pinv * (M_ext.map (Int.castRingHom ℚ)) * Pmat = B.map (Int.castRingHom ℚ) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  rw [← hsim]
  simpa [uUnit] using (Matrix.charpoly_units_conj' uUnit (M_ext.map (Int.castRingHom ℚ))).symm

/-! ### 4. Polynomial algebra helpers matching `A_m` and `D_m` charpolys to `seedPolyPair` -/

lemma eval_geomSum_one (k : ℕ) : (geomSum k).eval 1 = k := by
  simp [geomSum]

lemma eval_altSum_neg_one (k : ℕ) : (altSum k).eval (-1) = k := by
  unfold altSum
  rw [Polynomial.eval_finset_sum]
  have h1 : ∀ i ∈ Finset.range k, (C ((-1 : ℤ) ^ i) * X ^ i).eval (-1) = 1 := fun i _ => by
    simp [← mul_pow]
  rw [Finset.sum_congr rfl h1]; simp

lemma X_sub_one_ne_zero_int : (X - 1 : ℤ[X]) ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this

lemma X_add_one_ne_zero_int : (X + 1 : ℤ[X]) ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this

lemma geomSum_comp_neg (k : ℕ) : (geomSum k).comp (-X) = altSum k := by
  unfold geomSum altSum
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.pow_comp, Polynomial.X_comp, neg_pow]; simp

lemma X_add_one_mul_geomSum_comp_neg_even {k : ℕ} (heven : Even k) :
    (X + 1 : ℤ[X]) * (geomSum k).comp (-X) = -(X ^ k - 1) := by
  have h := congrArg (fun F : ℤ[X] => F.comp (-X)) (X_sub_one_mul_geomSum k)
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.pow_comp, heven.neg_pow] at h
  linear_combination -h

/-- Common-root contradiction for `X^d` sharing roots: `circleRoot (2π/d)` for `d ≥ 2`. -/
lemma circleRoot_two_pi_div_pow {d k : ℕ} (hd : 2 ≤ d) (hdk : d ∣ k) :
    (circleRoot (2 * Real.pi / d)) ^ k = 1 := by
  obtain ⟨q, rfl⟩ := hdk
  rw [pow_mul, ← circleRoot_nsmul]
  have harg : (d : ℝ) * (2 * Real.pi / d) = 2 * Real.pi := mul_div_cancel₀ _ (by positivity)
  rw [harg, circleRoot, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, one_pow]

lemma circleRoot_two_pi_div_ne_one {d : ℕ} (hd : 2 ≤ d) :
    circleRoot (2 * Real.pi / d) ≠ 1 := by
  intro h
  rw [← circleRoot_zero] at h
  have hlt : 2 * Real.pi / d < 2 * Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < d)]
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    nlinarith [Real.pi_pos]
  have heq := circleRoot_injective_on ⟨by positivity, hlt⟩ ⟨le_refl 0, by positivity⟩ h
  have hpos : 0 < 2 * Real.pi / d := by positivity
  linarith

lemma circleRoot_pi_div_pow_even {d k : ℕ} (hd : 2 ≤ d) (hdk : d ∣ k) (heven : Even (k / d)) :
    (circleRoot (Real.pi / d)) ^ k = 1 := by
  have hk : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
  rw [hk, pow_mul, ← circleRoot_nsmul]
  have harg : (d : ℝ) * (Real.pi / d) = Real.pi := mul_div_cancel₀ _ (by positivity)
  rw [harg, circleRoot_pi, heven.neg_one_pow]

lemma circleRoot_pi_div_pow_odd {d k : ℕ} (hd : 2 ≤ d) (hdk : d ∣ k) (hodd : Odd (k / d)) :
    (circleRoot (Real.pi / d)) ^ k = -1 := by
  have hk : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
  rw [hk, pow_mul, ← circleRoot_nsmul]
  have harg : (d : ℝ) * (Real.pi / d) = Real.pi := mul_div_cancel₀ _ (by positivity)
  rw [harg, circleRoot_pi, hodd.neg_one_pow]

lemma circleRoot_pi_div_ne_neg_one {d : ℕ} (hd : 2 ≤ d) :
    circleRoot (Real.pi / d) ≠ -1 := by
  intro h
  rw [← circleRoot_pi] at h
  have hlt : Real.pi / d < 2 * Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < d)]
    have : (1 : ℝ) < 2 * (d : ℝ) := by
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    nlinarith [Real.pi_pos]
  have heq := circleRoot_injective_on ⟨by positivity, hlt⟩ ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩ h
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt2 : Real.pi / d < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < d)]; nlinarith [Real.pi_pos]
  linarith

/-- Squarefreeness helper: `Q` from `InterlacingData` cannot be divisible by `(X - 1)^2`. -/
lemma not_X_sub_one_sq_dvd_Q {P Q : ℤ[X]} (D : InterlacingData P Q) :
    ¬ ((X - 1 : ℤ[X]) ^ 2 ∣ Q) := by
  rintro ⟨R, hR⟩
  have hC : ((X - 1 : ℂ[X]) ^ 2) ∣ Q.map (Int.castRingHom ℂ) := by
    refine ⟨R.map (Int.castRingHom ℂ), ?_⟩
    simpa [Polynomial.map_mul, Polynomial.map_pow] using congrArg (Polynomial.map (Int.castRingHom ℂ)) hR
  have h1 : (X - C (1 : ℂ)) ^ 2 ∣ Q.map (Int.castRingHom ℂ) := by simpa using hC
  have h2le : 2 ≤ (Q.map (Int.castRingHom ℂ)).roots.count 1 := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff (D.hQm.map _).ne_zero]
    exact h1
  have hle1 : (Q.map (Int.castRingHom ℂ)).roots.count 1 ≤ 1 := by
    rw [D.hQfac, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.count_bind]
    have hsum : (∑ i : Fin D.m, Multiset.count (1 : ℂ) {D.β i}) = 1 := by
      rw [Finset.sum_eq_single ⟨0, D.hm⟩]
      · simp [InterlacingData.β, D.hθ0]
      · intro i _ hi
        have hne : (1 : ℂ) ≠ D.β i := fun h => hi (D.β_inj (by
          simpa [InterlacingData.β, D.hθ0] using h.symm))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact le_of_eq hsum
  omega

/-! ### 5. The `A_m` (`m ≥ 9`) and `D_m` (`m ≥ 9`) classification cases -/

/-- **`A_m` (`m ≥ 9`) case**: if `(ℤ^m, gramMatrix)` is isometric to `AM_lat m`, then `(P, Q)`
equals `seedPolyPair (.inl (.A m j)) negSign` for an admissible generic seed `A(m, j)`. -/
theorem mcKeeSmyth_Am_ge_9 {P Q : ℤ[X]} (D : InterlacingData P Q) (hm9 : 9 ≤ D.m)
    (Φ : (Fin D.m → ℤ) ≃ₗ[ℤ] AM_lat D.m)
    (hΦ : ∀ u v : Fin D.m → ℤ, stdDot (Φ u).val (Φ v).val = BZ D.gramMatrix u v) :
    ∃ (j : ℕ) (negSign : Bool),
      (GenericSeed.A D.m j).Admissible ∧ (P, Q) = seedPolyPair (.inl (.A D.m j)) negSign := by
  let f : AM_lat D.m →ₗ[ℤ] AM_lat D.m :=
    Φ.toLinearMap.comp (D.companionB.mulVecLin.comp Φ.symm.toLinearMap)
  have hf_iso : ∀ x y : AM_lat D.m, stdDot (f x).val (f y).val = stdDot x.val y.val := by
    intro x y
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
    rw [hΦ, D.companionB_isometry, ← hΦ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨ε, hε, σ, hσ⟩ := aut_Am_classification (by omega) f hf_iso
  let e0 : Fin D.m → ℤ := Pi.single ⟨0, by omega⟩ 1
  have hr0_norm : stdDot (Φ e0).val (Φ e0).val = 2 := by
    rw [hΦ, BZ_single_single, D.gramMatrix_diag]
  obtain ⟨a, b, hab, hr0⟩ := norm_two_roots_Am hr0_norm
  -- Check orbit covering: `orb_σ(a) ∪ orb_σ(b) = Fin (m + 1)`
  have hcover : ∀ t : Fin (D.m + 1), (∃ k : ℕ, (σ ^ k) a = t) ∨ (∃ k : ℕ, (σ ^ k) b = t) := by
    intro t
    by_contra hnot; push_neg at hnot
    -- Show every `(f ^ k) (Φ e0)` vanishes at `t`
    have hpow_zero : ∀ k : ℕ, ∀ x : AM_lat D.m,
        (∀ r : ℕ, x.val ((σ⁻¹ ^ r) t) = 0) → ((f ^ k) x).val t = 0 := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx 0
      | succ k ih =>
        intro x hx
        have hstep : ((f ^ (k + 1)) x).val t = ((f ^ k) (f x)).val t := by
          rw [pow_succ, Module.End.mul_apply]
        rw [hstep]
        apply ih (f x)
        intro r
        rw [hσ x ((σ⁻¹ ^ r) t)]
        have hsymm : σ.symm ((σ⁻¹ ^ r) t) = (σ⁻¹ ^ (r + 1)) t := by
          rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        rw [hsymm, hx (r + 1), mul_zero]
    have hx0 : ∀ r : ℕ, (Φ e0).val ((σ⁻¹ ^ r) t) = 0 := by
      intro r
      rw [hr0]; simp only [Pi.sub_apply, Pi.single_apply]
      have hna : (σ⁻¹ ^ r) t ≠ a := fun h => hnot.1 r (by
        have := congrArg (σ ^ r) h
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at this
        exact this.symm)
      have hnb : (σ⁻¹ ^ r) t ≠ b := fun h => hnot.2 r (by
        have := congrArg (σ ^ r) h
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at this
        exact this.symm)
      rw [if_neg hna, if_neg hnb, sub_self]
    -- Every standard basis vector `e_i = B₀^i *ᵥ e0` maps under `Φ` to `(f^i) (Φ e0)`, hence vanishes at `t`!
    have hbasis_pow : ∀ i : Fin D.m, (D.companionB ^ i.val) *ᵥ e0 = Pi.single i 1 := by
      intro i
      obtain ⟨n, hn⟩ := i
      induction n with
      | zero => rw [pow_zero, Matrix.one_mulVec]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), D.companionB_mulVec_single, dif_pos hn]
    have hf_pow : ∀ k : ℕ, (f ^ k) (Φ e0) = Φ ((D.companionB ^ k) *ᵥ e0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
        simp [f]
    -- Contradiction with `u_t - u_{t'} ∈ AM_lat m`!
    obtain ⟨t', htt'⟩ : ∃ t' : Fin (D.m + 1), t' ≠ t := by
      by_cases ht0 : t.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    let w : AM_lat D.m := ⟨(Pi.single t (1 : ℤ) : Fin (D.m + 1) → ℤ) - Pi.single t' 1, by
      change ∑ k : Fin (D.m + 1),
        ((Pi.single t (1 : ℤ) : Fin (D.m + 1) → ℤ) k - (Pi.single t' (1 : ℤ) : Fin (D.m + 1) → ℤ) k) = 0
      rw [Finset.sum_sub_distrib]; simp [Pi.single_apply]⟩
    have hw_zero : w.val t = 0 := by
      have hu : Φ.symm w = ∑ i : Fin D.m, (Φ.symm w i) • Pi.single i 1 := by
        ext j; simp [Pi.single_apply]
      have happ := congrArg (fun u => (Φ u).val t) hu
      dsimp only at happ
      rw [LinearEquiv.apply_symm_apply, map_sum, Submodule.coe_sum, Finset.sum_apply] at happ
      rw [happ]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← hbasis_pow i, ← hf_pow i.val,
        hpow_zero i.val (Φ e0) hx0, mul_zero]
    have hw_one : w.val t = 1 := by simp [w, htt'.symm]
    omega
  -- Express `M_f = signedPermMat σ (fun _ => ε)` and `T = swap a b` (reflection along `u_a - u_b`!)
  let η : Fin (D.m + 1) → ℤ := fun _ => ε
  let M_f : Matrix (Fin (D.m + 1)) (Fin (D.m + 1)) ℤ := signedPermMat σ η
  let T : Matrix (Fin (D.m + 1)) (Fin (D.m + 1)) ℤ := Matrix.of fun i j =>
    if i = a then (if j = b then 1 else 0)
    else if i = b then (if j = a then 1 else 0)
    else if i = j then 1 else 0
  have hMf_res : ∀ v : Fin D.m → ℤ, M_f *ᵥ (Φ v).val = (Φ (D.companionB *ᵥ v)).val := by
    intro v; ext t
    rw [signedPermMat_mulVec]
    have hfv : (f (Φ v)).val t = ε * (Φ v).val (σ.symm t) := hσ (Φ v) t
    have hfv2 : f (Φ v) = Φ (D.companionB *ᵥ v) := by simp [f]
    rw [← hfv2, hfv]
  have hMf_one : M_f *ᵥ (fun _ => 1) = ε • (fun _ => 1) := by
    ext t; rw [signedPermMat_mulVec]; simp [η]
  have hT_res : ∀ v : Fin D.m → ℤ, T *ᵥ (Φ v).val = (Φ (D.reflE0 *ᵥ v)).val := by
    intro v
    rw [D.reflE0_mulVec, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul]
    have hdot : BZ D.gramMatrix e0 v = (Φ v).val a - (Φ v).val b := by
      rw [← hΦ, hr0, stdDot_sub_left, stdDot_single_left, stdDot_single_left]
      ring
    dsimp only [e0] at hdot hr0
    ext t
    simp only [Matrix.mulVec, dotProduct, T, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hdot, hr0, Pi.single_apply]
    by_cases hta : t = a
    · subst t
      rw [Finset.sum_eq_single b]
      · simp [hab]
      · intro k _ hkb; simp [hkb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases htb : t = b
      · subst t
        rw [Finset.sum_eq_single a]
        · simp [hab.symm]
        · intro k _ hka; simp [hta, hka]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single t]
        · simp [hta, htb]
        · intro k _ hkt; simp [hta, htb, hkt.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
  have hMT_res : ∀ v : Fin D.m → ℤ, (M_f * T) *ᵥ (Φ v).val = (Φ ((D.companionB * D.reflE0) *ᵥ v)).val := by
    intro v
    rw [← Matrix.mulVec_mulVec, hT_res, hMf_res, Matrix.mulVec_mulVec]
  have hMT_one : (M_f * T) *ᵥ (fun _ => 1) = ε • (fun _ => 1) := by
    have hT_one : T *ᵥ (fun _ => 1) = (fun _ => 1) := by
      ext t; simp only [Matrix.mulVec, dotProduct, T, Matrix.of_apply, mul_one]
      by_cases hta : t = a
      · subst hta; rw [Finset.sum_eq_single b] <;> simp
      · by_cases htb : t = b
        · subst htb; rw [Finset.sum_eq_single a] <;> simp [hab.symm]
        · rw [Finset.sum_eq_single t]
          · simp [hta, htb]
          · intro k _ hkt; simp [hta, htb, hkt.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← Matrix.mulVec_mulVec, hT_one, hMf_one]
  -- Pull back `charpoly` identities to `Q` and `P`!
  have hcpQ_ext : M_f.charpoly = Q * (X - C ε) := by
    rw [charpoly_ext_Am Φ D.companionB M_f ε hMf_res hMf_one, D.companionB_charpoly]
  have hcpP_ext : (M_f * T).charpoly = P * (X - C ε) := by
    rw [charpoly_ext_Am Φ (D.companionB * D.reflE0) (M_f * T) ε hMT_res hMT_one,
      D.companionB_mul_reflE0_charpoly]
  -- Apply the 1-cycle / 2-cycle theorem!
  have hcases := signedPerm_two_orbit_charpolys (by omega : 2 ≤ D.m + 1) σ η (fun _ => hε) a b hab
    1 (Or.inl rfl) hcover
  dsimp only at hcases
  rcases hcases with ⟨j, hj1, hjlt, S₁, S₂, _, _, hconst, hQraw, hPraw⟩ |
                     ⟨j, hj1, hjlt, S₁, S₂, _, _, hconst, hQraw, hPraw⟩
  · -- **Subcase A1**: `Q * (X - C ε) = X^(m+1) - ε^(m+1)`, `P * (X - C ε) = (X^j - ε^j)(X^(m+1-j) - ε^(m+1-j))`
    obtain ⟨hS1, hS2⟩ := hconst (fun _ => rfl) rfl
    simp only [η] at hS1 hS2
    rw [hcpQ_ext, hS1, hS2, ← pow_add, show j + (D.m + 1 - j) = D.m + 1 by omega] at hQraw
    rw [hcpP_ext, hS1, hS2] at hPraw
    -- Force `ε = -1` (if `ε = 1`, `Q = geomSum (m+1)` has `Q(1) = m+1 ≠ 0`!)
    rcases hε with rfl | rfl
    · exfalso
      have hQeq : Q = geomSum (D.m + 1) := by
        apply mul_right_cancel₀ X_sub_one_ne_zero_int
        rw [show (X - C (1 : ℤ)) = X - 1 by simp] at hQraw
        rw [hQraw, mul_comm, X_sub_one_mul_geomSum]; simp
      have h1 := D.Q_eval_one
      rw [hQeq, eval_geomSum_one] at h1
      omega
    · -- `ε = -1`: `Q * (X + 1) = X^(m+1) - (-1)^(m+1)`
      have hX1 : (X - C (-1 : ℤ)) = X + 1 := by simp [sub_neg_eq_add]
      rw [hX1] at hQraw hPraw
      -- Force `m` odd (i.e. `m + 1` even), since `Q(1) = 0`!
      have hm_odd : Odd D.m := by
        by_contra hnot
        have hm_even : Even D.m := Nat.not_odd_iff_even.mp hnot
        have hm1_odd : Odd (D.m + 1) := hm_even.add_one
        have hev := congrArg (Polynomial.eval 1) hQraw
        simp [D.Q_eval_one, hm1_odd.neg_one_pow] at hev
      have hm1_even : Even (D.m + 1) := hm_odd.add_odd odd_one
      -- Force `j` odd (if `j` even, `P(1) * 2 = 0`, contradicting `P(1) ≠ 0`!)
      have hj_odd : Odd j := by
        by_contra hnot
        have hj_even : Even j := Nat.not_odd_iff_even.mp hnot
        have hev := congrArg (Polynomial.eval 1) hPraw
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, one_pow, hj_even.neg_one_pow,
          sub_self, zero_mul] at hev
        have hP1 := D.P_eval_one_ne_zero
        omega
      have hk_odd : Odd (D.m + 1 - j) := by
        obtain ⟨a, ha⟩ := hm1_even
        obtain ⟨b, hb⟩ := hj_odd
        exact ⟨a - b - 1, by omega⟩
      rw [hm1_even.neg_one_pow] at hQraw
      rw [hj_odd.neg_one_pow, hk_odd.neg_one_pow] at hPraw
      -- Force `Nat.Coprime j (m + 1)` via common root `circleRoot (π / d)`!
      have hcop : Nat.Coprime j (D.m + 1) := by
        by_contra hnc
        let d := Nat.gcd j (D.m + 1)
        have hd2 : 2 ≤ d := by
          have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
          have hd_ne1 : d ≠ 1 := hnc
          omega
        have hdj : d ∣ j := Nat.gcd_dvd_left _ _
        have hdm : d ∣ D.m + 1 := Nat.gcd_dvd_right _ _
        have hd_odd : Odd d := hj_odd.of_dvd_nat hdj
        have hjd_odd : Odd (j / d) := by
          have heq : j = d * (j / d) := (Nat.mul_div_cancel' hdj).symm
          by_contra hnot
          have hev : Even (j / d) := Nat.not_odd_iff_even.mp hnot
          have : Even j := heq ▸ Even.mul_left hev d
          exact (Nat.not_even_iff_odd.mpr hj_odd) this
        have hmd_even : Even ((D.m + 1) / d) := by
          have heq : D.m + 1 = d * ((D.m + 1) / d) := (Nat.mul_div_cancel' hdm).symm
          by_contra hnot
          have hodd : Odd ((D.m + 1) / d) := Nat.not_even_iff_odd.mp hnot
          have : Odd (D.m + 1) := heq ▸ hd_odd.mul hodd
          exact (Nat.not_odd_iff_even.mpr hm1_even) this
        let z := circleRoot (Real.pi / d)
        have hz_ne : z + 1 ≠ 0 := by
          intro h; exact circleRoot_pi_div_ne_neg_one hd2 (eq_neg_of_add_eq_zero_left h)
        have hQz : (Q.map (Int.castRingHom ℂ)).eval z = 0 := by
          have h := congrArg (fun F : ℤ[X] => (F.map (Int.castRingHom ℂ)).eval z) hQraw
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Int.coe_castRingHom,
            Int.cast_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at h
          rw [circleRoot_pi_div_pow_even hd2 hdm hmd_even, sub_self] at h
          exact (mul_eq_zero.mp h).resolve_right hz_ne
        have hPz : (P.map (Int.castRingHom ℂ)).eval z = 0 := by
          have h := congrArg (fun F : ℤ[X] => (F.map (Int.castRingHom ℂ)).eval z) hPraw
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Int.coe_castRingHom,
            Int.cast_neg, Int.cast_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
            sub_neg_eq_add] at h
          rw [circleRoot_pi_div_pow_odd hd2 hdj hjd_odd, neg_add_cancel, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_right hz_ne
        exact D.no_common_root_C z ⟨hPz, hQz⟩
      -- Match `(P, Q) = seedPolyPair (.inl (.A D.m j')) true` with `j' = min j (m + 1 - j)`!
      let j' := min j (D.m + 1 - j)
      have hj'_adm : (GenericSeed.A D.m j').Admissible := by
        refine ⟨by omega, by omega, by omega, ?_⟩
        by_cases hle : j ≤ D.m + 1 - j
        · rw [show j' = j by omega]; exact hcop
        · rw [show j' = D.m + 1 - j by omega]
          have h1 : Nat.gcd (D.m + 1 - j) (D.m + 1) = Nat.gcd j (D.m + 1) := by
            have hL : Nat.gcd (D.m + 1 - j) ((D.m + 1 - j) + j) = Nat.gcd (D.m + 1 - j) j :=
              Nat.gcd_self_add_right _ _
            have hR : Nat.gcd j (j + (D.m + 1 - j)) = Nat.gcd j (D.m + 1 - j) :=
              Nat.gcd_self_add_right _ _
            rw [show (D.m + 1 - j) + j = D.m + 1 by omega] at hL
            rw [show j + (D.m + 1 - j) = D.m + 1 by omega] at hR
            rw [hL, Nat.gcd_comm, ← hR]
          exact h1.trans hcop
      have hj'_odd : Odd j' := by
        by_cases hle : j ≤ D.m + 1 - j
        · rw [show j' = j by omega]; exact hj_odd
        · rw [show j' = D.m + 1 - j by omega]; exact hk_odd
      have hk'_odd : Odd (D.m + 1 - j') := by
        by_cases hle : j ≤ D.m + 1 - j
        · rw [show D.m + 1 - j' = D.m + 1 - j by omega]; exact hk_odd
        · rw [show D.m + 1 - j' = j by omega]; exact hj_odd
      have hPQ_symm : (X ^ j' + 1 : ℤ[X]) * (X ^ (D.m + 1 - j') + 1) =
          (X ^ j + 1) * (X ^ (D.m + 1 - j) + 1) := by
        by_cases hle : j ≤ D.m + 1 - j
        · rw [show j' = j by omega]
        · rw [show j' = D.m + 1 - j by omega, show D.m + 1 - (D.m + 1 - j) = j by omega, mul_comm]
      refine ⟨j', true, hj'_adm, ?_⟩
      simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair,
        if_neg (Nat.not_even_iff_odd.mpr hm_odd)]
      -- Check `Ps = - (geomSum (m+1)).comp (-X)` satisfies `Ps * (X + 1) = X^(m+1) - 1`, so `Ps(1) = 0`!
      have hPs_mul : (C (-1 : ℤ) * (geomSum (D.m + 1)).comp (-X)) * (X + 1) = X ^ (D.m + 1) - 1 := by
        rw [mul_comm, ← mul_assoc, mul_comm (X + 1), mul_assoc,
          X_add_one_mul_geomSum_comp_neg_even hm1_even]
        simp
      have hPs_eval1 : (C (-1 : ℤ) * (geomSum (D.m + 1)).comp (-X)).eval 1 = 0 := by
        have h := congrArg (Polynomial.eval 1) hPs_mul
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, one_pow, sub_self] at h
        have h2 : (1 : ℤ) + 1 ≠ 0 := by decide
        rw [Polynomial.eval_mul]
        exact (mul_eq_zero.mp h).resolve_right h2
      rw [if_pos hPs_eval1]
      have hQ_eq : Q = C (-1 : ℤ) * (geomSum (D.m + 1)).comp (-X) := by
        apply mul_right_cancel₀ X_add_one_ne_zero_int
        rw [hQraw, hPs_mul]; simp
      have hP_eq : P = C (-1 : ℤ) * ((X ^ j' - 1) * geomSum (D.m + 1 - j')).comp (-X) := by
        apply mul_right_cancel₀ X_add_one_ne_zero_int
        rw [hPraw, show (X ^ j - C (-1 : ℤ)) = X ^ j + 1 by simp,
          show (X ^ (D.m + 1 - j) - C (-1 : ℤ)) = X ^ (D.m + 1 - j) + 1 by simp, ← hPQ_symm]
        rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp, geomSum_comp_neg, neg_pow, hj'_odd.neg_one_pow]
        have h1 : (C (-1 : ℤ) * (-(X ^ j') - 1) * altSum (D.m + 1 - j')) * (X + 1) =
            (X ^ j' + 1) * ((X + 1) * altSum (D.m + 1 - j')) := by
          simp only [map_neg, map_one]; ring
        have h2 : (C (-1 : ℤ) * ((-1 : ℤ[X]) * X ^ j' - 1) * altSum (D.m + 1 - j')) * (X + 1) =
            (X ^ j' + 1) * ((X + 1) * altSum (D.m + 1 - j')) := by
          simp only [map_neg, map_one]; ring
        rw [← mul_assoc, h2, X_add_one_mul_altSum hk'_odd]
      exact Prod.ext hP_eq hQ_eq
  · -- **Subcase A2**: `Q * (X - C ε) = (X^j - ε^j)(X^(m+1-j) - ε^(m+1-j))`, `P * (X - C ε) = X^(m+1) - ε^(m+1)`
    obtain ⟨hS1, hS2⟩ := hconst (fun _ => rfl) rfl
    simp only [η] at hS1 hS2
    rw [hcpQ_ext, hS1, hS2] at hQraw
    rw [hcpP_ext, hS1, hS2, ← pow_add, show j + (D.m + 1 - j) = D.m + 1 by omega] at hPraw
    rcases hε with rfl | rfl
    · -- `ε = 1`: `P = geomSum (m+1)`, `Q = (X^j - 1) * geomSum (m+1-j)`!
      have hX1 : (X - C (1 : ℤ)) = X - 1 := by simp
      rw [hX1] at hQraw hPraw
      simp only [one_pow, map_one] at hQraw hPraw
      have hP_eq : P = geomSum (D.m + 1) := by
        apply mul_right_cancel₀ X_sub_one_ne_zero_int
        rw [hPraw, mul_comm, X_sub_one_mul_geomSum]
      have hQ_eq : Q = (X ^ j - 1) * geomSum (D.m + 1 - j) := by
        apply mul_right_cancel₀ X_sub_one_ne_zero_int
        rw [hQraw, mul_assoc, mul_comm (geomSum _), X_sub_one_mul_geomSum]
      -- Force `Nat.Coprime j (m + 1)` via common root `circleRoot (2π / d)`!
      have hcop : Nat.Coprime j (D.m + 1) := by
        by_contra hnc
        let d := Nat.gcd j (D.m + 1)
        have hd2 : 2 ≤ d := by
          have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
          have hd_ne1 : d ≠ 1 := hnc
          omega
        have hdj : d ∣ j := Nat.gcd_dvd_left _ _
        have hdm : d ∣ D.m + 1 := Nat.gcd_dvd_right _ _
        let z := circleRoot (2 * Real.pi / d)
        have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr (circleRoot_two_pi_div_ne_one hd2)
        have hPz : (P.map (Int.castRingHom ℂ)).eval z = 0 := by
          have h := congrArg (fun F : ℤ[X] => (F.map (Int.castRingHom ℂ)).eval z) hPraw
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one] at h
          rw [circleRoot_two_pi_div_pow hd2 hdm, sub_self] at h
          exact (mul_eq_zero.mp h).resolve_right hz_ne
        have hQz : (Q.map (Int.castRingHom ℂ)).eval z = 0 := by
          rw [hQ_eq, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
            circleRoot_two_pi_div_pow hd2 hdj, sub_self, zero_mul]
        exact D.no_common_root_C z ⟨hPz, hQz⟩
      -- Pick `j' = min j (m + 1 - j)` (symmetric!)
      let j' := min j (D.m + 1 - j)
      have hj'_adm : (GenericSeed.A D.m j').Admissible := by
        refine ⟨by omega, by omega, by omega, ?_⟩
        by_cases hle : j ≤ D.m + 1 - j
        · rw [show j' = j by omega]; exact hcop
        · rw [show j' = D.m + 1 - j by omega]
          have h1 : Nat.gcd (D.m + 1 - j) (D.m + 1) = Nat.gcd j (D.m + 1) := by
            have hL : Nat.gcd (D.m + 1 - j) ((D.m + 1 - j) + j) = Nat.gcd (D.m + 1 - j) j :=
              Nat.gcd_self_add_right _ _
            have hR : Nat.gcd j (j + (D.m + 1 - j)) = Nat.gcd j (D.m + 1 - j) :=
              Nat.gcd_self_add_right _ _
            rw [show (D.m + 1 - j) + j = D.m + 1 by omega] at hL
            rw [show j + (D.m + 1 - j) = D.m + 1 by omega] at hR
            rw [hL, Nat.gcd_comm, ← hR]
          exact h1.trans hcop
      have hQ_eq' : Q = (X ^ j' - 1) * geomSum (D.m + 1 - j') := by
        apply mul_right_cancel₀ X_sub_one_ne_zero_int
        rw [hQraw, mul_assoc, mul_comm (geomSum _), X_sub_one_mul_geomSum]
        by_cases hle : j ≤ D.m + 1 - j
        · rw [show j' = j by omega]
        · rw [show j' = D.m + 1 - j by omega, show D.m + 1 - (D.m + 1 - j) = j by omega, mul_comm]
      exact ⟨j', false, hj'_adm, Prod.ext hP_eq hQ_eq'⟩
    · -- `ε = -1`: `Q * (X + 1) = (X^j - (-1)^j)(X^(m+1-j) - (-1)^(m+1-j))`, `P * (X + 1) = X^(m+1) - (-1)^(m+1)`
      have hX1 : (X - C (-1 : ℤ)) = X + 1 := by simp [sub_neg_eq_add]
      rw [hX1] at hQraw hPraw
      -- `Q(1) = 0` ⇒ at least one of `j, m+1-j` is even; squarefreeness of `Q` at `1` ⇒ NOT both even!
      have hnot_both_even : ¬ (Even j ∧ Even (D.m + 1 - j)) := by
        rintro ⟨hj_e, hk_e⟩
        rw [hj_e.neg_one_pow, hk_e.neg_one_pow, map_one] at hQraw
        have hdvd2 : (X - 1 : ℤ[X]) ^ 2 ∣ Q * (X + 1) := by
          rw [hQraw, ← X_sub_one_mul_geomSum j, ← X_sub_one_mul_geomSum (D.m + 1 - j)]
          refine ⟨geomSum j * geomSum (D.m + 1 - j), by ring⟩
        have hdvdQ : (X - 1 : ℤ[X]) ^ 2 ∣ Q := by
          obtain ⟨R, hR⟩ := hdvd2
          -- Since `X - 1` and `X + 1` evaluate to `0` and `2` at `1`, compute directly via `Q(1) = 0` and `Q'(1) = 0`!
          have hderiv := congrArg Polynomial.derivative hQraw
          have hd1 := congrArg (Polynomial.eval 1) hderiv
          have hQ'1 : Q.derivative.eval 1 = 0 := by
            simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
              Polynomial.derivative_one, sub_zero, Polynomial.derivative_add, Polynomial.derivative_X,
              add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
              one_pow, sub_self, mul_zero, zero_mul, add_zero, D.Q_eval_one, mul_one] at hd1
            omega
          -- `(X - 1) ∣ Q` and `(X - 1) ∣ Q / (X - 1)`!
          obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr D.Q_eval_one
          have hQ1_at1 : Q1.eval 1 = 0 := by
            have hd := congrArg (fun F => F.derivative.eval 1) hQ1
            simp [hQ'1] at hd; exact hd.symm
          obtain ⟨Q2, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1_at1
          simp only [map_one] at hQ1 hQ2
          exact ⟨Q2, by rw [hQ1, hQ2]; ring⟩
        exact not_X_sub_one_sq_dvd_Q D hdvdQ
      have hone_even : Even j ∨ Even (D.m + 1 - j) := by
        by_contra hnot; push_neg at hnot
        have h1 : Odd j := Nat.not_even_iff_odd.mp hnot.1
        have h2 : Odd (D.m + 1 - j) := Nat.not_even_iff_odd.mp hnot.2
        have hev := congrArg (Polynomial.eval 1) hQraw
        simp [D.Q_eval_one, h1.neg_one_pow, h2.neg_one_pow] at hev
      -- WLOG let `je` be the even part and `ko` be the odd part (`je + ko = m + 1`, so `m` is EVEN!)
      have hm_even : Even D.m := by
        rcases hone_even with hje | hke
        · have hko : Odd (D.m + 1 - j) := Nat.not_even_iff_odd.mp (fun hk => hnot_both_even ⟨hje, hk⟩)
          obtain ⟨a, ha⟩ := hje; obtain ⟨b, hb⟩ := hko; exact ⟨a + b, by omega⟩
        · have hjo : Odd j := Nat.not_even_iff_odd.mp (fun hj => hnot_both_even ⟨hj, hke⟩)
          obtain ⟨a, ha⟩ := hjo; obtain ⟨b, hb⟩ := hke; exact ⟨a + b, by omega⟩
      have hm1_odd : Odd (D.m + 1) := hm_even.add_one
      rw [hm1_odd.neg_one_pow] at hPraw
      -- Let `je` = even piece, `ko` = odd piece
      let je := if Even j then j else D.m + 1 - j
      let ko := if Even j then D.m + 1 - j else j
      have hje_even : Even je := by
        dsimp [je]; split_ifs with h
        · exact h
        · exact hone_even.resolve_left h
      have hko_odd : Odd ko := by
        dsimp [ko]; split_ifs with h
        · exact Nat.not_even_iff_odd.mp (fun hk => hnot_both_even ⟨h, hk⟩)
        · exact Nat.not_even_iff_odd.mp h
      have hjeko_sum : je + ko = D.m + 1 := by dsimp [je, ko]; split_ifs <;> omega
      have hQ_jeko : Q * (X + 1) = (X ^ je - 1) * (X ^ ko + 1) := by
        rw [hQraw]
        by_cases hj_e : Even j
        · have hko' : Odd (D.m + 1 - j) := Nat.not_even_iff_odd.mp (fun hk => hnot_both_even ⟨hj_e, hk⟩)
          simp only [je, ko, if_pos hj_e, hj_e.neg_one_pow, hko'.neg_one_pow, map_one, map_neg,
            sub_neg_eq_add]
        · have hke' : Even (D.m + 1 - j) := hone_even.resolve_left hj_e
          have hjo' : Odd j := Nat.not_even_iff_odd.mp hj_e
          simp only [je, ko, if_neg hj_e, hke'.neg_one_pow, hjo'.neg_one_pow, map_one, map_neg,
            sub_neg_eq_add, mul_comm]
      -- Force `Nat.Coprime je (m + 1)` via common root `circleRoot (π / d)`!
      have hcop_je : Nat.Coprime je (D.m + 1) := by
        by_contra hnc
        let d := Nat.gcd je (D.m + 1)
        have hd2 : 2 ≤ d := by
          have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
          have hd_ne1 : d ≠ 1 := hnc
          omega
        have hd_je : d ∣ je := Nat.gcd_dvd_left _ _
        have hd_m : d ∣ D.m + 1 := Nat.gcd_dvd_right _ _
        have hd_odd : Odd d := hm1_odd.of_dvd_nat hd_m
        have hmd_odd : Odd ((D.m + 1) / d) := by
          have heq : D.m + 1 = d * ((D.m + 1) / d) := (Nat.mul_div_cancel' hd_m).symm
          by_contra hnot
          have hev := Nat.not_odd_iff_even.mp hnot
          exact (Nat.not_even_iff_odd.mpr hm1_odd) (heq ▸ Even.mul_left hev d)
        have hjd_even : Even (je / d) := by
          have heq : je = d * (je / d) := (Nat.mul_div_cancel' hd_je).symm
          by_contra hnot
          have hodd := Nat.not_even_iff_odd.mp hnot
          exact (Nat.not_odd_iff_even.mpr hje_even) (heq ▸ hd_odd.mul hodd)
        let z := circleRoot (Real.pi / d)
        have hz_ne : z + 1 ≠ 0 := by
          intro h; exact circleRoot_pi_div_ne_neg_one hd2 (eq_neg_of_add_eq_zero_left h)
        have hPz : (P.map (Int.castRingHom ℂ)).eval z = 0 := by
          have h := congrArg (fun F : ℤ[X] => (F.map (Int.castRingHom ℂ)).eval z) hPraw
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Int.coe_castRingHom,
            Int.cast_neg, Int.cast_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
            sub_neg_eq_add] at h
          rw [circleRoot_pi_div_pow_odd hd2 hd_m hmd_odd, neg_add_cancel] at h
          exact (mul_eq_zero.mp h).resolve_right hz_ne
        have hQz : (Q.map (Int.castRingHom ℂ)).eval z = 0 := by
          have h := congrArg (fun F : ℤ[X] => (F.map (Int.castRingHom ℂ)).eval z) hQ_jeko
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
          rw [circleRoot_pi_div_pow_even hd2 hd_je hjd_even, sub_self, zero_mul] at h
          exact (mul_eq_zero.mp h).resolve_right hz_ne
        exact D.no_common_root_C z ⟨hPz, hQz⟩
      -- Pick `j' = min je ko` and match `seedPolyPair (.inl (.A D.m j')) true`!
      let j' := min je ko
      have hj'_adm : (GenericSeed.A D.m j').Admissible := by
        refine ⟨by omega, by dsimp [j', je, ko]; split_ifs <;> omega, by omega, ?_⟩
        by_cases hle : je ≤ ko
        · rw [show j' = je by omega]; exact hcop_je
        · rw [show j' = ko by omega]
          have h1 : Nat.gcd ko (D.m + 1) = Nat.gcd je (D.m + 1) := by
            have hL : Nat.gcd ko (ko + je) = Nat.gcd ko je := Nat.gcd_self_add_right _ _
            have hR : Nat.gcd je (je + ko) = Nat.gcd je ko := Nat.gcd_self_add_right _ _
            rw [show ko + je = D.m + 1 by omega] at hL
            rw [hjeko_sum] at hR
            rw [hL, Nat.gcd_comm, ← hR]
          exact h1.trans hcop_je
      refine ⟨j', true, hj'_adm, ?_⟩
      simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair,
        if_pos hm_even, map_one, one_mul]
      have hPs_eval1 : ((geomSum (D.m + 1)).comp (-X)).eval 1 ≠ 0 := by
        rw [geomSum_comp_neg]
        have h := congrArg (Polynomial.eval 1) (X_add_one_mul_altSum hm1_odd)
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_pow, one_pow] at h
        omega
      rw [if_neg hPs_eval1]
      have hP_eq : P = (geomSum (D.m + 1)).comp (-X) := by
        apply mul_right_cancel₀ X_add_one_ne_zero_int
        rw [hPraw, geomSum_comp_neg, mul_comm, X_add_one_mul_altSum hm1_odd]
        simp [sub_neg_eq_add]
      have hQ_eq : Q = ((X ^ j' - 1) * geomSum (D.m + 1 - j')).comp (-X) := by
        apply mul_right_cancel₀ X_add_one_ne_zero_int
        rw [hQ_jeko, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.one_comp]
        by_cases hle : je ≤ ko
        · rw [show j' = je by omega, show D.m + 1 - je = ko by omega, hje_even.neg_pow,
            geomSum_comp_neg, mul_assoc, mul_comm (altSum ko), X_add_one_mul_altSum hko_odd]
        · rw [show j' = ko by omega, show D.m + 1 - ko = je by omega, neg_pow, hko_odd.neg_one_pow,
            mul_assoc, mul_comm ((geomSum je).comp (-X)),
            X_add_one_mul_geomSum_comp_neg_even hje_even]
          ring
      exact Prod.ext hP_eq hQ_eq

/-- **`D_m` (`m ≥ 9`) case**: if `(ℤ^m, gramMatrix)` is isometric to `DM_lat m`, then `(P, Q)`
equals `seedPolyPair (.inl (.D m j)) negSign` for an admissible generic seed `D(m, j)`. -/
theorem mcKeeSmyth_Dm_ge_9 {P Q : ℤ[X]} (D : InterlacingData P Q)
    (hprim : PrimitiveInterlacingPair P Q) (hm9 : 9 ≤ D.m)
    (Φ : (Fin D.m → ℤ) ≃ₗ[ℤ] DM_lat D.m)
    (hΦ : ∀ u v : Fin D.m → ℤ, stdDot (Φ u).val (Φ v).val = BZ D.gramMatrix u v) :
    ∃ (j : ℕ) (negSign : Bool),
      (GenericSeed.D D.m j).Admissible ∧ (P, Q) = seedPolyPair (.inl (.D D.m j)) negSign := by
  let f : DM_lat D.m →ₗ[ℤ] DM_lat D.m :=
    Φ.toLinearMap.comp (D.companionB.mulVecLin.comp Φ.symm.toLinearMap)
  have hf_iso : ∀ x y : DM_lat D.m, stdDot (f x).val (f y).val = stdDot x.val y.val := by
    intro x y
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
    rw [hΦ, D.companionB_isometry, ← hΦ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨η, hη, σ, hσ⟩ := aut_Dm_classification (by omega) f hf_iso
  let e0 : Fin D.m → ℤ := Pi.single ⟨0, by omega⟩ 1
  have hr0_norm : stdDot (Φ e0).val (Φ e0).val = 2 := by
    rw [hΦ, BZ_single_single, D.gramMatrix_diag]
  obtain ⟨a, b, hab, sa, sb, hsa, hsb, hr0⟩ := norm_two_vec hr0_norm
  -- Check orbit covering: `orb_σ(a) ∪ orb_σ(b) = Fin m`
  have hcover : ∀ t : Fin D.m, (∃ k : ℕ, (σ ^ k) a = t) ∨ (∃ k : ℕ, (σ ^ k) b = t) := by
    intro t
    by_contra hnot; push_neg at hnot
    have hpow_zero : ∀ k : ℕ, ∀ x : DM_lat D.m,
        (∀ r : ℕ, x.val ((σ⁻¹ ^ r) t) = 0) → ((f ^ k) x).val t = 0 := by
      intro k
      induction k with
      | zero => intro x hx; simpa using hx 0
      | succ k ih =>
        intro x hx
        have hstep : ((f ^ (k + 1)) x).val t = ((f ^ k) (f x)).val t := by
          rw [pow_succ, Module.End.mul_apply]
        rw [hstep]
        apply ih (f x)
        intro r
        rw [hσ x ((σ⁻¹ ^ r) t)]
        have hsymm : σ.symm ((σ⁻¹ ^ r) t) = (σ⁻¹ ^ (r + 1)) t := by
          rw [pow_succ', Equiv.Perm.mul_apply]; rfl
        rw [hsymm, hx (r + 1), mul_zero]
    have hx0 : ∀ r : ℕ, (Φ e0).val ((σ⁻¹ ^ r) t) = 0 := by
      intro r
      rw [hr0]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have hna : (σ⁻¹ ^ r) t ≠ a := fun h => hnot.1 r (by
        have := congrArg (σ ^ r) h
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at this
        exact this.symm)
      have hnb : (σ⁻¹ ^ r) t ≠ b := fun h => hnot.2 r (by
        have := congrArg (σ ^ r) h
        rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at this
        exact this.symm)
      rw [if_neg hna, if_neg hnb, mul_zero, mul_zero, add_zero]
    have hbasis_pow : ∀ i : Fin D.m, (D.companionB ^ i.val) *ᵥ e0 = Pi.single i 1 := by
      intro i
      obtain ⟨n, hn⟩ := i
      induction n with
      | zero => rw [pow_zero, Matrix.one_mulVec]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), D.companionB_mulVec_single, dif_pos hn]
    have hf_pow : ∀ k : ℕ, (f ^ k) (Φ e0) = Φ ((D.companionB ^ k) *ᵥ e0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
        simp [f]
    -- Contradiction with `2 • Pi.single t 1 ∈ DM_lat m`!
    let w : DM_lat D.m := ⟨fun k => if k = t then 2 else 0, by
      change Even (∑ k : Fin D.m, if k = t then (2 : ℤ) else 0)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact ⟨1, by ring⟩⟩
    have hw_zero : w.val t = 0 := by
      have hu : Φ.symm w = ∑ i : Fin D.m, (Φ.symm w i) • Pi.single i 1 := by
        ext j; simp [Pi.single_apply]
      have happ := congrArg (fun u => (Φ u).val t) hu
      dsimp only at happ
      rw [LinearEquiv.apply_symm_apply, map_sum, Submodule.coe_sum, Finset.sum_apply] at happ
      rw [happ]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ← hbasis_pow i, ← hf_pow i.val,
        hpow_zero i.val (Φ e0) hx0, mul_zero]
    have hw_two : w.val t = 2 := by simp [w]
    omega
  -- Express `M_f = signedPermMat σ η` and `T = signedSwap a b (-sa * sb)`
  let s : ℤ := -(sa * sb)
  have hs : s = 1 ∨ s = -1 := by rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;> simp [s]
  let M_f : Matrix (Fin D.m) (Fin D.m) ℤ := signedPermMat σ η
  let T : Matrix (Fin D.m) (Fin D.m) ℤ := Matrix.of fun i j =>
    if i = a then (if j = b then s else 0)
    else if i = b then (if j = a then s else 0)
    else if i = j then 1 else 0
  have hMf_res : ∀ v : Fin D.m → ℤ, M_f *ᵥ (Φ v).val = (Φ (D.companionB *ᵥ v)).val := by
    intro v; ext t
    rw [signedPermMat_mulVec]
    have hfv : (f (Φ v)).val t = η (σ.symm t) * (Φ v).val (σ.symm t) := hσ (Φ v) t
    have hfv2 : f (Φ v) = Φ (D.companionB *ᵥ v) := by simp [f]
    rw [← hfv2, hfv]
  have hT_res : ∀ v : Fin D.m → ℤ, T *ᵥ (Φ v).val = (Φ (D.reflE0 *ᵥ v)).val := by
    intro v
    rw [D.reflE0_mulVec, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul]
    have hdot : BZ D.gramMatrix e0 v = sa * (Φ v).val a + sb * (Φ v).val b := by
      rw [← hΦ, hr0, stdDot_add_left, stdDot_smul_left, stdDot_smul_left,
        stdDot_single_left, stdDot_single_left]; ring
    dsimp only [e0] at hdot hr0
    have hsa2 : sa * sa = 1 := by rcases hsa with rfl | rfl <;> norm_num
    have hsb2 : sb * sb = 1 := by rcases hsb with rfl | rfl <;> norm_num
    ext t
    simp only [Matrix.mulVec, dotProduct, T, Matrix.of_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hdot, hr0, Pi.single_apply]
    by_cases hta : t = a
    · subst t
      rw [Finset.sum_eq_single b]
      · simp only [hab, ite_true, ite_false, mul_one, mul_zero, add_zero, s]
        linear_combination (Φ v).val a * hsa2
      · intro k _ hkb; simp [hkb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases htb : t = b
      · subst t
        rw [Finset.sum_eq_single a]
        · simp only [hab.symm, ite_true, ite_false, mul_one, mul_zero, zero_add, s]
          linear_combination (Φ v).val b * hsb2
        · intro k _ hka; simp [hta, hka]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single t]
        · simp [hta, htb]
        · intro k _ hkt; simp [hta, htb, hkt.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
  have hMT_res : ∀ v : Fin D.m → ℤ, (M_f * T) *ᵥ (Φ v).val = (Φ ((D.companionB * D.reflE0) *ᵥ v)).val := by
    intro v
    rw [← Matrix.mulVec_mulVec, hT_res, hMf_res, Matrix.mulVec_mulVec]
  have hcpQ : M_f.charpoly = Q := by
    rw [charpoly_ext_Dm Φ D.companionB M_f hMf_res, D.companionB_charpoly]
  have hcpP : (M_f * T).charpoly = P := by
    rw [charpoly_ext_Dm Φ (D.companionB * D.reflE0) (M_f * T) hMT_res,
      D.companionB_mul_reflE0_charpoly]
  have hcases := signedPerm_two_orbit_charpolys (by omega : 2 ≤ D.m) σ η hη a b hab s hs hcover
  dsimp only at hcases
  rcases hcases with ⟨j, hj1, hjlt, S₁, S₂, hS1, hS2, _, hQraw, hPraw⟩ |
                     ⟨j, hj1, hjlt, S₁, S₂, hS1, hS2, _, hQraw, hPraw⟩
  · -- **Subcase D1**: `Q = X^m - C (S₁ * S₂)`, `P = (X^j - C S₁)(X^(m-j) - C S₂)`
    rw [hcpQ] at hQraw; rw [hcpP] at hPraw
    have hSprod : S₁ * S₂ = 1 := by
      have h := congrArg (Polynomial.eval 1) hQraw
      simp [D.Q_eval_one] at h; omega
    have hS1_neg : S₁ = -1 := by
      rcases hS1 with rfl | rfl
      · exfalso
        have h := congrArg (Polynomial.eval 1) hPraw
        simp at h; exact D.P_eval_one_ne_zero h
      · rfl
    have hS2_neg : S₂ = -1 := by rcases hS2 with rfl | rfl <;> omega
    rw [hSprod, map_one] at hQraw
    rw [hS1_neg, hS2_neg, map_neg, map_one, sub_neg_eq_add, sub_neg_eq_add] at hPraw
    -- Force `m` odd!
    have hm_odd : Odd D.m := by
      by_contra hnot
      have hm_even : Even D.m := Nat.not_odd_iff_even.mp hnot
      by_cases hj_e : Even j
      · -- Both `j` and `m - j` are even ⇒ `P, Q` are polynomials in `X^2`, contradicting primitivity!
        have hk_e : Even (D.m - j) := by
          obtain ⟨a, ha⟩ := hm_even; obtain ⟨b, hb⟩ := hj_e; exact ⟨a - b, by omega⟩
        obtain ⟨a, ha⟩ := hm_even; obtain ⟨b, hb⟩ := hj_e; obtain ⟨c, hc⟩ := hk_e
        exact hprim.2 2 (le_refl 2)
          ⟨(X ^ b + 1) * (X ^ c + 1), X ^ a - 1,
            hPraw.trans (by simp [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, ← pow_mul, show 2 * b = j by omega, show 2 * c = D.m - j by omega]),
            hQraw.trans (by simp [Polynomial.sub_comp, Polynomial.pow_comp, ← pow_mul, show 2 * a = D.m by omega])⟩
      · -- `j` odd and `m` even ⇒ `-1` is a common root of `P` and `Q`!
        have hj_o : Odd j := Nat.not_even_iff_odd.mp hj_e
        have hPz : (P.map (Int.castRingHom ℂ)).eval (-1) = 0 := by
          rw [hPraw]; simp [hj_o.neg_one_pow]
        have hQz : (Q.map (Int.castRingHom ℂ)).eval (-1) = 0 := by
          rw [hQraw]; simp [hm_even.neg_one_pow]
        exact D.no_common_root_C (-1) ⟨hPz, hQz⟩
    -- Force `Nat.Coprime j m` via primitivity (`d = gcd(j, m) ≥ 2` gives `comp (X^d)`)!
    have hcop_jm : Nat.Coprime j D.m := by
      by_contra hnc
      let d := Nat.gcd j D.m
      have hd2 : 2 ≤ d := by
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
        have hd_ne1 : d ≠ 1 := hnc
        omega
      have hdj : d ∣ j := Nat.gcd_dvd_left _ _
      have hdm : d ∣ D.m := Nat.gcd_dvd_right _ _
      have hdk : d ∣ D.m - j := Nat.dvd_sub hdm hdj
      exact hprim.2 d hd2
        ⟨(X ^ (j / d) + 1) * (X ^ ((D.m - j) / d) + 1), X ^ (D.m / d) - 1,
          hPraw.trans (by simp [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, ← pow_mul,
              Nat.mul_div_cancel' hdj, Nat.mul_div_cancel' hdk]),
          hQraw.trans (by simp [Polynomial.sub_comp, Polynomial.pow_comp, ← pow_mul,
              Nat.mul_div_cancel' hdm])⟩
    -- Pick the ODD one among `{j, m - j}`!
    let j' := if Odd j then j else D.m - j
    have hj'_odd : Odd j' := by
      dsimp [j']; split_ifs with h
      · exact h
      · have hje := Nat.not_odd_iff_even.mp h
        obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := hje; exact ⟨a - b, by omega⟩
    have hk'_even : Even (D.m - j') := by
      obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := hj'_odd; exact ⟨a - b, by omega⟩
    have hj'_cop : Nat.Coprime j' (2 * D.m) := by
      have hcop_m : Nat.Coprime j' D.m := by
        dsimp [j']; split_ifs with h
        · exact hcop_jm
        · have h1 : Nat.gcd (D.m - j) D.m = Nat.gcd j D.m := by
            have hL : Nat.gcd (D.m - j) ((D.m - j) + j) = Nat.gcd (D.m - j) j :=
              Nat.gcd_self_add_right _ _
            have hR : Nat.gcd j (j + (D.m - j)) = Nat.gcd j (D.m - j) :=
              Nat.gcd_self_add_right _ _
            rw [show (D.m - j) + j = D.m by omega] at hL
            rw [show j + (D.m - j) = D.m by omega] at hR
            rw [hL, Nat.gcd_comm, ← hR]
          exact h1.trans hcop_jm
      have hcop_2 : Nat.Coprime j' 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        exact fun h => (Nat.not_even_iff_odd.mpr hj'_odd) (even_iff_two_dvd.mpr h)
      exact hcop_2.mul_right hcop_m
    have hj'_adm : (GenericSeed.D D.m j').Admissible :=
      ⟨by omega, by dsimp [j']; split_ifs <;> omega, by dsimp [j']; split_ifs <;> omega, hj'_cop⟩
    refine ⟨j', true, hj'_adm, ?_⟩
    simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair,
      if_neg (Nat.not_even_iff_odd.mpr hm_odd)]
    have hPs : C (-1 : ℤ) * (X ^ D.m + 1).comp (-X) = X ^ D.m - 1 := by
      rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
        neg_pow, hm_odd.neg_one_pow]
      simp only [map_neg, map_one]; ring
    have hPs1 : (C (-1 : ℤ) * (X ^ D.m + 1).comp (-X)).eval 1 = 0 := by rw [hPs]; simp
    rw [if_pos hPs1, hPs]
    have hQs : C (-1 : ℤ) * (((X ^ j' - (1 : ℤ[X])) * (X ^ (D.m - j') + 1)).comp (-X)) =
        (X ^ j' + 1) * (X ^ (D.m - j') + 1) := by
      rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, neg_pow, hj'_odd.neg_one_pow,
        hk'_even.neg_pow]
      simp only [map_neg, map_one]; ring
    rw [hQs]
    have hPsymm : (X ^ j + 1 : ℤ[X]) * (X ^ (D.m - j) + 1) = (X ^ j' + 1) * (X ^ (D.m - j') + 1) := by
      dsimp [j']; split_ifs with h
      · rfl
      · rw [show D.m - (D.m - j) = j by omega, mul_comm]
    exact Prod.ext (hPraw.trans hPsymm) hQraw
  · -- **Subcase D2**: `Q = (X^j - C S₁)(X^(m-j) - C S₂)`, `P = X^m - C (S₁ * S₂)`
    rw [hcpQ] at hQraw; rw [hcpP] at hPraw
    -- `Q(1) = 0` ⇒ `S₁ = 1 ∨ S₂ = 1`; squarefree at `1` ⇒ NOT both `1`!
    have hnot_both_one : ¬ (S₁ = 1 ∧ S₂ = 1) := by
      rintro ⟨rfl, rfl⟩
      apply not_X_sub_one_sq_dvd_Q D
      rw [hQraw, map_one, ← X_sub_one_mul_geomSum j, ← X_sub_one_mul_geomSum (D.m - j)]
      exact ⟨geomSum j * geomSum (D.m - j), by ring⟩
    have hone_one : S₁ = 1 ∨ S₂ = 1 := by
      by_contra hnot; push_neg at hnot
      have h1 : S₁ = -1 := hS1.resolve_left hnot.1
      have h2 : S₂ = -1 := hS2.resolve_left hnot.2
      have h := congrArg (Polynomial.eval 1) hQraw
      simp [D.Q_eval_one, h1, h2] at h
    -- Let `j'` be the exponent with sign `+1`, so `Q = (X^j' - 1)(X^(m-j') + 1)`, `P = X^m + 1`!
    let j' := if S₁ = 1 then j else D.m - j
    have hj'_le : j' ≤ D.m := by dsimp [j']; split_ifs <;> omega
    have hQ_eq : Q = (X ^ j' - 1) * (X ^ (D.m - j') + 1) := by
      refine hQraw.trans ?_
      by_cases h1 : S₁ = 1
      · have h2 : S₂ = -1 := hS2.resolve_left (fun h => hnot_both_one ⟨h1, h⟩)
        simp [j', h1, h2, sub_neg_eq_add]
      · have h2 : S₂ = 1 := hone_one.resolve_left h1
        have h1' : S₁ = -1 := hS1.resolve_left h1
        simp only [j', if_neg h1, show D.m - (D.m - j) = j by omega, h1', h2, map_neg, map_one,
          sub_neg_eq_add, mul_comm]
    have hP_eq : P = X ^ D.m + 1 := by
      refine hPraw.trans ?_
      have hmul : S₁ * S₂ = -1 := by
        rcases hone_one with h1 | h2
        · have h2 := hS2.resolve_left (fun h => hnot_both_one ⟨h1, h⟩); rw [h1, h2]; norm_num
        · have h1 := hS1.resolve_left (fun h => hnot_both_one ⟨h, h2⟩); rw [h1, h2]; norm_num
      rw [hmul, map_neg, map_one, sub_neg_eq_add]
    -- Force `j'` odd!
    have hj'_odd : Odd j' := by
      by_contra hnot
      have hj'_e : Even j' := Nat.not_odd_iff_even.mp hnot
      by_cases hk_e : Even (D.m - j')
      · -- Both even ⇒ `P, Q` in `X^2`!
        obtain ⟨a, ha⟩ := hj'_e; obtain ⟨b, hb⟩ := hk_e
        exact hprim.2 2 (le_refl 2)
          ⟨X ^ (a + b) + 1, (X ^ a - 1) * (X ^ b + 1),
            hP_eq.trans (by simp [Polynomial.add_comp, Polynomial.pow_comp, ← pow_mul, show 2 * (a + b) = D.m by omega]),
            hQ_eq.trans (by simp [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp,
                Polynomial.pow_comp, ← pow_mul, show 2 * a = j' by omega, show 2 * b = D.m - j' by omega])⟩
      · -- `j'` even and `m - j'` odd ⇒ `m` odd, so `-1` is a common root of `P` and `Q`!
        have hk_o : Odd (D.m - j') := Nat.not_even_iff_odd.mp hk_e
        have hm_o : Odd D.m := by
          obtain ⟨a, ha⟩ := hj'_e; obtain ⟨b, hb⟩ := hk_o
          have hle : j' < D.m := by dsimp [j']; split_ifs <;> omega
          exact ⟨a + b, by omega⟩
        have hPz : (P.map (Int.castRingHom ℂ)).eval (-1) = 0 := by
          rw [hP_eq]; simp [hm_o.neg_one_pow]
        have hQz : (Q.map (Int.castRingHom ℂ)).eval (-1) = 0 := by
          rw [hQ_eq]; simp [hj'_e.neg_one_pow]
        exact D.no_common_root_C (-1) ⟨hPz, hQz⟩
    -- Force `Nat.Coprime j' m` via primitivity!
    have hcop_jm : Nat.Coprime j' D.m := by
      by_contra hnc
      let d := Nat.gcd j' D.m
      have hd2 : 2 ≤ d := by
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
        have hd_ne1 : d ≠ 1 := hnc
        omega
      have hdj : d ∣ j' := Nat.gcd_dvd_left _ _
      have hdm : d ∣ D.m := Nat.gcd_dvd_right _ _
      have hdk : d ∣ D.m - j' := Nat.dvd_sub hdm hdj
      exact hprim.2 d hd2
        ⟨X ^ (D.m / d) + 1, (X ^ (j' / d) - 1) * (X ^ ((D.m - j') / d) + 1),
          hP_eq.trans (by simp [Polynomial.add_comp, Polynomial.pow_comp, ← pow_mul, Nat.mul_div_cancel' hdm]),
          hQ_eq.trans (by simp [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp,
              Polynomial.pow_comp, ← pow_mul, Nat.mul_div_cancel' hdj, Nat.mul_div_cancel' hdk])⟩
    have hj'_cop : Nat.Coprime j' (2 * D.m) := by
      have hcop_2 : Nat.Coprime j' 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        exact fun h => (Nat.not_even_iff_odd.mpr hj'_odd) (even_iff_two_dvd.mpr h)
      exact hcop_2.mul_right hcop_jm
    have hj'_adm : (GenericSeed.D D.m j').Admissible :=
      ⟨by omega, by dsimp [j']; split_ifs <;> omega, by dsimp [j']; split_ifs <;> omega, hj'_cop⟩
    exact ⟨j', false, hj'_adm, Prod.ext hP_eq hQ_eq⟩

/-! ### 6. Unconditional Theorem: `McKeeSmythExhaustive` -/

/-- **Unconditional Proof of McKee–Smyth `[MS13, Theorem 1.1]`**:
Every primitive interlacing cyclotomic pair `(P, Q) ∈ ℤ[X] × ℤ[X]` (oriented with `Q(1) = 0`)
equals `seedPolyPair s negSign` for an admissible generic seed `A(m, j)`, `D(m, j)` or one of
the 26 sporadic seeds `A`–`Z` under a pre-dilation sign. -/
theorem mcKeeSmythExhaustive_proved : HGM.Lorentzian.Classification.McKeeSmythExhaustive := by
  intro P Q hprim
  obtain ⟨m, hm, hPm, hQm, hPd, hQd, θ, φ, hθ0, hθφ, hφ2π, hφθ, hQfac, hPfac⟩ := hprim.1
  let D : InterlacingData P Q :=
    ⟨m, hm, hPm, hQm, hPd, hQd, θ, φ, hθ0, hθφ, hφ2π, hφθ, hQfac, hPfac⟩
  by_cases hm8 : D.m ≤ 8
  · exact mcKeeSmyth_deg_le_8 D hprim hm8
  · have hm9 : 9 ≤ D.m := by omega
    have hconn := D.root_connected_of_primitive hprim
    rcases witt_rank_ge_9 hm9 D.gramMatrix D.gramMatrix_transpose D.gramMatrix_posDef
        D.gramMatrix_diag hconn with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ⟩
    · obtain ⟨j, neg, hadm, heq⟩ := mcKeeSmyth_Am_ge_9 D hm9 Φ hΦ
      exact ⟨.inl (.A D.m j), neg, hadm, heq⟩
    · obtain ⟨j, neg, hadm, heq⟩ := mcKeeSmyth_Dm_ge_9 D hprim hm9 Φ hΦ
      exact ⟨.inl (.D D.m j), neg, hadm, heq⟩

end HGM.Lorentzian.McKeeSmyth
