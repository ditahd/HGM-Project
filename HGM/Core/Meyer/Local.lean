import HGM.Core.Meyer.OddLocal
import HGM.Core.Meyer.TwoAdicDiagonal
import Mathlib.Data.Real.Sqrt

/-!
# Completion inputs for the rational five-variable isotropy problem

Opposite real signs give an explicit two-coordinate square-root witness.
Every five-variable diagonal form over each p-adic field has a nonzero zero,
including the degenerate case of a zero coefficient. Consequently an
indefinite rational five-variable diagonal form has nonzero zeros over the
real field and every p-adic field.

No rational local-to-global implication is assumed or proved in this file.
-/

namespace HGM.Core.MeyerLocal

open scoped BigOperators

/-- A zero diagonal coefficient supplies an isotropic coordinate vector over
any field. This handles degenerate coefficient families without a rank
hypothesis or any local arithmetic theorem. -/
theorem diagonal_isotropic_of_zero_coefficient
    {K ι : Type*} [Field K] [Fintype ι]
    (a : ι → K) (i : ι) (hi : a i = 0) :
    ∃ x : ι → K, x ≠ 0 ∧ ∑ j, a j * x j ^ 2 = 0 := by
  classical
  let x : ι → K := fun j => if j = i then 1 else 0
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hone : (1 : K) = 0 := by simpa [x] using congrFun hx i
    exact one_ne_zero hone
  · rw [Finset.sum_eq_single i]
    · simp [x, hi]
    · intro j hj hji
      simp [x, hji]
    · simp

/-- A real diagonal form whose coefficients have both signs has a nonzero
isotropic vector. Only one positive and one negative coordinate are used. -/
theorem real_diagonal_isotropic_of_signs {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (hpos : ∃ i, 0 < a i) (hneg : ∃ j, a j < 0) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ ∑ l, a l * x l ^ 2 = 0 := by
  classical
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hij : i ≠ j := by
    intro h
    subst j
    linarith
  let x : ι → ℝ := fun l =>
    if l = i then Real.sqrt (-a j) else if l = j then Real.sqrt (a i) else 0
  have hsq_i : Real.sqrt (-a j) ^ 2 = -a j := Real.sq_sqrt (neg_nonneg.mpr hj.le)
  have hsq_j : Real.sqrt (a i) ^ 2 = a i := Real.sq_sqrt hi.le
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hzero : Real.sqrt (a i) = 0 := by
      simpa [x, hij.symm] using congrFun hx j
    exact (Real.sqrt_ne_zero'.mpr hi) hzero
  · calc
      (∑ l, a l * x l ^ 2) = ∑ l ∈ ({i, j} : Finset ι), a l * x l ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l hl hnot
        have hli : l ≠ i := by intro h; apply hnot; simp [h]
        have hlj : l ≠ j := by intro h; apply hnot; simp [h]
        simp [x, hli, hlj]
      _ = a i * Real.sqrt (-a j) ^ 2 + a j * Real.sqrt (a i) ^ 2 := by
        simp [x, hij, hij.symm]
      _ = 0 := by rw [hsq_i, hsq_j]; ring

/-- Every diagonal form in five variables over every p-adic field has a
nonzero zero. The zero-coefficient branch and both prime cases are proved. -/
theorem padic_diagonal_five_isotropic {p : ℕ} [Fact p.Prime]
    (a : Fin 5 → ℚ_[p]) :
    ∃ x : Fin 5 → ℚ_[p], x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  classical
  by_cases hzero : ∃ i, a i = 0
  · obtain ⟨i, hi⟩ := hzero
    exact diagonal_isotropic_of_zero_coefficient a i hi
  · have ha : ∀ i, a i ≠ 0 := fun i hi => hzero ⟨i, hi⟩
    by_cases hp : p = 2
    · subst p
      exact HGM.Core.MeyerTwoAdic.diagonal_five_isotropic a ha
    · exact HGM.Core.MeyerOddLocal.diagonal_five_isotropic hp a ha

/-- All completion inputs for an indefinite rational five-variable diagonal
form, with no rational isotropy conclusion. The second factor ranges over
all primes through the standard `Fact p.Prime` instance interface. -/
theorem rational_diagonal_five_locally_isotropic
    (a : Fin 5 → ℚ) (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) :
    (∃ x : Fin 5 → ℝ, x ≠ 0 ∧ ∑ i, (a i : ℝ) * x i ^ 2 = 0) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        ∃ x : Fin 5 → ℚ_[p], x ≠ 0 ∧ ∑ i, (a i : ℚ_[p]) * x i ^ 2 = 0) := by
  constructor
  · have hposR : ∃ i, 0 < (a i : ℝ) := by
      obtain ⟨i, hi⟩ := hpos
      exact ⟨i, by exact_mod_cast hi⟩
    have hnegR : ∃ i, (a i : ℝ) < 0 := by
      obtain ⟨i, hi⟩ := hneg
      exact ⟨i, by exact_mod_cast hi⟩
    exact real_diagonal_isotropic_of_signs (fun i => (a i : ℝ)) hposR hnegR
  · intro p hp
    exact padic_diagonal_five_isotropic (fun i => (a i : ℚ_[p]))

end HGM.Core.MeyerLocal
