import HGM.Core.Companion.LeveltClassification
import HGM.Core.Companion.LeveltReducibility

/-! # The algebraic background Levelt theorem

This is the arbitrary-complex-polynomial assertion `thm:bg-levelt` in the new
paper.  The degree is positive, as required by the rank-one condition.  The
standard companion convention is the lower shift with negative polynomial
coefficients in the last column.
-/

noncomputable section

namespace HGM.LeveltTheorem

open Polynomial Module

/-- Actual companion pairs exist for arbitrary monic coprime complex
polynomials of the same positive degree and nonzero constant terms. -/
theorem levelt_companion_existence {n : ℕ} (f g : ℂ[X])
    (hf : f.Monic) (hg : g.Monic)
    (hfd : f.natDegree = n + 1) (hgd : g.natDegree = n + 1)
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0)
    (hroot : ∀ z : ℂ, ¬ (f.IsRoot z ∧ g.IsRoot z)) :
    ∃ A B : Coordinates ℂ n ≃ₗ[ℂ] Coordinates ℂ n,
      A.toLinearMap.charpoly = f ∧ B.toLinearMap.charpoly = g ∧
      finrank ℂ (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1 ∧
      A.toLinearMap = companion (coefficients f n) ∧
      B.toLinearMap = companion (coefficients g n) := by
  have hcop := isCoprime_of_no_common_root hroot
  have hfg : f ≠ g := by
    intro h
    have hunit : IsUnit f := isCoprime_self.mp (by simpa only [← h] using hcop)
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  let A := companionEquiv (coefficients f n) hf0
  let B := companionEquiv (coefficients g n) hg0
  refine ⟨A, B, ?_, ?_, ?_, rfl, rfl⟩
  · exact companion_charpoly f hf hfd
  · exact companion_charpoly g hg hgd
  · exact companion_relative_finrank (coefficients f n) (coefficients g n) hf0
      (coefficients_ne_of_polynomial_ne f g hf hg hfd hgd hfg)

/-- Every complex hypergeometric pair with disjoint characteristic roots is
simultaneously conjugate to the two standard companion maps. -/
theorem levelt_simultaneous_companion {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : V ≃ₗ[ℂ] V) {n : ℕ} (f g : ℂ[X])
    (hA : A.toLinearMap.charpoly = f) (hB : B.toLinearMap.charpoly = g)
    (hfd : f.natDegree = n + 1)
    (hrank : finrank ℂ
      (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1)
    (hroot : ∀ z : ℂ, ¬ (f.IsRoot z ∧ g.IsRoot z)) :
    ∃ σ : V ≃ₗ[ℂ] Coordinates ℂ n,
      σ.conj A.toLinearMap = companion (coefficients f n) ∧
      σ.conj B.toLinearMap = companion (coefficients g n) := by
  have hd : finrank ℂ V = n + 1 := by
    rw [← A.toLinearMap.charpoly_natDegree, hA, hfd]
  have hcop : IsCoprime A.toLinearMap.charpoly B.toLinearMap.charpoly := by
    rw [hA, hB]
    exact isCoprime_of_no_common_root hroot
  obtain ⟨e, ℓ, _, _, hD⟩ := exists_rankOne_factorization
    (B.toLinearMap - A.toLinearMap) (rank_difference_of_rank_quotient A B hrank)
  have hBA : ∀ x, B x - A x = ℓ x • e := hD
  obtain ⟨σ, hσB, hσA⟩ := exists_simultaneous_companion_equiv
    B.toLinearMap A.toLinearMap e ℓ hBA hcop.symm hd
  exact ⟨σ, by simpa only [hA] using hσA, by simpa only [hB] using hσB⟩

/-- Uniqueness up to simultaneous conjugacy in the complex background theorem. -/
theorem levelt_pair_unique {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (A B A' B' : V ≃ₗ[ℂ] V)
    (hrank : finrank ℂ
      (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1)
    (hrank' : finrank ℂ
      (A'.symm.toLinearMap.comp B'.toLinearMap - LinearMap.id).range = 1)
    (hroot : ∀ z : ℂ,
      ¬ (A.toLinearMap.charpoly.IsRoot z ∧ B.toLinearMap.charpoly.IsRoot z))
    (hA : A.toLinearMap.charpoly = A'.toLinearMap.charpoly)
    (hB : B.toLinearMap.charpoly = B'.toLinearMap.charpoly) :
    ∃ T : V ≃ₗ[ℂ] V,
      (∀ x, T (A x) = A' (T x)) ∧ (∀ x, T (B x) = B' (T x)) := by
  exact same_charpolys_simultaneous_conjugacy
    A.toLinearMap B.toLinearMap A'.toLinearMap B'.toLinearMap
    (rank_difference_of_rank_quotient A B hrank)
    (rank_difference_of_rank_quotient A' B' hrank')
    (isCoprime_of_no_common_root hroot) hA hB

/-- `thm:bg-levelt`: existence, the actual standard companion realization,
irreducibility, and uniqueness up to simultaneous conjugacy, at arbitrary
positive degree over the complex numbers. -/
theorem background_levelt {n : ℕ} (f g : ℂ[X])
    (hf : f.Monic) (hg : g.Monic)
    (hfd : f.natDegree = n + 1) (hgd : g.natDegree = n + 1)
    (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0)
    (hroot : ∀ z : ℂ, ¬ (f.IsRoot z ∧ g.IsRoot z)) :
    ∃ A B : Coordinates ℂ n ≃ₗ[ℂ] Coordinates ℂ n,
      A.toLinearMap.charpoly = f ∧ B.toLinearMap.charpoly = g ∧
      finrank ℂ (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1 ∧
      A.toLinearMap = companion (coefficients f n) ∧
      B.toLinearMap = companion (coefficients g n) ∧
      (∀ W : Submodule ℂ (Coordinates ℂ n),
        (∀ x ∈ W, A x ∈ W) → (∀ x ∈ W, B x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ A' B' : Coordinates ℂ n ≃ₗ[ℂ] Coordinates ℂ n,
        A'.toLinearMap.charpoly = f → B'.toLinearMap.charpoly = g →
        finrank ℂ (A'.symm.toLinearMap.comp B'.toLinearMap - LinearMap.id).range = 1 →
        ∃ T : Coordinates ℂ n ≃ₗ[ℂ] Coordinates ℂ n,
          (∀ x, T (A x) = A' (T x)) ∧ (∀ x, T (B x) = B' (T x))) := by
  obtain ⟨A, B, hA, hB, hrank, hAc, hBc⟩ :=
    levelt_companion_existence f g hf hg hfd hgd hf0 hg0 hroot
  have hrootAB : ∀ z : ℂ,
      ¬ (A.toLinearMap.charpoly.IsRoot z ∧ B.toLinearMap.charpoly.IsRoot z) := by
    simpa only [hA, hB] using hroot
  refine ⟨A, B, hA, hB, hrank, hAc, hBc, ?_, ?_⟩
  · exact hypergeometric_pair_irreducible A B hrank hrootAB
  · intro A' B' hA' hB' hrank'
    exact levelt_pair_unique A B A' B' hrank hrank' hrootAB
      (hA.trans hA'.symm) (hB.trans hB'.symm)

end HGM.LeveltTheorem
