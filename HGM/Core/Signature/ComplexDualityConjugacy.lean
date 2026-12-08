import HGM.Core.Signature.ComplexDuality
import HGM.Core.Companion.LeveltClassification
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!+# An invariant sesquilinear matrix from Levelt conjugacy

For a unit-circle rank-one pair, the conjugate contragredient pair has the
same characteristic polynomials.  The algebraic Levelt theorem therefore
supplies an invertible matrix representing a common invariant sesquilinear
form.  No form or signature assumption enters this construction.
-/

noncomputable section

open scoped BigOperators Matrix

namespace HGM.Core.ComplexSignatureDuality

open Matrix Polynomial Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A rank-one pair with coprime unit-circle spectra has an actual common
invariant nonsingular sesquilinear matrix, with repeated roots permitted. -/
theorem exists_invariant_matrix_of_unit_roots (A B : Matrix ι ι ℂ)
    (a b : ι → ℂ)
    (hpolyA : A.charpoly = ∏ i, (X - C (a i)))
    (hpolyB : B.charpoly = ∏ i, (X - C (b i)))
    (ha : ∀ i, star (a i) * a i = 1)
    (hb : ∀ i, star (b i) * b i = 1)
    (hrank : (B - A).rank = 1)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    ∃ T : Matrix ι ι ℂ, IsUnit T ∧ Aᴴ * T * A = T ∧ Bᴴ * T * B = T := by
  have hA := isUnit_of_unit_roots A a hpolyA ha
  have hB := isUnit_of_unit_roots B b hpolyB hb
  have hsub (C D : Matrix ι ι ℂ) :
      C.toLin' - D.toLin' = (C - D).toLin' := (map_sub Matrix.toLin' C D).symm
  have hrank₀ : finrank ℂ (B.toLin' - A.toLin').range = 1 := by
    rw [hsub]
    exact hrank
  have hrank₁ : finrank ℂ ((dual B).toLin' - (dual A).toLin').range = 1 := by
    rw [hsub]
    change (dual B - dual A).rank = 1
    rw [rank_dual_sub_dual_eq B A hB hA, hrank]
  have hcop₀ : IsCoprime A.toLin'.charpoly B.toLin'.charpoly := by
    simpa only [Matrix.charpoly_toLin'] using hcop
  have hcharA : A.toLin'.charpoly = (dual A).toLin'.charpoly := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_toLin',
      charpoly_dual_eq_of_unit_roots A a hpolyA ha]
  have hcharB : B.toLin'.charpoly = (dual B).toLin'.charpoly := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_toLin',
      charpoly_dual_eq_of_unit_roots B b hpolyB hb]
  obtain ⟨E, hEA, hEB⟩ := LeveltTheorem.same_charpolys_simultaneous_conjugacy
    A.toLin' B.toLin' (dual A).toLin' (dual B).toLin'
    hrank₀ hrank₁ hcop₀ hcharA hcharB
  let T : Matrix ι ι ℂ := E.toLinearMap.toMatrix'
  have hT : IsUnit T := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simpa only [T, LinearMap.toMatrix_eq_toMatrix'] using
      E.isUnit_det (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)
  have hTA : T * A = dual A * T := by
    apply Matrix.toLin'.injective
    simp only [T, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact hEA x
  have hTB : T * B = dual B * T := by
    apply Matrix.toLin'.injective
    simp only [T, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact hEB x
  exact ⟨T, hT, invariant_of_intertwines_dual hA hTA,
    invariant_of_intertwines_dual hB hTB⟩

/-- The angle parametrization of the signature theorem satisfies the unit
root hypotheses of the preceding construction. -/
theorem exists_invariant_matrix_of_angles (A B : Matrix ι ι ℂ)
    (α β : ι → ℝ)
    (hpolyA : A.charpoly = ∏ i, (X - C (SignaturePhases.rootExp (α i))))
    (hpolyB : B.charpoly = ∏ i, (X - C (SignaturePhases.rootExp (β i))))
    (hrank : (B - A).rank = 1)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    ∃ T : Matrix ι ι ℂ, IsUnit T ∧ Aᴴ * T * A = T ∧ Bᴴ * T * B = T :=
  exists_invariant_matrix_of_unit_roots A B _ _ hpolyA hpolyB
    (fun i => SignaturePhases.star_rootExp_mul_self (α i))
    (fun i => SignaturePhases.star_rootExp_mul_self (β i)) hrank hcop

end HGM.Core.ComplexSignatureDuality
