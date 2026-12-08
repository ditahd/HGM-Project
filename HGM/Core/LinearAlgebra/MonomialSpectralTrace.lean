import HGM.Core.LinearAlgebra.MonomialTraceBound
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace

/-!
# Monomial trace bounds from genuine spectral and rank-one data

This module supplies the semantic bridges for the monomial branch of the
group-primitivity argument.  Unit-circle characteristic roots imply the
diagonal norm bounds, and an actual vector–covector factorization gives the
matrix factorization in any basis.  No diagonal bound or matrix factorization
is assumed in the final linear-map theorem.

The higher-dimensional block branch is separate; this module does not claim
full group primitivity.
-/

noncomputable section

namespace HGM.MonomialTrace

open Module

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A nonzero diagonal entry of a column-sparse operator matrix is an actual
eigenvalue of the operator: the corresponding basis vector is an eigenvector. -/
theorem hasEigenvalue_diagonal_of_columnSparse
    (b : Basis ι ℂ V) (A : V →ₗ[ℂ] V)
    (hA : ColumnSparse (LinearMap.toMatrix b b A))
    (i : ι) (hii : LinearMap.toMatrix b b A i i ≠ 0) :
    Module.End.HasEigenvalue A (LinearMap.toMatrix b b A i i) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, b.ne_zero i⟩
  apply b.repr.injective
  ext j
  by_cases hji : j = i
  · subst j
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_eq_same, mul_one, LinearMap.toMatrix_apply]
  · have hzero : LinearMap.toMatrix b b A j i = 0 := by
      by_contra hjiA
      exact hji (hA i j i hjiA hii)
    simpa only [LinearMap.toMatrix_apply, map_smul, Finsupp.smul_apply,
      smul_eq_mul, b.repr_self, Finsupp.single_eq_of_ne hji, mul_zero] using hzero

/-- Unit-circle characteristic roots give the required diagonal norm bound
in any basis in which the operator is column-sparse. -/
theorem diagonal_norm_le_one_of_unit_charpoly
    (b : Basis ι ℂ V) (A : V →ₗ[ℂ] V)
    (hA : ColumnSparse (LinearMap.toMatrix b b A))
    (hunit : ∀ z : ℂ, A.charpoly.IsRoot z → ‖z‖ = 1) (i : ι) :
    ‖LinearMap.toMatrix b b A i i‖ ≤ 1 := by
  by_cases hii : LinearMap.toMatrix b b A i i = 0
  · rw [hii, norm_zero]
    exact zero_le_one
  · exact le_of_eq (hunit _
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly A _).mp
        (hasEigenvalue_diagonal_of_columnSparse b A hA i hii)))

omit [FiniteDimensional ℂ V] in
/-- An actual rank-one operator difference has the expected outer-product
matrix in any basis.  Zero factors are permitted. -/
theorem toMatrix_difference_rankOne
    (b : Basis ι ℂ V) (A B : V →ₗ[ℂ] V)
    (e : V) (φ : V →ₗ[ℂ] ℂ)
    (hfactor : ∀ x, A x - B x = φ x • e) (i j : ι) :
    LinearMap.toMatrix b b A i j - LinearMap.toMatrix b b B i j =
      b.repr e i * φ (b j) := by
  have h := congrArg (fun x : V => b.repr x i) (hfactor (b j))
  simpa only [LinearMap.toMatrix_apply, map_sub, Finsupp.sub_apply,
    map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm] using h

/-- A pair of simultaneously column-sparse operators with unit-circle spectra
and a rank-one difference has trace difference of norm at most two. -/
theorem norm_linear_trace_sub_le_two
    (b : Basis ι ℂ V) (A B : V →ₗ[ℂ] V)
    (hA : ColumnSparse (LinearMap.toMatrix b b A))
    (hB : ColumnSparse (LinearMap.toMatrix b b B))
    (hAunit : ∀ z : ℂ, A.charpoly.IsRoot z → ‖z‖ = 1)
    (hBunit : ∀ z : ℂ, B.charpoly.IsRoot z → ‖z‖ = 1)
    (e : V) (φ : V →ₗ[ℂ] ℂ)
    (hfactor : ∀ x, A x - B x = φ x • e) :
    ‖LinearMap.trace ℂ V A - LinearMap.trace ℂ V B‖ ≤ 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  exact norm_trace_sub_le_two (LinearMap.toMatrix b b A) (LinearMap.toMatrix b b B)
    (fun i => b.repr e i) (fun j => φ (b j)) hA hB
    (diagonal_norm_le_one_of_unit_charpoly b A hA hAunit)
    (diagonal_norm_le_one_of_unit_charpoly b B hB hBunit)
    (toMatrix_difference_rankOne b A B e φ hfactor)

end HGM.MonomialTrace
