import HGM.Core.Signature.Inertia
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring

/-! # Intrinsic inertia of Hermitian matrices

Matrix forms use the usual conjugate-linear first argument.  The spectral
basis supplies their actual diagonal expansion; nonsingularity then makes
positive and negative indices partition the full dimension.
-/

noncomputable section
namespace HGM.SignatureMatrixInertia

open Matrix LinearMap Module
open SignatureInertia

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Nonzero diagonal weights partition the dimension into intrinsic positive
and negative inertia indices. -/
theorem inertia_sum_of_diagonal (B : ComplexForm V) (e : Basis ι ℂ V) (w : ι → ℝ)
    (hd : ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i))
    (hw : ∀ i, w i ≠ 0) :
    positiveIndex B + negativeIndex B = finrank ℂ V := by
  classical
  rw [positiveIndex_eq_card B e w hd, negativeIndex_eq_card B e w hd,
    Module.finrank_eq_card_basis e]
  have hi (i : ι) : w i < 0 ↔ ¬ 0 < w i := by
    constructor
    · exact fun h => not_lt_of_ge h.le
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) (hw i)
  simp_rw [hi]
  rw [Fintype.card_subtype_compl]
  rw [Nat.add_comm, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

/-- The sesquilinear form represented by a complex matrix. -/
def matrixForm (M : Matrix ι ι ℂ) : ComplexForm (ι → ℂ) :=
  M.toLinearMap₂'Aux (starRingEnd ℂ) (RingHom.id ℂ)

omit [DecidableEq ι] in
/-- Matrix expression for the form. -/
theorem matrixForm_eq_dotProduct (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    matrixForm M x y = star x ⬝ᵥ M *ᵥ y := by
  classical
  rw [← Matrix.toLinearMap₂'_apply']
  rw [Matrix.toLinearMap₂'_apply, matrixForm, Matrix.toLinearMap₂'Aux,
    LinearMap.mk₂'ₛₗ_apply]
  simp only [starRingEnd_apply, RingHom.id_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.star_apply]
  ring

/-- Hermitian matrices represent Hermitian forms. -/
theorem matrixForm_isSymm (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    (matrixForm M).IsSymm := by
  apply (LinearMap.isSymm_iff_basis (Pi.basisFun ℂ ι)).mpr
  intro i j
  simp only [matrixForm, Pi.basisFun_apply, Matrix.toLinearMap₂'Aux_single]
  exact congrArg (fun N : Matrix ι ι ℂ => N j i) hM

omit [DecidableEq ι] in
/-- Change of coordinates acts by conjugate congruence. -/
theorem matrixForm_congruence (M P : Matrix ι ι ℂ) (x y : ι → ℂ) :
    matrixForm M (P *ᵥ x) (P *ᵥ y) = matrixForm (P.conjTranspose * M * P) x y := by
  rw [matrixForm_eq_dotProduct, matrixForm_eq_dotProduct, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

/-- A real diagonal matrix gives the standard weighted norm-square formula. -/
theorem matrixForm_diagonal (w : ι → ℝ) (x : ι → ℂ) :
    matrixForm (Matrix.diagonal fun i => (w i : ℂ)) x x =
      ∑ i, (w i : ℂ) * (star (x i) * x i) := by
  rw [matrixForm_eq_dotProduct]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply]
  ring

/-- An invertible matrix diagonalizing a form computes its intrinsic inertia. -/
theorem inertia_of_congruence (M P : Matrix ι ι ℂ) (w : ι → ℝ)
    (hP : IsUnit P.det)
    (hdiag : P.conjTranspose * M * P = Matrix.diagonal fun i => (w i : ℂ)) :
    positiveIndex (matrixForm M) = Fintype.card {i // 0 < w i} ∧
    negativeIndex (matrixForm M) = Fintype.card {i // w i < 0} := by
  let E := P.toLinearEquiv' (Matrix.invertibleOfIsUnitDet P hP)
  let e : Basis ι ℂ (ι → ℂ) := Basis.ofEquivFun E.symm
  have hE (x : ι → ℂ) : E x = P *ᵥ x := by
    change (P.toLinearEquiv' _).toLinearMap x = _
    rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply]
  have hd (x : ι → ℂ) : matrixForm M x x =
      ∑ i, (w i : ℂ) * (star (e.repr x i) * e.repr x i) := by
    have h := matrixForm_congruence M P (E.symm x) (E.symm x)
    simp only [← hE, E.apply_symm_apply, hdiag, matrixForm_diagonal] at h
    simpa only [e, Basis.ofEquivFun_repr_apply] using h
  have hr := real_diagonal_of_complex (matrixForm M) e w hd
  exact ⟨positiveIndex_eq_card _ e w hr, negativeIndex_eq_card _ e w hr⟩

/-- The actual spectral eigenvalues compute the positive and negative indices
of a Hermitian matrix form. -/
theorem inertia_eq_eigenvalue_counts (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    positiveIndex (matrixForm M) = Fintype.card {i // 0 < hM.eigenvalues i} ∧
    negativeIndex (matrixForm M) = Fintype.card {i // hM.eigenvalues i < 0} := by
  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hd : U.conjTranspose * M * U =
      Matrix.diagonal fun i => (hM.eigenvalues i : ℂ) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Function.comp_apply]
      using hM.conjStarAlgAut_star_eigenvectorUnitary
  exact inertia_of_congruence M U hM.eigenvalues
    ((Matrix.isUnit_iff_isUnit_det U).mp hU) hd

/-- For a nonsingular Hermitian matrix, positive and negative indices add up
to the full complex dimension. -/
theorem inertia_sum_of_isHermitian (M : Matrix ι ι ℂ) (hM : M.IsHermitian)
    (hdet : M.det ≠ 0) :
    positiveIndex (matrixForm M) + negativeIndex (matrixForm M) = Fintype.card ι := by
  classical
  obtain ⟨hp, hn⟩ := inertia_eq_eigenvalue_counts M hM
  rw [hp, hn]
  have hw (i : ι) : hM.eigenvalues i ≠ 0 := by
    intro hi
    apply hdet
    rw [hM.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hi (i : ι) : hM.eigenvalues i < 0 ↔ ¬ 0 < hM.eigenvalues i := by
    constructor
    · exact fun h => not_lt_of_ge h.le
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) (hw i)
  simp_rw [hi]
  rw [Fintype.card_subtype_compl]
  rw [Nat.add_comm, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

end HGM.SignatureMatrixInertia
