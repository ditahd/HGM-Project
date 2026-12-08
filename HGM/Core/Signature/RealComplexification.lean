import HGM.Core.Signature.RealInertia
import HGM.Core.Signature.Complexification
import HGM.Core.Signature.MatrixInertia

/-!
# Intrinsic real signature and actual complexification

A real symmetric matrix is diagonalized over the reals by the spectral
theorem. The same real change of coordinates diagonalizes its entrywise
complexification. The real and complex intrinsic positive and negative
indices therefore agree, with zero diagonal weights permitted.
-/

noncomputable section
set_option autoImplicit false

namespace HGM.Core.SignatureReal

open LinearMap Matrix Module
open LinearMap (BilinForm)
open HGM.SignatureComplexification HGM.SignatureInertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real coordinate changes act on bilinear forms by transpose congruence. -/
theorem realMatrixForm_congruence (M P : Matrix ι ι ℝ) (x y : ι → ℝ) :
    Matrix.toLinearMap₂' ℝ M (P *ᵥ x) (P *ᵥ y) =
      Matrix.toLinearMap₂' ℝ (P.transpose * M * P) x y := by
  have h := congrArg (fun B : BilinForm ℝ (ι → ℝ) => B x y)
    (Matrix.toLinearMap₂'_comp M P P)
  simpa only [LinearMap.compl₁₂_apply, Matrix.toLin'_apply] using h

theorem realMatrixForm_diagonal (w : ι → ℝ) (x : ι → ℝ) :
    Matrix.toLinearMap₂' ℝ (Matrix.diagonal w) x x = ∑ i, w i * (x i) ^ 2 := by
  rw [Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A genuine real congruence diagonalization computes the established
intrinsic real indices. -/
theorem real_inertia_of_congruence (M P : Matrix ι ι ℝ) (w : ι → ℝ)
    (hP : IsUnit P.det) (hdiag : P.transpose * M * P = Matrix.diagonal w) :
    HGM.realPositiveIndex (Matrix.toLinearMap₂' ℝ M) = Fintype.card {i // 0 < w i} ∧
    realNegativeIndex (Matrix.toLinearMap₂' ℝ M) = Fintype.card {i // w i < 0} := by
  let E := P.toLinearEquiv' (Matrix.invertibleOfIsUnitDet P hP)
  let e : Basis ι ℝ (ι → ℝ) := Basis.ofEquivFun E.symm
  have hE (x : ι → ℝ) : E x = P *ᵥ x := by
    change (P.toLinearEquiv' _).toLinearMap x = _
    rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply]
  have hd (x : ι → ℝ) : Matrix.toLinearMap₂' ℝ M x x =
      ∑ i, w i * (e.repr x i) ^ 2 := by
    have h := realMatrixForm_congruence M P (E.symm x) (E.symm x)
    simp only [← hE, E.apply_symm_apply, hdiag, realMatrixForm_diagonal] at h
    simpa only [e, Basis.ofEquivFun_repr_apply] using h
  exact ⟨realPositiveIndex_eq_card _ e w hd, realNegativeIndex_eq_card _ e w hd⟩

/-- A real congruence diagonalization maps to the actual complex conjugate
congruence diagonalization, with the same real weights. -/
theorem complexMatrix_diagonal_congruence (M P : Matrix ι ι ℝ) (w : ι → ℝ)
    (hdiag : P.transpose * M * P = Matrix.diagonal w) :
    (complexMatrix P).conjTranspose * complexMatrix M * complexMatrix P =
      Matrix.diagonal (fun i => (w i : ℂ)) := by
  ext i j
  have h := congrArg (fun N : Matrix ι ι ℝ => (N i j : ℂ)) hdiag
  by_cases hij : i = j <;>
    simpa [complexMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, hij] using h

theorem complex_inertia_of_real_congruence (M P : Matrix ι ι ℝ) (w : ι → ℝ)
    (hP : IsUnit P.det) (hdiag : P.transpose * M * P = Matrix.diagonal w) :
    positiveIndex (complexForm M) = Fintype.card {i // 0 < w i} ∧
    negativeIndex (complexForm M) = Fintype.card {i // w i < 0} := by
  have hPc : IsUnit (complexMatrix P).det :=
    isUnit_iff_ne_zero.mpr
      (complexMatrix_det_ne_zero P (isUnit_iff_ne_zero.mp hP))
  exact HGM.SignatureMatrixInertia.inertia_of_congruence
    (complexMatrix M) (complexMatrix P) w hPc
    (complexMatrix_diagonal_congruence M P w hdiag)

/-- Real symmetric matrices and their actual complexifications have the
same intrinsic positive and negative indices, including degenerate forms. -/
theorem complexForm_inertia (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    positiveIndex (complexForm M) = HGM.realPositiveIndex (Matrix.toLinearMap₂' ℝ M) ∧
    negativeIndex (complexForm M) = realNegativeIndex (Matrix.toLinearMap₂' ℝ M) := by
  have hH : M.IsHermitian := by
    change M.conjTranspose = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM
  let P : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hP : IsUnit P := Unitary.isUnit_coe
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hd : P.transpose * M * P = Matrix.diagonal hH.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Function.comp_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      id_eq] using hH.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨hp, hn⟩ := real_inertia_of_congruence M P hH.eigenvalues hPdet hd
  obtain ⟨hpc, hnc⟩ := complex_inertia_of_real_congruence M P hH.eigenvalues hPdet hd
  exact ⟨hpc.trans hp.symm, hnc.trans hn.symm⟩

theorem complexForm_positiveIndex (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    positiveIndex (complexForm M) = HGM.realPositiveIndex (Matrix.toLinearMap₂' ℝ M) :=
  (complexForm_inertia M hM).1

theorem complexForm_negativeIndex (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    negativeIndex (complexForm M) = HGM.realPositiveIndex (-(Matrix.toLinearMap₂' ℝ M)) :=
  (complexForm_inertia M hM).2

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The actual Gram-coordinate complexification of a real form in a chosen
real basis. Its indices will be independent of this choice. -/
def gramComplexForm (B : BilinForm ℝ V) (b : Basis ι ℝ V) : ComplexForm (ι → ℂ) :=
  complexForm (LinearMap.toMatrix₂ b b B)

theorem realPositiveIndex_gram (B : BilinForm ℝ V) (b : Basis ι ℝ V) :
    HGM.realPositiveIndex B =
      HGM.realPositiveIndex (Matrix.toLinearMap₂' ℝ (LinearMap.toMatrix₂ b b B)) := by
  apply realPositiveIndex_congr B _ b.equivFun
  intro x y
  rw [Matrix.toLinearMap₂'_apply']
  simpa only [Function.comp_def, RingHom.id_apply, Basis.equivFun_apply] using
    apply_eq_dotProduct_toMatrix₂_mulVec b b B x y

/-- The coordinate complexification of every real symmetric form has its
actual intrinsic real signature. No nondegeneracy assumption is needed. -/
theorem gramComplexForm_inertia (B : BilinForm ℝ V) (hB : B.IsSymm)
    (b : Basis ι ℝ V) :
    positiveIndex (gramComplexForm B b) = HGM.realPositiveIndex B ∧
    negativeIndex (gramComplexForm B b) = realNegativeIndex B := by
  have hM : (LinearMap.toMatrix₂ b b B).IsSymm := by
    ext i j
    simpa only [Matrix.transpose_apply, LinearMap.toMatrix₂_apply] using hB.eq (b j) (b i)
  have hI := complexForm_inertia (LinearMap.toMatrix₂ b b B) hM
  constructor
  · exact hI.1.trans (realPositiveIndex_gram B b).symm
  · have hn : realNegativeIndex B =
        realNegativeIndex (Matrix.toLinearMap₂' ℝ (LinearMap.toMatrix₂ b b B)) := by
      change HGM.realPositiveIndex (-B) =
        HGM.realPositiveIndex (-(Matrix.toLinearMap₂' ℝ (LinearMap.toMatrix₂ b b B)))
      apply realPositiveIndex_congr (-B) _ b.equivFun
      intro x y
      change -(B x y) = -(Matrix.toLinearMap₂' ℝ (LinearMap.toMatrix₂ b b B)
        (b.equivFun x) (b.equivFun y))
      apply congrArg Neg.neg
      rw [Matrix.toLinearMap₂'_apply']
      simpa only [Function.comp_def, RingHom.id_apply, Basis.equivFun_apply] using
        apply_eq_dotProduct_toMatrix₂_mulVec b b B x y
    exact hI.2.trans hn.symm

end HGM.Core.SignatureReal
