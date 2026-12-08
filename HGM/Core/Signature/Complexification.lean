import HGM.Core.Signature.Inertia
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Complexification of a real symmetric form in coordinates

The form is conjugate-linear in its first variable.  Its matrix is obtained
by applying the real-to-complex inclusion entry by entry.
-/

noncomputable section
namespace HGM.SignatureComplexification

open Matrix LinearMap
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise extension of a real matrix to complex scalars. -/
def complexMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map Complex.ofReal

/-- The sesquilinear extension of a real bilinear form in coordinates. -/
def complexForm (M : Matrix ι ι ℝ) :
    (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  (complexMatrix M).toLinearMap₂'Aux (starRingEnd ℂ) (RingHom.id ℂ)

omit [DecidableEq ι] in
/-- Coordinate expression with the conjugation in the first variable. -/
theorem complexForm_apply (M : Matrix ι ι ℝ) (x y : ι → ℂ) :
    complexForm M x y = ∑ i, ∑ j, star (x i) * y j * (M i j : ℂ) := by
  rw [complexForm, Matrix.toLinearMap₂'Aux, LinearMap.mk₂'ₛₗ_apply]
  simp only [RingHom.id_apply, starRingEnd_apply, smul_eq_mul, complexMatrix, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Hermitian expression is the associated bilinear expression evaluated
at the coordinatewise conjugate of its first argument. -/
theorem complexForm_eq_bilinear (M : Matrix ι ι ℝ) (x y : ι → ℂ) :
    complexForm M x y = Matrix.toLinearMap₂' ℂ (complexMatrix M) (star x) y := by
  rw [complexForm_apply, Matrix.toLinearMap₂'_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [complexMatrix, mul_assoc]

/-- Matrix-vector expression for the complexified form. -/
theorem complexForm_eq_dotProduct (M : Matrix ι ι ℝ) (x y : ι → ℂ) :
    complexForm M x y = star x ⬝ᵥ (complexMatrix M *ᵥ y) := by
  rw [complexForm_eq_bilinear, Matrix.toLinearMap₂'_apply']

omit [DecidableEq ι] in
/-- On real vectors the extension recovers the original real expression. -/
theorem complexForm_real_vectors (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    complexForm M (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) =
      ((∑ i, ∑ j, x i * y j * M i j : ℝ) : ℂ) := by
  simp [complexForm_apply]

/-- Equivalently, restriction to real vectors recovers the real matrix form. -/
theorem complexForm_real_bilinear (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    complexForm M (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) =
      (Matrix.toLinearMap₂' ℝ M x y : ℂ) := by
  rw [complexForm_real_vectors, Matrix.toLinearMap₂'_apply]
  simp only [smul_eq_mul, mul_assoc]

/-- The quadratic value splits into the real and imaginary real quadratic values. -/
theorem complexForm_self_re (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    (complexForm M z z).re =
      Matrix.toLinearMap₂' ℝ M (fun i => (z i).re) (fun i => (z i).re) +
      Matrix.toLinearMap₂' ℝ M (fun i => (z i).im) (fun i => (z i).im) := by
  simp only [complexForm_apply, Complex.re_sum, Matrix.toLinearMap₂'_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A real symmetric matrix becomes a Hermitian form after complexification. -/
theorem complexForm_isSymm (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    (complexForm M).IsSymm := by
  apply (LinearMap.isSymm_iff_basis (Pi.basisFun ℂ ι)).mpr
  intro i j
  simp only [complexForm, Pi.basisFun_apply, Matrix.toLinearMap₂'Aux_single,
    complexMatrix, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  simpa only [Matrix.transpose_apply] using
    congrArg Complex.ofReal (congrArg (fun N : Matrix ι ι ℝ => N i j) hM).symm

/-- Complexification preserves a nonzero determinant. -/
theorem complexMatrix_det_ne_zero (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    (complexMatrix M).det ≠ 0 := by
  have h := (Complex.ofRealHom.map_det M).symm
  change (complexMatrix M).det = (M.det : ℂ) at h
  rw [h]
  exact_mod_cast hM

/-- A nonsingular real matrix gives a left-separating complexified form. -/
theorem complexForm_separatingLeft (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    (complexForm M).SeparatingLeft := by
  have hsep := LinearMap.separatingLeft_toLinearMap₂'_of_det_ne_zero'
    (complexMatrix_det_ne_zero M hM)
  intro x hx
  have hz : star x = 0 := hsep (star x) fun y => by
    rw [← complexForm_eq_bilinear]
    exact hx y
  have := congrArg star hz
  simpa using this

/-- A nonsingular real matrix gives a right-separating complexified form. -/
theorem complexForm_separatingRight (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    (complexForm M).SeparatingRight := by
  have hsep := LinearMap.separatingRight_toLinearMap₂'_of_det_ne_zero'
    (complexMatrix_det_ne_zero M hM)
  intro y hy
  apply hsep y
  intro x
  have h := hy (star x)
  rw [complexForm_eq_bilinear, star_star] at h
  exact h

/-- Nonsingularity is retained by the Hermitian extension. -/
theorem complexForm_nondegenerate (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    (complexForm M).Nondegenerate :=
  ⟨complexForm_separatingLeft M hM, complexForm_separatingRight M hM⟩

omit [DecidableEq ι] in
/-- The real congruence identity becomes a complex conjugate congruence identity. -/
theorem complexMatrix_congruence (M A : Matrix ι ι ℝ)
    (hA : A.transpose * M * A = M) :
    (complexMatrix A).conjTranspose * complexMatrix M * complexMatrix A = complexMatrix M := by
  ext i j
  have h := congrArg (fun N : Matrix ι ι ℝ => (N i j : ℂ)) hA
  simpa [complexMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    using h

/-- Every real matrix preserving the original form preserves its complexification. -/
theorem complexForm_invariant (M A : Matrix ι ι ℝ)
    (hA : A.transpose * M * A = M) (x y : ι → ℂ) :
    complexForm M (complexMatrix A *ᵥ x) (complexMatrix A *ᵥ y) = complexForm M x y := by
  rw [complexForm_eq_dotProduct, complexForm_eq_dotProduct]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, complexMatrix_congruence M A hA]

end HGM.SignatureComplexification
