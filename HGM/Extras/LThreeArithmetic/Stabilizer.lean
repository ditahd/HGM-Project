import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integral binary quadratics and the stabilizer of a primitive null vector

The discriminant form and its symmetric-square representation used for the
arithmetic assertion in Part I, Remark `rem:thin-lorentz`.
-/

namespace HGM.LThreeStabilizer

/-- The integral discriminant Gram matrix in coordinates `(a²,2ac,c²)`. -/
def D : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, -2; 0, 1, 0; -2, 0, 0]

/-- The integral Gram matrix, exposed for the orthogonal-group construction. -/
abbrev gram : Matrix (Fin 3) (Fin 3) ℤ := D

/-- The symmetric square of a binary matrix, in integral discriminant coordinates. -/
def binaryMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2;
     2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1;
     M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]

@[simp] theorem binaryMatrix_one : binaryMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [binaryMatrix]

theorem binaryMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    binaryMatrix (M * N) = binaryMatrix M * binaryMatrix N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The binary action scales the discriminant by the square of its determinant. -/
theorem binaryMatrix_transpose_D (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (binaryMatrix M).transpose * D * binaryMatrix M = (M.det ^ 2) • D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binaryMatrix, D, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.det_fin_two] <;> ring

theorem binaryMatrix_transpose_gram (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (binaryMatrix M).transpose * gram * binaryMatrix M = (M.det ^ 2) • gram :=
  binaryMatrix_transpose_D M

/-- The first column is the null vector determined by the first binary column. -/
theorem binaryMatrix_mulVec_first (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (binaryMatrix M).mulVec ![1, 0, 0] =
      ![M 0 0 ^ 2, 2 * M 0 0 * M 1 0, M 1 0 ^ 2] := by
  ext i
  fin_cases i <;> simp [binaryMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- An integral binary translation acts by the positive component of the null
stabilizer. -/
theorem binaryMatrix_upper (t : ℤ) :
    binaryMatrix !![1, t; 0, 1] = !![1, t, t ^ 2; 0, 1, 2 * t; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binaryMatrix]

/-- The other stabilizer component is the symmetric square of a determinant
minus one binary matrix. -/
theorem binaryMatrix_upper_neg (t : ℤ) :
    binaryMatrix !![1, t; 0, -1] = !![1, t, t ^ 2; 0, -1, -2 * t; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binaryMatrix]

/-- Every integral discriminant isometry fixing the first primitive null vector
is one of the two explicitly parametrized upper triangular matrices. -/
theorem stabilizer_classification (F : Matrix (Fin 3) (Fin 3) ℤ)
    (hD : F.transpose * D * F = D)
    (hfix : F.mulVec ![1, 0, 0] = ![1, 0, 0]) :
    ∃ x : ℤ, F = !![1, x, x ^ 2; 0, 1, 2 * x; 0, 0, 1] ∨
      F = !![1, x, x ^ 2; 0, -1, -2 * x; 0, 0, 1] := by
  have h00 : F 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hfix 0
  have h10 : F 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hfix 1
  have h20 : F 2 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hfix 2
  have h21 : F 2 1 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 0 1) hD
    simp [D, Matrix.mul_apply, Fin.sum_univ_succ, h00, h10, h20] at h
    linarith
  have h22 : F 2 2 = 1 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 0 2) hD
    simp [D, Matrix.mul_apply, Fin.sum_univ_succ, h00, h10, h20] at h
    linarith
  have h11 : F 1 1 ^ 2 = 1 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 1 1) hD
    simpa [D, Matrix.mul_apply, Fin.sum_univ_succ, h21, pow_two] using h
  have h12 : F 1 1 * F 1 2 = 2 * F 0 1 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 1 2) hD
    simp [D, Matrix.mul_apply, Fin.sum_univ_succ, h21, h22] at h
    linarith
  have h02 : F 1 2 ^ 2 = 4 * F 0 2 := by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ => A 2 2) hD
    simp [D, Matrix.mul_apply, Fin.sum_univ_succ, h22] at h
    nlinarith
  refine ⟨F 0 1, ?_⟩
  rcases sq_eq_one_iff.mp h11 with hsign | hsign
  · have hr : F 1 2 = 2 * F 0 1 := by simpa [hsign] using h12
    have hz : F 0 2 = F 0 1 ^ 2 := by rw [hr] at h02; nlinarith
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h20, h21, h22, hsign, hr, hz]
  · have hr : F 1 2 = -2 * F 0 1 := by rw [hsign] at h12; linarith
    have hz : F 0 2 = F 0 1 ^ 2 := by rw [hr] at h02; nlinarith
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h20, h21, h22, hsign, hr, hz]

/-- Every integral null stabilizer is an integral binary symmetric square. -/
theorem stabilizer_binaryMatrix (F : Matrix (Fin 3) (Fin 3) ℤ)
    (hD : F.transpose * gram * F = gram)
    (hfix : F.mulVec ![1, 0, 0] = ![1, 0, 0]) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.det = 1 ∨ M.det = -1) ∧ binaryMatrix M = F := by
  obtain ⟨x, hx | hx⟩ := stabilizer_classification F hD hfix
  · exact ⟨!![1, x; 0, 1], Or.inl (by simp [Matrix.det_fin_two]),
      (binaryMatrix_upper x).trans hx.symm⟩
  · exact ⟨!![1, x; 0, -1], Or.inr (by simp [Matrix.det_fin_two]),
      (binaryMatrix_upper_neg x).trans hx.symm⟩

end HGM.LThreeStabilizer
