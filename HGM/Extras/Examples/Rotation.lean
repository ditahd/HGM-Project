import HGM.Core.Companion.Coordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The generic two-dimensional rotation companion pair

Explicit companion coordinates, the change of basis to a planar rotation,
the determinant form, and the relative transvection from `sec:bg-examples`.
-/

noncomputable section
open Polynomial Matrix

namespace HGM.Extras.Examples

def rotationPolynomial (θ : ℝ) : ℝ[X] :=
  X ^ 2 - C (2 * Real.cos θ) * X + 1

def unipotentCompanion : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 2]

def rotationCompanion (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 2 * Real.cos θ]

def planeRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

def rotationBasis (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; -Real.cos θ, Real.sin θ]

def rotationBasisInv (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; Real.cos θ / Real.sin θ, 1 / Real.sin θ]

theorem rotationPolynomial_companion (θ : ℝ) :
    LinearMap.toMatrix' (CompanionCoordinates.companion
      (CompanionCoordinates.coefficients (rotationPolynomial θ) 1)) =
      rotationCompanion θ := by
  have hlast : Fin.last 1 = (1 : Fin 2) := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LinearMap.toMatrix'_apply, CompanionCoordinates.companion,
      CompanionCoordinates.coefficients, rotationPolynomial, rotationCompanion,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_one, Pi.single_apply, hlast]

theorem unipotentPolynomial_companion :
    LinearMap.toMatrix' (CompanionCoordinates.companion
      (CompanionCoordinates.coefficients ((X - 1 : ℝ[X]) ^ 2) 1)) =
      unipotentCompanion := by
  have hp : (X - 1 : ℝ[X]) ^ 2 = X ^ 2 - C (2 : ℝ) * X + 1 := by
    rw [Polynomial.C_ofNat]
    ring
  rw [hp]
  have hlast : Fin.last 1 = (1 : Fin 2) := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LinearMap.toMatrix'_apply, CompanionCoordinates.companion,
      CompanionCoordinates.coefficients, unipotentCompanion,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_one, Pi.single_apply, hlast]

theorem rotationBasisInv_mul {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    rotationBasisInv θ * rotationBasis θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [rotationBasisInv, rotationBasis, Matrix.mul_apply, Fin.sum_univ_two, hs]
  all_goals field_simp [hs]
  all_goals ring

theorem rotationBasis_mul_inv {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    rotationBasis θ * rotationBasisInv θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [rotationBasisInv, rotationBasis, Matrix.mul_apply, Fin.sum_univ_two, hs]
  all_goals field_simp [hs]
  all_goals ring

theorem rotationCompanion_intertwines (θ : ℝ) :
    rotationCompanion θ * rotationBasis θ = rotationBasis θ * planeRotation θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationCompanion, rotationBasis, planeRotation, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The displayed basis changes the actual companion matrix into the usual
counterclockwise planar rotation through the arbitrary angle `θ`. -/
theorem rotationCompanion_conjugacy {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    rotationBasisInv θ * rotationCompanion θ * rotationBasis θ = planeRotation θ := by
  have hs := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  rw [Matrix.mul_assoc, rotationCompanion_intertwines, ← Matrix.mul_assoc,
    rotationBasisInv_mul hs, one_mul]

@[simp] theorem unipotentCompanion_det : unipotentCompanion.det = 1 := by
  norm_num [unipotentCompanion, Matrix.det_fin_two]

theorem unipotentCompanion_square_zero : (unipotentCompanion - 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, unipotentCompanion, Matrix.mul_apply, Fin.sum_univ_two]

theorem unipotentCompanion_ne_one : unipotentCompanion ≠ 1 := by
  intro he
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) he
  norm_num [unipotentCompanion] at hh

@[simp] theorem rotationCompanion_det (θ : ℝ) : (rotationCompanion θ).det = 1 := by
  simp [rotationCompanion, Matrix.det_fin_two]

@[simp] theorem planeRotation_det (θ : ℝ) : (planeRotation θ).det = 1 := by
  simpa [planeRotation, Matrix.det_fin_two, pow_two, add_comm] using
    Real.sin_sq_add_cos_sq θ

def unipotentSpecialLinear : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨unipotentCompanion, unipotentCompanion_det⟩

def rotationSpecialLinear (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨rotationCompanion θ, rotationCompanion_det θ⟩

def rotationCompanionGroup (θ : ℝ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  Subgroup.closure {Matrix.SpecialLinearGroup.toGL unipotentSpecialLinear,
    Matrix.SpecialLinearGroup.toGL (rotationSpecialLinear θ)}

theorem rotationCompanionGroup_in_specialLinear (θ : ℝ) :
    rotationCompanionGroup θ ≤
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
        Matrix.GeneralLinearGroup (Fin 2) ℝ).range := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨unipotentSpecialLinear, rfl⟩
  · exact ⟨rotationSpecialLinear θ, rfl⟩

def determinantForm (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

theorem determinantForm_alternating (v : Fin 2 → ℝ) : determinantForm v v = 0 := by
  unfold determinantForm
  ring

theorem determinantForm_nondegenerate (v : Fin 2 → ℝ)
    (hv : ∀ w, determinantForm v w = 0) : v = 0 := by
  have h0 : v 0 = 0 := by simpa [determinantForm] using hv ![0, 1]
  have h1 : v 1 = 0 := by simpa [determinantForm] using hv ![1, 0]
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem determinantForm_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) :
    determinantForm (M *ᵥ v) (M *ᵥ w) = M.det * determinantForm v w := by
  simp [determinantForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem determinantForm_unipotentCompanion (v w : Fin 2 → ℝ) :
    determinantForm (unipotentCompanion *ᵥ v) (unipotentCompanion *ᵥ w) =
      determinantForm v w := by
  rw [determinantForm_mulVec, unipotentCompanion_det, one_mul]

theorem determinantForm_rotationCompanion (θ : ℝ) (v w : Fin 2 → ℝ) :
    determinantForm (rotationCompanion θ *ᵥ v) (rotationCompanion θ *ᵥ w) =
      determinantForm v w := by
  rw [determinantForm_mulVec, rotationCompanion_det, one_mul]

def unipotentCompanionInv : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; -1, 0]

def relativeTransvection (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 2 * Real.cos θ - 2; 0, 1]

theorem unipotentCompanionInv_mul : unipotentCompanionInv * unipotentCompanion = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unipotentCompanionInv, unipotentCompanion, Matrix.mul_apply, Fin.sum_univ_two]

theorem unipotentCompanion_mul_inv : unipotentCompanion * unipotentCompanionInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unipotentCompanionInv, unipotentCompanion, Matrix.mul_apply, Fin.sum_univ_two]

theorem relativeTransvection_eq (θ : ℝ) :
    unipotentCompanionInv * rotationCompanion θ = relativeTransvection θ := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [unipotentCompanionInv, rotationCompanion, relativeTransvection,
    Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

theorem relativeTransvection_is_transvection (θ : ℝ) :
    relativeTransvection θ = Matrix.transvection (0 : Fin 2) 1 (2 * Real.cos θ - 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativeTransvection, Matrix.transvection, Matrix.single]

theorem relativeTransvection_square_zero (θ : ℝ) :
    (relativeTransvection θ - 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, relativeTransvection, Matrix.mul_apply, Fin.sum_univ_two]

theorem relativeTransvection_ne_one {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) : relativeTransvection θ ≠ 1 := by
  intro he
  have hc : Real.cos θ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θ)
      (by norm_num) hθπ.le hθ0
    simpa using h
  have he01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) he
  simp [relativeTransvection] at he01
  linarith

/-- This is the explicit rank-one shear definition of the transvection. -/
theorem relativeTransvection_mulVec (θ : ℝ) (v : Fin 2 → ℝ) :
    relativeTransvection θ *ᵥ v =
      ![v 0 + (2 * Real.cos θ - 2) * v 1, v 1] := by
  ext i
  fin_cases i <;> simp [relativeTransvection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end HGM.Extras.Examples
