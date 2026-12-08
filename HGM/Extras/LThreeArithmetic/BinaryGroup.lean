import HGM.Extras.LThreeArithmetic.Stabilizer
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.Index

/-!
# The integral binary representation and its determinant-one image

The symmetric-square representation of `GL₂(ℤ)` preserves the integral
discriminant form. Its `SL₂(ℤ)` image has relative index at most two, witnessed
by the two possible determinant signs.
-/

namespace HGM.LThreeBinaryGroup

open LThreeStabilizer

abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) ℤ
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The symmetric square is multiplicative on all binary integer matrices. -/
def binaryHom : Matrix (Fin 2) (Fin 2) ℤ →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := binaryMatrix
  map_one' := binaryMatrix_one
  map_mul' := binaryMatrix_mul

/-- The symmetric-square group representation of integral binary units. -/
def rho : GL2 →* GL3 := Units.map binaryHom

/-- The determinant-one restriction of the integral binary representation. -/
def rhoSL : SL2 →* GL3 := rho.comp Matrix.SpecialLinearGroup.toGL

@[simp] theorem coe_rho (M : GL2) :
    (rho M : Matrix (Fin 3) (Fin 3) ℤ) = binaryMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

@[simp] theorem coe_rhoSL (M : SL2) :
    (rhoSL M : Matrix (Fin 3) (Fin 3) ℤ) = binaryMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

/-- An integral matrix unit has determinant one or minus one. -/
theorem det_eq_one_or_neg_one (M : GL2) : M.val.det = 1 ∨ M.val.det = -1 := by
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det M) with h | h
  · left
    exact congrArg Units.val h
  · right
    exact congrArg Units.val h

/-- Every integral binary unit preserves the discriminant Gram matrix. -/
theorem rho_preserves_gram (M : GL2) :
    (rho M).val.transpose * gram * (rho M).val = gram := by
  rw [coe_rho, binaryMatrix_transpose_gram]
  rcases det_eq_one_or_neg_one M with h | h <;> simp [h]

/-- The binary reflection supplies the other determinant component. -/
def R : GL2 where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]

@[simp] theorem coe_R : (R : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] := rfl

@[simp] theorem det_R : R.val.det = -1 := by norm_num [R, Matrix.det_fin_two]

@[simp] theorem coe_rho_R :
    (rho R : Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coe_rho, R, binaryMatrix]

@[simp] theorem R_mul_R : R * R = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_fin_two]

/-- Left multiplication by `R` changes determinant minus one to determinant one. -/
theorem gl2_coverage (M : GL2) :
    (∃ A : SL2, M = Matrix.SpecialLinearGroup.toGL A) ∨
      ∃ A : SL2, M = R * Matrix.SpecialLinearGroup.toGL A := by
  rcases det_eq_one_or_neg_one M with h | h
  · exact Or.inl ⟨⟨M.val, h⟩, Units.ext rfl⟩
  · have hdet : (R * M).val.det = 1 := by
      change (R.val * M.val).det = 1
      rw [Matrix.det_mul, det_R, h]
      norm_num
    let A : SL2 := ⟨(R * M).val, hdet⟩
    have hA : Matrix.SpecialLinearGroup.toGL A = R * M := Units.ext rfl
    refine Or.inr ⟨A, ?_⟩
    rw [hA, ← mul_assoc, R_mul_R, one_mul]

theorem rangeSL_le_range : rhoSL.range ≤ rho.range := by
  rintro g ⟨M, rfl⟩
  exact ⟨Matrix.SpecialLinearGroup.toGL M, rfl⟩

/-- The full binary image is covered by the determinant-one image and its
left translate by the reflection. -/
theorem range_coverage (g : GL3) (hg : g ∈ rho.range) :
    g ∈ rhoSL.range ∨ ∃ A : SL2, g = rho R * rhoSL A := by
  obtain ⟨M, rfl⟩ := hg
  rcases gl2_coverage M with ⟨A, hA⟩ | ⟨A, hA⟩
  · exact Or.inl ⟨A, by rw [hA]; rfl⟩
  · exact Or.inr ⟨A, by rw [hA, map_mul]; rfl⟩

/-- The reflection viewed inside the full image. -/
def imageR : rho.range := ⟨rho R, ⟨R, rfl⟩⟩

/-- The two candidate cosets of the determinant-one image. -/
def cosetRepresentative : Fin 2 →
    rho.range ⧸ (rhoSL.range.subgroupOf rho.range) :=
  ![QuotientGroup.mk 1, QuotientGroup.mk imageR]

theorem cosetRepresentative_surjective : Function.Surjective cosetRepresentative := by
  intro q
  refine Quotient.inductionOn q ?_
  intro g
  rcases range_coverage g.val g.property with hg | ⟨A, hA⟩
  · refine ⟨0, ?_⟩
    change QuotientGroup.mk (1 : rho.range) = QuotientGroup.mk g
    apply QuotientGroup.eq.mpr
    simpa using hg
  · let a : rho.range := ⟨rhoSL A, rangeSL_le_range ⟨A, rfl⟩⟩
    have ha : a ∈ rhoSL.range.subgroupOf rho.range := ⟨A, rfl⟩
    have hg : g = imageR * a := Subtype.ext hA
    refine ⟨1, ?_⟩
    change QuotientGroup.mk imageR = QuotientGroup.mk g
    rw [hg]
    exact (QuotientGroup.mk_mul_of_mem imageR ha).symm

instance finiteRelativeQuotient :
    Finite (rho.range ⧸ (rhoSL.range.subgroupOf rho.range)) :=
  Finite.of_surjective cosetRepresentative cosetRepresentative_surjective

/-- The determinant-one binary image has relative index at most two. -/
theorem rangeSL_relIndex_le_two : rhoSL.range.relIndex rho.range ≤ 2 := by
  change Nat.card (rho.range ⧸ (rhoSL.range.subgroupOf rho.range)) ≤ 2
  simpa using Nat.card_le_card_of_surjective cosetRepresentative cosetRepresentative_surjective

theorem rangeSL_relIndex_ne_zero : rhoSL.range.relIndex rho.range ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

instance finiteRelativeIndex : rhoSL.range.IsFiniteRelIndex rho.range :=
  ⟨rangeSL_relIndex_ne_zero⟩

end HGM.LThreeBinaryGroup
