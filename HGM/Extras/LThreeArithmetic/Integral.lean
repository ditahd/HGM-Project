import HGM.Extras.LThreeArithmetic.Null
import HGM.Extras.LThreeArithmetic.Stabilizer
import HGM.Extras.LThreeArithmetic.BinaryGroup
import HGM.Extras.LThreeArithmetic.GroupIndex
import Mathlib.GroupTheory.Index

/-! # The full integral orthogonal group of the binary discriminant

Primitive null vectors reduce an arbitrary integral isometry to its explicit
null stabilizer. Consequently every integral isometry is a binary symmetric
square, up to the central sign. This is the integral surjectivity step for
Remark `rem:thin-lorentz`, proved directly over the integers.
-/

noncomputable section
open Matrix

namespace HGM.LThreeIntegral

open LThreeStabilizer LThreeBinaryGroup

abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) ℤ

/-- The orthogonal group of `b²-4ac` on the standard coefficient lattice. -/
def orthogonal : Subgroup GL3 where
  carrier := {F | (F : Matrix (Fin 3) (Fin 3) ℤ).transpose * gram * F = gram}
  one_mem' := by simp
  mul_mem' := by
    intro F G hF hG
    change (F.val * G.val).transpose * gram * (F.val * G.val) = gram
    calc
      _ = G.val.transpose * (F.val.transpose * gram * F.val) * G.val := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = gram := by rw [hF]; exact hG
  inv_mem' := by
    intro F hF
    change F.inv.transpose * gram * F.inv = gram
    calc
      _ = F.inv.transpose * (F.val.transpose * gram * F.val) * F.inv := by rw [hF]
      _ = (F.val * F.inv).transpose * gram * (F.val * F.inv) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = gram := by rw [F.val_inv]; simp

@[simp] theorem mem_orthogonal (F : GL3) :
    F ∈ orthogonal ↔ F.val.transpose * gram * F.val = gram := Iff.rfl

theorem neg_mem_orthogonal {F : GL3} (hF : F ∈ orthogonal) : -F ∈ orthogonal := by
  change (-F.val).transpose * gram * -F.val = gram
  simpa using hF

theorem negative_scalar_mem : (-1 : GL3) ∈ orthogonal :=
  neg_mem_orthogonal orthogonal.one_mem

theorem rho_mem_orthogonal (M : GL2) : rho M ∈ orthogonal :=
  rho_preserves_gram M

theorem rho_range_le : rho.range ≤ orthogonal := by
  rintro _ ⟨M, rfl⟩
  exact rho_mem_orthogonal M

/-- The first column of an integral invertible matrix is primitive. -/
theorem first_column_primitive (F : GL3) :
    ∃ x y z : ℤ, x * F 0 0 + y * F 1 0 + z * F 2 0 = 1 := by
  refine ⟨F⁻¹ 0 0, F⁻¹ 0 1, F⁻¹ 0 2, ?_⟩
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) F.inv_val
  simpa [Matrix.mul_apply, Fin.sum_univ_succ, add_assoc] using h

/-- The first column of an isometry is a discriminant-null vector. -/
theorem first_column_null (F : GL3) (hF : F ∈ orthogonal) :
    F 1 0 ^ 2 = 4 * F 0 0 * F 2 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) hF
  norm_num [gram, D, Matrix.mul_apply, Fin.sum_univ_succ] at h
  nlinarith

/-- A coprime binary pair is the first column of an integral determinant-one matrix. -/
theorem complete_pair (u v : ℤ) (huv : IsCoprime u v) :
    ∃ N : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (rhoSL N).val.mulVec ![1, 0, 0] = ![u ^ 2, 2*u*v, v ^ 2] := by
  obtain ⟨r, s, hrs⟩ := huv
  let N : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![u, -s; v, r], by simpa [Matrix.det_fin_two, mul_comm] using hrs⟩
  refine ⟨N, ?_⟩
  rw [coe_rhoSL, binaryMatrix_mulVec_first]
  rfl

/-- An isometry with a positive primitive-null first column is a binary image. -/
theorem positive_first_column_preimage (F : GL3) (hF : F ∈ orthogonal)
    (u v : ℤ) (huv : IsCoprime u v)
    (hcol : F.val.mulVec ![1, 0, 0] = ![u ^ 2, 2*u*v, v ^ 2]) :
    ∃ M : GL2, rho M = F := by
  obtain ⟨N, hN⟩ := complete_pair u v huv
  let K : GL3 := (rhoSL N)⁻¹ * F
  have hK : K ∈ orthogonal := orthogonal.mul_mem
    (orthogonal.inv_mem (rho_mem_orthogonal (Matrix.SpecialLinearGroup.toGL N))) hF
  have hfix : K.val.mulVec ![1, 0, 0] = ![1, 0, 0] := by
    change ((rhoSL N).inv * F.val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec, hcol, ← hN, Matrix.mulVec_mulVec,
      (rhoSL N).inv_val, Matrix.one_mulVec]
  obtain ⟨M, hdet, hM⟩ := stabilizer_binaryMatrix K.val hK hfix
  have hunit : IsUnit M.det := by
    rcases hdet with hdet | hdet
    · rw [hdet]; exact isUnit_one
    · rw [hdet]; exact isUnit_neg_one
  let Mu : GL2 := Matrix.GeneralLinearGroup.mk'' M hunit
  have hMu : rho Mu = K := by
    apply Units.ext
    simpa [coe_rho, Mu] using hM
  refine ⟨Matrix.SpecialLinearGroup.toGL N * Mu, ?_⟩
  rw [map_mul, hMu]
  change rhoSL N * ((rhoSL N)⁻¹ * F) = F
  simp

/-- Every integral discriminant isometry is a binary symmetric square or its negative. -/
theorem orthogonal_binary_cover (F : GL3) (hF : F ∈ orthogonal) :
    F ∈ rho.range ∨ F * (-1 : GL3) ∈ rho.range := by
  obtain ⟨u, v, huv, hpos | hneg⟩ := LThreeNull.primitive_null_classification
    (first_column_null F hF) (first_column_primitive F)
  · left
    apply positive_first_column_preimage F hF u v huv
    obtain ⟨ha, hb, hc⟩ := hpos
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ha, hb, hc]
  · right
    have hnegF := neg_mem_orthogonal hF
    obtain ⟨M, hM⟩ := positive_first_column_preimage (-F) hnegF u v huv (by
      obtain ⟨ha, hb, hc⟩ := hneg
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ha, hb, hc])
    exact ⟨M, by simpa using hM⟩

/-- The integral binary image has index dividing two in the entire orthogonal group. -/
theorem rho_relIndex_dvd_two : rho.range.relIndex orthogonal ∣ 2 := by
  apply Subgroup.relIndex_dvd_two_iff.mpr
  refine ⟨-1, negative_scalar_mem, ?_⟩
  intro F hF
  exact (orthogonal_binary_cover F hF).symm

theorem rho_relIndex_ne_zero : rho.range.relIndex orthogonal ≠ 0 := by
  intro h
  have hd := rho_relIndex_dvd_two
  rw [h] at hd
  norm_num at hd

/-- The special-linear binary image has finite index in the correct integral
orthogonal group, without any surjectivity or finite-index assumption. -/
theorem rhoSL_relIndex_ne_zero : rhoSL.range.relIndex orthogonal ≠ 0 :=
  Subgroup.relIndex_ne_zero_trans rangeSL_relIndex_ne_zero rho_relIndex_ne_zero

/-- The literal integral matrices of the two canonical generators. -/
def generated : Subgroup GL3 := LThreeGroupIndex.signedImage rhoSL (-1)

theorem generated_le_orthogonal : generated ≤ orthogonal := by
  apply (Subgroup.closure_le _).mpr
  intro F hF
  rcases hF with rfl | rfl
  · exact rho_mem_orthogonal _
  · exact orthogonal.mul_mem negative_scalar_mem (rho_mem_orthogonal _)

/-- The actual pair `Sym²(lower 2), -Sym²(upper 1)` has finite index in the
entire integral orthogonal group of the standard coefficient lattice. -/
theorem generated_relIndex_ne_zero : generated.relIndex orthogonal ≠ 0 := by
  have hz : (-1 : GL3) ^ 2 = 1 := by simp
  have hc : ∀ g : GL3, Commute (-1) g := by intro g; simp [Commute]
  have hΓ := LThreeGroupIndex.signedImage_relIndex_ne_zero rhoSL (-1) hz hc
  have hK : (rhoSL.range ⊔ Subgroup.zpowers (-1 : GL3)).relIndex orthogonal ≠ 0 := by
    intro h
    exact rhoSL_relIndex_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left le_sup_left h)
  exact Subgroup.relIndex_ne_zero_trans hΓ hK

theorem generated_finiteIndex : (generated.subgroupOf orthogonal).FiniteIndex :=
  ⟨generated_relIndex_ne_zero⟩

end HGM.LThreeIntegral
