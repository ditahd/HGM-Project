import HGM.Extras.LThreeArithmetic.Integral
import HGM.Core.Model.Lattice
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Integral discriminant isometries as rational lattice automorphisms

This identifies the concrete integral matrix group with the full rational
form group preserving the standard coefficient lattice. It permits the
finite-index computation to pass to any commensurable full rational lattice.
-/

noncomputable section
open Matrix

namespace HGM.LThreeRational

abbrev V := Fin 3 → ℚ
abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) ℤ

/-- Scalar extension of integral coefficient matrices to rational automorphisms. -/
def coefficientHom : GL3 →* (V ≃ₗ[ℚ] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ V).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)))

@[simp] theorem coefficientHom_apply (F : GL3) (v : V) :
    coefficientHom F v = (F.val.map (Int.castRingHom ℚ)).mulVec v := rfl

theorem coefficientHom_injective : Function.Injective coefficientHom := by
  intro F G h
  apply Units.ext
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrArg (fun f : V ≃ₗ[ℚ] V => f (Pi.single j 1) i) h
  simpa only [coefficientHom_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.map_apply, Int.coe_castRingHom] using hij

/-- The rational discriminant form `b²-4ac`. -/
def form : LinearMap.BilinForm ℚ V :=
  Matrix.toBilin' (LThreeStabilizer.gram.map (Int.castRingHom ℚ))

theorem preserves_matrix_iff (M : Matrix (Fin 3) (Fin 3) ℚ) :
    (∀ u v, form (M.mulVec u) (M.mulVec v) = form u v) ↔
      M.transpose * (LThreeStabilizer.gram.map (Int.castRingHom ℚ)) * M =
        LThreeStabilizer.gram.map (Int.castRingHom ℚ) := by
  constructor
  · intro h
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp]
    apply LinearMap.BilinForm.ext
    intro u v
    exact h u v
  · intro h u v
    have hb := congrArg Matrix.toBilin' h
    rw [← Matrix.toBilin'_comp] at hb
    exact congrArg (fun B : LinearMap.BilinForm ℚ V => B u v) hb

theorem coefficientHom_preserves_iff (F : GL3) :
    (∀ u v, form (coefficientHom F u) (coefficientHom F v) = form u v) ↔
      F ∈ LThreeIntegral.orthogonal := by
  simp only [coefficientHom_apply]
  rw [preserves_matrix_iff]
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    apply Int.cast_injective (α := ℚ)
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) h
    simpa only [← Matrix.transpose_map, ← Matrix.map_mul] using hij
  · intro h
    have hm := congrArg (Matrix.map · (Int.castRingHom ℚ)) h
    simpa only [Matrix.map_mul, Matrix.transpose_map] using hm

theorem integer_matrix_lattice (M : Matrix (Fin 3) (Fin 3) ℤ) (v : V)
    (hv : v ∈ HGM.integerCoordinateLattice (Fin 3)) :
    (M.map (Int.castRingHom ℚ)).mulVec v ∈ HGM.integerCoordinateLattice (Fin 3) := by
  choose z hz using hv
  intro i
  refine ⟨∑ j : Fin 3, M i j * z j, ?_⟩
  simp only [Int.cast_sum, Int.cast_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Int.coe_castRingHom, hz]

theorem coefficientHom_lattice (F : GL3) (v : V) :
    coefficientHom F v ∈ HGM.integerCoordinateLattice (Fin 3) ↔
      v ∈ HGM.integerCoordinateLattice (Fin 3) := by
  constructor
  · intro hv
    have hh := integer_matrix_lattice (F⁻¹).val (coefficientHom F v) hv
    change coefficientHom F⁻¹ (coefficientHom F v) ∈ _ at hh
    rw [map_inv] at hh
    change (coefficientHom F).symm (coefficientHom F v) ∈ _ at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  · exact integer_matrix_lattice F.val v

/-- A rational automorphism preserving the standard integer lattice is the
scalar extension of an actual integral unimodular matrix. -/
theorem integral_preimage (f : V ≃ₗ[ℚ] V)
    (hf : ∀ v, f v ∈ HGM.integerCoordinateLattice (Fin 3) ↔
      v ∈ HGM.integerCoordinateLattice (Fin 3)) :
    ∃ F : GL3, coefficientHom F = f := by
  have hi (j : Fin 3) : Pi.basisFun ℚ (Fin 3) j ∈
      HGM.integerCoordinateLattice (Fin 3) := by
    rw [HGM.integerCoordinateLattice_eq_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hm (i j : Fin 3) : ∃ z : ℤ, (z : ℚ) = f (Pi.basisFun ℚ (Fin 3) j) i :=
    (hf _).mpr (hi j) i
  have hn (i j : Fin 3) : ∃ z : ℤ, (z : ℚ) = f.symm (Pi.basisFun ℚ (Fin 3) j) i := by
    have hj : f (f.symm (Pi.basisFun ℚ (Fin 3) j)) ∈
        HGM.integerCoordinateLattice (Fin 3) := by
      simpa only [LinearEquiv.apply_symm_apply] using hi j
    exact ((hf _).mp hj) i
  choose M hM using hm
  choose N hN using hn
  let A : Matrix (Fin 3) (Fin 3) ℤ := M
  let B : Matrix (Fin 3) (Fin 3) ℤ := N
  have hMq : A.map (Int.castRingHom ℚ) = f.toLinearMap.toMatrix' := by
    ext i j
    simpa [A, LinearMap.toMatrix'_apply, Pi.basisFun_apply] using hM i j
  have hNq : B.map (Int.castRingHom ℚ) = f.symm.toLinearMap.toMatrix' := by
    ext i j
    simpa [B, LinearMap.toMatrix'_apply, Pi.basisFun_apply] using hN i j
  have hMN : A * B = 1 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    change (Matrix.map (A*B) (Int.castRingHom ℚ)) i j =
      (Matrix.map (1 : Matrix (Fin 3) (Fin 3) ℤ) (Int.castRingHom ℚ)) i j
    rw [Matrix.map_mul, hMq, hNq, ← LinearMap.toMatrix'_mul]
    have hid : f.toLinearMap * f.symm.toLinearMap = 1 := by
      apply LinearMap.ext
      intro v
      exact f.apply_symm_apply v
    rw [hid, LinearMap.toMatrix'_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hNM : B * A = 1 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    change (Matrix.map (B*A) (Int.castRingHom ℚ)) i j =
      (Matrix.map (1 : Matrix (Fin 3) (Fin 3) ℤ) (Int.castRingHom ℚ)) i j
    rw [Matrix.map_mul, hNq, hMq, ← LinearMap.toMatrix'_mul]
    have hid : f.symm.toLinearMap * f.toLinearMap = 1 := by
      apply LinearMap.ext
      intro v
      exact f.symm_apply_apply v
    rw [hid, LinearMap.toMatrix'_one]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let F : GL3 := ⟨A, B, hMN, hNM⟩
  refine ⟨F, ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.toMatrix'.injective
  change LinearMap.toMatrix' (Matrix.toLin' (A.map (Int.castRingHom ℚ))) = _
  rw [LinearMap.toMatrix'_toLin', hMq]

/-- The matrix orthogonal group is exactly the full rational form group
preserving the standard coefficient lattice. -/
theorem orthogonal_map_eq : LThreeIntegral.orthogonal.map coefficientHom =
    HGM.integralFormGroup form (HGM.integerCoordinateLattice (Fin 3)) := by
  ext f
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨(coefficientHom_preserves_iff F).mpr hF, coefficientHom_lattice F⟩
  · intro hf
    obtain ⟨F, rfl⟩ := integral_preimage f hf.2
    exact ⟨F, (coefficientHom_preserves_iff F).mp hf.1, rfl⟩

/-- The concrete canonical pair has finite index in the entire rational
integral discriminant group on the standard coefficient lattice. -/
theorem generated_relIndex_ne_zero :
    (LThreeIntegral.generated.map coefficientHom).relIndex
      (HGM.integralFormGroup form (HGM.integerCoordinateLattice (Fin 3))) ≠ 0 := by
  rw [← orthogonal_map_eq,
    Subgroup.relIndex_map_map_of_injective _ _ coefficientHom_injective]
  exact LThreeIntegral.generated_relIndex_ne_zero

end HGM.LThreeRational
