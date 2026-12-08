import HGM.Extras.LThreeArithmetic.ArithmeticFinal
import HGM.Core.Model.CompanionThinness

/-! # The literal companion endpoint for `Γ₃(1,1)`

The checked canonical arithmetic result is transported to the original
simultaneous companion matrices and their standard integer coordinate lattice.
-/

noncomputable section
open HGM.ArithmeticLThree HGM.LThreeLattice HGM.CompanionCoordinates

namespace HGM.LThreeCompanionArithmetic

abbrev V := CompanionCoordinates.RationalCoordinates triple

/-- The proved simultaneous companion coordinates, specialized to `(1,1,3)`. -/
def coordinateEquiv : triple.rationalStates ≃ₗ[ℚ] V :=
  rationalCoordinates triple 1 defect_q_rational

def conjugacy : (triple.rationalStates ≃ₗ[ℚ] triple.rationalStates) ≃* (V ≃ₗ[ℚ] V) :=
  linearAutConj coordinateEquiv

/-- The actual canonical rational form written in the original companion basis. -/
def form : LinearMap.BilinForm ℚ V :=
  canonicalForm.comp coordinateEquiv.symm.toLinearMap coordinateEquiv.symm.toLinearMap

/-- The original rational simultaneous companion group `Γ₃(1,1)`. -/
def group : Subgroup (V ≃ₗ[ℚ] V) :=
  rationalGeneratedGroup triple 1 1 defect_p_rational defect_q_rational

/-- Its full integral orthogonal group on the standard companion lattice. -/
def integralGroup : Subgroup (V ≃ₗ[ℚ] V) :=
  integralFormGroup form (integerCoordinateLattice (Fin (triple.d-1+1)))

theorem generated_transport : modelHom.range.map conjugacy.toMonoidHom = group :=
  (rationalGeneratedGroup_eq_map triple 1 1 defect_p_rational defect_q_rational).symm

theorem form_transport :
    (integralFormGroup canonicalForm
      (modelCompanionLattice triple 1 defect_q_rational)).map conjugacy.toMonoidHom =
        integralGroup := by
  have hmem (a : triple.rationalStates) :
      a ∈ modelCompanionLattice triple 1 defect_q_rational ↔
        coordinateEquiv a ∈ integerCoordinateLattice (Fin (triple.d-1+1)) :=
    mem_modelCompanionLattice triple 1 defect_q_rational a
  have heq : integralGroup.comap conjugacy.toMonoidHom =
      integralFormGroup canonicalForm
        (modelCompanionLattice triple 1 defect_q_rational) := by
    ext g
    constructor
    · rintro ⟨hform, hlattice⟩
      refine ⟨?_, ?_⟩
      · intro a b
        simpa [form, conjugacy, linearAutConj_apply] using
          hform (coordinateEquiv a) (coordinateEquiv b)
      · intro a
        simpa only [hmem, conjugacy, MulEquiv.coe_toMonoidHom, linearAutConj_apply,
          LinearEquiv.symm_apply_apply] using
          hlattice (coordinateEquiv a)
    · rintro ⟨hform, hlattice⟩
      refine ⟨?_, ?_⟩
      · intro u v
        simpa [form, conjugacy, linearAutConj_apply] using
          hform (coordinateEquiv.symm u) (coordinateEquiv.symm v)
      · intro v
        simpa only [hmem, conjugacy, MulEquiv.coe_toMonoidHom, linearAutConj_apply,
          LinearEquiv.apply_symm_apply] using
          hlattice (coordinateEquiv.symm v)
  rw [← heq, Subgroup.map_comap_eq_self_of_surjective conjugacy.surjective]

theorem canonical_companion_relIndex_ne_zero :
    modelHom.range.relIndex (integralFormGroup canonicalForm
      (modelCompanionLattice triple 1 defect_q_rational)) ≠ 0 := by
  have hcomm := HGM.Core.Lattice.integralFormGroup_commensurable canonicalForm
    (modelCompanionLattice triple 1 defect_q_rational) triple.integralStates
    (modelCompanionLattice_fg triple 1 defect_q_rational)
    (modelCompanionLattice_span triple 1 defect_q_rational)
    (triple.integralStates_fg 1 defect_q_integral)
    (triple.integralStates_span 1 defect_q_integral)
  exact (HGM.Core.LatticeIndex.relIndex_ne_zero_iff_of_commensurable hcomm).mpr
    LThreeArithmeticFinal.model_integral_relIndex_ne_zero

/-- Explicit finite index in the full integral form group of the original
standard companion lattice. -/
theorem arithmetic_relIndex_ne_zero : group.relIndex integralGroup ≠ 0 := by
  rw [← generated_transport, ← form_transport,
    Subgroup.relIndex_map_map_of_injective _ _ conjugacy.injective]
  exact canonical_companion_relIndex_ne_zero

theorem group_le_integralGroup : group ≤ integralGroup := by
  intro f hf
  have hlat := rationalGeneratedGroup_le_latticeStabilizer triple 1 1
    defect_p_integral defect_q_integral (by simpa [group] using hf)
  have hlat' := (HGM.Core.Lattice.mem_latticeStabilizer _ _).mp hlat
  rw [← generated_transport] at hf
  obtain ⟨g, ⟨a, rfl⟩, rfl⟩ := hf
  refine ⟨?_, hlat'⟩
  intro u v
  change canonicalForm
    (coordinateEquiv.symm (coordinateEquiv (modelHom a (coordinateEquiv.symm u))))
    (coordinateEquiv.symm (coordinateEquiv (modelHom a (coordinateEquiv.symm v)))) =
      canonicalForm (coordinateEquiv.symm u) (coordinateEquiv.symm v)
  rw [coordinateEquiv.symm_apply_apply, coordinateEquiv.symm_apply_apply]
  apply Rat.cast_injective (α := ℝ)
  rw [canonicalForm, triple.integralOmegaForm_cast, triple.integralOmegaForm_cast]
  exact triple.modelGeneratedGroup_preserves_omega a _ _

/-- Arithmeticity of the original companion representation `Γ₃(1,1)`. -/
theorem arithmetic : (group.subgroupOf integralGroup).FiniteIndex :=
  ⟨arithmetic_relIndex_ne_zero⟩

/-- The literal original-coordinate exception in Remark `rem:thin-lorentz`. -/
theorem not_thin : ¬ CompanionCoordinates.Thin triple 1 1
    defect_p_integral defect_q_integral :=
  fun h => LThreeArithmeticFinal.not_modelThin
    ((thin_iff_modelThin triple 1 1 defect_p_integral defect_q_integral).mp h)

end HGM.LThreeCompanionArithmetic
