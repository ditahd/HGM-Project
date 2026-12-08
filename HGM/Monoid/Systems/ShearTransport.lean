import HGM.Monoid.Systems.Shear
import HGM.Core.Reversible.ObservationCones

/-! Primitive-system morphisms for the actual coordinate change. -/
namespace HGM.ReversibleShear

open HGM.ObservationCones

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The coordinate change intertwines all primitive data. -/
def recoordinateHom (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) :
    SystemHom S (recoordinate S F) where
  toLinearMap := F.toLinearMap
  map_X v := by simp only [LinearEquiv.coe_coe,recoordinate_X_apply,F.symm_apply_apply]
  map_E v := by simp only [LinearEquiv.coe_coe,recoordinate_E_apply,F.symm_apply_apply]
  map_e := rfl
  pull_c v := by simp only [LinearEquiv.coe_coe,recoordinate_c_apply,F.symm_apply_apply]

/-- The inverse coordinate change is also an actual primitive-system morphism. -/
def recoordinateInvHom (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) :
    SystemHom (recoordinate S F) S where
  toLinearMap := F.symm.toLinearMap
  map_X v := by simp only [LinearEquiv.coe_coe,recoordinate_X_apply,F.symm_apply_apply]
  map_E v := by simp only [LinearEquiv.coe_coe,recoordinate_E_apply,F.symm_apply_apply]
  map_e := by simp only [recoordinate_e,LinearEquiv.coe_coe,F.symm_apply_apply]
  pull_c v := rfl

/-- Original coupled realization to the paper's sheared realization. -/
def toSheared (S : RankOneSystem V) (T : RankOneSystem W) :
    SystemHom (Coupled.coupled S T) (system S T) :=
  recoordinateHom (Coupled.coupled S T) (coordinates S T)

/-- Paper's sheared realization back to the original coupled realization. -/
def fromSheared (S : RankOneSystem V) (T : RankOneSystem W) :
    SystemHom (system S T) (Coupled.coupled S T) :=
  recoordinateInvHom (Coupled.coupled S T) (coordinates S T)

end HGM.ReversibleShear
