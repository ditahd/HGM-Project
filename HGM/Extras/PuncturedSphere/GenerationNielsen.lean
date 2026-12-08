import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-! # The explicit change from the finite-local basis to the zero/infinity basis -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

abbrev TwoWords := FreeGroup (Fin 2)

def nielsenForward : TwoWords →* TwoWords :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then FreeGroup.of 0 else
    ((FreeGroup.of 0 : TwoWords) * FreeGroup.of 1)⁻¹)

def nielsenBackward : TwoWords →* TwoWords :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then FreeGroup.of 0 else
    (FreeGroup.of 0 : TwoWords)⁻¹ * (FreeGroup.of 1)⁻¹)

theorem nielsen_backward_forward : nielsenBackward.comp nielsenForward = MonoidHom.id TwoWords := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [nielsenForward, nielsenBackward, MonoidHom.comp_apply, mul_assoc]

theorem nielsen_forward_backward : nielsenForward.comp nielsenBackward = MonoidHom.id TwoWords := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [nielsenForward, nielsenBackward, MonoidHom.comp_apply]

/-- Replace the second generator `b` by `(a*b)⁻¹`; the inverse replaces it
by `a⁻¹*b⁻¹`. This is the precise basis change dictated by the boundary loop. -/
def nielsenEquiv : TwoWords ≃* TwoWords where
  toFun := nielsenForward
  invFun := nielsenBackward
  left_inv w := congrArg (fun f : TwoWords →* TwoWords => f w) nielsen_backward_forward
  right_inv w := congrArg (fun f : TwoWords →* TwoWords => f w) nielsen_forward_backward
  map_mul' := nielsenForward.map_mul

@[simp] theorem nielsenEquiv_zero : nielsenEquiv (FreeGroup.of 0) = FreeGroup.of 0 := by
  simp [nielsenEquiv, nielsenForward]
@[simp] theorem nielsenEquiv_one : nielsenEquiv (FreeGroup.of 1) =
    ((FreeGroup.of 0 : TwoWords) * FreeGroup.of 1)⁻¹ := by
  simp [nielsenEquiv, nielsenForward]

end HGM.Extras.PuncturedSphere.Generation
