import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-! # The cyclic change to the one/infinity basis for the cone-point quotient -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

def cyclicLocalForward : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then FreeGroup.of 1 else
    ((FreeGroup.of 0 : FreeGroup (Fin 2)) * FreeGroup.of 1)⁻¹)

def cyclicLocalBackward : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then
    ((FreeGroup.of 0 : FreeGroup (Fin 2)) * FreeGroup.of 1)⁻¹ else FreeGroup.of 0)

theorem cyclicLocal_backward_forward :
    cyclicLocalBackward.comp cyclicLocalForward = MonoidHom.id (FreeGroup (Fin 2)) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [cyclicLocalForward, cyclicLocalBackward, MonoidHom.comp_apply]

theorem cyclicLocal_forward_backward :
    cyclicLocalForward.comp cyclicLocalBackward = MonoidHom.id (FreeGroup (Fin 2)) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [cyclicLocalForward, cyclicLocalBackward, MonoidHom.comp_apply, mul_assoc]

/-- For three positive local loops with product one, cyclically replace
the finite-local pair `(a,b)` by `(b,(a*b)⁻¹)`. -/
def cyclicLocalEquiv : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) where
  toFun := cyclicLocalForward
  invFun := cyclicLocalBackward
  left_inv w := congrArg (fun f : FreeGroup (Fin 2) →* FreeGroup (Fin 2) => f w)
    cyclicLocal_backward_forward
  right_inv w := congrArg (fun f : FreeGroup (Fin 2) →* FreeGroup (Fin 2) => f w)
    cyclicLocal_forward_backward
  map_mul' := cyclicLocalForward.map_mul

@[simp] theorem cyclicLocalEquiv_zero : cyclicLocalEquiv (FreeGroup.of 0) = FreeGroup.of 1 := by
  simp [cyclicLocalEquiv, cyclicLocalForward]
@[simp] theorem cyclicLocalEquiv_one : cyclicLocalEquiv (FreeGroup.of 1) =
    ((FreeGroup.of 0 : FreeGroup (Fin 2)) * FreeGroup.of 1)⁻¹ := by
  simp [cyclicLocalEquiv, cyclicLocalForward]

end HGM.Extras.PuncturedSphere.Generation
