import HGM.Extras.PuncturedSphere.PuncturedCoverCore
import HGM.Extras.PuncturedSphere.PuncturedCoverTransport
import Mathlib.Algebra.Group.End

/-! # The genuine covering monodromy and its overlap-transition action -/

noncomputable section

namespace HGM.PuncturedCoverSupport

/-- Conjugation of actual function endomorphisms by a coordinate equivalence. -/
def transportEnd {A B : Type*} (e : A ≃ B) : Function.End A →* Function.End B where
  toFun f b := e (f (e.symm b))
  map_one' := by funext b; exact e.apply_symm_apply b
  map_mul' f g := by
    funext b
    change e (f (g (e.symm b))) = e (f (e.symm (e (g (e.symm b)))))
    rw [e.symm_apply_apply]

end HGM.PuncturedCoverSupport

namespace HGM.Extras.PuncturedSphere.Covering

open CategoryTheory Generation HGM.PuncturedCoverSupport

@[simp] theorem core_indexAt (x : Space) : freeCoverCore.indexAt x = baseIndex x := rfl
@[simp] theorem core_coordinate (i j : Bool) (x : Space) (w : WordFiber) :
    freeCoverCore.coordChange i j x w = coordinate i j x w := rfl
@[simp] theorem core_baseSet (i : Bool) : freeCoverCore.baseSet i = baseSet i := rfl

theorem baseIndex_of_upper {x : Space} (hx : x ∈ Upper) : baseIndex x = false := by
  classical
  simp [baseIndex, hx]

theorem transitionLabel_base : transitionLabel basepoint = 1 :=
  transitionLabel_middle (by norm_num [basepoint, middleOverlap])

@[simp] theorem coordinate_upper_lower (x : Space) (w : WordFiber) :
    coordinate false true x w = ⟨transitionLabel x * w.value⟩ := by
  apply WordFiber.ext
  simp [coordinate, chartWeight]

@[simp] theorem coordinate_lower_upper_base (w : WordFiber) :
    coordinate true false basepoint w = w := by
  apply WordFiber.ext
  simp [coordinate, chartWeight, transitionLabel_base]

def baseWordEquiv : (projection ⁻¹' {basepoint}) ≃ Word :=
  (coverFiberEquiv basepoint).trans fiberWordEquiv

/-- This action is the existing covering-monodromy functor on the actual
fundamental group, prior to changing the fiber coordinates. -/
def rawMonodromy : PiOne →* Function.End (projection ⁻¹' {basepoint}) :=
  projection_isCovering.monodromyFunctor.mapEnd (FundamentalGroupoid.mk basepoint)

/-- The same genuine monodromy, expressed using the free-group fiber labels. -/
def monodromyEnd : PiOne →* Function.End Word :=
  (transportEnd baseWordEquiv).comp rawMonodromy

theorem monodromyEnd_apply (γ : PiOne) (w : Word) :
    monodromyEnd γ w = baseWordEquiv
      (projection_isCovering.monodromy (FundamentalGroup.toPath γ) (baseWordEquiv.symm w)) := rfl

theorem chartFiber_upper_base (w : Word) :
    chartFiberPoint freeCoverCore false basepoint ⟨w⟩ = baseWordEquiv.symm w := by
  apply Subtype.ext
  change chartPoint freeCoverCore false basepoint ⟨w⟩ = (⟨basepoint, ⟨w⟩⟩ : FreeCover)
  dsimp only [chartPoint]
  rw [core_indexAt, baseIndex_of_upper base_upper, core_coordinate, coordinate_self]

theorem chartFiber_lower_base (w : Word) :
    chartFiberPoint freeCoverCore true basepoint ⟨w⟩ = baseWordEquiv.symm w := by
  apply Subtype.ext
  change chartPoint freeCoverCore true basepoint ⟨w⟩ = (⟨basepoint, ⟨w⟩⟩ : FreeCover)
  dsimp only [chartPoint]
  rw [core_indexAt, baseIndex_of_upper base_upper, core_coordinate, coordinate_lower_upper_base]

/-- A transition loop follows the actual upper reference path and returns
along the actual lower reference path. Its monodromy is the gluing label. -/
theorem monodromyEnd_transition {x : Space} (hU : x ∈ Upper) (hL : x ∈ Lower)
    (w : Word) : monodromyEnd (Generation.transition hU hL) w = transitionLabel x * w := by
  have hc : chartFiberPoint freeCoverCore true x ⟨transitionLabel x * w⟩ =
      chartFiberPoint freeCoverCore false x ⟨w⟩ := by
    simpa only [core_coordinate, coordinate_upper_lower] using
      chartFiberPoint_change freeCoverCore false true x hU hL (⟨w⟩ : WordFiber)
  have hm : projection_isCovering.monodromy
      (Path.Homotopic.Quotient.mk ((upperRoute hU).trans (lowerRoute hL).symm))
      (baseWordEquiv.symm w) = baseWordEquiv.symm (transitionLabel x * w) := by
    rw [Path.Homotopic.Quotient.mk_trans, projection_isCovering.monodromy_trans_apply,
      ← chartFiber_upper_base w]
    rw [monodromy_chart freeCoverCore projection_isCovering false
      (upperRoute hU) (upperRoute_mem hU) (⟨w⟩ : WordFiber)]
    rw [← hc]
    rw [monodromy_chart freeCoverCore projection_isCovering true
      (lowerRoute hL).symm (fun t => lowerRoute_mem hL (unitInterval.symm t))
      (⟨transitionLabel x * w⟩ : WordFiber)]
    exact chartFiber_lower_base _
  rw [monodromyEnd_apply]
  change baseWordEquiv (projection_isCovering.monodromy
    (Path.Homotopic.Quotient.mk ((upperRoute hU).trans (lowerRoute hL).symm))
      (baseWordEquiv.symm w)) = _
  rw [hm]
  exact baseWordEquiv.apply_symm_apply _

/-- The regular left-translation representation, to compare against the
computed actual meridian monodromy. -/
def regularLeft : Word →* Function.End Word where
  toFun u v := u * v
  map_one' := by funext v; exact one_mul v
  map_mul' u v := by funext w; exact mul_assoc u v w

@[simp] theorem regularLeft_apply (u v : Word) : regularLeft u v = u * v := rfl

end HGM.Extras.PuncturedSphere.Covering
