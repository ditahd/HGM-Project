import HGM.Extras.PuncturedSphere.PuncturedCoverAction
import HGM.Extras.PuncturedSphere.GenerationCircles

/-!
# Actual meridian monodromy and injectivity of the free-word map

The covering action is not an assumed action on words: it is the homotopy
monodromy of the discrete-fiber covering constructed from the two open charts.
The actual circle-to-transition homotopies identify its two generator actions.
Evaluation at the identity word then supplies a left inverse to the word map.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Covering

open Generation

theorem monodromyEnd_localZero (w : Word) :
    monodromyEnd localZeroClass w = FreeGroup.of 0 * w := by
  rw [← leftTransition_eq_localZero]
  change monodromyEnd (Generation.transition
    (left_subset_overlap leftPoint_mem).1 (left_subset_overlap leftPoint_mem).2) w = _
  rw [monodromyEnd_transition, transitionLabel_left leftPoint_mem]

theorem monodromyEnd_localOne_inv (w : Word) :
    monodromyEnd (localOneClass⁻¹) w = (FreeGroup.of 1)⁻¹ * w := by
  rw [← rightTransition_eq_localOne_inv]
  change monodromyEnd (Generation.transition
    (right_subset_overlap rightPoint_mem).1 (right_subset_overlap rightPoint_mem).2) w = _
  rw [monodromyEnd_transition, transitionLabel_right rightPoint_mem]

theorem monodromyEnd_localOne (w : Word) :
    monodromyEnd localOneClass w = FreeGroup.of 1 * w := by
  have hc : monodromyEnd (localOneClass⁻¹) (monodromyEnd localOneClass w) = w := by
    change (monodromyEnd (localOneClass⁻¹) * monodromyEnd localOneClass) w = w
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [monodromyEnd_localOne_inv] at hc
  have h := congrArg (fun v : Word => FreeGroup.of (1 : Fin 2) * v) hc
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h

/-- The computed actual covering monodromy of every free word is its
regular left translation. Equality on generators uses their actual circles. -/
theorem monodromyEnd_wordMap : monodromyEnd.comp wordMap = regularLeft := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · funext w
    change monodromyEnd (wordMap (FreeGroup.of (0 : Fin 2))) w = FreeGroup.of 0 * w
    rw [wordMap_zero]
    exact monodromyEnd_localZero w
  · funext w
    change monodromyEnd (wordMap (FreeGroup.of (1 : Fin 2))) w = FreeGroup.of 1 * w
    rw [wordMap_one]
    exact monodromyEnd_localOne w

end HGM.Extras.PuncturedSphere.Covering

namespace HGM.Extras.PuncturedSphere

/-- A left inverse obtained from the endpoint of an actual lifted loop.
Null-homotopic loops act trivially by the covering homotopy-lifting theorem. -/
theorem wordMap_leftInverse : Function.LeftInverse
    (fun γ : PiOne => Covering.monodromyEnd γ 1) wordMap := by
  intro w
  have h := DFunLike.congr_fun Covering.monodromyEnd_wordMap w
  have hw := congrFun h (1 : Covering.Word)
  simpa only [MonoidHom.comp_apply, Covering.regularLeft_apply, mul_one] using hw

/-- The actual twice-punctured-plane loop map from the free group is injective.
Surjectivity is the separately proved subdivision/generation argument. -/
theorem wordMap_injective : Function.Injective wordMap := wordMap_leftInverse.injective

end HGM.Extras.PuncturedSphere
