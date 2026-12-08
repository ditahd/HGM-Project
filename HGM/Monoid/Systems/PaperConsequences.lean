import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.TransferMinimality
import HGM.Monoid.Systems.FunctionsUnit
import HGM.Monoid.Triples.Examples
import HGM.Monoid.Triples.System

/-! # Explicit reducedness and elementary-response consequences for the paper

These statements use the actual bilateral observation map, the actual
one-dimensional group-unit system, and the actual affine sequence model.
No dimension-positivity or Standing assumption is added to reducedness.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Reducedness is exactly cyclicity of the distinguished point together
with injectivity of the actual bilateral observation map. -/
theorem reduced_iff_cyclic_and_observation_injective (S : System V) :
    Reduced S ↔ Companion.Cyclic S.X.toLinearMap S.e ∧
      Function.Injective S.observation := by
  change (Observation.reachable S.X S.e = ⊤ ∧ LinearMap.ker S.observation = ⊥) ↔
    (Companion.cyclicSpan S.X.toLinearMap S.e = ⊤ ∧ Function.Injective S.observation)
  rw [TransferMinimality.reachable_eq_forward, LinearMap.ker_eq_bot]

/-- The group-unit realization has response `1/(1+t)`, even though its
transfer function is one. This is the genuine rational response definition. -/
theorem rationalResponse_unitSystem :
    rationalResponse unitSystem = 1 / (1 + RatFunc.X) := by
  rw [rationalResponse, function_unitSystem]

private instance affineExampleFiniteDimensional : FiniteDimensional ℝ Examples.AffineSpace :=
  Triple.modelFiniteDimensional Examples.affineTriple

/-- The actual affine sequence system is the first lift of the elementary
triple, so its determinant-defined transfer function is exactly `L²`. -/
theorem function_affineSystem : function Examples.affineSystem = Triple.L ^ 2 := by
  change function Examples.affineTriple.system = Triple.L ^ 2
  rw [Triple.system_levelt_function]
  change Triple.elementary.lift.W = Triple.L ^ 2
  rw [Triple.lift_W, Triple.elementary_W, pow_two]

end HGM.Reversible
