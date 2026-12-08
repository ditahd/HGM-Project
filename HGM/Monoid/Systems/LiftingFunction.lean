import HGM.Monoid.Systems.Lifting
import HGM.Monoid.Systems.FunctionsSeries

/-! # The rational function of the scalar lifting factor -/

noncomputable section
open Polynomial

namespace HGM.Reversible

theorem liftingSystem_function :
    function liftingSystem = (1 + RatFunc.X) / (1 - RatFunc.X) := by
  have hD : (1 - Polynomial.X : ℝ[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp at hc
  have h := function_eq_fraction_of_response_identity liftingSystem 1
    (1 - Polynomial.X) hD (by
      simpa only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] using
        liftingSystem_response_identity)
  simpa only [mul_one, map_add, map_sub, map_one, RatFunc.algebraMap_X] using h

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem rightLift_function_eq_leftLift (S : System V) :
    function (rightLift S) = function (leftLift S) :=
  (function_eq_iff_response_eq _ _).mpr (rightLift_response S)

end HGM.Reversible
