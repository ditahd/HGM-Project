import HGM.Monoid.Systems.LiftingFunction
import HGM.Monoid.Systems.LiftingIteration
import HGM.Monoid.Systems.LiftingSecondIteration
import HGM.Monoid.Systems.OperationsFunctions

/-! # Rational functions of the full lifts and their iterates -/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem leftLift_function (S : System V) :
    function (leftLift S) = (1 + RatFunc.X) / (1 - RatFunc.X) * function S := by
  change function (coupled liftingSystem S) = _
  rw [function_coupled, liftingSystem_function]

theorem rightLift_function (S : System V) :
    function (rightLift S) = (1 + RatFunc.X) / (1 - RatFunc.X) * function S := by
  change function (coupled S liftingSystem) = _
  rw [function_coupled, liftingSystem_function]
  ring

theorem firstLift_function (S : System V) :
    function (firstLift S) = (1 + RatFunc.X) / (1 - RatFunc.X) * function S :=
  leftLift_function S

theorem secondLift_function (S : System V) :
    function (secondLift S) = (1 + RatFunc.X) / (1 - RatFunc.X) * function S :=
  rightLift_function S

theorem iteratedFirstLift_function (S : System V) (n : ℕ) :
    function (iteratedFirstLift S n) =
      ((1 + RatFunc.X) / (1 - RatFunc.X)) ^ n * function S := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedFirstLift_succ, firstLift_function, ih, pow_succ]
      ring

theorem iteratedSecondLift_function (S : System V) (n : ℕ) :
    function (iteratedSecondLift S n) =
      ((1 + RatFunc.X) / (1 - RatFunc.X)) ^ n * function S := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedSecondLift_succ, secondLift_function, ih, pow_succ]
      ring

end HGM.Reversible
