import HGM.Monoid.Systems.Lifting
import HGM.Monoid.Systems.MorphismsTransport

/-! # Spectral conditions for the second lifting order -/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem rightLift_standing (S : System V) (hS : Standing S) :
    Standing (rightLift S) :=
  (rightLiftIso S hS).standing_iff.mpr (leftLift_standing S hS)

theorem secondLift_standing (S : System V) (hS : Standing S) :
    Standing (secondLift S) := rightLift_standing S hS

end HGM.Reversible
