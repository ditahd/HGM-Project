import HGM.Monoid.Systems.FiniteOrderProductsLiftIteration
import HGM.Monoid.Systems.LiftingSecondIteration
import HGM.Monoid.Systems.PathsTransport

/-! # Positivity for the other ordering of the lifting factor -/

namespace HGM.Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The other literal lifting order is positive by its actual Levelt
isomorphism with the first order. -/
theorem rightLift_pathPositive (S : System V) (hStanding : Standing S)
    (hpos : PathPositive S) : PathPositive (rightLift S) :=
  (rightLiftIso S hStanding).pathPositive_iff.mpr (leftLift_pathPositive S hpos)

theorem iteratedSecondLift_pathPositive (S : System V) (hStanding : Standing S)
    (hpos : PathPositive S) (r : ℕ) : PathPositive (iteratedSecondLift S r) := by
  induction r with
  | zero => exact hpos
  | succ r ih =>
      exact rightLift_pathPositive _ (iteratedSecondLift_standing S hStanding r) ih

/-- The first lift of a finite-order positive system is positive in the other
ordering as well. -/
theorem phasedRightLift_positive (S : System V) (hStanding : Standing S)
    (hν : S.ν = 1) {n : ℕ} (L : SymplecticPhasedTable S n) :
    PathPositive (rightLift S) :=
  (rightLiftIso S hStanding).pathPositive_iff.mpr (phasedLeftLift_positive S hν L).1

theorem phased_iteratedSecondLift_pathPositive (S : System V)
    (hStanding : Standing S) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (r : ℕ) :
    PathPositive (iteratedSecondLift S (r+1)) := by
  induction r with
  | zero => exact phasedRightLift_positive S hStanding hν L
  | succ r ih =>
      exact rightLift_pathPositive _ (iteratedSecondLift_standing S hStanding (r+1)) ih

/-- After the first lift of a finite-order positive system, arbitrarily many
lifts in the other order remain positive. -/
theorem phased_subsequentSecondLifts_pathPositive (S : System V)
    (hStanding : Standing S) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (r : ℕ) :
    PathPositive (iteratedSecondLift (firstLift S) r) :=
  iteratedSecondLift_pathPositive _ (firstLift_standing S hStanding)
    (phasedLeftLift_positive S hν L).1 r

end HGM.Reversible
