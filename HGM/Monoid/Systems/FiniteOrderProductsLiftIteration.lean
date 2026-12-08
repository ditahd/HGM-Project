import HGM.Monoid.Systems.FiniteOrderProductsLift
import HGM.Monoid.Systems.LiftingIteration

/-! # Positivity of all subsequent literal lifts -/

namespace HGM.Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Every iterated lift of an ordinarily positive system is positive. -/
theorem iteratedFirstLift_pathPositive (S : System V) (hpos : PathPositive S) (r : ℕ) :
    PathPositive (iteratedFirstLift S r) := by
  induction r with
  | zero => exact hpos
  | succ r ih => exact leftLift_pathPositive _ ih

/-- Starting with a finite-order positive system, every positive-numbered lift
is ordinarily positive. -/
theorem phased_iteratedFirstLift_pathPositive (S : System V) (hν : S.ν = 1)
    {n : ℕ} (L : SymplecticPhasedTable S n) (r : ℕ) :
    PathPositive (iteratedFirstLift S (r+1)) := by
  induction r with
  | zero => exact (phasedLeftLift_positive S hν L).1
  | succ r ih => exact leftLift_pathPositive _ ih

/-- The complete positivity conclusion of `cor:phased-lifts`. -/
theorem phasedLifts (S : System V) (hStanding : Standing S) (hν : S.ν = 1)
    {n : ℕ} (L : SymplecticPhasedTable S n) :
    (∃ P : OrthogonalFiniteOrderTable (firstLift S) (2*n), P.Disjoint) ∧
      ∀ r : ℕ, PathPositive (iteratedFirstLift S (r+1)) := by
  exact ⟨⟨phasedLeftLiftTable S hν L hStanding,
    phasedLeftLiftTable_disjoint S hν L hStanding⟩,
    phased_iteratedFirstLift_pathPositive S hν L⟩

/-- The same corollary with finite-order positivity presented existentially. -/
theorem phasedPositive_lifts (S : System V) (hStanding : Standing S)
    (hphased : PhasedPositive S) :
    (∃ n : ℕ, ∃ P : OrthogonalFiniteOrderTable (firstLift S) (2*n), P.Disjoint) ∧
      ∀ r : ℕ, PathPositive (iteratedFirstLift S (r+1)) := by
  obtain ⟨hν, n, ⟨L⟩⟩ := hphased
  obtain ⟨⟨P, hP⟩, hp⟩ := phasedLifts S hStanding hν L
  exact ⟨⟨n, P, hP⟩, hp⟩

end HGM.Reversible
