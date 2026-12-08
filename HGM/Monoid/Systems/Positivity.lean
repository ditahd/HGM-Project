import HGM.Monoid.Systems.PositivityEven
import HGM.Monoid.Systems.PathsOdd

/-! # Uniform path positivity is exactly the source paired table

The graph definition is independent of parity. The even paired signs come
from iteration, and the odd equivalence passes through the actual signed
group orbit. Odd disjointness is a separate condition on cone tables.
-/

namespace HGM.Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem pathPositive_iff_oddPaired (S : System V) (hν : S.ν = -1) :
    PathPositive S ↔ Nonempty (ConeSystems.OddPaired S.X.toLinearMap
      S.U.toLinearMap S.E.toLinearMap S.e S.c S.h) := by
  exact (pathPositive_iff_groupOrbit_of_odd S hν).trans
    (ConeSystems.rankOne_odd_positive_iff_paired S hν)

/-- Theorem `thm:path-positivity`, for the same typed graph in both cases. -/
theorem pathPositive_iff_pairedCertificate (S : System V) :
    PathPositive S ↔ PairedCertificate S := by
  constructor
  · intro hpos
    rcases S.ν_eq_one_or_neg_one with hν | hν
    · exact Or.inl ⟨hν, (pathPositive_iff_evenPaired S hν).mp hpos⟩
    · exact Or.inr ⟨hν, (pathPositive_iff_oddPaired S hν).mp hpos⟩
  · rintro (⟨hν, hP⟩ | ⟨hν, hP⟩)
    · exact (pathPositive_iff_evenPaired S hν).mpr hP
    · exact (pathPositive_iff_oddPaired S hν).mpr hP

end HGM.Reversible
