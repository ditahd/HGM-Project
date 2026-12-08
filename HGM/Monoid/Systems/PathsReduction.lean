import HGM.Monoid.Systems.PathsTransport
import HGM.Monoid.Systems.OperationsObservation
import HGM.Monoid.Systems.Positivity

/-!
# Positivity and paired tables under reachable reduction

The two actual morphisms are inclusion of the reachable subsystem and its
observation map to the reduction. Cone transport is restriction followed
by linear image, precisely `σ(C ∩ V_e)` and `σ(Y ∩ V_e)`.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem pathPositive_iff_reachableSystem (S : System V) :
    PathPositive S ↔ PathPositive (reachableSystem S) :=
  (reachableInclusion S).pathPositive_iff.symm

/-- Corollary `cor:positivity-reduction`, without spectral assumptions. -/
theorem pathPositive_iff_reduced (S : System V) :
    PathPositive S ↔ PathPositive S.reduced :=
  (pathPositive_iff_reachableSystem S).trans (observationHom S).pathPositive_iff

/-- The even reduced table has the actual images of the restricted cones. -/
def evenPairedReduction (S : System V)
    (P : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) :
    ConeSystems.EvenPaired S.reduced.X.toLinearMap S.reduced.U.toLinearMap
      S.reduced.E.toLinearMap S.reduced.e S.reduced.c S.reduced.h S.reduced.φ :=
  ObservationCones.evenDescent S P

/-- The odd reversal equality, as well as all signs and transitions, descends. -/
def oddPairedReduction (S : System V)
    (P : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) :
    ConeSystems.OddPaired S.reduced.X.toLinearMap S.reduced.U.toLinearMap
      S.reduced.E.toLinearMap S.reduced.e S.reduced.c S.reduced.h :=
  ObservationCones.oddDescent S P

theorem mem_evenPairedReduction_C (S : System V)
    (P : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) (a : S.observedReachable) :
    a ∈ (evenPairedReduction S P).C ↔
      ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.C ∧ S.toReduced ⟨v, hv⟩ = a :=
  ObservationCones.mem_evenDescent_C S P a

theorem mem_evenPairedReduction_Y (S : System V)
    (P : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) (a : S.observedReachable) :
    a ∈ (evenPairedReduction S P).Y ↔
      ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.Y ∧ S.toReduced ⟨v, hv⟩ = a :=
  ObservationCones.mem_evenDescent_Y S P a

theorem mem_oddPairedReduction_C (S : System V)
    (P : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (a : S.observedReachable) :
    a ∈ (oddPairedReduction S P).C ↔
      ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.C ∧ S.toReduced ⟨v, hv⟩ = a :=
  ObservationCones.mem_oddDescent_C S P a

theorem mem_oddPairedReduction_Y (S : System V)
    (P : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (a : S.observedReachable) :
    a ∈ (oddPairedReduction S P).Y ↔
      ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.Y ∧ S.toReduced ⟨v, hv⟩ = a :=
  ObservationCones.mem_oddDescent_Y S P a

/-- Corollary `cor:table-transport`; disjointness is not asserted. -/
theorem PairedCertificate.reduced {S : System V} (hP : PairedCertificate S) :
    PairedCertificate S.reduced := by
  have htype : S.ν = S.reduced.ν :=
    (reachableInclusion S).map_type.symm.trans (observationHom S).map_type
  rcases hP with ⟨hν, ⟨P⟩⟩ | ⟨hν, ⟨P⟩⟩
  · exact Or.inl ⟨htype.symm.trans hν, ⟨evenPairedReduction S P⟩⟩
  · exact Or.inr ⟨htype.symm.trans hν, ⟨oddPairedReduction S P⟩⟩

section FiniteDimensional

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- A source table proves positivity of the actual reduction, without choosing
a norm on its observed-reachable realization. -/
theorem PairedCertificate.pathPositive_reduced {S : System W}
    (hP : PairedCertificate S) : PathPositive S.reduced :=
  (pathPositive_iff_reduced S).mp ((pathPositive_iff_pairedCertificate S).mpr hP)

end FiniteDimensional

end HGM.Reversible
