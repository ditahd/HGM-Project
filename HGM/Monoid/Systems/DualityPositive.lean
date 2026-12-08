import HGM.Monoid.Systems.DualityPerron
import HGM.Monoid.Systems.Positivity
import HGM.Monoid.Systems.PathsTransport

/-! # Positivity and the Standing Hypothesis under generic Levelt duality -/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- One direction of duality needs only the original shift's unit-circle spectrum. -/
theorem dual_pathPositive_forward (S : System V) (hred : Reduced S)
    (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1)
    (hroots : UnitCircle.UnitCircleRoots S.X.toLinearMap.charpoly)
    (hpos : PathPositive S) : PathPositive (dual S hred h1) := by
  rcases S.ν_eq_one_or_neg_one with hν | hν
  · apply (pathPositive_iff_evenPaired (dual S hred h1) (by simpa only [dual_type] using hν)).mpr
    obtain ⟨P⟩ := (pathPositive_iff_evenPaired S hν).mp hpos
    exact evenPaired_dual S hred h1 hν hroots P
  · apply (pathPositive_iff_groupOrbit_of_odd (dual S hred h1)
      (by simpa only [dual_type] using hν)).mpr
    apply (dual S hred h1).positiveOdd_iff_groupOrbit.mp
    apply positiveOdd_dual S hred h1 hroots
    apply S.positiveOdd_iff_groupOrbit.mpr
    exact (pathPositive_iff_groupOrbit_of_odd S hν).mp hpos

/-- `thm:levelt-duality`: actual path positivity is unchanged by duality. -/
theorem dual_pathPositive_iff (S : System V) (hstanding : Standing S)
    (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1)
    (hXroots : UnitCircle.UnitCircleRoots S.X.toLinearMap.charpoly)
    (hAroots : UnitCircle.UnitCircleRoots S.A.toLinearMap.charpoly) :
    PathPositive S ↔ PathPositive (dual S hstanding.reduced h1) := by
  constructor
  · exact dual_pathPositive_forward S hstanding.reduced h1 hXroots
  · intro hpos
    have hdual := (dual_standing S hstanding.reduced h1 hstanding).reduced
    have h := dual_pathPositive_forward (dual S hstanding.reduced h1) hdual
      (dual_hasEigenvalue_one S hstanding.reduced h1) hAroots hpos
    exact (dualInvolutionIso S hstanding.reduced h1 hdual).pathPositive_iff.mp h

/-- The Standing and positivity conclusions of duality in one statement. -/
theorem duality (S : System V) (hstanding : Standing S)
    (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1)
    (hXroots : UnitCircle.UnitCircleRoots S.X.toLinearMap.charpoly)
    (hAroots : UnitCircle.UnitCircleRoots S.A.toLinearMap.charpoly) :
    Standing (dual S hstanding.reduced h1) ∧
      (PathPositive S ↔ PathPositive (dual S hstanding.reduced h1)) :=
  ⟨dual_standing S hstanding.reduced h1 hstanding,
    dual_pathPositive_iff S hstanding h1 hXroots hAroots⟩

end HGM.Reversible
