import HGM.Monoid.Triples.GeneralCore
import HGM.Monoid.OffCircle.Basic

/-! # The off-circle family fails literal uniform-path positivity

The analytic coefficient obstruction is already checked on the canonical
general-defect family. The exact graph/core bridge translates that result
to the current paper's positivity predicate in every dimension `d ≥ 3`.
-/

namespace HGM.Monoid.Triples

theorem offCircleTriple_not_generalPositive (d : ℕ) (hd : 3 ≤ d) :
    ¬ GeneralPositive (offCircleTriple d hd) := by
  intro hp
  exact offCircleTriple_not_positiveAdmissible d hd
    ((generalPositive_iff_positiveAdmissible _).mp hp)

theorem offCircle_family_obstruction (d : ℕ) (hd : 3 ≤ d) :
    Set.Infinite {n : ℕ |
      PowerSeries.coeff n (offCircleTriple d hd).responseSeries < 0} ∧
      ¬ GeneralPositive (offCircleTriple d hd) :=
  ⟨offCircleTriple_infinitely_many_negative_coefficients d hd,
    offCircleTriple_not_generalPositive d hd⟩

end HGM.Monoid.Triples
