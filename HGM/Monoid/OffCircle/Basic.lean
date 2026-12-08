import HGM.Monoid.OffCircle.Root
import HGM.Monoid.OffCircle.Evaluation
import HGM.Monoid.OffCircle.Geometric
import HGM.Monoid.OffCircle.Canonical
import HGM.Core.Reversible.Positivity

/-!
# The all-dimensional off-circle obstruction

This proves the full assertion of `rem:off-circle`: the general-defect family
`(1, X² - 3X + 1, d)` is not positive for every `d ≥ 3`, and its response has
infinitely many negative Taylor coefficients.  The proof uses the exact
quadratic coefficient recurrence and absolutely convergent geometric series,
rather than an assumed analytic continuation criterion.
-/

noncomputable section
namespace HGM.Monoid.Triples

/-- An eventually nonnegative response would converge at the negative root of
its quadratic denominator.  Evaluation there contradicts the positive value
of `(1+t)^(k+1)/(1-t)^k`. -/
theorem offCircle_response_not_eventually_nonnegative (k : ℕ)
    (F : PowerSeries ℝ)
    (hF : (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * F =
      offCircleNumeratorSeries k) :
    ¬ ∃ N, ∀ n ≥ N, 0 ≤ PowerSeries.coeff n F := by
  obtain ⟨h0, h1, hrec⟩ :=
    quadratic_series_coefficients F (offCircleNumeratorSeries k) hF
  apply quadratic_not_eventually_nonnegative offCircleRoot hrec h0 h1
    offCircleRoot_quadratic
    (offCircleNumerator_weighted_summable k offCircleRoot_abs_lt_one)
    (offCircleNumerator_absSummable k offCircleRoot_abs_lt_one).summable
  exact ne_of_gt (offCircleNumerator_sum_pos k offCircleRoot_abs_lt_one)

/-- The canonical triple's response is `W/(1+t)` in the manuscript. -/
theorem offCircleTriple_response_not_eventually_nonnegative
    (d : ℕ) (hd : 3 ≤ d) :
    ¬ ∃ N, ∀ n ≥ N,
      0 ≤ PowerSeries.coeff n (offCircleTriple d hd).responseSeries := by
  apply offCircle_response_not_eventually_nonnegative (d - 2)
  exact offCircleTriple_response_quadratic d hd

/-- Negative Taylor coefficients occur arbitrarily late, for every dimension
in the family, rather than merely in a checked finite prefix. -/
theorem offCircleTriple_arbitrarily_late_negative_coefficients
    (d : ℕ) (hd : 3 ≤ d) (N : ℕ) :
    ∃ n ≥ N, PowerSeries.coeff n (offCircleTriple d hd).responseSeries < 0 :=
  arbitrarily_late_negative_of_not_eventually_nonnegative
    (offCircleTriple_response_not_eventually_nonnegative d hd) N

/-- The stronger Taylor coefficient assertion in `rem:off-circle`. -/
theorem offCircleTriple_infinitely_many_negative_coefficients
    (d : ℕ) (hd : 3 ≤ d) :
    Set.Infinite {n : ℕ |
      PowerSeries.coeff n (offCircleTriple d hd).responseSeries < 0} :=
  infinite_negative_of_not_eventually_nonnegative
    (offCircleTriple_response_not_eventually_nonnegative d hd)

theorem offCircleTriple_not_positiveAdmissible (d : ℕ) (hd : 3 ≤ d) :
    ¬ (offCircleTriple d hd).PositiveAdmissible := by
  intro hp
  obtain ⟨n, _, hneg⟩ :=
    offCircleTriple_arbitrarily_late_negative_coefficients d hd 0
  rw [offCircleTriple_coeff_response] at hneg
  exact (not_lt_of_ge
    ((offCircleTriple d hd).positiveAdmissible_forward_nonnegative hp n)) hneg

/-- The source's all-dimensional nonpositivity result, using the old general
defect notion of positivity (which also includes positive bases). -/
theorem offCircleTriple_not_positive (d : ℕ) (hd : 3 ≤ d) :
    ¬ (offCircleTriple d hd).Positive := by
  intro hp
  rcases hp with hp | hp
  · exact offCircleTriple_not_positiveAdmissible d hd hp
  · exact offCircleTriple_not_base d hd hp.1

end HGM.Monoid.Triples
