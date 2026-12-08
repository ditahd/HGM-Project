import HGM.Monoid.Triples.ProductExamples
import HGM.Core.FormalSeries

/-! # Nonnegative forward coefficients do not imply positivity

The concrete triple `(Phi3,Phi6^2,6)` from `rem:pos-taylor` has an
everywhere nonnegative forward sequence, although it is not positive.
The proof uses its entire response series, a polynomial with natural
coefficients times the square of the geometric series in `t^3`.
-/

noncomputable section

namespace HGM.ProductExamples

open PowerSeries

/-- The positive numerator of the exact response of the counterexample. -/
def thresholdPositiveNumerator : Polynomial ℕ :=
  1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
    2 * Polynomial.X ^ 4 + Polynomial.X ^ 5

theorem thresholdExample_numerator_natSeries :
    (thresholdExample.responseNumerator : ℝ⟦X⟧) =
      FormalSeries.natSeries thresholdPositiveNumerator := by
  apply congrArg (fun P : Polynomial ℝ => (P : ℝ⟦X⟧))
  rw [thresholdExample_numerator]
  simp [thresholdPositiveNumerator]
  ring

/-- The complete identity
`E(t)=(1+2t+t^2+t^3+2t^4+t^5)/(1-t^3)^2`. -/
theorem thresholdExample_response_geometric :
    thresholdExample.responseSeries =
      FormalSeries.natSeries thresholdPositiveNumerator *
        FormalSeries.geom 3 (by norm_num) ^ 2 := by
  have hD : (thresholdExample.delta : ℝ⟦X⟧) ≠ 0 := by
    intro hz
    have hh := congrArg constantCoeff hz
    simp at hh
  have hInv : (thresholdExample.delta : ℝ⟦X⟧)⁻¹ =
      FormalSeries.geom 3 (by norm_num) ^ 2 := by
    apply mul_right_cancel₀ hD
    rw [PowerSeries.inv_mul_cancel _ (by simp), thresholdExample_delta]
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
    rw [← mul_pow, FormalSeries.geom_mul]
    simp
  rw [Triple.responseSeries, hInv, thresholdExample_numerator_natSeries]

/-- Every coefficient is nonnegative, with no restriction on the index. -/
theorem thresholdExample_response_nonnegative :
    FormalSeries.CoeffNonnegative thresholdExample.responseSeries := by
  rw [thresholdExample_response_geometric]
  have hg := FormalSeries.geom_nonnegative 3 (by norm_num)
  exact (FormalSeries.natSeries_nonnegative thresholdPositiveNumerator).mul
    (by simpa only [pow_two] using hg.mul hg)

/-- All forward observations of the actual triple are nonnegative. -/
theorem thresholdExample_forward_nonnegative (n : ℕ) :
    0 ≤ thresholdExample.e n := by
  have hn := thresholdExample_response_nonnegative n
  rw [← thresholdExample.system_response, RankOneSystem.coeff_response,
    thresholdExample.system_c_pow] at hn
  exact hn

/-- The counterexample is admissible, rather than a base. -/
theorem thresholdExample_admissible : thresholdExample.Admissible := by
  change 0 < 6 - thresholdExample.q.poly.natDegree
  norm_num

/-- The explicit necessity-versus-sufficiency counterexample in
`rem:pos-taylor`. -/
theorem thresholdExample_forward_nonnegative_not_positive :
    (∀ n : ℕ, 0 ≤ thresholdExample.e n) ∧ ¬ thresholdExample.Positive :=
  ⟨thresholdExample_forward_nonnegative, thresholdExample_not_positive⟩

/-- Nonnegativity of the entire forward sequence is insufficient for
positivity of a triple. -/
theorem forward_nonnegative_not_sufficient :
    ∃ T : Triple, T.Admissible ∧ (∀ n : ℕ, 0 ≤ T.e n) ∧ ¬ T.Positive :=
  ⟨thresholdExample, thresholdExample_admissible,
    thresholdExample_forward_nonnegative_not_positive⟩

end HGM.ProductExamples
