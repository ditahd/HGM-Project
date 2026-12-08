import HGM.Core.FormalSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Evaluation of the numerator series in the off-circle example.

The argument uses absolutely convergent real series and their Cauchy product;
it does not appeal to a singularity theorem for nonnegative power series.
-/

noncomputable section
namespace HGM.Monoid.Triples
open PowerSeries
open scoped BigOperators

/-- Absolute convergence of a real formal power series at a real argument. -/
def SeriesAbsSummableAt (S : ℝ⟦X⟧) (r : ℝ) : Prop :=
  Summable (fun n : ℕ => ‖coeff n S * r ^ n‖)

/-- Evaluation by the coefficient sum, used only with convergence hypotheses. -/
def seriesSumAt (S : ℝ⟦X⟧) (r : ℝ) : ℝ :=
  ∑' n : ℕ, coeff n S * r ^ n

theorem SeriesAbsSummableAt.summable {S : ℝ⟦X⟧} {r : ℝ}
    (h : SeriesAbsSummableAt S r) : Summable (fun n => coeff n S * r ^ n) :=
  h.of_norm

private theorem weighted_coeff_mul (S T : ℝ⟦X⟧) (r : ℝ) (n : ℕ) :
    coeff n (S * T) * r ^ n =
      ∑ p ∈ Finset.antidiagonal n,
        (coeff p.1 S * r ^ p.1) * (coeff p.2 T * r ^ p.2) := by
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

theorem SeriesAbsSummableAt.mul {S T : ℝ⟦X⟧} {r : ℝ}
    (hS : SeriesAbsSummableAt S r) (hT : SeriesAbsSummableAt T r) :
    SeriesAbsSummableAt (S * T) r := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hS hT
  simpa only [SeriesAbsSummableAt, ← weighted_coeff_mul] using h

theorem seriesSumAt_mul {S T : ℝ⟦X⟧} {r : ℝ}
    (hS : SeriesAbsSummableAt S r) (hT : SeriesAbsSummableAt T r) :
    seriesSumAt (S * T) r = seriesSumAt S r * seriesSumAt T r := by
  symm
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hS hT
  simpa only [seriesSumAt, ← weighted_coeff_mul] using h

theorem seriesAbsSummableAt_one (r : ℝ) : SeriesAbsSummableAt 1 r := by
  have heq : (fun n : ℕ => coeff n (1 : ℝ⟦X⟧) * r ^ n) =
      (fun n => if n = 0 then (1 : ℝ) else 0) := by
    funext n
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.norm.congr
  intro n
  rw [congrFun heq n]

@[simp] theorem seriesSumAt_one (r : ℝ) : seriesSumAt 1 r = 1 := by
  simp [seriesSumAt, coeff_one]

theorem SeriesAbsSummableAt.pow {S : ℝ⟦X⟧} {r : ℝ}
    (hS : SeriesAbsSummableAt S r) (k : ℕ) : SeriesAbsSummableAt (S ^ k) r := by
  induction k with
  | zero => simpa using seriesAbsSummableAt_one r
  | succ k ih => simpa only [pow_succ] using ih.mul hS

theorem seriesSumAt_pow {S : ℝ⟦X⟧} {r : ℝ}
    (hS : SeriesAbsSummableAt S r) (k : ℕ) :
    seriesSumAt (S ^ k) r = seriesSumAt S r ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, seriesSumAt_mul (hS.pow k) hS, ih, pow_succ]

theorem seriesAbsSummableAt_geometric {r : ℝ} (hr : |r| < 1) :
    SeriesAbsSummableAt HGM.FormalSeries.geometric r := by
  simpa only [SeriesAbsSummableAt, HGM.FormalSeries.coeff_geometric, one_mul,
    norm_pow, Real.norm_eq_abs] using
      (summable_geometric_of_abs_lt_one (r := |r|) (by simpa using hr))

theorem seriesSumAt_geometric {r : ℝ} (hr : |r| < 1) :
    seriesSumAt HGM.FormalSeries.geometric r = (1 - r)⁻¹ := by
  simpa only [seriesSumAt, HGM.FormalSeries.coeff_geometric, one_mul] using
    tsum_geometric_of_abs_lt_one hr

theorem seriesAbsSummableAt_one_add_X (r : ℝ) :
    SeriesAbsSummableAt (1 + X) r := by
  have h0 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  have h1 : Summable (fun n : ℕ => if n = 1 then r else 0) :=
    (hasSum_ite_eq 1 r).summable
  have heq : (fun n : ℕ => coeff n (1 + X : ℝ⟦X⟧) * r ^ n) =
      (fun n => (if n = 0 then (1 : ℝ) else 0) + (if n = 1 then r else 0)) := by
    funext n
    simp only [map_add, coeff_one, coeff_X]
    split_ifs <;> simp_all
  apply (h0.add h1).norm.congr
  intro n
  rw [congrFun heq n]

theorem seriesSumAt_one_add_X (r : ℝ) : seriesSumAt (1 + X) r = 1 + r := by
  have h0 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  have h1 : Summable (fun n : ℕ => if n = 1 then r else 0) :=
    (hasSum_ite_eq 1 r).summable
  have heq : (fun n : ℕ => coeff n (1 + X : ℝ⟦X⟧) * r ^ n) =
      (fun n => (if n = 0 then (1 : ℝ) else 0) + (if n = 1 then r else 0)) := by
    funext n
    simp only [map_add, coeff_one, coeff_X]
    split_ifs <;> simp_all
  simp only [seriesSumAt, heq, h0.tsum_add h1, tsum_ite_eq]

/-- The series `(1+t)^(k+1)/(1-t)^k`. -/
def offCircleNumeratorSeries (k : ℕ) : ℝ⟦X⟧ :=
  (1 + X) ^ (k + 1) * HGM.FormalSeries.geometric ^ k

theorem offCircleNumerator_absSummable (k : ℕ) {r : ℝ} (hr : |r| < 1) :
    SeriesAbsSummableAt (offCircleNumeratorSeries k) r :=
  ((seriesAbsSummableAt_one_add_X r).pow (k + 1)).mul
    ((seriesAbsSummableAt_geometric hr).pow k)

theorem offCircleNumerator_weighted_summable (k : ℕ) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n => coeff n (offCircleNumeratorSeries k) * |r| ^ n) :=
  (offCircleNumerator_absSummable k (r := |r|) (by simpa using hr)).summable

theorem offCircleNumerator_mul_one_sub (k : ℕ) :
    offCircleNumeratorSeries k * (1 - X) ^ k = (1 + X) ^ (k + 1) := by
  rw [offCircleNumeratorSeries, mul_assoc, ← mul_pow,
    HGM.FormalSeries.geometric_mul_one_sub_X, one_pow, mul_one]

theorem offCircleNumerator_sum (k : ℕ) {r : ℝ} (hr : |r| < 1) :
    seriesSumAt (offCircleNumeratorSeries k) r =
      (1 + r) ^ (k + 1) / (1 - r) ^ k := by
  rw [offCircleNumeratorSeries,
    seriesSumAt_mul ((seriesAbsSummableAt_one_add_X r).pow (k + 1))
      ((seriesAbsSummableAt_geometric hr).pow k),
    seriesSumAt_pow (seriesAbsSummableAt_one_add_X r),
    seriesSumAt_pow (seriesAbsSummableAt_geometric hr),
    seriesSumAt_one_add_X, seriesSumAt_geometric hr, inv_pow, div_eq_mul_inv]

theorem offCircleNumerator_sum_pos (k : ℕ) {r : ℝ} (hr : |r| < 1) :
    0 < seriesSumAt (offCircleNumeratorSeries k) r := by
  rw [offCircleNumerator_sum k hr]
  have hr' := abs_lt.mp hr
  exact div_pos (pow_pos (by linarith : 0 < 1 + r) _) (pow_pos (by linarith : 0 < 1 - r) _)

end HGM.Monoid.Triples
