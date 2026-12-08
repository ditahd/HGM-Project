import HGM.Core.FormalSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The negative quadratic root in the off-circle example

The root and coefficient identities used in `rem:off-circle` are algebraic.
The later convergence argument needs no assertion about analytic continuation.
-/

noncomputable section
namespace HGM.Monoid.Triples

/-- The root of `1 + 3t + t²` lying strictly between `-1` and `0`. -/
def offCircleRoot : ℝ := (Real.sqrt 5 - 3) / 2

theorem offCircleRoot_gt_neg_one : -1 < offCircleRoot := by
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  dsimp [offCircleRoot]
  nlinarith

theorem offCircleRoot_neg : offCircleRoot < 0 := by
  have hs := Real.sqrt_nonneg (5 : ℝ)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  dsimp [offCircleRoot]
  nlinarith

theorem offCircleRoot_abs_lt_one : |offCircleRoot| < 1 := by
  rw [abs_of_neg offCircleRoot_neg]
  linarith [offCircleRoot_gt_neg_one]

theorem offCircleRoot_quadratic : 1 + 3 * offCircleRoot + offCircleRoot ^ 2 = 0 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  dsimp [offCircleRoot]
  nlinarith

/-- Multiplication by the quadratic denominator gives the initial conditions
and the three-term coefficient recurrence, including the two boundary terms. -/
theorem quadratic_series_coefficients (F H : PowerSeries ℝ)
    (h : (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * F = H) :
    PowerSeries.coeff 0 F = PowerSeries.coeff 0 H ∧
    PowerSeries.coeff 1 F + 3 * PowerSeries.coeff 0 F = PowerSeries.coeff 1 H ∧
    ∀ n : ℕ, PowerSeries.coeff (n + 2) F + 3 * PowerSeries.coeff (n + 1) F +
      PowerSeries.coeff n F = PowerSeries.coeff (n + 2) H := by
  have hexpand : (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * F =
      F + (PowerSeries.X * F + PowerSeries.X * F + PowerSeries.X * F) +
        PowerSeries.X * (PowerSeries.X * F) := by ring
  rw [hexpand] at h
  refine ⟨?_, ?_, ?_⟩
  · have hc := congrArg (PowerSeries.coeff 0) h
    simpa only [map_add, PowerSeries.coeff_zero_X_mul, add_zero] using hc
  · have hc := congrArg (PowerSeries.coeff 1) h
    simp only [map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, add_zero] at hc
    linarith
  · intro n
    have hc := congrArg (PowerSeries.coeff (n + 2)) h
    simp only [map_add, PowerSeries.coeff_succ_X_mul] at hc
    linarith

end HGM.Monoid.Triples
