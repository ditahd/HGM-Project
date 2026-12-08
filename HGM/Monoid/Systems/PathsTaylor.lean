import HGM.Monoid.Systems.Paths
import HGM.Monoid.Systems.FunctionsSeries
import HGM.Monoid.Systems.FunctionsIdentitiesResolvent

/-! # Nonnegative forward Taylor coefficients of a positive reversible linear system

The nonnegative coefficients are observations along literal allowed paths.
Their series is identified with the actual rational function `W/(1+t)` by a
polynomial relation with constant denominator coefficient one, and with the
genuine scalar matrix resolvent. This is a necessary condition on positivity.
-/

noncomputable section

open Polynomial

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {S : System V}

/-- Each strictly forward shift is reached in the Y state by the first
C-to-Y shift followed by the actual number of Y-loop shifts. -/
theorem PathReached.forward_succ (S : System V) (n : ℕ) :
    PathReached S .Y ((S.X ^ (n + 1)) S.e) := by
  induction n with
  | zero => simpa using (PathReached.seed (S := S)).shiftC
  | succ n ih =>
      simpa only [pow_succ', LinearEquiv.mul_apply] using ih.shiftY

/-- Positivity on all allowed paths includes every forward observation,
with the empty path supplying index zero. -/
theorem PathPositive.forward_observation_nonnegative (hpos : PathPositive S) (n : ℕ) :
    0 ≤ S.c ((S.X ^ n) S.e) := by
  cases n with
  | zero => simpa using hpos .C S.e PathReached.seed
  | succ n => exact hpos .Y _ (PathReached.forward_succ S n)

theorem PathPositive.response_coeff_nonnegative (hpos : PathPositive S) (n : ℕ) :
    0 ≤ PowerSeries.coeff n S.response := by
  rw [RankOneSystem.coeff_response]
  exact hpos.forward_observation_nonnegative n

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- The uncancelled denominator of `W/(1+t)`, with constant coefficient one. -/
def responseTaylorDenominator (S : System V) : ℝ[X] :=
  (1 + Polynomial.X) * determinantPolynomial S.B.toLinearMap

@[simp] theorem responseTaylorDenominator_coeff_zero (S : System V) :
    (responseTaylorDenominator S).coeff 0 = 1 := by
  simp [responseTaylorDenominator, Polynomial.mul_coeff_zero]

/-- This is a fraction for the actual determinant-defined transfer function,
not a rational function attached to an arbitrary sequence. -/
theorem function_div_one_add_X_eq_fraction (S : System V) :
    function S / (1 + RatFunc.X) =
      algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial S.A.toLinearMap) /
        algebraMap ℝ[X] (RatFunc ℝ) (responseTaylorDenominator S) := by
  rw [function, div_div]
  congr 1
  simp [responseTaylorDenominator, mul_comm]

/-- The actual observed response is the formal expansion of that fraction. -/
theorem response_taylor_relation (S : System V) :
    (responseTaylorDenominator S : PowerSeries ℝ) * S.response =
      (determinantPolynomial S.A.toLinearMap : PowerSeries ℝ) := by
  rw [function_series_relation, RankOneSystem.transfer]
  simp only [responseTaylorDenominator, Polynomial.coe_mul, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
  ring

/-- Constant denominator coefficient one makes the expansion unique. -/
theorem response_taylor_unique (S : System V) (F : PowerSeries ℝ)
    (hF : (responseTaylorDenominator S : PowerSeries ℝ) * F =
      (determinantPolynomial S.A.toLinearMap : PowerSeries ℝ)) : F = S.response := by
  have hD : (responseTaylorDenominator S : PowerSeries ℝ) ≠ 0 := by
    intro hz
    have h := congrArg PowerSeries.constantCoeff hz
    simp only [Polynomial.constantCoeff_coe, responseTaylorDenominator_coeff_zero,
      map_zero, one_ne_zero] at h
  exact mul_left_cancel₀ hD (hF.trans (response_taylor_relation S).symm)

/-- The exact remark `rem:pos-taylor`: the actual rational response is the
observed matrix resolvent, and its uniquely determined formal Taylor series
has nonnegative coefficients at every nonnegative index. -/
theorem PathPositive.function_div_one_add_X_nonnegative_taylor
    (hpos : PathPositive S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    function S / (1 + RatFunc.X) = scalarResolvent b S ∧
      (responseTaylorDenominator S).coeff 0 = 1 ∧
      ∃! F : PowerSeries ℝ,
        (responseTaylorDenominator S : PowerSeries ℝ) * F =
          (determinantPolynomial S.A.toLinearMap : PowerSeries ℝ) ∧
        ∀ n : ℕ, 0 ≤ PowerSeries.coeff n F := by
  refine ⟨rationalResponse_eq_scalarResolvent b S,
    responseTaylorDenominator_coeff_zero S, S.response, ?_, ?_⟩
  · exact ⟨response_taylor_relation S, hpos.response_coeff_nonnegative⟩
  · intro F hF
    exact response_taylor_unique S F hF.1

end FiniteDimensional

end HGM.Reversible
