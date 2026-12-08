import HGM.Monoid.Systems.FunctionsIdentitiesNormalization
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Exact comparison of rational transfer functions and observed series -/

noncomputable section
open Polynomial
namespace HGM.Reversible

/-- Equality of polynomial fractions is exactly the cross-product identity in
formal power series. This uses the actual rational-function field. -/
theorem fraction_eq_iff_series_cross (p q r s : ℝ[X]) (hq : q ≠ 0) (hs : s ≠ 0) :
    (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q =
      algebraMap ℝ[X] (RatFunc ℝ) r / algebraMap ℝ[X] (RatFunc ℝ) s) ↔
      (p : PowerSeries ℝ) * (s : PowerSeries ℝ) =
        (r : PowerSeries ℝ) * (q : PowerSeries ℝ) := by
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero hs),
    ← map_mul, ← map_mul]
  constructor
  · intro h
    have hp : p * s = r * q := RatFunc.algebraMap_injective ℝ h
    simpa using congrArg (fun a : ℝ[X] => (a : PowerSeries ℝ)) hp
  · intro h
    apply congrArg (algebraMap ℝ[X] (RatFunc ℝ))
    apply Polynomial.coe_injective (R := ℝ)
    simpa using h

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The polynomial transfer relation holds for each finite-dimensional system. -/
theorem function_series_relation (S : System V) :
    (determinantPolynomial S.A.toLinearMap : PowerSeries ℝ) =
      (determinantPolynomial S.B.toLinearMap : PowerSeries ℝ) * S.transfer := by
  classical
  exact transfer_det_series S (Module.finBasis ℝ V)

/-- A polynomial fraction for the actual resolvent response gives the
corresponding rational transfer function, without a realization assumption. -/
theorem function_eq_fraction_of_response_identity (S : System V) (P D : ℝ[X])
    (hD : D ≠ 0)
    (hseries : (D : PowerSeries ℝ) * S.response = (P : PowerSeries ℝ)) :
    function S =
      algebraMap ℝ[X] (RatFunc ℝ) ((1 + Polynomial.X) * P) /
        algebraMap ℝ[X] (RatFunc ℝ) D := by
  rw [function, fraction_eq_iff_series_cross _ _ _ _
    (determinantPolynomial_ne_zero S.B.toLinearMap) hD,
    function_series_relation S]
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [RankOneSystem.transfer]
  calc
    _ = (determinantPolynomial S.B.toLinearMap : PowerSeries ℝ) *
        (1 + PowerSeries.X) * ((D : PowerSeries ℝ) * S.response) := by ring
    _ = _ := by rw [hseries]; ring

/-- Two arbitrary finite-dimensional systems have the same rational Levelt
function exactly when their actual observed transfer series agree. -/
theorem function_eq_iff_transfer_eq (S : System V) (T : System W) :
    function S = function T ↔ S.transfer = T.transfer := by
  rw [function, function, fraction_eq_iff_series_cross _ _ _ _
    (determinantPolynomial_ne_zero S.B.toLinearMap)
    (determinantPolynomial_ne_zero T.B.toLinearMap),
    function_series_relation S, function_series_relation T]
  have hS : (determinantPolynomial S.B.toLinearMap : PowerSeries ℝ) ≠ 0 := by
    intro hz
    have h := congrArg (PowerSeries.coeff 0) hz
    simp at h
  have hT : (determinantPolynomial T.B.toLinearMap : PowerSeries ℝ) ≠ 0 := by
    intro hz
    have h := congrArg (PowerSeries.coeff 0) hz
    simp at h
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero hS hT)
    convert h using 1 <;> ring
  · intro h
    rw [h]
    ring

/-- The response series is also recovered uniquely from the transfer function. -/
theorem function_eq_iff_response_eq (S : System V) (T : System W) :
    function S = function T ↔ S.response = T.response := by
  rw [function_eq_iff_transfer_eq, RankOneSystem.transfer, RankOneSystem.transfer]
  have hfactor : (1 + PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    intro h
    have hh := congrArg (PowerSeries.constantCoeff) h
    simp at hh
  exact ⟨fun h => mul_left_cancel₀ hfactor h,
    fun h => congrArg (fun f : PowerSeries ℝ => (1 + PowerSeries.X) * f) h⟩

/-- The transfer function determines all bilateral distinguished observations,
including the negative-index terms. -/
theorem function_eq_iff_observation_eq (S : System V) (T : System W) :
    function S = function T ↔ S.observation S.e = T.observation T.e := by
  rw [function_eq_iff_response_eq]
  constructor
  · intro h
    apply Observation.observation_ext_forward S.X S.c S.e T.X T.c T.e
    intro n
    have hn := congrArg (PowerSeries.coeff n) h
    simpa using hn
  · intro h
    ext n
    have hn := congrFun h (n : ℤ)
    simpa using hn

end HGM.Reversible
