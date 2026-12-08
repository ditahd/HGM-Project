import HGM.Monoid.Systems.RegularDeterminant
import HGM.Monoid.Systems.RegularEndpointsAlgebra

/-! # The endpoint criterion from a reduced response presentation -/

noncomputable section
open Polynomial

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem determinantPolynomial_A_eq_of_response_fraction (S : System V) (p q : ℝ[X])
    (hq : q ≠ 0)
    (hf : function S = algebraMap ℝ[X] (RatFunc ℝ) ((1 + X) * p) /
      algebraMap ℝ[X] (RatFunc ℝ) q)
    (hD : responseDenominator S = q) :
    determinantPolynomial S.A.toLinearMap = (1 + X) * p := by
  change algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial S.A.toLinearMap) /
      algebraMap ℝ[X] (RatFunc ℝ) (responseDenominator S) = _ at hf
  rw [hD] at hf
  apply RatFunc.algebraMap_injective ℝ
  exact (div_left_inj' (RatFunc.algebraMap_ne_zero hq)).mp hf

theorem standing_iff_endpoints_of_response_fraction (S : System V) (hS : Reduced S)
    (p q : ℝ[X]) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hf : function S = algebraMap ℝ[X] (RatFunc ℝ) ((1 + X) * p) /
      algebraMap ℝ[X] (RatFunc ℝ) q)
    (hD : responseDenominator S = q) :
    Standing S ↔ VanishesAt (function S) (-1) ∧ ¬ VanishesAt (function S) 1 := by
  have hneg := oneAddFraction_vanishes_neg_one_iff (function S) p q hq hcop hf
  have hone := oneAddFraction_vanishes_one_iff (function S) p q hq hcop hf
  have hA : (determinantPolynomial S.A.toLinearMap).eval 1 ≠ 0 ↔ p.eval 1 ≠ 0 := by
    rw [determinantPolynomial_A_eq_of_response_fraction S p q hq hf hD]
    simp
  rw [standing_iff_determinantPolynomial, hD, hA]
  rw [hneg, hone]
  exact and_iff_right hS

end HGM.Reversible
