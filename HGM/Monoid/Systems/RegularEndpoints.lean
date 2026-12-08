import HGM.Monoid.Systems.RegularFraction
import HGM.Monoid.Systems.RationalRealization

/-!
# Regularity hypotheses and the two rational-function endpoints

The condition at `1` excludes a zero and permits a pole.  At `-1` the
distinguished factor `1+t` is compared with the reduced response denominator.
-/

noncomputable section
open Polynomial

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem one_add_ratFunc_X_ne_zero : (1 + RatFunc.X : RatFunc ℝ) ≠ 0 := by
  intro h
  have hp : (1 + Polynomial.X : Polynomial ℝ) = 0 := by
    apply RatFunc.algebraMap_injective ℝ
    simpa using h
  have hh := congrArg (fun p : Polynomial ℝ => p.coeff 0) hp
  simp at hh

/-- The reduced response presentation, before multiplying by `1+t`. -/
theorem function_eq_oneAdd_reducedResponse_fraction (S : System V) :
    function S =
      algebraMap ℝ[X] (RatFunc ℝ)
        ((1 + X) * (systemRationalFunction S).fraction.numerator) /
      algebraMap ℝ[X] (RatFunc ℝ) (systemRationalFunction S).fraction.denominator := by
  have hf := (systemRationalFunction S).fraction.fraction
  change algebraMap ℝ[X] (RatFunc ℝ) _ / algebraMap ℝ[X] (RatFunc ℝ) _ =
    function S / (1 + RatFunc.X) at hf
  rw [map_mul, map_add, map_one, RatFunc.algebraMap_X, mul_div_assoc, hf]
  exact (mul_div_cancel₀ (function S) one_add_ratFunc_X_ne_zero).symm

/-- The exact determinant identity for `A`, with the reduced response numerator. -/
theorem reduced_determinantPolynomial_A (S : System V) (hS : Reduced S) :
    determinantPolynomial S.A.toLinearMap =
      (1 + X) * (systemRationalFunction S).fraction.numerator := by
  exact determinantPolynomial_A_eq_of_response_fraction S _ _
    (systemRationalFunction S).fraction.denominator_ne_zero
    (function_eq_oneAdd_reducedResponse_fraction S) (reduced_responseDenominator S hS)

theorem standing_iff_function_endpoints (S : System V) (hS : Reduced S) :
    Standing S ↔ VanishesAt (function S) (-1) ∧ ¬ VanishesAt (function S) 1 := by
  let q := (systemRationalFunction S).fraction
  exact standing_iff_endpoints_of_response_fraction S hS q.numerator q.denominator
    q.denominator_ne_zero q.coprime (function_eq_oneAdd_reducedResponse_fraction S)
    (reduced_responseDenominator S hS)

theorem standing_iff_reduced_function_endpoints (S : System V) :
    Standing S ↔ Reduced S ∧ VanishesAt (function S) (-1) ∧
      ¬ VanishesAt (function S) 1 := by
  constructor
  · intro h
    exact ⟨h.reduced, (standing_iff_function_endpoints S h.reduced).mp h⟩
  · rintro ⟨hS, hneg, hone⟩
    exact (standing_iff_function_endpoints S hS).mpr ⟨hneg, hone⟩

theorem Standing.function_vanishes_neg_one {S : System V} (h : Standing S) :
    VanishesAt (function S) (-1) :=
  ((standing_iff_function_endpoints S h.reduced).mp h).1

theorem Standing.function_not_vanishes_one {S : System V} (h : Standing S) :
    ¬ VanishesAt (function S) 1 :=
  ((standing_iff_function_endpoints S h.reduced).mp h).2

end HGM.Reversible
