import HGM.Monoid.Systems.FunctionsIdentitiesReciprocity

/-! # The full reciprocal rational-function class and its response -/

noncomputable section
open Polynomial
namespace HGM.Reversible

namespace RationalFunction

/-- The rational resolvent response associated with an admissible function. -/
def response (W : RationalFunction) : RatFunc ℝ := W.val / (1 + RatFunc.X)

/-- Reciprocity in response coordinates is the identity used at the two-sided
recurrence seam. -/
theorem response_reciprocal (W : RationalFunction) :
    invertSubstitution W.response = RatFunc.C W.ν * RatFunc.X * W.response := by
  have hx : (RatFunc.X : RatFunc ℝ) ≠ 0 := RatFunc.X_ne_zero
  have hden : (1 + (RatFunc.X : RatFunc ℝ)⁻¹) = (1 + RatFunc.X) / RatFunc.X := by
    rw [add_div, one_div, div_self hx]
    exact add_comm _ _
  simp only [response, map_div₀, map_add, map_one, invertSubstitution_X, W.reciprocal]
  rw [hden, div_div_eq_mul_div]
  ring

/-- Dividing by `1+t` preserves the normalization at the origin. -/
theorem response_eval_zero (W : RationalFunction) :
    RatFunc.eval (RingHom.id ℝ) 0 W.response = 1 := by
  have hv : W.val.num.eval 0 / W.val.denom.eval 0 = 1 := W.normalized
  have hd : W.val.denom.eval 0 ≠ 0 := W.regular
  have hD : (W.val.denom * (1 + Polynomial.X)).eval 0 ≠ 0 := by
    simpa using hd
  have hp : W.response =
      algebraMap ℝ[X] (RatFunc ℝ) W.val.num /
        algebraMap ℝ[X] (RatFunc ℝ) (W.val.denom * (1 + Polynomial.X)) := by
    calc
      W.response =
          (algebraMap ℝ[X] (RatFunc ℝ) W.val.num /
            algebraMap ℝ[X] (RatFunc ℝ) W.val.denom) / (1 + RatFunc.X) :=
        congrArg (fun f : RatFunc ℝ => f / (1 + RatFunc.X))
          (RatFunc.num_div_denom W.val).symm
      _ = _ := by
        rw [map_mul, map_add, map_one, RatFunc.algebraMap_X, div_div]
  rw [hp, eval_fraction _ _ hD]
  simpa using hv

theorem response_regular_zero (W : RationalFunction) : RegularAt W.response 0 := by
  have h : RatFunc.eval (RingHom.id ℝ) 0 W.response ≠ 0 := by
    rw [response_eval_zero]
    exact one_ne_zero
  exact RatFunc.eval₂_denom_ne_zero h

end RationalFunction

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Every finite-dimensional reversible linear system defines a member of the full
reciprocal class, with no reduction or standing assumption. -/
def systemRationalFunction (S : System V) : RationalFunction where
  val := function S
  ν := S.ν
  type_sq := S.ν_sq
  regular := function_regular_zero S
  normalized := function_eval_zero S
  reciprocal := function_reciprocal S

@[simp] theorem systemRationalFunction_val (S : System V) :
    (systemRationalFunction S).val = function S := rfl

@[simp] theorem systemRationalFunction_type (S : System V) :
    (systemRationalFunction S).ν = S.ν := rfl

@[simp] theorem systemRationalFunction_response (S : System V) :
    (systemRationalFunction S).response = rationalResponse S := rfl

end HGM.Reversible
