import HGM.Monoid.Systems.FunctionsDefs
import Mathlib.Algebra.Polynomial.Derivative

/-! # Zeros at the two endpoints of the transfer function -/

open Polynomial

namespace HGM.Reversible

theorem eval_ne_zero_of_isCoprime_of_eval_eq_zero {p q : ℝ[X]} {a : ℝ}
    (hcop : IsCoprime p q) (hp : p.eval a = 0) : q.eval a ≠ 0 := by
  intro hq
  have h := hcop.map (Polynomial.evalRingHom a)
  change IsCoprime (p.eval a) (q.eval a) at h
  rw [hp, hq] at h
  exact not_isCoprime_zero_zero h

/-- A zero of a reduced rational function cannot also be a pole. -/
theorem VanishesAt.regular {W : RatFunc ℝ} {a : ℝ} (h : VanishesAt W a) :
    RegularAt W a :=
  eval_ne_zero_of_isCoprime_of_eval_eq_zero (RatFunc.isCoprime_num_denom W) h

/-- The factor `1+t` creates a zero at `-1` precisely when it does not
cancel a pole of the reduced response. -/
theorem oneAddFraction_vanishes_neg_one_iff (W : RatFunc ℝ) (p q : ℝ[X])
    (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hf : W = algebraMap ℝ[X] (RatFunc ℝ) ((1 + X) * p) /
      algebraMap ℝ[X] (RatFunc ℝ) q) :
    VanishesAt W (-1) ↔ q.eval (-1) ≠ 0 := by
  have hc := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  constructor
  · intro hn hqzero
    have hp := eval_ne_zero_of_isCoprime_of_eval_eq_zero hcop.symm hqzero
    have hd : W.denom.eval (-1) ≠ 0 := hn.regular
    have hh := congrArg (fun f : ℝ[X] => f.derivative.eval (-1)) hc
    change W.num.eval (-1) = 0 at hn
    simp only [derivative_mul, derivative_add, derivative_one, derivative_X,
      eval_add, eval_mul, eval_one, eval_X, eval_zero, hn, hqzero] at hh
    have hprod : p.eval (-1) * W.denom.eval (-1) = 0 := by linarith
    exact mul_ne_zero hp hd hprod
  · intro hqeval
    have hh := congrArg (Polynomial.eval (-1)) hc
    simp only [eval_mul, eval_add, eval_one, eval_X] at hh
    change W.num.eval (-1) = 0
    apply (mul_eq_zero.mp (show W.num.eval (-1) * q.eval (-1) = 0 by linarith)).resolve_right
    exact hqeval

/-- At `1`, absence of a zero is compatible with a pole. -/
theorem oneAddFraction_vanishes_one_iff (W : RatFunc ℝ) (p q : ℝ[X])
    (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hf : W = algebraMap ℝ[X] (RatFunc ℝ) ((1 + X) * p) /
      algebraMap ℝ[X] (RatFunc ℝ) q) :
    VanishesAt W 1 ↔ p.eval 1 = 0 := by
  have hc := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have he := congrArg (Polynomial.eval 1) hc
  simp only [eval_mul, eval_add, eval_one, eval_X] at he
  constructor
  · intro hn
    have hd : W.denom.eval 1 ≠ 0 := hn.regular
    change W.num.eval 1 = 0 at hn
    rw [hn, zero_mul] at he
    have hh : p.eval 1 * W.denom.eval 1 = 0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_right hd
  · intro hp
    have hqeval := eval_ne_zero_of_isCoprime_of_eval_eq_zero hcop hp
    change W.num.eval 1 = 0
    rw [hp, mul_zero, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_right hqeval

theorem not_vanishesAt_mul {W Z : RatFunc ℝ} {a : ℝ}
    (hW : ¬ VanishesAt W a) (hZ : ¬ VanishesAt Z a) : ¬ VanishesAt (W * Z) a := by
  intro h
  have he := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.num_mul_dvd W Z) h
  rw [eval_mul] at he
  exact mul_ne_zero hW hZ he

theorem vanishesAt_mul {W Z : RatFunc ℝ} {a : ℝ}
    (hW : VanishesAt W a) (hZ : VanishesAt Z a) : VanishesAt (W * Z) a := by
  have hdW : W.denom.eval a ≠ 0 := hW.regular
  have hdZ : Z.denom.eval a ≠ 0 := hZ.regular
  have he := congrArg (Polynomial.eval a) (RatFunc.num_denom_mul W Z)
  simp only [eval_mul] at he
  change W.num.eval a = 0 at hW
  rw [hW, zero_mul, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hdW hdZ)

end HGM.Reversible
