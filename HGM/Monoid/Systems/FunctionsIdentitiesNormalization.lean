import HGM.Monoid.Systems.FunctionsDefs
import HGM.Monoid.Systems.FunctionsIdentities

/-! # Normalization of the rational transfer function -/

noncomputable section
open Polynomial

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A basis computes the basis-independent determinant polynomial. -/
theorem determinantPolynomial_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (T : V →ₗ[ℝ] V) :
    determinantPolynomial T =
      (1 + (X : ℝ[X]) • (LinearMap.toMatrix b b T).map C).det := by
  rw [Companion.det_one_add_X_eq_reverse_charpoly_neg, LinearMap.charpoly_toMatrix]
  rfl

/-- Evaluating the determinant polynomial evaluates its matrix variable. -/
theorem aeval_determinantPolynomial {R : Type*} [CommRing R] [Algebra ℝ R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (T : V →ₗ[ℝ] V) (t : R) :
    aeval t (determinantPolynomial T) =
      (1 + t • (LinearMap.toMatrix b b T).map (algebraMap ℝ R)).det := by
  rw [determinantPolynomial_eq_det b T, aeval_def, ← coe_eval₂RingHom,
    RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h] <;>
      exact mul_comm _ _

@[simp] theorem determinantPolynomial_coeff_zero (T : V →ₗ[ℝ] V) :
    (determinantPolynomial T).coeff 0 = 1 := by
  classical
  have h := aeval_determinantPolynomial (Module.finBasis ℝ V) T (0 : ℝ)
  simpa [aeval_def, ← coeff_zero_eq_eval_zero] using h

theorem determinantPolynomial_ne_zero (T : V →ₗ[ℝ] V) :
    determinantPolynomial T ≠ 0 := by
  intro h
  have := determinantPolynomial_coeff_zero T
  simp [h] at this

/-- Fraction evaluation is valid whenever the displayed denominator is nonzero. -/
theorem eval_fraction (p q : ℝ[X]) {a : ℝ} (hq : q.eval a ≠ 0) :
    RatFunc.eval (RingHom.id ℝ) a
        (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) =
      p.eval a / q.eval a := by
  let W : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p /
    algebraMap ℝ[X] (RatFunc ℝ) q
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hd : W.denom.eval a ≠ 0 := by
    intro h
    apply hq
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h
  have hc : W.num * q = p * W.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have he := congrArg (Polynomial.eval a) hc
  simp only [eval_mul] at he
  change W.num.eval₂ (RingHom.id ℝ) a / W.denom.eval₂ (RingHom.id ℝ) a = _
  simp only [eval₂_id]
  apply (div_eq_div_iff hd hq).mpr
  exact he

/-- The actual rational function is normalized at the origin. -/
@[simp] theorem function_eval_zero (S : System V) :
    RatFunc.eval (RingHom.id ℝ) 0 (function S) = 1 := by
  rw [function, eval_fraction]
  · simp [← coeff_zero_eq_eval_zero]
  · simp [← coeff_zero_eq_eval_zero]

/-- Normalization also excludes a pole in the reduced denominator. -/
theorem function_regular_zero (S : System V) : RegularAt (function S) 0 := by
  have hn : RatFunc.eval (RingHom.id ℝ) 0 (function S) ≠ 0 := by simp
  have h := RatFunc.eval₂_denom_ne_zero hn
  simpa only [RegularAt, Polynomial.eval₂_id] using h


end HGM.Reversible
