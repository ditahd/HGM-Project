import HGM.Core.Model.FiniteOrder
import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.Classification.PolynomialModel

/-!
# Integer sphere polynomial for vertical endpoint surgery (Lemma 10.1(c))

The surgery equation and odd dimension force endpoint multiplicity at least
three. This supplies both linear factors of the integer core before division.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalSphereIdentity

/-- The integral polynomial Q̃₀ in the sphere-root formula. -/
def sphereCore (Q₀ : ℤ[X]) : ℤ[X] := Q₀.comp (-X) /ₘ (X ^ 2 - 1)

/-- The polynomial k in the sphere-root formula. -/
def spherePolynomial (Q₀ : ℤ[X]) : ℤ[X] := (X - 1) ^ 2 * sphereCore Q₀

variable (T : HGM.Triple) (P₀ Q₀ : ℤ[X])
  (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) (hodd : Odd T.d)

include h hodd

/-- The endpoint at −1 is at least triple in the vertical orientation. -/
theorem three_le_kappa2 : 3 ≤ T.kappa2 := by
  have hk : T.kappa2 ≠ 1 := by
    intro hk
    have hg := h.2
    rw [HGM.Triple.g, hk, pow_one] at hg
    have hcancel : (X - 1) * T.q.poly = (X + 1) * Q₀.map (Int.castRingHom ℝ) := by
      apply mul_left_cancel₀ (monic_X_add_C (1 : ℝ)).ne_zero
      rw [C_1]
      linear_combination hg
    have hz := congrArg (eval (-1 : ℝ)) hcancel
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_one, neg_add_cancel, zero_mul] at hz
    exact T.q.at_neg_one_ne_zero ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨b, hb⟩ := T.q.even_degree
  have hd := T.kappa2_add_degree
  omega

/-- Monic division defining Q̃₀ is exact over the integers. -/
theorem sphereCore_dvd : X ^ 2 - 1 ∣ Q₀.comp (-X) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (three_le_kappa2 T P₀ Q₀ h hodd)
  have hg := h.2
  rw [HGM.Triple.g, hm, pow_add] at hg
  have heq : Q₀.map (Int.castRingHom ℝ) =
      (X ^ 2 - 1) * ((X + 1) ^ m * T.q.poly) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (monic_X_add_C (1 : ℝ)).ne_zero)
    rw [C_1]
    linear_combination -hg
  apply (map_dvd_map (Int.castRingHom ℝ) Int.cast_injective
    (monic_X_pow_sub_C (1 : ℤ) (by decide : 2 ≠ 0))).mp
  rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, heq, mul_comp]
  refine ⟨((X + 1) ^ m * T.q.poly).comp (-X), ?_⟩
  simp

/-- The factored core after reflection x ↦ −x. -/
theorem sphereCore_factorization : Q₀.comp (-X) = (X ^ 2 - 1) * sphereCore Q₀ := by
  have hm : (X ^ 2 - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by decide)
  have he := modByMonic_add_div (Q₀.comp (-X)) hm
  rw [(modByMonic_eq_zero_iff_dvd hm).mpr (sphereCore_dvd T P₀ Q₀ h hodd), zero_add] at he
  exact he.symm

/-- The shift polynomial factors as (x−1)k. -/
theorem charpolyX_eq_sphere : charpolyX T =
    (X - 1) * (spherePolynomial Q₀).map (Int.castRingHom ℝ) := by
  have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) h.2
  simp only [mul_comp, sub_comp, add_comp, pow_comp, X_comp, one_comp] at hg
  have hQ := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℝ))
    (sphereCore_factorization T P₀ Q₀ h hodd)
  simp only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one] at hQ
  rw [hQ] at hg
  rw [charpolyX_eq, spherePolynomial, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  apply mul_left_cancel₀ (monic_X_add_C (1 : ℝ)).ne_zero
  rw [C_1]
  linear_combination hg

/-- In the cyclic model the factorization also gives the exact minimal polynomial. -/
theorem model_minpoly_eq_sphere : minpoly ℝ T.system.X.toLinearMap =
    (X - 1) * (spherePolynomial Q₀).map (Int.castRingHom ℝ) := by
  have hν : T.nu = -1 := hodd.neg_one_pow
  rw [T.model_X_minpoly, HGM.Triple.shiftPolynomial, hν, C_neg, C_1, neg_one_mul]
  exact charpolyX_eq_sphere T P₀ Q₀ h hodd

/-- Differentiating the exact factorization at 1 determines Q̃₀(1). -/
theorem sphereCore_eval_one : 2 * (sphereCore Q₀).eval 1 = -Q₀.derivative.eval (-1) := by
  have he := congrArg (fun p : ℤ[X] => p.derivative.eval 1)
    (sphereCore_factorization T P₀ Q₀ h hodd)
  simp [derivative_comp, derivative_mul, derivative_pow, eval_comp] at he
  exact he.symm

end HGM.Lorentzian.VerticalSphereIdentity
