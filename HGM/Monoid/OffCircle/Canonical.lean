import HGM.Core.Model.Response
import HGM.Core.FormalSeries
import Mathlib.Tactic.ComputeDegree

/-! # The canonical off-circle family

The general-defect triples `(1, X² - 3X + 1, d)` in `rem:off-circle`.
This file identifies their response denominator and the exact quadratic
recurrence used in the coefficient obstruction.
-/

noncomputable section

namespace HGM.Monoid.Triples

open Polynomial

/-- The reciprocal defect in the off-circle example. -/
def offCirclePolynomial : ℝ[X] := X ^ 2 - 3 * X + 1

@[simp] theorem offCirclePolynomial_natDegree : offCirclePolynomial.natDegree = 2 := by
  unfold offCirclePolynomial
  compute_degree <;> norm_num

theorem offCirclePolynomial_reverse : offCirclePolynomial.reverse = offCirclePolynomial := by
  unfold Polynomial.reverse
  rw [offCirclePolynomial_natDegree]
  have hX : Polynomial.reflect 2 (X : ℝ[X]) = X := by
    simpa [Polynomial.revAt_le] using
      (Polynomial.reflect_monomial 2 1 (R := ℝ))
  change Polynomial.reflect 2 (X ^ 2 - C 3 * X + 1 : ℝ[X]) = X ^ 2 - C 3 * X + 1
  rw [Polynomial.reflect_add, Polynomial.reflect_sub, Polynomial.reflect_C_mul, hX,
    Polynomial.reflect_one, Polynomial.reflect_monomial]
  norm_num [Polynomial.revAt_le]
  ring

/-- No restriction to unit-circle roots is imposed on a general defect. -/
def offCircleDefect : CorePoly where
  poly := offCirclePolynomial
  monic := by unfold offCirclePolynomial; monicity <;> norm_num
  reciprocal := offCirclePolynomial_reverse
  even_degree := by rw [offCirclePolynomial_natDegree]; decide
  at_one_ne_zero := by norm_num [offCirclePolynomial]
  at_neg_one_ne_zero := by norm_num [offCirclePolynomial]

@[simp] theorem offCircleDefect_poly : offCircleDefect.poly = offCirclePolynomial := rfl

/-- The canonical general-defect triple for every dimension at least three. -/
def offCircleTriple (d : ℕ) (hd : 3 ≤ d) : Triple where
  p := CorePoly.one
  q := offCircleDefect
  d := d
  coprime := by change IsCoprime (1 : ℝ[X]) offCirclePolynomial; exact isCoprime_one_left
  p_degree_lt := by simp; omega
  q_degree_le := by change offCirclePolynomial.natDegree ≤ d; simp; omega

@[simp] theorem offCircleTriple_d (d : ℕ) (hd : 3 ≤ d) :
    (offCircleTriple d hd).d = d := rfl

theorem offCircleTriple_admissible (d : ℕ) (hd : 3 ≤ d) :
    (offCircleTriple d hd).Admissible := by
  rw [Triple.admissible_iff]
  change offCirclePolynomial.natDegree < d
  rw [offCirclePolynomial_natDegree]
  omega

theorem offCircleTriple_not_base (d : ℕ) (hd : 3 ≤ d) :
    ¬ (offCircleTriple d hd).Base := by
  rw [Triple.base_iff]
  change ¬ d = offCirclePolynomial.natDegree
  rw [offCirclePolynomial_natDegree]
  omega

theorem offCircleTriple_delta (d : ℕ) (hd : 3 ≤ d) :
    (offCircleTriple d hd).delta =
      (1 - X) ^ (d - 2) * (1 + 3 * X + X ^ 2) := by
  simp only [Triple.delta, Triple.g, Triple.kappa2, offCircleTriple,
    offCircleDefect_poly, offCirclePolynomial_natDegree, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  congr 1
  · congr 1
    ring
  · simp [offCirclePolynomial]
    ring

theorem offCircleTriple_responseNumerator (d : ℕ) (hd : 3 ≤ d) :
    (offCircleTriple d hd).responseNumerator = (1 + X) ^ (d - 1) := by
  simp [Triple.responseNumerator, Triple.kappa1, offCircleTriple, add_comm]

theorem offCircleTriple_response_quadratic (d : ℕ) (hd : 3 ≤ d) :
    (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (offCircleTriple d hd).responseSeries =
      (1 + PowerSeries.X) ^ (d - 2 + 1) * FormalSeries.geometric ^ (d - 2) := by
  have hresponse := (offCircleTriple d hd).delta_mul_responseSeries
  rw [offCircleTriple_delta, offCircleTriple_responseNumerator] at hresponse
  have hthree : ((3 : ℝ[X]) : PowerSeries ℝ) = 3 := by
    have h3 : (3 : ℝ[X]) = 1 + 1 + 1 := by norm_num
    simp only [h3, Polynomial.coe_add, Polynomial.coe_one]
    norm_num
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_add, hthree] at hresponse
  have hgeom : FormalSeries.geometric ^ (d - 2) *
      (1 - PowerSeries.X) ^ (d - 2) = 1 := by
    rw [← mul_pow, FormalSeries.geometric_mul_one_sub_X, one_pow]
  have h := congrArg (fun f : PowerSeries ℝ => FormalSeries.geometric ^ (d - 2) * f) hresponse
  have hexp : d - 2 + 1 = d - 1 := by omega
  rw [hexp]
  calc
    (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (offCircleTriple d hd).responseSeries =
      (FormalSeries.geometric ^ (d - 2) * (1 - PowerSeries.X) ^ (d - 2)) *
        ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
          (offCircleTriple d hd).responseSeries) := by rw [hgeom, one_mul]
    _ = FormalSeries.geometric ^ (d - 2) * (1 + PowerSeries.X) ^ (d - 1) := by
      simpa only [mul_assoc] using h
    _ = (1 + PowerSeries.X) ^ (d - 1) * FormalSeries.geometric ^ (d - 2) := mul_comm _ _

@[simp] theorem offCircleTriple_coeff_response (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    PowerSeries.coeff n (offCircleTriple d hd).responseSeries =
      (offCircleTriple d hd).e n := by
  rw [← Triple.positivePart_e, Sequence.positivePart_coeff]

end HGM.Monoid.Triples
