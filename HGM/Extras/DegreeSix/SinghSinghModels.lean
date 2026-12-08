import HGM.Extras.DegreeSix.SinghSingh
import HGM.Monoid.Triples.Data
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! # Literal unit-circle triple models for the seven Singh--Singh examples -/

noncomputable section
namespace HGM.Extras.DegreeSix

open Polynomial
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private theorem cyclotomic_four_real : cyclotomic 4 ℝ = X^2+1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (p := 2) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  simpa only [add_comm] using h

private theorem cyclotomic_five_real : cyclotomic 5 ℝ = X^4+X^3+X^2+X+1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]
  norm_num [Finset.sum_range_succ]
  ring

theorem ssDefectPolynomial_eval_one (i : Fin 7) : (ssDefectPolynomial i).eval 1 ≠ 0 := by
  fin_cases i <;> norm_num [ssDefectPolynomial, ssOrders, Polynomial.cyclotomic_three,
    cyclotomic_four_real, cyclotomic_five_real, Polynomial.cyclotomic_six]

theorem ssDefectPolynomial_eval_neg_one (i : Fin 7) :
    (ssDefectPolynomial i).eval (-1) ≠ 0 := by
  fin_cases i <;> norm_num [ssDefectPolynomial, ssOrders, Polynomial.cyclotomic_three,
    cyclotomic_four_real, cyclotomic_five_real, Polynomial.cyclotomic_six]

def ssDefect (i : Fin 7) : HGM.Monoid.Triples.CorePoly :=
  HGM.Monoid.Triples.CorePoly.ofPolynomial (ssDefectPolynomial i)
    (HGM.SmallCyclotomic.cyclotomic_list_monic (ssOrders i))
    (HGM.CyclotomicCore.cyclotomicProduct_unitCircleRoots (ssDefectPolynomial_cyclotomic i))
    (ssDefectPolynomial_eval_one i) (ssDefectPolynomial_eval_neg_one i)

@[simp] theorem ssDefect_poly (i : Fin 7) : (ssDefect i).poly = ssDefectPolynomial i :=
  HGM.Monoid.Triples.CorePoly.ofPolynomial_poly _ _ _ _ _

def ssTriple (i : Fin 7) : HGM.Triple :=
  HGM.Triple.degreeSixDefectTriple (ssDefect i).toDefect (by
    change (ssDefect i).poly.natDegree ≤ 4
    rw [ssDefect_poly]
    exact ssDefectPolynomial_degree i)

@[simp] theorem ssTriple_p (i : Fin 7) : (ssTriple i).p.poly = 1 := rfl
@[simp] theorem ssTriple_d (i : Fin 7) : (ssTriple i).d = 6 := rfl
@[simp] theorem ssTriple_q (i : Fin 7) : (ssTriple i).q.poly = ssDefectPolynomial i :=
  ssDefect_poly i

theorem ssTriple_polynomials (i : Fin 7) :
    (ssTriple i).f = (X-1)^6 ∧ (ssTriple i).g = ssSecondPolynomial i :=
  ss_case_polynomials i _ rfl rfl (ssTriple_q i)

/-- Each of the seven source entries has an actual canonical triple and
an actual integral companion group, with thinness and the full marked
free-group/symplectic-density structure. -/
theorem ssTriple_thin_and_structure (i : Fin 7) :
    let hQ : (ssIntegralDefectPolynomial i).map (Int.castRingHom ℝ) = (ssTriple i).q.poly :=
      (ssIntegralDefectPolynomial_map i).trans (ssTriple_q i).symm
    HGM.CompanionCoordinates.Thin (ssTriple i) 1 (ssIntegralDefectPolynomial i)
      (by simp) hQ ∧ (ssTriple i).EvenFamilyStructure := by
  apply (ssTriple i).degree_six_p_one_thin rfl rfl
  · rw [ssTriple_q]
    exact HGM.CyclotomicCore.cyclotomicProduct_unitCircleRoots
      (ssDefectPolynomial_cyclotomic i)
  · rw [ssTriple_q]
    exact ssDefectPolynomial_degree i

end HGM.Extras.DegreeSix
