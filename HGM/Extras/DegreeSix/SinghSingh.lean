import HGM.Extras.DegreeSix.DegreeSixThin
import HGM.Core.Signature.SmallCyclotomic

/-!
# The seven Singh--Singh degree-six cases

The list is Table 1 of arXiv:2206.14159v2. It records the factors other
than X+1 in the second polynomial; the first polynomial is (X−1)^6.
The thinness and freeness conclusions are obtained from the proved general
degree-four-defect theorem, rather than imported from the cited article.
-/

noncomputable section

namespace HGM.Extras.DegreeSix

open Polynomial
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def ssOrders : Fin 7 → List ℕ := ![[], [3], [4], [6], [3,3], [3,4], [5]]

def ssDefectPolynomial (i : Fin 7) : ℝ[X] :=
  ((ssOrders i).map fun m => cyclotomic m ℝ).prod

def ssIntegralDefectPolynomial (i : Fin 7) : ℤ[X] :=
  ((ssOrders i).map fun m => cyclotomic m ℤ).prod

theorem ssOrders_ge_three (i : Fin 7) : ∀ m ∈ ssOrders i, 3 ≤ m := by
  fin_cases i <;> norm_num [ssOrders]

theorem ssDefectPolynomial_cyclotomic (i : Fin 7) :
    HGM.CyclotomicCore.CyclotomicProduct (ssDefectPolynomial i) :=
  ⟨ssOrders i, ssOrders_ge_three i, rfl⟩

theorem ssDefectPolynomial_degree (i : Fin 7) :
    (ssDefectPolynomial i).natDegree ≤ 4 := by
  unfold ssDefectPolynomial
  rw [HGM.SmallCyclotomic.cyclotomic_list_natDegree]
  fin_cases i <;> decide

theorem ssIntegralDefectPolynomial_map (i : Fin 7) :
    (ssIntegralDefectPolynomial i).map (Int.castRingHom ℝ) = ssDefectPolynomial i :=
  HGM.CyclotomicCore.map_cyclotomic_product (ssOrders i)

/-- The seven actual core polynomials are the empty product, the three
quadratic cyclotomics, Φ₃², Φ₃Φ₄, and Φ₅, in the source's order. -/
theorem ssDefectPolynomial_list :
    ssDefectPolynomial =
      ![1, cyclotomic 3 ℝ, cyclotomic 4 ℝ, cyclotomic 6 ℝ,
        cyclotomic 3 ℝ ^ 2, cyclotomic 3 ℝ * cyclotomic 4 ℝ, cyclotomic 5 ℝ] := by
  ext i
  fin_cases i <;> simp [ssDefectPolynomial, ssOrders, pow_two]

def ssSecondPolynomial : Fin 7 → ℝ[X] :=
  ![cyclotomic 2 ℝ ^ 6, cyclotomic 2 ℝ ^ 4 * cyclotomic 3 ℝ,
    cyclotomic 2 ℝ ^ 4 * cyclotomic 4 ℝ,
    cyclotomic 2 ℝ ^ 4 * cyclotomic 6 ℝ,
    cyclotomic 2 ℝ ^ 2 * cyclotomic 3 ℝ ^ 2,
    cyclotomic 2 ℝ ^ 2 * cyclotomic 3 ℝ * cyclotomic 4 ℝ,
    cyclotomic 2 ℝ ^ 2 * cyclotomic 5 ℝ]

theorem ssSecondPolynomial_eq (i : Fin 7) :
    ssSecondPolynomial i =
      (X+1)^(6-(ssDefectPolynomial i).natDegree) * ssDefectPolynomial i := by
  have hd : (ssDefectPolynomial i).natDegree = ![0,2,2,2,4,4,4] i := by
    unfold ssDefectPolynomial
    rw [HGM.SmallCyclotomic.cyclotomic_list_natDegree]
    fin_cases i <;> decide
  rw [hd]
  fin_cases i <;> simp [ssSecondPolynomial, ssDefectPolynomial, ssOrders,
    Polynomial.cyclotomic_two, pow_two, mul_assoc]

/-- The exact full polynomial pair, including the repeated endpoint roots. -/
theorem ss_case_polynomials (i : Fin 7) (T : HGM.Triple)
    (hP : T.p.poly = 1) (hd : T.d = 6) (hq : T.q.poly = ssDefectPolynomial i) :
    T.f = (X-1)^6 ∧ T.g = ssSecondPolynomial i := by
  constructor
  · simp [HGM.Triple.f, HGM.Triple.kappa1, hP, hd]
  · rw [ssSecondPolynomial_eq]
    simp [HGM.Triple.g, HGM.Triple.kappa2, hd, hq]

theorem ss_case_thin_free_dense (i : Fin 7) (T : HGM.Triple)
    (hP : T.p.poly = 1) (hd : T.d = 6) (hq : T.q.poly = ssDefectPolynomial i) :
    let hQ : (ssIntegralDefectPolynomial i).map (Int.castRingHom ℝ) = T.q.poly :=
      (ssIntegralDefectPolynomial_map i).trans hq.symm
    let C := HGM.CompanionCoordinates.system T (n := T.d-1)
      (by have := T.dimension_pos; omega)
    HGM.CompanionCoordinates.Thin T 1 (ssIntegralDefectPolynomial i)
      (by simpa using hP.symm) hQ ∧
      HGM.PingPong.IsFreePair C.A C.B ∧ ¬ IsOfFinOrder C.A ∧ ¬ IsOfFinOrder C.B ∧
      HGM.Zariski.linearClosure (HGM.CompanionCoordinates.complexBasis T)
        (HGM.CompanionCoordinates.complexGeneratedGroup T) =
        HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega := by
  apply T.degree_six_p_one_companion_thin_free_dense hP hd
  · exact HGM.CyclotomicCore.cyclotomicProduct_unitCircleRoots
      (hq.symm ▸ ssDefectPolynomial_cyclotomic i)
  · rw [hq]
    exact ssDefectPolynomial_degree i

end HGM.Extras.DegreeSix
