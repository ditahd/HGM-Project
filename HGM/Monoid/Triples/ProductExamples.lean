import HGM.Monoid.Triples.Examples
import HGM.Core.Reversible.Positivity
import HGM.Core.Companion.Certificate
import HGM.Monoid.Products.TripleProductsPositive
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Explicit products with bases

The exact examples in `rem:base-products` and the finite nonpositivity witness
for `(Phi3,Phi6^2,6)` in the discussion of the positivity threshold.
-/

noncomputable section

namespace HGM.ProductExamples

open Polynomial Finset

/-- The four small cyclotomic polynomials used in these examples. -/
def phi3 : ℝ[X] := X ^ 2 + X + 1
def phi4 : ℝ[X] := X ^ 2 + 1
def phi5 : ℝ[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
def phi6 : ℝ[X] := X ^ 2 - X + 1

@[simp] theorem phi3_degree : phi3.natDegree = 2 := by unfold phi3; compute_degree; norm_num
@[simp] theorem phi4_degree : phi4.natDegree = 2 := by unfold phi4; compute_degree; norm_num
@[simp] theorem phi5_degree : phi5.natDegree = 4 := by unfold phi5; compute_degree <;> norm_num
@[simp] theorem phi6_degree : phi6.natDegree = 2 := by unfold phi6; compute_degree; norm_num

private theorem reflect_X (n : ℕ) : Polynomial.reflect n (X : ℝ[X]) = X ^ (Polynomial.revAt n 1) := by
  simpa only [pow_one] using Polynomial.reflect_monomial n 1 (R := ℝ)

private theorem phi3_reverse : phi3.reverse = phi3 := by
  unfold Polynomial.reverse
  rw [phi3_degree]
  unfold phi3
  norm_num [Polynomial.reflect_add, Polynomial.reflect_monomial, reflect_X, Polynomial.revAt_le]
  ring

private theorem phi4_reverse : phi4.reverse = phi4 := by
  unfold Polynomial.reverse
  rw [phi4_degree]
  norm_num [phi4, Polynomial.reflect_add, Polynomial.reflect_monomial, reflect_X, Polynomial.revAt_le]
  ring

private theorem phi5_reverse : phi5.reverse = phi5 := by
  unfold Polynomial.reverse
  rw [phi5_degree]
  unfold phi5
  norm_num [Polynomial.reflect_add, Polynomial.reflect_monomial, reflect_X, Polynomial.revAt_le]
  ring

private theorem phi6_reverse : phi6.reverse = phi6 := by
  unfold Polynomial.reverse
  rw [phi6_degree]
  unfold phi6
  norm_num [Polynomial.reflect_sub, Polynomial.reflect_add, Polynomial.reflect_monomial,
    reflect_X, Polynomial.revAt_le]
  ring

def defect3 : CorePoly where
  poly := phi3
  monic := by unfold phi3; monicity; norm_num
  reciprocal := phi3_reverse
  even_degree := by rw [phi3_degree]; decide
  at_one_ne_zero := by norm_num [phi3]
  at_neg_one_ne_zero := by norm_num [phi3]

def defect4 : CorePoly where
  poly := phi4
  monic := by unfold phi4; monicity; norm_num
  reciprocal := phi4_reverse
  even_degree := by rw [phi4_degree]; decide
  at_one_ne_zero := by norm_num [phi4]
  at_neg_one_ne_zero := by norm_num [phi4]

def defect5 : CorePoly where
  poly := phi5
  monic := by unfold phi5; monicity <;> norm_num
  reciprocal := phi5_reverse
  even_degree := by rw [phi5_degree]; decide
  at_one_ne_zero := by norm_num [phi5]
  at_neg_one_ne_zero := by norm_num [phi5]

def defect6 : CorePoly where
  poly := phi6
  monic := by unfold phi6; monicity; norm_num
  reciprocal := phi6_reverse
  even_degree := by rw [phi6_degree]; decide
  at_one_ne_zero := by norm_num [phi6]
  at_neg_one_ne_zero := by norm_num [phi6]

/-- Unit numerator core polynomial and an explicit denominator core polynomial. -/
def unitTriple (q : CorePoly) (d : ℕ) (hd : 0 < d) (hq : q.poly.natDegree ≤ d) : Triple where
  p := CorePoly.one
  q := q
  d := d
  coprime := by change IsCoprime (1 : ℝ[X]) q.poly; exact isCoprime_one_left
  p_degree_lt := by simpa using hd
  q_degree_le := hq

/-- The incompatible odd-factor product `(1,Phi3 Phi4,5)`. -/
def oddProduct : Triple := unitTriple (defect3.mul defect4) 5 (by decide) (by
  simp only [CorePoly.mul_poly, natDegree_mul defect3.ne_zero defect4.ne_zero]
  norm_num [defect3, defect4])

/-- The product with an even positive factor `(1,Phi4^3,8)`. -/
def evenProduct : Triple := unitTriple ((defect4.mul defect4).mul defect4) 8 (by decide) (by
  change ((phi4 * phi4) * phi4).natDegree ≤ 8
  unfold phi4
  compute_degree; norm_num)

/-- Additional two-base example `(1, Φ₃ Φ₅, 6)`. See `bases34` for Remark 4.6. -/
def basesProduct : Triple := unitTriple (defect3.mul defect5) 6 (by decide) (by
  simp only [CorePoly.mul_poly, natDegree_mul defect3.ne_zero defect5.ne_zero]
  norm_num [defect3, defect5])

/-- A finite polynomial identity certifies an exact response coefficient. -/
theorem response_coefficient_of_polynomial_identity (T : Triple) (k : ℕ)
    (P Q : ℝ[X])
    (h : T.responseNumerator - T.delta * P = X ^ (k + 1) * Q) :
    T.e k = P.coeff k := by
  have hD : (T.delta : PowerSeries ℝ) ≠ 0 := by
    intro hz
    have hh := congrArg PowerSeries.constantCoeff hz
    simp at hh
  have hP : T.responseSeries = (P : PowerSeries ℝ) +
      PowerSeries.X ^ (k + 1) * ((Q : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)⁻¹) := by
    rw [Triple.responseSeries]
    have hs := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) h
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X] at hs
    have hinv : (T.delta : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    calc
      _ = ((T.delta : PowerSeries ℝ) * (P : PowerSeries ℝ) + PowerSeries.X ^ (k + 1) * (Q : PowerSeries ℝ)) *
          (T.delta : PowerSeries ℝ)⁻¹ := by rw [← hs]; ring
      _ = (P : PowerSeries ℝ) * ((T.delta : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)⁻¹) +
          PowerSeries.X ^ (k + 1) * ((Q : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)⁻¹) := by ring
      _ = _ := by rw [hinv, mul_one]
  have he := congrArg (PowerSeries.coeff k) hP
  rw [← T.system_response, RankOneSystem.coeff_response, T.system_c_pow] at he
  simpa only [map_add, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul',
    if_neg (by omega : ¬ k + 1 ≤ k), add_zero] using he

@[simp] theorem oddProduct_q_degree : oddProduct.q.poly.natDegree = 4 := by
  change (phi3 * phi4).natDegree = 4
  unfold phi3 phi4
  compute_degree <;> norm_num

@[simp] theorem evenProduct_q_degree : evenProduct.q.poly.natDegree = 6 := by
  change ((phi4 * phi4) * phi4).natDegree = 6
  unfold phi4
  compute_degree <;> norm_num

@[simp] theorem basesProduct_q_degree : basesProduct.q.poly.natDegree = 6 := by
  change (phi3 * phi5).natDegree = 6
  unfold phi3 phi5
  compute_degree <;> norm_num

@[simp] theorem oddProduct_numerator : oddProduct.responseNumerator = (X + 1) ^ 4 := by
  norm_num [Triple.responseNumerator, Triple.kappa1, oddProduct, unitTriple, CorePoly.one]

@[simp] theorem evenProduct_numerator : evenProduct.responseNumerator = (X + 1) ^ 7 := by
  norm_num [Triple.responseNumerator, Triple.kappa1, evenProduct, unitTriple, CorePoly.one]

@[simp] theorem basesProduct_numerator : basesProduct.responseNumerator = (X + 1) ^ 5 := by
  norm_num [Triple.responseNumerator, Triple.kappa1, basesProduct, unitTriple, CorePoly.one]

@[simp] theorem oddProduct_delta :
    oddProduct.delta = (1 - X) * (X ^ 2 - X + 1) * (X ^ 2 + 1) := by
  rw [Triple.delta, Triple.g, Triple.kappa2, oddProduct_q_degree]
  change (((X + 1) ^ (5 - 4)) * (phi3 * phi4)).comp (-X) = _
  simp only [show 5 - 4 = 1 from rfl, pow_one, mul_comp]
  simp [phi3, phi4]
  ring

@[simp] theorem evenProduct_delta :
    evenProduct.delta = (1 - X) ^ 2 * (X ^ 2 + 1) ^ 3 := by
  rw [Triple.delta, Triple.g, Triple.kappa2, evenProduct_q_degree]
  change (((X + 1) ^ (8 - 6)) * ((phi4 * phi4) * phi4)).comp (-X) = _
  simp [phi4]
  ring

@[simp] theorem basesProduct_delta :
    basesProduct.delta = (X ^ 2 - X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) := by
  rw [Triple.delta, Triple.g, Triple.kappa2, basesProduct_q_degree]
  change (((X + 1) ^ (6 - 6)) * (phi3 * phi5)).comp (-X) = _
  simp [phi3, phi5]
  ring

private def oddPrefix : ℝ[X] := 1 + 6 * X + 15 * X ^ 2 + 19 * X ^ 3 + 10 * X ^ 4 - 3 * X ^ 5
private def oddTail : ℝ[X] := -3 + 16 * X - 10 * X ^ 2 + 16 * X ^ 3 - 3 * X ^ 4
private def basesPrefix : ℝ[X] := 1 + 7 * X + 21 * X ^ 2 + 34 * X ^ 3 + 28 * X ^ 4 - X ^ 5
private def basesTail : ℝ[X] := -34 + 20 * X - 40 * X ^ 2 + 25 * X ^ 3 - 30 * X ^ 4 + X ^ 5
private def evenPrefix : ℝ[X] :=
  1 + 9 * X + 35 * X ^ 2 + 75 * X ^ 3 + 93 * X ^ 4 + 69 * X ^ 5 +
  63 * X ^ 6 + 135 * X ^ 7 + 201 * X ^ 8 + 145 * X ^ 9 + 75 * X ^ 10 +
  179 * X ^ 11 + 325 * X ^ 12 + 237 * X ^ 13 + 71 * X ^ 14 + 207 * X ^ 15 +
  465 * X ^ 16 + 345 * X ^ 17 + 51 * X ^ 18 + 219 * X ^ 19 + 621 * X ^ 20 +
  469 * X ^ 21 + 15 * X ^ 22 + 215 * X ^ 23 + 793 * X ^ 24 + 609 * X ^ 25 - 37 * X ^ 26
private def evenTail : ℝ[X] :=
  195 + 591 * X - 417 * X ^ 2 + 1119 * X ^ 3 - 1287 * X ^ 4 + 573 * X ^ 5 -
  683 * X ^ 6 + 37 * X ^ 7

/-- Exact coefficient `e_5=-3` for the incompatible odd-factor product. -/
theorem oddProduct_e_five : oddProduct.e 5 = -3 := by
  have h := response_coefficient_of_polynomial_identity oddProduct 5 oddPrefix oddTail (by
    rw [oddProduct_numerator, oddProduct_delta]
    unfold oddPrefix oddTail
    ring)
  norm_num [oddPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

/-- Exact coefficient `e_26=-37` for the even-factor product. -/
theorem evenProduct_e_twenty_six : evenProduct.e 26 = -37 := by
  have h := response_coefficient_of_polynomial_identity evenProduct 26 evenPrefix evenTail (by
    rw [evenProduct_numerator, evenProduct_delta]
    unfold evenPrefix evenTail
    ring)
  norm_num [evenPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

/-- The degree-six product has negative coefficient `e_5 = -1`. -/
theorem basesProduct_e_five : basesProduct.e 5 = -1 := by
  have h := response_coefficient_of_polynomial_identity basesProduct 5 basesPrefix basesTail (by
    rw [basesProduct_numerator, basesProduct_delta]
    unfold basesPrefix basesTail
    ring)
  norm_num [basesPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

/-- A negative forward coefficient rules out positivity of an admissible triple. -/
theorem not_positive_of_negative_coefficient (T : Triple) (ha : T.Admissible)
    (k : ℕ) (hk : T.e k < 0) : ¬ T.Positive := by
  rintro (hp | hp)
  · exact (not_le_of_gt hk) (T.positiveAdmissible_forward_nonnegative hp k)
  · have hb := hp.1
    unfold Triple.Admissible at ha
    unfold Triple.Base at hb
    omega

theorem oddProduct_not_positive : ¬ oddProduct.Positive := by
  apply not_positive_of_negative_coefficient oddProduct
    (by change 0 < 5 - oddProduct.q.poly.natDegree; norm_num) 5
  change oddProduct.e (5 : ℤ) < 0
  rw [oddProduct_e_five]
  norm_num

theorem evenProduct_not_positive : ¬ evenProduct.Positive := by
  apply not_positive_of_negative_coefficient evenProduct
    (by change 0 < 8 - evenProduct.q.poly.natDegree; norm_num) 26
  change evenProduct.e (26 : ℤ) < 0
  rw [evenProduct_e_twenty_six]
  norm_num

/-- A companion phase cannot close before the initial-coordinate dimension. -/
theorem dimension_le_antiperiod (T : Triple) {n : ℕ} (hn : 0 < n)
    (hanti : T.system.X.toLinearMap ^ n = -LinearMap.id) : T.d ≤ n := by
  by_contra hdim
  have hnd : n < T.d := by omega
  let v : Fin T.d → ℝ := Pi.single ⟨0, T.dimension_pos⟩ 1
  let a := T.modelInitialEquiv.symm v
  have hc (i : Fin T.d) : a i = v i := by
    have h := congrFun (T.modelInitialEquiv.apply_symm_apply v) i
    simpa only [Triple.modelInitialEquiv, Sequence.initialEquiv_apply] using h
  have ha0 : a 0 = 1 := by simpa [v] using hc ⟨0, T.dimension_pos⟩
  have han : a n = 0 := by
    have hne : (⟨n, hnd⟩ : Fin T.d) ≠ ⟨0, T.dimension_pos⟩ := by
      intro h
      have hh := congrArg Fin.val h
      change n = 0 at hh
      omega
    simpa [v, Pi.single_apply, hne] using hc ⟨n, hnd⟩
  have hh := congrArg (fun L : T.ModelSpace →ₗ[ℝ] T.ModelSpace => T.system.c (L a)) hanti
  have hpow : (T.system.X.toLinearMap ^ n) a = (T.system.X ^ n) a := by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
  change T.system.c ((T.system.X.toLinearMap ^ n) a) = T.system.c (-a) at hh
  rw [hpow, T.system_c_pow] at hh
  change a n = -(a 0) at hh
  rw [ha0, han] at hh
  norm_num at hh

/-- For a base, every coefficient before an antiperiod is required nonnegative. -/
theorem phased_coefficient_nonnegative (T : Triple) {n : ℕ} (P : T.EvenPhasedSystem n)
    {k : ℕ} (hk : k < n) : 0 ≤ T.e k := by
  by_cases hk0 : k = 0
  · subst k
    simpa only [T.system_e, T.system_c] using P.c_C T.e P.seed
  · have hkpos : 0 < k := by omega
    have hy : (T.system.X.toLinearMap ^ k) T.e ∈
        ConeSystems.evenPhase T.system.X.toLinearMap T.system.E.toLinearMap P.C k :=
      Or.inl ⟨T.e, P.seed, rfl⟩
    have hh := P.c_Y k hkpos hk _ hy
    have hp : (T.system.X.toLinearMap ^ k) T.e = (T.system.X ^ k) T.e := by
      simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
    rw [hp, T.system_c_pow] at hh
    exact hh

/-- The product of the two bases is not positive, independently of any
search for its cone or the value of its least antiperiod. -/
theorem basesProduct_not_positive : ¬ basesProduct.Positive := by
  rintro (hp | hp)
  · have ha := hp.1
    change 0 < 6 - basesProduct.q.poly.natDegree at ha
    norm_num at ha
  · obtain ⟨n, ⟨P⟩⟩ := hp.2
    have hd := dimension_le_antiperiod basesProduct P.antiperiod_pos P.antiperiod
    have hn : 5 < n := by change 6 ≤ n at hd; omega
    have hh := phased_coefficient_nonnegative basesProduct P hn
    change 0 ≤ basesProduct.e (5 : ℤ) at hh
    rw [basesProduct_e_five] at hh
    norm_num at hh

private theorem phi3_phi6_coprime : IsCoprime phi3 phi6 := by
  refine ⟨C (1/2 : ℝ) * (1 - X), C (1/2 : ℝ) * (1 + X), ?_⟩
  have half : C (1/2 : ℝ) * 2 = (1 : ℝ[X]) := by
    calc
      _ = C ((1/2 : ℝ) * 2) := by rw [C_mul]; norm_num [Polynomial.C_ofNat]
      _ = 1 := by norm_num
  calc
    _ = C (1/2 : ℝ) * 2 := by unfold phi3 phi6; ring
    _ = 1 := half

/-- The exact triple in the threshold discussion. -/
def thresholdExample : Triple where
  p := defect3
  q := defect6.mul defect6
  d := 6
  coprime := by
    change IsCoprime phi3 (phi6 * phi6)
    exact phi3_phi6_coprime.mul_right phi3_phi6_coprime
  p_degree_lt := by norm_num [defect3]
  q_degree_le := by
    change (phi6 * phi6).natDegree ≤ 6
    unfold phi6
    compute_degree; norm_num

@[simp] theorem thresholdExample_q_degree : thresholdExample.q.poly.natDegree = 4 := by
  change (phi6 * phi6).natDegree = 4
  unfold phi6
  compute_degree <;> norm_num

@[simp] theorem thresholdExample_numerator : thresholdExample.responseNumerator =
    (X + 1) ^ 3 * (X ^ 2 - X + 1) := by
  have hp : thresholdExample.p.poly.natDegree = 2 := phi3_degree
  rw [Triple.responseNumerator, Triple.kappa1, hp]
  change (X + 1) ^ (6 - 2 - 1) * phi3.comp (-X) = _
  simp only [phi3, add_comp, pow_comp, X_comp, one_comp]
  norm_num only [Nat.reduceSub]
  ring


@[simp] theorem thresholdExample_delta : thresholdExample.delta = (1 - X ^ 3) ^ 2 := by
  rw [Triple.delta, Triple.g, Triple.kappa2, thresholdExample_q_degree]
  change (((X + 1) ^ (6 - 4)) * (phi6 * phi6)).comp (-X) = _
  simp [phi6]
  ring

private def thresholdPrefix : ℝ[X] := 1 + 2 * X + X ^ 2 + 3 * X ^ 3 + 6 * X ^ 4 + 3 * X ^ 5
private def thresholdTail : ℝ[X] := 5 + 10 * X + 5 * X ^ 2 - 3 * X ^ 3 - 6 * X ^ 4 - 3 * X ^ 5

private theorem threshold_polynomial_identity :
    thresholdExample.responseNumerator - thresholdExample.delta * thresholdPrefix =
      X ^ 6 * thresholdTail := by
  rw [thresholdExample_numerator, thresholdExample_delta]
  unfold thresholdPrefix thresholdTail
  ring

 theorem thresholdExample_e_one : thresholdExample.e 1 = 2 := by
  have h := response_coefficient_of_polynomial_identity thresholdExample 1 thresholdPrefix
    (X ^ 4 * thresholdTail) (by rw [threshold_polynomial_identity]; ring)
  norm_num [thresholdPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

 theorem thresholdExample_e_two : thresholdExample.e 2 = 1 := by
  have h := response_coefficient_of_polynomial_identity thresholdExample 2 thresholdPrefix
    (X ^ 3 * thresholdTail) (by rw [threshold_polynomial_identity]; ring)
  norm_num [thresholdPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

 theorem thresholdExample_e_four : thresholdExample.e 4 = 6 := by
  have h := response_coefficient_of_polynomial_identity thresholdExample 4 thresholdPrefix
    (X * thresholdTail) (by rw [threshold_polynomial_identity]; ring)
  norm_num [thresholdPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

/-- The finite auxiliary-state witness in the threshold discussion equals `-3`. -/
theorem thresholdExample_not_positive : ¬ thresholdExample.Positive := by
  rintro (hp | hp)
  · rcases hp.2 with ⟨_, ⟨P⟩⟩ | ⟨ho, _⟩
    · let T := thresholdExample
      let v := T.system.X (T.system.X T.e)
      have hv : v ∈ P.Y := P.X_Y _ (P.X_C _ P.seed)
      have hy : -(T.system.U v) ∈ P.C := P.negU_Y _ hv
      have hyy : T.system.X (T.system.X (-(T.system.U v))) ∈ P.Y :=
        P.X_Y _ (P.X_C _ hy)
      have hphi : T.system.φ v = -3 := by
        change -(T.e 2 + T.e 1) = -3
        rw [thresholdExample_e_two, thresholdExample_e_one]
        norm_num
      have hbad : T.system.c (T.system.X (T.system.X (-(T.system.U v)))) = -3 := by
        change -(T.e 4 + T.system.φ v * T.e 2) = -3
        rw [hphi, thresholdExample_e_four, thresholdExample_e_two]
        norm_num
      have hh := P.c_Y _ hyy
      rw [hbad] at hh
      norm_num at hh
    · norm_num [thresholdExample] at ho
  · have hb := hp.1
    change 6 - thresholdExample.q.poly.natDegree = 0 at hb
    norm_num at hb

section PhasedTransport

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem intertwine_pow (σ : V ≃ₗ[ℝ] W) (X : V →ₗ[ℝ] V) (X' : W →ₗ[ℝ] W)
    (hX : ∀ v, σ (X v) = X' (σ v)) (k : ℕ) (v : V) :
    σ ((X ^ k) v) = (X' ^ k) (σ v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hX, ih]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem phase_image (σ : V ≃ₗ[ℝ] W) (X E : V →ₗ[ℝ] V)
    (X' E' : W →ₗ[ℝ] W) (hX : ∀ v, σ (X v) = X' (σ v))
    (hE : ∀ v, σ (E v) = E' (σ v)) (C : PointedCone ℝ V) (k : ℕ) :
    ConeSystems.evenPhase X' E' (C.map σ.toLinearMap) k =
      σ '' ConeSystems.evenPhase X E C k := by
  ext w
  constructor
  · rintro (⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    · exact ⟨(X ^ k) v, Or.inl ⟨v, hv, rfl⟩, intertwine_pow σ X X' hX k v⟩
    · exact ⟨(X ^ k) (E v), Or.inr ⟨v, hv, rfl⟩, by
        change σ ((X ^ k) (E v)) = (X' ^ k) (E' (σ v))
        rw [intertwine_pow σ X X' hX, hE]⟩
  · rintro ⟨_, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
    · exact Or.inl ⟨σ v, ⟨v, hv, rfl⟩, (intertwine_pow σ X X' hX k v).symm⟩
    · exact Or.inr ⟨σ v, ⟨v, hv, rfl⟩, by
        change (X' ^ k) (E' (σ v)) = σ ((X ^ k) (E v))
        rw [← hE, ← intertwine_pow σ X X' hX]⟩

/-- Every phased axiom, including closedness and interior, is invariant under
an actual finite-dimensional linear change of coordinates. -/
def transportPhased (σ : V ≃ₗ[ℝ] W)
    {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ}
    {X' U' E' : W →ₗ[ℝ] W} {e' : W} {c' h' phi' : W →ₗ[ℝ] ℝ} {n : ℕ}
    (hX : ∀ v, σ (X v) = X' (σ v))
    (hU : ∀ v, σ (U v) = U' (σ v))
    (hE : ∀ v, σ (E v) = E' (σ v)) (he : σ e = e')
    (hc : ∀ v, c' (σ v) = c v) (hh : ∀ v, h' (σ v) = h v)
    (hphi : ∀ v, phi' (σ v) = phi v)
    (P : ConeSystems.EvenFiniteOrder X U E e c h phi n) :
    ConeSystems.EvenFiniteOrder X' U' E' e' c' h' phi' n where
  antiperiod_pos := P.antiperiod_pos
  antiperiod := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := σ.surjective w
    change (X' ^ n) (σ v) = -(σ v)
    rw [← intertwine_pow σ X X' hX, P.antiperiod]
    simp
  least_antiperiod := by
    intro k hk hkanti
    apply P.least_antiperiod k hk
    apply LinearMap.ext
    intro v
    apply σ.injective
    change σ ((X ^ k) v) = σ (-v)
    rw [intertwine_pow σ X X' hX, hkanti]
    simp
  C := P.C.map σ.toLinearMap
  closed_C := σ.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ P.closed_C
  interior_C := by
    change (interior (σ.toContinuousLinearEquiv.toHomeomorph '' (P.C : Set V))).Nonempty
    rw [← σ.toContinuousLinearEquiv.toHomeomorph.image_interior]
    exact P.interior_C.image σ
  seed := ⟨e, P.seed, he⟩
  c_C := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ c' (σ v)
    rw [hc]
    exact P.c_C v hv
  phi_C := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ phi' (σ v)
    rw [hphi]
    exact P.phi_C v hv
  c_Y := by
    intro k hk hkn w hw
    rw [phase_image σ X E X' E' hX hE] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [hc]
    exact P.c_Y k hk hkn v hv
  h_Y := by
    intro k hk hkn w hw
    rw [phase_image σ X E X' E' hX hE] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [hh]
    exact P.h_Y k hk hkn v hv
  U_C := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨U v, P.U_C v hv, hU v⟩
  negU_Y := by
    intro k hk hkn w hw
    rw [phase_image σ X E X' E' hX hE] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨-(U v), P.negU_Y k hk hkn v hv, by
      change σ (-(U v)) = -(U' (σ v))
      rw [map_neg, hU]⟩

end PhasedTransport

private def orthant (m : ℕ) : PointedCone ℝ (Fin m → ℝ) where
  carrier := {v | ∀ i, 0 ≤ v i}
  zero_mem' _i := le_refl 0
  add_mem' hv hw i := add_nonneg (hv i) (hw i)
  smul_mem' r _v hv i := mul_nonneg r.property (hv i)

private theorem orthant_closed (m : ℕ) : IsClosed (orthant m : Set (Fin m → ℝ)) := by
  have heq : (orthant m : Set (Fin m → ℝ)) = ⋂ i : Fin m, {v : Fin m → ℝ | 0 ≤ v i} := by
    ext v
    simp [orthant]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

private theorem orthant_interior (m : ℕ) : (interior (orthant m : Set (Fin m → ℝ))).Nonempty := by
  let O : Set (Fin m → ℝ) := {v | ∀ i, 0 < v i}
  have heq : O = ⋂ i : Fin m, {v : Fin m → ℝ | 0 < v i} := by ext v; simp [O]
  have ho : IsOpen O := by
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (show Continuous (fun _ : Fin m → ℝ => (0 : ℝ)) from continuous_const) (continuous_apply i)
  have hs : O ⊆ (orthant m : Set (Fin m → ℝ)) := fun v hv i => (hv i).le
  exact ⟨fun _ => 1, interior_maximal hs ho (fun _ => by norm_num)⟩

/-- The simplicial cone with columns given by a real coordinate equivalence. -/
private def simplicialCone {m : ℕ} (P : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :=
  (orthant m).map P.toLinearMap

private theorem simplicial_closed {m : ℕ} (P : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
    IsClosed (simplicialCone P : Set (Fin m → ℝ)) :=
  P.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ (orthant_closed m)

private theorem simplicial_interior {m : ℕ} (P : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) :
    (interior (simplicialCone P : Set (Fin m → ℝ))).Nonempty := by
  change (interior (P.toContinuousLinearEquiv.toHomeomorph '' (orthant m : Set (Fin m → ℝ)))).Nonempty
  rw [← P.toContinuousLinearEquiv.toHomeomorph.image_interior]
  exact (orthant_interior m).image P

/-- An invertible matrix of cone generators gives a finite-order cone certificate when
its finitely many sign and return inequalities hold on the nonnegative orthant. -/
def simplicialPhased {m : ℕ} (S : RankOneSystem (Fin m → ℝ))
    (P : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) (n : ℕ)
    (hn : 0 < n) (hanti : S.X.toLinearMap ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (hseed : ∀ i, 0 ≤ P.symm S.e i)
    (hsigns : ∀ t, (∀ i, 0 ≤ t i) → 0 ≤ S.c (P t) ∧ 0 ≤ S.φ (P t))
    (hU : ∀ t, (∀ i, 0 ≤ t i) → ∀ i, 0 ≤ P.symm (S.U (P t)) i)
    (hphase : ∀ k, 0 < k → k < n → ∀ b : Bool, ∀ t, (∀ i, 0 ≤ t i) →
      0 ≤ S.c ((S.X.toLinearMap ^ k) (if b then S.E (P t) else P t)) ∧
      0 ≤ S.h ((S.X.toLinearMap ^ k) (if b then S.E (P t) else P t)))
    (hreturn : ∀ k, 0 < k → k < n → ∀ b : Bool, ∀ t, (∀ i, 0 ≤ t i) →
      ∀ i, 0 ≤ P.symm (-(S.U ((S.X.toLinearMap ^ k) (if b then S.E (P t) else P t)))) i) :
    ConeSystems.EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ n where
  antiperiod_pos := hn
  antiperiod := hanti
  least_antiperiod := hleast
  C := simplicialCone P
  closed_C := simplicial_closed P
  interior_C := simplicial_interior P
  seed := ⟨P.symm S.e, hseed, P.apply_symm_apply S.e⟩
  c_C := by rintro _ ⟨t, ht, rfl⟩; exact (hsigns t ht).1
  phi_C := by rintro _ ⟨t, ht, rfl⟩; exact (hsigns t ht).2
  c_Y := by
    intro k hk hkn v hv
    rcases hv with ⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    · exact (hphase k hk hkn false t ht).1
    · exact (hphase k hk hkn true t ht).1
  h_Y := by
    intro k hk hkn v hv
    rcases hv with ⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    · exact (hphase k hk hkn false t ht).2
    · exact (hphase k hk hkn true t ht).2
  U_C := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨P.symm (S.U (P t)), hU t ht, P.apply_symm_apply _⟩
  negU_Y := by
    intro k hk hkn v hv
    rcases hv with ⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    · exact ⟨P.symm _, hreturn k hk hkn false t ht, P.apply_symm_apply _⟩
    · exact ⟨P.symm _, hreturn k hk hkn true t ht, P.apply_symm_apply _⟩

/-- The positive base with denominator `Phi3`. -/
def base3 : Triple := unitTriple defect3 2 (by decide) (by norm_num [defect3])
/-- The base with the explicit two-dimensional cone in the manuscript. -/
def base4 : Triple := unitTriple defect4 2 (by decide) (by norm_num [defect4])
/-- The positive base with denominator `Phi5`. -/
def base5 : Triple := unitTriple defect5 4 (by decide) (by norm_num [defect5])

@[simp] theorem base3_g : base3.g = phi3 := by
  simp [Triple.g, Triple.kappa2, base3, unitTriple, defect3]
@[simp] theorem base4_g : base4.g = phi4 := by
  simp [Triple.g, Triple.kappa2, base4, unitTriple, defect4]
@[simp] theorem base5_g : base5.g = phi5 := by
  simp [Triple.g, Triple.kappa2, base5, unitTriple, defect5]
@[simp] theorem base3_f : base3.f = (X - 1) ^ 2 := by
  simp [Triple.f, Triple.kappa1, base3, unitTriple, CorePoly.one]
@[simp] theorem base4_f : base4.f = (X - 1) ^ 2 := by
  simp [Triple.f, Triple.kappa1, base4, unitTriple, CorePoly.one]
@[simp] theorem base5_f : base5.f = (X - 1) ^ 4 := by
  simp [Triple.f, Triple.kappa1, base5, unitTriple, CorePoly.one]

private def raw3 := CompanionCoordinates.system base3 (n := 1) rfl
private def raw4 := CompanionCoordinates.system base4 (n := 1) rfl
private def raw5 : RankOneSystem (Fin 4 → ℝ) := CompanionCoordinates.system base5 (n := 3) rfl

@[local simp] private theorem raw3_X (v : Fin 2 → ℝ) : raw3.X v = ![v 1, -v 0 + v 1] := by
  unfold raw3
  change -CompanionCoordinates.companion (CompanionCoordinates.coefficients base3.g 1) v = _
  rw [base3_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(CompanionCoordinates.companion (CompanionCoordinates.coefficients phi3 1) v 0) = _
    rw [CompanionCoordinates.companion_zero]
    norm_num [CompanionCoordinates.coefficients, phi3, Polynomial.coeff_one, Polynomial.coeff_X]
    rfl
  · change -(CompanionCoordinates.companion (CompanionCoordinates.coefficients phi3 1) v j.succ) = _
    rw [CompanionCoordinates.companion_succ]
    fin_cases j
    · change -(v 0 - (phi3.coeff 1) * v 1) = -v 0 + v 1
      norm_num [phi3, Polynomial.coeff_one, Polynomial.coeff_X]; ring

@[local simp] private theorem raw3_E (v : Fin 2 → ℝ) : raw3.E v = ![-v 0, -v 0 + v 1] := by
  unfold raw3
  change CompanionCoordinates.Elinear (CompanionCoordinates.coefficients base3.g 1) v = _
  rw [base3_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [CompanionCoordinates.Elinear_zero]
    norm_num [CompanionCoordinates.coefficients, phi3, Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [CompanionCoordinates.Elinear_succ]
    fin_cases j
    · change v 1 - (phi3.coeff 1) * v 0 = -v 0 + v 1
      norm_num [phi3, Polynomial.coeff_one, Polynomial.coeff_X]; ring

@[local simp] private theorem raw4_X (v : Fin 2 → ℝ) : raw4.X v = ![v 1, -v 0] := by
  unfold raw4
  change -CompanionCoordinates.companion (CompanionCoordinates.coefficients base4.g 1) v = _
  rw [base4_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(CompanionCoordinates.companion (CompanionCoordinates.coefficients phi4 1) v 0) = _
    rw [CompanionCoordinates.companion_zero]
    norm_num [CompanionCoordinates.coefficients, phi4, Polynomial.coeff_one, Polynomial.coeff_X]
    rfl
  · change -(CompanionCoordinates.companion (CompanionCoordinates.coefficients phi4 1) v j.succ) = _
    rw [CompanionCoordinates.companion_succ]
    fin_cases j
    · change -(v 0 - (phi4.coeff 1) * v 1) = -v 0
      norm_num [phi4, Polynomial.coeff_one, Polynomial.coeff_X]

@[local simp] private theorem raw4_E (v : Fin 2 → ℝ) : raw4.E v = ![-v 0, v 1] := by
  unfold raw4
  change CompanionCoordinates.Elinear (CompanionCoordinates.coefficients base4.g 1) v = _
  rw [base4_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [CompanionCoordinates.Elinear_zero]
    norm_num [CompanionCoordinates.coefficients, phi4, Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [CompanionCoordinates.Elinear_succ]
    fin_cases j
    · change v 1 - (phi4.coeff 1) * v 0 = v 1
      norm_num [phi4, Polynomial.coeff_one, Polynomial.coeff_X]

@[local simp] private theorem raw5_X (v : Fin 4 → ℝ) : raw5.X v = ![v 3, -v 0 + v 3, -v 1 + v 3, -v 2 + v 3] := by
  unfold raw5
  change -CompanionCoordinates.companion (CompanionCoordinates.coefficients base5.g 3) v = _
  rw [base5_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change -(CompanionCoordinates.companion (CompanionCoordinates.coefficients phi5 3) v 0) = _
    rw [CompanionCoordinates.companion_zero]
    norm_num [CompanionCoordinates.coefficients, phi5, Polynomial.coeff_one, Polynomial.coeff_X]
    rfl
  · change -(CompanionCoordinates.companion (CompanionCoordinates.coefficients phi5 3) v j.succ) = _
    rw [CompanionCoordinates.companion_succ]
    fin_cases j
    · change -(v 0 - (phi5.coeff 1) * v 3) = -v 0 + v 3
      norm_num [phi5, Polynomial.coeff_one, Polynomial.coeff_X]; ring
    · change -(v 1 - (phi5.coeff 2) * v 3) = -v 1 + v 3
      norm_num [phi5, Polynomial.coeff_one, Polynomial.coeff_X]; ring
    · change -(v 2 - (phi5.coeff 3) * v 3) = -v 2 + v 3
      norm_num [phi5, Polynomial.coeff_one, Polynomial.coeff_X]; ring

@[local simp] private theorem raw5_E (v : Fin 4 → ℝ) : raw5.E v = ![-v 0, v 3 - v 0, v 2 - v 0, v 1 - v 0] := by
  unfold raw5
  change CompanionCoordinates.Elinear (CompanionCoordinates.coefficients base5.g 3) v = _
  rw [base5_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [CompanionCoordinates.Elinear_zero]
    norm_num [CompanionCoordinates.coefficients, phi5, Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [CompanionCoordinates.Elinear_succ]
    fin_cases j
    · change v 3 - (phi5.coeff 1) * v 0 = v 3 - v 0
      norm_num [phi5, Polynomial.coeff_one, Polynomial.coeff_X]
    · change v 2 - (phi5.coeff 2) * v 0 = v 2 - v 0
      norm_num [phi5, Polynomial.coeff_one, Polynomial.coeff_X]
    · change v 1 - (phi5.coeff 3) * v 0 = v 1 - v 0
      norm_num [phi5, Polynomial.coeff_one, Polynomial.coeff_X]

@[local simp] private theorem raw3_e : raw3.e = ![0, -3] := by
  change CompanionCoordinates.seed base3.f base3.g 1 = _
  rw [base3_f, base3_g]
  have hpoly : (X - 1 : ℝ[X]) ^ 2 = X ^ 2 - 2 * X + 1 := by ring
  rw [hpoly]
  ext i
  fin_cases i <;> norm_num [CompanionCoordinates.seed, CompanionCoordinates.coefficients,
    phi3, Polynomial.coeff_one, Polynomial.coeff_X, coeff_one]

@[local simp] private theorem raw4_e : raw4.e = ![0, -2] := by
  change CompanionCoordinates.seed base4.f base4.g 1 = _
  rw [base4_f, base4_g]
  have hpoly : (X - 1 : ℝ[X]) ^ 2 = X ^ 2 - 2 * X + 1 := by ring
  rw [hpoly]
  ext i
  fin_cases i <;> norm_num [CompanionCoordinates.seed, CompanionCoordinates.coefficients,
    phi4, Polynomial.coeff_one, Polynomial.coeff_X, coeff_one]

@[local simp] private theorem raw5_e : raw5.e = ![0, -5, 5, -5] := by
  change CompanionCoordinates.seed base5.f base5.g 3 = _
  rw [base5_f, base5_g]
  have hpoly : (X - 1 : ℝ[X]) ^ 4 = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 := by ring
  rw [hpoly]
  ext i
  fin_cases i <;> norm_num [CompanionCoordinates.seed, CompanionCoordinates.coefficients,
    phi5, Polynomial.coeff_one, Polynomial.coeff_X, Fin.cons, Fin.cases, Fin.last, Fin.succ, Fin.castSucc, Fin.rev]

@[local simp] private theorem raw3_phi (v : Fin 2 → ℝ) : raw3.φ v = v 0 := by
  rw [show raw3.φ = CompanionCoordinates.first from CompanionCoordinates.system_phi base3 rfl]
  rfl
@[local simp] private theorem raw4_phi (v : Fin 2 → ℝ) : raw4.φ v = v 0 := by
  rw [show raw4.φ = CompanionCoordinates.first from CompanionCoordinates.system_phi base4 rfl]
  rfl
@[local simp] private theorem raw5_phi (v : Fin 4 → ℝ) : raw5.φ v = v 0 := by
  rw [show raw5.φ = CompanionCoordinates.first from CompanionCoordinates.system_phi base5 rfl]
  rfl

@[local simp] private theorem raw3_c (v : Fin 2 → ℝ) : raw3.c v = -(v 0 + v 1) / 3 := by
  change CompanionCoordinates.observation (base3.g.eval 1) v = _
  rw [CompanionCoordinates.observation_apply, base3_g, CompanionCoordinates.total_apply, Fin.sum_univ_two]
  norm_num [phi3]

@[local simp] private theorem raw4_c (v : Fin 2 → ℝ) : raw4.c v = -(v 0 + v 1) / 2 := by
  change CompanionCoordinates.observation (base4.g.eval 1) v = _
  rw [CompanionCoordinates.observation_apply, base4_g, CompanionCoordinates.total_apply, Fin.sum_univ_two]
  norm_num [phi4]

@[local simp] private theorem raw5_c (v : Fin 4 → ℝ) : raw5.c v = -(v 0 + v 1 + v 2 + v 3) / 5 := by
  change CompanionCoordinates.observation (base5.g.eval 1) v = _
  rw [CompanionCoordinates.observation_apply, base5_g, CompanionCoordinates.total_apply, Fin.sum_univ_four]
  norm_num [phi5]

@[local simp] private theorem raw3_h (v : Fin 2 → ℝ) : raw3.h v = (v 1 - 2 * v 0) / 3 := by
  have h := raw3.φ_apply v
  rw [raw3_phi, raw3_c] at h
  linarith
@[local simp] private theorem raw4_h (v : Fin 2 → ℝ) : raw4.h v = (v 1 - v 0) / 2 := by
  have h := raw4.φ_apply v
  rw [raw4_phi, raw4_c] at h
  linarith
@[local simp] private theorem raw5_h (v : Fin 4 → ℝ) : raw5.h v = (v 1 + v 2 + v 3 - 4 * v 0) / 5 := by
  have h := raw5.φ_apply v
  rw [raw5_phi, raw5_c] at h
  linarith

@[local simp] private theorem raw3_U (v : Fin 2 → ℝ) : raw3.U v = ![v 0, v 1 - 3 * v 0] := by
  rw [RankOneSystem.U_apply, raw3_phi, raw3_e]
  ext i
  fin_cases i <;> simp; ring
@[local simp] private theorem raw4_U (v : Fin 2 → ℝ) : raw4.U v = ![v 0, v 1 - 2 * v 0] := by
  rw [RankOneSystem.U_apply, raw4_phi, raw4_e]
  ext i
  fin_cases i <;> simp; ring
@[local simp] private theorem raw5_U (v : Fin 4 → ℝ) : raw5.U v =
    ![v 0, v 1 - 5 * v 0, v 2 + 5 * v 0, v 3 - 5 * v 0] := by
  rw [RankOneSystem.U_apply, raw5_phi, raw5_e]
  ext i
  fin_cases i <;> simp <;> ring

private def P2 : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun t := ![t 0, -t 0 - t 1]
  invFun t := ![t 0, -t 0 - t 1]
  left_inv t := by ext i; fin_cases i <;> simp
  right_inv t := by ext i; fin_cases i <;> simp
  map_add' t u := by ext i; fin_cases i <;> simp; ring
  map_smul' r t := by ext i; fin_cases i <;> simp; ring

private theorem four_zero (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 0 = a := rfl
private theorem four_one (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 1 = b := rfl
private theorem four_two (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 2 = c := rfl
private theorem four_three (a b c d : ℝ) : (![a,b,c,d] : Fin 4 → ℝ) 3 = d := rfl

private theorem four_zero_mk (a b c d : ℝ) (h : 0 < 4) :
    (![a,b,c,d] : Fin 4 → ℝ) ⟨0,h⟩ = a := rfl
private theorem four_one_mk (a b c d : ℝ) (h : 1 < 4) :
    (![a,b,c,d] : Fin 4 → ℝ) ⟨1,h⟩ = b := rfl
private theorem four_two_mk (a b c d : ℝ) (h : 2 < 4) :
    (![a,b,c,d] : Fin 4 → ℝ) ⟨2,h⟩ = c := rfl
private theorem four_three_mk (a b c d : ℝ) (h : 3 < 4) :
    (![a,b,c,d] : Fin 4 → ℝ) ⟨3,h⟩ = d := rfl

private def P4 : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun t := ![t 1 + t 3, -2*t 0 -2*t 1 -t 2 -3*t 3,
    t 0 + 3*t 1 + 2*t 2 + 3*t 3, -2*t 0 -2*t 1 -t 2 -t 3]
  invFun v := ![-(v 0 + v 1 + v 2 + v 3)/3,
    v 0 + v 1/2 - v 3/2, -4*v 0/3 + v 1/6 + 2*v 2/3 + v 3/6, (v 3-v 1)/2]
  left_inv t := by ext i; fin_cases i <;> simp <;> ring
  right_inv t := by ext i; fin_cases i <;> simp <;> ring
  map_add' t u := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r t := by ext i; fin_cases i <;> simp <;> ring

set_option maxHeartbeats 1500000 in
/-- Explicit rational simplicial certificate, with least antiperiod 3. -/
private def raw3Certificate : ConeSystems.EvenFiniteOrder raw3.X.toLinearMap
    raw3.U.toLinearMap raw3.E.toLinearMap raw3.e raw3.c raw3.h raw3.φ 3 := by
  refine simplicialPhased raw3 P2 3 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply LinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearEquiv.coe_coe, raw3_X] <;> norm_num
  · intro k hk hanti
    by_contra hkn
    have hklt : k < 3 := by omega
    interval_cases k
    all_goals
      have hh := congrArg (fun L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) =>
        (L ![1,0] 0, L ![1,0] 1)) hanti
      simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearEquiv.coe_coe, raw3_X] at hh
      norm_num at hh
  · intro i
    fin_cases i <;> simp only [P2, raw3_e] <;> norm_num
  · intro t ht
    constructor <;> simp only [P2, raw3_c, raw3_phi] <;> norm_num <;> linarith [ht 0, ht 1]
  · intro t ht i
    fin_cases i <;> simp only [P2, raw3_U] <;> norm_num <;> linarith [ht 0, ht 1]
  · intro k hk hkn b t ht
    interval_cases k <;> cases b
    all_goals
      constructor <;> simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe, raw3_X, raw3_E,
        raw3_c, raw3_h, P2] <;> norm_num <;> linarith [ht 0, ht 1]
  · intro k hk hkn b t ht i
    interval_cases k <;> cases b <;> fin_cases i <;>
      simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe, raw3_X, raw3_E, raw3_U, P2] <;> norm_num <;> linarith [ht 0, ht 1]

set_option maxHeartbeats 1500000 in
/-- Explicit rational simplicial certificate, with least antiperiod 2. -/
private def raw4Certificate : ConeSystems.EvenFiniteOrder raw4.X.toLinearMap
    raw4.U.toLinearMap raw4.E.toLinearMap raw4.e raw4.c raw4.h raw4.φ 2 := by
  refine simplicialPhased raw4 P2 2 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply LinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearEquiv.coe_coe, raw4_X] <;> norm_num
  · intro k hk hanti
    by_contra hkn
    have hklt : k < 2 := by omega
    interval_cases k
    all_goals
      have hh := congrArg (fun L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) =>
        (L ![1,0] 0, L ![1,0] 1)) hanti
      simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearEquiv.coe_coe, raw4_X] at hh
      norm_num at hh
  · intro i
    fin_cases i <;> simp only [P2, raw4_e] <;> norm_num
  · intro t ht
    constructor <;> simp only [P2, raw4_c, raw4_phi] <;> norm_num <;> linarith [ht 0, ht 1]
  · intro t ht i
    fin_cases i <;> simp only [P2, raw4_U] <;> norm_num <;> linarith [ht 0, ht 1]
  · intro k hk hkn b t ht
    interval_cases k; cases b
    all_goals
      constructor <;> simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe, raw4_X, raw4_E,
        raw4_c, raw4_h, P2] <;> norm_num <;> linarith [ht 0, ht 1]
  · intro k hk hkn b t ht i
    interval_cases k; cases b <;> fin_cases i <;>
      simp only [pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe, raw4_X, raw4_E, raw4_U, P2] <;> norm_num <;> linarith [ht 0, ht 1]

set_option maxHeartbeats 1500000 in
/-- Explicit rational simplicial certificate, with least antiperiod 5. -/
private def raw5Certificate : ConeSystems.EvenFiniteOrder raw5.X.toLinearMap
    raw5.U.toLinearMap raw5.E.toLinearMap raw5.e raw5.c raw5.h raw5.φ 5 := by
  refine simplicialPhased raw5 P4 5 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply LinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp only [Fin.isValue, four_zero_mk, four_one_mk, four_two_mk, four_three_mk, pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearEquiv.coe_coe, raw5_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] <;> (ring_nf <;> rfl)
  · intro k hk hanti
    by_contra hkn
    have hklt : k < 5 := by omega
    interval_cases k
    all_goals
      have hh := congrArg (fun L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) =>
        (L ![1,0,0,0] 0, L ![1,0,0,0] 1)) hanti
      simp only [Fin.isValue, pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearMap.neg_apply, LinearMap.id_apply, LinearEquiv.coe_coe, raw5_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hh
      norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] at hh
  · intro i
    fin_cases i <;> simp only [Fin.isValue, P4, raw5_e] <;> norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · intro t ht
    constructor <;> simp only [Fin.isValue, P4, raw5_c, raw5_phi] <;> norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] <;> linarith [ht 0, ht 1, ht 2, ht 3]
  · intro t ht i
    fin_cases i <;> simp only [Fin.isValue, P4, raw5_U] <;> norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] <;> linarith [ht 0, ht 1, ht 2, ht 3]
  · intro k hk hkn b t ht
    interval_cases k <;> cases b
    all_goals
      constructor <;> simp only [Fin.isValue, pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe, raw5_X, raw5_E,
        raw5_c, raw5_h, P4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] <;> linarith [ht 0, ht 1, ht 2, ht 3]
  · intro k hk hkn b t ht i
    interval_cases k <;> cases b <;> fin_cases i <;>
      simp only [Fin.isValue, pow_succ', pow_zero, Module.End.mul_apply, Module.End.one_apply, LinearEquiv.coe_coe, raw5_X, raw5_E, raw5_U, P4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] <;> linarith [ht 0, ht 1, ht 2, ht 3]

/-- The explicit finite-order cone certificate on the actual canonical recurrence space. -/
def base3System : base3.EvenPhasedSystem 3 :=
  transportPhased (CompanionCoordinates.sigma base3 rfl)
    (CompanionCoordinates.sigma_X base3 rfl)
    (CompanionCoordinates.sigma_U base3 rfl)
    (CompanionCoordinates.sigma_E base3 rfl)
    (CompanionCoordinates.sigma_e base3 rfl)
    (CompanionCoordinates.sigma_c base3 rfl)
    (CompanionCoordinates.sigma_h base3 rfl)
    (CompanionCoordinates.sigma_phi base3 rfl) raw3Certificate

/-- The cited base is positive by a concrete certificate checked in the kernel. -/
theorem base3_positive : base3.PositiveBase := by
  refine ⟨?_, 3, ⟨base3System⟩⟩
  norm_num [Triple.Base, Triple.kappa2, base3, unitTriple, defect3]

/-- The explicit finite-order cone certificate on the actual canonical recurrence space. -/
def base4System : base4.EvenPhasedSystem 2 :=
  transportPhased (CompanionCoordinates.sigma base4 rfl)
    (CompanionCoordinates.sigma_X base4 rfl)
    (CompanionCoordinates.sigma_U base4 rfl)
    (CompanionCoordinates.sigma_E base4 rfl)
    (CompanionCoordinates.sigma_e base4 rfl)
    (CompanionCoordinates.sigma_c base4 rfl)
    (CompanionCoordinates.sigma_h base4 rfl)
    (CompanionCoordinates.sigma_phi base4 rfl) raw4Certificate

/-- The cited base is positive by a concrete certificate checked in the kernel. -/
theorem base4_positive : base4.PositiveBase := by
  refine ⟨?_, 2, ⟨base4System⟩⟩
  norm_num [Triple.Base, Triple.kappa2, base4, unitTriple, defect4]

/-- The explicit finite-order cone certificate on the actual canonical recurrence space. -/
def base5System : base5.EvenPhasedSystem 5 :=
  transportPhased (CompanionCoordinates.sigma base5 rfl)
    (CompanionCoordinates.sigma_X base5 rfl)
    (CompanionCoordinates.sigma_U base5 rfl)
    (CompanionCoordinates.sigma_E base5 rfl)
    (CompanionCoordinates.sigma_e base5 rfl)
    (CompanionCoordinates.sigma_c base5 rfl)
    (CompanionCoordinates.sigma_h base5 rfl)
    (CompanionCoordinates.sigma_phi base5 rfl) raw5Certificate

/-- The additional base with denominator Φ₅ is positive. -/
theorem base5_positive : base5.PositiveBase := by
  refine ⟨?_, 5, ⟨base5System⟩⟩
  norm_num [Triple.Base, Triple.kappa2, base5, unitTriple, defect5]

/-- The incompatible odd positive factor `(1,Phi3,3)`. -/
def oddFactor : Triple := base3.lift

/-- The even positive factor `(1,Phi4^2,6)`. -/
def evenFactor : Triple := unitTriple (defect4.mul defect4) 6 (by decide) (by
  change (phi4 * phi4).natDegree ≤ 6
  unfold phi4
  compute_degree; norm_num)

/-- The original odd-factor product, with no cancellation. -/
theorem odd_factor_product : oddFactor.product base4 = oddProduct := by
  rw [Triple.product_eq_productNoCancellation oddFactor base4
    (by change IsCoprime (1 : ℝ[X]) phi4; exact isCoprime_one_left)
    (by change IsCoprime (1 : ℝ[X]) phi3; exact isCoprime_one_left)]
  apply Triple.ext
  · apply CorePoly.ext
    simp [Triple.productNoCancellation, oddFactor, base3, base4, unitTriple, oddProduct,
      Triple.lift, CorePoly.mul_poly]
  · rfl
  · rfl

private theorem base4_lift_self_product : base4.lift.product base4.lift = evenFactor := by
  rw [Triple.product_eq_productNoCancellation base4.lift base4.lift
    (by change IsCoprime (1 : ℝ[X]) phi4; exact isCoprime_one_left)
    (by change IsCoprime (1 : ℝ[X]) phi4; exact isCoprime_one_left)]
  apply Triple.ext
  · apply CorePoly.ext
    simp [Triple.productNoCancellation, base4, unitTriple, Triple.lift, evenFactor,
      CorePoly.mul_poly]
  · rfl
  · rfl

/-- The original even-factor product, with no cancellation. -/
theorem even_factor_product : evenFactor.product base4 = evenProduct := by
  rw [Triple.product_eq_productNoCancellation evenFactor base4
    (by change IsCoprime (1 : ℝ[X]) phi4; exact isCoprime_one_left)
    (by change IsCoprime (1 : ℝ[X]) (phi4 * phi4); exact isCoprime_one_left)]
  apply Triple.ext
  · apply CorePoly.ext
    simp [Triple.productNoCancellation, evenFactor, base4, unitTriple, evenProduct, CorePoly.mul_poly]
  · rfl
  · rfl

/-- The additional product of the Φ₃ and Φ₅ bases has no cancellation. -/
theorem two_bases_product : base3.product base5 = basesProduct := by
  rw [Triple.product_eq_productNoCancellation base3 base5
    (by change IsCoprime (1 : ℝ[X]) phi5; exact isCoprime_one_left)
    (by change IsCoprime (1 : ℝ[X]) phi3; exact isCoprime_one_left)]
  apply Triple.ext
  · apply CorePoly.ext
    simp [Triple.productNoCancellation, base3, base5, unitTriple, basesProduct, CorePoly.mul_poly]
  · rfl
  · rfl

/-- Both factors of the incompatible odd product are positive. -/
theorem oddFactor_positive : oddFactor.PositiveAdmissible :=
  base3.lift_positiveBase base3_positive

/-- The even factor is positive by an actual product of two first lifts. -/
theorem evenFactor_positive : evenFactor.PositiveAdmissible := by
  have h := base4.lift.product_positiveAdmissible base4.lift
    (base4.lift_positiveBase base4_positive) (base4.lift_positiveBase base4_positive)
  rwa [base4_lift_self_product] at h

/-- The odd factor has a shift incompatible with the base's antiperiod two. -/
theorem oddFactor_shift_square_ne_one : oddFactor.system.X.toLinearMap ^ 2 ≠ LinearMap.id := by
  have hn : oddFactor.responseNumerator = (X + 1) ^ 2 := by
    norm_num [Triple.responseNumerator, Triple.kappa1, oddFactor, base3, unitTriple,
      Triple.lift, CorePoly.one]
  have hd : oddFactor.delta = (1-X) * (X^2-X+1) := by
    rw [Triple.delta, Triple.g, Triple.kappa2]
    change (((X+1)^(3-phi3.natDegree))*phi3).comp (-X) = _
    rw [phi3_degree]
    simp [phi3]
    ring
  have he : oddFactor.e 2 = 7 := by
    have h := response_coefficient_of_polynomial_identity oddFactor 2
      (1 + 4*X + 7*X^2) (7 - 10*X + 7*X^2) (by rw [hn, hd]; ring)
    norm_num [Polynomial.coeff_one, Polynomial.coeff_X] at h
    exact h
  intro hanti
  have h := congrArg (fun L : oddFactor.ModelSpace →ₗ[ℝ] oddFactor.ModelSpace =>
    oddFactor.system.c (L oddFactor.e)) hanti
  have hp : (oddFactor.system.X.toLinearMap ^ 2) oddFactor.e =
      (oddFactor.system.X ^ 2) oddFactor.e := by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
  change oddFactor.system.c ((oddFactor.system.X.toLinearMap ^ 2) oddFactor.e) =
    oddFactor.system.c oddFactor.e at h
  rw [hp, oddFactor.system_c_pow] at h
  change oddFactor.e 2 = oddFactor.e 0 at h
  rw [he, show oddFactor.e 0 = 1 from oddFactor.model_c_e] at h
  norm_num at h

/-- The whole finite prefix follows from one exact polynomial tail identity. -/
theorem response_prefix_of_polynomial_identity (T : Triple) {N k : ℕ}
    (hk : k < N) (P Q : ℝ[X])
    (h : T.responseNumerator - T.delta * P = X ^ N * Q) : T.e k = P.coeff k := by
  apply response_coefficient_of_polynomial_identity T k P (X ^ (N - (k+1)) * Q)
  rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k+1 ≤ N)]

 theorem thresholdExample_e_three : thresholdExample.e 3 = 3 := by
  have h := response_prefix_of_polynomial_identity thresholdExample (N := 6) (k := 3)
    (by decide) thresholdPrefix thresholdTail threshold_polynomial_identity
  norm_num [thresholdPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

 theorem thresholdExample_e_five : thresholdExample.e 5 = 3 := by
  have h := response_prefix_of_polynomial_identity thresholdExample (N := 6) (k := 5)
    (by decide) thresholdPrefix thresholdTail threshold_polynomial_identity
  norm_num [thresholdPrefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  exact h

/-- All six displayed initial coefficients of the threshold example. -/
theorem thresholdExample_initial :
    ![thresholdExample.e 0, thresholdExample.e 1, thresholdExample.e 2,
      thresholdExample.e 3, thresholdExample.e 4, thresholdExample.e 5] =
      ![(1:ℝ), 2, 1, 3, 6, 3] := by
  rw [show thresholdExample.e 0 = 1 from thresholdExample.model_c_e,
    thresholdExample_e_one, thresholdExample_e_two, thresholdExample_e_three,
    thresholdExample_e_four, thresholdExample_e_five]

/-- The proved nonpositivity witness and lifting give the stated lower bound
seven for admissible positive triples with these exact defects. -/
theorem threshold_pair_dimension_ge_seven (T : Triple)
    (hp : T.p = defect3) (hq : T.q = defect6.mul defect6)
    (hpos : T.PositiveAdmissible) : 7 ≤ T.d := by
  have hdeg : T.q.poly.natDegree = 4 := by
    rw [hq]
    change (phi6 * phi6).natDegree = 4
    unfold phi6
    compute_degree <;> norm_num
  have hmin := (T.admissible_iff).mp hpos.1
  rw [hdeg] at hmin
  by_contra hd
  have hdim : T.d = 5 ∨ T.d = 6 := by omega
  rcases hdim with hd | hd
  · have ht : T.lift = thresholdExample := by
      apply Triple.ext
      · exact hp
      · exact hq
      · change T.d + 1 = 6
        omega
    have h := T.lift_positiveAdmissible hpos
    rw [ht] at h
    exact thresholdExample_not_positive (Or.inl h)
  · have ht : T = thresholdExample := Triple.ext hp hq hd
    rw [ht] at hpos
    exact thresholdExample_not_positive (Or.inl hpos)

private def basesPrefix15 : ℝ[X] :=
  1 + 7*X + 21*X^2 + 34*X^3 + 28*X^4 - X^5 -34*X^6 -48*X^7 -34*X^8 -X^9 +
  28*X^10 +34*X^11 +21*X^12 +7*X^13 +X^14

private theorem bases_prefix_fifteen (k : ℕ) (hk : k < 15) :
    basesProduct.e k = basesPrefix15.coeff k := by
  apply response_prefix_of_polynomial_identity basesProduct hk basesPrefix15 (-(X+1)^5)
  rw [basesProduct_numerator, basesProduct_delta]
  unfold basesPrefix15
  ring

/-- The degree-six product has antiperiod fifteen. -/
theorem basesProduct_antiperiod : basesProduct.system.X.toLinearMap ^ 15 = -LinearMap.id := by
  let B := basesProduct.system.B.toLinearMap
  have hg : basesProduct.g = phi3 * phi5 := by
    rw [Triple.g, Triple.kappa2, basesProduct_q_degree]
    change (X+1)^(6-6) * (phi3*phi5) = phi3*phi5
    simp
  have hpoly : X^15 - (1 : ℝ[X]) = basesProduct.g *
      (-1+2*X-X^2-X^3+2*X^4-2*X^5+X^6+X^7-2*X^8+X^9) := by
    rw [hg]
    unfold phi3 phi5
    ring
  have h := congrArg (fun P : ℝ[X] => aeval B P) hpoly
  simp only [map_sub, map_pow, aeval_X, map_one, map_mul] at h
  rw [← basesProduct.model_B_charpoly, B.aeval_self_charpoly, zero_mul] at h
  have hB : B ^ 15 = 1 := sub_eq_zero.mp h
  have hx : basesProduct.system.X.toLinearMap = -B := by
    apply LinearMap.ext
    intro a
    change basesProduct.system.X a = -(basesProduct.system.B a)
    rw [RankOneSystem.B_apply, neg_neg]
  rw [hx, (by decide : Odd 15).neg_pow B, hB]
  rfl

/-- The asserted antiperiod fifteen is least, using exact coefficients of
the actual response rather than an order assumption. -/
theorem basesProduct_least_antiperiod (k : ℕ) (hk : 0 < k)
    (ha : basesProduct.system.X.toLinearMap ^ k = -LinearMap.id) : 15 ≤ k := by
  have hdim := dimension_le_antiperiod basesProduct hk ha
  change 6 ≤ k at hdim
  by_contra hn
  have hk15 : k < 15 := by omega
  have h0 := congrArg (fun L : basesProduct.ModelSpace →ₗ[ℝ] basesProduct.ModelSpace =>
    basesProduct.system.c (L basesProduct.e)) ha
  have hp : (basesProduct.system.X.toLinearMap ^ k) basesProduct.e =
      (basesProduct.system.X ^ k) basesProduct.e := by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
  change basesProduct.system.c ((basesProduct.system.X.toLinearMap ^ k) basesProduct.e) =
    -basesProduct.system.c basesProduct.e at h0
  rw [hp, basesProduct.system_c_pow] at h0
  change basesProduct.e k = -(basesProduct.e 0) at h0
  rw [show basesProduct.e 0 = 1 from basesProduct.model_c_e] at h0
  rw [bases_prefix_fifteen k hk15] at h0
  have hk9 : k = 9 := by
    interval_cases k
    all_goals try { norm_num [basesPrefix15, Polynomial.coeff_one, Polynomial.coeff_X] at h0 }
    all_goals rfl
  subst k
  have h1 := congrArg (fun L : basesProduct.ModelSpace →ₗ[ℝ] basesProduct.ModelSpace =>
    basesProduct.system.c (L (basesProduct.system.X basesProduct.e))) ha
  have hpow : (basesProduct.system.X.toLinearMap ^ 9) (basesProduct.system.X basesProduct.e) =
      (basesProduct.system.X ^ 9) (basesProduct.system.X basesProduct.e) := by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
  change basesProduct.system.c ((basesProduct.system.X.toLinearMap ^ 9)
    (basesProduct.system.X basesProduct.e)) =
      -basesProduct.system.c (basesProduct.system.X basesProduct.e) at h1
  rw [hpow, basesProduct.system_c_pow] at h1
  change basesProduct.e 10 = -basesProduct.e 1 at h1
  have he10 := bases_prefix_fifteen 10 (by decide)
  have he1 := bases_prefix_fifteen 1 (by decide)
  norm_num [basesPrefix15, Polynomial.coeff_one, Polynomial.coeff_X] at he10 he1
  rw [he10, he1] at h1
  norm_num at h1

private theorem base4_sigma_zero (v : Fin 2 → ℝ) :
    CompanionCoordinates.sigma base4 rfl v 0 = raw4.c v := by
  rw [CompanionCoordinates.sigma_apply]
  simp only [zpow_zero]
  rfl

private theorem base4_sigma_one (v : Fin 2 → ℝ) :
    CompanionCoordinates.sigma base4 rfl v 1 = raw4.c (raw4.X v) := by
  rw [CompanionCoordinates.sigma_apply]
  simp only [zpow_one]
  rfl

/-- The transported cone is exactly the manuscript's cone in the actual
initial sequence coordinates: `0 ≤ a₀ ≤ a₁`. -/
theorem base4System_cone_iff (a : base4.ModelSpace) :
    a ∈ base4System.C ↔ 0 ≤ a 0 ∧ a 0 ≤ a 1 := by
  change a ∈ (simplicialCone P2).map (CompanionCoordinates.sigma base4 rfl).toLinearMap ↔ _
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    change 0 ≤ CompanionCoordinates.sigma base4 rfl (P2 t) 0 ∧
      CompanionCoordinates.sigma base4 rfl (P2 t) 0 ≤ CompanionCoordinates.sigma base4 rfl (P2 t) 1
    rw [base4_sigma_zero, base4_sigma_one, raw4_c, raw4_c, raw4_X]
    constructor <;> simp only [P2] <;> norm_num <;> linarith [ht 0, ht 1]
  · rintro ⟨ha0, ha1⟩
    let t : Fin 2 → ℝ := ![a 1-a 0, 2*a 0]
    have ht : ∀ i, 0 ≤ t i := by intro i; fin_cases i <;> simp [t] <;> linarith
    have heq : CompanionCoordinates.sigma base4 rfl (P2 t) = a := by
      apply base4.modelInitialEquiv.injective
      funext i
      fin_cases i
      · simp only [Triple.modelInitialEquiv, Sequence.initialEquiv_apply]
        change CompanionCoordinates.sigma base4 rfl (P2 t) 0 = a 0
        rw [base4_sigma_zero, raw4_c]
        simp only [P2, t]
        norm_num
      · simp only [Triple.modelInitialEquiv, Sequence.initialEquiv_apply]
        change CompanionCoordinates.sigma base4 rfl (P2 t) 1 = a 1
        rw [base4_sigma_one, raw4_c, raw4_X]
        simp only [P2, t]
        norm_num; ring
    exact ⟨P2 t, ⟨t, ht, rfl⟩, heq⟩

/-! ## The two positive bases of Remark 4.6 -/

/-- The printed two-base product `(1, Φ₃ Φ₄, 4)` in Remark 4.6. -/
def bases34 : Triple := unitTriple (defect3.mul defect4) 4 (by decide) (by
  simp only [CorePoly.mul_poly, natDegree_mul defect3.ne_zero defect4.ne_zero]
  norm_num [defect3, defect4])

theorem base3_product_base4 : base3.product base4 = bases34 := by
  rw [Triple.product_eq_productNoCancellation base3 base4
    (by change IsCoprime (1 : ℝ[X]) phi4; exact isCoprime_one_left)
    (by change IsCoprime (1 : ℝ[X]) phi3; exact isCoprime_one_left)]
  apply Triple.ext
  · apply CorePoly.ext
    simp [Triple.productNoCancellation, base3, base4, unitTriple, bases34, CorePoly.mul_poly]
  · rfl
  · rfl

private theorem bases34_g : bases34.g = phi3 * phi4 := by
  have hd : bases34.q.poly.natDegree = 4 := oddProduct_q_degree
  rw [Triple.g, Triple.kappa2, hd]
  change (X + 1) ^ (4 - 4) * (phi3 * phi4) = _
  simp

private def bases34Prefix : ℝ[X] :=
  1 + 4*X + 5*X^2 - X^3 - 8*X^4 - 5*X^5 + 5*X^6 + 8*X^7 + X^8 - 5*X^9 - 4*X^10 - X^11

private theorem bases34_coeff (k : ℕ) (hk : k < 12) :
    bases34.e k = bases34Prefix.coeff k := by
  apply response_prefix_of_polynomial_identity bases34 hk bases34Prefix ((X + 1) ^ 3)
  have h : bases34.responseNumerator = (X + 1) ^ 3 := by
    norm_num [Triple.responseNumerator, Triple.kappa1, bases34, unitTriple, CorePoly.one]
  rw [h, Triple.delta, bases34_g]
  simp [phi3, phi4, bases34Prefix]
  ring

theorem bases34_period : bases34.system.X.toLinearMap ^ 12 = 1 := by
  let B := bases34.system.B.toLinearMap
  have hpoly : X ^ 12 - (1 : ℝ[X]) = bases34.g *
      (-1 + X + X^2 - 2*X^3 + 2*X^5 - X^6 - X^7 + X^8) := by
    rw [bases34_g]
    unfold phi3 phi4
    ring
  have h := congrArg (fun p : ℝ[X] => aeval B p) hpoly
  simp only [map_sub, map_pow, aeval_X, map_one, map_mul] at h
  rw [← bases34.model_B_charpoly, B.aeval_self_charpoly, zero_mul] at h
  have hx : bases34.system.X.toLinearMap = -B := by
    apply LinearMap.ext
    intro a
    change bases34.system.X a = -(bases34.system.B a)
    rw [RankOneSystem.B_apply, neg_neg]
  rw [hx, (by decide : Even 12).neg_pow B]
  exact sub_eq_zero.mp h

private theorem bases34_obs (k : ℕ) :
    bases34.system.c ((bases34.system.X.toLinearMap ^ k) bases34.e) = bases34.e k := by
  rw [show (bases34.system.X.toLinearMap ^ k) bases34.e =
      (bases34.system.X ^ k) bases34.e by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]]
  exact bases34.system_c_pow bases34.e k

/-- Every proper divisor of 12 divides 4 or 6. Neither shift fixes the seed. -/
theorem bases34_order : orderOf bases34.system.X.toLinearMap = 12 := by
  let n := orderOf bases34.system.X.toLinearMap
  have hd : n ∣ 12 := orderOf_dvd_of_pow_eq_one bases34_period
  have hle : n ≤ 12 := Nat.le_of_dvd (by decide) hd
  have hn : n ∣ 4 ∨ n ∣ 6 ∨ n = 12 := by
    interval_cases n <;> omega
  have hobs (k : ℕ) (hk : n ∣ k) : bases34.e k = 1 := by
    have hx : bases34.system.X.toLinearMap ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hk
    rw [← bases34_obs, hx]
    exact bases34.model_c_e
  rcases hn with h4 | h6 | h12
  · have h := (bases34_coeff 4 (by decide)).symm.trans (hobs 4 h4)
    norm_num [bases34Prefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  · have h := (bases34_coeff 6 (by decide)).symm.trans (hobs 6 h6)
    norm_num [bases34Prefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
  · exact h12

/-- An antiperiod would double to a period, so its residue must be 0 or 6. -/
theorem bases34_no_antiperiod (k : ℕ) : bases34.system.X.toLinearMap ^ k ≠ -LinearMap.id := by
  intro ha
  have hpow : bases34.system.X.toLinearMap ^ (k + k) = 1 := by
    rw [pow_add, ha]
    apply LinearMap.ext
    intro a
    exact neg_neg a
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [bases34_order] at hd
  have heq := pow_mod_orderOf bases34.system.X.toLinearMap k
  rw [bases34_order, ha] at heq
  have hobs : bases34.e (k % 12 : ℕ) = -1 := by
    rw [← bases34_obs, heq]
    change bases34.system.c (-bases34.e) = -1
    rw [map_neg]
    exact congrArg Neg.neg bases34.model_c_e
  rcases (show k % 12 = 0 ∨ k % 12 = 6 by omega) with h0 | h6
  · rw [h0, bases34_coeff 0 (by decide)] at hobs
    norm_num [bases34Prefix, Polynomial.coeff_one, Polynomial.coeff_X] at hobs
  · rw [h6, bases34_coeff 6 (by decide)] at hobs
    norm_num [bases34Prefix, Polynomial.coeff_one, Polynomial.coeff_X] at hobs

/-- Remark 4.6, third bullet. The example fails both the antiperiod condition
and the nonnegative observation condition. -/
theorem remark_base_products_two_bases :
    base3.PositiveBase ∧ base4.PositiveBase ∧
    let U := base3.product base4
    U.p.poly = 1 ∧ U.q.poly = phi3 * phi4 ∧ U.d = 4 ∧
    U.system.X.toLinearMap ^ 12 = 1 ∧ orderOf U.system.X.toLinearMap = 12 ∧
    (∀ k : ℕ, U.system.X.toLinearMap ^ k ≠ -LinearMap.id) ∧
    U.system.c ((U.system.X ^ 3) U.system.e) = -1 ∧ ¬U.PositiveBase := by
  rw [base3_product_base4]
  refine ⟨base3_positive, base4_positive, rfl, rfl, rfl, bases34_period, bases34_order,
    bases34_no_antiperiod, ?_, ?_⟩
  · rw [bases34.system_c_pow]
    have h := bases34_coeff 3 (by decide)
    norm_num [bases34Prefix, Polynomial.coeff_one, Polynomial.coeff_X] at h
    exact h
  · rintro ⟨_, n, ⟨L⟩⟩
    exact bases34_no_antiperiod n L.antiperiod

end HGM.ProductExamples







