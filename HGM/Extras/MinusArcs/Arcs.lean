import HGM.Extras.MinusArcs.Angles
import HGM.Extras.MinusArcs.PartialFractions
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Lift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minus arcs of roots of unity

The arc and coefficient toolkit in the minus-arc flag construction, 552–792, used by the
minus-floor construction. The angles below are indexed from zero.
-/

noncomputable section
namespace HGM.Dwork
open Polynomial

/-- The `(j+1)`st minus angle. -/
def minusAngle (N j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * Real.pi / N

/-- The initial arc containing the first `r` minus angles. -/
def minusArc (N r : ℕ) : Finset ℝ :=
  (Finset.range r).image (minusAngle N)

theorem minusAngle_strictMono (N : ℕ) (hN : 0 < N) : StrictMono (minusAngle N) := by
  intro i j hij
  unfold minusAngle
  apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hN)).2
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show 2 * i + 1 < 2 * j + 1 by omega))
    Real.pi_pos

theorem minusArc_card (N r : ℕ) (hN : 0 < N) : (minusArc N r).card = r := by
  rw [minusArc, Finset.card_image_of_injective _ (minusAngle_strictMono N hN).injective,
    Finset.card_range]

theorem minusAngle_bounds {N r j : ℕ} (hN : 0 < N) (hr : 2 * r ≤ N) (hj : j < r) :
    0 < minusAngle N j ∧ minusAngle N j < Real.pi := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · exact div_pos (mul_pos (by positivity) Real.pi_pos) hNR
  · apply (div_lt_iff₀ hNR).2
    have hij : (2 * (j : ℝ) + 1) < N := by exact_mod_cast (show 2 * j + 1 < N by omega)
    nlinarith [Real.pi_pos]

theorem minusArc_bounds {N r : ℕ} (hN : 0 < N) (hr : 2 * r ≤ N) :
    ∀ θ ∈ minusArc N r, 0 < θ ∧ θ < Real.pi := by
  intro θ hθ
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hθ
  exact minusAngle_bounds hN hr (Finset.mem_range.mp hj)

theorem minusAngle_frequency (N j : ℕ) (hN : 0 < N) :
    (N : ℝ) * minusAngle N j = ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
  unfold minusAngle
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  push_cast
  field_simp

theorem minusAngle_sin_frequency (N j : ℕ) (hN : 0 < N) :
    Real.sin ((N : ℝ) * minusAngle N j) = 0 := by
  rw [minusAngle_frequency N j hN]
  exact Real.sin_nat_mul_pi _

theorem minusAngle_cos_frequency (N j : ℕ) (hN : 0 < N) :
    Real.cos ((N : ℝ) * minusAngle N j) = -1 := by
  rw [minusAngle_frequency N j hN, Real.cos_nat_mul_pi]
  simp [pow_add, pow_mul]

/-- Antiperiodicity on the exact minus arc (`lem:periodic(a)`). -/
theorem minusAngle_U_add (N j : ℕ) (hN : 0 < N) (n : ℤ) :
    U ((N : ℤ) + n) (minusAngle N j) = -U n (minusAngle N j) := by
  unfold U
  push_cast
  rw [add_mul, Real.sin_add, minusAngle_sin_frequency N j hN,
    minusAngle_cos_frequency N j hN]
  ring

theorem minusAngle_U_sub (N j : ℕ) (hN : 0 < N) (n : ℤ) :
    U ((N : ℤ) - n) (minusAngle N j) = U n (minusAngle N j) := by
  unfold U
  push_cast
  rw [sub_mul, Real.sin_sub, minusAngle_sin_frequency N j hN,
    minusAngle_cos_frequency N j hN]
  ring

theorem minusAngle_D_reflect (N j : ℕ) (hN : 0 < N) (n : ℤ) :
    D ((N : ℤ) - 1 - n) (minusAngle N j) = D n (minusAngle N j) := by
  unfold D
  push_cast
  rw [show ((N : ℝ) - 1 - n + 1 / 2) * minusAngle N j =
    (N : ℝ) * minusAngle N j - ((n : ℝ) + 1 / 2) * minusAngle N j by ring,
    Real.sin_sub, minusAngle_sin_frequency N j hN, minusAngle_cos_frequency N j hN]
  ring

/-- Coefficientwise domination, including absolute values on the dominated side. -/
def AbsCoeffLE (P Q : ℝ[X]) : Prop := ∀ n : ℕ, |P.coeff n| ≤ Q.coeff n

theorem AbsCoeffLE.mul {P Q R S : ℝ[X]} (hP : AbsCoeffLE P R)
    (hQ : AbsCoeffLE Q S) : AbsCoeffLE (P * Q) (R * S) := by
  intro n
  rw [coeff_mul, coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.antidiagonal n, |P.coeff x.1 * Q.coeff x.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun x _ => by
      rw [abs_mul]
      exact mul_le_mul (hP x.1) (hQ x.2) (abs_nonneg _) ((abs_nonneg _).trans (hP x.1))

theorem delta_absCoeffLE (θ : ℝ) : AbsCoeffLE (delta θ) ((1 + X) ^ 2) := by
  intro n
  have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  rw [show ((1 + X : ℝ[X]) ^ 2) = 1 + C 2 * X + X ^ 2 by simp only [map_ofNat]; ring]
  simp only [delta, coeff_add, coeff_sub, coeff_one, coeff_C_mul_X, coeff_X_pow]
  by_cases h0 : n = 0
  · subst n; norm_num
  by_cases h1 : n = 1
  · subst n
    norm_num [abs_mul]
    linarith
  by_cases h2 : n = 2
  · subst n; norm_num
  · simp [h0, h1, h2]

/-- The absolute coefficient estimate underlying `lem:domination(i)`. -/
theorem deltaSet_absCoeffLE (T : Finset ℝ) :
    AbsCoeffLE (deltaSet T) ((1 + X) ^ (2 * T.card)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro n
    by_cases hn : n = 0 <;> simp [deltaSet, coeff_one, hn]
  | @insert θ T hθ ih =>
    rw [deltaSet, Finset.prod_insert hθ, Finset.card_insert_of_notMem hθ]
    rw [show 2 * (T.card + 1) = 2 + 2 * T.card by omega, pow_add]
    exact (delta_absCoeffLE θ).mul ih

theorem deltaSet_coeff_le (T : Finset ℝ) (j : ℕ) :
    (deltaSet T).coeff j ≤ ((1 + X : ℝ[X]) ^ (2 * T.card)).coeff j :=
  (le_abs_self _).trans (deltaSet_absCoeffLE T j)

/-- The first spare-factor comparison in `lem:domination(i)`. -/
theorem deltaSet_spare_left (T : Finset ℝ) (j : ℕ) :
    (X * (1 + X) ^ (2 * T.card)).coeff j ≤
      ((1 + X) ^ (2 * T.card + 1) - deltaSet T).coeff j := by
  have h := deltaSet_coeff_le T j
  have he : (1 + X : ℝ[X]) ^ (2 * T.card + 1) - deltaSet T =
      (1 + X) ^ (2 * T.card) - deltaSet T + X * (1 + X) ^ (2 * T.card) := by
    rw [pow_succ]
    ring
  rw [he, coeff_add, coeff_sub]
  linarith

/-- The second spare-factor comparison in `lem:domination(i)`. -/
theorem deltaSet_spare_right (T : Finset ℝ) (j : ℕ) :
    ((1 + X : ℝ[X]) ^ (2 * T.card)).coeff j ≤
      ((1 + X) ^ (2 * T.card + 1) - X * deltaSet T).coeff j := by
  have he : (1 + X : ℝ[X]) ^ (2 * T.card + 1) - X * deltaSet T =
      (1 + X) ^ (2 * T.card) + X * ((1 + X) ^ (2 * T.card) - deltaSet T) := by
    rw [pow_succ]
    ring
  rw [he, coeff_add]
  have hn : 0 ≤ (X * ((1 + X) ^ (2 * T.card) - deltaSet T)).coeff j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, coeff_sub]
      exact sub_nonneg.mpr (deltaSet_coeff_le T j)
  linarith

/-- A sine factorial, used only at indices strictly less than `N`. -/
def sineFactorial (N k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, Real.sin (((i : ℝ) + 1) * Real.pi / N)

@[simp] theorem sineFactorial_zero (N : ℕ) : sineFactorial N 0 = 1 := by
  simp [sineFactorial]

theorem sineFactorial_succ (N k : ℕ) :
    sineFactorial N (k + 1) = sineFactorial N k * Real.sin (((k : ℝ) + 1) * Real.pi / N) := by
  exact Finset.prod_range_succ _ _

theorem sineFactorial_pos {N k : ℕ} (hk : k < N) : 0 < sineFactorial N k := by
  apply Finset.prod_pos
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (by positivity) Real.pi_pos) hN
  · apply (div_lt_iff₀ hN).2
    have hik : (i : ℝ) + 1 < N := by exact_mod_cast (show i + 1 < N by omega)
    nlinarith [Real.pi_pos]

/-- The sine binomial, extended by zero above its row. -/
def sineBinomialNat (N L j : ℕ) : ℝ :=
  if j ≤ L then sineFactorial N L / (sineFactorial N j * sineFactorial N (L - j)) else 0

/-- Integer indexing agrees with the manuscript's zero convention. -/
def sineBinomial (N L : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j then sineBinomialNat N L j.toNat else 0

theorem sineBinomialNat_symm (N L j : ℕ) (hj : j ≤ L) :
    sineBinomialNat N L j = sineBinomialNat N L (L - j) := by
  simp only [sineBinomialNat, if_pos hj, if_pos (Nat.sub_le L j), Nat.sub_sub_self hj]
  rw [mul_comm]

theorem sineBinomialNat_pos {N L j : ℕ} (hL : L < N) (hj : j ≤ L) :
    0 < sineBinomialNat N L j := by
  rw [sineBinomialNat, if_pos hj]
  exact div_pos (sineFactorial_pos hL)
    (mul_pos (sineFactorial_pos (lt_of_le_of_lt hj hL))
      (sineFactorial_pos (lt_of_le_of_lt (Nat.sub_le L j) hL)))

@[simp] theorem sineBinomialNat_zero {N L : ℕ} (hL : L < N) :
    sineBinomialNat N L 0 = 1 := by
  rw [sineBinomialNat, if_pos (Nat.zero_le _), sineFactorial_zero, one_mul, Nat.sub_zero,
    div_self (ne_of_gt (sineFactorial_pos hL))]

theorem sineBinomialNat_product {N L j : ℕ} (hL : L < N) (hj : j ≤ L) :
    sineBinomialNat N L j =
      ∏ i ∈ Finset.range j, Real.sin (((L - i : ℕ) : ℝ) * Real.pi / N) /
        Real.sin (((i : ℝ) + 1) * Real.pi / N) := by
  have hsplit : ∀ j ≤ L, sineFactorial N L = sineFactorial N (L - j) *
      ∏ i ∈ Finset.range j, Real.sin (((L - i : ℕ) : ℝ) * Real.pi / N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [ih (by omega), Finset.prod_range_succ]
      have he : L - j = L - (j + 1) + 1 := by omega
      conv_lhs => rw [he, sineFactorial_succ]
      have heR : ((L - (j + 1) : ℕ) : ℝ) + 1 = ((L - j : ℕ) : ℝ) := by
        exact_mod_cast he.symm
      rw [heR]
      ring
  rw [sineBinomialNat, if_pos hj, Finset.prod_div_distrib, ← sineFactorial]
  rw [hsplit j hj]
  have hd := ne_of_gt (sineFactorial_pos (lt_of_le_of_lt (Nat.sub_le L j) hL))
  have he := ne_of_gt (sineFactorial_pos (lt_of_le_of_lt hj hL))
  field_simp
  simp only [mul_comm]

theorem sineBinomialNat_succ {N L j : ℕ} (hL : L < N) (hj : j < L) :
    sineBinomialNat N L (j + 1) = sineBinomialNat N L j *
      (Real.sin (((L - j : ℕ) : ℝ) * Real.pi / N) /
        Real.sin (((j : ℝ) + 1) * Real.pi / N)) := by
  rw [sineBinomialNat_product hL (by omega), sineBinomialNat_product hL hj.le,
    Finset.prod_range_succ]

private theorem sin_le_sin_between {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : b ≤ Real.pi - a) : Real.sin a ≤ Real.sin b := by
  by_cases hb : b ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  · rw [← Real.sin_pi_sub b]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

theorem sineBinomialNat_step_le {N L j : ℕ} (hL : L < N) (hj : j < L)
    (hhalf : 2 * (j + 1) ≤ L + 1) :
    sineBinomialNat N L j ≤ sineBinomialNat N L (j + 1) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hjR : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have ha : 0 < ((j : ℝ) + 1) * Real.pi / N := div_pos (mul_pos hjR Real.pi_pos) hN
  have hb : ((j : ℝ) + 1) * Real.pi / N < Real.pi := by
    apply (div_lt_iff₀ hN).2
    have hlt : (j : ℝ) + 1 < N := by exact_mod_cast (show j + 1 < N by omega)
    nlinarith [Real.pi_pos]
  have hs : Real.sin (((j : ℝ) + 1) * Real.pi / N) ≤
      Real.sin (((L - j : ℕ) : ℝ) * Real.pi / N) := by
    apply sin_le_sin_between ha.le
    · apply (div_le_div_iff_of_pos_right hN).2
      have hh : (j : ℝ) + 1 ≤ (L - j : ℕ) := by exact_mod_cast (show j + 1 ≤ L - j by omega)
      exact mul_le_mul_of_nonneg_right hh Real.pi_pos.le
    · apply (le_sub_iff_add_le).2
      rw [← add_div]
      apply (div_le_iff₀ hN).2
      have he : ((L - j : ℕ) : ℝ) + ((j : ℝ) + 1) ≤ N := by
        exact_mod_cast (show L - j + (j + 1) ≤ N by omega)
      nlinarith [Real.pi_pos]
  rw [sineBinomialNat_succ hL hj]
  have hr : 1 ≤ Real.sin (((L - j : ℕ) : ℝ) * Real.pi / N) /
      Real.sin (((j : ℝ) + 1) * Real.pi / N) :=
    (le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi ha hb)).2 (by simpa using hs)
  exact le_mul_of_one_le_right (sineBinomialNat_pos hL hj.le).le hr

private theorem sineBinomialNat_one_le_left {N L : ℕ} (hL : L < N) :
    ∀ j ≤ L, 2 * j ≤ L + 1 → 1 ≤ sineBinomialNat N L j := by
  intro j
  induction j with
  | zero => simp [sineBinomialNat_zero hL]
  | succ j ih =>
    intro hj hh
    exact (ih (by omega) (by omega)).trans (sineBinomialNat_step_le hL (by omega) hh)

/-- The lower bound on every sine-binomial coefficient used by minus floors. -/
theorem sineBinomialNat_one_le {N L j : ℕ} (hL : L < N) (hj : j ≤ L) :
    1 ≤ sineBinomialNat N L j := by
  by_cases hh : 2 * j ≤ L + 1
  · exact sineBinomialNat_one_le_left hL j hj hh
  · rw [sineBinomialNat_symm N L j hj]
    exact sineBinomialNat_one_le_left hL (L - j) (Nat.sub_le _ _) (by omega)

/-- The sine-binomial polynomial, with the literal manuscript coefficients. -/
def sinePolynomial (N L : ℕ) : ℝ[X] :=
  Polynomial.ofFn (L + 1) (fun j => sineBinomialNat N L j)

theorem sinePolynomial_coeff (N L j : ℕ) :
    (sinePolynomial N L).coeff j = sineBinomialNat N L j := by
  classical
  by_cases hj : j ≤ L
  · exact Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega)
  · rw [sinePolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega),
      sineBinomialNat, if_neg hj]

def minusG (N r : ℕ) : ℝ[X] := sinePolynomial N (N - 2 * r)
def minusB (N r : ℕ) : ℝ[X] := (1 + X) ^ (2 * r - 2) * minusG N r
def minusb (N r : ℕ) : ℝ[X] := (1 + X) ^ (2 * r - 3) * minusG N r

/-- The coefficient at an integer degree, zero for negative degrees. -/
def icoeff (P : ℝ[X]) (j : ℤ) : ℝ := if 0 ≤ j then P.coeff j.toNat else 0

private structure CoeffInterval (P : ℝ[X]) (d : ℕ) : Prop where
  first : P.coeff 0 = 1
  last : P.coeff d = 1
  one_le : ∀ j ≤ d, 1 ≤ P.coeff j
  vanish : ∀ j, d < j → P.coeff j = 0

private theorem CoeffInterval.nonneg {P : ℝ[X]} {d : ℕ} (h : CoeffInterval P d)
    (j : ℕ) : 0 ≤ P.coeff j := by
  by_cases hj : j ≤ d
  · exact zero_le_one.trans (h.one_le j hj)
  · rw [h.vanish j (by omega)]

private theorem coeff_one_add_X_mul (P : ℝ[X]) (j : ℕ) :
    ((1 + X) * P).coeff (j + 1) = P.coeff (j + 1) + P.coeff j := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul]

private theorem CoeffInterval.one_add_X_mul {P : ℝ[X]} {d : ℕ}
    (h : CoeffInterval P d) : CoeffInterval ((1 + X) * P) (d + 1) := by
  constructor
  · rw [mul_coeff_zero, coeff_add, coeff_one_zero, coeff_X_zero, add_zero, one_mul, h.first]
  · rw [coeff_one_add_X_mul, h.vanish (d + 1) (by omega), h.last, zero_add]
  · intro j hj
    cases j with
    | zero =>
      rw [mul_coeff_zero, coeff_add, coeff_one_zero, coeff_X_zero, add_zero, one_mul, h.first]
    | succ j =>
      rw [coeff_one_add_X_mul]
      linarith [h.nonneg (j + 1), h.one_le j (by omega)]
  · intro j hj
    cases j with
    | zero => omega
    | succ j => rw [coeff_one_add_X_mul, h.vanish (j + 1) (by omega), h.vanish j (by omega), add_zero]

private theorem CoeffInterval.one_add_X_pow_mul {P : ℝ[X]} {d : ℕ}
    (h : CoeffInterval P d) (a : ℕ) : CoeffInterval ((1 + X) ^ a * P) (a + d) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [show (1 + X) ^ (a + 1) * P = (1 + X) * ((1 + X) ^ a * P) by rw [pow_succ]; ring]
    convert ih.one_add_X_mul using 1
    omega

private theorem sinePolynomial_interval {N L : ℕ} (hL : L < N) :
    CoeffInterval (sinePolynomial N L) L := by
  constructor
  · rw [sinePolynomial_coeff, sineBinomialNat_zero hL]
  · rw [sinePolynomial_coeff, sineBinomialNat_symm N L L le_rfl, Nat.sub_self,
      sineBinomialNat_zero hL]
  · intro j hj
    rw [sinePolynomial_coeff]
    exact sineBinomialNat_one_le hL hj
  · intro j hj
    rw [sinePolynomial_coeff, sineBinomialNat, if_neg (by omega)]

private theorem minusb_interval {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N) :
    CoeffInterval (minusb N r) (N - 3) := by
  have hL : N - 2 * r < N := by omega
  have h := (sinePolynomial_interval hL).one_add_X_pow_mul (2 * r - 3)
  change CoeffInterval ((1 + X) ^ (2 * r - 3) * sinePolynomial N (N - 2 * r)) (N - 3)
  convert h using 1
  omega

/-- The endpoint coefficients of the exact minus polynomial. -/
theorem minusb_zero {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N) :
    icoeff (minusb N r) 0 = 1 := by
  simpa [icoeff] using (minusb_interval hr hNr).first

theorem minusb_top {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N) :
    icoeff (minusb N r) ((N : ℤ) - 3) = 1 := by
  rw [show (N : ℤ) - 3 = ((N - 3 : ℕ) : ℤ) by omega]
  simpa [icoeff] using (minusb_interval hr hNr).last

theorem minusb_nonneg {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N) (j : ℤ) :
    0 ≤ icoeff (minusb N r) j := by
  unfold icoeff
  split_ifs
  · exact (minusb_interval hr hNr).nonneg _
  · exact le_rfl

/-- The strict interior lower bound used in the compensation inequalities. -/
theorem minusb_interior {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N) (j : ℤ)
    (hj : 1 ≤ j) (hjN : j ≤ (N : ℤ) - 4) : 2 ≤ icoeff (minusb N r) j := by
  have hL : N - 2 * r < N := by omega
  have hI := (sinePolynomial_interval hL).one_add_X_pow_mul (2 * r - 4)
  have he : minusb N r = (1 + X) * ((1 + X) ^ (2 * r - 4) * minusG N r) := by
    unfold minusb
    rw [show 2 * r - 3 = (2 * r - 4) + 1 by omega, pow_succ]
    ring
  have hjpos : 1 ≤ j.toNat := by omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.toNat ≠ 0)
  rw [icoeff, if_pos (by omega), he, hi, coeff_one_add_X_mul]
  have h1 := hI.one_le (i + 1) (by omega)
  have h0 := hI.one_le i (by omega)
  change 1 ≤ ((1 + X) ^ (2 * r - 4) * minusG N r).coeff (i + 1) at h1
  change 1 ≤ ((1 + X) ^ (2 * r - 4) * minusG N r).coeff i at h0
  linarith

theorem minusb_natDegree {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N) :
    (minusb N r).natDegree = N - 3 := by
  have hI := minusb_interval hr hNr
  exact natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr hI.vanish) (by rw [hI.last]; norm_num)

section GeometricProduct
variable {R : Type*} [CommRing R]

/-- A geometric string of linear factors. -/
def geometricProduct (a q : R) (L : ℕ) : R[X] :=
  ∏ l ∈ Finset.range L, (1 - C (a * q ^ l) * X)

theorem geometricProduct_succ (a q : R) (L : ℕ) :
    geometricProduct a q (L + 1) = geometricProduct a q L * (1 - C (a * q ^ L) * X) := by
  exact Finset.prod_range_succ _ _

theorem geometricProduct_natDegree_le (a q : R) (L : ℕ) :
    (geometricProduct a q L).natDegree ≤ L := by
  induction L with
  | zero => simp [geometricProduct]
  | succ L ih =>
    rw [geometricProduct_succ]
    have hl : (1 - C (a * q ^ L) * X : R[X]).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · simpa using natDegree_C_mul_X_pow_le (a * q ^ L) 1
    exact natDegree_mul_le_of_le ih hl

theorem geometricProduct_coeff_top (a q : R) (L : ℕ) :
    (geometricProduct a q L).coeff L = ∏ l ∈ Finset.range L, -(a * q ^ l) := by
  classical
  let f : ℕ → R[X] := fun l => 1 - C (a * q ^ l) * X
  have hd : ∀ l ∈ Finset.range L, (f l).natDegree ≤ 1 := by
    intro l _
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · simpa [f] using natDegree_C_mul_X_pow_le (a * q ^ l) 1
  have hc := Polynomial.coeff_prod_of_natDegree_le (s := Finset.range L) f 1 hd
  simpa only [geometricProduct, f, Finset.card_range, Nat.mul_one, coeff_sub, coeff_one,
    Polynomial.coeff_C_mul_X, one_ne_zero, ↓reduceIte, zero_sub] using hc

private theorem linear_factor_comp (b q : R) :
    (1 - C b * X : R[X]).comp (C q * X) = 1 - C (b * q) * X := by
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul]

theorem geometricProduct_telescope (a q : R) (L : ℕ) :
    (1 - C a * X) * (geometricProduct a q L).comp (C q * X) =
      (1 - C (a * q ^ L) * X) * geometricProduct a q L := by
  induction L with
  | zero => simp [geometricProduct]
  | succ L ih =>
    have hs : (geometricProduct a q (L + 1)).comp (C q * X) =
        (geometricProduct a q L).comp (C q * X) *
          (1 - C (a * q ^ (L + 1)) * X) := by
      rw [geometricProduct_succ, mul_comp, linear_factor_comp]
      simp only [pow_succ, mul_assoc]
    rw [hs, ← mul_assoc, ih, geometricProduct_succ]
    ring

private theorem coeff_linear_factor_mul (b : R) (f : R[X]) (n : ℕ) :
    ((1 - C b * X) * f).coeff (n + 1) = f.coeff (n + 1) - b * f.coeff n := by
  have he : (1 - C b * X) * f = f - C b * (f * X) := by ring
  rw [he, coeff_sub, coeff_C_mul, coeff_mul_X]

/-- The finite-product coefficient recurrence, without a Gaussian-binomial
background theory. -/
theorem geometricProduct_coeff_recurrence (a q : R) (L n : ℕ) :
    (q ^ (n + 1) - 1) * (geometricProduct a q L).coeff (n + 1) =
      a * (q ^ n - q ^ L) * (geometricProduct a q L).coeff n := by
  have h := congrArg (fun f : R[X] => f.coeff (n + 1)) (geometricProduct_telescope a q L)
  simp only [coeff_linear_factor_mul, comp_C_mul_X_coeff] at h
  linear_combination h

@[simp] theorem geometricProduct_coeff_zero (a q : R) (L : ℕ) :
    (geometricProduct a q L).coeff 0 = 1 := by
  classical
  simp [geometricProduct, Polynomial.coeff_zero_prod]

end GeometricProduct

/-- The unit-circle phase, for finite-product calculations only. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_pow (x : ℝ) (n : ℕ) : phase x ^ n = phase ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← phase_add]
    congr 1
    push_cast
    ring

theorem phase_ne_zero (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem phase_pi : phase Real.pi = -1 := Complex.exp_pi_mul_I

@[simp] theorem phase_two_pi : phase (2 * Real.pi) = 1 := by
  rw [show 2 * Real.pi = Real.pi + Real.pi by ring, phase_add, phase_pi]
  norm_num

theorem phase_sum_neg (x : ℝ) : phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  simp only [phase, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos]
  ring

theorem phase_mul_neg (x : ℝ) : phase x * phase (-x) = 1 := by
  rw [← phase_add, add_neg_cancel, phase_zero]

theorem phase_two_pi_sub (x : ℝ) : phase (2 * Real.pi - x) = phase (-x) := by
  rw [show 2 * Real.pi - x = -x + 2 * Real.pi by ring,
    phase_add, phase_two_pi, mul_one]

theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

private theorem centered_exponent_sum (x : ℝ) (L : ℕ) :
    (∑ l ∈ Finset.range L, (1 - (L : ℝ) + 2 * (l : ℝ)) * x) = 0 := by
  cases L with
  | zero => simp
  | succ m =>
    have hsN := Finset.sum_range_id_mul_two (m + 1)
    simp only [Nat.add_sub_cancel] at hsN
    have hs : (∑ l ∈ Finset.range (m + 1), (l : ℝ)) * 2 =
        ((m : ℝ) + 1) * (m : ℝ) := by
      have hs' := congrArg (fun z : ℕ => (z : ℝ)) hsN
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hs'
    rw [← Finset.sum_mul]
    have hsum : (∑ l ∈ Finset.range (m + 1),
        (1 - ((m + 1 : ℕ) : ℝ) + 2 * (l : ℝ))) = 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]
      push_cast
      nlinarith [hs]
    rw [hsum, zero_mul]

private theorem phase_sub_neg (x : ℝ) :
    phase x - phase (-x) = 2 * Complex.I * (Real.sin x : ℂ) := by
  simp only [phase, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_sin]
  ring

theorem phase_sub (x y : ℝ) : phase x - phase y =
    2 * Complex.I * phase ((x + y) / 2) * (Real.sin ((x - y) / 2) : ℂ) := by
  have hx : phase x = phase ((x + y) / 2) * phase ((x - y) / 2) := by
    rw [← phase_add]
    congr 1
    ring
  have hy : phase y = phase ((x + y) / 2) * phase (-((x - y) / 2)) := by
    rw [← phase_add]
    congr 1
    ring
  rw [hx, hy, ← mul_sub, phase_sub_neg]
  ring

/-- The centered geometric string has real sine-binomial coefficients. -/
def centeredProduct (x : ℝ) (L : ℕ) : ℂ[X] :=
  geometricProduct (-phase ((1 - (L : ℝ)) * x)) (phase (2 * x)) L

theorem centeredProduct_coeff_top (x : ℝ) (L : ℕ) :
    (centeredProduct x L).coeff L = 1 := by
  rw [centeredProduct, geometricProduct_coeff_top]
  have hf (l : ℕ) :
      -((-phase ((1 - (L : ℝ)) * x)) * phase (2 * x) ^ l) =
        phase ((1 - (L : ℝ) + 2 * (l : ℝ)) * x) := by
    calc
      _ = phase ((1 - (L : ℝ)) * x) * phase (2 * x) ^ l := by ring
      _ = phase ((1 - (L : ℝ)) * x + (l : ℝ) * (2 * x)) := by rw [phase_pow, ← phase_add]
      _ = _ := by congr 1; ring
  simp_rw [hf]
  rw [← phase_sum, centered_exponent_sum, phase_zero]

private theorem phase_step_difference (x : ℝ) (n : ℕ) :
    phase (2 * x) ^ (n + 1) - 1 =
      2 * Complex.I * phase (((n : ℝ) + 1) * x) *
        (Real.sin (((n : ℝ) + 1) * x) : ℂ) := by
  rw [phase_pow, ← phase_zero, phase_sub]
  push_cast
  congr 2 <;> congr 1 <;> ring

private theorem centered_phase_difference (x : ℝ) (L n : ℕ) :
    (-phase ((1 - (L : ℝ)) * x)) * (phase (2 * x) ^ n - phase (2 * x) ^ L) =
      2 * Complex.I * phase (((n : ℝ) + 1) * x) *
        (Real.sin (((L : ℝ) - n) * x) : ℂ) := by
  rw [phase_pow, phase_pow, phase_sub]
  have hm : (1 - (L : ℝ)) * x + ((n : ℝ) * (2 * x) + (L : ℝ) * (2 * x)) / 2 =
      ((n : ℝ) + 1) * x := by ring
  have hs : ((n : ℝ) * (2 * x) - (L : ℝ) * (2 * x)) / 2 = -(((L : ℝ) - n) * x) := by ring
  rw [hs, Real.sin_neg, Complex.ofReal_neg]
  calc
    _ = 2 * Complex.I *
        (phase ((1 - (L : ℝ)) * x) *
          phase (((n : ℝ) * (2 * x) + (L : ℝ) * (2 * x)) / 2)) *
        (Real.sin (((L : ℝ) - n) * x) : ℂ) := by ring
    _ = _ := by rw [← phase_add, hm]

theorem centered_phase_ratio (x : ℝ) (L n : ℕ)
    (hs : Real.sin (((n : ℝ) + 1) * x) ≠ 0) :
    (-phase ((1 - (L : ℝ)) * x)) * (phase (2 * x) ^ n - phase (2 * x) ^ L) =
      (phase (2 * x) ^ (n + 1) - 1) *
        (Real.sin (((L : ℝ) - n) * x) / Real.sin (((n : ℝ) + 1) * x) : ℝ) := by
  rw [centered_phase_difference, phase_step_difference]
  have hsC : (Real.sin (((n : ℝ) + 1) * x) : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [Complex.ofReal_div]
  field_simp [hsC]

private theorem sine_step_pos {N j : ℕ} (hj : j + 1 < N) :
    0 < Real.sin (((j : ℝ) + 1) * (Real.pi / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by positivity) (div_pos Real.pi_pos hN)
  · rw [← mul_div_assoc]
    apply (div_lt_iff₀ hN).2
    have hjN : (j : ℝ) + 1 < N := by exact_mod_cast hj
    nlinarith [Real.pi_pos]

private theorem phase_step_ne_zero {N j : ℕ} (hj : j + 1 < N) :
    phase (2 * (Real.pi / N)) ^ (j + 1) - 1 ≠ 0 := by
  rw [phase_step_difference]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (phase_ne_zero _)) (by exact_mod_cast (ne_of_gt (sine_step_pos hj)))

/-- Exact identification of each actual product coefficient with its sine
binomial, rather than a replacement sequence of coefficients. -/
theorem centeredProduct_coeff {N L : ℕ} (hL : L < N) :
    ∀ j ≤ L, (centeredProduct (Real.pi / N) L).coeff j = (sineBinomialNat N L j : ℂ) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [sineBinomialNat_zero hL]
    exact geometricProduct_coeff_zero _ _ _
  | succ j ih =>
    intro hj
    have hjL : j < L := by omega
    have hs := ne_of_gt (sine_step_pos (show j + 1 < N by omega))
    have ih' := ih hjL.le
    change (geometricProduct (-phase ((1 - (L : ℝ)) * (Real.pi / N)))
      (phase (2 * (Real.pi / N))) L).coeff j = (sineBinomialNat N L j : ℂ) at ih'
    apply mul_left_cancel₀ (phase_step_ne_zero (show j + 1 < N by omega))
    change (phase (2 * (Real.pi / N)) ^ (j + 1) - 1) *
      (geometricProduct (-phase ((1 - (L : ℝ)) * (Real.pi / N)))
        (phase (2 * (Real.pi / N))) L).coeff (j + 1) = _
    rw [geometricProduct_coeff_recurrence, ih',
      centered_phase_ratio _ L j hs, sineBinomialNat_succ hL hjL]
    simp only [Complex.ofReal_mul, mul_div_assoc, Nat.cast_sub hjL.le]
    ring

theorem centeredProduct_eq_sinePolynomial {N L : ℕ} (hL : L < N) :
    centeredProduct (Real.pi / N) L = (sinePolynomial N L).map Complex.ofRealHom := by
  ext j
  rw [coeff_map, sinePolynomial_coeff]
  by_cases hj : j ≤ L
  · exact centeredProduct_coeff hL j hj
  · have hb : (centeredProduct (Real.pi / N) L).natDegree ≤ L :=
      geometricProduct_natDegree_le _ _ L
    rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),
      sineBinomialNat, if_neg hj]
    rfl

private theorem centeredProduct_full_coeff_zero {N : ℕ} (hN : 0 < N) :
    ∀ j : ℕ, 0 < j → j < N → (centeredProduct (Real.pi / N) N).coeff j = 0 := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hjN
    apply mul_left_cancel₀ (phase_step_ne_zero hjN)
    change (phase (2 * (Real.pi / N)) ^ (j + 1) - 1) *
      (geometricProduct (-phase ((1 - (N : ℝ)) * (Real.pi / N)))
        (phase (2 * (Real.pi / N))) N).coeff (j + 1) = _
    rw [geometricProduct_coeff_recurrence, mul_zero]
    by_cases hj0 : j = 0
    · subst j
      rw [centered_phase_difference]
      have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
      simp only [Nat.cast_zero, sub_zero]
      rw [show (N : ℝ) * (Real.pi / N) = Real.pi by field_simp,
        Real.sin_pi, Complex.ofReal_zero, mul_zero, zero_mul]
    · have ih' := ih (by omega) (by omega)
      change (geometricProduct (-phase ((1 - (N : ℝ)) * (Real.pi / N)))
        (phase (2 * (Real.pi / N))) N).coeff j = 0 at ih'
      rw [ih', mul_zero]

/-- The full odd-residue product is exactly `1+t^N`. -/
theorem centeredProduct_full (N : ℕ) (hN : 0 < N) :
    centeredProduct (Real.pi / N) N = 1 + (X : ℂ[X]) ^ N := by
  ext j
  rw [coeff_add, coeff_one, coeff_X_pow]
  by_cases hj0 : j = 0
  · subst j
    rw [if_pos rfl, if_neg (by omega), add_zero]
    exact geometricProduct_coeff_zero _ _ _
  by_cases hjN : j = N
  · subst j
    rw [if_neg (by omega), if_pos rfl, zero_add, centeredProduct_coeff_top]
  · rw [if_neg hj0, if_neg hjN, zero_add]
    by_cases hj : j < N
    · exact centeredProduct_full_coeff_zero hN j (by omega) hj
    · have hd : (centeredProduct (Real.pi / N) N).natDegree ≤ N :=
        geometricProduct_natDegree_le _ _ _
      exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))

/-- A consecutive string of actual odd-residue roots. -/
def phaseString (N start len : ℕ) : ℂ[X] :=
  ∏ l ∈ Finset.range len, (1 - C (phase (minusAngle N (start + l))) * X)

theorem phaseString_geometric (N start len : ℕ) :
    phaseString N start len =
      geometricProduct (phase (minusAngle N start)) (phase (2 * (Real.pi / N))) len := by
  unfold phaseString geometricProduct
  apply Finset.prod_congr rfl
  intro l _
  have he : phase (minusAngle N (start + l)) =
      phase (minusAngle N start) * phase (2 * (Real.pi / N)) ^ l := by
    rw [phase_pow, ← phase_add]
    congr 1
    unfold minusAngle
    push_cast
    ring
  rw [he]

theorem phaseString_add (N start L M : ℕ) :
    phaseString N start (L + M) = phaseString N start L * phaseString N (start + L) M := by
  unfold phaseString
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]

theorem phaseString_centered {N r L : ℕ} (hN : 0 < N) (hL : 2 * r + L = N) :
    phaseString N r L = centeredProduct (Real.pi / N) L := by
  rw [phaseString_geometric, centeredProduct]
  congr 1
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hLR : 2 * (r : ℝ) + L = N := by exact_mod_cast hL
  have he : minusAngle N r = (1 - (L : ℝ)) * (Real.pi / N) + Real.pi := by
    calc
      _ = (2 * (r : ℝ) + 1) * (Real.pi / N) := by unfold minusAngle; ring
      _ = ((1 - (L : ℝ)) + N) * (Real.pi / N) := by rw [← hLR]; ring
      _ = _ := by field_simp
  rw [he, phase_add, phase_pi]
  ring

private theorem minusAngle_reflect {N r i : ℕ} (hN : 0 < N) (hr : r ≤ N) (hi : i < r) :
    minusAngle N (N - r + (r - 1 - i)) = 2 * Real.pi - minusAngle N i := by
  have he : N - r + (r - 1 - i) = N - 1 - i := by omega
  rw [he]
  unfold minusAngle
  rw [Nat.cast_sub (show i ≤ N - 1 by omega), Nat.cast_sub (show 1 ≤ N by omega)]
  push_cast
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
  ring

theorem phaseString_last {N r : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    phaseString N (N - r) r =
      ∏ i ∈ Finset.range r, (1 - C (phase (-minusAngle N i)) * X) := by
  rw [phaseString, ← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro i hi
  rw [minusAngle_reflect hN hr (Finset.mem_range.mp hi), phase_two_pi_sub]

theorem delta_phase_factors (θ : ℝ) :
    (delta θ).map Complex.ofRealHom =
      (1 - C (phase θ) * X) * (1 - C (phase (-θ)) * X) := by
  have he : (1 - C (phase θ) * X) * (1 - C (phase (-θ)) * X) =
      1 - C (phase θ + phase (-θ)) * X + C (phase θ * phase (-θ)) * X ^ 2 := by
    simp only [map_add, map_mul]
    ring
  rw [he, phase_sum_neg, phase_mul_neg]
  simp [delta]

theorem minusArc_delta_factors (N r : ℕ) (hN : 0 < N) (hr : r ≤ N) :
    (deltaSet (minusArc N r)).map Complex.ofRealHom = phaseString N 0 r * phaseString N (N - r) r := by
  classical
  rw [phaseString_last hN hr, phaseString]
  simp only [Nat.zero_add]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← delta_phase_factors]
  unfold deltaSet minusArc
  rw [Polynomial.map_prod, Finset.prod_image]
  exact (minusAngle_strictMono N hN).injective.injOn

/-- The actual initial minus arc times its sine-binomial complement is
`1+t^N` (`lem:sine-polys(a)`). -/
theorem minusArc_mul_minusG {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) (hNr : 2 * r ≤ N) :
    deltaSet (minusArc N r) * minusG N r = 1 + (X : ℝ[X]) ^ N := by
  have hL : N - 2 * r < N := by omega
  have hsum : 2 * r + (N - 2 * r) = N := by omega
  have hwhole : phaseString N 0 N =
      phaseString N 0 r * phaseString N r (N - 2 * r) * phaseString N (N - r) r := by
    calc
      _ = phaseString N 0 (r + ((N - 2 * r) + r)) := by congr 1; omega
      _ = _ := by
        rw [phaseString_add, phaseString_add]
        simp only [Nat.zero_add]
        rw [show r + (N - 2 * r) = N - r by omega]
        ring
  have hcenter : phaseString N r (N - 2 * r) = (minusG N r).map Complex.ofRealHom := by
    rw [phaseString_centered hN hsum, minusG, centeredProduct_eq_sinePolynomial hL]
  have hfull : phaseString N 0 N = 1 + (X : ℂ[X]) ^ N := by
    rw [phaseString_centered hN (by omega), centeredProduct_full N hN]
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [Polynomial.map_mul, minusArc_delta_factors N r hN (by omega)]
  rw [← hcenter]
  have he := hwhole.symm.trans hfull
  simpa only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
    mul_assoc, mul_left_comm, mul_comm] using he

theorem minusArc_nonempty {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) :
    (minusArc N r).Nonempty := by
  apply Finset.card_pos.mp
  rw [minusArc_card N r hN]
  omega

theorem minusArc_subset (N : ℕ) {s r : ℕ} (hs : s ≤ r) : minusArc N s ⊆ minusArc N r :=
  Finset.image_subset_image (Finset.range_mono hs)

theorem minusArc_sdiff_card {N r s : ℕ} (hN : 0 < N) (hs : s ≤ r) :
    (minusArc N r \ minusArc N s).card = r - s := by
  rw [Finset.card_sdiff_of_subset (minusArc_subset N hs),
    minusArc_card N r hN, minusArc_card N s hN]

theorem deltaSet_sdiff_mul {A T : Finset ℝ} (hA : A ⊆ T) :
    deltaSet T = deltaSet A * deltaSet (T \ A) := by
  classical
  simpa only [deltaSet, mul_comm] using (Finset.prod_sdiff (f := delta) hA).symm

/-- Nonnegative coefficients, used to preserve the coefficient comparisons. -/
def CoeffNonneg (P : ℝ[X]) : Prop := ∀ j : ℕ, 0 ≤ P.coeff j

theorem CoeffNonneg.mul {P Q : ℝ[X]} (hP : CoeffNonneg P) (hQ : CoeffNonneg Q) :
    CoeffNonneg (P * Q) := by
  intro j
  rw [coeff_mul]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hP a.1) (hQ a.2)

theorem coeffNonneg_X : CoeffNonneg (X : ℝ[X]) := by
  intro j
  rw [coeff_X]
  split_ifs <;> norm_num

theorem coeffNonneg_one_add_X_pow (a : ℕ) : CoeffNonneg ((1 + X : ℝ[X]) ^ a) := by
  intro j
  rw [coeff_one_add_X_pow]
  positivity

theorem coeffNonneg_deltaSet_difference (T : Finset ℝ) :
    CoeffNonneg ((1 + X) ^ (2 * T.card) - deltaSet T) := by
  intro j
  rw [coeff_sub]
  exact sub_nonneg.mpr (deltaSet_coeff_le T j)

theorem minusG_coeffNonneg {N r : ℕ} (hr : 1 ≤ r) (hNr : 2 * r ≤ N) :
    CoeffNonneg (minusG N r) :=
  (sinePolynomial_interval (show N - 2 * r < N by omega)).nonneg

private theorem minusB_interval {N r : ℕ} (hr : 1 ≤ r) (hNr : 2 * r ≤ N) :
    CoeffInterval (minusB N r) (N - 2) := by
  have hL : N - 2 * r < N := by omega
  have h := (sinePolynomial_interval hL).one_add_X_pow_mul (2 * r - 2)
  change CoeffInterval ((1 + X) ^ (2 * r - 2) * sinePolynomial N (N - 2 * r)) (N - 2)
  convert h using 1
  omega

theorem minusB_coeffNonneg {N r : ℕ} (hr : 1 ≤ r) (hNr : 2 * r ≤ N) :
    CoeffNonneg (minusB N r) := (minusB_interval hr hNr).nonneg

@[simp] theorem icoeff_natCast (P : ℝ[X]) (j : ℕ) : icoeff P (j : ℤ) = P.coeff j := by
  simp [icoeff]

theorem icoeff_add (P Q : ℝ[X]) (j : ℤ) :
    icoeff (P + Q) j = icoeff P j + icoeff Q j := by
  unfold icoeff
  split_ifs <;> simp [coeff_add]

theorem icoeff_X_mul (P : ℝ[X]) (j : ℤ) :
    icoeff (X * P) j = icoeff P (j - 1) := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj
    cases j with
    | zero => simp [icoeff]
    | succ j =>
      rw [icoeff_natCast, coeff_X_mul]
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, icoeff_natCast]
  · have hj' : ¬0 ≤ j - 1 := by omega
    simp only [icoeff, if_neg hj, if_neg hj']

theorem coeff_X_mul_eq_icoeff (P : ℝ[X]) (j : ℕ) :
    (X * P).coeff j = icoeff P ((j : ℤ) - 1) := by
  rw [← icoeff_natCast, icoeff_X_mul]

/-- A direct coefficient cutoff; no inverse-series hypothesis is imposed. -/
theorem series_coeff_cutoff {N k : ℕ} (H : PowerSeries ℝ) (P : ℝ[X])
    (h : H * (1 + PowerSeries.X ^ N) = (P : PowerSeries ℝ)) (hk : k < N) :
    PowerSeries.coeff k H = P.coeff k := by
  have hc := congrArg (fun Q : PowerSeries ℝ => PowerSeries.coeff k Q) h
  dsimp only at hc
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul_X_pow',
    if_neg (by omega), add_zero, Polynomial.coeff_coe] at hc
  exact hc

theorem minus_average_U_series_mul {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hNr : 2 * r ≤ N) :
    PowerSeries.mk (fun k : ℕ => average (minusArc N r) (fun θ => U (k : ℤ) θ)) *
      (1 + PowerSeries.X ^ N) = ((X * minusB N r : ℝ[X]) : PowerSeries ℝ) := by
  have hU := average_U_series_mul_deltaSet (minusArc_nonempty hN hr) (minusArc_bounds hN hNr)
  rw [minusArc_card N r hN] at hU
  have hf := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) (minusArc_mul_minusG hN hr hNr)
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X] at hf
  rw [← hf, ← mul_assoc, hU]
  simp only [minusB, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
  ring

theorem minus_average_D_series_mul {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hNr : 2 * r ≤ N) :
    PowerSeries.mk (fun k : ℕ => average (minusArc N r) (fun θ => D (k : ℤ) θ)) *
      (1 + PowerSeries.X ^ N) =
      (((1 + X) ^ (2 * r - 1) * minusG N r : ℝ[X]) : PowerSeries ℝ) := by
  have hD := average_D_series_mul_deltaSet (minusArc_nonempty hN hr) (minusArc_bounds hN hNr)
  rw [minusArc_card N r hN] at hD
  have hf := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) (minusArc_mul_minusG hN hr hNr)
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X] at hf
  rw [← hf, ← mul_assoc, hD]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]

theorem minus_average_D_div_w_series_mul {N r : ℕ} (hN : 0 < N) (hr : 2 ≤ r)
    (hNr : 2 * r ≤ N) :
    PowerSeries.mk (fun k : ℕ => average (minusArc N r) (fun θ => D (k : ℤ) θ / w θ)) *
      (1 + PowerSeries.X ^ N) = ((X * minusb N r : ℝ[X]) : PowerSeries ℝ) := by
  have hc : 2 ≤ (minusArc N r).card := by rw [minusArc_card N r hN]; exact hr
  have hD := average_D_div_w_series_mul_deltaSet hc (minusArc_bounds hN hNr)
  rw [minusArc_card N r hN] at hD
  have hf := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ))
    (minusArc_mul_minusG hN (by omega : 1 ≤ r) hNr)
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X] at hf
  rw [← hf, ← mul_assoc, hD]
  simp only [minusb, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
  ring

/-- The exact minus-arc average in `lem:averages-Sr(a)`. -/
theorem minus_average_U {N r k : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hNr : 2 * r ≤ N) (hk : k < N) :
    average (minusArc N r) (fun θ => U (k : ℤ) θ) = icoeff (minusB N r) ((k : ℤ) - 1) := by
  have h := series_coeff_cutoff _ _ (minus_average_U_series_mul hN hr hNr) hk
  simpa only [PowerSeries.coeff_mk, coeff_X_mul_eq_icoeff] using h

theorem minus_average_D_div_w {N r k : ℕ} (hN : 0 < N) (hr : 2 ≤ r)
    (hNr : 2 * r ≤ N) (hk : k < N) :
    average (minusArc N r) (fun θ => D (k : ℤ) θ / w θ) =
      icoeff (minusb N r) ((k : ℤ) - 1) := by
  have h := series_coeff_cutoff _ _ (minus_average_D_div_w_series_mul hN hr hNr) hk
  simpa only [PowerSeries.coeff_mk, coeff_X_mul_eq_icoeff] using h

theorem minusB_eq_one_add_X_mul_minusb {N r : ℕ} (hr : 2 ≤ r) :
    minusB N r = (1 + X) * minusb N r := by
  unfold minusB minusb
  rw [show 2 * r - 2 = (2 * r - 3) + 1 by omega, pow_succ]
  ring

theorem minus_average_U_eq_minusb {N r k : ℕ} (hN : 0 < N) (hr : 2 ≤ r)
    (hNr : 2 * r ≤ N) (hk : k < N) :
    average (minusArc N r) (fun θ => U (k : ℤ) θ) =
      icoeff (minusb N r) ((k : ℤ) - 1) + icoeff (minusb N r) ((k : ℤ) - 2) := by
  rw [minus_average_U hN (by omega) hNr hk, minusB_eq_one_add_X_mul_minusb hr,
    add_mul, one_mul, icoeff_add, icoeff_X_mul]
  congr 1
  congr 1
  omega

theorem minus_average_U_N {N r : ℕ} (hN : 0 < N) :
    average (minusArc N r) (fun θ => U (N : ℤ) θ) = 0 := by
  unfold average
  apply Finset.sum_eq_zero
  intro θ hθ
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hθ
  have h := minusAngle_U_sub N j hN 0
  simp only [sub_zero, U_zero] at h
  change epsilon (minusArc N r) (minusAngle N j) * U (N : ℤ) (minusAngle N j) = 0
  rw [h, mul_zero]

theorem minus_average_U_nonneg {N r k : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hNr : 2 * r ≤ N) (hk : k < N) :
    0 ≤ average (minusArc N r) (fun θ => U (k : ℤ) θ) := by
  have h := series_coeff_cutoff _ _ (minus_average_U_series_mul hN hr hNr) hk
  simp only [PowerSeries.coeff_mk] at h
  rw [h]
  exact (coeffNonneg_X.mul (minusB_coeffNonneg hr hNr)) k

theorem minus_average_w_sub_one_D_div_w {N r k : ℕ} (hN : 0 < N) (hr : 2 ≤ r)
    (hNr : 2 * r ≤ N) (hk : k < N) :
    average (minusArc N r) (fun θ => (w θ - 1) * D (k : ℤ) θ / w θ) =
      icoeff ((1 + X + X ^ 2) * minusb N r) (k : ℤ) := by
  have havg : average (minusArc N r) (fun θ => (w θ - 1) * D (k : ℤ) θ / w θ) =
      average (minusArc N r) (fun θ => D (k : ℤ) θ) -
        average (minusArc N r) (fun θ => D (k : ℤ) θ / w θ) := by
    rw [← average_sub]
    apply average_congr
    intro θ hθ
    have hw := ne_of_gt (w_pos (minusArc_bounds hN hNr θ hθ))
    field_simp
  have hD := series_coeff_cutoff _ _ (minus_average_D_series_mul hN (by omega) hNr) hk
  simp only [PowerSeries.coeff_mk] at hD
  rw [havg, hD, minus_average_D_div_w hN hr hNr hk, ← coeff_X_mul_eq_icoeff,
    ← coeff_sub, icoeff_natCast]
  congr 1
  unfold minusb
  rw [show 2 * r - 1 = (2 * r - 3) + 2 by omega, pow_add]
  ring

/-- Subset domination for the actual minus-arc averages
(`lem:domination(ii)`, minus case). -/
theorem minus_average_U_domination {N r k : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hNr : 2 * r ≤ N) (hk : k < N) (A : Finset ℝ) (hA : A.Nonempty)
    (hAS : A ⊆ minusArc N r) :
    average A (fun θ => U (k : ℤ) θ) ≤ average (minusArc N r) (fun θ => U (k : ℤ) θ) := by
  classical
  let T := minusArc N r \ A
  let HS : PowerSeries ℝ :=
    PowerSeries.mk (fun n : ℕ => average (minusArc N r) (fun θ => U (n : ℤ) θ))
  let HA : PowerSeries ℝ :=
    PowerSeries.mk (fun n : ℕ => average A (fun θ => U (n : ℤ) θ))
  let P : ℝ[X] := X * (1 + X) ^ (2 * A.card - 2) *
    ((1 + X) ^ (2 * T.card) - deltaSet T) * minusG N r
  have hcard : T.card + A.card = r := by
    simpa only [T, minusArc_card N r hN] using Finset.card_sdiff_add_card_eq_card hAS
  have hapos : 1 ≤ A.card := hA.card_pos
  have hexp : (2 * A.card - 2) + 2 * T.card = 2 * r - 2 := by omega
  have hdelta : deltaSet (minusArc N r) = deltaSet A * deltaSet T := deltaSet_sdiff_mul hAS
  have hS : HS * (deltaSet (minusArc N r) : PowerSeries ℝ) =
      PowerSeries.X * (1 + PowerSeries.X) ^ (2 * r - 2) := by
    simpa only [HS, minusArc_card N r hN] using
      average_U_series_mul_deltaSet (minusArc_nonempty hN hr) (minusArc_bounds hN hNr)
  have hTA : ∀ θ ∈ A, 0 < θ ∧ θ < Real.pi := fun θ hθ => minusArc_bounds hN hNr θ (hAS hθ)
  have hAseries : HA * (deltaSet A : PowerSeries ℝ) =
      PowerSeries.X * (1 + PowerSeries.X) ^ (2 * A.card - 2) :=
    average_U_series_mul_deltaSet hA hTA
  have hAfull : HA * (deltaSet (minusArc N r) : PowerSeries ℝ) =
      (PowerSeries.X * (1 + PowerSeries.X) ^ (2 * A.card - 2)) *
        (deltaSet T : PowerSeries ℝ) := by
    rw [hdelta, Polynomial.coe_mul, ← mul_assoc, hAseries]
  have hpoly : (X * (1 + X) ^ (2 * r - 2) -
      X * (1 + X) ^ (2 * A.card - 2) * deltaSet T : ℝ[X]) =
      X * (1 + X) ^ (2 * A.card - 2) * ((1 + X) ^ (2 * T.card) - deltaSet T) := by
    rw [← hexp, pow_add]
    ring
  have hpolyPS := congrArg (fun Q : ℝ[X] => (Q : PowerSeries ℝ)) hpoly
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] at hpolyPS
  have hf := congrArg (fun Q : ℝ[X] => (Q : PowerSeries ℝ)) (minusArc_mul_minusG hN hr hNr)
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X] at hf
  have hdiff : (HS - HA) * (1 + PowerSeries.X ^ N) = (P : PowerSeries ℝ) := by
    rw [← hf, ← mul_assoc, sub_mul, hS, hAfull, hpolyPS]
    simp only [P, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow,
      Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  have hc := series_coeff_cutoff (HS - HA) P hdiff hk
  simp only [map_sub, HS, HA, PowerSeries.coeff_mk] at hc
  have hpos : 0 ≤ P.coeff k :=
    (((coeffNonneg_X.mul (coeffNonneg_one_add_X_pow _)).mul
      (coeffNonneg_deltaSet_difference T)).mul (minusG_coeffNonneg hr hNr)) k
  linarith

end HGM.Dwork
