import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Spectral data

Definitions and elementary spectral identities from Part I,
Definition `def:admissible` and equation `eq:model-recip`.
-/

noncomputable section
open Polynomial
open scoped nonZeroDivisors

namespace HGM

/-- A defect in Definition `def:admissible`. Reciprocity is polynomial reversal. -/
structure CorePoly where
  poly : ℝ[X]
  monic : poly.Monic
  reciprocal : poly.reverse = poly
  even_degree : Even poly.natDegree
  at_one_ne_zero : poly.eval 1 ≠ 0
  at_neg_one_ne_zero : poly.eval (-1) ≠ 0

namespace CorePoly

@[ext] theorem ext {p q : CorePoly} (h : p.poly = q.poly) : p = q := by
  cases p
  cases q
  cases h
  rfl


@[simp] theorem ne_zero (p : CorePoly) : p.poly ≠ 0 := p.monic.ne_zero

@[simp] theorem coeff_zero (p : CorePoly) : p.poly.coeff 0 = 1 := by
  rw [← p.reciprocal, Polynomial.coeff_zero_reverse, p.monic.leadingCoeff]

@[simp] theorem eval_zero (p : CorePoly) : p.poly.eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, p.coeff_zero]

/-- The constant defect, explicitly allowed in `def:admissible`. -/
def one : CorePoly where
  poly := 1
  monic := monic_one
  reciprocal := by rw [← C_1, reverse_C]
  even_degree := by exact ⟨0, by rw [natDegree_one]⟩
  at_one_ne_zero := by simp
  at_neg_one_ne_zero := by simp

@[simp] theorem one_poly : one.poly = 1 := rfl

/-- Products of defects are defects. -/
def mul (p q : CorePoly) : CorePoly where
  poly := p.poly * q.poly
  monic := p.monic.mul q.monic
  reciprocal := by rw [reverse_mul_of_domain, p.reciprocal, q.reciprocal]
  even_degree := by
    rw [natDegree_mul p.ne_zero q.ne_zero]
    exact p.even_degree.add q.even_degree
  at_one_ne_zero := by simpa using mul_ne_zero p.at_one_ne_zero q.at_one_ne_zero
  at_neg_one_ne_zero := by simpa using mul_ne_zero p.at_neg_one_ne_zero q.at_neg_one_ne_zero

@[simp] theorem mul_poly (p q : CorePoly) : (mul p q).poly = p.poly * q.poly := rfl

/-- The polynomial operation `pᵛ(x) = p(-x)`. -/
def veePoly (p : ℝ[X]) : ℝ[X] := p.comp (-X)

@[simp] theorem veePoly_natDegree (p : ℝ[X]) : (veePoly p).natDegree = p.natDegree :=
  natDegree_eq_of_degree_eq (degree_comp_neg_X (p := p))

@[simp] theorem veePoly_coeff (p : ℝ[X]) (i : ℕ) :
    (veePoly p).coeff i = p.coeff i * (-1) ^ i := by
  simpa [veePoly] using (comp_C_mul_X_coeff (p := p) (r := (-1 : ℝ)) (n := i))

private theorem revAt_sign (n i : ℕ) (heven : Even n) :
    (-1 : ℝ) ^ (Polynomial.revAt n i) = (-1) ^ i := by
  by_cases hi : i ≤ n
  · rw [revAt_le hi]
    have hab : (-1 : ℝ) ^ (n - i) * (-1) ^ i = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hi, heven.neg_one_pow]
    have hsq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℝ) ^ (n - i) = ((-1) ^ (n - i) * (-1) ^ i) * (-1) ^ i := by
        rw [mul_assoc, hsq, mul_one]
      _ = (-1) ^ i := by rw [hab, one_mul]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

/-- Even degree is precisely what makes substitution by `-X` preserve monicity
and reciprocity for defects, as used in `lem:product-W`(c). -/
def vee (p : CorePoly) : CorePoly where
  poly := veePoly p.poly
  monic := by
    rw [Monic, veePoly, comp_neg_X_leadingCoeff_eq, p.monic.leadingCoeff,
      p.even_degree.neg_one_pow, mul_one]
  reciprocal := by
    ext i
    rw [coeff_reverse, veePoly_natDegree, veePoly_coeff, veePoly_coeff]
    have hp : p.poly.reverse.coeff i = p.poly.coeff i := congrArg (fun u : ℝ[X] => u.coeff i) p.reciprocal
    rw [coeff_reverse] at hp
    rw [hp, revAt_sign _ _ p.even_degree]
  even_degree := by simpa using p.even_degree
  at_one_ne_zero := by simpa [veePoly, eval_comp] using p.at_neg_one_ne_zero
  at_neg_one_ne_zero := by simpa [veePoly, eval_comp] using p.at_one_ne_zero

@[simp] theorem vee_poly (p : CorePoly) : p.vee.poly = p.poly.comp (-X) := rfl
@[simp] theorem vee_natDegree (p : CorePoly) : p.vee.poly.natDegree = p.poly.natDegree :=
  veePoly_natDegree _

@[simp] theorem vee_vee_poly (p : CorePoly) : p.vee.vee.poly = p.poly := by
  exact comp_neg_X_comp_neg_X _

end CorePoly

/-- Triples include bases; only admissibility requires the second endpoint multiplicity to be positive. -/
structure Triple where
  p : CorePoly
  q : CorePoly
  d : ℕ
  coprime : IsCoprime p.poly q.poly
  p_degree_lt : p.poly.natDegree < d
  q_degree_le : q.poly.natDegree ≤ d

namespace Triple

@[ext] theorem ext {T U : Triple} (hp : T.p = U.p) (hq : T.q = U.q)
    (hd : T.d = U.d) : T = U := by
  cases T
  cases U
  cases hp
  cases hq
  cases hd
  rfl


def kappa1 (T : Triple) : ℕ := T.d - T.p.poly.natDegree
def kappa2 (T : Triple) : ℕ := T.d - T.q.poly.natDegree
def f (T : Triple) : ℝ[X] := (X - 1) ^ T.kappa1 * T.p.poly
def g (T : Triple) : ℝ[X] := (X + 1) ^ T.kappa2 * T.q.poly
def nu (T : Triple) : ℝ := (-1) ^ T.d
def Admissible (T : Triple) : Prop := 0 < T.kappa2
def Base (T : Triple) : Prop := T.kappa2 = 0

@[simp] theorem kappa1_add_degree (T : Triple) :
    T.kappa1 + T.p.poly.natDegree = T.d := Nat.sub_add_cancel (Nat.le_of_lt T.p_degree_lt)
@[simp] theorem kappa2_add_degree (T : Triple) :
    T.kappa2 + T.q.poly.natDegree = T.d := Nat.sub_add_cancel T.q_degree_le

theorem kappa1_pos (T : Triple) : 0 < T.kappa1 := Nat.sub_pos_of_lt T.p_degree_lt

theorem admissible_iff (T : Triple) : T.Admissible ↔ T.q.poly.natDegree < T.d :=
  Nat.sub_pos_iff_lt

theorem base_iff (T : Triple) : T.Base ↔ T.d = T.q.poly.natDegree := by
  simp only [Base, kappa2, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => Nat.le_antisymm h T.q_degree_le, fun h => h.le⟩

theorem base_even (T : Triple) (h : T.Base) : Even T.d := by
  rw [T.base_iff.mp h]
  exact T.q.even_degree

theorem f_monic (T : Triple) : T.f.Monic := (monic_X_sub_C 1).pow T.kappa1 |>.mul T.p.monic

theorem g_monic (T : Triple) : T.g.Monic := by
  have h : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  exact (h.pow T.kappa2).mul T.q.monic

@[simp] theorem f_ne_zero (T : Triple) : T.f ≠ 0 := T.f_monic.ne_zero
@[simp] theorem g_ne_zero (T : Triple) : T.g ≠ 0 := T.g_monic.ne_zero

@[simp] theorem f_natDegree (T : Triple) : T.f.natDegree = T.d := by
  unfold f
  change (((X - C (1 : ℝ)) ^ T.kappa1) * T.p.poly).natDegree = T.d
  rw [natDegree_mul ((monic_X_sub_C (1 : ℝ)).pow T.kappa1).ne_zero T.p.ne_zero,
    natDegree_pow, natDegree_X_sub_C, mul_one, kappa1_add_degree]

@[simp] theorem g_natDegree (T : Triple) : T.g.natDegree = T.d := by
  have h : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  unfold g
  rw [natDegree_mul (h.pow T.kappa2).ne_zero T.q.ne_zero,
    natDegree_pow]
  have hdeg : (X + 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℝ)
  rw [hdeg, mul_one, kappa2_add_degree]

theorem neg_one_pow_kappa1 (T : Triple) : (-1 : ℝ) ^ T.kappa1 = T.nu := by
  unfold nu
  rw [← T.kappa1_add_degree, pow_add, T.p.even_degree.neg_one_pow, mul_one]

@[simp] theorem f_eval_zero (T : Triple) : T.f.eval 0 = T.nu := by
  simpa [f] using T.neg_one_pow_kappa1

@[simp] theorem g_eval_zero (T : Triple) : T.g.eval 0 = 1 := by simp [g]

@[simp] theorem f_eval_one (T : Triple) : T.f.eval 1 = 0 := by
  simp [f, zero_pow (Nat.ne_of_gt T.kappa1_pos)]

theorem f_eval_neg_one_ne_zero (T : Triple) : T.f.eval (-1) ≠ 0 := by
  simp only [f, eval_mul, eval_pow, eval_sub, eval_X, eval_one]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) T.p.at_neg_one_ne_zero

theorem g_eval_one_ne_zero (T : Triple) : T.g.eval 1 ≠ 0 := by
  simp only [g, eval_mul, eval_pow, eval_add, eval_X, eval_one]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) T.q.at_one_ne_zero

theorem g_eval_neg_one (T : Triple) (h : T.Admissible) : T.g.eval (-1) = 0 := by
  simp [g, zero_pow (Nat.ne_of_gt h)]

@[simp] theorem nu_sq (T : Triple) : T.nu ^ 2 = 1 := by
  unfold nu
  rw [← pow_mul, mul_comm T.d 2, pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_kappa2 (T : Triple) : (-1 : ℝ) ^ T.kappa2 = T.nu := by
  unfold nu
  rw [← T.kappa2_add_degree, pow_add, T.q.even_degree.neg_one_pow, mul_one]

/-- Duality in Definition `def:product`, whose domain is admissible triples. -/
def dual (T : Triple) (h : T.Admissible) : Triple where
  p := T.q.vee
  q := T.p.vee
  d := T.d
  coprime := by
    simpa only [CorePoly.vee_poly, coe_compRingHom_apply] using
      T.coprime.symm.map (compRingHom (-X))
  p_degree_lt := by
    rw [CorePoly.vee_natDegree]
    exact T.admissible_iff.mp h
  q_degree_le := by
    rw [CorePoly.vee_natDegree]
    exact Nat.le_of_lt T.p_degree_lt

@[simp] theorem dual_d (T : Triple) (h : T.Admissible) : (T.dual h).d = T.d := rfl
@[simp] theorem dual_kappa1 (T : Triple) (h : T.Admissible) :
    (T.dual h).kappa1 = T.kappa2 := by
  change T.d - T.q.vee.poly.natDegree = T.d - T.q.poly.natDegree
  rw [CorePoly.vee_natDegree]
@[simp] theorem dual_kappa2 (T : Triple) (h : T.Admissible) :
    (T.dual h).kappa2 = T.kappa1 := by
  change T.d - T.p.vee.poly.natDegree = T.d - T.p.poly.natDegree
  rw [CorePoly.vee_natDegree]
@[simp] theorem dual_nu (T : Triple) (h : T.Admissible) : (T.dual h).nu = T.nu := rfl

theorem dual_admissible (T : Triple) (h : T.Admissible) : (T.dual h).Admissible := by
  simpa only [Admissible, dual_kappa2] using T.kappa1_pos

/-- Duality is involutive on admissible triples. -/
theorem dual_dual (T : Triple) (h : T.Admissible) :
    (T.dual h).dual (T.dual_admissible h) = T := by
  apply Triple.ext
  · apply CorePoly.ext
    exact CorePoly.vee_vee_poly T.p
  · apply CorePoly.ext
    exact CorePoly.vee_vee_poly T.q
  · rfl

/-- Increasing the dimension is the lift in Definition `def:admissible`. -/
def lift (T : Triple) : Triple where
  p := T.p
  q := T.q
  d := T.d + 1
  coprime := T.coprime
  p_degree_lt := by have := T.p_degree_lt; omega
  q_degree_le := by have := T.q_degree_le; omega

@[simp] theorem lift_kappa1 (T : Triple) : T.lift.kappa1 = T.kappa1 + 1 := by
  change T.d + 1 - T.p.poly.natDegree = (T.d - T.p.poly.natDegree) + 1
  have := T.p_degree_lt
  omega
@[simp] theorem lift_kappa2 (T : Triple) : T.lift.kappa2 = T.kappa2 + 1 := by
  change T.d + 1 - T.q.poly.natDegree = (T.d - T.q.poly.natDegree) + 1
  have := T.q_degree_le
  omega

theorem lift_admissible (T : Triple) : T.lift.Admissible := by
  unfold Admissible
  rw [lift_kappa2]
  exact Nat.zero_lt_succ _

@[simp] theorem lift_f (T : Triple) : T.lift.f = (X - 1) * T.f := by
  simp only [f, lift_kappa1]
  change (X - 1) ^ (T.kappa1 + 1) * T.p.poly = (X - 1) * ((X - 1) ^ T.kappa1 * T.p.poly)
  rw [pow_succ]
  ring
@[simp] theorem lift_g (T : Triple) : T.lift.g = (X + 1) * T.g := by
  simp only [g, lift_kappa2]
  change (X + 1) ^ (T.kappa2 + 1) * T.q.poly = (X + 1) * ((X + 1) ^ T.kappa2 * T.q.poly)
  rw [pow_succ]
  ring
@[simp] theorem lift_nu (T : Triple) : T.lift.nu = -T.nu := by simp [nu, lift, pow_succ]

/-- The exact no-cancellation case of Definition `def:product`. -/
def productNoCancellation (T U : Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly) : Triple where
  p := T.p.mul U.p
  q := T.q.mul U.q
  d := T.d + U.d
  coprime := (T.coprime.mul_right hpq).mul_left (hqp.mul_right U.coprime)
  p_degree_lt := by
    simp only [CorePoly.mul_poly, natDegree_mul T.p.ne_zero U.p.ne_zero]
    have := T.p_degree_lt
    have := U.p_degree_lt
    omega
  q_degree_le := by
    simp only [CorePoly.mul_poly, natDegree_mul T.q.ne_zero U.q.ne_zero]
    exact Nat.add_le_add T.q_degree_le U.q_degree_le

@[simp] theorem productNoCancellation_kappa1 (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).kappa1 = T.kappa1 + U.kappa1 := by
  simp only [kappa1, productNoCancellation, CorePoly.mul_poly,
    natDegree_mul T.p.ne_zero U.p.ne_zero]
  have := T.p_degree_lt
  have := U.p_degree_lt
  omega

@[simp] theorem productNoCancellation_kappa2 (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).kappa2 = T.kappa2 + U.kappa2 := by
  simp only [kappa2, productNoCancellation, CorePoly.mul_poly,
    natDegree_mul T.q.ne_zero U.q.ne_zero]
  have := T.q_degree_le
  have := U.q_degree_le
  omega

@[simp] theorem productNoCancellation_f (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).f = T.f * U.f := by
  simp only [f, productNoCancellation_kappa1]
  change (X - 1) ^ (T.kappa1 + U.kappa1) * (T.p.poly * U.p.poly) =
    ((X - 1) ^ T.kappa1 * T.p.poly) * ((X - 1) ^ U.kappa1 * U.p.poly)
  rw [pow_add]
  ring

@[simp] theorem productNoCancellation_g (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).g = T.g * U.g := by
  simp only [g, productNoCancellation_kappa2]
  change (X + 1) ^ (T.kappa2 + U.kappa2) * (T.q.poly * U.q.poly) =
    ((X + 1) ^ T.kappa2 * T.q.poly) * ((X + 1) ^ U.kappa2 * U.q.poly)
  rw [pow_add]
  ring

@[simp] theorem productNoCancellation_nu (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).nu = T.nu * U.nu := by simp [nu, productNoCancellation, pow_add]

theorem productNoCancellation_admissible_iff (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).Admissible ↔ T.Admissible ∨ U.Admissible := by
  simp only [Admissible, productNoCancellation_kappa2]
  omega

theorem productNoCancellation_base_iff (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).Base ↔ T.Base ∧ U.Base := by
  simp only [Base, productNoCancellation_kappa2, Nat.add_eq_zero_iff]

/-- Reversal distributes over powers in the polynomial domain. -/
private theorem reverse_pow_real (u : ℝ[X]) (n : ℕ) :
    (u ^ n).reverse = u.reverse ^ n := by
  induction n with
  | zero => simp only [pow_zero]; rw [← C_1, reverse_C]
  | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

private theorem reverse_X_sub_one : (X - 1 : ℝ[X]).reverse = -(X - 1) := by
  have hx : (X : ℝ[X]).reverse = 1 := by
    simpa only [Polynomial.reverse, natDegree_X] using (Polynomial.reflect_one_X (R := ℝ))
  rw [show (X - 1 : ℝ[X]) = X + C (-1 : ℝ) by simp [sub_eq_add_neg]]
  rw [reverse_add_C, hx, natDegree_X, pow_one]
  simp only [C_neg, C_1, neg_one_mul]
  ring

private theorem reverse_X_add_one : (X + 1 : ℝ[X]).reverse = X + 1 := by
  have hx : (X : ℝ[X]).reverse = 1 := by
    simpa only [Polynomial.reverse, natDegree_X] using (Polynomial.reflect_one_X (R := ℝ))
  change (X + C (1 : ℝ)).reverse = X + 1
  rw [reverse_add_C, hx, natDegree_X, pow_one]
  simp [add_comm]

/-- The two reversal identities in equation `eq:model-recip`. -/
theorem f_reverse (T : Triple) : T.f.reverse = C T.nu * T.f := by
  rw [f, reverse_mul_of_domain, reverse_pow_real, reverse_X_sub_one,
    T.p.reciprocal, neg_pow]
  have h : (-1 : ℝ[X]) ^ T.kappa1 = C T.nu := by
    rw [← C_1, ← C_neg, ← C_pow, T.neg_one_pow_kappa1]
  rw [h]
  ring

theorem g_reverse (T : Triple) : T.g.reverse = T.g := by
  rw [g, reverse_mul_of_domain, reverse_pow_real, reverse_X_add_one, T.q.reciprocal]

/-- Coefficient form of the first identity in `eq:model-recip`. -/
theorem f_coeff_reciprocity (T : Triple) (i : ℕ) (hi : i ≤ T.d) :
    T.f.coeff (T.d - i) = T.nu * T.f.coeff i := by
  have h : T.f.reverse.coeff i = (C T.nu * T.f).coeff i :=
    congrArg (fun u : ℝ[X] => u.coeff i) T.f_reverse
  simpa only [coeff_reverse, f_natDegree, revAt_le hi, coeff_C_mul] using h

/-- Coefficient form of the second identity in `eq:model-recip`. -/
theorem g_coeff_reciprocity (T : Triple) (i : ℕ) (hi : i ≤ T.d) :
    T.g.coeff (T.d - i) = T.g.coeff i := by
  have h : T.g.reverse.coeff i = T.g.coeff i :=
    congrArg (fun u : ℝ[X] => u.coeff i) T.g_reverse
  simpa only [coeff_reverse, g_natDegree, revAt_le hi] using h

/-- Spectral polynomial formula for the dual, `lem:product-W`(c). -/
theorem dual_f (T : Triple) (h : T.Admissible) :
    (T.dual h).f = C T.nu * T.g.comp (-X) := by
  have hpow : (-1 : ℝ[X]) ^ T.kappa2 = C T.nu := by
    rw [← C_1, ← C_neg, ← C_pow, T.neg_one_pow_kappa2]
  have hsign : C T.nu * C T.nu = (1 : ℝ[X]) := by
    rw [← C_mul, ← pow_two, T.nu_sq, C_1]
  have hlin : (-X + 1 : ℝ[X]) = -(X - 1) := by ring
  simp only [f, g, dual_kappa1, mul_comp, pow_comp, add_comp, X_comp, one_comp]
  change (X - 1) ^ T.kappa2 * T.q.poly.comp (-X) =
    C T.nu * ((-X + 1) ^ T.kappa2 * T.q.poly.comp (-X))
  rw [hlin, neg_pow, hpow]
  rw [← mul_assoc, ← mul_assoc, hsign, one_mul]

/-- The second spectral polynomial formula for duality, `lem:product-W`(c). -/
theorem dual_g (T : Triple) (h : T.Admissible) :
    (T.dual h).g = C T.nu * T.f.comp (-X) := by
  have hpow : (-1 : ℝ[X]) ^ T.kappa1 = C T.nu := by
    rw [← C_1, ← C_neg, ← C_pow, T.neg_one_pow_kappa1]
  have hsign : C T.nu * C T.nu = (1 : ℝ[X]) := by
    rw [← C_mul, ← pow_two, T.nu_sq, C_1]
  have hlin : (-X - 1 : ℝ[X]) = -(X + 1) := by ring
  simp only [g, f, dual_kappa2, mul_comp, pow_comp, sub_comp, X_comp, one_comp]
  change (X + 1) ^ T.kappa1 * T.p.poly.comp (-X) =
    C T.nu * ((-X - 1) ^ T.kappa1 * T.p.poly.comp (-X))
  rw [hlin, neg_pow, hpow]
  rw [← mul_assoc, ← mul_assoc, hsign, one_mul]

/-- Coprimality of the two spectral polynomials. -/
theorem f_g_coprime (T : Triple) : IsCoprime T.f T.g := by
  have lin : IsCoprime (X - 1 : ℝ[X]) (X + 1) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub
      (show IsUnit ((1 : ℝ) - (-1)) from (by norm_num : (1 : ℝ) - (-1) ≠ 0).isUnit))
  have right : IsCoprime (X - 1 : ℝ[X]) T.q.poly := by
    rcases (irreducible_X_sub_C (1 : ℝ)).isCoprime_or_dvd T.q.poly with h | h
    · exact h
    · exact False.elim (T.q.at_one_ne_zero ((dvd_iff_isRoot).mp (by simpa using h)))
  have left : IsCoprime T.p.poly (X + 1 : ℝ[X]) := by
    rcases (irreducible_X_sub_C (-1 : ℝ)).isCoprime_or_dvd T.p.poly with h | h
    · simpa using h.symm
    · exact False.elim (T.p.at_neg_one_ne_zero ((dvd_iff_isRoot).mp (by simpa using h)))
  exact (lin.pow.mul_right right.pow_left).mul_left
    (left.pow_right.mul_right T.coprime)

/-- The endpoint multiplicities recover the two endpoint multiplicities. -/
@[simp] theorem f_rootMultiplicity_one (T : Triple) :
    rootMultiplicity (1 : ℝ) T.f = T.kappa1 := by
  have h := rootMultiplicity_mul_X_sub_C_pow
    (p := T.p.poly) (a := (1 : ℝ)) (n := T.kappa1) T.p.ne_zero
  rw [rootMultiplicity_eq_zero T.p.at_one_ne_zero, zero_add] at h
  simpa only [f, C_1, mul_comm] using h

@[simp] theorem g_rootMultiplicity_neg_one (T : Triple) :
    rootMultiplicity (-1 : ℝ) T.g = T.kappa2 := by
  have h := rootMultiplicity_mul_X_sub_C_pow
    (p := T.q.poly) (a := (-1 : ℝ)) (n := T.kappa2) T.q.ne_zero
  rw [rootMultiplicity_eq_zero T.q.at_neg_one_ne_zero, zero_add] at h
  simpa only [g, C_neg, C_1, sub_neg_eq_add, mul_comm] using h

/-- Spectral polynomials determine the original triple faithfully. -/
theorem ext_of_f_g {T U : Triple} (hf : T.f = U.f) (hg : T.g = U.g) : T = U := by
  have hd : T.d = U.d := by simpa only [f_natDegree] using congrArg natDegree hf
  have hk1 : T.kappa1 = U.kappa1 := by
    simpa only [f_rootMultiplicity_one] using congrArg (rootMultiplicity (1 : ℝ)) hf
  have hk2 : T.kappa2 = U.kappa2 := by
    simpa only [g_rootMultiplicity_neg_one] using congrArg (rootMultiplicity (-1 : ℝ)) hg
  apply Triple.ext _ _ hd
  · apply CorePoly.ext
    apply mul_left_cancel₀ ((monic_X_sub_C (1 : ℝ)).pow T.kappa1).ne_zero
    simpa only [f, ← hk1] using hf
  · apply CorePoly.ext
    have hx : (X + 1 : ℝ[X]) ≠ 0 := by
      have hm : (X + 1 : ℝ[X]).Monic := by simpa using (monic_X_add_C (1 : ℝ))
      exact hm.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero T.kappa2 hx)
    simpa only [g, ← hk2] using hg

/-- The rational function `W(t) = ν f(-t) / g(-t)` attached to a triple.
It is a rational function rather than pointwise division, so that canceled
factors and removable singularities are treated algebraically. -/
def W (T : Triple) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (C T.nu * T.f.comp (-X)) /
    algebraMap ℝ[X] (RatFunc ℝ) (T.g.comp (-X))

@[simp] theorem nu_ne_zero (T : Triple) : T.nu ≠ 0 := by
  exact pow_ne_zero _ (by norm_num)

@[simp] theorem W_ne_zero (T : Triple) : T.W ≠ 0 := by
  apply div_ne_zero
  · have hn : C T.nu * T.f.comp (-X) ≠ 0 :=
      mul_ne_zero (by simp)
        (comp_neg_X_eq_zero_iff.not.mpr T.f_ne_zero)
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℝ).ne hn
  · have hd : T.g.comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.mpr T.g_ne_zero
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℝ).ne hd

private theorem negX_preserves_nonZeroDivisors :
    ℝ[X]⁰ ≤ ℝ[X]⁰.comap (compRingHom (-X)) := by
  intro p hp
  change p.comp (-X) ∈ ℝ[X]⁰
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    (comp_neg_X_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp))

/-- The substitution automorphism `t ↦ -t` of rational functions. -/
def negX : RatFunc ℝ →+* RatFunc ℝ :=
  RatFunc.mapRingHom (compRingHom (-X)) negX_preserves_nonZeroDivisors

@[simp] theorem negX_apply_div (p q : ℝ[X]) :
    negX (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) =
      algebraMap ℝ[X] (RatFunc ℝ) (p.comp (-X)) /
        algebraMap ℝ[X] (RatFunc ℝ) (q.comp (-X)) := by
  change RatFunc.map (compRingHom (-X)) negX_preserves_nonZeroDivisors _ = _
  rw [RatFunc.map_apply_div]
  rfl

@[simp] theorem negX_negX (w : RatFunc ℝ) : negX (negX w) = w := by
  induction w using RatFunc.induction_on with
  | f p q hq => simp only [negX_apply_div, comp_neg_X_comp_neg_X]

/-- Substitution by `-t` is an involutive automorphism of rational functions. -/
def negXEquiv : RatFunc ℝ ≃+* RatFunc ℝ where
  toFun := negX
  invFun := negX
  left_inv := negX_negX
  right_inv := negX_negX
  map_mul' := negX.map_mul
  map_add' := negX.map_add

theorem W_negX (T : Triple) :
    negX T.W = algebraMap ℝ[X] (RatFunc ℝ) (C T.nu * T.f) /
      algebraMap ℝ[X] (RatFunc ℝ) T.g := by
  change RatFunc.map (compRingHom (-X)) negX_preserves_nonZeroDivisors _ = _
  rw [W, RatFunc.map_apply_div]
  simp only [coe_compRingHom_apply, mul_comp, C_comp, comp_neg_X_comp_neg_X]

/-- The rational duality identity in `lem:product-W`(c). -/
theorem dual_W (T : Triple) (h : T.Admissible) :
    (T.dual h).W = (negX T.W)⁻¹ := by
  rw [W_negX, inv_div]
  have hsign : C T.nu * C T.nu = (1 : ℝ[X]) := by
    rw [← C_mul, ← pow_two, T.nu_sq, C_1]
  simp only [W, dual_nu, dual_f, dual_g, mul_comp, C_comp,
    comp_neg_X_comp_neg_X, ← mul_assoc, hsign, one_mul]

/-- The multiplicativity assertion in `lem:product-W`(a), for its
no-cancellation case. -/
theorem productNoCancellation_W (T U : Triple) (hpq hqp) :
    (T.productNoCancellation U hpq hqp).W = T.W * U.W := by
  simp only [W, productNoCancellation_nu, productNoCancellation_f,
    productNoCancellation_g, mul_comp, map_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- A triple is determined by its rational function, as asserted after
Definition `def:data` and used for the monoid structure after `lem:product-W`. -/
theorem W_injective : Function.Injective W := by
  intro T U h
  have hTg : algebraMap ℝ[X] (RatFunc ℝ) T.g ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℝ).ne T.g_ne_zero
  have hUg : algebraMap ℝ[X] (RatFunc ℝ) U.g ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℝ).ne U.g_ne_zero
  have hcross := congrArg negX h
  rw [W_negX, W_negX] at hcross
  have hcross' := (div_eq_div_iff hTg hUg).mp hcross
  rw [← map_mul, ← map_mul] at hcross'
  have hp := RatFunc.algebraMap_injective ℝ hcross'
  have hnu : T.nu = U.nu := by
    have hlc := congrArg leadingCoeff hp
    simpa only [leadingCoeff_mul, leadingCoeff_C, T.f_monic.leadingCoeff,
      T.g_monic.leadingCoeff, U.f_monic.leadingCoeff, U.g_monic.leadingCoeff,
      mul_one] using hlc
  have hfg : T.f * U.g = U.f * T.g := by
    apply mul_left_cancel₀ (show C U.nu ≠ (0 : ℝ[X]) by simp)
    simpa only [mul_assoc, hnu] using hp
  have hTU : T.f ∣ U.f :=
    T.f_g_coprime.dvd_of_dvd_mul_right ⟨U.g, hfg.symm⟩
  have hUT : U.f ∣ T.f :=
    U.f_g_coprime.dvd_of_dvd_mul_right ⟨T.g, hfg⟩
  have hf : T.f = U.f := eq_of_monic_of_associated T.f_monic U.f_monic
    (associated_of_dvd_dvd hTU hUT)
  have hg : T.g = U.g := by
    apply mul_left_cancel₀ U.f_ne_zero
    simpa only [hf] using hfg.symm
  exact ext_of_f_g hf hg

/-- The elementary triple `(1,1,1)` in `lem:product-W`(b). -/
def elementary : Triple where
  p := CorePoly.one
  q := CorePoly.one
  d := 1
  coprime := isCoprime_one_left
  p_degree_lt := by change (1 : ℝ[X]).natDegree < 1; rw [natDegree_one]; decide
  q_degree_le := by change (1 : ℝ[X]).natDegree ≤ 1; rw [natDegree_one]; decide

/-- Product with the elementary triple is precisely the lift. -/
theorem productNoCancellation_elementary (T : Triple) :
    T.productNoCancellation elementary isCoprime_one_right isCoprime_one_left = T.lift := by
  apply Triple.ext
  · apply CorePoly.ext
    change T.p.poly * 1 = T.p.poly
    exact mul_one _
  · apply CorePoly.ext
    change T.q.poly * 1 = T.q.poly
    exact mul_one _
  · rfl

@[simp] theorem elementary_f : elementary.f = X - 1 := by
  change (X - 1) ^ (1 - (1 : ℝ[X]).natDegree) * 1 = X - 1
  rw [natDegree_one]
  simp
@[simp] theorem elementary_g : elementary.g = X + 1 := by
  change (X + 1) ^ (1 - (1 : ℝ[X]).natDegree) * 1 = X + 1
  rw [natDegree_one]
  simp
@[simp] theorem elementary_nu : elementary.nu = -1 := by norm_num [nu, elementary]

/-- The elementary function `L = (1+t)/(1-t)`. -/
def L : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (X + 1) /
    algebraMap ℝ[X] (RatFunc ℝ) (1 - X)

theorem elementary_W : elementary.W = L := by
  have hn : C (-1 : ℝ) * (X - 1 : ℝ[X]).comp (-X) = X + 1 := by
    simp only [sub_comp, X_comp, one_comp, C_neg, C_1]
    ring
  have hd : (X + 1 : ℝ[X]).comp (-X) = 1 - X := by
    simp only [add_comp, X_comp, one_comp]
    ring
  rw [W, elementary_nu, elementary_f, elementary_g, hn, hd]
  rfl

/-- Lifting multiplies the rational function by `L`, `lem:product-W`(b). -/
theorem lift_W (T : Triple) : T.lift.W = L * T.W := by
  have hn : C T.lift.nu * T.lift.f.comp (-X) =
      (X + 1) * (C T.nu * T.f.comp (-X)) := by
    rw [lift_nu, lift_f]
    simp only [mul_comp, sub_comp, X_comp, one_comp, C_neg]
    ring
  have hd : T.lift.g.comp (-X) = (1 - X) * T.g.comp (-X) := by
    rw [lift_g]
    simp only [mul_comp, add_comp, X_comp, one_comp]
    ring
  rw [W, hn, hd]
  simp only [L, W, map_mul, div_eq_mul_inv, mul_inv_rev]
  ring

end Triple
end HGM
