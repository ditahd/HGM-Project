import HGM.Core.Reversible.Spectral
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Gcd cancellation for triples

The exact product of Definition `def:product` and Lemma `lem:product-W`(a).
-/
noncomputable section
open Polynomial
namespace HGM
namespace CorePoly

/-- Nonvanishing descends to polynomial divisors. -/
theorem eval_ne_zero_of_dvd {p q : ℝ[X]} (hpq : p ∣ q) {x : ℝ}
    (hq : q.eval x ≠ 0) : p.eval x ≠ 0 := by
  obtain ⟨s, rfl⟩ := hpq
  exact (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hq)).1

private theorem reverse_eval_one (p : ℝ[X]) : p.reverse.eval 1 = p.eval 1 := by
  letI : Invertible (1 : ℝ) := invertibleOne
  simpa using eval₂_reverse_mul_pow (RingHom.id ℝ) (1 : ℝ) p

private theorem reverse_eval_neg_one (p : ℝ[X]) :
    p.reverse.eval (-1) * (-1 : ℝ) ^ p.natDegree = p.eval (-1) := by
  letI : Invertible (1 : ℝ) := invertibleOne
  letI : Invertible (-1 : ℝ) := invertibleNeg _
  simpa using eval₂_reverse_mul_pow (RingHom.id ℝ) (-1 : ℝ) p

private theorem reverse_reverse_of_coeff_zero_ne_zero {p : ℝ[X]}
    (hp : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  have ht : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hp)
  have hd : p.reverse.natDegree = p.natDegree := by rw [reverse_natDegree, ht, Nat.sub_zero]
  change reflect p.reverse.natDegree (reflect p.natDegree p) = p
  rw [hd, reflect_reflect]

/-- The monic gcd of two defects is a defect. This does not require the
roots to lie on the unit circle. -/
def gcd (p q : CorePoly) : CorePoly := by
  let r : ℝ[X] := GCDMonoid.gcd p.poly q.poly
  have hr : r ≠ 0 := gcd_ne_zero_of_left p.ne_zero
  have hrm : r.Monic := by
    simpa only [r, normalize_gcd] using (monic_normalize hr)
  have hrp : r ∣ p.poly := gcd_dvd_left _ _
  have hrq : r ∣ q.poly := gcd_dvd_right _ _
  have hr0 : r.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_ne_zero_of_dvd hrp (by simp)
  have hr1 : r.eval 1 ≠ 0 := eval_ne_zero_of_dvd hrp p.at_one_ne_zero
  have hrn1 : r.eval (-1) ≠ 0 := eval_ne_zero_of_dvd hrp p.at_neg_one_ne_zero
  have hrevp : r.reverse ∣ p.poly := by
    obtain ⟨s, hs⟩ := hrp
    refine ⟨s.reverse, ?_⟩
    rw [← reverse_mul_of_domain, ← hs, p.reciprocal]
  have hrevq : r.reverse ∣ q.poly := by
    obtain ⟨s, hs⟩ := hrq
    refine ⟨s.reverse, ?_⟩
    rw [← reverse_mul_of_domain, ← hs, q.reciprocal]
  have hrev : r.reverse ∣ r := dvd_gcd hrevp hrevq
  have hrrev : r ∣ r.reverse := by
    obtain ⟨s, hs⟩ := hrev
    refine ⟨s.reverse, ?_⟩
    have he := congrArg Polynomial.reverse hs
    rw [reverse_mul_of_domain, reverse_reverse_of_coeff_zero_ne_zero hr0] at he
    exact he
  have heq : r.reverse = r * C r.reverse.leadingCoeff :=
    eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hrm hrrev (reverse_natDegree_le r)
  have hlead : r.reverse.leadingCoeff = 1 := by
    have he := congrArg (fun z : ℝ[X] => z.eval 1) heq
    dsimp at he
    rw [reverse_eval_one, eval_mul, eval_C] at he
    exact mul_left_cancel₀ hr1 (by simpa using he.symm)
  have hrec : r.reverse = r := by simpa [hlead] using heq
  have heven : Even r.natDegree := by
    have he := reverse_eval_neg_one r
    rw [hrec] at he
    have hp : (-1 : ℝ) ^ r.natDegree = 1 := by
      exact mul_left_cancel₀ hrn1 (by simpa using he)
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hp
  exact ⟨r, hrm, hrec, heven, hr1, hrn1⟩

@[simp] theorem gcd_poly (p q : CorePoly) : (p.gcd q).poly = GCDMonoid.gcd p.poly q.poly := rfl

/-- The quotient by a defect divisor is again a defect. -/
def quotient (p r : CorePoly) (h : r.poly ∣ p.poly) : CorePoly := by
  let s := p.poly / r.poly
  have hs : r.poly * s = p.poly := EuclideanDomain.mul_div_cancel' r.ne_zero h
  have hsm : s.Monic := r.monic.of_mul_monic_left (hs.symm ▸ p.monic)
  have hsr : s.reverse = s := by
    have he := congrArg Polynomial.reverse hs
    rw [reverse_mul_of_domain, r.reciprocal, p.reciprocal] at he
    exact mul_left_cancel₀ r.ne_zero (he.trans hs.symm)
  have hsd : s.natDegree = p.poly.natDegree - r.poly.natDegree := by
    dsimp [s]
    rw [← divByMonic_eq_div _ r.monic, natDegree_divByMonic _ r.monic]
  exact ⟨s, hsm, hsr, hsd ▸ (Nat.even_sub (natDegree_le_of_dvd h p.ne_zero)).mpr
      ⟨fun _ => r.even_degree, fun _ => p.even_degree⟩,
    eval_ne_zero_of_dvd ⟨r.poly, by simpa [mul_comm] using hs.symm⟩ p.at_one_ne_zero,
    eval_ne_zero_of_dvd ⟨r.poly, by simpa [mul_comm] using hs.symm⟩ p.at_neg_one_ne_zero⟩

@[simp] theorem quotient_poly (p r : CorePoly) (h) : (p.quotient r h).poly = p.poly / r.poly := rfl

theorem quotient_mul (p r : CorePoly) (h) :
    r.poly * (p.quotient r h).poly = p.poly := EuclideanDomain.mul_div_cancel' r.ne_zero h

@[simp] theorem quotient_natDegree (p r : CorePoly) (h) :
    (p.quotient r h).poly.natDegree = p.poly.natDegree - r.poly.natDegree := by
  rw [quotient_poly, ← divByMonic_eq_div _ r.monic, natDegree_divByMonic _ r.monic]

end CorePoly

namespace Triple

/-- The monic cancellation factor of Definition `def:product`. -/
def cancellation (T U : Triple) : CorePoly :=
  (T.p.mul U.p).gcd (T.q.mul U.q)

@[simp] theorem cancellation_poly (T U : Triple) :
    (T.cancellation U).poly = GCDMonoid.gcd (T.p.poly * U.p.poly) (T.q.poly * U.q.poly) := rfl

theorem cancellation_dvd_p (T U : Triple) :
    (T.cancellation U).poly ∣ T.p.poly * U.p.poly := gcd_dvd_left _ _
theorem cancellation_dvd_q (T U : Triple) :
    (T.cancellation U).poly ∣ T.q.poly * U.q.poly := gcd_dvd_right _ _

theorem cancellation_degree_le_p (T U : Triple) :
    (T.cancellation U).poly.natDegree ≤ T.p.poly.natDegree + U.p.poly.natDegree := by
  simpa only [natDegree_mul T.p.ne_zero U.p.ne_zero] using
    natDegree_le_of_dvd (T.cancellation_dvd_p U) (mul_ne_zero T.p.ne_zero U.p.ne_zero)

theorem cancellation_degree_le_q (T U : Triple) :
    (T.cancellation U).poly.natDegree ≤ T.q.poly.natDegree + U.q.poly.natDegree := by
  simpa only [natDegree_mul T.q.ne_zero U.q.ne_zero] using
    natDegree_le_of_dvd (T.cancellation_dvd_q U) (mul_ne_zero T.q.ne_zero U.q.ne_zero)

/-- The exact gcd-cancelled product of Definition `def:product`. -/
def product (T U : Triple) : Triple where
  p := (T.p.mul U.p).quotient (T.cancellation U) (T.cancellation_dvd_p U)
  q := (T.q.mul U.q).quotient (T.cancellation U) (T.cancellation_dvd_q U)
  d := T.d + U.d - (T.cancellation U).poly.natDegree
  coprime := isCoprime_div_gcd_div_gcd (mul_ne_zero T.q.ne_zero U.q.ne_zero)
  p_degree_lt := by
    simp only [CorePoly.quotient_natDegree, CorePoly.mul_poly,
      natDegree_mul T.p.ne_zero U.p.ne_zero]
    have := T.p_degree_lt
    have := U.p_degree_lt
    have := T.cancellation_degree_le_p U
    omega
  q_degree_le := by
    simp only [CorePoly.quotient_natDegree, CorePoly.mul_poly,
      natDegree_mul T.q.ne_zero U.q.ne_zero]
    have := T.q_degree_le
    have := U.q_degree_le
    omega

@[simp] theorem product_p_poly (T U : Triple) :
    (T.product U).p.poly = (T.p.poly * U.p.poly) / (T.cancellation U).poly := rfl
@[simp] theorem product_q_poly (T U : Triple) :
    (T.product U).q.poly = (T.q.poly * U.q.poly) / (T.cancellation U).poly := rfl
@[simp] theorem product_d (T U : Triple) :
    (T.product U).d = T.d + U.d - (T.cancellation U).poly.natDegree := rfl

@[simp] theorem product_p_natDegree (T U : Triple) :
    (T.product U).p.poly.natDegree =
      T.p.poly.natDegree + U.p.poly.natDegree - (T.cancellation U).poly.natDegree := by
  change ((T.p.mul U.p).quotient (T.cancellation U) (T.cancellation_dvd_p U)).poly.natDegree = _
  rw [CorePoly.quotient_natDegree, CorePoly.mul_poly, natDegree_mul T.p.ne_zero U.p.ne_zero]

@[simp] theorem product_q_natDegree (T U : Triple) :
    (T.product U).q.poly.natDegree =
      T.q.poly.natDegree + U.q.poly.natDegree - (T.cancellation U).poly.natDegree := by
  change ((T.q.mul U.q).quotient (T.cancellation U) (T.cancellation_dvd_q U)).poly.natDegree = _
  rw [CorePoly.quotient_natDegree, CorePoly.mul_poly, natDegree_mul T.q.ne_zero U.q.ne_zero]

@[simp] theorem product_kappa1 (T U : Triple) :
    (T.product U).kappa1 = T.kappa1 + U.kappa1 := by
  simp only [kappa1, product_d, product_p_natDegree]
  have := T.p_degree_lt
  have := U.p_degree_lt
  have := T.cancellation_degree_le_p U
  omega

@[simp] theorem product_kappa2 (T U : Triple) :
    (T.product U).kappa2 = T.kappa2 + U.kappa2 := by
  simp only [kappa2, product_d, product_q_natDegree]
  have := T.q_degree_le
  have := U.q_degree_le
  have := T.cancellation_degree_le_q U
  omega

/-- Admissibility is preserved, with precisely the two-base exception. -/
theorem product_admissible_iff (T U : Triple) :
    (T.product U).Admissible ↔ T.Admissible ∨ U.Admissible := by
  simp only [Admissible, product_kappa2]
  omega

theorem product_base_iff (T U : Triple) :
    (T.product U).Base ↔ T.Base ∧ U.Base := by
  simp only [Base, product_kappa2, Nat.add_eq_zero_iff]

@[simp] theorem product_nu (T U : Triple) :
    (T.product U).nu = T.nu * U.nu := by
  have hd : (T.product U).d + (T.cancellation U).poly.natDegree = T.d + U.d := by
    rw [product_d]
    have := T.p_degree_lt
    have := U.p_degree_lt
    have := T.cancellation_degree_le_p U
    omega
  unfold nu
  rw [← pow_add, ← hd, pow_add, (T.cancellation U).even_degree.neg_one_pow, mul_one]

/-- The polynomial cancellation identity for `f` in `lem:product-W`(a). -/
theorem cancellation_mul_product_f (T U : Triple) :
    (T.cancellation U).poly * (T.product U).f = T.f * U.f := by
  have hp : (T.cancellation U).poly * (T.product U).p.poly = T.p.poly * U.p.poly :=
    EuclideanDomain.mul_div_cancel' (T.cancellation U).ne_zero (T.cancellation_dvd_p U)
  simp only [f, product_kappa1, pow_add]
  calc
    _ = ((X - 1) ^ T.kappa1 * (X - 1) ^ U.kappa1) *
        ((T.cancellation U).poly * (T.product U).p.poly) := by ring
    _ = _ := by rw [hp]; ring

/-- The polynomial cancellation identity for `g` in `lem:product-W`(a). -/
theorem cancellation_mul_product_g (T U : Triple) :
    (T.cancellation U).poly * (T.product U).g = T.g * U.g := by
  have hp : (T.cancellation U).poly * (T.product U).q.poly = T.q.poly * U.q.poly :=
    EuclideanDomain.mul_div_cancel' (T.cancellation U).ne_zero (T.cancellation_dvd_q U)
  simp only [g, product_kappa2, pow_add]
  calc
    _ = ((X + 1) ^ T.kappa2 * (X + 1) ^ U.kappa2) *
        ((T.cancellation U).poly * (T.product U).q.poly) := by ring
    _ = _ := by rw [hp]; ring

/-- The multiplicativity assertion of `lem:product-W`(a), including all
common-factor cancellation. -/
theorem product_W (T U : Triple) : (T.product U).W = T.W * U.W := by
  let M := algebraMap ℝ[X] (RatFunc ℝ)
  have hr : M ((T.cancellation U).poly.comp (-X)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      (comp_neg_X_eq_zero_iff.not.mpr (T.cancellation U).ne_zero)
  have hf : M ((T.cancellation U).poly.comp (-X)) * M ((T.product U).f.comp (-X)) =
      M (T.f.comp (-X)) * M (U.f.comp (-X)) := by
    rw [← map_mul, ← mul_comp, cancellation_mul_product_f, mul_comp, map_mul]
  have hg : M ((T.cancellation U).poly.comp (-X)) * M ((T.product U).g.comp (-X)) =
      M (T.g.comp (-X)) * M (U.g.comp (-X)) := by
    rw [← map_mul, ← mul_comp, cancellation_mul_product_g, mul_comp, map_mul]
  have hTf : M (T.g.comp (-X)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (comp_neg_X_eq_zero_iff.not.mpr T.g_ne_zero)
  have hUf : M (U.g.comp (-X)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (comp_neg_X_eq_zero_iff.not.mpr U.g_ne_zero)
  have hPf : M ((T.product U).g.comp (-X)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (comp_neg_X_eq_zero_iff.not.mpr (T.product U).g_ne_zero)
  simp only [W, product_nu, map_mul]
  change M (C T.nu) * M (C U.nu) * M ((T.product U).f.comp (-X)) /
      M ((T.product U).g.comp (-X)) =
    (M (C T.nu) * M (T.f.comp (-X)) / M (T.g.comp (-X))) *
      (M (C U.nu) * M (U.f.comp (-X)) / M (U.g.comp (-X)))
  field_simp
  apply (mul_left_cancel₀ hr)
  calc
    _ = (M (C T.nu) * M (C U.nu)) *
        (M ((T.cancellation U).poly.comp (-X)) * M ((T.product U).f.comp (-X))) *
        (M (T.g.comp (-X)) * M (U.g.comp (-X))) := by ring
    _ = _ := by rw [hf, ← hg]; ring

/-- Literal division form of the spectral polynomial identity. -/
theorem product_f (T U : Triple) :
    (T.product U).f = (T.f * U.f) / (T.cancellation U).poly := by
  rw [← cancellation_mul_product_f, mul_comm, mul_div_cancel_right₀ _ (T.cancellation U).ne_zero]

theorem product_g (T U : Triple) :
    (T.product U).g = (T.g * U.g) / (T.cancellation U).poly := by
  rw [← cancellation_mul_product_g, mul_comm, mul_div_cancel_right₀ _ (T.cancellation U).ne_zero]

/-- Associativity of the exact product. -/
theorem product_assoc (T U V : Triple) :
    (T.product U).product V = T.product (U.product V) := by
  apply W_injective
  simp only [product_W, mul_assoc]

/-- Commutativity of the exact product. -/
theorem product_comm (T U : Triple) : T.product U = U.product T := by
  apply W_injective
  simp only [product_W, mul_comm]

theorem product_eq_productNoCancellation (T U : Triple) (hpq hqp) :
    T.product U = T.productNoCancellation U hpq hqp := by
  apply W_injective
  rw [product_W, productNoCancellation_W]

/-- The elementary triple implements lifting by the exact product. -/
theorem product_elementary (T : Triple) : T.product elementary = T.lift := by
  apply W_injective
  rw [product_W, elementary_W, lift_W, mul_comm]

/-- Duality commutes with the exact product. -/
theorem dual_product (T U : Triple) (hT : T.Admissible) (hU : U.Admissible) :
    (T.product U).dual ((product_admissible_iff T U).mpr (Or.inl hT)) =
      (T.dual hT).product (U.dual hU) := by
  apply W_injective
  rw [dual_W, product_W, map_mul, product_W, dual_W, dual_W, mul_inv]

/-- The arbitrary nonnegative lift used in `thm:triples`(c). -/
def raise (T : Triple) (k : ℕ) : Triple where
  p := T.p
  q := T.q
  d := T.d + k
  coprime := T.coprime
  p_degree_lt := by have := T.p_degree_lt; omega
  q_degree_le := by have := T.q_degree_le; omega

@[simp] theorem raise_zero (T : Triple) : T.raise 0 = T := by
  apply Triple.ext <;> rfl

@[simp] theorem raise_succ (T : Triple) (k : ℕ) :
    T.raise (k + 1) = (T.raise k).lift := by
  apply Triple.ext
  · rfl
  · rfl
  · change T.d + (k + 1) = (T.d + k) + 1
    omega

theorem raise_admissible (T : Triple) (h : T.Admissible) (k : ℕ) :
    (T.raise k).Admissible := by
  apply (admissible_iff (T.raise k)).mpr
  change T.q.poly.natDegree < T.d + k
  have := T.admissible_iff.mp h
  omega

/-- The function of a lift tower is `L^k W`, `thm:triples`(c). -/
theorem raise_W (T : Triple) (k : ℕ) : (T.raise k).W = L ^ k * T.W := by
  induction k with
  | zero => simp
  | succ k ih => rw [raise_succ, lift_W, ih, pow_succ]; ring

/-- The least admissible triple with a prescribed pair of coprime defects. -/
def least (T : Triple) : Triple where
  p := T.p
  q := T.q
  d := max T.p.poly.natDegree T.q.poly.natDegree + 1
  coprime := T.coprime
  p_degree_lt := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  q_degree_le := (Nat.le_max_right _ _).trans (Nat.le_succ _)

theorem least_admissible (T : Triple) : T.least.Admissible :=
  (admissible_iff T.least).mpr (Nat.lt_succ_of_le (Nat.le_max_right _ _))

theorem least_dimension_le (T U : Triple) (hp : T.p = U.p) (hq : T.q = U.q)
    (hU : U.Admissible) : T.least.d ≤ U.d := by
  change max T.p.poly.natDegree T.q.poly.natDegree + 1 ≤ U.d
  rw [hp, hq]
  have hpU := U.p_degree_lt
  have hqU := U.admissible_iff.mp hU
  omega

/-- Every admissible triple belongs to the tower over the unique least
admissible dimension for its defects. -/
theorem least_raise (T : Triple) (h : T.Admissible) :
    T.least.raise (T.d - T.least.d) = T := by
  apply Triple.ext
  · rfl
  · rfl
  · change T.least.d + (T.d - T.least.d) = T.d
    have hd := least_dimension_le T T rfl rfl h
    omega

/-- Cancellation occurs only between opposite colors in distinct factors. -/
theorem cancellation_cross (T U : Triple) :
    (T.cancellation U).poly = (T.p.gcd U.q).poly * (U.p.gcd T.q).poly := by
  let r := (T.cancellation U).poly
  let a := (T.p.gcd U.q).poly
  let b := (U.p.gcd T.q).poly
  have hp : r ∣ T.p.poly * U.p.poly := T.cancellation_dvd_p U
  have hq : r ∣ T.q.poly * U.q.poly := T.cancellation_dvd_q U
  have ha : GCDMonoid.gcd r T.p.poly ∣ a := by
    apply dvd_gcd (gcd_dvd_right _ _)
    exact (T.coprime.of_isCoprime_of_dvd_left (gcd_dvd_right r T.p.poly)).dvd_of_dvd_mul_left
      ((gcd_dvd_left r T.p.poly).trans hq)
  have hb : GCDMonoid.gcd r U.p.poly ∣ b := by
    apply dvd_gcd (gcd_dvd_right _ _)
    exact (U.coprime.of_isCoprime_of_dvd_left (gcd_dvd_right r U.p.poly)).dvd_of_dvd_mul_right
      ((gcd_dvd_left r U.p.poly).trans hq)
  have hrab : r ∣ a * b :=
    ((dvd_gcd (dvd_refl r) hp).trans
      (gcd_mul_dvd_mul_gcd r T.p.poly U.p.poly)).trans (mul_dvd_mul ha hb)
  have habr : a * b ∣ r := by
    apply dvd_gcd
    · exact mul_dvd_mul (gcd_dvd_left _ _) (gcd_dvd_left _ _)
    · simpa only [CorePoly.mul_poly, mul_comm T.q.poly U.q.poly] using
        mul_dvd_mul (gcd_dvd_right T.p.poly U.q.poly) (gcd_dvd_right U.p.poly T.q.poly)
  exact dvd_antisymm_of_normalize_eq (T.cancellation U).monic.normalize_eq_self
    ((T.p.gcd U.q).monic.mul (U.p.gcd T.q).monic).normalize_eq_self hrab habr

/-- The no-cancellation condition in Definition `def:product` is precisely
coprimality of both pairs with opposite colors. -/
theorem cancellation_eq_one_iff (T U : Triple) :
    (T.cancellation U).poly = 1 ↔
      IsCoprime T.p.poly U.q.poly ∧ IsCoprime U.p.poly T.q.poly := by
  constructor
  · intro h
    have hc : IsCoprime (T.p.poly * U.p.poly) (T.q.poly * U.q.poly) :=
      (gcd_isUnit_iff _ _).mp (by change IsUnit (T.cancellation U).poly; rw [h]; exact isUnit_one)
    constructor
    · exact (hc.of_isCoprime_of_dvd_left (dvd_mul_right _ _)).of_isCoprime_of_dvd_right
        (dvd_mul_left _ _)
    · exact (hc.of_isCoprime_of_dvd_left (dvd_mul_left _ _)).of_isCoprime_of_dvd_right
        (dvd_mul_right _ _)
  · rintro ⟨hpq, hqp⟩
    have hc : IsCoprime (T.p.poly * U.p.poly) (T.q.poly * U.q.poly) :=
      (T.coprime.mul_right hpq).mul_left (hqp.mul_right U.coprime)
    exact (T.cancellation U).monic.eq_one_of_isUnit ((gcd_isUnit_iff _ _).mpr hc)

/-- The colored-root cancellation formula, counted with complex multiplicity. -/
theorem product_f_aroots (T U : Triple) :
    (T.cancellation U).poly.aroots ℂ + (T.product U).f.aroots ℂ =
      T.f.aroots ℂ + U.f.aroots ℂ := by
  rw [← aroots_mul (mul_ne_zero (T.cancellation U).ne_zero (T.product U).f_ne_zero),
    cancellation_mul_product_f, aroots_mul (mul_ne_zero T.f_ne_zero U.f_ne_zero)]

theorem product_g_aroots (T U : Triple) :
    (T.cancellation U).poly.aroots ℂ + (T.product U).g.aroots ℂ =
      T.g.aroots ℂ + U.g.aroots ℂ := by
  rw [← aroots_mul (mul_ne_zero (T.cancellation U).ne_zero (T.product U).g_ne_zero),
    cancellation_mul_product_g, aroots_mul (mul_ne_zero T.g_ne_zero U.g_ne_zero)]

private theorem signed_comp_neg (p : ℝ[X]) :
    C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X) = p.scaleRoots (-1) := by
  ext i
  rw [coeff_C_mul, coeff_scaleRoots]
  have hi : (p.comp (-X)).coeff i = p.coeff i * (-1) ^ i := CorePoly.veePoly_coeff p i
  rw [hi]
  by_cases h : i ≤ p.natDegree
  · have hsq : (-1 : ℝ) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hpow : (-1 : ℝ) ^ p.natDegree * (-1) ^ i = (-1) ^ (p.natDegree - i) := by
      calc
        (-1 : ℝ) ^ p.natDegree * (-1) ^ i =
            (-1 : ℝ) ^ (p.natDegree - i) * ((-1) ^ i * (-1) ^ i) := by
          conv_rhs => rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        _ = (-1 : ℝ) ^ (p.natDegree - i) := by rw [hsq, mul_one]
    calc
      _ = p.coeff i * ((-1) ^ p.natDegree * (-1) ^ i) := by ring
      _ = _ := by rw [hpow]
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h)]
    ring

private theorem aroots_scaleRoots_neg_one (p : ℝ[X]) (hp : p.Monic) :
    (p.scaleRoots (-1)).aroots ℂ = (p.aroots ℂ).map Neg.neg := by
  rw [aroots_def, map_scaleRoots p (-1) (algebraMap ℝ ℂ) (by rw [hp.leadingCoeff]; simp)]
  simp only [map_neg, map_one, roots_scaleRoots _ (by exact (by norm_num : (-1 : ℂ) ≠ 0).isUnit),
    neg_one_mul]

/-- Duality negates the colored roots and exchanges their colors,
including multiplicities, as in `thm:triples`(b). -/
theorem dual_f_aroots (T : Triple) (h : T.Admissible) :
    (T.dual h).f.aroots ℂ = (T.g.aroots ℂ).map Neg.neg := by
  rw [dual_f]
  have hs : T.nu = (-1 : ℝ) ^ T.g.natDegree := by rw [g_natDegree]; rfl
  rw [hs, signed_comp_neg, aroots_scaleRoots_neg_one T.g T.g_monic]

theorem dual_g_aroots (T : Triple) (h : T.Admissible) :
    (T.dual h).g.aroots ℂ = (T.f.aroots ℂ).map Neg.neg := by
  rw [dual_g]
  have hs : T.nu = (-1 : ℝ) ^ T.f.natDegree := by rw [f_natDegree]; rfl
  rw [hs, signed_comp_neg, aroots_scaleRoots_neg_one T.f T.f_monic]

/-- Every nonunit triple has a zero at `t=-1`, and hence function different from `1`. -/
theorem W_ne_one (T : Triple) : T.W ≠ 1 := by
  intro h
  have he := congrArg negX h
  rw [W_negX, map_one] at he
  have heq := (div_eq_one_iff_eq (RatFunc.algebraMap_ne_zero T.g_ne_zero)).mp he
  have hp := RatFunc.algebraMap_injective ℝ heq
  have hv := congrArg (fun p : ℝ[X] => p.eval 1) hp
  dsimp at hv
  rw [eval_mul, eval_C, T.f_eval_one, mul_zero] at hv
  exact T.g_eval_one_ne_zero hv.symm

theorem elementary_admissible : elementary.Admissible := by
  change 0 < 1 - (1 : ℝ[X]).natDegree
  rw [natDegree_one]
  decide

end Triple

/-- Admissible triples, before adjoining the identity of dimension zero. -/
abbrev AdmissibleTriple := {T : Triple // T.Admissible}

namespace AdmissibleTriple

instance : CommSemigroup AdmissibleTriple where
  mul T U := ⟨T.val.product U.val, (Triple.product_admissible_iff _ _).mpr (Or.inl T.property)⟩
  mul_assoc T U V := Subtype.ext (Triple.product_assoc T.val U.val V.val)
  mul_comm T U := Subtype.ext (Triple.product_comm T.val U.val)

@[simp] theorem mul_val (T U : AdmissibleTriple) : (T * U).val = T.val.product U.val := rfl

/-- Duality as an automorphism of the semigroup of admissible triples. -/
def dualEquiv : AdmissibleTriple ≃* AdmissibleTriple where
  toFun T := ⟨T.val.dual T.property, T.val.dual_admissible T.property⟩
  invFun T := ⟨T.val.dual T.property, T.val.dual_admissible T.property⟩
  left_inv T := Subtype.ext (Triple.dual_dual T.val T.property)
  right_inv T := Subtype.ext (Triple.dual_dual T.val T.property)
  map_mul' T U := Subtype.ext (Triple.dual_product _ _ T.property U.property)

/-- Functions give a homomorphism on admissible triples. -/
def W : AdmissibleTriple →ₙ* RatFunc ℝ where
  toFun T := T.val.W
  map_mul' T U := Triple.product_W T.val U.val

end AdmissibleTriple

/-- The commutative monoid `𝒜` of `thm:triples`: admissible triples with
an identity adjoined, representing the formal triple `(1,1,0)`. -/
abbrev TripleMonoid := WithOne AdmissibleTriple

namespace TripleMonoid

instance : CommMonoid TripleMonoid := inferInstanceAs (CommMonoid (WithOne AdmissibleTriple))

/-- The function of the adjoined identity is `1`. -/
def W : TripleMonoid →* RatFunc ℝ := WithOne.lift AdmissibleTriple.W

@[simp] theorem W_coe (T : AdmissibleTriple) : W (T : TripleMonoid) = T.val.W := rfl

/-- The duality automorphism in `thm:triples`(b), fixing the identity. -/
def dual : TripleMonoid ≃* TripleMonoid := AdmissibleTriple.dualEquiv.withOneCongr

theorem dual_involutive : Function.Involutive dual := by
  intro T
  induction T with
  | none => rfl
  | some T =>
    change some _ = some T
    congr 1
    exact Subtype.ext (Triple.dual_dual T.val T.property)

/-- The function map on the unit-adjoined monoid is injective. -/
theorem W_injective : Function.Injective W := by
  intro T U h
  cases T with
  | none =>
    cases U with
    | none => rfl
    | some U =>
      change 1 = U.val.W at h
      exact False.elim (U.val.W_ne_one h.symm)
  | some T =>
    cases U with
    | none =>
      change T.val.W = 1 at h
      exact False.elim (T.val.W_ne_one h)
    | some U =>
      change T.val.W = U.val.W at h
      congr 1
      exact Subtype.ext (Triple.W_injective h)

/-- The rational duality formula extends to the monoid identity. -/
theorem dual_W (T : TripleMonoid) : W (dual T) = (Triple.negX (W T))⁻¹ := by
  cases T with
  | none => change 1 = (Triple.negX 1)⁻¹; simp
  | some T => exact Triple.dual_W T.val T.property

/-- Multiplication by this element raises dimension by one. -/
def elementary : TripleMonoid :=
  (⟨Triple.elementary, Triple.elementary_admissible⟩ : AdmissibleTriple)

/-- Multiplication by the `k`th power of the elementary triple traces
exactly the fixed-defect lift tower in `thm:triples`(c). -/
theorem coe_raise (T : AdmissibleTriple) (k : ℕ) :
    ((⟨T.val.raise k, T.val.raise_admissible T.property k⟩ : AdmissibleTriple) : TripleMonoid) =
      (T : TripleMonoid) * elementary ^ k := by
  induction k with
  | zero => simp [Triple.raise_zero]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    change some _ = some _
    congr 1
    apply Subtype.ext
    exact (Triple.raise_succ _ _).trans (Triple.product_elementary _).symm

end TripleMonoid
end HGM
