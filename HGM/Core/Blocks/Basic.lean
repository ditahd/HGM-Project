import HGM.Core.Reversible.Spectral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic blocks: angle data and signature combinatorics

This file formalizes the angle data of `def:blocks-block` and the elementary
sign computations used in `lem:signature`.  The identification of these sign
sums with the signature of the invariant bilinear form requires the
Beukers–Heckman signature theorem.  That identification is not asserted here.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Blocks

open Polynomial

/-- The real reciprocal quadratic of `eq:blocks-fg`, including both endpoints. -/
def rootQuadratic (θ : ℝ) : ℝ[X] :=
  X ^ 2 - C (2 * Real.cos θ) * X + 1

@[simp] theorem rootQuadratic_zero : rootQuadratic 0 = (X - 1 : ℝ[X]) ^ 2 := by
  norm_num [rootQuadratic, map_ofNat]
  ring

@[simp] theorem rootQuadratic_pi : rootQuadratic Real.pi = (X + 1 : ℝ[X]) ^ 2 := by
  norm_num [rootQuadratic, map_ofNat]
  ring

@[simp] theorem rootQuadratic_natDegree (θ : ℝ) : (rootQuadratic θ).natDegree = 2 := by
  unfold rootQuadratic
  compute_degree <;> norm_num

theorem rootQuadratic_monic (θ : ℝ) : (rootQuadratic θ).Monic := by
  unfold rootQuadratic
  monicity <;> norm_num


/-- Positivity at `1` away from the endpoint angle `0`. -/
theorem rootQuadratic_eval_one_pos {θ : ℝ} (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    0 < (rootQuadratic θ).eval 1 := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hπ hθ
  simp only [Real.cos_zero] at hc
  simp only [rootQuadratic, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  nlinarith

/-- Positivity at `-1` away from the endpoint angle `π`. -/
theorem rootQuadratic_eval_neg_one_pos {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ < Real.pi) :
    0 < (rootQuadratic θ).eval (-1) := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hθ le_rfl hπ
  simp only [Real.cos_pi] at hc
  simp only [rootQuadratic, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  nlinarith

/-- Multiplicity contributed by an angle at the first endpoint. -/
theorem rootQuadratic_rootMultiplicity_one {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ < Real.pi) :
    rootMultiplicity 1 (rootQuadratic θ) = if θ = 0 then 2 else 0 := by
  split_ifs with hz
  · rw [hz, rootQuadratic_zero]
    simpa using rootMultiplicity_X_sub_C_pow (1 : ℝ) 2
  · exact rootMultiplicity_eq_zero (ne_of_gt (rootQuadratic_eval_one_pos
      (lt_of_le_of_ne hθ (Ne.symm hz)) hπ.le))

/-- Multiplicity contributed by an angle at the second endpoint. -/
theorem rootQuadratic_rootMultiplicity_neg_one {θ : ℝ} (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    rootMultiplicity (-1) (rootQuadratic θ) = if θ = Real.pi then 2 else 0 := by
  split_ifs with hz
  · rw [hz, rootQuadratic_pi]
    simpa using rootMultiplicity_X_sub_C_pow (-1 : ℝ) 2
  · exact rootMultiplicity_eq_zero (ne_of_gt (rootQuadratic_eval_neg_one_pos
      hθ.le (lt_of_le_of_ne hπ hz)))

/-- Root multiplicities add over a finite product of monic factors. -/
theorem rootMultiplicity_prod_monic {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i, (p i).Monic) (x : ℝ) :
    rootMultiplicity x (∏ i ∈ s, p i) = ∑ i ∈ s, rootMultiplicity x (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      rootMultiplicity_mul ((hp i).mul
        (monic_prod_of_monic s p (fun j _ => hp j))).ne_zero, ih]

/-- The exact alternating angle condition in `eq:blocks-fg`, indexed from zero. -/
structure AngleBlock (s : ℕ) where
  nonempty : 1 ≤ s
  a : Fin s → ℝ
  b : Fin s → ℝ
  a_nonneg : ∀ i, 0 ≤ a i
  a_lt_b : ∀ i, a i < b i
  b_le_pi : ∀ i, b i ≤ Real.pi
  alternating : ∀ i j, i < j → b i < a j

namespace AngleBlock

variable {s : ℕ} (B : AngleBlock s)

theorem a_lt_pi (i : Fin s) : B.a i < Real.pi :=
  (B.a_lt_b i).trans_le (B.b_le_pi i)

theorem b_pos (i : Fin s) : 0 < B.b i :=
  (B.a_nonneg i).trans_lt (B.a_lt_b i)

theorem a_strictMono : StrictMono B.a := by
  intro i j hij
  exact (B.a_lt_b i).trans (B.alternating i j hij)

theorem b_strictMono : StrictMono B.b := by
  intro i j hij
  exact (B.alternating i j hij).trans (B.a_lt_b j)

theorem a_ne_b (i j : Fin s) : B.a i ≠ B.b j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ne_of_lt ((B.a_lt_b i).trans
      ((B.alternating i j hij).trans (B.a_lt_b j)))
  · exact ne_of_lt (B.a_lt_b i)
  · exact ne_of_gt (B.alternating j i hji)

theorem a_eq_zero_only_first {i : Fin s} (hi : B.a i = 0) : i.val = 0 := by
  by_contra h
  have hs : 0 < s := by omega
  let first : Fin s := ⟨0, hs⟩
  have hfi : first < i := by
    change 0 < i.val
    omega
  have := (B.a_nonneg first).trans_lt (B.a_strictMono hfi)
  linarith

theorem b_eq_pi_only_last {i : Fin s} (hi : B.b i = Real.pi) : i.val + 1 = s := by
  by_contra h
  have his : i.val + 1 < s := by omega
  let next : Fin s := ⟨i.val + 1, his⟩
  have hin : i < next := by
    change i.val < i.val + 1
    omega
  have := (B.b_strictMono hin).trans_le (B.b_le_pi next)
  linarith

/-- First spectral polynomial in `eq:blocks-fg`. -/
def f : ℝ[X] := (X - 1) * ∏ i, rootQuadratic (B.a i)

/-- Second spectral polynomial in `eq:blocks-fg`. -/
def g : ℝ[X] := (X + 1) * ∏ i, rootQuadratic (B.b i)

theorem f_monic : B.f.Monic :=
  (monic_X_sub_C 1).mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => rootQuadratic_monic _))

theorem g_monic : B.g.Monic := by
  have hx : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  exact hx.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => rootQuadratic_monic _))

@[simp] theorem f_natDegree : B.f.natDegree = 2 * s + 1 := by
  have hx : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hdeg : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  unfold f
  rw [natDegree_mul hx.ne_zero
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => rootQuadratic_monic _)).ne_zero,
    hdeg, natDegree_prod_of_monic _ _ (fun i _ => rootQuadratic_monic _)]
  simp
  omega

@[simp] theorem g_natDegree : B.g.natDegree = 2 * s + 1 := by
  have hx : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  have hdeg : (X + 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℝ)
  unfold g
  rw [natDegree_mul hx.ne_zero
    (Polynomial.monic_prod_of_monic _ _ (fun i _ => rootQuadratic_monic _)).ne_zero,
    hdeg, natDegree_prod_of_monic _ _ (fun i _ => rootQuadratic_monic _)]
  simp
  omega


/-- Index of the first angle, whose existence is part of the block definition. -/
def first : Fin s := ⟨0, by have := B.nonempty; omega⟩

/-- Index of the last angle. -/
def last : Fin s := ⟨s - 1, by have := B.nonempty; omega⟩

@[simp] theorem first_val : B.first.val = 0 := rfl

@[simp] theorem last_val : B.last.val = s - 1 := rfl

theorem a_eq_zero_iff (i : Fin s) :
    B.a i = 0 ↔ i = B.first ∧ B.a B.first = 0 := by
  constructor
  · intro h
    have hi : i = B.first := Fin.ext (B.a_eq_zero_only_first h)
    exact ⟨hi, hi ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact h

theorem b_eq_pi_iff (i : Fin s) :
    B.b i = Real.pi ↔ i = B.last ∧ B.b B.last = Real.pi := by
  constructor
  · intro h
    have hlast := B.b_eq_pi_only_last h
    have hi : i = B.last := Fin.ext (by simp only [last_val]; omega)
    exact ⟨hi, hi ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact h

/-- The first endpoint has total root multiplicity one or three. -/
theorem f_rootMultiplicity_one :
    rootMultiplicity 1 B.f = if B.a B.first = 0 then 3 else 1 := by
  classical
  rw [f, rootMultiplicity_mul B.f_monic.ne_zero]
  have hx : rootMultiplicity (1 : ℝ) (X - 1 : ℝ[X]) = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (1 : ℝ)))
  rw [hx, rootMultiplicity_prod_monic _ _ (fun i => rootQuadratic_monic (B.a i))]
  simp_rw [rootQuadratic_rootMultiplicity_one (B.a_nonneg _) (B.a_lt_pi _)]
  by_cases hfirst : B.a B.first = 0
  · have heq : ∀ i, B.a i = 0 ↔ i = B.first := by
      intro i
      rw [B.a_eq_zero_iff]
      simp only [hfirst, and_true]
    simp_rw [heq]
    simp
  · have hneq : ∀ i, B.a i ≠ 0 := by
      intro i hi
      exact hfirst ((B.a_eq_zero_iff i).mp hi).2
    simp [hneq]

/-- The second endpoint has total root multiplicity one or three. -/
theorem g_rootMultiplicity_neg_one :
    rootMultiplicity (-1) B.g = if B.b B.last = Real.pi then 3 else 1 := by
  classical
  rw [g, rootMultiplicity_mul B.g_monic.ne_zero]
  have hx : rootMultiplicity (-1 : ℝ) (X + 1 : ℝ[X]) = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (-1 : ℝ)))
  rw [hx, rootMultiplicity_prod_monic _ _ (fun i => rootQuadratic_monic (B.b i))]
  simp_rw [rootQuadratic_rootMultiplicity_neg_one (B.b_pos _) (B.b_le_pi _)]
  by_cases hlast : B.b B.last = Real.pi
  · have heq : ∀ i, B.b i = Real.pi ↔ i = B.last := by
      intro i
      rw [B.b_eq_pi_iff]
      simp only [hlast, and_true]
    simp_rw [heq]
    simp
  · have hneq : ∀ i, B.b i ≠ Real.pi := by
      intro i hi
      exact hlast ((B.b_eq_pi_iff i).mp hi).2
    simp [hneq]

end AngleBlock

/-- `def:blocks-block`, using the central manuscript triple and its spectral
polynomials. This definition includes the two optional endpoint angles. -/
def IsHyperbolicBlock (T : HGM.Triple) : Prop :=
  ∃ s : ℕ, ∃ B : AngleBlock s, T.d = 2 * s + 1 ∧ T.f = B.f ∧ T.g = B.g

theorem IsHyperbolicBlock.dimension_odd {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    Odd T.d := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  exact ⟨s, by omega⟩

theorem IsHyperbolicBlock.dimension_ge_three {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    3 ≤ T.d := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  have := B.nonempty
  omega

theorem IsHyperbolicBlock.admissible {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    T.Admissible := by
  apply T.admissible_iff.mpr
  have hodd := h.dimension_odd
  have heven := T.q.even_degree
  have hne : T.q.poly.natDegree ≠ T.d := by
    intro heq
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  exact lt_of_le_of_ne T.q_degree_le hne


/-- The central triple's first endpoint multiplicity is the multiplicity of its fixed root. -/
theorem triple_f_rootMultiplicity_one (T : HGM.Triple) :
    rootMultiplicity 1 T.f = T.kappa1 := by
  unfold HGM.Triple.f
  change rootMultiplicity 1 ((X - C (1 : ℝ)) ^ T.kappa1 * T.p.poly) = T.kappa1
  rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow T.p.ne_zero,
    rootMultiplicity_eq_zero T.p.at_one_ne_zero, zero_add]

/-- The central triple's second endpoint multiplicity is the multiplicity of its fixed root. -/
theorem triple_g_rootMultiplicity_neg_one (T : HGM.Triple) :
    rootMultiplicity (-1) T.g = T.kappa2 := by
  unfold HGM.Triple.g
  have hx : (X + 1 : ℝ[X]) = X - C (-1 : ℝ) := by simp
  rw [hx, mul_comm, rootMultiplicity_mul_X_sub_C_pow T.q.ne_zero,
    rootMultiplicity_eq_zero T.q.at_neg_one_ne_zero, zero_add]

/-- Endpoint classification asserted in `prop:blocks-lorentzian`; this part
follows from the block definition alone and does not require a signature theorem. -/
theorem block_kappa1 {T : HGM.Triple} {s : ℕ} (B : AngleBlock s) (hf : T.f = B.f) :
    T.kappa1 = if B.a B.first = 0 then 3 else 1 := by
  rw [← triple_f_rootMultiplicity_one T, hf, B.f_rootMultiplicity_one]

theorem block_kappa2 {T : HGM.Triple} {s : ℕ} (B : AngleBlock s) (hg : T.g = B.g) :
    T.kappa2 = if B.b B.last = Real.pi then 3 else 1 := by
  rw [← triple_g_rootMultiplicity_neg_one T, hg, B.g_rootMultiplicity_neg_one]

theorem block_kappa1_eq_three_iff {T : HGM.Triple} {s : ℕ} (B : AngleBlock s)
    (hf : T.f = B.f) : T.kappa1 = 3 ↔ B.a B.first = 0 := by
  rw [block_kappa1 B hf]
  split_ifs <;> simp_all

theorem block_kappa2_eq_three_iff {T : HGM.Triple} {s : ℕ} (B : AngleBlock s)
    (hg : T.g = B.g) : T.kappa2 = 3 ↔ B.b B.last = Real.pi := by
  rw [block_kappa2 B hg]
  split_ifs <;> simp_all

theorem IsHyperbolicBlock.endpointMultiplicities {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    (T.kappa1 = 1 ∨ T.kappa1 = 3) ∧ (T.kappa2 = 1 ∨ T.kappa2 = 3) := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  rw [block_kappa1 B hf, block_kappa2 B hg]
  constructor <;> split_ifs <;> simp

/-- The sign `ω_j = (-1)^(j+n_j)` in `lem:signature`, with manuscript
one-based index `j`. -/
def rootSign (j n : ℕ) : ℤ := (-1) ^ (j + n)

theorem rootSign_eq_one_or_neg_one (j n : ℕ) :
    rootSign j n = 1 ∨ rootSign j n = -1 := by
  exact neg_one_pow_eq_or ℤ (j + n)

theorem rootSign_ne_zero (j n : ℕ) : rootSign j n ≠ 0 := by
  rcases rootSign_eq_one_or_neg_one j n with h | h <;> simp [h]

/-- The change in the root sign is governed by the number of roots crossed. -/
theorem rootSign_step (j n m : ℕ) :
    rootSign (j + 1) (n + m) = (-1 : ℤ) ^ (m + 1) * rootSign j n := by
  unfold rootSign
  rw [← pow_add]
  congr 1
  omega

/-- Elementary parity assertion of `lem:signature`. -/
theorem rootSign_step_eq_neg_iff (j n m : ℕ) :
    rootSign (j + 1) (n + m) = -rootSign j n ↔ Even m := by
  rw [rootSign_step]
  have hp : (-1 : ℤ) ^ (m + 1) = -1 ↔ Even m := by
    rw [neg_one_pow_eq_neg_one_iff_odd (by norm_num)]
    simp only [Nat.odd_add_one, Nat.not_odd_iff_even]
  constructor
  · intro h
    apply hp.mp
    have hn := rootSign_ne_zero j n
    exact (mul_right_cancel₀ hn) (by simpa using h)
  · intro h
    rw [hp.mpr h, neg_one_mul]

/-- Number of roots of `g` strictly below an angle, counted with multiplicity
by indexing the complete list of roots. -/
def countBelow {d : ℕ} (g : Fin d → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun k => g k < t).card

/-- Number of roots of `g` strictly between two angles. -/
def countBetween {d : ℕ} (g : Fin d → ℝ) (lo hi : ℝ) : ℕ :=
  (Finset.univ.filter fun k => lo < g k ∧ g k < hi).card

/-- For ordered distinct-color roots the cumulative count changes by the
number of intervening roots, including when the two `f` angles coincide. -/
theorem countBelow_add_countBetween {d : ℕ} (g : Fin d → ℝ)
    {lo hi : ℝ} (horder : lo ≤ hi) (hdisjoint : ∀ k, g k ≠ lo) :
    countBelow g hi = countBelow g lo + countBetween g lo hi := by
  classical
  have hsets : (Finset.univ.filter fun k => g k < hi) =
      (Finset.univ.filter fun k => g k < lo) ∪
      (Finset.univ.filter fun k => lo < g k ∧ g k < hi) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hk
      rcases lt_or_gt_of_ne (hdisjoint k) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hk⟩
    · rintro (hk | hk)
      · exact hk.trans_le horder
      · exact hk.2
  unfold countBelow countBetween
  rw [hsets, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.mpr (by intro k _ hk hk'; linarith)

/-- The sign-flip criterion of `lem:signature` for the actual ordered root
counts.  Indices `j,j+1` are manuscript indices, not Lean `Fin` indices. -/
theorem rootSign_flip_iff_even_between {d : ℕ} (g : Fin d → ℝ)
    (j : ℕ) {lo hi : ℝ} (horder : lo ≤ hi) (hdisjoint : ∀ k, g k ≠ lo) :
    rootSign (j + 1) (countBelow g hi) = -rootSign j (countBelow g lo) ↔
      Even (countBetween g lo hi) := by
  rw [countBelow_add_countBetween g horder hdisjoint]
  exact rootSign_step_eq_neg_iff _ _ _

/-- The alternating sum used in the proof of `lem:signature`(b), before
invoking the external theorem relating that sum to a form's signature. -/
theorem sum_rootSign_no_crossings (d : ℕ) :
    (∑ j : Fin d, rootSign (j.val + 1) 0) = if Even d then 0 else -1 := by
  simp only [rootSign, add_zero, pow_succ, mul_neg_one, Finset.sum_neg_distrib]
  rw [Fin.sum_neg_one_pow]
  split_ifs <;> norm_num

theorem abs_sum_rootSign_no_crossings {d : ℕ} (hd : Odd d) :
    |∑ j : Fin d, rootSign (j.val + 1) 0| = 1 := by
  rw [sum_rootSign_no_crossings, if_neg (Nat.not_even_iff_odd.mpr hd)]
  norm_num

/-- Number of positive signs in a finite list. -/
def positiveCount {d : ℕ} (signs : Fin d → ℤ) : ℕ :=
  (Finset.univ.filter fun j => signs j = 1).card

/-- A sign list's sum is its positive count minus its negative count. -/
theorem sum_signs_eq_twice_positiveCount_sub {d : ℕ} (signs : Fin d → ℤ)
    (h : ∀ j, signs j = 1 ∨ signs j = -1) :
    (∑ j, signs j) = 2 * (positiveCount signs : ℤ) - d := by
  classical
  have heq : ∀ j, signs j = (if signs j = 1 then (2 : ℤ) else 0) - 1 := by
    intro j
    rcases h j with hj | hj <;> simp [hj]
  calc
    (∑ j, signs j) = ∑ j, ((if signs j = 1 then (2 : ℤ) else 0) - 1) :=
      Finset.sum_congr rfl (fun j _ => heq j)
    _ = 2 * (positiveCount signs : ℤ) - d := by
      rw [Finset.sum_sub_distrib]
      simp [positiveCount, Finset.sum_ite, mul_comm]

/-- The near-extremal sign sum in the converse of `lem:signature`(a)
means that there is exactly one sign of one of the two kinds. -/
theorem abs_sum_signs_eq_dim_sub_two_iff {d : ℕ} (hd : 3 ≤ d)
    (signs : Fin d → ℤ) (h : ∀ j, signs j = 1 ∨ signs j = -1) :
    |∑ j, signs j| = (d : ℤ) - 2 ↔
      positiveCount signs = 1 ∨ positiveCount signs + 1 = d := by
  rw [sum_signs_eq_twice_positiveCount_sub signs h]
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast hd
  rw [abs_eq (by omega : (0 : ℤ) ≤ (d : ℤ) - 2)]
  constructor
  · rintro (hpos | hneg)
    · right
      exact_mod_cast (show (positiveCount signs : ℤ) + 1 = d by omega)
    · left
      exact_mod_cast (show (positiveCount signs : ℤ) = 1 by omega)
  · rintro (hcount | hcount)
    · right
      have : (positiveCount signs : ℤ) = 1 := by exact_mod_cast hcount
      omega
    · left
      have : (positiveCount signs : ℤ) + 1 = d := by exact_mod_cast hcount
      omega

/-- Number of negative signs in a finite list. -/
def negativeCount {d : ℕ} (signs : Fin d → ℤ) : ℕ :=
  (Finset.univ.filter fun j => signs j = -1).card

theorem positiveCount_add_negativeCount {d : ℕ} (signs : Fin d → ℤ)
    (h : ∀ j, signs j = 1 ∨ signs j = -1) :
    positiveCount signs + negativeCount signs = d := by
  classical
  have hneg : ∀ j, signs j = -1 ↔ ¬signs j = 1 := by
    intro j
    rcases h j with hj | hj <;> simp [hj]
  unfold positiveCount negativeCount
  simp_rw [hneg]
  rw [Finset.card_filter_add_card_filter_not]
  simp

private theorem minority_index {d : ℕ} (signs : Fin d → ℤ) (v : ℤ)
    (hc : (Finset.univ.filter fun j => signs j = v).card = 1) :
    ∃ k, ∀ j, signs j = v ↔ j = k := by
  classical
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  refine ⟨k, fun j => ?_⟩
  have hmem := congrArg (fun t : Finset (Fin d) => j ∈ t) hk
  simpa using hmem

/-- The exact single exceptional sign conclusion in the converse argument of
`lem:signature`(a). -/
theorem exists_one_exception_of_abs_sum {d : ℕ} (hd : 3 ≤ d)
    (signs : Fin d → ℤ) (h : ∀ j, signs j = 1 ∨ signs j = -1)
    (hsum : |∑ j, signs j| = (d : ℤ) - 2) :
    ∃ k : Fin d, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ j, signs j = if j = k then -ε else ε := by
  classical
  rcases (abs_sum_signs_eq_dim_sub_two_iff hd signs h).mp hsum with hc | hc
  · obtain ⟨k, hk⟩ := minority_index signs 1 hc
    refine ⟨k, -1, Or.inr rfl, fun j => ?_⟩
    by_cases hj : j = k
    · simp [hj, (hk k).mpr rfl]
    · have hn : signs j ≠ 1 := fun heq => hj ((hk j).mp heq)
      simp [hj, (h j).resolve_left hn]
  · have htotal := positiveCount_add_negativeCount signs h
    have hn : negativeCount signs = 1 := by omega
    obtain ⟨k, hk⟩ := minority_index signs (-1) hn
    refine ⟨k, 1, Or.inl rfl, fun j => ?_⟩
    by_cases hj : j = k
    · simp [hj, (hk k).mpr rfl]
    · have hn : signs j ≠ -1 := fun heq => hj ((hk j).mp heq)
      simp [hj, (h j).resolve_right hn]

/-- Two positions of a list with one exceptional sign have opposite signs
exactly when one of the positions is exceptional. -/
theorem one_exception_opposite_iff {d : ℕ} (k i j : Fin d) (hij : i ≠ j)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (if j = k then -ε else ε) = -(if i = k then -ε else ε) ↔ i = k ∨ j = k := by
  rcases hε with rfl | rfl <;> split_ifs <;> simp_all

/-- In a list with one exceptional sign, two distinct sign-changing steps
must be consecutive. This is the sign-change observation in the converse of
`lem:signature`(a). -/
theorem two_flips_consecutive {d : ℕ} (k : Fin d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i i' j j' : Fin d) (hi : i'.val = i.val + 1) (hj : j'.val = j.val + 1)
    (hij : i.val < j.val)
    (hflip_i : (if i' = k then -ε else ε) = -(if i = k then -ε else ε))
    (hflip_j : (if j' = k then -ε else ε) = -(if j = k then -ε else ε)) :
    j.val = i.val + 1 := by
  have hne_i : i ≠ i' := by intro h; have := congrArg Fin.val h; omega
  have hne_j : j ≠ j' := by intro h; have := congrArg Fin.val h; omega
  have hi' := (one_exception_opposite_iff k i i' hne_i hε).mp hflip_i
  have hj' := (one_exception_opposite_iff k j j' hne_j hε).mp hflip_j
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
  all_goals have hvi := congrArg Fin.val hi'
  all_goals have hvj := congrArg Fin.val hj'
  all_goals omega

/-- A finite sign list with one exceptional sign has the required block sum.
This covers both sign patterns displayed in the proof of `lem:signature`(a). -/
theorem sum_one_exception {d : ℕ} (k : Fin d) (ε : ℤ) :
    (∑ j : Fin d, if j = k then -ε else ε) = (d : ℤ) * ε - 2 * ε := by
  classical
  calc
    (∑ j : Fin d, if j = k then -ε else ε) =
        ∑ j : Fin d, (ε + if j = k then -2 * ε else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = (d : ℤ) * ε - 2 * ε := by
      rw [Finset.sum_add_distrib]
      simp
      ring

theorem abs_sum_one_exception {d : ℕ} (hd : 2 ≤ d) (k : Fin d)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    |∑ j : Fin d, if j = k then -ε else ε| = (d : ℤ) - 2 := by
  rw [sum_one_exception]
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
  rcases hε with rfl | rfl
  · simp only [mul_one]
    exact abs_of_nonneg (by omega)
  · simp only [mul_neg_one]
    rw [show -(d : ℤ) - -2 = -((d : ℤ) - 2) by ring, abs_neg]
    exact abs_of_nonneg (by omega)

end HGM.Blocks
