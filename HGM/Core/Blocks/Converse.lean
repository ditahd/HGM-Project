import HGM.Core.Blocks.Roots
import HGM.Core.Blocks.Triples
import HGM.Core.Signature.Symmetry
import Mathlib.Data.Multiset.Sort

/-! # The root-list converse for hyperbolic blocks

This file concerns exact real angle lists and their actual polynomial products.
The invariant-form signature theorem is a separate analytic input.
-/

noncomputable section
open Polynomial
open scoped BigOperators

namespace HGM.BlockConverse

/-- Cumulative root counts are monotone in the threshold. -/
theorem countBelow_mono {m : ℕ} (η : Fin m → ℝ) {u v : ℝ} (huv : u ≤ v) :
    Blocks.countBelow η u ≤ Blocks.countBelow η v := by
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans_le huv

theorem countBelow_le {m : ℕ} (η : Fin m → ℝ) (t : ℝ) : Blocks.countBelow η t ≤ m := by
  have h := Finset.card_le_card (Finset.filter_subset (fun j => η j < t) Finset.univ)
  simpa [Blocks.countBelow] using h

/-- The indices below a threshold form the initial segment with length equal
to the cumulative root count. Monotonicity suffices even for repeated roots. -/
theorem monotone_lt_iff_index_lt_count {m : ℕ} (η : Fin m → ℝ) (hη : Monotone η)
    (i : Fin m) (t : ℝ) : η i < t ↔ i.val < Blocks.countBelow η t := by
  constructor
  · intro hi
    have hs : Finset.Iic i ⊆ Finset.univ.filter (fun j => η j < t) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hη (Finset.mem_Iic.mp hj)).trans_lt hi
    have hc := Finset.card_le_card hs
    have hc' : i.val + 1 ≤ Blocks.countBelow η t := by simpa [Blocks.countBelow] using hc
    omega
  · intro hi
    by_contra hnot
    have hs : (Finset.univ.filter fun j => η j < t) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      apply Finset.mem_Iio.mpr
      by_contra hji
      have hle : i ≤ j := le_of_not_gt hji
      have hm := hη hle
      linarith
    have hc := Finset.card_le_card hs
    have hc' : Blocks.countBelow η t ≤ i.val := by simpa [Blocks.countBelow] using hc
    omega

private theorem step_bounds {r m δ : ℕ} (f : Fin r → ℕ)
    (hbound : ∀ i, f i ≤ m)
    (hstep : ∀ i j, j.val = i.val + 1 → f i < f j)
    (hstart : ∀ i, i.val = 0 → δ ≤ f i) :
    ∀ i, i.val + δ ≤ f i ∧ f i + (r - 1 - i.val) ≤ m := by
  have hlower : ∀ n, ∀ i : Fin r, i.val = n → n + δ ≤ f i := by
    intro n
    induction n with
    | zero => intro i hi; simpa using hstart i hi
    | succ n ih =>
      intro i hi
      have hir := i.isLt
      let p : Fin r := ⟨n, by omega⟩
      have hp := ih p rfl
      have hs := hstep p i (by dsimp [p]; omega)
      omega
  have hupper : ∀ n, ∀ i : Fin r, r - 1 - i.val = n → f i + n ≤ m := by
    intro n
    induction n with
    | zero => intro i hi; simpa using hbound i
    | succ n ih =>
      intro i hi
      have hir := i.isLt
      let q : Fin r := ⟨i.val + 1, by omega⟩
      have hq := ih q (by dsimp [q]; omega)
      have hs := hstep i q rfl
      omega
  intro i
  exact ⟨hlower i.val i rfl, hupper (r - 1 - i.val) i rfl⟩

/-- Alternating parity and the degree bound leave no room for an excess in any
cumulative blue count. This replaces the gap-excess bookkeeping by the same
integer argument applied directly to initial segments. -/
theorem cumulative_counts_rigid {r m δ : ℕ} (hδ : δ ≤ 1) (hm : m ≤ r + δ)
    (f : Fin r → ℕ) (hmono : Monotone f) (hbound : ∀ i, f i ≤ m)
    (hparity : ∀ i, (f i + i.val) % 2 = δ) : ∀ i, f i = i.val + δ := by
  have hstep : ∀ i j, j.val = i.val + 1 → f i < f j := by
    intro i j hij
    have hle : i ≤ j := by change i.val ≤ j.val; omega
    have hm := hmono hle
    have hi := hparity i
    have hj := hparity j
    omega
  have hstart : ∀ i, i.val = 0 → δ ≤ f i := by
    intro i hi
    have hp := hparity i
    omega
  intro i
  have hi := step_bounds f hbound hstep hstart i
  have hp := hparity i
  have hir := i.isLt
  omega

/-- Complete half-circle defect-root lists. Repetitions are allowed initially;
all polynomial factors and all multiplicities are part of the data. -/
structure HalfAngles (T : HGM.Triple) (r m : ℕ) where
  red : Fin r → FunctionGroup.Angle
  blue : Fin m → FunctionGroup.Angle
  red_mono : Monotone (fun i => (red i : ℝ))
  blue_mono : Monotone (fun i => (blue i : ℝ))
  disjoint : ∀ i j, (red i : ℝ) ≠ (blue j : ℝ)
  p_factor : T.p.poly = ∏ i, Blocks.rootQuadratic (red i)
  q_factor : T.q.poly = ∏ i, Blocks.rootQuadratic (blue i)

namespace HalfAngles

variable {T : HGM.Triple} {r m : ℕ} (D : HalfAngles T r m)

include D

def below (i : Fin r) : ℕ := Blocks.countBelow (fun j => (D.blue j : ℝ)) (D.red i)

def positiveSign (i : Fin r) : ℤ := Blocks.rootSign (T.kappa1 + i.val + 1) (D.below i)

/-- Signed sum of the full symmetric red root list: initial zero-root signs
and both members of every reflected nonzero pair. -/
def signedSum : ℤ :=
  (∑ j : Fin T.kappa1, Blocks.rootSign (j.val + 1) 0) + 2 * ∑ i, D.positiveSign i

@[simp] theorem p_degree : T.p.poly.natDegree = 2 * r := by
  rw [D.p_factor, natDegree_prod_of_monic _ _ (fun i _ => Blocks.rootQuadratic_monic _)]
  simp
  omega

@[simp] theorem q_degree : T.q.poly.natDegree = 2 * m := by
  rw [D.q_factor, natDegree_prod_of_monic _ _ (fun i _ => Blocks.rootQuadratic_monic _)]
  simp
  omega

theorem dimension_red : T.kappa1 + 2 * r = T.d := by
  rw [← D.p_degree]
  exact T.kappa1_add_degree

theorem dimension_blue : T.kappa2 + 2 * m = T.d := by
  rw [← D.q_degree]
  exact T.kappa2_add_degree

theorem kappa1_odd (hd : Odd T.d) : Odd T.kappa1 := by
  obtain ⟨k, hk⟩ := hd
  have hdim := D.dimension_red
  refine ⟨(T.kappa1 - 1) / 2, ?_⟩
  omega

/-- Actual signed-root balance forces the two possible initial endpoint types
and the common signs of all nonzero red roots. -/
theorem sign_classification (hodd : Odd T.d) (hd : 3 ≤ T.d)
    (hsum : |D.signedSum| = (T.d : ℤ) - 2) :
    (T.kappa1 = 1 ∧ ∀ i, D.positiveSign i = 1) ∨
      (T.kappa1 = 3 ∧ ∀ i, D.positiveSign i = -1) := by
  apply SignatureSymmetry.symmetric_sign_classification (D.kappa1_odd hodd)
    (by have := D.dimension_red; omega) D.positiveSign
    (fun i => Blocks.rootSign_eq_one_or_neg_one _ _)
  simpa only [signedSum, D.dimension_red] using hsum

/-- In either possible endpoint type, the cumulative blue counts are exactly
their minimal values `i` or `i+1`. -/
theorem exact_counts (hadm : T.Admissible)
    (hc : (T.kappa1 = 1 ∧ ∀ i, D.positiveSign i = 1) ∨
      (T.kappa1 = 3 ∧ ∀ i, D.positiveSign i = -1)) :
    ∃ δ : ℕ, δ ≤ 1 ∧ T.kappa1 = 1 + 2 * δ ∧
      (∀ i, D.below i = i.val + δ) := by
  have hmono : Monotone D.below := fun i j hij => countBelow_mono _ (D.red_mono hij)
  have hbound : ∀ i, D.below i ≤ m := fun i => countBelow_le _ _
  have hd1 := D.dimension_red
  have hd2 := D.dimension_blue
  have hk2 : 1 ≤ T.kappa2 := hadm
  rcases hc with ⟨hk, hs⟩ | ⟨hk, hs⟩
  · have hparity : ∀ i, (D.below i + i.val) % 2 = 0 := by
      intro i
      have hh := hs i
      change (-1 : ℤ) ^ (T.kappa1 + i.val + 1 + D.below i) = 1 at hh
      have he := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).mp hh
      have hp := Nat.even_iff.mp he
      omega
    exact ⟨0, by omega, by omega,
      cumulative_counts_rigid (by omega) (by omega) D.below hmono hbound hparity⟩
  · have hparity : ∀ i, (D.below i + i.val) % 2 = 1 := by
      intro i
      have hh := hs i
      change (-1 : ℤ) ^ (T.kappa1 + i.val + 1 + D.below i) = -1 at hh
      have he := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℤ) ≠ 1)).mp hh
      have hp := Nat.odd_iff.mp he
      omega
    exact ⟨1, by omega, by omega,
      cumulative_counts_rigid (by omega) (by omega) D.below hmono hbound hparity⟩


/-- Complete the red half-list by the optional initial zero. -/
def completedRed (δ : ℕ) (i : Fin (δ + r)) : ℝ :=
  if h : i.val < δ then 0 else D.red ⟨i.val - δ, by have := i.isLt; omega⟩

/-- Complete the blue half-list by the optional final `π`. -/
def completedBlue (e : ℕ) (i : Fin (m + e)) : ℝ :=
  if h : i.val < m then D.blue ⟨i.val, h⟩ else Real.pi

/-- The exact cumulative counts give the endpoint-completed alternating chain. -/
def completedBlock (δ e : ℕ) (hδ : δ ≤ 1) (he : e ≤ 1)
    (hs : 1 ≤ δ + r) (hsize : δ + r = m + e)
    (hcounts : ∀ i, D.below i = i.val + δ) : Blocks.AngleBlock (δ + r) where
  nonempty := hs
  a := D.completedRed δ
  b := fun i => D.completedBlue e (Fin.cast hsize i)
  a_nonneg := by
    intro i
    unfold completedRed
    split_ifs
    · exact le_rfl
    · exact (D.red _).property.1.le
  a_lt_b := by
    intro i
    unfold completedRed completedBlue
    split_ifs with ha hb hb
    · exact (D.blue _).property.1
    · exact Real.pi_pos
    · let ri : Fin r := ⟨i.val - δ, by have := i.isLt; omega⟩
      let bj : Fin m := ⟨i.val, hb⟩
      have hnot : ¬(D.blue bj : ℝ) < D.red ri := by
        rw [monotone_lt_iff_index_lt_count _ D.blue_mono]
        change ¬bj.val < D.below ri
        rw [hcounts]
        dsimp [ri, bj]
        omega
      have hneq := D.disjoint ri bj
      exact lt_of_le_of_ne (le_of_not_gt hnot) hneq
    · exact (D.red _).property.2
  b_le_pi := by
    intro i
    unfold completedBlue
    split_ifs
    · exact (D.blue _).property.2.le
    · exact le_rfl
  alternating := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    have him : i.val < m := by omega
    have hjδ : δ ≤ j.val := by omega
    let ri : Fin r := ⟨j.val - δ, by omega⟩
    let bi : Fin m := ⟨i.val, him⟩
    have hlt : bi.val < D.below ri := by
      rw [hcounts]
      dsimp [ri, bi]
      omega
    have hangle := (monotone_lt_iff_index_lt_count _ D.blue_mono bi (D.red ri)).mpr hlt
    change D.completedBlue e (Fin.cast hsize i) < D.completedRed δ j
    unfold completedBlue completedRed
    simp only [Fin.val_cast]
    rw [dif_pos him, dif_neg (not_lt.mpr hjδ)]
    exact hangle

theorem prod_completedRed (δ : ℕ) :
    (∏ i : Fin (δ + r), Blocks.rootQuadratic (D.completedRed δ i)) =
      (Blocks.rootQuadratic 0) ^ δ * ∏ i, Blocks.rootQuadratic (D.red i) := by
  rw [Fin.prod_univ_add]
  have hleft : ∀ i : Fin δ,
      Blocks.rootQuadratic (D.completedRed δ (Fin.castAdd r i)) = Blocks.rootQuadratic 0 := by
    intro i
    simp only [completedRed, Fin.val_castAdd, dif_pos i.isLt]
  have hright : ∀ i : Fin r,
      Blocks.rootQuadratic (D.completedRed δ (Fin.natAdd δ i)) = Blocks.rootQuadratic (D.red i) := by
    intro i
    unfold completedRed
    rw [dif_neg (by change ¬δ + i.val < δ; omega)]
    congr 2
    congr 1
    apply Fin.ext
    simp
  simp_rw [hleft, hright]
  simp

theorem prod_completedBlue (e : ℕ) :
    (∏ i : Fin (m + e), Blocks.rootQuadratic (D.completedBlue e i)) =
      (∏ i, Blocks.rootQuadratic (D.blue i)) * (Blocks.rootQuadratic Real.pi) ^ e := by
  rw [Fin.prod_univ_add]
  have hleft : ∀ i : Fin m,
      Blocks.rootQuadratic (D.completedBlue e (Fin.castAdd e i)) = Blocks.rootQuadratic (D.blue i) := by
    intro i
    unfold completedBlue
    simp only [Fin.val_castAdd]
    rw [dif_pos i.isLt]
  have hright : ∀ i : Fin e,
      Blocks.rootQuadratic (D.completedBlue e (Fin.natAdd m i)) = Blocks.rootQuadratic Real.pi := by
    intro i
    unfold completedBlue
    rw [dif_neg (by change ¬m + i.val < m; omega)]
  simp_rw [hleft, hright]
  simp

omit D in
private theorem endpoint_power (x : ℝ[X]) (n : ℕ) : x * (x ^ 2) ^ n = x ^ (1 + 2 * n) := by
  rw [← pow_mul, show 1 + 2 * n = 2 * n + 1 by omega, pow_succ']

theorem completedBlock_f (δ e : ℕ) (hδ he hs hsize hcounts)
    (hk : T.kappa1 = 1 + 2 * δ) :
    (D.completedBlock δ e hδ he hs hsize hcounts).f = T.f := by
  change (X - 1) * (∏ i, Blocks.rootQuadratic (D.completedRed δ i)) = T.f
  rw [D.prod_completedRed, Blocks.rootQuadratic_zero, ← mul_assoc, endpoint_power,
    HGM.Triple.f, hk, D.p_factor]

theorem completedBlock_g (δ e : ℕ) (hδ he hs hsize hcounts)
    (hk : T.kappa2 = 1 + 2 * e) :
    (D.completedBlock δ e hδ he hs hsize hcounts).g = T.g := by
  have hprod : (∏ i : Fin (δ + r),
      Blocks.rootQuadratic (D.completedBlue e (Fin.cast hsize i))) =
      ∏ j : Fin (m + e), Blocks.rootQuadratic (D.completedBlue e j) := by
    exact Fin.prod_congr' (fun j => Blocks.rootQuadratic (D.completedBlue e j)) hsize
  change (X + 1) * (∏ i, Blocks.rootQuadratic (D.completedBlue e (Fin.cast hsize i))) = T.g
  rw [hprod, D.prod_completedBlue, Blocks.rootQuadratic_pi, HGM.Triple.g, hk, D.q_factor]
  calc
    (X + 1) * ((∏ i, Blocks.rootQuadratic (D.blue i)) * ((X + 1) ^ 2) ^ e) =
        ((X + 1) * ((X + 1) ^ 2) ^ e) * ∏ i, Blocks.rootQuadratic (D.blue i) := by ring
    _ = _ := by rw [endpoint_power]

/-- Degree balance determines whether the blue completion needs its final endpoint. -/
theorem completion_numbers (hadm : T.Admissible)
    (δ : ℕ) (hδ : δ ≤ 1) (hk : T.kappa1 = 1 + 2 * δ)
    (hcounts : ∀ i, D.below i = i.val + δ) :
    ∃ e : ℕ, e ≤ 1 ∧ T.kappa2 = 1 + 2 * e ∧ δ + r = m + e := by
  have hd1 := D.dimension_red
  have hd2 := D.dimension_blue
  have hk2 : 1 ≤ T.kappa2 := hadm
  have hk2le : T.kappa2 ≤ 3 := by
    by_cases hr : r = 0
    · omega
    · let last : Fin r := ⟨r - 1, by omega⟩
      have hb : D.below last ≤ m := countBelow_le _ _
      rw [hcounts] at hb
      dsimp [last] at hb
      omega
  exact ⟨(T.kappa2 - 1) / 2, by omega, by omega, by omega⟩

/-- The paper-internal converse: exact signed-root balance, complete defect
factor lists, and admissibility construct the actual hyperbolic block triple. -/
theorem exists_eq_block (hodd : Odd T.d) (hd : 3 ≤ T.d) (hadm : T.Admissible)
    (hsum : |D.signedSum| = (T.d : ℤ) - 2) :
    ∃ s : ℕ, ∃ B : Blocks.AngleBlock s, T = B.toTriple := by
  obtain ⟨δ, hδ, hk1, hcounts⟩ := D.exact_counts hadm (D.sign_classification hodd hd hsum)
  obtain ⟨e, he, hk2, hsize⟩ := D.completion_numbers hadm δ hδ hk1 hcounts
  have hs : 1 ≤ δ + r := by have := D.dimension_red; omega
  let B := D.completedBlock δ e hδ he hs hsize hcounts
  refine ⟨δ + r, B, HGM.Triple.ext_of_f_g ?_ ?_⟩
  · rw [B.toTriple_f]
    exact (D.completedBlock_f δ e hδ he hs hsize hcounts hk1).symm
  · rw [B.toTriple_g]
    exact (D.completedBlock_g δ e hδ he hs hsize hcounts hk2).symm

theorem isHyperbolicBlock (hodd : Odd T.d) (hd : 3 ≤ T.d) (hadm : T.Admissible)
    (hsum : |D.signedSum| = (T.d : ℤ) - 2) : Blocks.IsHyperbolicBlock T := by
  obtain ⟨s, B, rfl⟩ := D.exists_eq_block hodd hd hadm hsum
  exact B.toTriple_isHyperbolicBlock


/-- The complete sorted red angle list, with every endpoint and repeated root. -/
def fullRed : Fin (T.kappa1 + (r + r)) → ℝ :=
  Fin.addCases (fun _ : Fin T.kappa1 => 0)
    (Fin.addCases (fun i : Fin r => (D.red i : ℝ))
      (fun i : Fin r => 2 * Real.pi - D.red i.rev))

/-- The complete blue angle list. Its order has no effect on cumulative counts. -/
def fullBlue : Fin (T.kappa2 + (m + m)) → ℝ :=
  Fin.addCases (fun _ : Fin T.kappa2 => Real.pi)
    (Fin.addCases (fun i : Fin m => (D.blue i : ℝ))
      (fun i : Fin m => 2 * Real.pi - D.blue i))

omit D in
private theorem count_eq_sum {n : ℕ} (g : Fin n → ℝ) (t : ℝ) :
    Blocks.countBelow g t = ∑ i, if g i < t then (1 : ℕ) else 0 := by
  simp [Blocks.countBelow]

theorem fullBlue_count (t : ℝ) : Blocks.countBelow D.fullBlue t =
    T.kappa2 * (if Real.pi < t then 1 else 0) +
      Blocks.countBelow (fun j => (D.blue j : ℝ)) t +
      Blocks.countBelow (fun j => 2 * Real.pi - D.blue j) t := by
  rw [count_eq_sum, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [fullBlue, Fin.addCases_left, Fin.addCases_right]
  rw [count_eq_sum (fun j => (D.blue j : ℝ)),
    count_eq_sum (fun j => 2 * Real.pi - D.blue j)]
  simp [Nat.add_assoc]

@[simp] theorem fullBlue_count_zero : Blocks.countBelow D.fullBlue 0 = 0 := by
  have hpi : ¬Real.pi < 0 := not_lt.mpr Real.pi_pos.le
  have hblue : ∀ j, ¬(D.blue j : ℝ) < 0 := fun j => not_lt.mpr (D.blue j).property.1.le
  have href : ∀ j, ¬2 * Real.pi - D.blue j < 0 := by
    intro j
    linarith [(D.blue j).property.2, Real.pi_pos]
  rw [D.fullBlue_count]
  simp [Blocks.countBelow, hpi, hblue, href]

theorem fullBlue_count_red (i : Fin r) :
    Blocks.countBelow D.fullBlue (D.red i) = D.below i := by
  have hpi : ¬Real.pi < D.red i := not_lt.mpr (D.red i).property.2.le
  have href : ∀ j, ¬2 * Real.pi - D.blue j < D.red i := by
    intro j
    linarith [(D.blue j).property.2, (D.red i).property.2]
  rw [D.fullBlue_count]
  simp [Blocks.countBelow, hpi, href, below]

theorem fullBlue_count_reflected (i : Fin r) :
    Blocks.countBelow D.fullBlue (2 * Real.pi - D.red i) = T.d - D.below i := by
  have hpi : Real.pi < 2 * Real.pi - D.red i := by linarith [(D.red i).property.2]
  have hfar : Blocks.countBelow (fun j => (D.blue j : ℝ)) (2 * Real.pi - D.red i) = m := by
    have hb : ∀ j, (D.blue j : ℝ) < 2 * Real.pi - D.red i := by
      intro j
      linarith [(D.blue j).property.2]
    simp [Blocks.countBelow, hb]
  have hp : D.below i +
      Blocks.countBelow (fun j => 2 * Real.pi - D.blue j) (2 * Real.pi - D.red i) = m := by
    unfold below Blocks.countBelow
    have href : ∀ j, (2 * Real.pi - D.blue j < 2 * Real.pi - D.red i) ↔
        ¬(D.blue j : ℝ) < D.red i := by
      intro j
      have hn := D.disjoint i j
      constructor
      · intro h hbad
        linarith
      · intro h
        have hlt : (D.red i : ℝ) < D.blue j := lt_of_le_of_ne (le_of_not_gt h) hn
        linarith
    simp_rw [href]
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun j => (D.blue j : ℝ) < D.red i)
  rw [D.fullBlue_count, if_pos hpi, mul_one, hfar]
  have hd := D.dimension_blue
  omega

/-- The literal signed sum of the complete root lists. -/
def fullSignedSum : ℤ :=
  ∑ j : Fin (T.kappa1 + (r + r)),
    Blocks.rootSign (j.val + 1) (Blocks.countBelow D.fullBlue (D.fullRed j))

theorem fullSignedSum_eq (hodd : Odd T.d) : D.fullSignedSum = D.signedSum := by
  have hκ := D.kappa1_odd hodd
  have hd := D.dimension_red
  have hreflect : ∀ i : Fin r,
      Blocks.rootSign (T.kappa1 + (r + i.val) + 1)
        (Blocks.countBelow D.fullBlue (2 * Real.pi - D.red i.rev)) = D.positiveSign i.rev := by
    intro i
    rw [D.fullBlue_count_reflected]
    have hir := i.isLt
    have hidx : T.kappa1 + (r + i.val) + 1 = T.d - (i.rev.val + 1) + 1 := by
      simp only [Fin.val_rev]
      omega
    have hiD : i.rev.val + 1 ≤ T.d := by simp only [Fin.val_rev]; omega
    have hnD : D.below i.rev ≤ T.d := by
      have hn : D.below i.rev ≤ m := countBelow_le _ _
      have hb := D.dimension_blue
      omega
    rw [hidx, SignatureSymmetry.rootSign_mirror hκ hiD hnD]
    rfl
  rw [fullSignedSum, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [fullRed, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
    Fin.val_natAdd, D.fullBlue_count_zero, D.fullBlue_count_red]
  simp_rw [hreflect]
  have hrev : (∑ i : Fin r, D.positiveSign i.rev) = ∑ i, D.positiveSign i :=
    Equiv.sum_comp Fin.revPerm D.positiveSign
  rw [hrev]
  unfold signedSum positiveSign
  ring

/-- The completed polynomial triple follows from the signed sum of the actual
complete root arrays, not from an assumed block or Lorentzian conclusion. -/
theorem exists_eq_block_of_fullSum (hodd : Odd T.d) (hd : 3 ≤ T.d)
    (hadm : T.Admissible) (hsum : |D.fullSignedSum| = (T.d : ℤ) - 2) :
    ∃ s : ℕ, ∃ B : Blocks.AngleBlock s, T = B.toTriple := by
  apply D.exists_eq_block hodd hd hadm
  rwa [← D.fullSignedSum_eq hodd]

omit D in
private theorem monotone_addCases {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ)
    (hf : Monotone f) (hg : Monotone g) (hcross : ∀ i j, f i ≤ g j) :
    Monotone (Fin.addCases f g) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa using hf hij
    | right j => simpa using hcross i j
  | right i =>
    induction j using Fin.addCases with
    | left j => have hj := j.isLt; change a + i.val ≤ j.val at hij; omega
    | right j =>
      have h : i ≤ j := by change i.val ≤ j.val; change a + i.val ≤ a + j.val at hij; omega
      simpa using hg h

theorem fullRed_monotone : Monotone D.fullRed := by
  apply monotone_addCases _ _ monotone_const
  · apply monotone_addCases _ _ D.red_mono
    · intro i j hij
      have hrev : j.rev ≤ i.rev := by
        change j.rev.val ≤ i.rev.val
        simp only [Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        change i.val ≤ j.val at hij
        omega
      have hred := D.red_mono hrev
      linarith
    · intro i j
      linarith [(D.red i).property.2, (D.red j.rev).property.2]
  · intro i j
    induction j using Fin.addCases with
    | left j => simpa using (D.red j).property.1.le
    | right j => simp only [Fin.addCases_right]; linarith [(D.red j.rev).property.2, Real.pi_pos]

theorem fullRed_mem (j : Fin (T.kappa1 + (r + r))) : D.fullRed j ∈ Set.Ico 0 (2 * Real.pi) := by
  induction j using Fin.addCases with
  | left j => simpa [fullRed] using (show (0 : ℝ) ≤ 0 ∧ 0 < 2 * Real.pi from ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  | right j =>
    induction j using Fin.addCases with
    | left j => simp only [fullRed, Fin.addCases_right, Fin.addCases_left, Set.mem_Ico];
                exact ⟨(D.red j).property.1.le, by linarith [(D.red j).property.2, Real.pi_pos]⟩
    | right j => simp only [fullRed, Fin.addCases_right, Set.mem_Ico];
                 constructor <;> linarith [(D.red j.rev).property.1, (D.red j.rev).property.2, Real.pi_pos]

theorem fullBlue_mem (j : Fin (T.kappa2 + (m + m))) : D.fullBlue j ∈ Set.Ioo 0 (2 * Real.pi) := by
  induction j using Fin.addCases with
  | left j => simp only [fullBlue, Fin.addCases_left, Set.mem_Ioo]; constructor <;> linarith [Real.pi_pos]
  | right j =>
    induction j using Fin.addCases with
    | left j => simp only [fullBlue, Fin.addCases_right, Fin.addCases_left, Set.mem_Ioo];
                exact ⟨(D.blue j).property.1, by linarith [(D.blue j).property.2, Real.pi_pos]⟩
    | right j => simp only [fullBlue, Fin.addCases_right, Set.mem_Ioo];
                 constructor <;> linarith [(D.blue j).property.1, (D.blue j).property.2, Real.pi_pos]

/-- The full red array is an exact complex factorization of the actual spectral polynomial. -/
theorem fullRed_factor : T.f.map Complex.ofRealHom =
    ∏ j, (X - C (Blocks.circleRoot (D.fullRed j))) := by
  rw [HGM.Triple.f, D.p_factor, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
  simp_rw [Blocks.rootQuadratic_map_complex]
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [fullRed, Fin.addCases_left, Fin.addCases_right, Blocks.circleRoot_zero,
    Blocks.circleRoot_reflected, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    C_1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrev : (∏ i : Fin r, (X - C (Blocks.circleRoot (-(D.red i.rev : ℝ)))) : ℂ[X]) =
      ∏ i : Fin r, (X - C (Blocks.circleRoot (-(D.red i : ℝ)))) :=
    Equiv.prod_comp Fin.revPerm (fun i => (X - C (Blocks.circleRoot (-(D.red i : ℝ))) : ℂ[X]))
  rw [hrev, Finset.prod_mul_distrib]

theorem fullBlue_factor : T.g.map Complex.ofRealHom =
    ∏ j, (X - C (Blocks.circleRoot (D.fullBlue j))) := by
  rw [HGM.Triple.g, D.q_factor, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
  simp_rw [Blocks.rootQuadratic_map_complex]
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [fullBlue, Fin.addCases_left, Fin.addCases_right, Blocks.circleRoot_pi,
    Blocks.circleRoot_reflected, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    C_neg, C_1, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_mul_distrib]

end HalfAngles

/-- Every actual unit-circle core polynomial has a sorted complete list of interior
angles, with repeated factors retained. -/
private theorem exists_sorted_factors (p : HGM.CorePoly)
    (hp : UnitCircle.UnitCircleRoots p.poly) :
    ∃ n : ℕ, ∃ a : Fin n → FunctionGroup.Angle,
      Monotone (fun i => (a i : ℝ)) ∧ p.poly = ∏ i, Blocks.rootQuadratic (a i) := by
  classical
  obtain ⟨n, hn⟩ := UnitCircle.CorePoly.exists_angles p hp
  let l : List FunctionGroup.Angle := n.toMultiset.sort
  have hl : (l : Multiset FunctionGroup.Angle) = n.toMultiset := Multiset.sort_eq _ _
  have hsort : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hprod : p.poly = (l.map (fun θ : FunctionGroup.Angle => Blocks.rootQuadratic (θ : ℝ))).prod := by
    rw [hn]
    change FunctionGroup.defectProduct n =
      ((l : Multiset FunctionGroup.Angle).map (fun θ : FunctionGroup.Angle => Blocks.rootQuadratic (θ : ℝ))).prod
    rw [hl]
    calc
      _ = FunctionGroup.defectProduct n.toMultiset.toFinsupp := by simp
      _ = _ := UnitCircle.defectProduct_toFinsupp _
  refine ⟨l.length, l.get, fun i j hij => hsort.rel_get_of_le hij, ?_⟩
  rw [← Fin.prod_ofFn]
  have hlist : List.ofFn (fun i => Blocks.rootQuadratic (l.get i : ℝ)) =
      l.map (fun θ : FunctionGroup.Angle => Blocks.rootQuadratic (θ : ℝ)) := by
    simpa only [List.map_ofFn] using congrArg
      (List.map (fun θ : FunctionGroup.Angle => Blocks.rootQuadratic (θ : ℝ))) (List.ofFn_get l)
  rw [hlist]
  exact hprod

/-- Actual unit-circle roots and coprimality supply all half-angle data; the
factor lists used in the converse are therefore consequences of the model. -/
theorem exists_halfAngles (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    ∃ r m : ℕ, Nonempty (HalfAngles T r m) := by
  classical
  obtain ⟨r, a, ha, hpa⟩ := exists_sorted_factors T.p hp
  obtain ⟨m, b, hb, hqb⟩ := exists_sorted_factors T.q hq
  refine ⟨r, m, ⟨⟨a, b, ha, hb, ?_, hpa, hqb⟩⟩⟩
  intro i j hij
  have hab : a i = b j := Subtype.ext hij
  have hdivp : FunctionGroup.defectFactor (a i) ∣ T.p.poly := by
    rw [hpa]
    exact Finset.dvd_prod_of_mem (fun k => Blocks.rootQuadratic (a k)) (Finset.mem_univ i)
  have hdivq : FunctionGroup.defectFactor (a i) ∣ T.q.poly := by
    rw [hqb, hab]
    exact Finset.dvd_prod_of_mem (fun k => Blocks.rootQuadratic (b k)) (Finset.mem_univ j)
  exact (FunctionGroup.defectFactor_irreducible (a i)).not_isUnit
    (T.coprime.isUnit_of_dvd' hdivp hdivq)

/-- A complete root-angle description of the actual spectral pair, with
multiplicity and the first list in circular order. -/
structure RootAngles (T : HGM.Triple) where
  red : Fin T.d → ℝ
  blue : Fin T.d → ℝ
  red_mem : ∀ i, red i ∈ Set.Ico 0 (2 * Real.pi)
  blue_mem : ∀ i, blue i ∈ Set.Ico 0 (2 * Real.pi)
  red_mono : Monotone red
  f_factor : T.f.map Complex.ofRealHom = ∏ i, (X - C (Blocks.circleRoot (red i)))
  g_factor : T.g.map Complex.ofRealHom = ∏ i, (X - C (Blocks.circleRoot (blue i)))

namespace RootAngles

variable {T : HGM.Triple} (R : RootAngles T)

/-- The literal Beukers--Heckman root-angle sum, with the first index shifted
to the manuscript's one-based convention. -/
def signedSum : ℤ := ∑ j, Blocks.rootSign (j.val + 1) (Blocks.countBelow R.blue (R.red j))

end RootAngles

namespace HalfAngles

variable {T : HGM.Triple} {r m : ℕ} (D : HalfAngles T r m)

/-- The canonical full-circle arrays are indexed by the actual dimension. -/
def rootAngles : RootAngles T where
  red := fun i => D.fullRed (Fin.cast (by have := D.dimension_red; omega) i)
  blue := fun i => D.fullBlue (Fin.cast (by have := D.dimension_blue; omega) i)
  red_mem := fun i => D.fullRed_mem _
  blue_mem := fun i => ⟨(D.fullBlue_mem _).1.le, (D.fullBlue_mem _).2⟩
  red_mono := fun i j hij => D.fullRed_monotone hij
  f_factor := by
    rw [D.fullRed_factor]
    exact (Fin.prod_congr' (fun j => X - C (Blocks.circleRoot (D.fullRed j)))
      (by have := D.dimension_red; omega)).symm
  g_factor := by
    rw [D.fullBlue_factor]
    exact (Fin.prod_congr' (fun j => X - C (Blocks.circleRoot (D.fullBlue j)))
      (by have := D.dimension_blue; omega)).symm

end HalfAngles
/-- Reindexing the blue root list by a dimension equality preserves counts. -/
private theorem countBelow_cast {a b : ℕ} (h : a = b) (g : Fin b → ℝ) (t : ℝ) :
    Blocks.countBelow (fun i : Fin a => g (Fin.cast h i)) t = Blocks.countBelow g t := by
  subst h
  rfl

namespace HalfAngles

variable {T : HGM.Triple} {r m : ℕ} (D : HalfAngles T r m)

theorem rootAngles_signedSum : D.rootAngles.signedSum = D.fullSignedSum := by
  unfold RootAngles.signedSum rootAngles
  simp_rw [countBelow_cast]
  let hdim : T.d = T.kappa1 + (r + r) := by have := D.dimension_red; omega
  change (∑ j : Fin T.d, Blocks.rootSign (j.val + 1)
      (Blocks.countBelow D.fullBlue (D.fullRed (Fin.cast hdim j)))) = _
  exact Fin.sum_congr' (fun j => Blocks.rootSign (j.val + 1)
    (Blocks.countBelow D.fullBlue (D.fullRed j))) hdim

end HalfAngles

/-- The complex roots of a complete linear-factor product retain all
multiplicities. -/
private theorem roots_linear_product {n : ℕ} (z : Fin n → ℂ) :
    (∏ i, (X - C (z i))).roots = (List.ofFn z : Multiset ℂ) := by
  simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn] using
    Polynomial.roots_multiset_prod_X_sub_C (List.ofFn z : Multiset ℂ)

/-- Two normalized complete circle-angle factorizations have the same angle
multiset. Injectivity is used on the full-turn interval, so repeated roots
are retained rather than discarded. -/
private theorem angle_multiset_eq {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ)
    (hu : ∀ i, u i ∈ Set.Ico 0 (2 * Real.pi))
    (hv : ∀ i, v i ∈ Set.Ico 0 (2 * Real.pi))
    (hprod : (∏ i : Fin a, (X - C (Blocks.circleRoot (u i)) : ℂ[X])) =
      (∏ j : Fin b, (X - C (Blocks.circleRoot (v j)) : ℂ[X]))) :
    (List.ofFn u : Multiset ℝ) = (List.ofFn v : Multiset ℝ) := by
  let A := {θ : ℝ // θ ∈ Set.Ico 0 (2 * Real.pi)}
  let U : Fin a → A := fun i => ⟨u i, hu i⟩
  let V : Fin b → A := fun i => ⟨v i, hv i⟩
  let f : A → ℂ := fun θ => Blocks.circleRoot θ
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact Blocks.circleRoot_injective_on x.property y.property hxy
  have hroots := congrArg Polynomial.roots hprod
  rw [roots_linear_product, roots_linear_product] at hroots
  have hm : (List.ofFn U : Multiset A).map f = (List.ofFn V : Multiset A).map f := by
    simpa only [Multiset.map_coe, List.map_ofFn] using hroots
  have heq := Multiset.map_injective hf hm
  have hval := congrArg (Multiset.map (fun θ : A => (θ : ℝ))) heq
  simpa only [Multiset.map_coe, List.map_ofFn] using hval

/-- A cumulative root count depends on the full multiset, not its ordering. -/
private theorem countBelow_eq_of_multiset_eq {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ)
    (h : (List.ofFn u : Multiset ℝ) = (List.ofFn v : Multiset ℝ)) (t : ℝ) :
    Blocks.countBelow u t = Blocks.countBelow v t := by
  have hs := congrArg (fun s : Multiset ℝ => (s.map (fun x => if x < t then (1 : ℕ) else 0)).sum) h
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn] at hs
  simpa only [HalfAngles.count_eq_sum] using hs

namespace RootAngles

variable {T : HGM.Triple} (R S : RootAngles T)

include R

/-- Polynomial coprimality implies actual cross-color root separation. -/
theorem disjoint : ∀ i j, R.red i ≠ R.blue j := by
  intro i j hsame
  have hf : eval (Blocks.circleRoot (R.red i)) (T.f.map Complex.ofRealHom) = 0 := by
    rw [R.f_factor, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hg : eval (Blocks.circleRoot (R.red i)) (T.g.map Complex.ofRealHom) = 0 := by
    rw [R.g_factor, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hsame])
  rcases T.f_g_coprime.map (Polynomial.mapRingHom Complex.ofRealHom) with ⟨p, q, hpq⟩
  have hh := congrArg (eval (Blocks.circleRoot (R.red i))) hpq
  simp only [eval_add, eval_mul, Polynomial.coe_mapRingHom, hf, hg, mul_zero,
    add_zero, eval_one] at hh
  exact zero_ne_one hh

/-- The sorted first list is uniquely determined by the actual polynomial. -/
theorem red_eq : R.red = S.red := by
  have hm := angle_multiset_eq R.red S.red R.red_mem S.red_mem
    (R.f_factor.symm.trans S.f_factor)
  have hp := Multiset.coe_eq_coe.mp hm
  have heq := List.Perm.eq_of_sortedLE
    (List.sortedLE_ofFn_iff.mpr R.red_mono) (List.sortedLE_ofFn_iff.mpr S.red_mono) hp
  exact List.ofFn_injective heq

/-- Reordering the second spectrum does not alter any cumulative root count. -/
theorem countBelow_eq (t : ℝ) : Blocks.countBelow R.blue t = Blocks.countBelow S.blue t := by
  exact countBelow_eq_of_multiset_eq R.blue S.blue
    (angle_multiset_eq R.blue S.blue R.blue_mem S.blue_mem
      (R.g_factor.symm.trans S.g_factor)) t

/-- The exact signed sum is independent of the chosen complete factor lists. -/
theorem signedSum_eq : R.signedSum = S.signedSum := by
  unfold signedSum
  rw [R.red_eq S]
  apply Finset.sum_congr rfl
  intro j _
  rw [R.countBelow_eq S]

/-- Complete circle-root factorizations imply the original root condition
for the first defect. -/
theorem p_unitCircleRoots : UnitCircle.UnitCircleRoots T.p.poly := by
  intro z hz
  have hpz : (T.p.poly.map Complex.ofRealHom).eval z = 0 := by
    simpa [Polynomial.eval_map, Polynomial.aeval_def] using hz
  have hfz : (T.f.map Complex.ofRealHom).eval z = 0 := by
    rw [HGM.Triple.f, Polynomial.map_mul, eval_mul, hpz, mul_zero]
  rw [R.f_factor, eval_prod] at hfz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hfz
  simp only [eval_sub, eval_X, eval_C] at hi
  rw [sub_eq_zero.mp hi]
  exact Blocks.norm_circleRoot _

/-- Complete circle-root factorizations imply the original root condition
for the second defect. -/
theorem q_unitCircleRoots : UnitCircle.UnitCircleRoots T.q.poly := by
  intro z hz
  have hqz : (T.q.poly.map Complex.ofRealHom).eval z = 0 := by
    simpa [Polynomial.eval_map, Polynomial.aeval_def] using hz
  have hgz : (T.g.map Complex.ofRealHom).eval z = 0 := by
    rw [HGM.Triple.g, Polynomial.map_mul, eval_mul, hqz, mul_zero]
  rw [R.g_factor, eval_prod] at hgz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hgz
  simp only [eval_sub, eval_X, eval_C] at hi
  rw [sub_eq_zero.mp hi]
  exact Blocks.norm_circleRoot _

/-- The full paper-internal root-list converse. No invariant-form signature or
block conclusion occurs among the premises: the hypotheses concern actual
polynomial roots and their exact signed count. -/
theorem exists_eq_block (hodd : Odd T.d) (hd : 3 ≤ T.d) (hadm : T.Admissible)
    (hsum : |R.signedSum| = (T.d : ℤ) - 2) :
    ∃ s : ℕ, ∃ B : Blocks.AngleBlock s, T = B.toTriple := by
  obtain ⟨r, m, ⟨D⟩⟩ := exists_halfAngles T R.p_unitCircleRoots R.q_unitCircleRoots
  apply D.exists_eq_block_of_fullSum hodd hd hadm
  rwa [← D.rootAngles_signedSum, ← R.signedSum_eq D.rootAngles]

end RootAngles

namespace Block

/-- Every actual block has a complete root-angle list with the exact signed
sum required in the converse, including both possible triple endpoints. -/
def rootAngles {s : ℕ} (B : Blocks.AngleBlock s) : RootAngles B.toTriple where
  red := B.sortedRedAngle
  blue := B.blueListAngle
  red_mem := fun i => ⟨B.redAngle_nonneg _, B.redAngle_lt_two_pi _⟩
  blue_mem := fun i => ⟨(B.blueAngle_pos _).le, B.blueAngle_lt_two_pi _⟩
  red_mono := B.sortedRedAngle_monotone
  f_factor := by rw [B.toTriple_f]; exact B.f_map_complex_sorted
  g_factor := by rw [B.toTriple_g]; exact B.g_map_complex_list

theorem signedSum {s : ℕ} (B : Blocks.AngleBlock s) :
    |(rootAngles B).signedSum| = (B.toTriple.d : ℤ) - 2 := by
  simpa only [RootAngles.signedSum, rootAngles, Blocks.AngleBlock.toTriple_dim,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using B.abs_sum_rootSigns_finite

end Block

namespace RootAngles

variable {T : HGM.Triple} (R : RootAngles T)

/-- The exact root-angle classification underlying `prop:blocks-lorentzian`.
The analytic passage from invariant-form inertia to the signed-root sum is
kept separate from this polynomial and order-theoretic equivalence. -/
theorem isHyperbolicBlock_iff (hodd : Odd T.d) (hd : 3 ≤ T.d) (hadm : T.Admissible) :
    Blocks.IsHyperbolicBlock T ↔ |R.signedSum| = (T.d : ℤ) - 2 := by
  constructor
  · intro hblock
    obtain ⟨s, B, _, hf, hg⟩ := hblock
    have heq : T = B.toTriple := HGM.Triple.ext_of_f_g
      (by rw [B.toTriple_f]; exact hf) (by rw [B.toTriple_g]; exact hg)
    subst T
    rw [R.signedSum_eq (Block.rootAngles B)]
    exact Block.signedSum B
  · intro hsum
    obtain ⟨s, B, rfl⟩ := R.exists_eq_block hodd hd hadm hsum
    exact B.toTriple_isHyperbolicBlock

end RootAngles
end HGM.BlockConverse

