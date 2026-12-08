import HGM.Core.Blocks.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin

/-! # Root counts in a hyperbolic block

The complete blue angle multiset has a distinguished angle `π`, one copy of
each `bᵢ`, and one reflected copy `2π-bᵢ`. Thus an endpoint `bₛ=π` is correctly
counted three times. The results here use actual alternating real angle data.
-/

noncomputable section
open scoped BigOperators

namespace HGM.Blocks.AngleBlock

variable {s : ℕ} (B : HGM.Blocks.AngleBlock s)

/-- An index for all `2s+1` blue roots, with multiplicity. -/
abbrev RootIndex (s : ℕ) := Option (Fin s × Bool)

@[simp] theorem card_rootIndex : Fintype.card (RootIndex s) = 2 * s + 1 := by
  simp [RootIndex]
  omega

/-- Blue angles, including the central endpoint and reflected angles. -/
def blueAngle : RootIndex s → ℝ
  | none => Real.pi
  | some (i, false) => B.b i
  | some (i, true) => 2 * Real.pi - B.b i

/-- Cumulative blue-root count, including multiplicity. -/
def blueBelow (t : ℝ) : ℕ := ∑ k : RootIndex s, if B.blueAngle k < t then 1 else 0

theorem b_lt_a_iff (i j : Fin s) : B.b j < B.a i ↔ j < i := by
  constructor
  · intro h
    by_contra hij
    have hle : i ≤ j := le_of_not_gt hij
    have hbj : B.b i ≤ B.b j := B.b_strictMono.monotone hle
    linarith [B.a_lt_b i]
  · intro h
    exact B.alternating j i h

theorem a_lt_b_iff (i j : Fin s) : B.a i < B.b j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hij
    have := B.alternating j i (lt_of_not_ge hij)
    linarith
  · intro h
    exact (B.a_lt_b i).trans_le (B.b_strictMono.monotone h)

private theorem sum_lt_index (i : Fin s) :
    (∑ j : Fin s, if j < i then (1 : ℕ) else 0) = i.val := by
  simp [Finset.sum_boole, Finset.filter_gt_eq_Iio, Fin.card_Iio]

private theorem sum_le_index (i : Fin s) :
    (∑ j : Fin s, if i ≤ j then (1 : ℕ) else 0) = s - i.val := by
  simp [Finset.sum_boole, Finset.filter_le_eq_Ici, Fin.card_Ici]

/-- Exactly the `i` earlier blue angles precede `aᵢ`. -/
theorem blueBelow_a (i : Fin s) : B.blueBelow (B.a i) = i.val := by
  have hpi : ¬Real.pi < B.a i := not_lt.mpr (B.a_lt_pi i).le
  have hreflect : ∀ j, ¬2 * Real.pi - B.b j < B.a i := by
    intro j
    have := B.b_le_pi j
    have := B.a_lt_pi i
    linarith
  simp only [blueBelow, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    blueAngle, if_neg hpi, if_neg (hreflect _), zero_add, B.b_lt_a_iff]
  exact sum_lt_index i

/-- The reflected red angle lies above all upper-half blue angles and the
central `π`, as well as precisely the later reflected blue angles. -/
theorem blueBelow_reflected_a (i : Fin s) :
    B.blueBelow (2 * Real.pi - B.a i) = 2 * s + 1 - i.val := by
  have hpi : Real.pi < 2 * Real.pi - B.a i := by linarith [B.a_lt_pi i]
  have hb : ∀ j, B.b j < 2 * Real.pi - B.a i := by
    intro j
    linarith [B.b_le_pi j]
  have hreflect : ∀ j, (2 * Real.pi - B.b j < 2 * Real.pi - B.a i) ↔ i ≤ j := by
    intro j
    rw [← B.a_lt_b_iff i j]
    constructor <;> intro h <;> linarith
  simp only [blueBelow, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    blueAngle, if_pos hpi, if_pos (hb _), hreflect]
  rw [Finset.sum_add_distrib]
  simp only [sum_le_index, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  omega

/-- No blue root angle is zero or negative. -/
theorem blueAngle_pos (k : RootIndex s) : 0 < B.blueAngle k := by
  cases k with
  | none => exact Real.pi_pos
  | some p =>
    rcases p with ⟨i, b⟩
    cases b
    · exact B.b_pos i
    · change 0 < 2 * Real.pi - B.b i
      linarith [B.b_le_pi i, Real.pi_pos]

@[simp] theorem blueBelow_zero : B.blueBelow 0 = 0 := by
  have hnot : ∀ k, ¬B.blueAngle k < 0 := fun k => not_lt.mpr (B.blueAngle_pos k).le
  simp [blueBelow, hnot]


/-- A zero first endpoint shifts all subsequent positive-angle red roots by one
place, because `0` then occurs three times instead of once. -/
def endpointShift : ℕ := if B.a B.first = 0 then 1 else 0

/-- The red root angles in `[0,2π)`, before sorting. The reflection of the
optional zero endpoint is again `0`. -/
def redAngle : RootIndex s → ℝ
  | none => 0
  | some (i, false) => B.a i
  | some (i, true) => if B.a i = 0 then 0 else 2 * Real.pi - B.a i

/-- The zero-based position of a red root in the sorted angle list. Repeated
zero endpoints are assigned the first three positions. -/
def redPositionNat : RootIndex s → ℕ
  | none => 0
  | some (i, false) => if B.a i = 0 then 1 else i.val + 1 + B.endpointShift
  | some (i, true) => if B.a i = 0 then 2 else 2 * s - i.val + B.endpointShift

theorem nonzero_a_index_pos (i : Fin s) (hf : B.a B.first = 0) (hi : B.a i ≠ 0) :
    0 < i.val := by
  by_contra h
  have hzero : i.val = 0 := by omega
  have heq : i = B.first := Fin.ext hzero
  apply hi
  simpa only [heq] using hf

theorem redPositionNat_lt (k : RootIndex s) : B.redPositionNat k < 2 * s + 1 := by
  have hs := B.nonempty
  cases k with
  | none => simp only [redPositionNat]; omega
  | some p =>
    rcases p with ⟨i, b⟩
    have hi := i.isLt
    cases b <;> simp only [redPositionNat]
    · split_ifs with hz
      · omega
      · unfold endpointShift
        split_ifs <;> omega
    · split_ifs with hz
      · omega
      · unfold endpointShift
        split_ifs with hf
        · have := B.nonzero_a_index_pos i hf hz
          omega
        · omega

/-- The actual position in the dimension-`2s+1` red root list. -/
def redPosition (k : RootIndex s) : Fin (2 * s + 1) :=
  ⟨B.redPositionNat k, B.redPositionNat_lt k⟩

@[simp] theorem redPosition_val (k : RootIndex s) :
    (B.redPosition k).val = B.redPositionNat k := rfl

/-- The positions enumerate the red roots, including repeated zero endpoints,
without duplication of positions. -/
theorem redPosition_injective : Function.Injective B.redPosition := by
  intro x y h
  have hv := congrArg Fin.val h
  change B.redPositionNat x = B.redPositionNat y at hv
  have hs := B.nonempty
  by_cases hf : B.a B.first = 0
  · have hziff : ∀ i, B.a i = 0 ↔ i.val = 0 := by
      intro i
      rw [B.a_eq_zero_iff]
      simp only [hf, and_true, Fin.ext_iff, first_val]
    rcases x with _ | ⟨i, bi⟩ <;> rcases y with _ | ⟨j, bj⟩
    · rfl
    · have hj := j.isLt
      cases bj <;> simp only [redPositionNat, endpointShift, hziff, first_val, ite_true] at hv
      all_goals split_ifs at hv
    · have hi := i.isLt
      cases bi <;> simp only [redPositionNat, endpointShift, hziff, first_val, ite_true] at hv
      all_goals split_ifs at hv
    · have hi := i.isLt
      have hj := j.isLt
      cases bi <;> cases bj
      all_goals simp only [redPositionNat, endpointShift, hziff, first_val, ite_true] at hv
      all_goals simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff,
        Bool.false_eq_true, Bool.true_eq_false, and_true, and_false]
      all_goals split_ifs at hv <;> omega
  · have hneq : ∀ i, B.a i ≠ 0 := fun i hi => hf ((B.a_eq_zero_iff i).mp hi).2
    rcases x with _ | ⟨i, bi⟩ <;> rcases y with _ | ⟨j, bj⟩
    · rfl
    · have hj := j.isLt
      cases bj <;> simp only [redPositionNat, endpointShift, if_neg hf, if_neg (hneq _)] at hv
      all_goals omega
    · have hi := i.isLt
      cases bi <;> simp only [redPositionNat, endpointShift, if_neg hf, if_neg (hneq _)] at hv
      all_goals omega
    · have hi := i.isLt
      have hj := j.isLt
      cases bi <;> cases bj
      all_goals simp only [redPositionNat, endpointShift, if_neg hf, if_neg (hneq _)] at hv
      all_goals simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff,
        Bool.false_eq_true, Bool.true_eq_false, and_true, and_false]
      all_goals omega

/-- A permutation from the unsorted root index to sorted-list positions. -/
def redOrderEquiv : RootIndex s ≃ Fin (2 * s + 1) :=
  Equiv.ofBijective B.redPosition
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨B.redPosition_injective, by simp [Nat.mul_comm]⟩)

/-- The BH root sign on the actual root list, with one-based rank in the
exponent and actual blue-root counts. -/
def spectralSign (k : RootIndex s) : ℤ :=
  HGM.Blocks.rootSign (B.redPositionNat k + 1) (B.blueBelow (B.redAngle k))


@[simp] theorem spectralSign_none : B.spectralSign none = -1 := by
  norm_num [spectralSign, redPositionNat, redAngle, HGM.Blocks.rootSign]

theorem spectralSign_a (i : Fin s) : B.spectralSign (some (i, false)) =
    if B.a i = 0 then 1 else if B.a B.first = 0 then -1 else 1 := by
  simp only [spectralSign, redPositionNat, redAngle, blueBelow_a]
  by_cases hz : B.a i = 0
  · have hi := B.a_eq_zero_only_first hz
    simp [hz, hi, HGM.Blocks.rootSign]
  · simp only [if_neg hz, endpointShift]
    unfold HGM.Blocks.rootSign
    split_ifs with hf
    · exact (show Odd (i.val + 1 + 1 + 1 + i.val) from ⟨i.val + 1, by omega⟩).neg_one_pow
    · exact (show Even (i.val + 1 + 0 + 1 + i.val) from ⟨i.val + 1, by omega⟩).neg_one_pow

theorem spectralSign_reflected_a (i : Fin s) : B.spectralSign (some (i, true)) =
    if B.a i = 0 then -1 else if B.a B.first = 0 then -1 else 1 := by
  by_cases hz : B.a i = 0
  · norm_num [spectralSign, redPositionNat, redAngle, hz, HGM.Blocks.rootSign]
  · simp only [spectralSign, redPositionNat, redAngle, if_neg hz, blueBelow_reflected_a,
      endpointShift]
    unfold HGM.Blocks.rootSign
    have hi := i.isLt
    have hs := B.nonempty
    split_ifs with hf
    · exact (show Odd (2 * s - i.val + 1 + 1 + (2 * s + 1 - i.val)) from
        ⟨2 * s - i.val + 1, by omega⟩).neg_one_pow
    · exact (show Even (2 * s - i.val + 0 + 1 + (2 * s + 1 - i.val)) from
        ⟨2 * s - i.val + 1, by omega⟩).neg_one_pow

/-- Exact signed-root sum of the alternating block pattern. -/
theorem sum_spectralSign :
    (∑ k : RootIndex s, B.spectralSign k) =
      if B.a B.first = 0 then 1 - 2 * (s : ℤ) else 2 * (s : ℤ) - 1 := by
  classical
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    spectralSign_none, spectralSign_a, spectralSign_reflected_a]
  by_cases hf : B.a B.first = 0
  · have hziff : ∀ i, B.a i = 0 ↔ i = B.first := by
      intro i
      rw [B.a_eq_zero_iff]
      simp only [hf, and_true]
    simp only [if_pos hf]
    simp_rw [hziff]
    have hsum := HGM.Blocks.sum_one_exception B.first (-1)
    simp only [neg_neg] at hsum
    simp only [ite_self, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [hsum]
    ring
  · have hneq : ∀ i, B.a i ≠ 0 := fun i hi => hf ((B.a_eq_zero_iff i).mp hi).2
    simp [hf, hneq]
    ring

/-- The absolute value of the actual block root-count sum is `d-2`. -/
theorem abs_sum_spectralSign :
    |∑ k : RootIndex s, B.spectralSign k| = (2 * (s : ℤ) + 1) - 2 := by
  rw [sum_spectralSign]
  have hs : (1 : ℤ) ≤ s := by exact_mod_cast B.nonempty
  split_ifs
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

/-- All normalized red angles lie in the required interval. -/
theorem redAngle_nonneg (k : RootIndex s) : 0 ≤ B.redAngle k := by
  cases k with
  | none => exact le_rfl
  | some p =>
    rcases p with ⟨i, b⟩
    cases b
    · exact B.a_nonneg i
    · simp only [redAngle]
      split_ifs
      · exact le_rfl
      · linarith [B.a_lt_pi i, Real.pi_pos]

theorem redAngle_lt_two_pi (k : RootIndex s) : B.redAngle k < 2 * Real.pi := by
  cases k with
  | none => change 0 < 2 * Real.pi; linarith [Real.pi_pos]
  | some p =>
    rcases p with ⟨i, b⟩
    cases b
    · change B.a i < 2 * Real.pi
      linarith [B.a_lt_pi i, Real.pi_pos]
    · simp only [redAngle]
      split_ifs with hz
      · linarith [Real.pi_pos]
      · have : 0 < B.a i := lt_of_le_of_ne (B.a_nonneg i) (Ne.symm hz)
        linarith

theorem blueAngle_lt_two_pi (k : RootIndex s) : B.blueAngle k < 2 * Real.pi := by
  cases k with
  | none => change Real.pi < 2 * Real.pi; linarith [Real.pi_pos]
  | some p =>
    rcases p with ⟨i, b⟩
    cases b
    · change B.b i < 2 * Real.pi
      linarith [B.b_le_pi i, Real.pi_pos]
    · change 2 * Real.pi - B.b i < 2 * Real.pi
      linarith [B.b_pos i]

/-- The positions used in `spectralSign` really sort the red angles. -/
theorem redPositionNat_lt_imp_angle_le (x y : RootIndex s)
    (hxy : B.redPositionNat x < B.redPositionNat y) : B.redAngle x ≤ B.redAngle y := by
  have hs := B.nonempty
  rcases x with _ | ⟨i, bi⟩
  · exact B.redAngle_nonneg y
  · rcases y with _ | ⟨j, bj⟩
    · simp only [redPositionNat] at hxy
      omega
    · have hi := i.isLt
      have hj := j.isLt
      cases bi <;> cases bj
      · change B.a i ≤ B.a j
        by_cases hzi : B.a i = 0
        · linarith [B.a_nonneg j]
        by_cases hzj : B.a j = 0
        · simp only [redPositionNat, if_neg hzi, if_pos hzj] at hxy
          omega
        · simp only [redPositionNat, if_neg hzi, if_neg hzj] at hxy
          exact B.a_strictMono.monotone (by omega)
      · change B.a i ≤ if B.a j = 0 then 0 else 2 * Real.pi - B.a j
        by_cases hzj : B.a j = 0
        · rw [if_pos hzj]
          by_cases hzi : B.a i = 0
          · linarith
          · have hf := ((B.a_eq_zero_iff j).mp hzj).2
            have := B.nonzero_a_index_pos i hf hzi
            simp only [redPositionNat, if_neg hzi, if_pos hzj, endpointShift,
              if_pos hf] at hxy
            omega
        · rw [if_neg hzj]
          linarith [B.a_lt_pi i, B.a_lt_pi j]
      · change (if B.a i = 0 then 0 else 2 * Real.pi - B.a i) ≤ B.a j
        by_cases hzi : B.a i = 0
        · simp only [if_pos hzi]
          exact B.a_nonneg j
        · rw [if_neg hzi]
          by_cases hzj : B.a j = 0
          · simp only [redPositionNat, if_neg hzi, if_pos hzj] at hxy
            omega
          · simp only [redPositionNat, if_neg hzi, if_neg hzj] at hxy
            omega
      · by_cases hzi : B.a i = 0
        · simpa only [redAngle, if_pos hzi] using B.redAngle_nonneg (some (j, true))
        · by_cases hzj : B.a j = 0
          · have hf := ((B.a_eq_zero_iff j).mp hzj).2
            have := B.nonzero_a_index_pos i hf hzi
            simp only [redPositionNat, if_neg hzi, if_pos hzj, endpointShift,
              if_pos hf] at hxy
            omega
          · have hji : j < i := by
              simp only [redPositionNat, if_neg hzi, if_neg hzj] at hxy
              change j.val < i.val
              omega
            have ha := B.a_strictMono hji
            simp only [redAngle, if_neg hzi, if_neg hzj]
            linarith

/-- The red root list in increasing order, including multiplicities. -/
def sortedRedAngle (j : Fin (2 * s + 1)) : ℝ := B.redAngle (B.redOrderEquiv.symm j)

theorem sortedRedAngle_monotone : Monotone B.sortedRedAngle := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | rfl
  · apply B.redPositionNat_lt_imp_angle_le
    have hi : B.redPosition (B.redOrderEquiv.symm i) = i := B.redOrderEquiv.apply_symm_apply i
    have hj : B.redPosition (B.redOrderEquiv.symm j) = j := B.redOrderEquiv.apply_symm_apply j
    change (B.redPosition (B.redOrderEquiv.symm i)).val <
      (B.redPosition (B.redOrderEquiv.symm j)).val
    rw [hi, hj]
    exact hij
  · exact le_rfl

/-- The sorted version of the exact block root-count formula. -/
theorem abs_sum_sorted_rootSigns :
    |∑ j : Fin (2 * s + 1),
      HGM.Blocks.rootSign (j.val + 1) (B.blueBelow (B.sortedRedAngle j))| =
        (2 * (s : ℤ) + 1) - 2 := by
  have hsum : (∑ j : Fin (2 * s + 1),
      HGM.Blocks.rootSign (j.val + 1) (B.blueBelow (B.sortedRedAngle j))) =
      ∑ k : RootIndex s, B.spectralSign k := by
    rw [← B.redOrderEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    simp [spectralSign, sortedRedAngle, redOrderEquiv]
  rw [hsum]
  exact B.abs_sum_spectralSign


/-- A dimension-indexed blue root list, including all multiplicities. Its
order does not affect any cumulative root count. -/
def blueListAngle (j : Fin (2 * s + 1)) : ℝ := B.blueAngle (B.redOrderEquiv.symm j)

/-- Reindexing the blue list recovers the manuscript's finite root count. -/
theorem countBelow_blueListAngle (t : ℝ) :
    HGM.Blocks.countBelow B.blueListAngle t = B.blueBelow t := by
  classical
  have hc : HGM.Blocks.countBelow B.blueListAngle t =
      ∑ j, if B.blueListAngle j < t then (1 : ℕ) else 0 := by
    simp [HGM.Blocks.countBelow]
  rw [hc, ← B.redOrderEquiv.sum_comp]
  simp [blueListAngle, blueBelow]

/-- The block signed-root sum in exactly the finite-list count notation of
`lem:signature`. The red list is monotone and all angles lie in `[0,2π)`. -/
theorem abs_sum_rootSigns_finite :
    |∑ j : Fin (2 * s + 1), HGM.Blocks.rootSign (j.val + 1)
      (HGM.Blocks.countBelow B.blueListAngle (B.sortedRedAngle j))| =
        (2 * (s : ℤ) + 1) - 2 := by
  simp_rw [B.countBelow_blueListAngle]
  exact B.abs_sum_sorted_rootSigns

end HGM.Blocks.AngleBlock
