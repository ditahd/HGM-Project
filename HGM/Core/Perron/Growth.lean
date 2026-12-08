import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A scalar growth argument for the Perron threshold proof. A nonnegative
subexponential sequence with divergent partial sums has a subsequence on which
the boundary term is negligible relative to the partial sum. -/

noncomputable section

namespace HGM.PerronGrowth

open Finset Filter Topology

/-- Partial sums with the same endpoint convention as a finite orbit sum. -/
def partialSum (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, a n

@[simp] theorem partialSum_zero (a : ℕ → ℝ) : partialSum a 0 = 0 := by simp [partialSum]

@[simp] theorem partialSum_succ (a : ℕ → ℝ) (N : ℕ) :
    partialSum a (N + 1) = partialSum a N + a N := sum_range_succ a N

lemma partialSum_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    0 ≤ partialSum a N := sum_nonneg (fun n _ => ha n)

/-- An exponential majorant for the terms gives a uniform bound for normalized
partial sums. -/
lemma normalized_partialSum_le {a : ℕ → ℝ} {r C : ℝ} (hr : 1 < r) (hC : 0 ≤ C)
    (ha : ∀ n, a n ≤ C * r ^ n) (N : ℕ) :
    partialSum a N / r ^ N ≤ C / (r - 1) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hm : 0 < r - 1 := sub_pos.mpr hr
  have hs : partialSum a N ≤ C * ∑ n ∈ range N, r ^ n := by
    rw [mul_sum]
    exact sum_le_sum (fun n _ => ha n)
  apply (div_le_div_iff₀ (pow_pos hr0 N) hm).mpr
  calc
    partialSum a N * (r - 1) ≤ (C * ∑ n ∈ range N, r ^ n) * (r - 1) :=
      mul_le_mul_of_nonneg_right hs hm.le
    _ = C * (r ^ N - 1) := by rw [mul_assoc, geom_sum_mul]
    _ ≤ C * r ^ N := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC

/-- If the relative boundary term were eventually bounded away from zero,
partial sums would grow at a geometric rate greater than one, contradicting
subexponential growth. -/
theorem exists_small_ratio (a : ℕ → ℝ)
    (hdiv : Tendsto (partialSum a) atTop atTop)
    (hsub : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧ ∀ n, a n ≤ C * r ^ n)
    (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ N ≥ K, (a N + a 0) / partialSum a N < ε := by
  by_contra hnot
  have hbad (N : ℕ) (hN : K ≤ N) : ε ≤ (a N + a 0) / partialSum a N :=
    le_of_not_gt (fun hh => hnot ⟨N, hN, hh⟩)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hdiv.eventually (eventually_ge_atTop (max 1 (2 * a 0 / ε))))
  let M := max K N₀
  have hlarge (N : ℕ) (hN : M ≤ N) :
      1 ≤ partialSum a N ∧ 2 * a 0 ≤ partialSum a N * ε := by
    have hh := hN₀ N (le_trans (le_max_right K N₀) hN)
    constructor
    · exact le_trans (le_max_left _ _) hh
    · exact (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hh)
  have hstep (N : ℕ) (hN : M ≤ N) :
      (1 + ε / 2) * partialSum a N ≤ partialSum a (N + 1) := by
    obtain ⟨hpos, hbound⟩ := hlarge N hN
    have hquot := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hpos)).mp
      (hbad N (le_trans (le_max_left K N₀) hN))
    rw [partialSum_succ]
    nlinarith
  let r : ℝ := 1 + ε / 4
  let c : ℝ := 1 + ε / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hcr : 1 < c / r := (one_lt_div hr0).mpr (by dsimp [c, r]; linarith)
  obtain ⟨C, hC, hCa⟩ := hsub r hr
  let v : ℕ → ℝ := fun k => partialSum a (M + k) / r ^ (M + k)
  have hv0 : 0 < v 0 := by
    dsimp [v]
    exact div_pos (lt_of_lt_of_le zero_lt_one (hlarge M le_rfl).1) (pow_pos hr0 _)
  have hvstep (k : ℕ) : c / r * v k ≤ v (k + 1) := by
    dsimp [v]
    rw [show M + (k + 1) = (M + k) + 1 by omega]
    calc
      c / r * (partialSum a (M + k) / r ^ (M + k)) =
          (c * partialSum a (M + k)) / r ^ ((M + k) + 1) := by
        rw [pow_succ]
        field_simp
      _ ≤ partialSum a ((M + k) + 1) / r ^ ((M + k) + 1) :=
        div_le_div_of_nonneg_right (hstep (M + k) (Nat.le_add_right M k))
          (pow_nonneg hr0.le _)
  have hvtop : Tendsto v atTop atTop := tendsto_atTop_of_geom_le hv0 hcr hvstep
  obtain ⟨k, hk⟩ := (hvtop.eventually (eventually_ge_atTop (C / (r - 1) + 1))).exists
  have hk' : v k ≤ C / (r - 1) := normalized_partialSum_le hr hC.le hCa (M + k)
  linarith

/-- A strictly increasing positive sequence of truncation endpoints for which
the boundary term divided by the orbit sum tends to zero. -/
theorem exists_strictMono_ratio_tendsto_zero (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hdiv : Tendsto (partialSum a) atTop atTop)
    (hsub : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧ ∀ n, a n ≤ C * r ^ n) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 0 < N j) ∧
      Tendsto (fun j => (a (N j) + a 0) / partialSum a (N j)) atTop (𝓝 0) := by
  have hex (j : ℕ) : ∃ N ≥ j + 1, (a N + a 0) / partialSum a N < 1 / ((j : ℝ) + 1) :=
    exists_small_ratio a hdiv hsub _ (one_div_pos.mpr (by positivity)) (j + 1)
  let u : ℕ → ℕ := fun j => Classical.choose (hex j)
  have hu (j : ℕ) : j + 1 ≤ u j ∧
      (a (u j) + a 0) / partialSum a (u j) < 1 / ((j : ℝ) + 1) :=
    Classical.choose_spec (hex j)
  have hlim : Tendsto (fun j => (a (u j) + a 0) / partialSum a (u j)) atTop (𝓝 0) := by
    apply squeeze_zero ?_ (fun j => (hu j).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    exact div_nonneg (add_nonneg (ha _) (ha 0)) (partialSum_nonneg ha _)
  obtain ⟨φ, hφ, huφ⟩ := strictMono_subseq_of_id_le (fun j => le_trans (Nat.le_succ j) (hu j).1)
  refine ⟨u ∘ φ, huφ, ?_, hlim.comp hφ.tendsto_atTop⟩
  intro j
  exact lt_of_lt_of_le (Nat.succ_pos _) (hu (φ j)).1

end HGM.PerronGrowth
