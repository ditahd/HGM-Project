import HGM.Core.Perron.Basic
import HGM.Core.Perron.Growth
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Abel

/-! Cesàro sums in the nonnegative dual cone. The analytic growth and
spectral hypotheses are supplied by the independent Perron modules. -/

namespace HGM.Perron

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The endpoint identity for sums of a forward linear orbit. -/
theorem orbit_sum_residual (A : E →L[ℝ] E) (x : E) (n : ℕ) :
    A (∑ i ∈ Finset.range n, (A ^ i) x) - (∑ i ∈ Finset.range n, (A ^ i) x) =
      (A ^ n) x - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, map_add, pow_succ', ContinuousLinearMap.mul_apply]
    have heq : A (∑ i ∈ Finset.range n, (A ^ i) x) -
        (∑ i ∈ Finset.range n, (A ^ i) x) + (A ((A ^ n) x) - (A ^ n) x) =
        A ((A ^ n) x) - x := by rw [ih]; abel
    convert heq using 1
    abel

/-- The first summand bounds a nonnegative scalar orbit norm sum from below. -/
theorem orbit_norm_sum_pos (A : E →L[ℝ] E) {x : E} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n) : 0 < ∑ i ∈ Finset.range n, ‖(A ^ i) x‖ := by
  have h := Finset.single_le_sum (f := fun i => ‖(A ^ i) x‖)
    (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)
  exact (by simpa using (norm_pos_iff.mpr hx) : 0 < ‖(A ^ 0) x‖).trans_le h

/-- A scalar endpoint-to-sum estimate yields a nonnegative invariant
observation. The crucial no-cancellation constant is derived from an interior
primal vector, rather than imposed as an extra cone hypothesis. -/
theorem exists_invariant_observation_of_orbit_ratio [FiniteDimensional ℝ E]
    (K : Set E) {e : E} (he : e ∈ interior K) (T : E →L[ℝ] E)
    (hT : ∀ x ∈ K, T x ∈ K) (l₀ : StrongDual ℝ E)
    (hl₀ : l₀ ∈ nonnegativeDual K) (hl₀0 : l₀ ≠ 0)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (hratio : Tendsto (fun j =>
      (‖(pullback T ^ N j) l₀‖ + ‖l₀‖) /
        (∑ i ∈ Finset.range (N j), ‖(pullback T ^ i) l₀‖)) atTop (𝓝 0)) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ (∀ x ∈ K, 0 ≤ l x) ∧ l.comp T = l := by
  let A := pullback T
  let s : ℕ → StrongDual ℝ E := fun n => ∑ i ∈ Finset.range n, (A ^ i) l₀
  let b : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, ‖(A ^ i) l₀‖
  have hA : ∀ l ∈ nonnegativeDual K, A l ∈ nonnegativeDual K :=
    fun l hl => comp_mem_nonnegativeDual K T hT hl
  have hpow : ∀ n, (A ^ n) l₀ ∈ nonnegativeDual K :=
    fun n => pow_mem_cone (nonnegativeDual K) A hA hl₀ n
  have hs : ∀ n, s n ∈ nonnegativeDual K :=
    fun n => (nonnegativeDual K).sum_mem fun i _ => hpow i
  obtain ⟨C, hC, hbound⟩ := sum_norm_le_norm_sum K he
  have hbC : ∀ n, b n ≤ C * ‖s n‖ :=
    fun n => hbound (Finset.range n) (fun i => (A ^ i) l₀) (fun i _ => hpow i)
  have hbpos : ∀ j, 0 < b (N j) :=
    fun j => orbit_norm_sum_pos A hl₀0 (hN j)
  have hspos : ∀ j, 0 < ‖s (N j)‖ := by
    intro j
    have hc := hbC (N j)
    have hp := hbpos j
    nlinarith
  have hs0 : ∀ j, s (N j) ≠ 0 := fun j => norm_pos_iff.mp (hspos j)
  have hnormres : ∀ n, ‖A (s n) - s n‖ ≤ ‖(A ^ n) l₀‖ + ‖l₀‖ := by
    intro n
    dsimp [s]
    rw [orbit_sum_residual]
    exact norm_sub_le _ _
  have hres : Tendsto (fun j => ‖A (s (N j)) - s (N j)‖ / ‖s (N j)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun j => div_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j => ?_) (by simpa only [mul_zero] using hratio.const_mul C)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (hspos j) (hbpos j)).2
    have ht : 0 ≤ ‖(A ^ N j) l₀‖ + ‖l₀‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ‖A (s (N j)) - s (N j)‖ * b (N j) ≤
          (‖(A ^ N j) l₀‖ + ‖l₀‖) * b (N j) :=
        mul_le_mul_of_nonneg_right (hnormres _) (hbpos j).le
      _ ≤ (‖(A ^ N j) l₀‖ + ‖l₀‖) * (C * ‖s (N j)‖) :=
        mul_le_mul_of_nonneg_left (hbC _) ht
      _ = C * (‖(A ^ N j) l₀‖ + ‖l₀‖) * ‖s (N j)‖ := by
        simp only [mul_assoc, mul_left_comm]
  obtain ⟨l, hl, hl0, hfix⟩ := exists_fixed_of_relative_approximation
    (nonnegativeDual K) (nonnegativeDual_closed K) A (fun j => s (N j))
      (fun j => hs _) hs0 hres
  exact ⟨l, hl0, hl, hfix⟩

/-- A nondecaying orbit has divergent sums of its nonnegative norms. -/
theorem orbit_norm_sum_tendsto_atTop (A : E →L[ℝ] E) (x : E)
    (hnd : ¬ Tendsto (fun n : ℕ => (A ^ n) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ‖(A ^ i) x‖) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => norm_nonneg ((A ^ n) x))).mp
  intro hs
  exact hnd (tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero)

/-- Operator power bounds imply the corresponding scalar orbit power bounds. -/
theorem orbit_subexponential_of_operator_subexponential (A : E →L[ℝ] E)
    {x : E} (hx : x ≠ 0)
    (hsub : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n) :
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(A ^ n) x‖ ≤ C * r ^ n := by
  intro r hr
  obtain ⟨C, hC, hbound⟩ := hsub r hr
  refine ⟨C * ‖x‖, mul_pos hC (norm_pos_iff.mpr hx), ?_⟩
  intro n
  calc
    ‖(A ^ n) x‖ ≤ ‖A ^ n‖ * ‖x‖ := (A ^ n).le_opNorm x
    _ ≤ (C * r ^ n) * ‖x‖ := mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg x)
    _ = (C * ‖x‖) * r ^ n := by simp only [mul_assoc, mul_comm, mul_left_comm]

/-- The full Cesàro construction: a positive nondecaying dual orbit and
subexponential operator growth produce a nonzero nonnegative invariant
observation. The spectral modules supply the two dynamical premises. -/
theorem exists_invariant_observation_of_subexponential_orbit
    [FiniteDimensional ℝ E] (K : Set E) {e : E} (he : e ∈ interior K)
    (T : E →L[ℝ] E) (hT : ∀ x ∈ K, T x ∈ K) (l₀ : StrongDual ℝ E)
    (hl₀ : l₀ ∈ nonnegativeDual K)
    (hnd : ¬ Tendsto (fun n : ℕ => (pullback T ^ n) l₀) atTop (𝓝 0))
    (hsub : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖pullback T ^ n‖ ≤ C * r ^ n) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ (∀ x ∈ K, 0 ≤ l x) ∧ l.comp T = l := by
  have hl₀0 : l₀ ≠ 0 := by
    intro hlzero
    apply hnd
    simp only [hlzero, map_zero]
    exact tendsto_const_nhds
  have hdiv := orbit_norm_sum_tendsto_atTop (pullback T) l₀ hnd
  have horbitsub := orbit_subexponential_of_operator_subexponential
    (pullback T) hl₀0 hsub
  obtain ⟨N, _, hNpos, hratio⟩ :=
    HGM.PerronGrowth.exists_strictMono_ratio_tendsto_zero
      (fun n => ‖(pullback T ^ n) l₀‖) (fun n => norm_nonneg _) hdiv horbitsub
  apply exists_invariant_observation_of_orbit_ratio K he T hT l₀ hl₀ hl₀0 N hNpos
  simpa only [pow_zero, ContinuousLinearMap.one_apply, HGM.PerronGrowth.partialSum]
    using hratio

end HGM.Perron
