import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Order.Preorder.Finite

/-! # Evaluation of an eventually nonnegative quadratic recurrence

The comparison argument used for the off-circle example does not require a
general Pringsheim theorem: eventual nonnegativity bounds the coefficients by
those of the numerator divided by a power of `1-X`.
-/

noncomputable section

open Filter

namespace HGM.Monoid.Triples

/-- A quadratic recurrence with positive coefficients bounds any eventually
nonnegative solution by its right-hand side, after discarding two further
terms. -/
theorem eventual_nonnegative_quadratic_bound {a b : ℕ → ℝ}
    (hrec : ∀ n, a (n + 2) + 3 * a (n + 1) + a n = b (n + 2))
    (ha : ∃ N, ∀ n ≥ N, 0 ≤ a n) :
    ∃ N, ∀ n ≥ N, 0 ≤ a n ∧ a n ≤ b n := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N + 2, fun n hn => ⟨hN n (by omega), ?_⟩⟩
  have h0 := hN (n - 2) (by omega)
  have h1 := hN (n - 2 + 1) (by omega)
  have hr := hrec (n - 2)
  have hi : n - 2 + 2 = n := by omega
  rw [hi] at hr
  linarith

/-- Eventual nonnegativity allows evaluation inside the open unit disk whenever
the right-hand side is absolutely summable there. -/
theorem eventual_nonnegative_quadratic_summable {a b : ℕ → ℝ} (r : ℝ)
    (hrec : ∀ n, a (n + 2) + 3 * a (n + 1) + a n = b (n + 2))
    (ha : ∃ N, ∀ n ≥ N, 0 ≤ a n)
    (hb : Summable (fun n => b n * |r| ^ n)) :
    Summable (fun n => a n * r ^ n) := by
  obtain ⟨N, hN⟩ := eventual_nonnegative_quadratic_bound hrec ha
  apply hb.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨han, hab⟩ := hN n hn
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg han]
  exact mul_le_mul_of_nonneg_right hab (pow_nonneg (abs_nonneg r) n)

/-- The same comparison gives absolute summability, in the form useful for
formal-power-series evaluation. -/
theorem eventual_nonnegative_quadratic_abs_summable {a b : ℕ → ℝ} (r : ℝ)
    (hrec : ∀ n, a (n + 2) + 3 * a (n + 1) + a n = b (n + 2))
    (ha : ∃ N, ∀ n ≥ N, 0 ≤ a n)
    (hb : Summable (fun n => b n * |r| ^ n)) :
    Summable (fun n => ‖a n * r ^ n‖) := by
  simpa only [Real.norm_eq_abs] using
    (eventual_nonnegative_quadratic_summable r hrec ha hb).abs

set_option maxHeartbeats 1000000 in
/-- An exact evaluation identity for the quadratic recurrence, including its
two boundary terms. -/
theorem quadratic_tsum_identity {a b : ℕ → ℝ} (r : ℝ)
    (hrec : ∀ n, a (n + 2) + 3 * a (n + 1) + a n = b (n + 2))
    (h0 : a 0 = b 0) (h1 : a 1 + 3 * a 0 = b 1)
    (ha : Summable (fun n => a n * r ^ n))
    (hb : Summable (fun n => b n * r ^ n)) :
    (1 + 3 * r + r ^ 2) * (∑' n, a n * r ^ n) =
      ∑' n, b n * r ^ n := by
  have ha1 : Summable (fun n => a (n + 1) * r ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 ha
  have ha2 : Summable (fun n => a (n + 2) * r ^ (n + 2)) :=
    (summable_nat_add_iff 2).2 ha
  have hmid : Summable (fun n => 3 * r * (a (n + 1) * r ^ (n + 1))) :=
    ha1.mul_left (3 * r)
  have hlast : Summable (fun n => r ^ 2 * (a n * r ^ n)) :=
    ha.mul_left (r ^ 2)
  have htail : (∑' n, b (n + 2) * r ^ (n + 2)) =
      (∑' n, a (n + 2) * r ^ (n + 2)) +
        3 * r * (∑' n, a (n + 1) * r ^ (n + 1)) +
        r ^ 2 * (∑' n, a n * r ^ n) := by
    calc
      _ = ∑' n, (a (n + 2) * r ^ (n + 2) +
          3 * r * (a (n + 1) * r ^ (n + 1)) +
          r ^ 2 * (a n * r ^ n)) := by
        apply tsum_congr
        intro n
        rw [← hrec n]
        simp only [pow_add, pow_one]
        ring
      _ = _ := by
        rw [(ha2.add hmid).tsum_add hlast, ha2.tsum_add hmid,
          ha1.tsum_mul_left, ha.tsum_mul_left]
  have hsa := ha.sum_add_tsum_nat_add 2
  have hsa1 := ha.sum_add_tsum_nat_add 1
  have hsb := hb.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    mul_one, pow_one] at hsa hsa1 hsb
  rw [← h0, ← h1] at hsb
  linear_combination hsb - hsa - 3 * r * hsa1 - htail

/-- Non-eventual nonnegativity is the source's assertion of arbitrarily late
negative coefficients. -/
theorem arbitrarily_late_negative_of_not_eventually_nonnegative {a : ℕ → ℝ}
    (h : ¬ ∃ N, ∀ n ≥ N, 0 ≤ a n) :
    ∀ N, ∃ n ≥ N, a n < 0 := by
  intro N
  by_contra hN
  apply h
  refine ⟨N, fun n hn => ?_⟩
  exact le_of_not_gt (fun hneg => hN ⟨n, hn, hneg⟩)

/-- A nonzero evaluation of the right-hand side at a root of the recurrence
polynomial rules out eventual nonnegativity. -/
theorem quadratic_not_eventually_nonnegative {a b : ℕ → ℝ} (r : ℝ)
    (hrec : ∀ n, a (n + 2) + 3 * a (n + 1) + a n = b (n + 2))
    (h0 : a 0 = b 0) (h1 : a 1 + 3 * a 0 = b 1)
    (hroot : 1 + 3 * r + r ^ 2 = 0)
    (hbabs : Summable (fun n => b n * |r| ^ n))
    (hb : Summable (fun n => b n * r ^ n))
    (hvalue : (∑' n, b n * r ^ n) ≠ 0) :
    ¬ ∃ N, ∀ n ≥ N, 0 ≤ a n := by
  intro ha
  have hasum := eventual_nonnegative_quadratic_summable r hrec ha hbabs
  have hi := quadratic_tsum_identity r hrec h0 h1 hasum hb
  rw [hroot, zero_mul] at hi
  exact hvalue hi.symm

/-- In particular there are infinitely many negative terms, not just one
failure of coefficientwise positivity. -/
theorem infinite_negative_of_not_eventually_nonnegative {a : ℕ → ℝ}
    (h : ¬ ∃ N, ∀ n ≥ N, 0 ≤ a n) :
    Set.Infinite {n | a n < 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hneg⟩ :=
    arbitrarily_late_negative_of_not_eventually_nonnegative h (N + 1)
  exact ⟨n, hneg, by omega⟩

end HGM.Monoid.Triples
