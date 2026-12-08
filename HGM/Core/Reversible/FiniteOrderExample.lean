import HGM.Core.FreeGroups.PingPongCanonical
import HGM.Core.LinearAlgebra.SignedPowers
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

/-!
# The finite-order shift example

The explicit example immediately before `prop:pingpong` in Part I:
for the actual triple `(1, Φ₃ Φ₆, 5)` the shift has order six. Consequently
every odd paired cone system for this triple fails separation.

The order calculation uses the actual recurrence operators. A small-degree
annihilator is excluded by the model's surjective observation map.
-/

noncomputable section

namespace HGM.FiniteOrderExample

open Polynomial

private def phi3 : ℝ[X] := X ^ 2 + X + 1

private theorem phi3_degree : phi3.natDegree = 2 := by
  unfold phi3
  compute_degree
  norm_num

private theorem phi3_reverse : phi3.reverse = phi3 := by
  unfold Polynomial.reverse
  rw [phi3_degree]
  have hp : phi3 = (X ^ 2 + X ^ 1 + X ^ 0 : ℝ[X]) := by simp [phi3]
  rw [hp, reflect_add, reflect_add, reflect_monomial, reflect_monomial, reflect_monomial]
  norm_num [Polynomial.revAt_le]
  ring

private def defect3 : CorePoly where
  poly := phi3
  monic := by unfold phi3; monicity; norm_num
  reciprocal := phi3_reverse
  even_degree := by rw [phi3_degree]; exact ⟨1, rfl⟩
  at_one_ne_zero := by norm_num [phi3]
  at_neg_one_ne_zero := by norm_num [phi3]

private theorem defect_product_degree :
    (defect3.mul defect3.vee).poly.natDegree = 4 := by
  rw [CorePoly.mul_poly, natDegree_mul defect3.ne_zero defect3.vee.ne_zero,
    CorePoly.vee_natDegree]
  change phi3.natDegree + phi3.natDegree = 4
  rw [phi3_degree]

/-- The concrete admissible triple `(1, Φ₃ Φ₆, 5)`. -/
def T : Triple where
  p := CorePoly.one
  q := defect3.mul defect3.vee
  d := 5
  coprime := isCoprime_one_left
  p_degree_lt := by simp
  q_degree_le := by rw [defect_product_degree]; decide

@[simp] theorem T_d : T.d = 5 := rfl
@[simp] theorem T_p : T.p.poly = 1 := rfl
@[simp] theorem T_q_degree : T.q.poly.natDegree = 4 := defect_product_degree

/-- The denominator core polynomial is literally the product of the stated
cyclotomic polynomials. -/
theorem T_q_cyclotomic : T.q.poly = cyclotomic 3 ℝ * cyclotomic 6 ℝ := by
  rw [cyclotomic_three, cyclotomic_six]
  change phi3 * phi3.comp (-X) = _
  simp only [phi3, add_comp, pow_comp, X_comp, one_comp]
  ring

@[simp] theorem T_q : T.q.poly = (X ^ 2 + X + 1) * (X ^ 2 - X + 1) := by
  rw [T_q_cyclotomic, cyclotomic_three, cyclotomic_six]

@[simp] theorem T_admissible : T.Admissible := by
  rw [Triple.Admissible, Triple.kappa2, T_q_degree, T_d]
  decide

@[simp] theorem T_g : T.g = (X + 1) * ((X ^ 2 + X + 1) * (X ^ 2 - X + 1)) := by
  rw [Triple.g, Triple.kappa2, T_q_degree, T_d, T_q]
  norm_num

/-- An elementary polynomial factorization gives a sixth period for the
actual signed shift. -/
theorem B_linear_six : T.system.B.toLinearMap ^ 6 = 1 := by
  have hp : X ^ 6 - (1 : ℝ[X]) = T.g * (X - 1) := by
    rw [T_g]
    ring
  have h := congrArg (fun p : ℝ[X] => aeval T.system.B.toLinearMap p) hp
  simp only [map_sub, map_pow, aeval_X, map_one, map_mul] at h
  rw [T.model_B_aeval_g, zero_mul] at h
  exact sub_eq_zero.mp h

private theorem X_linear_neg_B : T.system.X.toLinearMap = -T.system.B.toLinearMap := by
  apply LinearMap.ext
  intro v
  change T.system.X v = -T.system.B v
  rw [RankOneSystem.B_apply, neg_neg]

/-- The shift itself has sixth power equal to the identity. -/
theorem X_six : T.system.X ^ 6 = 1 := by
  have hb : T.system.B ^ 6 = 1 :=
    SignedPowers.pow_eq_one_of_linearMap T.system.B B_linear_six
  have h := T.system.B_pow_eq_neg_pow_mul_X_pow 6
  rw [SignedPowers.pow_eq_one_of_even _ SignedPowers.negEquiv_sq (by decide : Even 6),
    one_mul] at h
  exact h.symm.trans hb

/-- A putative positive period below the dimension would give a nonzero
small-degree annihilator of the actual companion operator. -/
theorem X_pow_ne_one_of_lt_five (k : ℕ) (hk : 0 < k) (hk5 : k < 5) :
    T.system.X ^ k ≠ 1 := by
  intro hperiod
  have hlin : T.system.X.toLinearMap ^ k = 1 := by
    have h := congrArg LinearEquiv.toLinearMap hperiod
    simpa only [SignedPowers.toLinearMap_pow] using h
  let p : ℝ[X] := (-X) ^ k - 1
  have hpdeg : p.natDegree < T.d := by
    calc
      p.natDegree ≤ max ((-X : ℝ[X]) ^ k).natDegree (1 : ℝ[X]).natDegree :=
        natDegree_sub_le _ _
      _ = k := by simp [natDegree_pow]
      _ < T.d := hk5
  have hroot : aeval T.system.B.toLinearMap p = 0 := by
    change aeval T.system.B.toLinearMap ((-X) ^ k - 1) = 0
    rw [map_sub, map_pow, map_neg, aeval_X, map_one, ← X_linear_neg_B, hlin, sub_self]
  have hpzero : p = 0 := Companion.eq_zero_of_small_annihilator
    T.system.B.toLinearMap Sequence.c T.model_B_observations_surjective p hpdeg hroot
  have heval := congrArg (Polynomial.eval 0) hpzero
  simp [p, Nat.ne_of_gt hk] at heval

/-- The exact finite order stated in the manuscript. -/
theorem X_order : orderOf T.system.X = 6 := by
  have hdiv : orderOf T.system.X ∣ 6 := orderOf_dvd_of_pow_eq_one X_six
  have hpos : 0 < orderOf T.system.X :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, X_six⟩).orderOf_pos
  have hle : orderOf T.system.X ≤ 6 := Nat.le_of_dvd (by decide) hdiv
  have hpow := pow_orderOf_eq_one T.system.X
  generalize hn : orderOf T.system.X = n at hdiv hpos hle hpow ⊢
  interval_cases n <;> try omega
  · exact (X_pow_ne_one_of_lt_five 1 (by decide) (by decide) hpow).elim
  · exact (X_pow_ne_one_of_lt_five 2 (by decide) (by decide) hpow).elim
  · exact (X_pow_ne_one_of_lt_five 3 (by decide) (by decide) hpow).elim

/-- Every odd paired cone system for this actual triple fails separation. -/
theorem not_separated
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) : ¬ C.Separated := by
  apply T.finite_order_X_no_separated_odd_paired (by change Odd 5; decide)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, X_six⟩

end HGM.FiniteOrderExample
