import HGM.Core.FreeGroups.PingPong
import HGM.Core.Model.Companion

/-! # Canonical spectral inputs for finite-phase ping-pong

The minimum-period and antiperiod bounds used in the finite designs come
from the actual recurrence model rather than additional order assumptions.
-/

namespace HGM.Triple

open Polynomial

/-- Odd-dimensional triples are admissible, since both defect degrees are even. -/
theorem admissible_of_odd_dimension (T : Triple) (hodd : Odd T.d) : T.Admissible := by
  apply T.admissible_iff.mpr
  by_contra hn
  have heq : T.q.poly.natDegree = T.d :=
    Nat.le_antisymm T.q_degree_le (Nat.le_of_not_gt hn)
  exact (Nat.not_even_iff_odd.mpr hodd) (by simpa only [heq] using T.q.even_degree)

/-- A period in dimension at least three cannot be one or two: otherwise
`B²=I` would be a recurrence of degree two for a cyclic `d`-dimensional operator. -/
theorem model_period_ge_three (T : Triple) (hd : 3 ≤ T.d) (m : ℕ) (hm : 0 < m)
    (hperiod : T.system.X.toLinearMap ^ m = LinearMap.id) : 3 ≤ m := by
  by_contra hn
  have hm12 : m = 1 ∨ m = 2 := by omega
  have hX2 : T.system.X.toLinearMap ^ 2 = 1 := by
    rcases hm12 with rfl | rfl
    · have hX : T.system.X.toLinearMap = 1 := by simpa only [pow_one] using hperiod
      rw [hX, one_pow]
    · exact hperiod
  have hB2 : T.system.B.toLinearMap ^ 2 = 1 := by
    apply LinearMap.ext
    intro a
    change -T.system.X (-T.system.X a) = a
    rw [map_neg, neg_neg]
    have ha := congrArg (fun F : T.ModelSpace →ₗ[ℝ] T.ModelSpace => F a) hX2
    change T.system.X (T.system.X a) = a at ha
    exact ha
  have hp : (X ^ 2 - 1 : ℝ[X]) = 0 := by
    apply Companion.eq_zero_of_small_annihilator T.system.B.toLinearMap Sequence.c
      T.model_B_observations_surjective
    · have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
        simpa using (natDegree_X_pow_sub_C (R := ℝ) (n := 2) (r := 1))
      rw [hdeg]
      omega
    · simp only [map_sub, map_pow, aeval_X, map_one, hB2, sub_self]
  have hc := congrArg (fun p : ℝ[X] => p.coeff 2) hp
  norm_num [Polynomial.coeff_one] at hc

/-- A base has positive even dimension, hence dimension at least two. -/
theorem base_dimension_gt_one (T : Triple) (hbase : T.Base) : 1 < T.d := by
  have heven : Even T.d := by
    rw [T.base_iff.mp hbase]
    exact T.q.even_degree
  obtain ⟨k, hk⟩ := heven
  have hd0 := T.dimension_pos
  omega

/-- The canonical model has no antiperiod of length one in dimension at least
 two, since the signed shift would be scalar and could not be cyclic. -/
theorem model_antiperiod_gt_one (T : Triple) (hd : 1 < T.d) (n : ℕ) (hn : 0 < n)
    (hanti : T.system.X.toLinearMap ^ n = -LinearMap.id) : 1 < n := by
  by_contra hnot
  have hneq : n = 1 := by omega
  have hX : T.system.X.toLinearMap = -LinearMap.id := by simpa only [hneq, pow_one] using hanti
  have hB : T.system.B = 1 := by
    apply LinearEquiv.ext
    intro a
    have ha := congrArg (fun F : T.ModelSpace →ₗ[ℝ] T.ModelSpace => F a) hX
    change T.system.X a = -a at ha
    change -T.system.X a = a
    rw [ha, neg_neg]
  have hnon := PingPong.projective_nontrivial_of_cyclic T.system.B T.system.e
    T.system.e_ne_zero (by simpa only [T.system_e] using T.model_cyclic_A_B.2)
    (by simpa only [T.model_finrank] using hd)
  exact hnon (by rw [hB, map_one])

end HGM.Triple
