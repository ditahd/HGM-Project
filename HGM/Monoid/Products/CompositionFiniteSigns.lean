import HGM.Monoid.Products.Composition
import HGM.Monoid.Products.CoupledPeriod
import Mathlib.Algebra.Group.Basic

/-!
# Observation signs for products with finite bases

Step 2 in the proof of `thm:products` (b).  The first half of a common
period is positive term by term in `eq:pair-iterate`.  The second half
follows from reversal and the signed-reversal invariance of the cone.
This gives the manuscript's signs without an additional cancellation
calculation for the second half of the period.
-/

namespace HGM.CompositionFiniteSigns

open HGM.ConeSystems HGM.Coupled HGM.Composition HGM.CompositionPeriod

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Reversal interchanges positive powers and powers of the inverse. -/
theorem E_pow (S : RankOneSystem V) (m : ℕ) (v : V) :
    S.E ((S.X ^ m) v) = (S.X.symm ^ m) (S.E v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', LinearEquiv.mul_apply, S.E_X, ih,
      pow_succ', LinearEquiv.mul_apply]

/-- Reflection of an observation within any finite period. -/
theorem reflected_observation (S : RankOneSystem V) (N m : ℕ)
    (hperiod : S.X ^ N = 1) (hm : m < N) (v : V) :
    S.c ((S.X ^ m) v) = S.c ((S.X ^ (N - m - 1)) (-S.E v)) := by
  have hinv : S.X.symm ^ m = S.X ^ (N - m) := by
    change (S.X⁻¹) ^ m = _
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hm), hperiod]
  have heq : (S.X ^ (N-m)) (-S.E v) = -S.E ((S.X ^ m) v) := by
    rw [map_neg, E_pow, hinv]
  have hh : S.h ((S.X ^ (N-m)) (-S.E v)) = S.c ((S.X ^ m) v) := by
    rw [heq]
    rw [map_neg, S.h_E, neg_neg]
  rw [show N-m = (N-m-1)+1 by omega, pow_succ',
    LinearEquiv.mul_apply, S.h_X] at hh
  exact hh.symm

variable (S : RankOneSystem V) (T : RankOneSystem W)
  (K : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)

/-- The first-factor cone is preserved by every forward power. -/
theorem pow_mem_Z {z : V} (hz : z ∈ K.Z) (m : ℕ) : (S.X ^ m) z ∈ K.Z := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    exact K.X_Z _ ih

/-- Every first-factor forward observation is nonnegative. -/
theorem c_pow_nonneg {z : V} (hz : z ∈ K.Z) (m : ℕ) :
    0 ≤ S.c ((S.X ^ m) z) := K.c_Z _ (pow_mem_Z S K hz m)

theorem c_linear_pow_nonneg {z : V} (hz : z ∈ K.Z) (m : ℕ) :
    0 ≤ S.c ((S.X.toLinearMap ^ m) z) := by
  rw [← equiv_pow_toLinearMap]
  exact c_pow_nonneg S K hz m

variable [TopologicalSpace W]

/-- The nonnegative terms from `lem:S-terms`, for the unreversed phases. -/
theorem base_c_pow_nonneg {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) {u : W} (hu : u ∈ L.C)
    (j : ℕ) (hj : j < n) : 0 ≤ T.c ((T.X.toLinearMap ^ j) u) := by
  by_cases hzero : j = 0
  · subst j
    exact L.c_C u hu
  · exact L.c_Y j (Nat.pos_of_ne_zero hzero) hj _
      (Or.inl ⟨u,hu,rfl⟩)

/-- The cone of the product is preserved by the signed reversal. -/
theorem signedReversal_mem {n : ℕ} (hT : T.ν = 1)
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z L.C) :
    -(coupled S T).E v ∈ oddEvenC S T K.Z L.C := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,hk,hk'⟩
  simp only [coupled_E_apply, hT, one_smul, Prod.neg_mk, mem_oddEvenC]
  refine ⟨K.negE_Z _ hz, ?_, ?_⟩
  · simpa only [map_neg, S.c_E, neg_neg, ← S.h_apply] using hk'
  · simpa only [map_neg, T.E_involutive, neg_neg, S.h_E] using hk

/-- Termwise nonnegativity of the `y_m` observation in the first half. -/
theorem pairY_c_nonneg {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) {z : V} {w : W} (hz : z ∈ K.Z)
    (hk : w + S.c z • T.e ∈ L.C) (m : ℕ) (hm : m+1 < n) :
    0 ≤ T.c (pairY S.X.toLinearMap T.X.toLinearMap S.c T.e z w m) := by
  unfold pairY
  rw [map_add, map_sum]
  refine add_nonneg (base_c_pow_nonneg T L hk (m+1) hm) ?_
  apply Finset.sum_nonneg
  intro i hi
  rw [map_smul]
  apply smul_nonneg
  · exact add_nonneg (c_linear_pow_nonneg S K hz (i+1))
      (c_linear_pow_nonneg S K hz i)
  · exact base_c_pow_nonneg T L L.seed (m-i) (by omega)

/-- Nonnegative observations at every phase before the antiperiod. -/
theorem observation_nonneg_first_half {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z L.C) (m : ℕ) (hm : m < n) :
    0 ≤ (coupled S T).c (((coupled S T).X ^ m) v) := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,hk,hk'⟩
  cases m with
  | zero =>
    have hc := L.c_C _ hk
    change 0 ≤ (coupled S T).c (z,w)
    simpa only [coupled_c_apply,
      map_add, map_smul, T.c_e, smul_eq_mul, mul_one, add_comm] using hc
  | succ m =>
    change 0 ≤ (coupled S T).c ((shift S T ^ (m+1)) (z,w))
    rw [shift_pair_iterate, coupled_c_apply, map_add, map_smul,
      T.c_e, smul_eq_mul, mul_one]
    exact add_nonneg (c_pow_nonneg S K hz (m+1))
      (add_nonneg (pairY_c_nonneg S T K L hz hk m hm)
        (c_pow_nonneg S K hz m))

/-- Step 2 of the finite-base product proof on one whole period. -/
theorem observation_nonneg_one_period {n : ℕ} (hT : T.ν = 1)
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n)
    (hSperiod : S.X.toLinearMap ^ n = 1) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z L.C) (m : ℕ) (hm : m < 2*n) :
    0 ≤ (coupled S T).c (((coupled S T).X ^ m) v) := by
  by_cases hfirst : m < n
  · exact observation_nonneg_first_half S T K L hv m hfirst
  · have hanti : T.X.toLinearMap ^ n = -1 := L.antiperiod
    rw [reflected_observation (coupled S T) (2*n) m
      (coupled_X_pow_two_mul S T n hSperiod hanti) hm]
    exact observation_nonneg_first_half S T K L
      (signedReversal_mem S T K hT L hv) (2*n-m-1) (by omega)

/-- Step 2 for every nonnegative power of the coupled shift. -/
theorem observation_nonneg {n : ℕ} (hT : T.ν = 1)
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n)
    (hSperiod : S.X.toLinearMap ^ n = 1) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z L.C) (m : ℕ) :
    0 ≤ (coupled S T).c (((coupled S T).X ^ m) v) := by
  have hanti : T.X.toLinearMap ^ n = -1 := L.antiperiod
  rw [pow_eq_pow_mod m (coupled_X_pow_two_mul S T n hSperiod hanti)]
  have hn := L.antiperiod_pos
  exact observation_nonneg_one_period S T K hT L hSperiod hv _
    (Nat.mod_lt _ (by omega))

/-- The manuscript's Step 2 for every integer power, including inverse shifts. -/
theorem observation_nonneg_zpow {n : ℕ} (hT : T.ν = 1)
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n)
    (hSperiod : S.X.toLinearMap ^ n = 1) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z L.C) (m : ℤ) :
    0 ≤ (coupled S T).c (((coupled S T).X ^ m) v) := by
  have hanti : T.X.toLinearMap ^ n = -1 := L.antiperiod
  rw [zpow_eq_zpow_emod' m (coupled_X_pow_two_mul S T n hSperiod hanti)]
  have hn := L.antiperiod_pos
  have hmod : 0 ≤ m % ((2*n : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
  rw [← Int.toNat_of_nonneg hmod, zpow_natCast]
  exact observation_nonneg S T K hT L hSperiod hv _

/-- Both observations are nonnegative at every integer phase of the cone. -/
theorem observations_nonneg_zpow {n : ℕ} (hT : T.ν = 1)
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n)
    (hSperiod : S.X.toLinearMap ^ n = 1) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z L.C) (m : ℤ) :
    0 ≤ (coupled S T).c (((coupled S T).X ^ m) v) ∧
      0 ≤ (coupled S T).h (((coupled S T).X ^ m) v) := by
  refine ⟨observation_nonneg_zpow S T K hT L hSperiod hv m, ?_⟩
  have hx : ((coupled S T).X ^ m) v =
      (coupled S T).X (((coupled S T).X ^ (m-1)) v) := by
    calc
      _ = (((coupled S T).X ^ ((1 : ℤ)+(m-1))) v) := by
        congr 2
        omega
      _ = _ := by rw [zpow_add, zpow_one, LinearEquiv.mul_apply]
  rw [hx, RankOneSystem.h_X]
  exact observation_nonneg_zpow S T K hT L hSperiod hv (m-1)

end HGM.CompositionFiniteSigns
