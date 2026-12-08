import HGM.Monoid.Products.Composition
import HGM.Monoid.Products.CoupledPeriod
import Mathlib.Tactic.Module

/-!
# Returns in the finite-base product

Step 3 of the proof of `thm:products` (b) in Part I: every nonzero
phase before the doubled period returns to the product C-cone under `-U`.
-/

noncomputable section
namespace HGM.CompositionFiniteReturn

open HGM.ConeSystems HGM.Coupled HGM.Composition HGM.CompositionPeriod
open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The reversing identity in a form using positive powers only. -/
theorem pow_E_pow (T : RankOneSystem W) (k : ℕ) (v : W) :
    (T.X ^ k) (T.E ((T.X ^ k) v)) = T.E v := by
  have hc : SemiconjBy T.E T.X T.X⁻¹ := by
    ext w
    exact T.E_X w
  have hpow := hc.pow_right k
  have hop : T.X ^ k * T.E * T.X ^ k = T.E := by
    rw [mul_assoc, hpow, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  exact congrArg (fun f : W ≃ₗ[ℝ] W => f v) hop

/-- Complementary powers implement signed reversal when the shift has a period. -/
theorem reflected_power (T : RankOneSystem W) {N k : ℕ}
    (hp : T.X ^ N = 1) (hk : k ≤ N) (v : W) :
    (T.X ^ k) v = -T.E ((T.X ^ (N-k)) (-T.E v)) := by
  apply (T.X ^ (N-k)).injective
  rw [← LinearEquiv.mul_apply, ← pow_add, Nat.sub_add_cancel hk, hp]
  simp only [LinearEquiv.coe_one, id_eq, map_neg, pow_E_pow, T.E_involutive, neg_neg]

/-- The cone of second-factor vectors that satisfy all ordinary phase returns. -/
def returnCone (T : RankOneSystem W) (C : PointedCone ℝ W) : PointedCone ℝ W where
  carrier := {y | T.φ y ≤ 0 ∧ -T.U y ∈ C ∧ T.U (T.E y) ∈ C}
  zero_mem' := by simp
  add_mem' := by
    rintro y y' ⟨hy,hu,he⟩ ⟨hy',hu',he'⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [map_add] using add_nonpos hy hy'
    · simpa only [map_add, neg_add] using C.add_mem hu hu'
    · simpa only [map_add] using C.add_mem he he'
  smul_mem' := by
    rintro ⟨a,ha⟩ y ⟨hy,hu,he⟩
    refine ⟨?_, ?_, ?_⟩
    · change T.φ (a • y) ≤ 0
      simpa only [map_smul, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ha hy
    · change -T.U (a • y) ∈ C
      simpa only [map_smul, smul_neg] using C.smul_mem ha hu
    · change T.U (T.E (a • y)) ∈ C
      simpa only [map_smul] using C.smul_mem ha he

@[simp] theorem mem_returnCone (T : RankOneSystem W) (C : PointedCone ℝ W) (y : W) :
    y ∈ returnCone T C ↔ T.φ y ≤ 0 ∧ -T.U y ∈ C ∧ T.U (T.E y) ∈ C := Iff.rfl

variable (S : RankOneSystem V) (T : RankOneSystem W)
  (hS : S.ν = -1) (hT : T.ν = 1)
  (K : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)

private theorem mu_nonneg {z : V} (hz : z ∈ K.Z) : 0 ≤ S.μ z :=
  add_nonneg (K.c_Z z hz) (K.h_Z z hz)

include hS hT in
/-- A phase return reduces to the three explicit second-factor conditions. -/
theorem return_of_y (C : PointedCone ℝ W) {z : V} {y : W}
    (hz : z ∈ K.Z) (hφ : T.φ y ≤ 0) (hu : -T.U y ∈ C)
    (he : T.U (T.E y) + S.μ z • T.e ∈ C) :
    -(coupled S T).U (z, y + S.h z • T.e) ∈ oddEvenC S T K.Z C := by
  let z' := -S.U z + (-T.φ y) • S.e
  have hz' : z' ∈ K.Z := K.Z.add_mem (K.negU_Z z hz)
    (K.Z.smul_mem (neg_nonneg.mpr hφ) K.seed)
  have hc : S.c z' = S.h z - T.φ y := by
    simp only [z', map_add, map_smul, map_neg, S.c_U, S.c_e,
      smul_eq_mul, mul_one, neg_neg]
    ring
  have hh : S.h z' = S.c z - T.φ y := by
    simp only [z', map_add, map_smul, map_neg, RankOneSystem.U_apply,
      RankOneSystem.h_e, hS, RankOneSystem.φ_apply, smul_eq_mul]
    ring
  have hφw : T.φ (y+S.h z • T.e) = T.φ y := by
    simp only [map_add, map_smul, T.φ_e, hT, sub_self, smul_zero, add_zero]
  have hout : -(coupled S T).U (z,y+S.h z • T.e) = (z',-(y+S.h z • T.e)) := by
    rw [coupled_U_even S T hT, hφw]
    ext <;> simp only [Prod.neg_mk, z', neg_add, neg_smul]
  rw [hout]
  refine ⟨hz', ?_, ?_⟩
  · convert hu using 1
    rw [hc, RankOneSystem.U_apply]
    module
  · convert he using 1
    rw [hh, RankOneSystem.U_apply]
    simp only [map_neg, neg_neg, map_add, map_smul, T.E_e, hT,
      one_smul, RankOneSystem.φ_E, RankOneSystem.μ_apply]
    module

include hT in
/-- Signed reversal preserves the product C-cone, for any even second-factor cone. -/
theorem negE_mem (C : PointedCone ℝ W) {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z C) : -(coupled S T).E v ∈ oddEvenC S T K.Z C := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,hk,hk'⟩
  simp only [coupled_E_apply, hT, one_smul, Prod.neg_mk, mem_oddEvenC]
  refine ⟨K.negE_Z z hz, ?_, ?_⟩
  · simpa only [map_neg, S.c_E, neg_neg, ← RankOneSystem.h_apply] using hk'
  · simpa only [map_neg, T.E_involutive, neg_neg, S.h_E] using hk

variable [TopologicalSpace W] {n : ℕ}
  (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ n)

include L in
/-- The base antiperiod as an equality of values of the linear equivalence. -/
theorem antiperiod_apply (v : W) : (T.X ^ n) v = -v := by
  have h := congrArg (fun f : Module.End ℝ W => f v) L.antiperiod
  rw [← equiv_pow_toLinearMap] at h
  exact h

include L in
/-- Reversal of a proper phase is the negative of its complementary E-phase. -/
theorem E_phase (k : ℕ) (hk : k ≤ n) (v : W) :
    T.E ((T.X ^ k) v) = -(T.X ^ (n-k)) (T.E v) := by
  apply (T.X ^ k).injective
  rw [pow_E_pow, map_neg, ← LinearEquiv.mul_apply, ← pow_add,
    Nat.add_sub_of_le hk, antiperiod_apply T L, neg_neg]

/-- Every proper base phase satisfies both rank-one returns. -/
theorem phase_return (k : ℕ) (hk : 0 < k) (hkn : k < n)
    {v : W} (hv : v ∈ L.C) : (T.X ^ k) v ∈ returnCone T L.C := by
  have hphase : (T.X.toLinearMap ^ k) v ∈ evenPhase T.X.toLinearMap T.E.toLinearMap L.C k :=
    Or.inl ⟨v, hv, rfl⟩
  have hc := L.c_Y k hk hkn _ hphase
  have hh := L.h_Y k hk hkn _ hphase
  have hu := L.negU_Y k hk hkn _ hphase
  rw [← equiv_pow_toLinearMap] at hc hh hu
  change 0 ≤ T.c ((T.X ^ k) v) at hc
  change 0 ≤ T.h ((T.X ^ k) v) at hh
  refine ⟨?_, hu, ?_⟩
  · simp only [RankOneSystem.φ_apply]
    linarith
  · rw [E_phase T L k (le_of_lt hkn), map_neg]
    have hephase : (T.X.toLinearMap ^ (n-k)) (T.E v) ∈
        evenPhase T.X.toLinearMap T.E.toLinearMap L.C (n-k) :=
      Or.inr ⟨v, hv, rfl⟩
    have he := L.negU_Y (n-k) (by omega) (by omega) _ hephase
    rw [← equiv_pow_toLinearMap] at he
    exact he

/-- All nonnegative forward powers of the odd cone remain in that cone. -/
theorem pow_mem {z : V} (hz : z ∈ K.Z) (j : ℕ) : (S.X ^ j) z ∈ K.Z := by
  induction j with
  | zero => exact hz
  | succ j ih => simpa only [pow_succ', LinearEquiv.mul_apply] using K.X_Z _ ih

/-- The coefficients `s_i` in `eq:pair-iterate` are nonnegative. -/
theorem coefficient_nonneg {z : V} (hz : z ∈ K.Z) (i : ℕ) :
    0 ≤ S.c ((S.X.toLinearMap ^ (i+1)) z) + S.c ((S.X.toLinearMap ^ i) z) := by
  rw [← equiv_pow_toLinearMap, ← equiv_pow_toLinearMap]
  have h := mu_nonneg S K (pow_mem S K hz (i+1))
  rw [RankOneSystem.μ_apply, pow_succ', LinearEquiv.mul_apply, S.h_X] at h
  simpa only [pow_succ', LinearEquiv.mul_apply] using h

/-- The interior sum in `eq:pair-iterate` has all three proper-phase returns. -/
theorem sum_return {z : V} (hz : z ∈ K.Z) (r : ℕ) (hr : r < n) :
    (∑ i ∈ range r,
      (S.c ((S.X.toLinearMap ^ (i+1)) z) + S.c ((S.X.toLinearMap ^ i) z)) •
        (T.X.toLinearMap ^ (r-i)) T.e) ∈ returnCone T L.C := by
  apply (returnCone T L.C).sum_mem
  intro i hi
  have hir := mem_range.mp hi
  apply PointedCone.smul_mem _ (coefficient_nonneg S K hz i)
  rw [← equiv_pow_toLinearMap]
  exact phase_return T L (r-i) (by omega) (by omega) L.seed


/-- Before the base antiperiod, the entire `y_m` is a proper-phase return vector. -/
theorem pairY_return_below {z : V} {w : W} (hz : z ∈ K.Z)
    (hk : w + S.c z • T.e ∈ L.C) (r : ℕ) (hr : r+1 < n) :
    pairY S.X.toLinearMap T.X.toLinearMap S.c T.e z w r ∈ returnCone T L.C := by
  apply (returnCone T L.C).add_mem
  · rw [← equiv_pow_toLinearMap]
    exact phase_return T L (r+1) (by omega) hr hk
  · exact sum_return S T K L hz r (by omega)

include hS hT in
/-- The first, open range of returns in Step 3 of `thm:products` (b). -/
theorem return_below {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C)
    (m : ℕ) (hm : 0 < m) (hmn : m < n) :
    -(coupled S T).U (((coupled S T).X ^ m) v) ∈ oddEvenC S T K.Z L.C := by
  rcases v with ⟨z,w⟩
  cases m with
  | zero => omega
  | succ r =>
    have hy := pairY_return_below S T K L hv.1 hv.2.1 r hmn
    have hz' := pow_mem S K hv.1 (r+1)
    have he := L.C.add_mem hy.2.2 (L.C.smul_mem (mu_nonneg S K hz') L.seed)
    have hret := return_of_y S T hS hT K L.C hz' hy.1 hy.2.1 he
    change -(coupled S T).U ((shift S T ^ (r+1)) (z,w)) ∈ _
    rw [shift_pair_iterate]
    simpa only [pow_succ', LinearEquiv.mul_apply, S.h_X] using hret

/-- A period of the first factor, expressed on values. -/
theorem first_period_apply (hX : S.X.toLinearMap ^ n = 1) (v : V) :
    (S.X ^ n) v = v := by
  have h := congrArg (fun f : Module.End ℝ V => f v) hX
  rw [← equiv_pow_toLinearMap] at h
  exact h

include hS hT in
/-- The endpoint return at the base antiperiod.  The second corrected
membership uses the reflected input vector `k'`, exactly as in the manuscript. -/
theorem return_endpoint (hX : S.X.toLinearMap ^ n = 1)
    {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) :
    -(coupled S T).U (((coupled S T).X ^ n) v) ∈ oddEvenC S T K.Z L.C := by
  rcases v with ⟨z,w⟩
  cases n with
  | zero => have h := L.antiperiod_pos; omega
  | succ r =>
    let k := w + S.c z • T.e
    let k' := -T.E w + S.h z • T.e
    let F := ∑ i ∈ range r,
      (S.c ((S.X.toLinearMap ^ (i+1)) z) + S.c ((S.X.toLinearMap ^ i) z)) •
        (T.X.toLinearMap ^ (r-i)) T.e
    let y := pairY S.X.toLinearMap T.X.toLinearMap S.c T.e z w r
    have hk : k ∈ L.C := hv.2.1
    have hk' : k' ∈ L.C := hv.2.2
    have hF : F ∈ returnCone T L.C := sum_return S T K L hv.1 r (by omega)
    have hyeq : y = -k + F := by
      simp only [y, pairY]
      rw [← equiv_pow_toLinearMap]
      change (T.X ^ (r+1)) k + F = -k + F
      rw [antiperiod_apply T L]
    have hφ : T.φ y ≤ 0 := by
      rw [hyeq, map_add, map_neg]
      have hkφ := L.phi_C k hk
      change 0 ≤ T.φ k at hkφ
      linarith [hF.1]
    have hu : -T.U y ∈ L.C := by
      rw [hyeq, map_add, map_neg, neg_add, neg_neg]
      exact L.C.add_mem (L.U_C k hk) hF.2.1
    have hrel : k = -T.E k' + S.μ z • T.e := by
      simp only [k, k', map_add, map_neg, map_smul, T.E_involutive,
        T.E_e, hT, one_smul, RankOneSystem.μ_apply]
      module
    have hkey : T.U (T.E (-k)) + S.μ z • T.e = T.U k' := by
      rw [hrel]
      simp only [map_add, map_neg, map_smul, T.E_involutive, T.E_e,
        T.U_e, hT, one_smul]
      module
    have hpow := first_period_apply S hX z
    have he : T.U (T.E y) + S.μ ((S.X ^ (r+1)) z) • T.e ∈ L.C := by
      convert L.C.add_mem (L.U_C k' hk') hF.2.2 using 1
      change T.U (T.E y) + S.μ ((S.X ^ (r+1)) z) • T.e =
        T.U k' + T.U (T.E F)
      rw [hyeq, hpow, ← hkey]
      simp only [map_add]
      module
    have hz' := pow_mem S K hv.1 (r+1)
    have hret := return_of_y S T hS hT K L.C hz' hφ hu he
    change -(coupled S T).U ((shift S T ^ (r+1)) (z,w)) ∈ _
    rw [shift_pair_iterate]
    simpa only [y, pow_succ', LinearEquiv.mul_apply, S.h_X] using hret

include hS hT in
/-- The closed first half of the finite-base return assertion. -/
theorem return_first_half (hX : S.X.toLinearMap ^ n = 1)
    {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    -(coupled S T).U (((coupled S T).X ^ m) v) ∈ oddEvenC S T K.Z L.C := by
  rcases lt_or_eq_of_le hmn with hlt | rfl
  · exact return_below S T hS hT K L hv m hm hlt
  · exact return_endpoint S T hS hT K L hX hv

include hS hT in
/-- Every nonzero phase before the doubled period returns under `-U`.
This is Step 3 of the finite-base product proof of `thm:products` (b). -/
theorem return_all (hX : S.X.toLinearMap ^ n = 1)
    {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C)
    (m : ℕ) (hm : 0 < m) (hmn : m < 2*n) :
    -(coupled S T).U (((coupled S T).X ^ m) v) ∈ oddEvenC S T K.Z L.C := by
  by_cases hhalf : m ≤ n
  · exact return_first_half S T hS hT K L hX hv m hm hhalf
  · have hvE := negE_mem S T hT K L.C hv
    have hret := return_first_half S T hS hT K L hX hvE (2*n-m)
      (by omega) (by omega)
    have hretE := negE_mem S T hT K L.C hret
    have hperiod : (coupled S T).X ^ (2*n) = 1 :=
      coupled_X_pow_two_mul S T n hX L.antiperiod
    have hν : (coupled S T).ν = -1 := by rw [coupled_ν, hS, hT]; norm_num
    rw [reflected_power (coupled S T) hperiod (le_of_lt hmn)]
    simpa only [map_neg, (coupled S T).E_U_commute_of_odd hν] using hretE


/-- The second-factor correction is nonpositive on `y_m` through the antiperiod. -/
theorem pairY_phi_nonpos {z : V} {w : W} (hz : z ∈ K.Z)
    (hk : w + S.c z • T.e ∈ L.C) (r : ℕ) (hr : r+1 ≤ n) :
    T.φ (pairY S.X.toLinearMap T.X.toLinearMap S.c T.e z w r) ≤ 0 := by
  rcases lt_or_eq_of_le hr with hlt | heq
  · exact (pairY_return_below S T K L hz hk r hlt).1
  · have hF := sum_return S T K L hz r (by omega)
    have hlead : T.φ ((T.X.toLinearMap ^ (r+1)) (w+S.c z • T.e)) ≤ 0 := by
      rw [heq, L.antiperiod]
      simpa only [LinearMap.neg_apply, LinearMap.id_apply, map_neg] using
        neg_nonpos.mpr (L.phi_C _ hk)
    simp only [pairY, map_add]
    simpa only [map_add] using add_nonpos hlead hF.1

include hT in
/-- The separating form is nonpositive on the closed first half of the phases. -/
theorem phi_second_shift_first {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    T.φ ((((coupled S T).X ^ m) v).2) ≤ 0 := by
  rcases v with ⟨z,w⟩
  cases m with
  | zero => omega
  | succ r =>
    have hφ := pairY_phi_nonpos S T K L hv.1 hv.2.1 r hmn
    change T.φ (((shift S T ^ (r+1)) (z,w)).2) ≤ 0
    rw [shift_pair_iterate]
    simpa only [map_add, map_smul, T.φ_e, hT, sub_self, smul_zero, add_zero] using hφ

include hT in
/-- The separating form is nonpositive on every nonzero phase before `2n`. -/
theorem phi_second_shift_nonpos (hX : S.X.toLinearMap ^ n = 1)
    {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C)
    (m : ℕ) (hm : 0 < m) (hmn : m < 2*n) :
    T.φ ((((coupled S T).X ^ m) v).2) ≤ 0 := by
  by_cases hhalf : m ≤ n
  · exact phi_second_shift_first S T hT K L hv m hm hhalf
  · have hvE := negE_mem S T hT K L.C hv
    have hφ := phi_second_shift_first S T hT K L hvE (2*n-m)
      (by omega) (by omega)
    have hperiod : (coupled S T).X ^ (2*n) = 1 :=
      coupled_X_pow_two_mul S T n hX L.antiperiod
    rw [reflected_power (coupled S T) hperiod (le_of_lt hmn)]
    simpa only [coupled_E_apply, Prod.snd_neg, map_neg, T.φ_E, neg_neg] using hφ

end HGM.CompositionFiniteReturn
