import HGM.Core.Meyer.Basic
import HGM.Core.Lattices.Arithmetic
import HGM.Core.LinearAlgebra.Lorentz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Unconditional collar-to-thinness via Meyer's theorem and integral Eichler transformations

This module proves that in a rational Lorentzian quadratic space `(V, Q)` of dimension
`n ≥ 5`, any subgroup `Γ ≤ O(Q)(Λ)` that admits an open ideal-boundary collar with finite
`Γ`-overlap has infinite index in `O(Q)(Λ)` (`collar_index_eq_zero`).

This completely eliminates any external appeal to the Borel--Harish-Chandra finite-covolume
theorem in `HGM.Lorentzian`:
1. `HGM.Core.Meyer.meyer_isotropic` gives a nonzero rational isotropic vector `p₀`.
2. The stereographic map `x ↦ 2 Q(p₀, x) x - Q(x, x) p₀` is quadratic (hence continuous)
   and identically isotropic, proving density of rational null rays on the future light cone.
3. Picking a rational isotropic vector `u ∈ Λ` inside the open boundary collar cone `U`,
   an integral Eichler parabolic `g = E_{u, 2m² w₀} ∈ O(Q)(Λ)` with `Q(w₀, w₀) < 0` drives
   a rational future timelike point into `U` for all sufficiently large powers `g^k`.
4. If `[O(Q)(Λ) : Γ] < ∞`, some positive power `g^d` lies in `Γ`, contradicting finite
   overlap of `Γ` on `U`.
-/

noncomputable section

namespace HGM.Core.CollarThinness

open Filter Topology
open LinearMap (BilinForm)

section LorentzGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two future null vectors with vanishing Lorentz pairing are positive scalar multiples. -/
theorem futureNull_proportional_of_pairing_zero {p q : ℝ × E}
    (hp : p ∈ HGM.Lorentz.futureCone) (hp0 : p ≠ 0) (hpq0 : HGM.Lorentz.quadratic p = 0)
    (hq : q ∈ HGM.Lorentz.futureCone) (hq0 : q ≠ 0) (hqq0 : HGM.Lorentz.quadratic q = 0)
    (hpair : HGM.Lorentz.pairing p q = 0) :
    ∃ c : ℝ, 0 < c ∧ p = c • q := by
  have hp1 : 0 < p.1 := by
    have hp' : ‖p.2‖ ≤ p.1 := hp
    have hge : 0 ≤ p.1 := (norm_nonneg p.2).trans hp'
    apply lt_of_le_of_ne hge
    intro h0
    apply hp0
    have h2 : p.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg p.2, hp'])
    exact Prod.ext h0.symm h2
  have hq1 : 0 < q.1 := by
    have hq' : ‖q.2‖ ≤ q.1 := hq
    have hge : 0 ≤ q.1 := (norm_nonneg q.2).trans hq'
    apply lt_of_le_of_ne hge
    intro h0
    apply hq0
    have h2 : q.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg q.2, hq'])
    exact Prod.ext h0.symm h2
  have hp_sq : ‖p.2‖ ^ 2 = p.1 ^ 2 := by
    have := HGM.Lorentz.quadratic_eq p; linarith
  have hq_sq : ‖q.2‖ ^ 2 = q.1 ^ 2 := by
    have := HGM.Lorentz.quadratic_eq q; linarith
  have hinner : inner ℝ p.2 q.2 = p.1 * q.1 := by
    unfold HGM.Lorentz.pairing at hpair; linarith
  have hdiff_sq : ‖q.1 • p.2 - p.1 • q.2‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hq1.le,
      Real.norm_of_nonneg hp1.le, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, mul_pow, hp_sq, hq_sq, hinner]
    ring
  have hdiff : q.1 • p.2 = p.1 • q.2 := by
    have hnorm : ‖q.1 • p.2 - p.1 • q.2‖ = 0 := sq_eq_zero_iff.mp hdiff_sq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  refine ⟨p.1 / q.1, div_pos hp1 hq1, ?_⟩
  ext
  · change p.1 = (p.1 / q.1) * q.1
    field_simp [hq1.ne']
  · change p.2 = (p.1 / q.1) • q.2
    rw [div_eq_inv_mul, mul_smul, ← hdiff, smul_smul, inv_mul_cancel₀ hq1.ne', one_smul]

/-- Every vector orthogonal to a nonzero future null vector has nonpositive Lorentz norm,
and vanishes in norm only if it is a scalar multiple of the null vector. -/
theorem quadratic_nonpos_of_pairing_null_zero {p w : ℝ × E}
    (hp : p ∈ HGM.Lorentz.futureCone) (hp0 : p ≠ 0) (hpq0 : HGM.Lorentz.quadratic p = 0)
    (hpair : HGM.Lorentz.pairing p w = 0) :
    HGM.Lorentz.quadratic w ≤ 0 ∧
      (HGM.Lorentz.quadratic w = 0 → ∃ c : ℝ, w = c • p) := by
  have hp1 : 0 < p.1 := by
    have hp' : ‖p.2‖ ≤ p.1 := hp
    have hge : 0 ≤ p.1 := (norm_nonneg p.2).trans hp'
    apply lt_of_le_of_ne hge
    intro h0
    apply hp0
    have h2 : p.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg p.2, hp'])
    exact Prod.ext h0.symm h2
  have hp_norm : ‖p.2‖ = p.1 := by
    have hsq : ‖p.2‖ ^ 2 = p.1 ^ 2 := by have := HGM.Lorentz.quadratic_eq p; linarith
    nlinarith [norm_nonneg p.2]
  have hinner : p.1 * w.1 = inner ℝ p.2 w.2 := by
    unfold HGM.Lorentz.pairing at hpair; linarith
  have habs : p.1 * |w.1| ≤ ‖p.2‖ * ‖w.2‖ := by
    have h1 : |p.1 * w.1| = p.1 * |w.1| := by rw [abs_mul, abs_of_pos hp1]
    rw [← h1, hinner]
    exact abs_real_inner_le_norm p.2 w.2
  rw [hp_norm] at habs
  have hw_le : |w.1| ≤ ‖w.2‖ := le_of_mul_le_mul_left habs hp1
  have hnonpos : HGM.Lorentz.quadratic w ≤ 0 := by
    rw [HGM.Lorentz.quadratic_eq]
    have hsq : w.1 ^ 2 ≤ ‖w.2‖ ^ 2 := by
      rw [← sq_abs w.1]
      exact pow_le_pow_left₀ (abs_nonneg _) hw_le 2
    linarith
  refine ⟨hnonpos, fun hzero => ?_⟩
  by_cases hw0 : w = 0
  · exact ⟨0, by simp [hw0]⟩
  · have hcases := (HGM.Lorentz.quadratic_nonneg_iff w).mp hzero.ge
    rcases hcases with hfut | hneg
    · obtain ⟨c, hc, heq⟩ := futureNull_proportional_of_pairing_zero hp hp0 hpq0 hfut hw0 hzero hpair
      exact ⟨c⁻¹, by rw [heq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
    · have hpair' : HGM.Lorentz.pairing p (-w) = 0 := by rw [HGM.Lorentz.pairing_neg_right, hpair, neg_zero]
      have hzero' : HGM.Lorentz.quadratic (-w) = 0 := by rw [HGM.Lorentz.quadratic_neg, hzero]
      obtain ⟨c, hc, heq⟩ := futureNull_proportional_of_pairing_zero hp hp0 hpq0 hneg (neg_ne_zero.mpr hw0) hzero' hpair'
      refine ⟨-c⁻¹, ?_⟩
      rw [heq, neg_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, neg_neg]

/-- Continuity of the Lorentz pairing on `ℝ × E`. -/
theorem continuous_pairing : Continuous (fun z : (ℝ × E) × (ℝ × E) => HGM.Lorentz.pairing z.1 z.2) := by
  unfold HGM.Lorentz.pairing
  exact (continuous_fst.comp continuous_fst |>.mul (continuous_fst.comp continuous_snd)).sub
    ((continuous_snd.comp continuous_fst).inner (continuous_snd.comp continuous_snd))

/-- Continuity of the Lorentz quadratic form on `ℝ × E`. -/
theorem continuous_quadratic : Continuous (HGM.Lorentz.quadratic (E := E)) :=
  continuous_pairing.comp (continuous_id.prodMk continuous_id)

/-- Stereographic projection map `x ↦ 2 Q(p, x) x - Q(x, x) p` from a null vector `p`. -/
def stereoMap (p x : ℝ × E) : ℝ × E :=
  (2 * HGM.Lorentz.pairing p x) • x - (HGM.Lorentz.quadratic x) • p

theorem continuous_stereoMap (p : ℝ × E) : Continuous (stereoMap p) := by
  unfold stereoMap
  have hp : Continuous (fun x : ℝ × E => HGM.Lorentz.pairing p x) :=
    continuous_pairing.comp (continuous_const.prodMk continuous_id)
  exact ((continuous_const.mul hp).smul continuous_id).sub (continuous_quadratic.smul continuous_const)

/-- Any future timelike vector paired with a nonzero future null vector has strictly positive pairing. -/
theorem pairing_pos_of_future_timelike_null {x u : ℝ × E}
    (hx : ‖x.2‖ < x.1) (hu : u ∈ HGM.Lorentz.futureCone) (hu0 : u ≠ 0) :
    0 < HGM.Lorentz.pairing x u := by
  have h := HGM.Lorentz.pairing_pos hu hu0 hx
  unfold HGM.Lorentz.pairing at h ⊢
  rw [mul_comm, real_inner_comm]
  exact h

/-- A timelike vector with positive pairing against a nonzero future null vector lies in the
open future cone. -/
theorem future_timelike_of_quadratic_pos_pairing_pos {x u : ℝ × E}
    (hxq : 0 < HGM.Lorentz.quadratic x) (hu : u ∈ HGM.Lorentz.futureCone)
    (hpair : 0 < HGM.Lorentz.pairing x u) :
    ‖x.2‖ < x.1 := by
  have hcases := (HGM.Lorentz.quadratic_nonneg_iff x).mp hxq.le
  rcases hcases with hfut | hneg
  · have hfut' : ‖x.2‖ ≤ x.1 := hfut
    have hlt : ‖x.2‖ ^ 2 < x.1 ^ 2 := by have := HGM.Lorentz.quadratic_eq x; linarith
    nlinarith [norm_nonneg x.2, hfut']
  · exfalso
    have hnn := HGM.Lorentz.pairing_nonneg hneg hu
    rw [HGM.Lorentz.pairing_neg_left] at hnn
    linarith

end LorentzGeometry

section MainTheorem

variable {V VR : Type*}
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [AddCommGroup VR] [Module ℝ VR] [Module ℚ VR] [IsScalarTower ℚ ℝ VR]

/-- Stereographic density of rational isotropic rays inside an open boundary cone `U`. -/
theorem exists_rational_isotropic_in_cone
    {m : ℕ} (hm : 1 ≤ m)
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim : 5 ≤ Module.finrank ℚ V)
    (ι : V →ₗ[ℚ] VR)
    (F : VR ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
    (hcompat : ∀ x y : V, HGM.Lorentz.pairing (F (ι x)) (F (ι y)) = (Q x y : ℝ))
    (hdense : DenseRange (fun x : V => F (ι x)))
    (U : Set (ℝ × EuclideanSpace ℝ (Fin m)))
    (hU_open : IsOpen U)
    (hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U)
    (uStar : ℝ × EuclideanSpace ℝ (Fin m))
    (huStar_mem : uStar ∈ U) (huStar_ne : uStar ≠ 0)
    (huStar_fut : uStar ∈ HGM.Lorentz.futureCone)
    (huStar_null : HGM.Lorentz.quadratic uStar = 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 ∧
      F (ι u) ∈ U ∧ F (ι u) ∈ HGM.Lorentz.futureCone ∧ F (ι u) ≠ 0 := by
  -- Step 1: Q is indefinite on V by density of F(ι(V)) in ℝ × ℝ^m
  have hpos_ex : ∃ x : V, 0 < Q x x := by
    have hopen : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin m) | 0 < HGM.Lorentz.quadratic z} :=
      isOpen_lt continuous_const continuous_quadratic
    have hne : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈
        {z : ℝ × EuclideanSpace ℝ (Fin m) | 0 < HGM.Lorentz.quadratic z} := by
      simp
    obtain ⟨x, hx⟩ := hdense.exists_mem_open hopen ⟨_, hne⟩
    refine ⟨x, ?_⟩
    have hq : (0 : ℝ) < (Q x x : ℝ) := by
      rw [← hcompat x x]; exact hx
    exact_mod_cast hq
  have hneg_ex : ∃ y : V, Q y y < 0 := by
    have hopen : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin m) | HGM.Lorentz.quadratic z < 0} :=
      isOpen_lt continuous_quadratic continuous_const
    let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
    have hne : ((0 : ℝ), e0) ∈
        {z : ℝ × EuclideanSpace ℝ (Fin m) | HGM.Lorentz.quadratic z < 0} := by
      change HGM.Lorentz.quadratic ((0 : ℝ), e0) < 0
      rw [HGM.Lorentz.quadratic_eq]
      have hnorm : ‖e0‖ = 1 := by simp [e0]
      rw [hnorm]; norm_num
    obtain ⟨y, hy⟩ := hdense.exists_mem_open hopen ⟨_, hne⟩
    refine ⟨y, ?_⟩
    have hq : (Q y y : ℝ) < (0 : ℝ) := by
      rw [← hcompat y y]; exact hy
    exact_mod_cast hq
  -- Step 2: Apply Meyer's theorem to get one nonzero rational isotropic vector p₀
  obtain ⟨p₀, hp₀_ne, hp₀_iso⟩ := HGM.Core.Meyer.meyer_isotropic Q hQ hnd hdim hpos_ex hneg_ex
  -- Ensure F (ι p₀) ≠ 0 (from Q nondegenerate + hcompat)
  have hι_ne : ∀ x : V, x ≠ 0 → F (ι x) ≠ 0 := by
    intro x hx h0
    apply hx
    apply hnd.1 x
    intro y
    have h := hcompat x y
    rw [h0] at h
    have hzero : HGM.Lorentz.pairing (0 : ℝ × EuclideanSpace ℝ (Fin m)) (F (ι y)) = 0 := by
      simp [HGM.Lorentz.pairing]
    rw [hzero] at h
    exact_mod_cast h.symm
  -- Orient p₀ into futureCone
  have hp₀_q : HGM.Lorentz.quadratic (F (ι p₀)) = 0 := by
    change HGM.Lorentz.pairing (F (ι p₀)) (F (ι p₀)) = 0
    rw [hcompat, hp₀_iso, Rat.cast_zero]
  obtain ⟨p, hp_ne, hp_iso, hp_fut⟩ :
      ∃ p : V, p ≠ 0 ∧ Q p p = 0 ∧ F (ι p) ∈ HGM.Lorentz.futureCone := by
    rcases (HGM.Lorentz.quadratic_nonneg_iff (F (ι p₀))).mp hp₀_q.ge with hfut | hneg
    · exact ⟨p₀, hp₀_ne, hp₀_iso, hfut⟩
    · refine ⟨-p₀, neg_ne_zero.mpr hp₀_ne, by simp [hp₀_iso], ?_⟩
      simpa only [map_neg] using hneg
  have hFp_ne : F (ι p) ≠ 0 := hι_ne p hp_ne
  have hFp_null : HGM.Lorentz.quadratic (F (ι p)) = 0 := by
    change HGM.Lorentz.pairing (F (ι p)) (F (ι p)) = 0
    rw [hcompat, hp_iso, Rat.cast_zero]
  -- Step 3: Check whether F (ι p) is proportional to uStar or pairs positively with uStar
  have hpair_nn : 0 ≤ HGM.Lorentz.pairing (F (ι p)) uStar :=
    HGM.Lorentz.pairing_nonneg hp_fut huStar_fut
  rcases eq_or_lt_of_le hpair_nn with hpair0 | hpair_pos
  · -- F (ι p) is a positive multiple of uStar, so F (ι p) ∈ U already!
    obtain ⟨c, hc, heq⟩ := futureNull_proportional_of_pairing_zero hp_fut hFp_ne hFp_null
      huStar_fut huStar_ne huStar_null hpair0.symm
    exact ⟨p, hp_ne, hp_iso, heq ▸ hU_cone c hc uStar huStar_mem, hp_fut, hFp_ne⟩
  · -- Stereographic map from p sends uStar into U; approximate by rational x₀
    let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      {z | stereoMap (F (ι p)) z ∈ U ∧ 0 < HGM.Lorentz.pairing (F (ι p)) z}
    have hS_open : IsOpen S :=
      (hU_open.preimage (continuous_stereoMap (F (ι p)))).inter
        (isOpen_lt continuous_const (continuous_pairing.comp (continuous_const.prodMk continuous_id)))
    have huStar_S : uStar ∈ S := by
      refine ⟨?_, hpair_pos⟩
      have heq : stereoMap (F (ι p)) uStar = (2 * HGM.Lorentz.pairing (F (ι p)) uStar) • uStar := by
        unfold stereoMap
        rw [huStar_null, zero_smul, sub_zero]
      rw [heq]
      exact hU_cone _ (by linarith) uStar huStar_mem
    obtain ⟨x₀, hx₀U, hx₀pos⟩ := hdense.exists_mem_open hS_open ⟨uStar, huStar_S⟩
    -- Define rational isotropic u = (2 * Q p x₀) • x₀ - (Q x₀ x₀) • p
    let u : V := (2 * Q p x₀) • x₀ - (Q x₀ x₀) • p
    have hu_iso : Q u u = 0 := by
      simp only [u, BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left,
        BilinForm.smul_right, hp_iso, hQ.eq x₀ p]
      ring
    have hqsmul : ∀ (q : ℚ) (v : V), F (ι (q • v)) = (q : ℝ) • F (ι v) := by
      intro q v
      rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul]
    have hFu_eq : F (ι u) = stereoMap (F (ι p)) (F (ι x₀)) := by
      simp only [u, stereoMap, map_sub, hqsmul, Rat.cast_mul, Rat.cast_ofNat, ← hcompat]
      rfl
    have hQpx₀_pos : (0 : ℝ) < (Q p x₀ : ℝ) := by rw [← hcompat]; exact hx₀pos
    have hQpu_pos : (0 : ℝ) < (Q p u : ℝ) := by
      have hpu : Q p u = 2 * (Q p x₀) ^ 2 := by
        simp only [u, BilinForm.sub_right, BilinForm.smul_right, hp_iso]
        ring
      rw [hpu]
      push_cast
      nlinarith
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, map_zero, Rat.cast_zero] at hQpu_pos
      linarith
    have hFu_null : HGM.Lorentz.quadratic (F (ι u)) = 0 := by
      change HGM.Lorentz.pairing (F (ι u)) (F (ι u)) = 0
      rw [hcompat, hu_iso, Rat.cast_zero]
    have hFu_fut : F (ι u) ∈ HGM.Lorentz.futureCone := by
      rcases (HGM.Lorentz.quadratic_nonneg_iff (F (ι u))).mp hFu_null.ge with hfut | hneg
      · exact hfut
      · exfalso
        have hnn := HGM.Lorentz.pairing_nonneg hp_fut hneg
        rw [HGM.Lorentz.pairing_neg_right, hcompat] at hnn
        linarith
    exact ⟨u, hu_ne, hu_iso, hFu_eq ▸ hx₀U, hFu_fut, hι_ne u hu_ne⟩

/-- Core Eichler construction: given an open positive cone `U` meeting the future null cone and
any rational future-timelike vector `e₀`, there exists an integral Eichler automorphism
`g ∈ O(Q)(Λ)` (explicitly `eichlerLinearEquiv Q hQ u w`) and `K ≥ 1` such that
`F (ι ((g^k) e₀)) ∈ U` for every `k ≥ K`. -/
private theorem exists_eichler_into_collar
    {m : ℕ} (hm : 1 ≤ m)
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim : 5 ≤ Module.finrank ℚ V)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (ι : V →ₗ[ℚ] VR)
    (F : VR ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
    (hcompat : ∀ x y : V, HGM.Lorentz.pairing (F (ι x)) (F (ι y)) = (Q x y : ℝ))
    (hdense : DenseRange (fun x : V => F (ι x)))
    (U : Set (ℝ × EuclideanSpace ℝ (Fin m)))
    (hU_open : IsOpen U)
    (hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U)
    (uStar : ℝ × EuclideanSpace ℝ (Fin m))
    (huStar_mem : uStar ∈ U) (huStar_ne : uStar ≠ 0)
    (huStar_fut : uStar ∈ HGM.Lorentz.futureCone)
    (huStar_null : HGM.Lorentz.quadratic uStar = 0)
    (e₀ : V) (he₀_timelike : ‖(F (ι e₀)).2‖ < (F (ι e₀)).1) :
    ∃ (u w : V) (hu_iso : Q u u = 0) (hw_ort : Q u w = 0)
      (_ : HGM.eichlerLinearEquiv Q hQ u w hu_iso hw_ort ∈ HGM.integralFormGroup Q Λ)
      (K : ℕ),
      1 ≤ K ∧ Q w w < 0 ∧ 0 < Q e₀ u ∧ F (ι u) ∈ HGM.Lorentz.futureCone ∧
      ∀ k : ℕ, K ≤ k → F (ι (((HGM.eichlerLinearEquiv Q hQ u w hu_iso hw_ort) ^ k) e₀)) ∈ U := by
  -- Step 1: Find a nonzero rational isotropic vector u₀ with F (ι u₀) ∈ U ∩ futureCone
  obtain ⟨u₀, hu₀_ne, hu₀_iso, hFu₀_U, hFu₀_fut, hFu₀_ne⟩ :=
    exists_rational_isotropic_in_cone hm Q hQ hnd hdim ι F hcompat hdense U hU_open hU_cone
      uStar huStar_mem huStar_ne huStar_fut huStar_null
  -- Clear denominator with a POSITIVE integer so F (ι u) stays in U ∩ futureCone
  obtain ⟨n0, hn0_ne, hn0_mem⟩ :=
    HGM.exists_int_smul_mem_of_mem_span Λ u₀ (by rw [hspan]; trivial)
  let n : ℤ := |n0|
  have hn_pos : (0 : ℤ) < n := abs_pos.mpr hn0_ne
  have hn_posR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
  have hn_posQ : (0 : ℚ) < (n : ℚ) := Int.cast_pos.mpr hn_pos
  let u : V := (n : ℚ) • u₀
  have hu_Λ : u ∈ Λ := by
    rcases le_or_gt 0 n0 with hge | hlt
    · have : n = n0 := abs_of_nonneg hge
      rwa [show u = (n0 : ℚ) • u₀ by simp [u, this]]
    · have : n = -n0 := abs_of_neg hlt
      have hneg : (-n0 : ℚ) • u₀ = -((n0 : ℚ) • u₀) := by simp [neg_smul]
      rw [show u = -((n0 : ℚ) • u₀) by simp [u, this, hneg]]
      exact Λ.neg_mem hn0_mem
  have hu_ne : u ≠ 0 := smul_ne_zero hn_posQ.ne' hu₀_ne
  have hu_iso : Q u u = 0 := by simp [u, hu₀_iso]
  have hqsmul : ∀ (q : ℚ) (v : V), F (ι (q • v)) = (q : ℝ) • F (ι v) := by
    intro q v
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul]
  have hFu_eq : F (ι u) = (n : ℝ) • F (ι u₀) := by
    simp only [u, hqsmul, Rat.cast_intCast]
  have hFu_U : F (ι u) ∈ U := hFu_eq ▸ hU_cone (n : ℝ) hn_posR _ hFu₀_U
  have hFu_fut : F (ι u) ∈ HGM.Lorentz.futureCone :=
    hFu_eq ▸ HGM.Lorentz.futureCone.smul_mem hn_posR.le hFu₀_fut
  have hFu_ne : F (ι u) ≠ 0 := hFu_eq ▸ smul_ne_zero hn_posR.ne' hFu₀_ne
  have hFu_null : HGM.Lorentz.quadratic (F (ι u)) = 0 := by
    change HGM.Lorentz.pairing (F (ι u)) (F (ι u)) = 0
    rw [hcompat, hu_iso, Rat.cast_zero]
  -- Step 2: Find a rational vector w₀ ∈ Λ orthogonal to u and linearly independent of u
  obtain ⟨w₁, w₂, hw₁_ort, _, hlin3⟩ :=
    HGM.exists_three_independent_perpendicular Q (by omega : 4 ≤ Module.finrank ℚ V) u hu_ne
  obtain ⟨nw, hnw_ne, hnw_mem⟩ :=
    HGM.exists_int_smul_mem_of_mem_span Λ w₁ (by rw [hspan]; trivial)
  let w₀ : V := (nw : ℚ) • w₁
  have hw₀_Λ : w₀ ∈ Λ := hnw_mem
  have hw₀_ort : Q u w₀ = 0 := by simp [w₀, hw₁_ort]
  have hw₀_neg : Q w₀ w₀ < 0 := by
    have hpair0 : HGM.Lorentz.pairing (F (ι u)) (F (ι w₀)) = 0 := by
      rw [hcompat, hw₀_ort, Rat.cast_zero]
    have ⟨hle, heq0⟩ := quadratic_nonpos_of_pairing_null_zero hFu_fut hFu_ne hFu_null hpair0
    have hleQ : Q w₀ w₀ ≤ 0 := by
      have h1 : (Q w₀ w₀ : ℝ) ≤ 0 := by rw [← hcompat]; exact hle
      exact_mod_cast h1
    apply lt_of_le_of_ne hleQ
    intro hzero
    have hzeroR : HGM.Lorentz.quadratic (F (ι w₀)) = 0 := by
      change HGM.Lorentz.pairing (F (ι w₀)) (F (ι w₀)) = 0
      rw [hcompat, hzero, Rat.cast_zero]
    obtain ⟨c, hc⟩ := heq0 hzeroR
    obtain ⟨x, hx⟩ : ∃ x : V, Q u x ≠ 0 := by
      by_contra! hall; exact hu_ne (hnd.1 u hall)
    let cq : ℚ := Q w₀ x / Q u x
    have hcq_eq : (cq : ℝ) = c := by
      have h1 : (Q w₀ x : ℝ) = c * (Q u x : ℝ) := by
        rw [← hcompat, ← hcompat, hc]
        unfold HGM.Lorentz.pairing
        simp [inner_smul_left]
        ring
      have hxR : (Q u x : ℝ) ≠ 0 := by exact_mod_cast hx
      have : (cq : ℝ) = (Q w₀ x : ℝ) / (Q u x : ℝ) := by simp [cq]
      rw [this, h1, mul_div_cancel_right₀ _ hxR]
    have hw₀_eq : w₀ = cq • u := by
      apply sub_eq_zero.mp
      apply hnd.1
      intro y
      have hy : (Q (w₀ - cq • u) y : ℝ) = 0 := by
        rw [← hcompat, map_sub, map_sub, hc, hqsmul cq u, hcq_eq, sub_self]
        simp [HGM.Lorentz.pairing]
      exact_mod_cast hy
    have hcomb : (-cq) • u + (nw : ℚ) • w₁ + (0 : ℚ) • w₂ = 0 := by
      calc
        (-cq) • u + (nw : ℚ) • w₁ + (0 : ℚ) • w₂ = w₀ - cq • u := by simp [w₀]; module
        _ = 0 := sub_eq_zero.mpr hw₀_eq
    have hnw0 := (hlin3 (-cq) (nw : ℚ) 0 hcomb).2.1
    exact (Int.cast_ne_zero.mpr hnw_ne) hnw0
  -- Step 3: Build integral Eichler automorphism g ∈ O(Q)(Λ)
  obtain ⟨mDen, hmDen_ne, hint⟩ := HGM.fg_bilinear_common_denominator Q Λ hfg
  let scale : ℚ := ((2 * mDen ^ 2 : ℤ) : ℚ)
  have hscale_ne : scale ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero 2 hmDen_ne))
  let w : V := scale • w₀
  have hw_ort : Q u w = 0 := by simp [w, hw₀_ort]
  have hw_neg : Q w w < 0 := by
    simp only [w, BilinForm.smul_left, BilinForm.smul_right]
    have hsq : 0 < scale * scale := mul_self_pos.mpr hscale_ne
    nlinarith
  let g_lin : V ≃ₗ[ℚ] V := HGM.eichlerLinearEquiv Q hQ u w hu_iso hw_ort
  have hg_mem : g_lin ∈ HGM.integralFormGroup Q Λ :=
    HGM.eichler_mem_integralFormGroup Q hQ Λ mDen hint u w₀ hu_Λ hw₀_Λ hu_iso hw₀_ort
  have hQeu_posR : 0 < (Q e₀ u : ℝ) := by
    rw [← hcompat]
    exact pairing_pos_of_future_timelike_null he₀_timelike hFu_fut hFu_ne
  have hQeu_posQ : 0 < Q e₀ u := by exact_mod_cast hQeu_posR
  -- Step 4: Show F (ι ((g_lin ^ k) e₀)) ∈ U for all sufficiently large k
  let c_lead : ℝ := -((1 / 2 : ℝ) * (Q w w : ℝ) * (Q e₀ u : ℝ))
  have hc_pos : 0 < c_lead := by
    have hwwR : (Q w w : ℝ) < 0 := by exact_mod_cast hw_neg
    dsimp [c_lead]
    nlinarith
  let v_lin : ℝ × EuclideanSpace ℝ (Fin m) :=
    (Q e₀ u : ℝ) • F (ι w) - (Q e₀ w : ℝ) • F (ι u)
  have hpow_formula : ∀ k : ℕ,
      F (ι ((g_lin ^ k) e₀)) =
        F (ι e₀) + (k : ℝ) • v_lin + (c_lead * (k : ℝ) ^ 2) • F (ι u) := by
    intro k
    have h1 : (g_lin ^ k) e₀ = HGM.eichler Q u ((k : ℚ) • w) e₀ :=
      HGM.eichlerLinearEquiv_pow_apply Q hQ u w hu_iso hw_ort k e₀
    rw [h1]
    unfold HGM.eichler
    simp only [BilinForm.smul_left, BilinForm.smul_right, map_sub, map_add, hqsmul,
      Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, v_lin, c_lead]
    module
  have htend : Tendsto
      (fun k : ℕ => (c_lead * (k : ℝ) ^ 2)⁻¹ • F (ι ((g_lin ^ k) e₀)))
      atTop (𝓝 (F (ι u))) := by
    have hinv_k : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv_k2 : Tendsto (fun k : ℕ => (c_lead * (k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ => c_lead⁻¹ * (((k : ℝ))⁻¹ * ((k : ℝ))⁻¹)) atTop
          (𝓝 (c_lead⁻¹ * (0 * 0))) :=
        tendsto_const_nhds.mul (hinv_k.mul hinv_k)
      simp only [mul_zero] at hmul
      refine hmul.congr (fun k => ?_)
      rw [mul_inv, sq, mul_inv]
    have hlin_k : Tendsto (fun k : ℕ => (c_lead * (k : ℝ) ^ 2)⁻¹ * (k : ℝ)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ => c_lead⁻¹ * ((k : ℝ))⁻¹) atTop (𝓝 (c_lead⁻¹ * 0)) :=
        tendsto_const_nhds.mul hinv_k
      simp only [mul_zero] at hmul
      refine Filter.Tendsto.congr' ?_ hmul
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hc_pos.ne', hk0]
    have hsum : Tendsto
        (fun k : ℕ =>
          (c_lead * (k : ℝ) ^ 2)⁻¹ • F (ι e₀) +
          ((c_lead * (k : ℝ) ^ 2)⁻¹ * (k : ℝ)) • v_lin +
          (1 : ℝ) • F (ι u))
        atTop (𝓝 ((0 : ℝ) • F (ι e₀) + (0 : ℝ) • v_lin + (1 : ℝ) • F (ι u))) :=
      ((hinv_k2.smul_const _).add (hlin_k.smul_const _)).add tendsto_const_nhds
    simp only [zero_smul, zero_add, one_smul] at hsum
    refine Filter.Tendsto.congr' ?_ hsum
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hck0 : c_lead * (k : ℝ) ^ 2 ≠ 0 := mul_ne_zero hc_pos.ne' (pow_ne_zero 2 hk0)
    rw [hpow_formula k, smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hck0, one_smul]
  have hevent : ∀ᶠ k : ℕ in atTop,
      (c_lead * (k : ℝ) ^ 2)⁻¹ • F (ι ((g_lin ^ k) e₀)) ∈ U :=
    htend.eventually (hU_open.mem_nhds hFu_U)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hevent
  let K : ℕ := max K0 1
  have hmemU : ∀ k : ℕ, K ≤ k → F (ι ((g_lin ^ k) e₀)) ∈ U := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_right K0 1).trans hk
    have hck_pos : 0 < c_lead * (k : ℝ) ^ 2 :=
      mul_pos hc_pos (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
    have h1 := hU_cone (c_lead * (k : ℝ) ^ 2) hck_pos _ (hK0 k ((le_max_left K0 1).trans hk))
    rwa [smul_smul, mul_inv_cancel₀ hck_pos.ne', one_smul] at h1
  exact ⟨u, w, hu_iso, hw_ort, hg_mem, K, le_max_right K0 1, hw_neg, hQeu_posQ, hFu_fut, hmemU⟩

/-- **Collar-to-thinness theorem (unconditional replacement for Borel--Harish-Chandra)**:
Let `(V, Q)` be a rational Lorentzian space of dimension `≥ 5` with full finitely generated
lattice `Λ`, real Lorentz normal form `F : VR ≃ₗ[ℝ] (ℝ × ℝ^m)` compatible with `ι : V →ₗ[ℚ] VR`,
and scalar-extension homomorphism `extR : GL(V) →* GL(VR)`.
If a subgroup `Γ ≤ O(Q)(Λ)` has finite overlap on an open cone `U` meeting the future null cone,
then `[O(Q)(Λ) : Γ] = ∞` (`Γ.index = 0`). -/
theorem collar_index_eq_zero
    {m : ℕ} (hm : 1 ≤ m)
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim : 5 ≤ Module.finrank ℚ V)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (ι : V →ₗ[ℚ] VR)
    (F : VR ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
    (hcompat : ∀ x y : V, HGM.Lorentz.pairing (F (ι x)) (F (ι y)) = (Q x y : ℝ))
    (hdense : DenseRange (fun x : V => F (ι x)))
    (extR : (V ≃ₗ[ℚ] V) →* (VR ≃ₗ[ℝ] VR))
    (hext : ∀ (g : V ≃ₗ[ℚ] V) (x : V), extR g (ι x) = ι (g x))
    (U : Set (ℝ × EuclideanSpace ℝ (Fin m)))
    (hU_open : IsOpen U)
    (hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U)
    (uStar : ℝ × EuclideanSpace ℝ (Fin m))
    (huStar_mem : uStar ∈ U) (huStar_ne : uStar ≠ 0)
    (huStar_fut : uStar ∈ HGM.Lorentz.futureCone)
    (huStar_null : HGM.Lorentz.quadratic uStar = 0)
    (Γ : Subgroup (HGM.integralFormGroup Q Λ))
    (hoverlap : ∀ x₀ : ℝ × EuclideanSpace ℝ (Fin m),
      x₀ ∈ U → ‖x₀.2‖ < x₀.1 →
      Set.Finite {g : Γ | F (extR g.val.val (F.symm x₀)) ∈ U}) :
    Γ.index = 0 := by
  obtain ⟨e₀, he₀_timelike⟩ : ∃ e₀ : V, ‖(F (ι e₀)).2‖ < (F (ι e₀)).1 := by
    have hopen : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin m) | ‖z.2‖ < z.1} :=
      isOpen_lt continuous_snd.norm continuous_fst
    have hne : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈
        {z : ℝ × EuclideanSpace ℝ (Fin m) | ‖z.2‖ < z.1} := by simp
    exact hdense.exists_mem_open hopen ⟨_, hne⟩
  obtain ⟨u, w, hu_iso, hw_ort, hg_mem, K, _, hw_neg, hQeu_posQ, hFu_fut, hmemU⟩ :=
    exists_eichler_into_collar hm Q hQ hnd hdim Λ hfg hspan ι F hcompat hdense
      U hU_open hU_cone uStar huStar_mem huStar_ne huStar_fut huStar_null e₀ he₀_timelike
  let g_lin : V ≃ₗ[ℚ] V := HGM.eichlerLinearEquiv Q hQ u w hu_iso hw_ort
  let g : HGM.integralFormGroup Q Λ := ⟨g_lin, hg_mem⟩
  have hQeu_posR : 0 < (Q e₀ u : ℝ) := by exact_mod_cast hQeu_posQ
  have hQee_posR : 0 < (Q e₀ e₀ : ℝ) := by
    rw [← hcompat]
    change 0 < HGM.Lorentz.quadratic (F (ι e₀))
    rw [HGM.Lorentz.quadratic_eq]
    nlinarith [norm_nonneg (F (ι e₀)).2]
  by_contra hfin
  obtain ⟨d, hd_pos, _, hgd_mem⟩ := Γ.exists_pow_mem_of_index_ne_zero hfin g
  let x₀ : ℝ × EuclideanSpace ℝ (Fin m) := F (ι ((g_lin ^ (d * K)) e₀))
  have hx₀_U : x₀ ∈ U := hmemU (d * K) (Nat.le_mul_of_pos_left K hd_pos)
  have hx₀_timelike : ‖x₀.2‖ < x₀.1 := by
    have hq : 0 < HGM.Lorentz.quadratic x₀ := by
      change 0 < HGM.Lorentz.pairing (F (ι ((g_lin ^ (d * K)) e₀))) (F (ι ((g_lin ^ (d * K)) e₀)))
      rw [hcompat]
      have hpres : Q ((g_lin ^ (d * K)) e₀) ((g_lin ^ (d * K)) e₀) = Q e₀ e₀ := by
        have hmem : g_lin ^ (d * K) ∈ HGM.integralFormGroup Q Λ :=
          (HGM.integralFormGroup Q Λ).pow_mem hg_mem (d * K)
        exact hmem.1 e₀ e₀
      rw [hpres]
      exact hQee_posR
    have hp : 0 < HGM.Lorentz.pairing x₀ (F (ι u)) := by
      rw [hcompat, HGM.eichlerLinearEquiv_pow_apply,
        HGM.eichler_pair_u Q u _ e₀ hu_iso (by rw [hQ.eq]; simp [hw_ort])]
      exact hQeu_posR
    exact future_timelike_of_quadratic_pos_pairing_pos hq hFu_fut hp
  let seq : ℕ → Γ := fun j => ⟨g ^ (d * j), by rw [pow_mul]; exact Γ.pow_mem hgd_mem j⟩
  have hseq_mem : ∀ j : ℕ, seq j ∈ {γ : Γ | F (extR γ.val.val (F.symm x₀)) ∈ U} := by
    intro j
    change F (extR (g_lin ^ (d * j)) (F.symm (F (ι ((g_lin ^ (d * K)) e₀))))) ∈ U
    rw [F.symm_apply_apply, hext]
    have hmul : (g_lin ^ (d * j)) ((g_lin ^ (d * K)) e₀) = (g_lin ^ (d * (j + K))) e₀ := by
      rw [← LinearEquiv.mul_apply, ← pow_add, mul_add]
    rw [hmul]
    exact hmemU (d * (j + K)) (by nlinarith)
  have hseq_inj : Function.Injective seq := by
    intro j₁ j₂ heq
    have hlin_eq : g_lin ^ (d * j₁) = g_lin ^ (d * j₂) :=
      congrArg (fun γ : Γ => γ.val.val) heq
    have hpair_eq := congrArg (fun h : V ≃ₗ[ℚ] V => Q e₀ (h e₀)) hlin_eq
    dsimp only at hpair_eq
    rw [HGM.eichlerLinearEquiv_pow_self_pair Q hQ u w e₀ hu_iso hw_ort,
      HGM.eichlerLinearEquiv_pow_self_pair Q hQ u w e₀ hu_iso hw_ort] at hpair_eq
    have hcoeff_neg : (1 / 2 : ℚ) * Q w w * (Q e₀ u) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hw_neg) (sq_pos_of_pos hQeu_posQ)
    have hsq_eq : ((d * j₁ : ℕ) : ℚ) ^ 2 = ((d * j₂ : ℕ) : ℚ) ^ 2 := by
      have hdiff : (((d * j₁ : ℕ) : ℚ) ^ 2 - ((d * j₂ : ℕ) : ℚ) ^ 2) *
          ((1 / 2 : ℚ) * Q w w * (Q e₀ u) ^ 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hcoeff_neg.ne)
    have hnat_sq : (d * j₁) ^ 2 = (d * j₂) ^ 2 := by exact_mod_cast hsq_eq
    have hmul_eq : d * j₁ = d * j₂ := Nat.pow_left_injective (by decide : 2 ≠ 0) hnat_sq
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq
  have hinf : Set.Infinite {γ : Γ | F (extR γ.val.val (F.symm x₀)) ∈ U} :=
    Set.infinite_of_injective_forall_mem hseq_inj hseq_mem
  exact hinf (hoverlap x₀ hx₀_U hx₀_timelike)

/-- **Orbit-avoiding-collar thinness theorem**: if a subgroup `Γ ≤ O(Q)(Λ)` has a single rational
future-timelike point `e₀` whose `Γ`-orbit never enters an open positive cone `U` meeting the
future null cone (e.g., an open half-space cut out by a hyperbolic mirror), then
`[O(Q)(Λ) : Γ] = ∞` (`Γ.index = 0`). -/
theorem orbit_avoids_collar_index_eq_zero
    {m : ℕ} (hm : 1 ≤ m)
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim : 5 ≤ Module.finrank ℚ V)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (ι : V →ₗ[ℚ] VR)
    (F : VR ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
    (hcompat : ∀ x y : V, HGM.Lorentz.pairing (F (ι x)) (F (ι y)) = (Q x y : ℝ))
    (hdense : DenseRange (fun x : V => F (ι x)))
    (extR : (V ≃ₗ[ℚ] V) →* (VR ≃ₗ[ℝ] VR))
    (hext : ∀ (g : V ≃ₗ[ℚ] V) (x : V), extR g (ι x) = ι (g x))
    (U : Set (ℝ × EuclideanSpace ℝ (Fin m)))
    (hU_open : IsOpen U)
    (hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U)
    (uStar : ℝ × EuclideanSpace ℝ (Fin m))
    (huStar_mem : uStar ∈ U) (huStar_ne : uStar ≠ 0)
    (huStar_fut : uStar ∈ HGM.Lorentz.futureCone)
    (huStar_null : HGM.Lorentz.quadratic uStar = 0)
    (Γ : Subgroup (HGM.integralFormGroup Q Λ))
    (e₀ : V) (he₀_timelike : ‖(F (ι e₀)).2‖ < (F (ι e₀)).1)
    (havoid : ∀ γ : Γ, F (extR γ.val.val (ι e₀)) ∉ U) :
    Γ.index = 0 := by
  obtain ⟨u, w, hu_iso, hw_ort, hg_mem, K, _, _, _, _, hmemU⟩ :=
    exists_eichler_into_collar hm Q hQ hnd hdim Λ hfg hspan ι F hcompat hdense
      U hU_open hU_cone uStar huStar_mem huStar_ne huStar_fut huStar_null e₀ he₀_timelike
  let g_lin : V ≃ₗ[ℚ] V := HGM.eichlerLinearEquiv Q hQ u w hu_iso hw_ort
  let g : HGM.integralFormGroup Q Λ := ⟨g_lin, hg_mem⟩
  by_contra hfin
  obtain ⟨d, hd_pos, _, hgd_mem⟩ := Γ.exists_pow_mem_of_index_ne_zero hfin g
  let γ : Γ := ⟨g ^ (d * K), by rw [pow_mul]; exact Γ.pow_mem hgd_mem K⟩
  have hmem : F (extR γ.val.val (ι e₀)) ∈ U := by
    change F (extR (g_lin ^ (d * K)) (ι e₀)) ∈ U
    rw [hext]
    exact hmemU (d * K) (Nat.le_mul_of_pos_left K hd_pos)
  exact havoid γ hmem

end MainTheorem

end HGM.Core.CollarThinness
