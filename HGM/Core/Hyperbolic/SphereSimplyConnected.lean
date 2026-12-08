import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Basic

/-!
# Elementary Simple Connectedness of Spheres `S^k` (`k ≥ 2`) and Compact Covering Maps

This module provides three completely self-contained topological building blocks used in the
unconditional proof of `EpsteinPetronioPoincare`:

1. **`sphere_simplyConnectedSpace`**: Every unit sphere `S = Metric.sphere (0 : E) 1` in a
   finite-dimensional real inner product space `E` with `3 ≤ Module.finrank ℝ E` is
   `SimplyConnectedSpace S` (proved elementarily by piecewise great-circle loop approximation,
   avoiding a finite union of 2-planes, and contracting via `stereographic`).
2. **`isCoveringMap_of_isLocalHomeomorph_of_compact`**: Every local homeomorphism `f : X → Y`
   from a compact Hausdorff space `X` to a Hausdorff space `Y` is a covering map (`IsCoveringMap f`).
3. **`homeomorph_of_isCoveringMap_simplyConnected`**: Every covering map `f : X → Y` from a
   nonempty connected space `X` to a simply-connected locally path-connected space `Y` is a
   homeomorphism (and in particular bijective).
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Metric Set Filter

namespace HGM.Core.SphereSimplyConnected

/-! ### 1. Finite union of proper subspaces cannot cover a real vector space -/

/-- Over `ℝ`, a finite family of proper subspaces cannot cover the ambient vector space. -/
lemma exists_notMem_finset_subspaces {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) (P : ι → Submodule ℝ E) (hprop : ∀ i ∈ s, P i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ s, v ∉ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hprop i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∈ P a
    · have hex_w : ∃ w : E, w ∉ P a := by
        by_contra hall; push_neg at hall
        apply hprop a (Finset.mem_insert_self a s)
        exact eq_top_iff.mpr fun x _ => hall x
      obtain ⟨w, hw⟩ := hex_w
      -- For each `i ∈ s`, at most one scalar `c : ℝ` satisfies `w + c • v ∈ P i`
      have huniq : ∀ i ∈ s, ∀ c₁ c₂ : ℝ, w + c₁ • v ∈ P i → w + c₂ • v ∈ P i → c₁ = c₂ := by
        intro i hi c₁ c₂ h1 h2
        by_contra hne
        have hsub : (c₁ - c₂) • v ∈ P i := by
          have : (c₁ - c₂) • v = (w + c₁ • v) - (w + c₂ • v) := by module
          rw [this]; exact (P i).sub_mem h1 h2
        have hv_mem : v ∈ P i := by
          have : v = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • v) := by
            rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
          rw [this]; exact (P i).smul_mem _ hsub
        exact hv i hi hv_mem
      let bad : Finset ℝ := s.biUnion fun i =>
        if h : ∃ c : ℝ, w + c • v ∈ P i then {Classical.choose h} else ∅
      obtain ⟨c, -, hc⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
      refine ⟨w + c • v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hia | his
      · subst hia
        intro hmem
        have : w ∈ P i := by
          have h1 : w = (w + c • v) - c • v := by module
          rw [h1]; exact (P i).sub_mem hmem ((P i).smul_mem c hva)
        exact hw this
      · intro hmem
        apply hc
        rw [Finset.mem_biUnion]
        refine ⟨i, his, ?_⟩
        have hex : ∃ c' : ℝ, w + c' • v ∈ P i := ⟨c, hmem⟩
        rw [dif_pos hex, Finset.mem_singleton]
        exact huniq i his c (Classical.choose hex) hmem (Classical.choose_spec hex)
    · refine ⟨v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hva
      · exact hv i his

/-! ### 2. Elementary proof of `SimplyConnectedSpace (Metric.sphere (0 : E) 1)` for `3 ≤ finrank ℝ E` -/

section SphereSC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalize a nonzero vector to the unit sphere. -/
private def normToSphere (v : E) (hv : v ≠ 0) : sphere (0 : E) 1 :=
  ⟨(‖v‖⁻¹) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private lemma normToSphere_of_mem (x : sphere (0 : E) 1) (hx : x.val ≠ 0) :
    normToSphere x.val hx = x := by
  ext
  simp [normToSphere, norm_eq_of_mem_sphere x]

private lemma norm_convex_pos_of_dist_lt_one {u v w : E}
    (hu : ‖u‖ = 1) (huv : ‖v - u‖ < 1) (huw : ‖w - u‖ < 1)
    {s θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - s) • v + s • ((1 - θ) • u + θ • w) ≠ 0 := by
  intro h0
  have hdiff : ((1 - s) • v + s • ((1 - θ) • u + θ • w)) - u =
      (1 - s) • (v - u) + (s * θ) • (w - u) := by module
  have hnorm_lt : ‖((1 - s) • v + s • ((1 - θ) • u + θ • w)) - u‖ < 1 := by
    rw [hdiff]
    calc
      ‖(1 - s) • (v - u) + (s * θ) • (w - u)‖
        ≤ ‖(1 - s) • (v - u)‖ + ‖(s * θ) • (w - u)‖ := norm_add_le _ _
      _ = (1 - s) * ‖v - u‖ + (s * θ) * ‖w - u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (mul_nonneg hs0 hθ0)]
      _ < 1 := by
          by_cases hs : s = 1
          · subst hs
            have : (1 * θ) * ‖w - u‖ ≤ 1 * ‖w - u‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            linarith
          · have h1s : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs)
            have h1 : (1 - s) * ‖v - u‖ < (1 - s) * 1 := mul_lt_mul_of_pos_left huv h1s
            have h2 : (s * θ) * ‖w - u‖ ≤ s * 1 := by
              have hst : s * θ ≤ s := by nlinarith
              calc (s * θ) * ‖w - u‖ ≤ s * ‖w - u‖ := mul_le_mul_of_nonneg_right hst (norm_nonneg _)
                _ ≤ s * 1 := mul_le_mul_of_nonneg_left (le_of_lt huw) hs0
            linarith
  rw [h0, zero_sub, norm_neg, hu] at hnorm_lt
  linarith

/-- Any two non-antipodal points on the unit sphere are joined by a normalized straight-line path. -/
private lemma joined_of_not_antipodal {x y : sphere (0 : E) 1} (hxy : x.val + y.val ≠ 0) :
    Joined x y := by
  have hnz : ∀ t : I, (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val ≠ 0 := by
    intro t h0
    have hnorm : ‖(1 - (t : ℝ)) • x.val‖ = ‖(t : ℝ) • y.val‖ := by
      have : (1 - (t : ℝ)) • x.val = -((t : ℝ) • y.val) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
      Real.norm_of_nonneg t.2.1, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y,
      mul_one, mul_one] at hnorm
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at h0
    have hhalf : (1 / 2 : ℝ) • (x.val + y.val) = 0 := by
      have : (1 / 2 : ℝ) • (x.val + y.val) = (1 - (1 / 2 : ℝ)) • x.val + (1 / 2 : ℝ) • y.val := by
        module
      rw [this, h0]
    exact hxy ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
  refine ⟨⟨⟨fun t => normToSphere ((1 - (t : ℝ)) • x.val + (t : ℝ) • y.val) (hnz t), ?_⟩, ?_, ?_⟩⟩
  · apply Continuous.subtype_mk
    have hraw : Continuous (fun t : I => (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val) := by
      fun_prop
    exact (continuous_norm.comp hraw |>.inv₀ (fun t => norm_ne_zero_iff.mpr (hnz t))).smul hraw
  · simp [normToSphere, norm_eq_of_mem_sphere x]
  · simp [normToSphere, norm_eq_of_mem_sphere y]

/-- The unit sphere in a real inner product space of dimension `≥ 2` is path-connected. -/
theorem sphere_pathConnectedSpace (hdim : 2 ≤ Module.finrank ℝ E) :
    PathConnectedSpace (sphere (0 : E) 1) := by
  have hex_nz : ∃ v : E, v ≠ 0 := by
    by_contra hall; push_neg at hall
    have hsub : Subsingleton E := ⟨fun a b => by rw [hall a, hall b]⟩
    have : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v₀, hv₀⟩ := hex_nz
  refine ⟨⟨normToSphere v₀ hv₀⟩, fun x y => ?_⟩
  by_cases hxy : x.val + y.val ≠ 0
  · exact joined_of_not_antipodal hxy
  · push_neg at hxy
    -- Pick a unit vector `z` not in `ℝ ∙ x.val`, hence neither `-x` nor `-y`!
    have hprop : (Submodule.span ℝ ({x.val} : Set E)) ≠ ⊤ := by
      intro htop
      have hle : Module.finrank ℝ (Submodule.span ℝ ({x.val} : Set E)) ≤ 1 :=
        finrank_span_le_card ({x.val} : Set E) |>.trans (by simp)
      rw [htop, finrank_top] at hle
      omega
    obtain ⟨w, hw⟩ := exists_notMem_finset_subspaces ({()} : Finset Unit)
      (fun _ => Submodule.span ℝ ({x.val} : Set E)) (fun _ _ => hprop)
    have hw_not : w ∉ Submodule.span ℝ ({x.val} : Set E) := hw () (Finset.mem_singleton_self ())
    have hw_ne : w ≠ 0 := fun h0 => hw_not (by rw [h0]; exact Submodule.zero_mem _)
    let z : sphere (0 : E) 1 := normToSphere w hw_ne
    have hxz : x.val + z.val ≠ 0 := by
      intro h0
      apply hw_not
      have hw_eq : w = (-‖w‖) • x.val := by
        have h1 : (‖w‖⁻¹) • w = -x.val := eq_neg_of_add_eq_zero_right h0
        calc w = ‖w‖ • ((‖w‖⁻¹) • w) := by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]
          _ = ‖w‖ • (-x.val) := by rw [h1]
          _ = (-‖w‖) • x.val := by module
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x.val))
    have hzy : z.val + y.val ≠ 0 := by
      intro h0
      have hyx : y.val = -x.val := eq_neg_of_add_eq_zero_right hxy
      rw [hyx] at h0
      apply hw_not
      have hw_eq : w = ‖w‖ • x.val := by
        have h1 : (‖w‖⁻¹) • w = x.val := by
          have : (‖w‖⁻¹) • w - x.val = 0 := by simpa [sub_eq_add_neg] using h0
          exact sub_eq_zero.mp this
        calc w = ‖w‖ • ((‖w‖⁻¹) • w) := by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]
          _ = ‖w‖ • x.val := by rw [h1]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x.val))
    exact (joined_of_not_antipodal hxz).trans (joined_of_not_antipodal hzy)

/-- **Elementary Simple Connectedness of `S^k` (`k ≥ 2`)**:
The unit sphere `Metric.sphere (0 : E) 1` in any finite-dimensional real inner product space `E`
with `3 ≤ Module.finrank ℝ E` is simply connected. -/
theorem sphere_simplyConnectedSpace [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨sphere_pathConnectedSpace (by omega), fun x γ => ?_⟩
  -- Step 1: Uniform continuity of `γ` on compact `I` gives mesh `1 / N` with oscillation `< 1`
  have huc : UniformContinuous (fun t : I => (γ t).val) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN1 : 1 ≤ N := by
    by_contra h0; have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ_pos]
  have hNpos : (0 : ℝ) < N := by positivity
  have hinv_lt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  have hosc : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) → ‖(γ s).val - (γ t).val‖ < 1 := by
    intro s t hst
    have hdist : dist s t < δ := by
      change |(s : ℝ) - (t : ℝ)| < δ
      exact lt_of_le_of_lt hst hinv_lt
    simpa [dist_eq_norm] using hδ hdist
  -- Subdivision grid points `t_i = i / N` (`0 ≤ i ≤ N`) and vertices `u_i = γ(t_i)`
  let tPt : Fin (N + 1) → I := fun i =>
    ⟨(i.val : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  let u : Fin (N + 1) → E := fun i => (γ (tPt i)).val
  -- Piecewise linear interpolation `L : I → E` between `u_i` and `u_{i+1}`
  -- Define via `idx(t) = min (⌊N * t⌋) (N - 1)`
  let L : I → E := fun t =>
    let k := min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1)
    let θ : ℝ := (N : ℝ) * (t : ℝ) - (k : ℝ)
    (1 - θ) • u ⟨k, by omega⟩ + θ • u ⟨k + 1, by omega⟩
  have hL_on_seg : ∀ (i : Fin N) (t : I),
      (i.val : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / N →
      L t = (1 - ((N : ℝ) * (t : ℝ) - i.val)) • u ⟨i.val, by omega⟩ +
            ((N : ℝ) * (t : ℝ) - i.val) • u ⟨i.val + 1, by omega⟩ := by
    intro i t hlo hhi
    have hNt_lo : (i.val : ℝ) ≤ (N : ℝ) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlo hNpos.le
      rwa [mul_div_cancel₀ _ hNpos.ne'] at this
    have hNt_hi : (N : ℝ) * (t : ℝ) ≤ (i.val + 1 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hhi hNpos.le
      rwa [mul_div_cancel₀ _ hNpos.ne'] at this
    by_cases heq : (N : ℝ) * (t : ℝ) = ((i.val + 1 : ℕ) : ℝ)
    · -- Right endpoint of segment `i`: either `i.val + 1 = N` (clamped to `N - 1`) or `floor = i.val + 1`
      by_cases hlast : i.val + 1 = N
      · have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = N := by
          rw [heq, hlast, Nat.floor_natCast]
        have hmin : min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1) = i.val := by rw [hfl]; omega
        simp only [L, hmin]
      · have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = i.val + 1 := by rw [heq, Nat.floor_natCast]
        have hmin : min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1) = i.val + 1 := by rw [hfl]; omega
        dsimp only [L]
        simp_rw [hmin]
        have h2 : (((i.val + 1 : ℕ) : ℝ) - (i.val : ℝ)) = 1 := by push_cast; ring
        simp only [heq, sub_self, sub_zero, one_smul, zero_smul, add_zero, h2, zero_add]
    · have hlt : (N : ℝ) * (t : ℝ) < (i.val + 1 : ℕ) := lt_of_le_of_ne hNt_hi heq
      have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = i.val := by
        rw [Nat.floor_eq_iff (mul_nonneg hNpos.le t.2.1)]
        exact ⟨hNt_lo, by simpa using hlt⟩
      have hmin : min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1) = i.val := by rw [hfl]; omega
      dsimp only [L]
      simp_rw [hmin]
  -- Continuity of `L` via finite closed cover of `I` by the `N` subintervals
  have hL_cont : Continuous L := by
    let seg : Fin N → Set I := fun i =>
      {t : I | (i.val : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / N}
    have hcov : (⋃ i : Fin N, seg i) = Set.univ := by
      ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      let k := min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1)
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hNpos]
        dsimp only
        have hk_le : k ≤ Nat.floor ((N : ℝ) * (t : ℝ)) := min_le_left _ _
        calc (k : ℝ) ≤ (Nat.floor ((N : ℝ) * (t : ℝ)) : ℝ) := by exact_mod_cast hk_le
          _ ≤ (N : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hNpos.le t.2.1)
          _ = (t : ℝ) * (N : ℝ) := mul_comm _ _
      · rw [le_div_iff₀ hNpos]
        dsimp only
        by_cases hlt : Nat.floor ((N : ℝ) * (t : ℝ)) ≤ N - 1
        · have hk : k = Nat.floor ((N : ℝ) * (t : ℝ)) := min_eq_left hlt
          rw [hk, mul_comm]; push_cast
          exact le_of_lt (Nat.lt_floor_add_one _)
        · have hk : k = N - 1 := min_eq_right (by omega)
          have h1 : ((k + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show k + 1 = N by omega)
          rw [h1, mul_comm]
          exact mul_le_of_le_one_right hNpos.le t.2.2
    have hclosed : ∀ i : Fin N, IsClosed (seg i) := fun i =>
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hcont_seg : ∀ i : Fin N, ContinuousOn L (seg i) := fun i => by
      have hcont_aff : Continuous (fun t : I =>
          (1 - ((N : ℝ) * (t : ℝ) - i.val)) • u ⟨i.val, by omega⟩ +
          ((N : ℝ) * (t : ℝ) - i.val) • u ⟨i.val + 1, by omega⟩) := by fun_prop
      exact hcont_aff.continuousOn.congr fun t ht => hL_on_seg i t ht.1 ht.2
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : L ⁻¹' C = ⋃ i : Fin N, (seg i ∩ L ⁻¹' C) := by
      rw [← Set.iUnion_inter, hcov, Set.univ_inter]
    rw [hpre]
    exact isClosed_iUnion_of_finite fun i => (hcont_seg i).preimage_isClosed_of_isClosed (hclosed i) hC
  -- Nonvanishing of straight-line homotopy `p(s, t) = (1 - s) • γ(t) + s • L(t)`
  have hp_nz : ∀ (s t : I), (1 - (s : ℝ)) • (γ t).val + (s : ℝ) • L t ≠ 0 := by
    intro s t
    -- Find segment `i : Fin N` containing `t`
    let k := min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1)
    let i : Fin N := ⟨k, by omega⟩
    have hlo : (i.val : ℝ) / N ≤ (t : ℝ) := by
      rw [div_le_iff₀ hNpos]
      dsimp only [i]
      have hk_le : k ≤ Nat.floor ((N : ℝ) * (t : ℝ)) := min_le_left _ _
      calc (k : ℝ) ≤ (Nat.floor ((N : ℝ) * (t : ℝ)) : ℝ) := by exact_mod_cast hk_le
        _ ≤ (N : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hNpos.le t.2.1)
        _ = (t : ℝ) * (N : ℝ) := mul_comm _ _
    have hhi : (t : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / N := by
      rw [le_div_iff₀ hNpos]
      dsimp only [i]
      by_cases hlt : Nat.floor ((N : ℝ) * (t : ℝ)) ≤ N - 1
      · have hk : k = Nat.floor ((N : ℝ) * (t : ℝ)) := min_eq_left hlt
        rw [hk, mul_comm]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
      · have hk : k = N - 1 := min_eq_right (by omega)
        have h1 : ((k + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show k + 1 = N by omega)
        rw [h1, mul_comm]; exact mul_le_of_le_one_right hNpos.le t.2.2
    rw [hL_on_seg i t hlo hhi]
    have hθ0 : 0 ≤ (N : ℝ) * (t : ℝ) - i.val := by
      have := mul_le_mul_of_nonneg_left hlo hNpos.le
      rw [mul_div_cancel₀ _ hNpos.ne'] at this; linarith
    have hθ1 : (N : ℝ) * (t : ℝ) - i.val ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hhi hNpos.le
      rw [mul_div_cancel₀ _ hNpos.ne'] at this; push_cast at this; linarith
    have hd1 : ‖(γ t).val - u ⟨i.val, by omega⟩‖ < 1 := by
      apply hosc t (tPt ⟨i.val, by omega⟩)
      rw [abs_le]; constructor
      · dsimp [tPt]; linarith [div_pos zero_lt_one hNpos]
      · dsimp [tPt]; push_cast at hhi; linarith [show ((i.val : ℝ) + 1) / N - (i.val : ℝ) / N = 1 / N by ring]
    have hd2 : ‖u ⟨i.val + 1, by omega⟩ - u ⟨i.val, by omega⟩‖ < 1 := by
      apply hosc (tPt ⟨i.val + 1, by omega⟩) (tPt ⟨i.val, by omega⟩)
      dsimp [tPt]
      have hdiff : ((i.val + 1 : ℕ) : ℝ) / N - (i.val : ℝ) / N = 1 / N := by push_cast; ring
      rw [hdiff, abs_of_nonneg (div_nonneg zero_le_one hNpos.le)]
    exact norm_convex_pos_of_dist_lt_one (norm_eq_of_mem_sphere (γ (tPt ⟨i.val, by omega⟩)))
      hd1 hd2 s.2.1 s.2.2 hθ0 hθ1
  -- Build piecewise great-circle loop `γ' : Path x x`
  have hL0 : L 0 = x.val := by
    have h := hL_on_seg ⟨0, by omega⟩ 0 (by simp) (by positivity)
    simpa [u, tPt, γ.source] using h
  have hL1 : L 1 = x.val := by
    have h := hL_on_seg ⟨N - 1, by omega⟩ 1
      (by
        rw [div_le_iff₀ hNpos]
        simp only [Set.Icc.coe_one, one_mul]
        exact_mod_cast (show N - 1 ≤ N by omega))
      (by
        simp only [Set.Icc.coe_one]
        have h1 : ((N - 1 + 1 : ℕ) : ℝ) = N := by exact_mod_cast (show N - 1 + 1 = N by omega)
        rw [h1, div_self hNpos.ne'])
    simp only [Set.Icc.coe_one] at h
    have h1 : (N : ℝ) * 1 - ((N - 1 : ℕ) : ℝ) = 1 := by
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1, Nat.cast_one]
      linarith
    have hNidx : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = ⟨N, by omega⟩ := Fin.ext (by dsimp; omega)
    have ht1 : tPt ⟨N, by omega⟩ = 1 := Subtype.ext (by simp [tPt, div_self hNpos.ne'])
    rw [h, h1, sub_self, zero_smul, one_smul, zero_add, hNidx]
    change (γ (tPt ⟨N, by omega⟩)).val = x.val
    rw [ht1, γ.target]
  have hL_nz : ∀ t : I, L t ≠ 0 := fun t => by
    have h := hp_nz 1 t
    simpa using h
  let γ' : Path x x :=
    { toFun := fun t => normToSphere (L t) (hL_nz t)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_norm.comp hL_cont |>.inv₀ (fun t => norm_ne_zero_iff.mpr (hL_nz t))).smul hL_cont
      source' := by
        simp only [normToSphere, hL0]; exact normToSphere_of_mem x (ne_zero_of_mem_unit_sphere x)
      target' := by
        simp only [normToSphere, hL1]; exact normToSphere_of_mem x (ne_zero_of_mem_unit_sphere x) }
  -- Homotopy 1: `γ` is homotopic rel endpoints to `γ'`
  have hhom1 : Path.Homotopic γ γ' := by
    refine ⟨{
      toFun := fun p => normToSphere ((1 - (p.1 : ℝ)) • (γ p.2).val + (p.1 : ℝ) • L p.2) (hp_nz p.1 p.2)
      continuous_toFun := by
        apply Continuous.subtype_mk
        have hraw : Continuous (fun p : I × I => (1 - (p.1 : ℝ)) • (γ p.2).val + (p.1 : ℝ) • L p.2) := by
          have h1 : Continuous (fun p : I × I => (γ p.2).val) :=
            (continuous_subtype_val.comp γ.continuous).comp continuous_snd
          have h2 : Continuous (fun p : I × I => L p.2) := hL_cont.comp continuous_snd
          have h3 : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
          exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
        exact (continuous_norm.comp hraw |>.inv₀ (fun p => norm_ne_zero_iff.mpr (hp_nz p.1 p.2))).smul hraw
      map_zero_left := fun t => by
        simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact normToSphere_of_mem (γ t) (ne_zero_of_mem_unit_sphere (γ t))
      map_one_left := fun t => by
        simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]; rfl
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change normToSphere ((1 - (s : ℝ)) • (γ 0).val + (s : ℝ) • L 0) (hp_nz s 0) = γ 0
          simp only [γ.source, hL0]
          have hsum : (1 - (s : ℝ)) • x.val + (s : ℝ) • x.val = x.val := by module
          simp only [hsum]; exact normToSphere_of_mem x (ne_zero_of_mem_unit_sphere x)
        · change normToSphere ((1 - (s : ℝ)) • (γ 1).val + (s : ℝ) • L 1) (hp_nz s 1) = γ 1
          simp only [γ.target, hL1]
          have hsum : (1 - (s : ℝ)) • x.val + (s : ℝ) • x.val = x.val := by module
          simp only [hsum]; exact normToSphere_of_mem x (ne_zero_of_mem_unit_sphere x)
    }⟩
  -- Step 2: Find a point `q ∈ sphere 0 1` avoiding the `N` 2-planes containing `range γ'`!
  classical
  let P : Fin N → Submodule ℝ E := fun i =>
    Submodule.span ℝ ({u ⟨i.val, by omega⟩, u ⟨i.val + 1, by omega⟩} : Set E)
  have hP_prop : ∀ i ∈ (Finset.univ : Finset (Fin N)), P i ≠ ⊤ := fun i _ htop => by
    have hle : Module.finrank ℝ (P i) ≤ 2 := by
      dsimp only [P]
      refine (finrank_span_le_card ({u ⟨i.val, by omega⟩, u ⟨i.val + 1, by omega⟩} : Set E)).trans ?_
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    rw [htop, finrank_top] at hle
    omega
  obtain ⟨v₀, hv₀_not⟩ := exists_notMem_finset_subspaces Finset.univ P hP_prop
  have hv₀_ne : v₀ ≠ 0 := fun h0 =>
    hv₀_not ⟨0, by omega⟩ (Finset.mem_univ _) (h0 ▸ Submodule.zero_mem _)
  let q : sphere (0 : E) 1 := normToSphere v₀ hv₀_ne
  have hγ'_ne_q : ∀ t : I, γ' t ≠ q := by
    intro t hEq
    let k := min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1)
    let i : Fin N := ⟨k, by omega⟩
    have hLt_mem : L t ∈ P i := by
      have h1 : u ⟨k, by omega⟩ ∈ P i := Submodule.subset_span (Set.mem_insert _ _)
      have h2 : u ⟨k + 1, by omega⟩ ∈ P i :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact (P i).add_mem ((P i).smul_mem _ h1) ((P i).smul_mem _ h2)
    have hval : (γ' t).val = q.val := congrArg Subtype.val hEq
    have hv₀_mem : v₀ ∈ P i := by
      have hv_eq : v₀ = (‖v₀‖ * ‖L t‖⁻¹) • L t := by
        have h1 : (‖v₀‖⁻¹) • v₀ = (‖L t‖⁻¹) • L t := hval.symm
        calc v₀ = ‖v₀‖ • ((‖v₀‖⁻¹) • v₀) := by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne), one_smul]
          _ = ‖v₀‖ • ((‖L t‖⁻¹) • L t) := by rw [h1]
          _ = (‖v₀‖ * ‖L t‖⁻¹) • L t := by rw [smul_smul]
      rw [hv_eq]
      exact (P i).smul_mem _ hLt_mem
    exact hv₀_not i (Finset.mem_univ i) hv₀_mem
  -- Step 3: Contract `γ'` inside `{q}ᶜ` via `stereographic`!
  let e := stereographic (norm_eq_of_mem_sphere q)
  have hmem_src : ∀ t : I, γ' t ∈ e.source := fun t => by
    rw [stereographic_source]; exact hγ'_ne_q t
  have hx_src : x ∈ e.source := by
    have := hmem_src 0; rwa [γ'.source] at this
  have hhom2 : Path.Homotopic γ' (Path.refl x) := by
    have heγ_cont : Continuous (fun t : I => e (γ' t)) :=
      e.continuousOn_toFun.comp_continuous γ'.continuous hmem_src
    refine ⟨{
      toFun := fun p => e.symm ((1 - (p.1 : ℝ)) • e (γ' p.2) + (p.1 : ℝ) • e x)
      continuous_toFun := by
        have hlin : Continuous (fun p : I × I => (1 - (p.1 : ℝ)) • e (γ' p.2) + (p.1 : ℝ) • e x) := by
          have h1 : Continuous (fun p : I × I => e (γ' p.2)) := heγ_cont.comp continuous_snd
          have h2 : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
          exact ((continuous_const.sub h2).smul h1).add (h2.smul continuous_const)
        exact e.continuousOn_invFun.comp_continuous hlin (fun _ => by simp [e])
      map_zero_left := fun t => by
        simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact e.left_inv (hmem_src t)
      map_one_left := fun t => by
        simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
        exact e.left_inv hx_src
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change e.symm ((1 - (s : ℝ)) • e (γ' 0) + (s : ℝ) • e x) = γ' 0
          simp only [γ'.source]
          have hsum : (1 - (s : ℝ)) • e x + (s : ℝ) • e x = e x := by module
          rw [hsum]; exact e.left_inv hx_src
        · change e.symm ((1 - (s : ℝ)) • e (γ' 1) + (s : ℝ) • e x) = γ' 1
          simp only [γ'.target]
          have hsum : (1 - (s : ℝ)) • e x + (s : ℝ) • e x = e x := by module
          rw [hsum]; exact e.left_inv hx_src
    }⟩
  exact hhom1.trans hhom2

end SphereSC

/-! ### 3. Compact local homeomorphism is a covering map; covering onto simply connected space is a homeomorphism -/

/-- Any local homeomorphism `f : X → Y` from a compact Hausdorff space `X` to a Hausdorff space `Y`
is a covering map (`IsCoveringMap f`). -/
theorem isCoveringMap_of_isLocalHomeomorph_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  classical
  have hf_cont : Continuous f := hf.continuous
  have hrange_closed : IsClosed (Set.range f) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image hf_cont).isClosed
  have hfib_open_pt : ∀ y : Y, ∀ x ∈ f ⁻¹' {y}, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ Set.EqOn e f e.source ∧ e.source ∩ f ⁻¹' {y} = {x} := by
    intro y x hx
    obtain ⟨e, hx_src, heq⟩ := hf x
    have heq' : Set.EqOn e f e.source := fun z _ => (congrFun heq z).symm
    refine ⟨e, hx_src, heq', ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_src, hfz⟩
      have h1 : e z = e x := by rw [heq' hz_src, heq' hx_src, hfz, hx]
      exact e.injOn hz_src hx_src h1
    · rintro rfl; exact ⟨hx_src, hx⟩
  haveI hdisc : ∀ y : Y, DiscreteTopology (f ⁻¹' {y}) := fun y => by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    obtain ⟨e, _, _, he_int⟩ := hfib_open_pt y x.1 x.2
    have hpre : (Subtype.val : f ⁻¹' {y} → X) ⁻¹' e.source = {x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hz
        have h1 : z.1 ∈ e.source ∩ f ⁻¹' {y} := ⟨hz, z.2⟩
        rw [he_int] at h1
        exact Subtype.ext h1
      · rintro rfl
        have h1 : z.1 ∈ e.source ∩ f ⁻¹' {y} := by rw [he_int]; rfl
        exact h1.1
    rw [← hpre]
    exact e.open_source.preimage continuous_subtype_val
  refine IsCoveringMap.mk' f (fun y => f ⁻¹' {y}) (fun y hy => ?_) hrange_closed
  -- Step 1: `f ⁻¹' {y}` is compact and discrete, hence finite!
  have hfib_closed : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf_cont
  have hfib_compact : IsCompact (f ⁻¹' {y}) := hfib_closed.isCompact
  have hfib_fin : (f ⁻¹' {y}).Finite := by
    choose e he_src _ he_int using fun x : f ⁻¹' {y} => hfib_open_pt y x.1 x.2
    obtain ⟨t, ht⟩ := hfib_compact.elim_finite_subcover (fun x : f ⁻¹' {y} => (e x).source)
      (fun x => (e x).open_source)
      (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, he_src ⟨z, hz⟩⟩)
    have hsub : f ⁻¹' {y} ⊆ (t.image Subtype.val : Set X) := by
      intro z hz
      have hmem := ht hz
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨x, hxt, hzx⟩ := hmem
      have hzx_eq : z = x.1 := by
        have : z ∈ (e x).source ∩ f ⁻¹' {y} := ⟨hzx, hz⟩
        rw [he_int x] at this; exact this
      subst hzx_eq
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxt)
    exact (t.image Subtype.val).finite_toSet.subset hsub
  -- Step 2: Shrink open neighborhoods `U_x` around `x ∈ f ⁻¹' {y}` to be pairwise disjoint!
  have hpair_disj : ∀ x : f ⁻¹' {y}, ∃ U : Set X, IsOpen U ∧ x.1 ∈ U ∧
      (∀ z : f ⁻¹' {y}, z ≠ x → Disjoint U {z.1}) := by
    intro x
    have hother_closed : IsClosed ((f ⁻¹' {y}) \ {x.1}) :=
      (hfib_fin.subset Set.diff_subset).isClosed
    refine ⟨((f ⁻¹' {y}) \ {x.1})ᶜ, hother_closed.isOpen_compl, fun h => h.2 rfl, ?_⟩
    intro z hzx
    rw [Set.disjoint_singleton_right]
    intro hmem; exact hmem ⟨z.2, fun h => hzx (Subtype.ext h)⟩
  -- Better: use `t2_separation` pairwise over finite `f ⁻¹' {y}` to get pairwise disjoint open sets `W_x`!
  haveI : Fintype (f ⁻¹' {y}) := hfib_fin.fintype
  have hsep : ∀ x z : f ⁻¹' {y}, x ≠ z → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      x.1 ∈ U ∧ z.1 ∈ V ∧ Disjoint U V := fun x z hxz =>
    t2_separation (fun h => hxz (Subtype.ext h))
  choose U_sep V_sep hU_open hV_open hx_U hz_V hUV_disj using hsep
  choose e₀ he₀_src he₀_eq _ using fun x : f ⁻¹' {y} => hfib_open_pt y x.1 x.2
  let W : f ⁻¹' {y} → Set X := fun x =>
    (e₀ x).source ∩
    (⋂ z ∈ (Finset.univ.erase x : Finset (f ⁻¹' {y})),
      if h : x ≠ z then U_sep x z h else Set.univ) ∩
    (⋂ z ∈ (Finset.univ.erase x : Finset (f ⁻¹' {y})),
      if h : z ≠ x then V_sep z x h else Set.univ)
  have hW_open : ∀ x : f ⁻¹' {y}, IsOpen (W x) := fun x => by
    refine ((e₀ x).open_source.inter ?_).inter ?_
    · refine isOpen_biInter_finset fun z _ => ?_
      split_ifs with h
      · exact hU_open x z h
      · exact isOpen_univ
    · refine isOpen_biInter_finset fun z _ => ?_
      split_ifs with h
      · exact hV_open z x h
      · exact isOpen_univ
  have hx_W : ∀ x : f ⁻¹' {y}, x.1 ∈ W x := fun x => by
    refine ⟨⟨he₀_src x, Set.mem_iInter₂.mpr fun z _ => ?_⟩, Set.mem_iInter₂.mpr fun z _ => ?_⟩
    · split_ifs with h
      · exact hx_U x z h
      · trivial
    · split_ifs with h
      · exact hz_V z x h
      · trivial
  have hW_sub : ∀ x : f ⁻¹' {y}, W x ⊆ (e₀ x).source := fun x _ h => h.1.1
  have hW_disj : Pairwise (fun x z : f ⁻¹' {y} => Disjoint (W x) (W z)) := by
    intro x z hxz
    refine Set.disjoint_left.mpr fun p hpx hpz => ?_
    have hp1 : p ∈ U_sep x z hxz := by
      have h := Set.mem_iInter₂.mp hpx.1.2 z (Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩)
      rwa [dif_pos hxz] at h
    have hp2 : p ∈ V_sep x z hxz := by
      have h := Set.mem_iInter₂.mp hpz.2 x (Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩)
      rwa [dif_pos hxz] at h
    exact Set.disjoint_left.mp (hUV_disj x z hxz) hp1 hp2
  -- Restrict each `e₀ x` to `W x`
  let e : f ⁻¹' {y} → OpenPartialHomeomorph X Y := fun x =>
    (e₀ x).restrOpen (W x) (hW_open x)
  have he_src : ∀ x : f ⁻¹' {y}, (e x).source = W x := fun x => by
    simp only [e, OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.mpr (hW_sub x)
  have he_eq : ∀ x : f ⁻¹' {y}, Set.EqOn (e x) f (W x) := fun x z hz =>
    he₀_eq x (hW_sub x hz)
  -- Step 3: Base open neighborhood `V` of `y` avoiding `f '' (⋃ x, W x)ᶜ`
  let K : Set X := (⋃ x : f ⁻¹' {y}, W x)ᶜ
  have hK_closed : IsClosed K := (isOpen_iUnion hW_open).isClosed_compl
  have hfK_closed : IsClosed (f '' K) := (hK_closed.isCompact.image hf_cont).isClosed
  have hy_not_fK : y ∉ f '' K := by
    rintro ⟨p, hpK, hfp⟩
    have hp_fib : p ∈ f ⁻¹' {y} := hfp
    exact hpK (Set.mem_iUnion.mpr ⟨⟨p, hp_fib⟩, hx_W ⟨p, hp_fib⟩⟩)
  let V : Set Y := (⋂ x : f ⁻¹' {y}, (e x).target) ∩ (f '' K)ᶜ
  have hV_open : IsOpen V :=
    (isOpen_iInter_of_finite fun x => (e x).open_target).inter hfK_closed.isOpen_compl
  have hy_V : y ∈ V := by
    refine ⟨Set.mem_iInter.mpr fun x => ?_, hy_not_fK⟩
    have hx_esrc : x.1 ∈ (e x).source := by rw [he_src]; exact hx_W x
    have hfx : (e x) x.1 = y := by rw [he_eq x (hx_W x)]; exact x.2
    rw [← hfx]
    exact (e x).map_source hx_esrc
  have hpre_sub : f ⁻¹' V ⊆ ⋃ x : f ⁻¹' {y}, W x := by
    intro p hp
    by_contra hnot
    exact hp.2 ⟨p, hnot, rfl⟩
  have hV_sub_tgt : ∀ x : f ⁻¹' {y}, V ⊆ (e x).target := fun x v hv => Set.mem_iInter.mp hv.1 x
  -- Step 4: Construct the explicit `Trivialization (f ⁻¹' {y}) f` over `V`!
  have huniq_sheet : ∀ p ∈ f ⁻¹' V, ∃! x : f ⁻¹' {y}, p ∈ W x := by
    intro p hp
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hpre_sub hp)
    refine ⟨x, hx, fun z hz => ?_⟩
    by_contra hzx
    exact Set.disjoint_left.mp (hW_disj hzx) hz hx
  haveI : Nonempty (f ⁻¹' {y}) := by
    obtain ⟨x₀, hx₀⟩ := hy; exact ⟨⟨x₀, hx₀⟩⟩
  let sheet : X → f ⁻¹' {y} := fun p =>
    if hp : p ∈ f ⁻¹' V then Classical.choose (huniq_sheet p hp) else Classical.arbitrary _
  have hsheet_mem : ∀ p (hp : p ∈ f ⁻¹' V), p ∈ W (sheet p) := fun p hp => by
    simp only [sheet, dif_pos hp]; exact (Classical.choose_spec (huniq_sheet p hp)).1
  have hsheet_eq_of_mem : ∀ p (hp : p ∈ f ⁻¹' V) (x : f ⁻¹' {y}), p ∈ W x → sheet p = x :=
    fun p hp x hx => by
      simp only [sheet, dif_pos hp]
      exact ((Classical.choose_spec (huniq_sheet p hp)).2 x hx).symm
  let triv : Trivialization (f ⁻¹' {y}) f :=
    { toFun := fun p => (f p, sheet p)
      invFun := fun q => (e q.2).symm q.1
      source := f ⁻¹' V
      target := V ×ˢ Set.univ
      baseSet := V
      open_baseSet := hV_open
      open_source := hV_open.preimage hf_cont
      open_target := hV_open.prod isOpen_univ
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl
      map_source' := fun p hp => ⟨hp, trivial⟩
      map_target' := fun q hq => by
        have hmem : (e q.2).symm q.1 ∈ W q.2 := by
          rw [← he_src]; exact (e q.2).map_target (hV_sub_tgt q.2 hq.1)
        have hfeq : f ((e q.2).symm q.1) = q.1 := by
          rw [← he_eq q.2 hmem]; exact (e q.2).right_inv (hV_sub_tgt q.2 hq.1)
        change f ((e q.2).symm q.1) ∈ V
        rw [hfeq]; exact hq.1
      left_inv' := fun p hp => by
        have hmem : p ∈ W (sheet p) := hsheet_mem p hp
        have hfeq : f p = (e (sheet p)) p := (he_eq (sheet p) hmem).symm
        rw [hfeq]
        exact (e (sheet p)).left_inv (by rw [he_src]; exact hmem)
      right_inv' := fun q hq => by
        have hmem : (e q.2).symm q.1 ∈ W q.2 := by
          rw [← he_src]; exact (e q.2).map_target (hV_sub_tgt q.2 hq.1)
        have hfeq : f ((e q.2).symm q.1) = q.1 := by
          rw [← he_eq q.2 hmem]; exact (e q.2).right_inv (hV_sub_tgt q.2 hq.1)
        have hpre : (e q.2).symm q.1 ∈ f ⁻¹' V := by change f _ ∈ V; rw [hfeq]; exact hq.1
        apply Prod.ext
        · exact hfeq
        · exact hsheet_eq_of_mem _ hpre q.2 hmem
      continuousOn_toFun := by
        refine ContinuousOn.prodMk hf_cont.continuousOn ?_
        -- `sheet` is locally constant on `f ⁻¹' V`!
        rw [continuousOn_iff_continuous_restrict]
        rw [continuous_iff_continuousAt]
        intro ⟨p, hp⟩
        let x := sheet p
        have hopen_sub : IsOpen (Subtype.val ⁻¹' (W x) : Set (f ⁻¹' V)) :=
          (hW_open x).preimage continuous_subtype_val
        have hmem_sub : (⟨p, hp⟩ : f ⁻¹' V) ∈ Subtype.val ⁻¹' (W x) := hsheet_mem p hp
        have hconst : ∀ z ∈ (Subtype.val ⁻¹' (W x) : Set (f ⁻¹' V)),
            (f ⁻¹' V).restrict sheet z = x := fun z hz => hsheet_eq_of_mem z.1 z.2 x hz
        exact (continuousAt_const (y := x)).congr
          (Filter.eventually_of_mem (hopen_sub.mem_nhds hmem_sub) fun z hz => (hconst z hz).symm)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        rw [continuous_iff_continuousAt]
        intro ⟨⟨v, x⟩, hmem⟩
        have hopen_slice : IsOpen {q : (V ×ˢ Set.univ : Set (Y × f ⁻¹' {y})) | q.1.2 = x} :=
          (isOpen_discrete {x}).preimage (continuous_snd.comp continuous_subtype_val)
        have hcont_x : Continuous (fun q : (V ×ˢ Set.univ : Set (Y × f ⁻¹' {y})) => (e x).symm q.1.1) :=
          (e x).continuousOn_invFun.comp_continuous (continuous_fst.comp continuous_subtype_val)
            (fun q => hV_sub_tgt x q.2.1)
        exact hcont_x.continuousAt.congr
          (Filter.eventually_of_mem (hopen_slice.mem_nhds rfl) fun q hq => by
            change (e x).symm q.1.1 = (e q.1.2).symm q.1.1
            rw [hq]) }
  exact ⟨triv, hy_V⟩

/-- Any preconnected subset of a discrete space is a subsingleton. -/
private lemma eq_of_mem_isPreconnected_discrete {F : Type*} [TopologicalSpace F]
    [DiscreteTopology F] {A : Set F} (hA : IsPreconnected A)
    {a b : F} (ha : a ∈ A) (hb : b ∈ A) : a = b := by
  by_contra hne
  have hsub : A ⊆ {a} ∪ {a}ᶜ := fun _ _ => by simp
  obtain ⟨z, -, hza, hzna⟩ :=
    hA {a} ({a}ᶜ) (isOpen_discrete _) (isOpen_discrete _) hsub ⟨a, ha, rfl⟩ ⟨b, hb, Ne.symm hne⟩
  exact hzna hza

/-- The unit sphere in any real inner product space is locally path-connected:
every metric ball `Metric.ball x r` with `0 < r ≤ 1` is star-shaped toward `x`
via normalized straight-line paths. -/
theorem sphere_locPathConnectedSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LocPathConnectedSpace (sphere (0 : E) 1) := by
  apply LocPathConnectedSpace.of_bases (p := fun _ r => r ∈ Set.Ioo (0 : ℝ) 1)
    (s := fun x r => Metric.ball x r)
  · intro x
    refine Metric.nhds_basis_ball.to_hasBasis ?_ ?_
    · intro r hr
      refine ⟨min (r / 2) (1 / 2), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
        Metric.ball_subset_ball (le_trans (min_le_left _ _) (by linarith))⟩
    · intro r hr
      exact ⟨r, hr.1, Subset.rfl⟩
  · intro x r hr
    refine ⟨x, Metric.mem_ball_self hr.1, fun y hy => ?_⟩
    have hdist : ‖y.val - x.val‖ < r := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hy
    have hdist1 : ‖y.val - x.val‖ < 1 := lt_trans hdist hr.2
    have hx1 : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
    have hy1 : ‖y.val‖ = 1 := norm_eq_of_mem_sphere y
    have hc_eq : ‖y.val - x.val‖ ^ 2 = 2 - 2 * @inner ℝ E _ y.val x.val := by
      rw [norm_sub_sq_real, hx1, hy1]; ring
    have hc_nonneg : 0 ≤ @inner ℝ E _ y.val x.val := by
      have : ‖y.val - x.val‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y.val - x.val)]
      linarith
    have hc_le : @inner ℝ E _ y.val x.val ≤ 1 := by
      have := real_inner_le_norm y.val x.val
      rw [hx1, hy1, mul_one] at this; exact this
    have hv_nz : ∀ t : I, (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val ≠ 0 := by
      intro t
      have h0 : ‖x.val - x.val‖ < 1 := by simp
      have := norm_convex_pos_of_dist_lt_one hx1 h0 hdist1 t.2.1 t.2.2 zero_le_one le_rfl
      simpa using this
    let γ : Path x y :=
      { toFun := fun t => normToSphere ((1 - (t : ℝ)) • x.val + (t : ℝ) • y.val) (hv_nz t)
        continuous_toFun := by
          apply Continuous.subtype_mk
          have hraw : Continuous (fun t : I => (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val) := by fun_prop
          exact (continuous_norm.comp hraw |>.inv₀ (fun t => norm_ne_zero_iff.mpr (hv_nz t))).smul hraw
        source' := by
          simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
          exact normToSphere_of_mem x (ne_zero_of_mem_unit_sphere x)
        target' := by
          simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
          exact normToSphere_of_mem y (ne_zero_of_mem_unit_sphere y) }
    refine ⟨γ, fun t => ?_⟩
    show dist (γ t) x < r
    rw [Subtype.dist_eq, dist_eq_norm]
    let v : E := (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hv_nz t)
    set c := @inner ℝ E _ y.val x.val
    have hv_sq : ‖v‖ ^ 2 = (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (t : ℝ) * (1 - (t : ℝ)) * c := by
      dsimp only [v]
      have hxy_c : @inner ℝ E _ x.val y.val = c := real_inner_comm y.val x.val
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
        Real.norm_of_nonneg t.2.1, hx1, hy1, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, hxy_c]
      ring
    have hv_in : @inner ℝ E _ v x.val = (1 - (t : ℝ)) + (t : ℝ) * c := by
      dsimp only [v]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx1]
      ring
    have hinner_ge : c ≤ @inner ℝ E _ (γ t).val x.val := by
      change c ≤ @inner ℝ E _ ((‖v‖⁻¹) • v) x.val
      rw [real_inner_smul_left, hv_in, inv_mul_eq_div, le_div_iff₀ hv_norm_pos]
      have h1 : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * c := by
        have ht0 := t.2.1; have ht1 := t.2.2; nlinarith
      have h2 : 0 ≤ c * ‖v‖ := mul_nonneg hc_nonneg hv_norm_pos.le
      nlinarith [show ((1 - (t : ℝ)) + (t : ℝ) * c) ^ 2 - (c * ‖v‖) ^ 2 =
          (1 - c ^ 2) * (1 - (t : ℝ)) * (1 - (t : ℝ) + 2 * (t : ℝ) * c) by
        rw [mul_pow, hv_sq]; ring,
        show 0 ≤ (1 - c ^ 2) * (1 - (t : ℝ)) * (1 - (t : ℝ) + 2 * (t : ℝ) * c) by
          have ht0 := t.2.1; have ht1 := t.2.2
          have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
          have h1t : 0 ≤ 1 - (t : ℝ) := by linarith
          have hlin : 0 ≤ 1 - (t : ℝ) + 2 * (t : ℝ) * c := by nlinarith
          exact mul_nonneg (mul_nonneg h1c2 h1t) hlin]
    have hnorm_sq_le : ‖(γ t).val - x.val‖ ^ 2 ≤ ‖y.val - x.val‖ ^ 2 := by
      have hγ1 : ‖(γ t).val‖ = 1 := norm_eq_of_mem_sphere (γ t)
      rw [norm_sub_sq_real, hγ1, hx1, hc_eq]
      linarith
    have hnorm_le : ‖(γ t).val - x.val‖ ≤ ‖y.val - x.val‖ := by
      nlinarith [norm_nonneg ((γ t).val - x.val), norm_nonneg (y.val - x.val)]
    exact lt_of_le_of_lt hnorm_le hdist

/-- Every covering map `f : X → Y` from a nonempty connected space `X` to a simply-connected,
locally path-connected space `Y` is bijective (in fact a homeomorphism). -/
theorem homeomorph_of_isCoveringMap_simplyConnected
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [Nonempty X] [SimplyConnectedSpace Y] [LocPathConnectedSpace Y]
    {f : X → Y} (hf : IsCoveringMap f) :
    ∃ h : X ≃ₜ Y, ∀ x, h x = f x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- Lift `id : Y → Y` uniquely through `f` sending `f x₀ ↦ x₀`
  obtain ⟨s, ⟨hs0, hfs⟩, _⟩ :=
    hf.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (f x₀) x₀ rfl
  have hfs_pt : ∀ y : Y, f (s y) = y := fun y => congrFun hfs y
  -- Show `U = {x : X | s (f x) = x}` is clopen and nonempty, hence `Set.univ`!
  let U : Set X := {x : X | s (f x) = x}
  have hx0_U : x₀ ∈ U := hs0
  have hclopen : IsClopen U := by
    constructor
    · -- `U` is closed (`Uᶜ` is open)
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      have hcov := hf (f x)
      haveI : Nonempty (f ⁻¹' {f x}) := ⟨⟨x, rfl⟩⟩
      let t := hcov.toTrivialization
      have hbase : f x ∈ t.baseSet := hcov.mem_toTrivialization_baseSet
      -- Take a path-connected neighborhood `W ⊆ t.baseSet` and open `W₀ ⊆ W` around `f x`
      obtain ⟨W, ⟨hW_nhds, hW_pc⟩, hW_sub⟩ :=
        (LocPathConnectedSpace.path_connected_basis (f x)).mem_iff.mp (t.open_baseSet.mem_nhds hbase)
      obtain ⟨W₀, hW₀_sub, hW₀_open, hfx_W₀⟩ := mem_nhds_iff.mp hW_nhds
      have hfx_W : f x ∈ W := hW₀_sub hfx_W₀
      -- Open sheet `Sx = {z ∈ f ⁻¹' W₀ | (t z).2 = (t x).2}` around `x`
      let Sx : Set X := f ⁻¹' W₀ ∩ {z | (t z).2 = (t x).2}
      have hSx_open : IsOpen Sx := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        have hz_src : z ∈ t.source := by rw [t.source_eq]; exact hW_sub (hW₀_sub hz.1)
        have hcont_at : ContinuousAt (fun p => (t p).2) z :=
          (continuousOn_snd.comp t.continuousOn_toFun (Set.mapsTo_univ _ _)).continuousAt
            (t.open_source.mem_nhds hz_src)
        haveI := hcov.1
        have hfib_nhds : {p | (t p).2 = (t x).2} ∈ 𝓝 z := by
          have hz2 : (t z).2 = (t x).2 := hz.2
          have hpre : (fun p => (t p).2) ⁻¹' {(t z).2} ∈ 𝓝 z :=
            hcont_at.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
          have heq : (fun p => (t p).2) ⁻¹' {(t z).2} = {p | (t p).2 = (t x).2} := by
            ext p; simp [hz2]
          rwa [heq] at hpre
        exact Filter.inter_mem ((hW₀_open.preimage hf.continuous).mem_nhds hz.1) hfib_nhds
      have hx_Sx : x ∈ Sx := ⟨hfx_W₀, rfl⟩
      -- Since `W` is path-connected, `(t (s y)).2` is constant on `W`!
      have hsW_const : ∀ y ∈ W, (t (s y)).2 = (t (s (f x))).2 := by
        intro y hy
        have hconn_im : IsConnected ((fun w => (t (s w)).2) '' W) := by
          have hcont : ContinuousOn (fun w => (t (s w)).2) W :=
            (continuousOn_snd.comp t.continuousOn_toFun (Set.mapsTo_univ _ _)).comp
              s.continuous.continuousOn (fun w hw => by
                rw [t.source_eq]; change f (s w) ∈ t.baseSet; rw [hfs_pt]; exact hW_sub hw)
          exact hW_pc.isConnected.image _ hcont
        haveI := hcov.1
        exact eq_of_mem_isPreconnected_discrete hconn_im.isPreconnected ⟨y, hy, rfl⟩ ⟨f x, hfx_W, rfl⟩
      -- Also `(t (s (f x))).2 ≠ (t x).2` because `s (f x) ≠ x`
      have hfib_ne : (t (s (f x))).2 ≠ (t x).2 := by
        intro heq
        apply hx
        have hsrc1 : s (f x) ∈ t.source := by
          rw [t.source_eq]; change f (s (f x)) ∈ t.baseSet; rw [hfs_pt]; exact hbase
        have hsrc2 : x ∈ t.source := by rw [t.source_eq]; exact hbase
        have ht_eq : t (s (f x)) = t x := by
          apply Prod.ext
          · change (t.toOpenPartialHomeomorph (s (f x))).1 = (t.toOpenPartialHomeomorph x).1
            rw [t.proj_toFun _ hsrc1, t.proj_toFun _ hsrc2, hfs_pt]
          · exact heq
        exact t.injOn hsrc1 hsrc2 ht_eq
      refine ⟨Sx, fun z hz hzeq => ?_, hSx_open, hx_Sx⟩
      have h1 := hsW_const (f z) (hW₀_sub hz.1)
      rw [hzeq, hz.2] at h1
      exact hfib_ne h1.symm
    · -- `U` is open
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      have hcov := hf (f x)
      haveI : Nonempty (f ⁻¹' {f x}) := ⟨⟨x, rfl⟩⟩
      let t := hcov.toTrivialization
      have hbase : f x ∈ t.baseSet := hcov.mem_toTrivialization_baseSet
      obtain ⟨W, ⟨hW_nhds, hW_pc⟩, hW_sub⟩ :=
        (LocPathConnectedSpace.path_connected_basis (f x)).mem_iff.mp (t.open_baseSet.mem_nhds hbase)
      obtain ⟨W₀, hW₀_sub, hW₀_open, hfx_W₀⟩ := mem_nhds_iff.mp hW_nhds
      have hfx_W : f x ∈ W := hW₀_sub hfx_W₀
      let Sx : Set X := f ⁻¹' W₀ ∩ {z | (t z).2 = (t x).2}
      have hSx_open : IsOpen Sx := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        have hz_src : z ∈ t.source := by rw [t.source_eq]; exact hW_sub (hW₀_sub hz.1)
        have hcont_at : ContinuousAt (fun p => (t p).2) z :=
          (continuousOn_snd.comp t.continuousOn_toFun (Set.mapsTo_univ _ _)).continuousAt
            (t.open_source.mem_nhds hz_src)
        haveI := hcov.1
        have hfib_nhds : {p | (t p).2 = (t x).2} ∈ 𝓝 z := by
          have hz2 : (t z).2 = (t x).2 := hz.2
          have hpre : (fun p => (t p).2) ⁻¹' {(t z).2} ∈ 𝓝 z :=
            hcont_at.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
          have heq : (fun p => (t p).2) ⁻¹' {(t z).2} = {p | (t p).2 = (t x).2} := by
            ext p; simp [hz2]
          rwa [heq] at hpre
        exact Filter.inter_mem ((hW₀_open.preimage hf.continuous).mem_nhds hz.1) hfib_nhds
      have hsW_const : ∀ y ∈ W, (t (s y)).2 = (t (s (f x))).2 := by
        intro y hy
        have hconn_im : IsConnected ((fun w => (t (s w)).2) '' W) := by
          have hcont : ContinuousOn (fun w => (t (s w)).2) W :=
            (continuousOn_snd.comp t.continuousOn_toFun (Set.mapsTo_univ _ _)).comp
              s.continuous.continuousOn (fun w hw => by
                rw [t.source_eq]; change f (s w) ∈ t.baseSet; rw [hfs_pt]; exact hW_sub hw)
          exact hW_pc.isConnected.image _ hcont
        haveI := hcov.1
        exact eq_of_mem_isPreconnected_discrete hconn_im.isPreconnected ⟨y, hy, rfl⟩ ⟨f x, hfx_W, rfl⟩
      refine ⟨Sx, fun z hz => ?_, hSx_open, ⟨hfx_W₀, rfl⟩⟩
      have hsrc1 : s (f z) ∈ t.source := by
        rw [t.source_eq]; change f (s (f z)) ∈ t.baseSet; rw [hfs_pt]; exact hW_sub (hW₀_sub hz.1)
      have hsrc2 : z ∈ t.source := by rw [t.source_eq]; exact hW_sub (hW₀_sub hz.1)
      have ht_eq : t (s (f z)) = t z := by
        apply Prod.ext
        · change (t.toOpenPartialHomeomorph (s (f z))).1 = (t.toOpenPartialHomeomorph z).1
          rw [t.proj_toFun _ hsrc1, t.proj_toFun _ hsrc2, hfs_pt]
        · rw [hsW_const (f z) (hW₀_sub hz.1), hx, hz.2]
      exact t.injOn hsrc1 hsrc2 ht_eq
  have hU_univ : U = Set.univ := hclopen.eq_univ ⟨x₀, hx0_U⟩
  have hsf_pt : ∀ x : X, s (f x) = x := fun x => by
    have : x ∈ U := hU_univ ▸ Set.mem_univ x
    exact this
  refine ⟨{
    toFun := f
    invFun := s
    left_inv := hsf_pt
    right_inv := hfs_pt
    continuous_toFun := hf.continuous
    continuous_invFun := s.continuous }, fun _ => rfl⟩

end HGM.Core.SphereSimplyConnected
