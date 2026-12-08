import HGM.Core.Reversible.ConeSystems
import HGM.Core.Reversible.InvariantForm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Module

/-! # The odd invariant orbit cone

The closed conic hull in `lem:normal-odd` is constructed from the actual
signed group orbit.  The pairing argument below uses the second-order
recurrence for two reflections, an equivalent replacement for the plane's
two extreme rays in the manuscript proof.
-/

noncomputable section

open Set Filter
open scoped Pointwise Topology

namespace HGM.OddOrbitCone

/-- A nonnegative sequence satisfying the characteristic recurrence of a
product of reflections cannot have trace smaller than two. -/
theorem trace_ge_two_of_nonneg_recurrence (r : ℕ → ℝ) (b : ℝ)
    (h0 : r 0 = 2) (h1 : r 1 = b)
    (hr : ∀ n, 0 ≤ r n)
    (hrec : ∀ n, r (n + 2) = b * r (n + 1) - r n) : 2 ≤ b := by
  by_contra hb
  have hb' : b < 2 := lt_of_not_ge hb
  have hdiff : ∀ n, r (n + 1) - r n ≤ b - 2 := by
    intro n
    induction n with
    | zero => rw [h0, h1]
    | succ n ih =>
      have hmul : (b - 2) * r (n + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hr _)
      rw [show n + 1 + 1 = n + 2 by omega, hrec]
      linarith
  have hbound : ∀ n, r n ≤ 2 + (n : ℝ) * (b - 2) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hd := hdiff n
      push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - b))
  have hneg : 2 + (n : ℝ) * (b - 2) < 0 := by
    have := (div_lt_iff₀ (show 0 < 2 - b by linarith)).mp hn
    nlinarith
  exact (not_lt_of_ge (hr n)) ((hbound n).trans_lt hneg)

section Cone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Closed cones contain asymptotic directions of affine rays. -/
theorem direction_mem (C : PointedCone ℝ V) (hC : IsClosed (C : Set V))
    (x w : V) (h : ∀ n : ℕ, x + (n : ℝ) • w ∈ C) : w ∈ C := by
  let f : ℕ → V := fun n => (1 / ((n : ℝ) + 1)) • (x + (n : ℝ) • w)
  have hf : ∀ n, f n ∈ C := fun n =>
    C.smul_mem (show 0 ≤ 1 / ((n : ℝ) + 1) by positivity) (h n)
  have ht : Tendsto f atTop (𝓝 w) := by
    have h₁ : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • x) atTop (𝓝 (0 : V)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    have h₂ : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) • w) atTop (𝓝 w) := by
      simpa using (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).smul_const w
    convert h₁.add h₂ using 1
    · ext n
      simp [f, smul_add, smul_smul, div_eq_mul_inv, mul_comm]
    · simp
  exact hC.mem_of_tendsto ht (Eventually.of_forall hf)

/-- The functional in a reflection is strictly positive on a salient
invariant cone, except at the vertex. -/
theorem functional_pos (C : PointedCone ℝ V) (hpoint : HGM.ConeSystems.Salient (C : Set V))
    (e : V) (μ : V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (hJ : ∀ v, J v = μ v • e - v)
    (hJC : ∀ v ∈ C, J v ∈ C) (hμ : ∀ v ∈ C, 0 ≤ μ v)
    {v : V} (hv : v ∈ C) (hv0 : v ≠ 0) : 0 < μ v := by
  apply lt_of_le_of_ne (hμ v hv)
  intro hz
  apply hv0
  apply hpoint v hv
  have h := hJC v hv
  simpa [hJ v, ← hz] using h

/-- Adding a cone vector preserves interior points. -/
theorem add_mem_interior (C : PointedCone ℝ V) {x y : V}
    (hx : x ∈ interior (C : Set V)) (hy : y ∈ C) :
    x + y ∈ interior (C : Set V) := by
  apply interior_mono (show (C : Set V) + (C : Set V) ⊆ C from
    Set.add_subset_iff.mpr (fun _ hx _ hy => C.add_mem hx hy))
  exact subset_interior_add_left (Set.add_mem_add hx hy)

/-- Positive dilations preserve the entire cone, including its interior. -/
theorem smul_mem_interior (C : PointedCone ℝ V) {r : ℝ} (hr : 0 < r) {v : V}
    (hv : r • v ∈ interior (C : Set V)) : v ∈ interior (C : Set V) := by
  have hscale : r • (C : Set V) = (C : Set V) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact C.smul_mem hr.le hw
    · intro w hw
      refine ⟨r⁻¹ • w, C.smul_mem (inv_nonneg.mpr hr.le) hw, ?_⟩
      simp [smul_smul, hr.ne']
  have hmem : r • v ∈ r • interior (C : Set V) := by
    rwa [← interior_smul₀ hr.ne', hscale]
  obtain ⟨w, hw, hwv⟩ := hmem
  have : w = v := (smul_right_injective V hr.ne') hwv
  simpa [this] using hw

/-- A salient cone with nonempty interior and a rank-one reflection has
its reflection center in the interior (`lem:normal-odd`(b)). -/
theorem seed_mem_interior (C : PointedCone ℝ V)
    (hpoint : HGM.ConeSystems.Salient (C : Set V))
    (hfull : (interior (C : Set V)).Nonempty)
    (e : V) (μ : V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (he : e ∈ C) (hJ : ∀ v, J v = μ v • e - v)
    (hJC : ∀ v ∈ C, J v ∈ C) (hμ : ∀ v ∈ C, 0 ≤ μ v) :
    e ∈ interior (C : Set V) := by
  obtain ⟨z, hz⟩ := hfull
  by_cases hz0 : z = 0
  · simpa [hz0] using add_mem_interior C hz he
  · have hpos : 0 < μ z := functional_pos C hpoint e μ J hJ hJC hμ
      (interior_subset hz) hz0
    apply smul_mem_interior C hpos
    have hsum := add_mem_interior C hz (hJC z (interior_subset hz))
    convert hsum using 1
    rw [hJ]
    module

/-- The product of two cone-preserving reflections has trace at least two;
its parabolic equality case forces the two reflection centers to coincide.
This is the orbit-pairing assertion in `lem:normal-odd`(c). -/
theorem orbit_pairing
    (C : PointedCone ℝ V) (hC : IsClosed (C : Set V))
    (e : V) (μ : V →ₗ[ℝ] ℝ) (G : Subgroup (V ≃ₗ[ℝ] V))
    (J : V ≃ₗ[ℝ] V) (hJmem : J ∈ G)
    (hJ : ∀ w, J w = μ w • e - w) (he : e ∈ C) (hμe : μ e = 2)
    (hG : ∀ g ∈ G, ∀ w ∈ C, g w ∈ C)
    (hμ : ∀ w ∈ C, 0 ≤ μ w)
    (hμzero : ∀ w ∈ C, μ w = 0 → w = 0)
    (g : V ≃ₗ[ℝ] V) (hg : g ∈ G)
    (hrev : μ (g.symm e) = μ (g e)) :
    2 ≤ μ (g e) ∧ (μ (g e) = 2 ↔ g e = e) := by
  let v := g e
  let a : ℝ := μ v
  let K : V ≃ₗ[ℝ] V := J * (g * J * g⁻¹)
  have hKmem : K ∈ G := G.mul_mem hJmem (G.mul_mem (G.mul_mem hg hJmem) (G.inv_mem hg))
  have hJe : J e = e := by rw [hJ, hμe]; module
  have hKe : K e = (a ^ 2 - 1) • e - a • v := by
    dsimp [K]
    simp only [hJ, hrev]
    simp only [map_sub, map_smul, g.apply_symm_apply]
    change (a * a - μ e) • e - (a • v - e) = _
    rw [hμe]
    module
  have hKv : K v = a • e - v := by
    dsimp [K, v]
    simp only [g.symm_apply_apply,
      hJe, hJ]
    rfl
  have hbase : K (K e) = (a ^ 2 - 2) • K e - e := by
    rw [hKe]
    simp only [map_sub, map_smul, hKe, hKv]
    module
  let r : ℕ → ℝ := fun n => μ ((K ^ n) e)
  have hr : ∀ n, 0 ≤ r n := by
    intro n
    exact hμ _ (hG _ (G.pow_mem hKmem n) _ he)
  have hr0 : r 0 = 2 := by simpa [r] using hμe
  have hr1 : r 1 = a ^ 2 - 2 := by
    change μ (K e) = _
    rw [hKe]
    simp only [map_sub, map_smul, hμe, smul_eq_mul]
    change (a ^ 2 - 1) * 2 - a * a = _
    ring
  have hvrec : ∀ n : ℕ, (K ^ (n + 2)) e =
      (a ^ 2 - 2) • (K ^ (n + 1)) e - (K ^ n) e := by
    intro n
    induction n with
    | zero => simpa [pow_two, LinearEquiv.mul_apply] using hbase
    | succ n ih =>
      simpa only [pow_succ', LinearEquiv.mul_apply, map_sub, map_smul] using
        congrArg K ih
  have hrec : ∀ n, r (n + 2) = (a ^ 2 - 2) * r (n + 1) - r n := by
    intro n
    simp only [r, hvrec, map_sub, map_smul, smul_eq_mul]
  have hsq : 2 ≤ a ^ 2 - 2 := trace_ge_two_of_nonneg_recurrence r _ hr0 hr1 hr hrec
  have ha0 : 0 ≤ a := hμ _ (hG g hg e he)
  have ha : 2 ≤ a := by nlinarith
  refine ⟨ha, ?_⟩
  constructor
  · intro hae
    have ha2 : a = 2 := hae
    have hKe2 : K e = e + (2 : ℝ) • (e - v) := by rw [hKe, ha2]; module
    have hKv2 : K v = (2 : ℝ) • e - v := by rw [hKv, ha2]
    have hdir : K ((2 : ℝ) • (e - v)) = (2 : ℝ) • (e - v) := by
      rw [map_smul, map_sub, hKe2, hKv2]
      module
    have hpow : ∀ n : ℕ, (K ^ n) e = e + (n : ℝ) • ((2 : ℝ) • (e - v)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul, hKe2, hdir]
        push_cast
        module
    have hdirC : (2 : ℝ) • (e - v) ∈ C := direction_mem C hC e _ (fun n => by
      rw [← hpow]
      exact hG _ (G.pow_mem hKmem n) _ he)
    have heq : (2 : ℝ) • (e - v) = 0 := hμzero _ hdirC (by
      simp only [map_smul, map_sub, hμe, smul_eq_mul]
      change (2 : ℝ) * (2 - a) = 0
      rw [ha2]
      ring)
    have hev : e - v = 0 := (smul_eq_zero.mp heq).resolve_left (by norm_num)
    exact (sub_eq_zero.mp hev).symm
  · intro hge
    simpa [hge] using hμe

/-- Literal orbit of a group of linear automorphisms. -/
def groupOrbit (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V) : Set V :=
  {v | ∃ g ∈ G, g e = v}

/-- The canonical cone is the closed conic hull of the actual orbit. -/
def groupCone (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V) : PointedCone ℝ V :=
  HGM.ConeSystems.closedHull (groupOrbit G e)

theorem orbit_subset_groupCone (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V) :
    groupOrbit G e ⊆ groupCone G e := HGM.ConeSystems.subset_closedHull

theorem seed_mem_groupCone (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V) : e ∈ groupCone G e :=
  orbit_subset_groupCone G e ⟨1, G.one_mem, by simp⟩

theorem groupCone_closed (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V) :
    IsClosed (groupCone G e : Set V) := HGM.ConeSystems.closedHull_isClosed _

variable [FiniteDimensional ℝ V]

theorem groupCone_invariant (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V)
    (g : V ≃ₗ[ℝ] V) (hg : g ∈ G) : ∀ v ∈ groupCone G e, g v ∈ groupCone G e := by
  apply HGM.ConeSystems.closedHull_transition g.toLinearMap g.continuous_of_finiteDimensional
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨g * k, G.mul_mem hg hk, by simp⟩

theorem groupCone_image_eq (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V)
    (g : V ≃ₗ[ℝ] V) (hg : g ∈ G) : g '' (groupCone G e : Set V) = groupCone G e := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact groupCone_invariant G e g hg v hv
  · intro v hv
    refine ⟨g.symm v, groupCone_invariant G e g⁻¹ (G.inv_mem hg) v hv, ?_⟩
    simp

theorem groupCone_normalizer (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V)
    (T : V ≃ₗ[ℝ] V) (hTe : T e = e)
    (hT : ∀ g ∈ G, T * g * T⁻¹ ∈ G) :
    ∀ v ∈ groupCone G e, T v ∈ groupCone G e := by
  apply HGM.ConeSystems.closedHull_transition T.toLinearMap T.continuous_of_finiteDimensional
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨T * g * T⁻¹, hT g hg, ?_⟩
  have hTe' : T.symm e = e := by
    have := congrArg T.symm hTe
    simpa using this.symm
  simp [hTe']

theorem groupCone_nonneg (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V)
    (l : V →ₗ[ℝ] ℝ) (hl : ∀ g ∈ G, 0 ≤ l (g e)) :
    ∀ v ∈ groupCone G e, 0 ≤ l v := by
  apply HGM.ConeSystems.closedHull_nonneg l l.continuous_of_finiteDimensional
  rintro _ ⟨g, hg, rfl⟩
  exact hl g hg

/-- Point-separating nonnegative observations make the orbit cone salient. -/
theorem groupCone_salient (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V)
    {ι : Type*} (o : ι → V →ₗ[ℝ] ℝ)
    (ho : ∀ i g, g ∈ G → 0 ≤ o i (g e))
    (hsep : ∀ v, (∀ i, o i v = 0) → v = 0) :
    HGM.ConeSystems.Salient (groupCone G e : Set V) := by
  intro v hv hnv
  apply hsep v
  intro i
  have hp := groupCone_nonneg G e (o i) (ho i) v hv
  have hn := groupCone_nonneg G e (o i) (ho i) (-v) hnv
  rw [map_neg] at hn
  linarith

/-- A spanning orbit supplies the full dimensionality of the canonical cone. -/
theorem groupCone_interior_nonempty (G : Subgroup (V ≃ₗ[ℝ] V)) (e : V)
    (hspan : Submodule.span ℝ (groupOrbit G e) = ⊤) :
    (interior (groupCone G e : Set V)).Nonempty := by
  have hcspan : Submodule.span ℝ (groupCone G e : Set V) = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact Submodule.span_mono (orbit_subset_groupCone G e)
  apply (groupCone G e).convex.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply SetLike.coe_injective
  change (affineSpan ℝ (groupCone G e : Set V) : Set V) = Set.univ
  rw [← Set.insert_eq_of_mem (groupCone G e).zero_mem, affineSpan_insert_zero, hcspan]
  rfl

/-- A strictly positive functional on a closed finite-dimensional cone
controls the norm uniformly. This compact-base argument is used to keep
finite sums of closed sub-cones closed. -/
theorem norm_le_mul_functional (C : PointedCone ℝ V) (hC : IsClosed (C : Set V))
    (μ : V →ₗ[ℝ] ℝ) (hμ : ∀ v ∈ C, v ≠ 0 → 0 < μ v) :
    ∃ K : ℝ, 0 < K ∧ ∀ v ∈ C, ‖v‖ ≤ K * μ v := by
  let T : Set V := (C : Set V) ∩ Metric.sphere 0 1
  have hT : IsCompact T := (isCompact_sphere (0 : V) 1).inter_left hC
  obtain ⟨δ, hδ, hmin⟩ := hT.exists_forall_le' μ.continuous_of_finiteDimensional.continuousOn
    (a := 0) (fun v hv => hμ v hv.1 (by
      intro hv0
      have hh := hv.2
      simp [hv0] at hh))
  refine ⟨δ⁻¹, inv_pos.mpr hδ, ?_⟩
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : V := ‖v‖⁻¹ • v
    have hw : w ∈ T := by
      refine ⟨C.smul_mem (inv_nonneg.mpr (norm_nonneg v)) hv, ?_⟩
      change dist (‖v‖⁻¹ • v) 0 = 1
      simp [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), hn.ne']
    have hminw := hmin w hw
    have hprod : δ * ‖v‖ ≤ μ v := by
      apply (le_div_iff₀ hn).mp
      simpa only [w, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using hminw
    have hb : ‖v‖ ≤ μ v / δ := (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hprod)
    simpa [div_eq_mul_inv, mul_comm] using hb

/-- Closed subsets of a common cone with a strictly positive functional
have closed Minkowski sum. In particular this applies to the finitely
many closed cones in `cor:odd-certificates`. -/
theorem isClosed_add_of_positive (Z : PointedCone ℝ V) (hZ : IsClosed (Z : Set V))
    (μ : V →ₗ[ℝ] ℝ) (hμ : ∀ v ∈ Z, v ≠ 0 → 0 < μ v)
    {A B : Set V} (hA : IsClosed A) (hB : IsClosed B) (hAZ : A ⊆ Z) (hBZ : B ⊆ Z) :
    IsClosed (A + B) := by
  obtain ⟨K, hK, hbound⟩ := norm_le_mul_functional Z hZ μ hμ
  have hnonneg : ∀ v ∈ Z, 0 ≤ μ v := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (hμ v hv hv0).le
  apply isSeqClosed_iff_isClosed.mp
  intro u z hu hz
  choose a ha b hb hab using (fun n => Set.mem_add.mp (hu n))
  have htμ : Tendsto (fun n => μ (u n)) atTop (𝓝 (μ z)) :=
    μ.continuous_of_finiteDimensional.continuousAt.tendsto.comp hz
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto (fun n => μ (u n)) htμ).exists_norm_le
  have hba : ∀ n, ‖a n‖ ≤ K * M := by
    intro n
    have ham : μ (a n) ≤ μ (u n) := by
      have hbm := hnonneg _ (hBZ (hb n))
      rw [← hab n, map_add]
      linarith
    calc
      ‖a n‖ ≤ K * μ (a n) := hbound _ (hAZ (ha n))
      _ ≤ K * μ (u n) := mul_le_mul_of_nonneg_left ham hK.le
      _ ≤ K * ‖μ (u n)‖ := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
      _ ≤ K * M := mul_le_mul_of_nonneg_left (hM _ ⟨n, rfl⟩) hK.le
  have haBall : ∀ n, a n ∈ Metric.closedBall (0 : V) (K * M) := by
    intro n
    simpa [Metric.mem_closedBall, dist_zero_right] using hba n
  obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_closedBall (0 : V) (K * M)).tendsto_subseq haBall
  have hxA : x ∈ A := hA.mem_of_tendsto hx (Eventually.of_forall (fun n => ha (φ n)))
  have hbconv : Tendsto (fun n => b (φ n)) atTop (𝓝 (z - x)) := by
    have hh := (hz.comp hφ.tendsto_atTop).sub hx
    convert hh using 1
    ext n
    simp only [Function.comp_apply]
    rw [← hab (φ n)]
    abel
  have hxB : z - x ∈ B := hB.mem_of_tendsto hbconv (Eventually.of_forall (fun n => hb (φ n)))
  exact Set.mem_add.mpr ⟨x, hxA, z - x, hxB, by abel⟩

/-- The finite form of the preceding closed-sum lemma. -/
theorem isClosed_finset_sum_of_positive (Z : PointedCone ℝ V) (hZ : IsClosed (Z : Set V))
    (μ : V →ₗ[ℝ] ℝ) (hμ : ∀ v ∈ Z, v ≠ 0 → 0 < μ v)
    {ι : Type*} (s : Finset ι) (A : ι → Set V)
    (hA : ∀ i ∈ s, IsClosed (A i)) (hAZ : ∀ i ∈ s, A i ⊆ Z) :
    IsClosed (∑ i ∈ s, A i) := by
  classical
  suffices h : ∀ s : Finset ι, (∀ i ∈ s, IsClosed (A i)) → (∀ i ∈ s, A i ⊆ Z) →
      IsClosed (∑ i ∈ s, A i) ∧ (∑ i ∈ s, A i) ⊆ Z from (h s hA hAZ).1
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.sum_empty]
    refine ⟨isClosed_singleton, ?_⟩
    intro v hv
    have hv0 : v = 0 := hv
    simp [hv0, Z.zero_mem]
  | @insert i t hi ih =>
    intro hA hAZ
    obtain ⟨hclosed, hsubset⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hAZ j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    refine ⟨isClosed_add_of_positive Z hZ μ hμ (hA i (Finset.mem_insert_self _ _)) hclosed
      (hAZ i (Finset.mem_insert_self _ _)) hsubset, ?_⟩
    exact Set.add_subset_iff.mpr (fun x hx y hy => Z.add_mem
      (hAZ i (Finset.mem_insert_self _ _) hx) (hsubset hy))

end Cone
end HGM.OddOrbitCone

namespace HGM.RankOneSystem

open HGM.OddOrbitCone

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : HGM.RankOneSystem V)

/-- The signed rank-one generator `-U`. -/
def signedReflection : V ≃ₗ[ℝ] V := S.U.trans (LinearEquiv.neg ℝ)

/-- The involution `-E` fixing the distinguished vector in odd dimension. -/
def negativeReverser : V ≃ₗ[ℝ] V := S.E.trans (LinearEquiv.neg ℝ)

@[simp] theorem signedReflection_apply (v : V) : S.signedReflection v = -S.U v := rfl
@[simp] theorem negativeReverser_apply (v : V) : S.negativeReverser v = -S.E v := rfl

/-- The manuscript's signed group `Γ_± = ⟨X,-U⟩`. -/
def signedGroup : Subgroup (V ≃ₗ[ℝ] V) := Subgroup.closure {S.X, S.signedReflection}

/-- Odd positivity is nonnegativity on the entire signed group orbit. -/
def PositiveOdd : Prop := ∀ g ∈ S.signedGroup, 0 ≤ S.c (g S.e)

theorem X_mem_signedGroup : S.X ∈ S.signedGroup := Subgroup.subset_closure (by simp)
theorem signedReflection_mem_signedGroup : S.signedReflection ∈ S.signedGroup :=
  Subgroup.subset_closure (by simp)

theorem A_mem_signedGroup : S.A ∈ S.signedGroup := by
  have hA : S.A = S.signedReflection * S.X := by ext v; rfl
  rw [hA]
  exact S.signedGroup.mul_mem S.signedReflection_mem_signedGroup S.X_mem_signedGroup

theorem signedReflection_formula (v : V) : S.signedReflection v = S.μ v • S.e - v := by
  simp only [signedReflection_apply, S.U_apply, S.φ_apply, ← S.μ_apply]
  module

theorem negativeReverser_involutive : Function.Involutive S.negativeReverser := by
  intro v
  simp only [negativeReverser_apply, map_neg, S.E_involutive, neg_neg]

theorem negativeReverser_symm : S.negativeReverser.symm = S.negativeReverser := by
  ext v
  apply S.negativeReverser.injective
  rw [S.negativeReverser.apply_symm_apply, S.negativeReverser_involutive]

theorem negativeReverser_e (hν : S.ν = -1) : S.negativeReverser S.e = S.e := by
  simp [S.E_e, hν]

theorem negativeReverser_conj_X :
    S.negativeReverser * S.X * S.negativeReverser⁻¹ = S.X⁻¹ := by
  ext v
  change S.negativeReverser (S.X (S.negativeReverser.symm v)) = S.X.symm v
  rw [S.negativeReverser_symm]
  simp only [negativeReverser_apply, map_neg, S.reverse, neg_neg]

theorem negativeReverser_conj_reflection (hν : S.ν = -1) :
    S.negativeReverser * S.signedReflection * S.negativeReverser⁻¹ =
      S.signedReflection := by
  ext v
  change S.negativeReverser (S.signedReflection (S.negativeReverser.symm v)) = _
  rw [S.negativeReverser_symm]
  simp only [negativeReverser_apply, signedReflection_apply, map_neg, neg_neg]
  rw [S.E_U_commute_of_odd hν, S.E_involutive]

theorem negativeReverser_normalizes (hν : S.ν = -1) :
    ∀ g ∈ S.signedGroup,
      S.negativeReverser * g * S.negativeReverser⁻¹ ∈ S.signedGroup := by
  let f := (MulAut.conj S.negativeReverser).toMonoidHom
  have hle : S.signedGroup ≤ S.signedGroup.comap f := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · change S.negativeReverser * S.X * S.negativeReverser⁻¹ ∈ S.signedGroup
      rw [S.negativeReverser_conj_X]
      exact S.signedGroup.inv_mem S.X_mem_signedGroup
    · have : g = S.signedReflection := Set.mem_singleton_iff.mp hg
      subst g
      change S.negativeReverser * S.signedReflection * S.negativeReverser⁻¹ ∈ S.signedGroup
      rw [S.negativeReverser_conj_reflection hν]
      exact S.signedReflection_mem_signedGroup
  exact fun g hg => hle hg

theorem positiveOdd_iff_groupOrbit : S.PositiveOdd ↔
    ∀ v, HGM.ConeSystems.GroupOrbit S.X S.U S.e v → 0 ≤ S.c v := by
  constructor
  · intro hpos v hv
    obtain ⟨g, hg, rfl⟩ := hv
    exact hpos g hg
  · intro hpos g hg
    exact hpos (g S.e) ⟨g, hg, rfl⟩

end Algebraic

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : HGM.RankOneSystem V)

/-- Odd positivity is equivalent to existence of the paired cone design. -/
theorem positiveOdd_iff_paired (hν : S.ν = -1) : S.PositiveOdd ↔
    Nonempty (HGM.ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) :=
  S.positiveOdd_iff_groupOrbit.trans (HGM.ConeSystems.rankOne_odd_positive_iff_paired S hν)

/-- The cone `Z = cl cone(Γ_± e)` of `lem:normal-odd`. -/
def oddOrbitCone : PointedCone ℝ V := groupCone S.signedGroup S.e

omit [FiniteDimensional ℝ V] in
theorem oddOrbitCone_closed : IsClosed (S.oddOrbitCone : Set V) := groupCone_closed _ _

omit [FiniteDimensional ℝ V] in
theorem e_mem_oddOrbitCone : S.e ∈ S.oddOrbitCone := seed_mem_groupCone _ _

theorem oddOrbitCone_group_invariant (g : V ≃ₗ[ℝ] V) (hg : g ∈ S.signedGroup) :
    ∀ v ∈ S.oddOrbitCone, g v ∈ S.oddOrbitCone := groupCone_invariant _ _ g hg

theorem oddOrbitCone_X_image : S.X '' (S.oddOrbitCone : Set V) = S.oddOrbitCone :=
  groupCone_image_eq _ _ _ S.X_mem_signedGroup

theorem oddOrbitCone_reflection_image :
    S.signedReflection '' (S.oddOrbitCone : Set V) = S.oddOrbitCone :=
  groupCone_image_eq _ _ _ S.signedReflection_mem_signedGroup

theorem oddOrbitCone_negativeReverser_image (hν : S.ν = -1) :
    S.negativeReverser '' (S.oddOrbitCone : Set V) = S.oddOrbitCone := by
  have hmap : ∀ v ∈ S.oddOrbitCone, S.negativeReverser v ∈ S.oddOrbitCone :=
    groupCone_normalizer _ _ _ (S.negativeReverser_e hν) (S.negativeReverser_normalizes hν)
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact hmap v hv
  · intro v hv
    exact ⟨S.negativeReverser v, hmap v hv, S.negativeReverser_involutive v⟩

theorem c_nonneg_oddOrbitCone (hpos : S.PositiveOdd) :
    ∀ v ∈ S.oddOrbitCone, 0 ≤ S.c v := groupCone_nonneg _ _ S.c hpos

theorem h_nonneg_oddOrbitCone (hpos : S.PositiveOdd) :
    ∀ v ∈ S.oddOrbitCone, 0 ≤ S.h v := by
  intro v hv
  exact S.c_nonneg_oddOrbitCone hpos _
    (S.oddOrbitCone_group_invariant S.X⁻¹
      (S.signedGroup.inv_mem S.X_mem_signedGroup) v hv)

theorem μ_nonneg_oddOrbitCone (hpos : S.PositiveOdd) :
    ∀ v ∈ S.oddOrbitCone, 0 ≤ S.μ v := by
  intro v hv
  exact add_nonneg (S.c_nonneg_oddOrbitCone hpos v hv) (S.h_nonneg_oddOrbitCone hpos v hv)

/-- The sequence coordinates separate vectors in the intended realization. -/
def ObservationSeparates : Prop :=
  ∀ v, (∀ n : ℤ, S.c ((S.X ^ n) v) = 0) → v = 0

theorem oddOrbitCone_salient (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates) :
    HGM.ConeSystems.Salient (S.oddOrbitCone : Set V) := by
  apply groupCone_salient S.signedGroup S.e (fun n : ℤ => S.c.comp (S.X ^ n).toLinearMap)
  · intro n g hg
    change 0 ≤ S.c ((S.X ^ n) (g S.e))
    exact hpos (S.X ^ n * g)
      (S.signedGroup.mul_mem (S.signedGroup.zpow_mem S.X_mem_signedGroup n) hg)
  · exact hsep

/-- Cyclicity of `e` for `A` puts a basis inside the group orbit. -/
theorem oddOrbitCone_interior_nonempty
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    (interior (S.oddOrbitCone : Set V)).Nonempty := by
  apply groupCone_interior_nonempty
  apply top_unique
  rw [← hcyc]
  apply Submodule.span_mono
  rintro _ ⟨n, rfl⟩
  exact ⟨S.A ^ n, S.signedGroup.pow_mem S.A_mem_signedGroup n, rfl⟩

/-- Strict positivity of `μ` in `lem:normal-odd`(b). -/
theorem μ_pos_oddOrbitCone (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates)
    {v : V} (hv : v ∈ S.oddOrbitCone) (hv0 : v ≠ 0) : 0 < S.μ v :=
  functional_pos S.oddOrbitCone (S.oddOrbitCone_salient hpos hsep) S.e S.μ
    S.signedReflection.toLinearMap S.signedReflection_formula
    (S.oddOrbitCone_group_invariant _ S.signedReflection_mem_signedGroup)
    (S.μ_nonneg_oddOrbitCone hpos) hv hv0

/-- Interior position of `e` in `lem:normal-odd`(b). -/
theorem e_mem_interior_oddOrbitCone (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates)
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    S.e ∈ interior (S.oddOrbitCone : Set V) :=
  seed_mem_interior S.oddOrbitCone (S.oddOrbitCone_salient hpos hsep)
    (S.oddOrbitCone_interior_nonempty hcyc) S.e S.μ S.signedReflection.toLinearMap
    S.e_mem_oddOrbitCone S.signedReflection_formula
    (S.oddOrbitCone_group_invariant _ S.signedReflection_mem_signedGroup)
    (S.μ_nonneg_oddOrbitCone hpos)

/-- The literal orbit cone gives the paired system `(Z,Z)` in part (a). -/
def oddInvariantOrbitCone (hν : S.ν = -1) (hpos : S.PositiveOdd) :
    HGM.ConeSystems.OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h where
  Z := S.oddOrbitCone
  seed := S.e_mem_oddOrbitCone
  c_Z := S.c_nonneg_oddOrbitCone hpos
  h_Z := S.h_nonneg_oddOrbitCone hpos
  X_Z := S.oddOrbitCone_group_invariant _ S.X_mem_signedGroup
  negU_Z := S.oddOrbitCone_group_invariant _ S.signedReflection_mem_signedGroup
  negE_Z := by
    intro v hv
    change S.negativeReverser v ∈ (S.oddOrbitCone : Set V)
    rw [← S.oddOrbitCone_negativeReverser_image hν]
    exact Set.mem_image_of_mem S.negativeReverser hv

def oddPairedOrbitCone (hν : S.ν = -1) (hpos : S.PositiveOdd) :
    HGM.ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h :=
  (S.oddInvariantOrbitCone hν hpos).paired S.E_involutive

omit [FiniteDimensional ℝ V] in
/-- In an irreducible rank-one system the shifted observations separate
vectors; no separate positivity or cone hypothesis is used. -/
theorem observationSeparates_of_irreducible (hirred : S.PairIrreducible) :
    S.ObservationSeparates := by
  let W : Submodule ℝ V :=
    { carrier := {v | ∀ n : ℤ, S.c ((S.X ^ n) v) = 0}
      zero_mem' := by simp
      add_mem' := by intro v w hv hw n; simp [hv n, hw n]
      smul_mem' := by intro r v hv n; simp [hv n] }
  have hX : ∀ v ∈ W, S.X v ∈ W := by
    intro v hv n
    have hh := hv (n + 1)
    simpa only [zpow_add, zpow_one, LinearEquiv.mul_apply] using hh
  have hU : ∀ v ∈ W, S.U v = v := by
    intro v hv
    have h0 := hv 0
    have hm := hv (-1)
    change S.c v = 0 at h0
    change S.c (S.X.symm v) = 0 at hm
    have hμ : S.μ v = 0 := by
      change S.c v + S.c (S.X.symm v) = 0
      rw [h0, hm, add_zero]
    rw [S.U_apply]
    have hφ : S.φ v = 0 := by change -S.μ v = 0; rw [hμ, neg_zero]
    rw [hφ, zero_smul, add_zero]
  have hWB : ∀ v ∈ W, S.B v ∈ W := fun v hv => by
    rw [S.B_apply]
    exact W.neg_mem (hX v hv)
  have hWA : ∀ v ∈ W, S.A v ∈ W := fun v hv => by
    rw [S.A_apply, hU _ (hX v hv)]
    exact W.neg_mem (hX v hv)
  have hW : W = ⊥ := by
    rcases hirred W hWA hWB with hbot | htop
    · exact hbot
    · have he : S.e ∈ W := by rw [htop]; trivial
      have hh := he 0
      simp [S.c_e] at hh
  intro v hv
  have hmem : v ∈ W := hv
  rwa [hW, Submodule.mem_bot] at hmem

/-- All automorphisms preserving a fixed bilinear form form a subgroup. -/
def formIsometryGroup (Q : LinearMap.BilinForm ℝ V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | ∀ u v, Q (g u) (g v) = Q u v}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk u v
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, hk]
  inv_mem' := by
    intro g hg u v
    have h := hg (g.symm u) (g.symm v)
    simpa using h.symm

omit [FiniteDimensional ℝ V] in
theorem orthogonalForm_signedGroup (hcyc : S.LaurentCyclic)
    (g : V ≃ₗ[ℝ] V) (hg : g ∈ S.signedGroup) (u v : V) :
    S.orthogonalForm hcyc (g u) (g v) = S.orthogonalForm hcyc u v := by
  have hle : S.signedGroup ≤ formIsometryGroup (S.orthogonalForm hcyc) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · intro u v
      have hh := S.orthogonalForm_B hcyc u v
      simpa only [S.B_apply, map_neg, LinearMap.neg_apply, neg_neg] using hh
    · have : g = S.signedReflection := Set.mem_singleton_iff.mp hg
      subst g
      intro u v
      have hh := S.orthogonalForm_U hcyc u v
      simpa only [S.signedReflection_apply, map_neg, LinearMap.neg_apply, neg_neg] using hh
  exact hle hg u v

omit [FiniteDimensional ℝ V] in
/-- Inversion symmetry of the orbit observation follows from the symmetric
invariant form, rather than from an assumed orbit-pairing inequality. -/
theorem μ_signedGroup_inverse (hcyc : S.LaurentCyclic) (hν : S.ν = -1)
    (g : V ≃ₗ[ℝ] V) (hg : g ∈ S.signedGroup) :
    S.μ (g.symm S.e) = S.μ (g S.e) := by
  have hinv := S.orthogonalForm_signedGroup hcyc g hg S.e (g.symm S.e)
  rw [g.apply_symm_apply] at hinv
  calc
    S.μ (g.symm S.e) = S.orthogonalForm hcyc S.e (g.symm S.e) :=
      (S.orthogonalForm_e_left hcyc _).symm
    _ = S.orthogonalForm hcyc (g S.e) S.e := hinv.symm
    _ = S.orthogonalForm hcyc S.e (g S.e) :=
      (S.orthogonalForm_symmetric hcyc hν).eq _ _
    _ = S.μ (g S.e) := S.orthogonalForm_e_left hcyc _

/-- `lem:normal-odd`(c), for the actual signed group and constructed form. -/
theorem odd_orbit_pairing (hcyc : S.LaurentCyclic) (hν : S.ν = -1)
    (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates)
    (g : V ≃ₗ[ℝ] V) (hg : g ∈ S.signedGroup) :
    2 ≤ S.orthogonalForm hcyc S.e (g S.e) ∧
      (S.orthogonalForm hcyc S.e (g S.e) = 2 ↔ g S.e = S.e) := by
  simp only [S.orthogonalForm_e_left]
  have hμe : S.μ S.e = 2 := by norm_num [S.μ_apply, S.c_e, S.h_e, hν]
  apply orbit_pairing S.oddOrbitCone S.oddOrbitCone_closed S.e S.μ S.signedGroup
    S.signedReflection S.signedReflection_mem_signedGroup S.signedReflection_formula
    S.e_mem_oddOrbitCone hμe S.oddOrbitCone_group_invariant (S.μ_nonneg_oddOrbitCone hpos)
    _ g hg (S.μ_signedGroup_inverse hcyc hν g hg)
  intro w hw hzero
  by_contra hw0
  have := S.μ_pos_oddOrbitCone hpos hsep hw hw0
  linarith

/-- All assertions of `lem:normal-odd`, referring to the literal closed
orbit cone and to the constructed invariant form. -/
structure NormalOddFacts (hcyc : S.LaurentCyclic) : Prop where
  closed : IsClosed (S.oddOrbitCone : Set V)
  salient : HGM.ConeSystems.Salient (S.oddOrbitCone : Set V)
  interior_nonempty : (interior (S.oddOrbitCone : Set V)).Nonempty
  X_image : S.X '' (S.oddOrbitCone : Set V) = S.oddOrbitCone
  negU_image : S.signedReflection '' (S.oddOrbitCone : Set V) = S.oddOrbitCone
  negE_image : S.negativeReverser '' (S.oddOrbitCone : Set V) = S.oddOrbitCone
  c_nonneg : ∀ v ∈ S.oddOrbitCone, 0 ≤ S.c v
  h_nonneg : ∀ v ∈ S.oddOrbitCone, 0 ≤ S.h v
  seed_interior : S.e ∈ interior (S.oddOrbitCone : Set V)
  μ_pos : ∀ v ∈ S.oddOrbitCone, v ≠ 0 → 0 < S.μ v
  pairing : ∀ g ∈ S.signedGroup,
    2 ≤ S.orthogonalForm hcyc S.e (g S.e) ∧
      (S.orthogonalForm hcyc S.e (g S.e) = 2 ↔ g S.e = S.e)

/-- `lem:normal-odd` from the cyclic and observable rank-one realization. -/
theorem normal_odd (hcyc : S.LaurentCyclic) (hν : S.ν = -1)
    (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates)
    (hcycA : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    S.NormalOddFacts hcyc where
  closed := S.oddOrbitCone_closed
  salient := S.oddOrbitCone_salient hpos hsep
  interior_nonempty := S.oddOrbitCone_interior_nonempty hcycA
  X_image := S.oddOrbitCone_X_image
  negU_image := S.oddOrbitCone_reflection_image
  negE_image := S.oddOrbitCone_negativeReverser_image hν
  c_nonneg := S.c_nonneg_oddOrbitCone hpos
  h_nonneg := S.h_nonneg_oddOrbitCone hpos
  seed_interior := S.e_mem_interior_oddOrbitCone hpos hsep hcycA
  μ_pos := fun _v hv hv0 => S.μ_pos_oddOrbitCone hpos hsep hv hv0
  pairing := S.odd_orbit_pairing hcyc hν hpos hsep

/-- Complete abstract rank-one version of `lem:normal-odd`. Coprimality
supplies cyclicity and observation separation, so the hypotheses assume
neither cone properness nor any orbit-pairing bound. -/
theorem normal_odd_of_coprime_charpoly (hν : S.ν = -1)
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly)
    (hpos : S.PositiveOdd) : ∃ hcyc : S.LaurentCyclic, S.NormalOddFacts hcyc := by
  obtain ⟨hcycA, _, hirred⟩ := HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    S.A.toLinearMap S.B.toLinearMap S.e (S.φ.comp S.B.toLinearMap) S.A_sub_B hcop
  have hspan : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤ := by
    change Submodule.span ℝ (Set.range fun n : ℕ => (S.A.toLinearMap ^ n) S.e) = ⊤ at hcycA
    simpa only [LinearEquiv.pow_apply, Module.End.pow_apply] using hcycA
  exact ⟨S.laurentCyclic_of_cyclic hcycA,
    S.normal_odd _ hν hpos (S.observationSeparates_of_irreducible hirred) hspan⟩

end Analytic

end HGM.RankOneSystem
