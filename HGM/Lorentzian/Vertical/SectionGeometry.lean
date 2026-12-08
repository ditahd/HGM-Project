import HGM.Lorentzian.Vertical.OrbitSections
import HGM.Lorentzian.Vertical.SectionGeodesics
import HGM.Lorentzian.Vertical.SectionIsometry
import Mathlib.Analysis.Calculus.DSlope

/-!
# Hyperbolic geometry of the sections in Theorem 8.2

The distance and the infinitesimal line element agree on arbitrary
differentiable curves. Linear sections inherit this distance and contain
the unique complete geodesic through each pair of their points.
-/

noncomputable section

open Filter Topology

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ}

private theorem distance_speed_at (γ : ℝ → Sheet N) {t r : ℝ} (htr : t ≠ r)
    (ht : dslope Real.sinh 0 (distance (γ t) (γ r)) ≠ 0) :
    let W := dslope (fun t => (γ t).val) r
    let d := fun t => distance (γ t) (γ r)
    let L := dslope Real.sinh 0
    (-Q2R N (W t) (W t)) * (Real.cosh (d t) + 1) / (2 * L (d t) ^ 2) =
      (d t / (t - r)) ^ 2 := by
  intro W d L
  change L (d t) ≠ 0 at ht
  have ht' : t - r ≠ 0 := sub_ne_zero.mpr htr
  have hdiff : (t - r) • W t = (γ t).val - (γ r).val := sub_smul_dslope _ r t
  have hs : d t * L (d t) = Real.sinh (d t) := by
    simpa [L] using sub_smul_dslope Real.sinh 0 (d t)
  have hc : Real.cosh (d t) = Q2R N (γ t).val (γ r).val :=
    Real.cosh_arcosh (one_le_pair _ _)
  have hp : (t - r) ^ 2 * Q2R N (W t) (W t) = 2 - 2 * Real.cosh (d t) := by
    have h := congrArg (fun v => Q2R N v v) hdiff
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply,
      (γ t).property.1, (γ r).property.1, (Q2R_isSymm N).eq (γ r).val (γ t).val, ← hc] at h
    linarith
  have hs' := Real.cosh_sq_sub_sinh_sq (d t)
  rw [← hs] at hs'
  change -Q2R N (W t) (W t) * (Real.cosh (d t) + 1) / (2 * L (d t) ^ 2) =
    (d t / (t - r)) ^ 2
  field_simp
  linear_combination -(Real.cosh (d t) + 1) * hp + 2 * hs'

/-- Squared metric speed along a differentiable curve on the hyperboloid. -/
theorem distance_speed (γ : ℝ → Sheet N) {w : HatR N} {r : ℝ}
    (hw : HasDerivAt (fun t => (γ t).val) w r) :
    Tendsto (fun t => (distance (γ t) (γ r) / (t - r)) ^ 2)
      (𝓝[≠] r) (𝓝 (-Q2R N w w)) := by
  let W := dslope (fun t => (γ t).val) r
  let d := fun t => distance (γ t) (γ r)
  let L := dslope Real.sinh 0
  have hW : ContinuousAt W r := continuousAt_dslope_same.mpr hw.differentiableAt
  have hWr : W r = w := by unfold W; rw [dslope_same, hw.deriv]
  have hγ : ContinuousAt γ r := tendsto_subtype_rng.mpr hw.continuousAt
  have hpγ : ContinuousAt (fun t => (γ t, γ r)) r := hγ.prodMk continuousAt_const
  have hc := ContinuousAt.comp (f := fun t => (γ t, γ r))
    (x := r) (continuous_distance (N := N)).continuousAt hpγ
  have hd : ContinuousAt d r := hc
  have hdr : d r = 0 := (distance_eq_zero _ _).mpr rfl
  have hL : ContinuousAt L 0 :=
    continuousAt_dslope_same.mpr (Real.hasDerivAt_sinh 0).differentiableAt
  have hL0 : L 0 = 1 := by unfold L; rw [dslope_same, (Real.hasDerivAt_sinh 0).deriv, Real.cosh_zero]
  have hLd : ContinuousAt (fun t => L (d t)) r := hL.comp_of_eq hd hdr
  have hq : ContinuousAt (fun t => Q2R N (W t) (W t)) r := by
    simp only [Q2R_apply]
    fun_prop
  let F := fun t => -Q2R N (W t) (W t) * (Real.cosh (d t) + 1) / (2 * L (d t) ^ 2)
  have hF : ContinuousAt F r := by
    apply (hq.neg.mul ((Real.continuous_cosh.continuousAt.comp hd).add continuousAt_const)).div
      (continuousAt_const.mul (hLd.pow 2))
    simp [hdr, hL0]
  have he : F r = -Q2R N w w := by simp [F, hWr, hdr, hL0]; ring
  rw [← he]
  apply (hF.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hne : ∀ᶠ t in 𝓝[≠] r, L (d t) ≠ 0 :=
    (hLd.eventually_ne (by simp [hdr, hL0])).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, self_mem_nhdsWithin] with t ht htr
  exact distance_speed_at γ htr ht

/-- In upper half-space coordinates the squared speed for the distance
is exactly the Poincaré line element. -/
theorem upperDistance_speed (γ : ℝ → Upper N) {u : EuclideanSpace ℝ (Fin N)} {b r : ℝ}
    (hy : HasDerivAt (fun t => (γ t).val.1) u r)
    (hh : HasDerivAt (fun t => (γ t).val.2) b r) :
    Tendsto (fun t => (upperDistance (γ t) (γ r) / (t - r)) ^ 2)
      (𝓝[≠] r) (𝓝 ((‖u‖ ^ 2 + b ^ 2) / (γ r).val.2 ^ 2)) := by
  obtain ⟨w, hw, hq⟩ := chart_speed hy hh (γ r).property
  rw [← hq]
  exact distance_speed (fun t => chart N (γ t)) hw

/-- A section through the pole of linear dimension `m + 2` is a
complete, totally geodesic copy of hyperbolic `(m + 1)`-space. Its finite
ideal boundary consists precisely of the normalized null vectors in the section. -/
theorem lorentz_section_geodesic (V : Submodule ℝ (HatR N)) (he : eHatR N ∈ V)
    {m : ℕ} (hd : Module.finrank ℝ V = m + 2) :
    CompleteSpace (SectionPoint V) ∧
    Nonempty (SectionPoint V ≃ᵢ SectionPoint (⊤ : Submodule ℝ (HatR m))) ∧
    (∀ x y : Upper N, x ∈ slice V → y ∈ slice V →
      (∃! γ : ℝ → Upper N, γ 0 = x ∧ γ 1 = y ∧
        ∀ s t, upperDistance (γ s) (γ t) = |s - t| * upperDistance x y) ∧
      ∀ t, upperGeodesic x y t ∈ slice V) ∧
    finiteBoundary V = {y | bdryHat y ∈ V} := by
  exact ⟨section_complete V, section_isometry V he hd,
    fun x y hx hy => ⟨existsUnique_upperGeodesic x y, upperGeodesic_mem V hx hy⟩,
    Set.ext (mem_finiteBoundary V he)⟩

end HGM.Lorentzian.HalfSpace
