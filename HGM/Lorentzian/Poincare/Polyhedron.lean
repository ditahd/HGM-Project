import HGM.Lorentzian.Poincare.Quotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Local Homeomorphism, Radial Geodesic Lifting, and Unconditional `EpsteinPetronioPoincare`

This module completes the unconditional proof of
`HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare` on top of
`HGM.Lorentzian.PoincareQuotient` and `HGM.Core.SphereSimplyConnected`:

1. **Active-normal subspace `W y` and Master Scaling Lemma (`Section 1`)**:
   Shows that inside the saturated star `StarCl y (starRadius y)`, cell containment and
   quotient identifications depend only on the orthogonal projection onto `W y` up to
   positive scaling; reduces `IsLocalHomeomorphAt devMap y` to bijectivity of the
   transverse spherical link map `π_link : LinkSet y δ → S(W y)`.
2. **Base cases `c = 0`, `c = 1`, and `c = 2` (`Section 2`)**:
   - `c = 0`: interior points have no active facets (`devMap` bijective on `StarCl`).
   - `c = 1`: unique active facet (`unique_facet_preserved`), two antipodal rays `{±u₀}`.
   - `c = 2`: every cell has exactly `2` active facets; `cert.ridge_classification` and
     `cert.ridge_cycles_single_winding` produce `d * L` consecutive counterclockwise wedges
     in `S(W y) ≅ S¹` tiling `[0, 2π]` end-to-end with zero fold-back.
3. **Inductive step `3 ≤ c ≤ 8` and `isLocalHomeomorph_devMap` (`Section 3`)**:
   For `3 ≤ c ≤ 8`, proves `LinkSet y δ` is compact, Hausdorff, nonempty, and connected,
   every point `z ∈ LinkSet y δ` has `codim z.1 < c`, so `π_link` is a local homeomorphism
   onto the simply-connected, locally path-connected sphere `S(W y)` (`SphereSimplyConnected`),
   hence a homeomorphism and bijective.
4. **Global bijection via radial geodesic lifting and unconditional `EpsteinPetronioPoincare` (`Section 4`)**:
   Proves 1-Lipschitz height growth along geodesic lifts, uniform local-section radius on
   bounded-height sublevels, global continuous section `s : H8 p → Ỹ`, bijectivity of `devMap`,
   interior orbit disjointness, and `theorem epsteinPetronioPoincare_proved`.
-/

noncomputable section

open Filter Topology Metric Set
open scoped BigOperators RealInnerProductSpace unitInterval
open HGM.Core.HoroballCusp
open HGM.Core.CollarThinness
open HGM.Core.SphereSimplyConnected
open HGM.Lorentzian.PolyhedralBarrier
open HGM.Lorentzian.PoincareBarrier
open HGM.Lorentzian.PoincareGeometry

namespace HGM.Lorentzian.PoincarePolyhedron

/-- Normalize a nonzero vector in a real inner product space onto the unit sphere. -/
private def unitW {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (hv : v ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨(‖v‖⁻¹) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

namespace PoincareCtx

variable (C : PoincareCtx)

lemma mkY_eq_of_eqv {a b : C.Gam × C.DH} (h : C.Eqv a b) : C.mkY a.1 a.2 = C.mkY b.1 b.2 :=
  Quotient.sound h

/-! ### 1. Active-normal subspace `W y`, tangent cones, and Master Scaling Lemma -/

/-- Outward normal `γ · r_g` viewed inside `OrthVec (devMap y).val _` when `g` is active at `cellPt y γ`. -/
def activeNormal (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
    (g : IntOrthGroup G_UA7) (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0) :
    OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y)) :=
  ⟨applyReal γ.1 (bisectorNormal g C.p), by
    have hpt : (C.cellPt y γ hγ).1.val = applyReal γ.1⁻¹ (C.devMap y).val := rfl
    rw [B_R_symm (C.devMap y).val, B_R_applyReal_left, B_R_symm]
    exact hfx⟩

@[simp] lemma activeNormal_val (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
    (g : IntOrthGroup G_UA7) (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0) :
    (C.activeNormal y γ hγ g hfx).val = applyReal γ.1 (bisectorNormal g C.p) := rfl

lemma activeNormal_ne_zero (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
    (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret)
    (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0) :
    C.activeNormal y γ hγ g hfx ≠ 0 := by
  intro h0
  have hnorm : B_R (C.activeNormal y γ hγ g hfx).val (C.activeNormal y γ hγ g hfx).val = 0 := by
    rw [h0, OrthVec.zero_val, B_R_zero_left]
  rw [activeNormal_val, B_R_applyReal] at hnorm
  linarith [C.bisectorNormal_norm_pos hg]

/-- Span `W_y ⊆ OrthVec (devMap y)` of all active facet normals across all cells meeting `y`. -/
def W (y : C.Ytilde) : Submodule ℝ (OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))) :=
  Submodule.span ℝ {u | ∃ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (g : IntOrthGroup G_UA7)
    (_ : g ∈ C.G_ret) (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0),
    u = C.activeNormal y γ hγ g hfx}

/-- Active-normal rank `c(y) = dim W_y ∈ {0, …, 8}`. -/
def codim (y : C.Ytilde) : ℕ := Module.finrank ℝ (C.W y)

lemma activeNormal_mem_W (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
    (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret)
    (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0) :
    C.activeNormal y γ hγ g hfx ∈ C.W y :=
  Submodule.subset_span ⟨γ, hγ, g, hg, hfx, rfl⟩

lemma W_hasOrthogonalProjection (y : C.Ytilde) : (C.W y).HasOrthogonalProjection := by
  haveI : FiniteDimensional ℝ (C.W y) := inferInstance
  haveI : CompleteSpace (C.W y) := FiniteDimensional.complete ℝ (C.W y)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (K := C.W y)

/-- Tangent cone `K_γ ⊆ OrthVec (devMap y)` of cell `γ ∈ cellSet y`. -/
def cellCone (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y) :
    Set (OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))) :=
  {u | ∀ (g : IntOrthGroup G_UA7) (_ : g ∈ C.G_ret)
    (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0),
    inner ℝ u (C.activeNormal y γ hγ g hfx) ≤ 0}

lemma gnomMap_coeff_pos {q : H8 C.p}
    {u : OrthVec q.val (H8_B_self_neg C.hpp q)} (hu : ‖u‖ < Real.sqrt (mu C.p)) :
    0 < Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖u‖ ^ 2) := by
  have hμ := C.mu_pos
  have hsq : ‖u‖ ^ 2 < mu C.p := by
    have := pow_lt_pow_left₀ hu (norm_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hμ.le] at this
  exact div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr (by linarith))

lemma B_R_gnomMap_active_iff {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu : ‖u‖ < Real.sqrt (mu C.p))
    {g : IntOrthGroup G_UA7} (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0) :
    B_R (C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u hu)).val (bisectorNormal g C.p) =
      (Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖u‖ ^ 2)) *
        inner ℝ u (C.activeNormal y γ hγ g hfx) := by
  rw [actΓ_val, B_R_applyReal_left, Subgroup.coe_inv, inv_inv, B_R_gnomMap_general]
  have hq0 : B_R (C.devMap y).val (applyReal γ.1 (bisectorNormal g C.p)) = 0 :=
    (C.activeNormal y γ hγ g hfx).orth
  rw [hq0, zero_add]; rfl

/-- Within `‖u‖ ≤ C.starRadius y`, `γ⁻¹ (gnomMap q u) ∈ D_H` iff `u ∈ cellCone y γ`. -/
lemma mem_cellCone_iff_DH {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu_le : ‖u‖ ≤ C.starRadius y) :
    u ∈ C.cellCone y γ hγ ↔
      ∀ h ∈ C.G_ret,
        B_R (C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u
          (lt_of_le_of_lt hu_le (C.starRadius_lt_sqrt_mu y)))).val (bisectorNormal h C.p) ≤ 0 := by
  have hu_lt : ‖u‖ < Real.sqrt (mu C.p) := lt_of_le_of_lt hu_le (C.starRadius_lt_sqrt_mu y)
  have hcpos := C.gnomMap_coeff_pos hu_lt
  constructor
  · intro huC h hh
    by_cases hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) = 0
    · rw [C.B_R_gnomMap_active_iff hγ hu_lt hfx]
      exact mul_nonpos_of_nonneg_of_nonpos hcpos.le (huC h hh hfx)
    · have hneg : B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) < 0 :=
        lt_of_le_of_ne ((C.cellPt y γ hγ).2 h hh) hfx
      rw [actΓ_val, B_R_applyReal_left, Subgroup.coe_inv, inv_inv, B_R_gnomMap_general]
      exact le_of_lt (mul_neg_of_pos_of_neg hcpos (C.starRadius_inactive_neg hγ hh hneg hu_le))
  · intro hDH g hg hfx
    have h1 := hDH g hg
    rw [C.B_R_gnomMap_active_iff hγ hu_lt hfx] at h1
    exact nonpos_of_mul_nonpos_right h1 hcpos

/-- Local lift of `u ∈ cellCone y γ` (`‖u‖ ≤ starRadius y`) into `D_H` for cell `γ`. -/
def cellLiftDH {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu_le : ‖u‖ ≤ C.starRadius y) (huC : u ∈ C.cellCone y γ hγ) : C.DH :=
  ⟨C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u (lt_of_le_of_lt hu_le (C.starRadius_lt_sqrt_mu y))),
    (C.mem_cellCone_iff_DH hγ hu_le).mp huC⟩

lemma devMap_cellLiftDH {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu_le : ‖u‖ ≤ C.starRadius y) (huC : u ∈ C.cellCone y γ hγ) :
    C.devMap (C.mkY γ (C.cellLiftDH hγ hu_le huC)) =
      gnomMap C.p C.hpp (C.devMap y) u (lt_of_le_of_lt hu_le (C.starRadius_lt_sqrt_mu y)) := by
  simp only [devMap_mkY, cellLiftDH, C.actΓ_apply_inv]

lemma cellLiftDH_wall_iff {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu_le : ‖u‖ ≤ C.starRadius y) (huC : u ∈ C.cellCone y γ hγ)
    {g : IntOrthGroup G_UA7} (hg : g ∈ C.G_ret) :
    B_R (C.cellLiftDH hγ hu_le huC).1.val (bisectorNormal g C.p) = 0 ↔
      ∃ hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0,
        inner ℝ u (C.activeNormal y γ hγ g hfx) = 0 := by
  have hu_lt := lt_of_le_of_lt hu_le (C.starRadius_lt_sqrt_mu y)
  have hcpos := C.gnomMap_coeff_pos hu_lt
  constructor
  · intro h0
    have hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0 := by
      by_contra hne
      have hneg : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) < 0 :=
        lt_of_le_of_ne ((C.cellPt y γ hγ).2 g hg) hne
      have hlt : B_R (C.cellLiftDH hγ hu_le huC).1.val (bisectorNormal g C.p) < 0 := by
        change B_R (C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u hu_lt)).val (bisectorNormal g C.p) < 0
        rw [actΓ_val, B_R_applyReal_left, Subgroup.coe_inv, inv_inv, B_R_gnomMap_general]
        exact mul_neg_of_pos_of_neg hcpos (C.starRadius_inactive_neg hγ hg hneg hu_le)
      linarith
    refine ⟨hfx, ?_⟩
    change B_R (C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u hu_lt)).val (bisectorNormal g C.p) = 0 at h0
    rw [C.B_R_gnomMap_active_iff hγ hu_lt hfx] at h0
    exact (mul_eq_zero.mp h0).resolve_left hcpos.ne'
  · rintro ⟨hfx, hin⟩
    change B_R (C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u hu_lt)).val (bisectorNormal g C.p) = 0
    rw [C.B_R_gnomMap_active_iff hγ hu_lt hfx, hin, mul_zero]

/-- **Master Scaling Lemma (part A — orthogonal directions)**:
if `v ∈ (W y)ᗮ` (`‖v‖ ≤ starRadius y`), then `v ∈ cellCone y γ` for every `γ ∈ cellSet y`,
and ALL cells `γ₁, γ₂ ∈ cellSet y` glue to the SAME point of `Ỹ` at `v`! -/
lemma cellLiftDH_eq_of_mem_orth {y : C.Ytilde}
    {v : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hv_le : ‖v‖ ≤ C.starRadius y)
    (hv_orth : ∀ w ∈ C.W y, inner ℝ v w = 0) :
    (∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), v ∈ C.cellCone y γ hγ) ∧
    ∀ (γ₁ : C.Gam) (hγ₁ : γ₁ ∈ C.cellSet y) (γ₂ : C.Gam) (hγ₂ : γ₂ ∈ C.cellSet y),
      C.mkY γ₁ (C.cellLiftDH hγ₁ hv_le (fun g hg hfx => le_of_eq (hv_orth _ (C.activeNormal_mem_W y γ₁ hγ₁ g hg hfx)))) =
      C.mkY γ₂ (C.cellLiftDH hγ₂ hv_le (fun g hg hfx => le_of_eq (hv_orth _ (C.activeNormal_mem_W y γ₂ hγ₂ g hg hfx)))) := by
  have hvC : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), v ∈ C.cellCone y γ hγ :=
    fun γ hγ g hg hfx => le_of_eq (hv_orth _ (C.activeNormal_mem_W y γ hγ g hg hfx))
  refine ⟨hvC, fun γ₁ hγ₁ γ₂ hγ₂ => ?_⟩
  have heqv : C.Eqv (γ₁, C.cellPt y γ₁ hγ₁) (γ₂, C.cellPt y γ₂ hγ₂) :=
    Quotient.exact ((C.mkY_cellPt hγ₁).trans (C.mkY_cellPt hγ₂).symm)
  -- Induct on `heqv` keeping endpoints in `cellSet y`!
  have hind : ∀ {a b : C.Gam × C.DH}, C.Eqv a b →
      (ha : a.1 ∈ C.cellSet y) → a.2 = C.cellPt y a.1 ha →
      ∀ (hb : b.1 ∈ C.cellSet y),
        C.mkY a.1 (C.cellLiftDH ha hv_le (hvC a.1 ha)) =
        C.mkY b.1 (C.cellLiftDH hb hv_le (hvC b.1 hb)) := by
    intro a b hab
    induction hab with
    | rel a b hs =>
      intro ha ha_pt hb
      cases hs with
      | stab γ x =>
        have hstep := C.mkY_stab γ (C.cellLiftDH ha hv_le (hvC γ ha))
        have hpt : C.J_DH (C.cellLiftDH ha hv_le (hvC γ ha)) = C.cellLiftDH hb hv_le (hvC (γ * C.JΓ) hb) := by
          apply Subtype.ext
          change C.actΓ C.JΓ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.JΓ)⁻¹ _
          rw [mul_inv_rev, C.JΓ_inv, C.actΓ_mul]
        rwa [hpt] at hstep
      | side γ x g hg hfx =>
        have hfx_pt : B_R (C.cellPt y γ ha).1.val (bisectorNormal g C.p) = 0 := by rwa [← ha_pt]
        have hwall : B_R (C.cellLiftDH ha hv_le (hvC γ ha)).1.val (bisectorNormal g C.p) = 0 :=
          (C.cellLiftDH_wall_iff ha hv_le (hvC γ ha) hg).mpr
            ⟨hfx_pt, hv_orth _ (C.activeNormal_mem_W y γ ha g hg hfx_pt)⟩
        have hstep := C.mkY_side γ (C.cellLiftDH ha hv_le (hvC γ ha)) g hg hwall
        have hpt : C.sideMap g hg (C.cellLiftDH ha hv_le (hvC γ ha)) hwall =
            C.cellLiftDH hb hv_le (hvC (γ * C.facetΓ g hg) hb) := by
          apply Subtype.ext
          change C.actΓ (C.facetΓ g hg)⁻¹ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.facetΓ g hg)⁻¹ _
          rw [mul_inv_rev, C.actΓ_mul]
        rwa [hpt] at hstep
    | refl _ => intro _ _ _; rfl
    | symm a b hab ih =>
      intro hb hb_pt ha
      have ha_pt : a.2 = C.cellPt y a.1 ha := by
        have hmk : C.mkY a.1 a.2 = y := by
          rw [C.mkY_eq_of_eqv hab, hb_pt, C.mkY_cellPt hb]
        exact C.cellPt_eq_of_mkY hmk
      exact (ih ha ha_pt hb).symm
    | trans a b c hab hbc ih1 ih2 =>
      intro ha ha_pt hc
      have hb : b.1 ∈ C.cellSet y := by
        refine ⟨b.2, ?_⟩
        rw [← C.mkY_eq_of_eqv hab, ha_pt, C.mkY_cellPt ha]
      have hb_pt : b.2 = C.cellPt y b.1 hb := by
        have hmk : C.mkY b.1 b.2 = y := by rw [← C.mkY_eq_of_eqv hab, ha_pt, C.mkY_cellPt ha]
        exact C.cellPt_eq_of_mkY hmk
      exact (ih1 ha ha_pt hb).trans (ih2 hb hb_pt hc)
  exact hind heqv hγ₁ rfl hγ₂

/-- **Master Scaling Lemma (part B — positive scaling on `W y`)**:
if `u, v ∈ OrthVec (devMap y)` (`‖u‖, ‖v‖ ≤ starRadius y`) satisfy `⟪v, w⟫ = c * ⟪u, w⟫` for all
`w ∈ W y` with `c > 0`, then `u ∈ cellCone y γ ↔ v ∈ cellCone y γ`, and for all `γ₁, γ₂ ∈ cellSet y`,
`[γ₁, lift u γ₁] = [γ₂, lift u γ₂] ↔ [γ₁, lift v γ₁] = [γ₂, lift v γ₂]`! -/
lemma cellLiftDH_eq_iff_of_pos_scale {y : C.Ytilde}
    {u v : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu_le : ‖u‖ ≤ C.starRadius y) (hv_le : ‖v‖ ≤ C.starRadius y)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ w ∈ C.W y, inner ℝ v w = c * inner ℝ u w) :
    (∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), u ∈ C.cellCone y γ hγ ↔ v ∈ C.cellCone y γ hγ) ∧
    ∀ (γ₁ : C.Gam) (hγ₁ : γ₁ ∈ C.cellSet y) (γ₂ : C.Gam) (hγ₂ : γ₂ ∈ C.cellSet y)
      (hu1 : u ∈ C.cellCone y γ₁ hγ₁) (hu2 : u ∈ C.cellCone y γ₂ hγ₂)
      (hv1 : v ∈ C.cellCone y γ₁ hγ₁) (hv2 : v ∈ C.cellCone y γ₂ hγ₂),
      C.mkY γ₁ (C.cellLiftDH hγ₁ hu_le hu1) = C.mkY γ₂ (C.cellLiftDH hγ₂ hu_le hu2) ↔
      C.mkY γ₁ (C.cellLiftDH hγ₁ hv_le hv1) = C.mkY γ₂ (C.cellLiftDH hγ₂ hv_le hv2) := by
  have hcone_iff : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), u ∈ C.cellCone y γ hγ ↔ v ∈ C.cellCone y γ hγ := by
    intro γ hγ
    constructor
    · intro hu g hg hfx
      rw [hscale _ (C.activeNormal_mem_W y γ hγ g hg hfx)]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (hu g hg hfx)
    · intro hv g hg hfx
      have h1 := hv g hg hfx
      rw [hscale _ (C.activeNormal_mem_W y γ hγ g hg hfx)] at h1
      exact nonpos_of_mul_nonpos_right h1 hc
  -- Prove one direction for any pair `(u', v')` related by a positive scalar `c' > 0`
  have hdir : ∀ {u' v' : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
      (hu' : ‖u'‖ ≤ C.starRadius y) (hv' : ‖v'‖ ≤ C.starRadius y)
      {c' : ℝ} (_ : 0 < c') (hsc : ∀ w ∈ C.W y, inner ℝ v' w = c' * inner ℝ u' w)
      {γ₁ : C.Gam} (hγ₁ : γ₁ ∈ C.cellSet y) {γ₂ : C.Gam} (hγ₂ : γ₂ ∈ C.cellSet y)
      (hu1 : u' ∈ C.cellCone y γ₁ hγ₁) (hu2 : u' ∈ C.cellCone y γ₂ hγ₂)
      (hv1 : v' ∈ C.cellCone y γ₁ hγ₁) (hv2 : v' ∈ C.cellCone y γ₂ hγ₂),
      C.mkY γ₁ (C.cellLiftDH hγ₁ hu' hu1) = C.mkY γ₂ (C.cellLiftDH hγ₂ hu' hu2) →
      C.mkY γ₁ (C.cellLiftDH hγ₁ hv' hv1) = C.mkY γ₂ (C.cellLiftDH hγ₂ hv' hv2) := by
    intro u' v' hu' hv' c' hc' hsc γ₁ hγ₁ γ₂ hγ₂ hu1 hu2 hv1 hv2 heq
    have hcone' : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), u' ∈ C.cellCone y γ hγ → v' ∈ C.cellCone y γ hγ :=
      fun γ hγ hu g hg hfx => by
        rw [hsc _ (C.activeNormal_mem_W y γ hγ g hg hfx)]
        exact mul_nonpos_of_nonneg_of_nonpos hc'.le (hu g hg hfx)
    have hu'_lt := lt_of_le_of_lt hu' (C.starRadius_lt_sqrt_mu y)
    have hq_u' : gnomMap C.p C.hpp (C.devMap y) u' hu'_lt =
        C.actΓ γ₁ (C.cellLiftDH hγ₁ hu' hu1).1 := by
      simp [cellLiftDH, C.actΓ_apply_inv]
    have hpre1 : (γ₁, C.cellLiftDH hγ₁ hu' hu1) ∈ C.StarPreCl y (C.starRadius y) := by
      refine ⟨hγ₁, ?_⟩
      rw [← hq_u', gnomInv_gnomMap]; exact hu'
    have hind : ∀ {a b : C.Gam × C.DH}, C.Eqv a b →
        a ∈ C.StarPreCl y (C.starRadius y) →
        C.actΓ a.1 a.2.1 = gnomMap C.p C.hpp (C.devMap y) u' hu'_lt →
        ∃ (ha : a.1 ∈ C.cellSet y) (hb : b.1 ∈ C.cellSet y)
          (hva : v' ∈ C.cellCone y a.1 ha) (hvb : v' ∈ C.cellCone y b.1 hb),
          C.mkY a.1 (C.cellLiftDH ha hv' hva) = C.mkY b.1 (C.cellLiftDH hb hv' hvb) := by
      intro a b hab
      induction hab with
      | rel a b hs =>
        intro ha hdev_a
        have hb_pre := C.starPreCl_saturated le_rfl ha (Relation.EqvGen.rel _ _ hs)
        have ha_u : u' ∈ C.cellCone y a.1 ha.1 := by
          rw [C.mem_cellCone_iff_DH ha.1 hu']
          have hax : C.actΓ a.1⁻¹ (gnomMap C.p C.hpp (C.devMap y) u' hu'_lt) = a.2.1 := by
            rw [← hdev_a, C.actΓ_inv_apply]
          rw [hax]; exact a.2.2
        have hb_u : u' ∈ C.cellCone y b.1 hb_pre.1 := by
          rw [C.mem_cellCone_iff_DH hb_pre.1 hu']
          have hbx : C.actΓ b.1⁻¹ (gnomMap C.p C.hpp (C.devMap y) u' hu'_lt) = b.2.1 := by
            rw [← hdev_a, C.devMap_step hs, C.actΓ_inv_apply]
          rw [hbx]; exact b.2.2
        have hva := hcone' a.1 ha.1 ha_u
        have hvb := hcone' b.1 hb_pre.1 hb_u
        refine ⟨ha.1, hb_pre.1, hva, hvb, ?_⟩
        cases hs with
        | stab γ x =>
          have hstep := C.mkY_stab γ (C.cellLiftDH ha.1 hv' hva)
          have hpt : C.J_DH (C.cellLiftDH ha.1 hv' hva) = C.cellLiftDH hb_pre.1 hv' hvb := by
            apply Subtype.ext
            change C.actΓ C.JΓ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.JΓ)⁻¹ _
            rw [mul_inv_rev, C.JΓ_inv, C.actΓ_mul]
          rwa [hpt] at hstep
        | side γ x g hg hfx =>
          have hx_eq : x = C.cellLiftDH ha.1 hu' ha_u := by
            apply Subtype.ext
            change x.1 = C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) u' hu'_lt)
            rw [← hdev_a, C.actΓ_inv_apply]
          rw [hx_eq] at hfx
          obtain ⟨hfx0, hin_u⟩ := (C.cellLiftDH_wall_iff ha.1 hu' ha_u hg).mp hfx
          have hin_v : inner ℝ v' (C.activeNormal y γ ha.1 g hfx0) = 0 := by
            rw [hsc _ (C.activeNormal_mem_W y γ ha.1 g hg hfx0), hin_u, mul_zero]
          have hwall_v : B_R (C.cellLiftDH ha.1 hv' hva).1.val (bisectorNormal g C.p) = 0 :=
            (C.cellLiftDH_wall_iff ha.1 hv' hva hg).mpr ⟨hfx0, hin_v⟩
          have hstep := C.mkY_side γ (C.cellLiftDH ha.1 hv' hva) g hg hwall_v
          have hpt : C.sideMap g hg (C.cellLiftDH ha.1 hv' hva) hwall_v = C.cellLiftDH hb_pre.1 hv' hvb := by
            apply Subtype.ext
            change C.actΓ (C.facetΓ g hg)⁻¹ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.facetΓ g hg)⁻¹ _
            rw [mul_inv_rev, C.actΓ_mul]
          rwa [hpt] at hstep
      | refl a =>
        intro ha hdev_a
        have ha_u : u' ∈ C.cellCone y a.1 ha.1 := by
          rw [C.mem_cellCone_iff_DH ha.1 hu']
          have hax : C.actΓ a.1⁻¹ (gnomMap C.p C.hpp (C.devMap y) u' hu'_lt) = a.2.1 := by
            rw [← hdev_a, C.actΓ_inv_apply]
          rw [hax]; exact a.2.2
        exact ⟨ha.1, ha.1, hcone' a.1 ha.1 ha_u, hcone' a.1 ha.1 ha_u, rfl⟩
      | symm a b hab ih =>
        intro hb hdev_b
        have ha_pre := C.starPreCl_saturated le_rfl hb (Relation.EqvGen.symm _ _ hab)
        have hdev_a : C.actΓ a.1 a.2.1 = gnomMap C.p C.hpp (C.devMap y) u' hu'_lt := by
          rw [C.devMap_eqv hab, hdev_b]
        obtain ⟨ha, hb', hva, hvb, hmk⟩ := ih ha_pre hdev_a
        exact ⟨hb', ha, hvb, hva, hmk.symm⟩
      | trans a b c hab hbc ih1 ih2 =>
        intro ha hdev_a
        have hb_pre := C.starPreCl_saturated le_rfl ha hab
        have hdev_b : C.actΓ b.1 b.2.1 = gnomMap C.p C.hpp (C.devMap y) u' hu'_lt := by
          rw [← C.devMap_eqv hab, hdev_a]
        obtain ⟨ha', hb1, hva, hvb1, hmk1⟩ := ih1 ha hdev_a
        obtain ⟨hb2, hc', hvb2, hvc, hmk2⟩ := ih2 hb_pre hdev_b
        exact ⟨ha', hc', hva, hvc, hmk1.trans hmk2⟩
    obtain ⟨_, _, _, _, hmk⟩ := hind (Quotient.exact heq) hpre1 hq_u'.symm
    exact hmk
  refine ⟨hcone_iff, fun γ₁ hγ₁ γ₂ hγ₂ hu1 hu2 hv1 hv2 => ⟨?_, ?_⟩⟩
  · exact hdir hu_le hv_le hc hscale hγ₁ hγ₂ hu1 hu2 hv1 hv2
  · have hscale_inv : ∀ w ∈ C.W y, inner ℝ u w = c⁻¹ * inner ℝ v w := fun w hw => by
      rw [hscale w hw, inv_mul_cancel_left₀ hc.ne']
    exact hdir hv_le hu_le (inv_pos.mpr hc) hscale_inv hγ₁ hγ₂ hv1 hv2 hu1 hu2

/-- Transverse spherical link `Link y hδ_pos hδ_lt ⊂ Ỹ` at radius `δ ∈ (0, starRadius y)`. -/
def Link (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y) : Type :=
  {z : C.Ytilde // z ∈ C.StarOpen y (C.starRadius y) ∧
    ∃ u : Metric.sphere (0 : C.W y) 1,
      C.devMap z = gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1)
        (by
          have h1 : ‖u.1.1‖ = 1 := norm_eq_of_mem_sphere u
          rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, h1, mul_one]
          exact lt_trans hδ_lt (C.starRadius_lt_sqrt_mu y))}

instance (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y) :
    TopologicalSpace (C.Link y hδ_pos hδ_lt) := instTopologicalSpaceSubtype

instance (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y) :
    T2Space (C.Link y hδ_pos hδ_lt) := by unfold Link; infer_instance

lemma norm_smul_sphere_W {y : C.Ytilde} {δ : ℝ} (hδ_pos : 0 < δ) (u : Metric.sphere (0 : C.W y) 1) :
    ‖δ • u.1.1‖ = δ := by
  have h1 : ‖u.1.1‖ = 1 := norm_eq_of_mem_sphere u
  rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, h1, mul_one]

/-- Projection map `π_link : Link y → Metric.sphere (0 : C.W y) 1`. -/
def linkProj (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (z : C.Link y hδ_pos hδ_lt) : Metric.sphere (0 : C.W y) 1 :=
  Classical.choose z.2.2

lemma linkProj_spec (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (z : C.Link y hδ_pos hδ_lt) :
    C.devMap z.1 = gnomMap C.p C.hpp (C.devMap y) (δ • (C.linkProj y hδ_pos hδ_lt z).1.1)
      (by rw [C.norm_smul_sphere_W hδ_pos]; exact lt_trans hδ_lt (C.starRadius_lt_sqrt_mu y)) :=
  Classical.choose_spec z.2.2

lemma linkProj_eq_of_devMap (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (z : C.Link y hδ_pos hδ_lt) (u : Metric.sphere (0 : C.W y) 1)
    (h : C.devMap z.1 = gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1)
      (by rw [C.norm_smul_sphere_W hδ_pos]; exact lt_trans hδ_lt (C.starRadius_lt_sqrt_mu y))) :
    C.linkProj y hδ_pos hδ_lt z = u := by
  have hspec := C.linkProj_spec y hδ_pos hδ_lt z
  have hinv := congrArg (gnomInv C.p C.hpp (C.devMap y)) (hspec.symm.trans h)
  rw [gnomInv_gnomMap, gnomInv_gnomMap] at hinv
  apply Subtype.ext; apply Subtype.ext
  exact smul_right_injective _ hδ_pos.ne' hinv

lemma linkProj_val (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (z : C.Link y hδ_pos hδ_lt) :
    (C.linkProj y hδ_pos hδ_lt z).1.1 = δ⁻¹ • gnomInv C.p C.hpp (C.devMap y) (C.devMap z.1) := by
  rw [C.linkProj_spec y hδ_pos hδ_lt z, gnomInv_gnomMap, inv_smul_smul₀ hδ_pos.ne']

lemma linkProj_continuous (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y) :
    Continuous (C.linkProj y hδ_pos hδ_lt) := by
  apply Continuous.subtype_mk; apply Continuous.subtype_mk
  change Continuous (fun z : C.Link y hδ_pos hδ_lt => (C.linkProj y hδ_pos hδ_lt z).1.1)
  have heq : (fun z : C.Link y hδ_pos hδ_lt => (C.linkProj y hδ_pos hδ_lt z).1.1) =
      fun z => δ⁻¹ • ((gnomHomeo C.p C.hpp (C.devMap y)).symm (C.devMap z.1)).1 := by
    funext z; exact C.linkProj_val y hδ_pos hδ_lt z
  rw [heq]
  exact continuous_const.smul (continuous_subtype_val.comp
    ((gnomHomeo C.p C.hpp (C.devMap y)).symm.continuous.comp
      (C.devMap_continuous.comp continuous_subtype_val)))

/-- Cell embedding of `u ∈ S(W y) ∩ cellCone y γ` into `Link y`. -/
def linkCellEmbed (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
    (u : Metric.sphere (0 : C.W y) 1) (huC : u.1.1 ∈ C.cellCone y γ hγ) :
    C.Link y hδ_pos hδ_lt :=
  have hnorm_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by
    rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
  have hduC : δ • u.1.1 ∈ C.cellCone y γ hγ := fun g hg hfx => by
    rw [inner_smul_left]; simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (huC g hg hfx)
  ⟨C.mkY γ (C.cellLiftDH hγ hnorm_le hduC),
    ⟨(γ, C.cellLiftDH hγ hnorm_le hduC),
      ⟨hγ, by
        have h1 := C.devMap_cellLiftDH hγ hnorm_le hduC
        rw [devMap_mkY] at h1
        rw [h1, gnomInv_gnomMap, C.norm_smul_sphere_W hδ_pos]
        exact hδ_lt⟩, rfl⟩,
    ⟨u, C.devMap_cellLiftDH hγ hnorm_le hduC⟩⟩

lemma linkProj_linkCellEmbed (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
    (u : Metric.sphere (0 : C.W y) 1) (huC : u.1.1 ∈ C.cellCone y γ hγ) :
    C.linkProj y hδ_pos hδ_lt (C.linkCellEmbed y hδ_pos hδ_lt γ hγ u huC) = u :=
  C.linkProj_eq_of_devMap y hδ_pos hδ_lt _ u (C.devMap_cellLiftDH hγ _ _)

lemma linkCellEmbed_stab (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (u : Metric.sphere (0 : C.W y) 1)
    (hu1 : u.1.1 ∈ C.cellCone y γ hγ)
    (hu2 : u.1.1 ∈ C.cellCone y (γ * C.JΓ) (C.cellSet_mul_JΓ hγ)) :
    C.linkCellEmbed y hδ_pos hδ_lt γ hγ u hu1 =
    C.linkCellEmbed y hδ_pos hδ_lt (γ * C.JΓ) (C.cellSet_mul_JΓ hγ) u hu2 := by
  apply Subtype.ext
  have hdu_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
  have hdu1 : δ • u.1.1 ∈ C.cellCone y γ hγ := fun g hg hfx => by
    rw [inner_smul_left]; simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hu1 g hg hfx)
  have hdu2 : δ • u.1.1 ∈ C.cellCone y (γ * C.JΓ) (C.cellSet_mul_JΓ hγ) := fun g hg hfx => by
    rw [inner_smul_left]; simp only [conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hu2 g hg hfx)
  have hstep := C.mkY_stab γ (C.cellLiftDH hγ hdu_le hdu1)
  refine hstep.trans (congrArg (C.mkY (γ * C.JΓ)) ?_)
  apply Subtype.ext
  change C.actΓ C.JΓ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.JΓ)⁻¹ _
  rw [mul_inv_rev, C.JΓ_inv, C.actΓ_mul]

/-- Every point `z ∈ Link y` equals `linkCellEmbed y γ u` for some `γ ∈ cellSet y`. -/
lemma exists_linkCellEmbed_eq (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (z : C.Link y hδ_pos hδ_lt) :
    ∃ (γ : C.Gam) (hγ : γ ∈ C.cellSet y)
      (huC : (C.linkProj y hδ_pos hδ_lt z).1.1 ∈ C.cellCone y γ hγ),
      z = C.linkCellEmbed y hδ_pos hδ_lt γ hγ (C.linkProj y hδ_pos hδ_lt z) huC := by
  obtain ⟨⟨γ, x⟩, ⟨hγ, _⟩, hmk⟩ := z.2.1
  set u := C.linkProj y hδ_pos hδ_lt z
  have hnorm_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by
    rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
  have hnorm_lt : ‖δ • u.1.1‖ < Real.sqrt (mu C.p) :=
    lt_of_le_of_lt hnorm_le (C.starRadius_lt_sqrt_mu y)
  have hdev : C.actΓ γ x.1 = gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hnorm_lt := by
    have := C.linkProj_spec y hδ_pos hδ_lt z
    rw [← hmk] at this; exact this
  have hduC : δ • u.1.1 ∈ C.cellCone y γ hγ := by
    rw [C.mem_cellCone_iff_DH hγ hnorm_le]
    have hx_eq : C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hnorm_lt) = x.1 := by
      rw [← hdev, C.actΓ_inv_apply]
    rw [hx_eq]; exact x.2
  have huC : u.1.1 ∈ C.cellCone y γ hγ := fun g hg hfx => by
    have h1 := hduC g hg hfx
    rw [inner_smul_left] at h1; simp only [conj_trivial] at h1
    exact nonpos_of_mul_nonpos_right h1 hδ_pos
  refine ⟨γ, hγ, huC, Subtype.ext ?_⟩
  rw [← hmk]
  change C.mkY γ x = C.mkY γ (C.cellLiftDH hγ hnorm_le _)
  congr 1
  apply Subtype.ext
  change x.1 = C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hnorm_lt)
  rw [← hdev, C.actΓ_inv_apply]

/-- `Link y` is compact (finite union over `γ ∈ cellSet y` of continuous images of compact subsets of `S(W y)`). -/
lemma compactSpace_link (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y) :
    CompactSpace (C.Link y hδ_pos hδ_lt) := by
  classical
  rw [← isCompact_univ_iff, Topology.IsInducing.subtypeVal.isCompact_iff]
  change IsCompact ((Subtype.val : C.Link y hδ_pos hδ_lt → C.Ytilde) '' Set.univ)
  have himg : (Subtype.val : C.Link y hδ_pos hδ_lt → C.Ytilde) '' Set.univ =
      ⋃ γ ∈ (C.cellSet_finite y).toFinset,
        (fun u : {u : Metric.sphere (0 : C.W y) 1 //
            ∀ hγ : γ ∈ C.cellSet y, u.1.1 ∈ C.cellCone y γ hγ} =>
          if hγ : γ ∈ C.cellSet y then (C.linkCellEmbed y hδ_pos hδ_lt γ hγ u.1 (u.2 hγ)).1
          else y) '' Set.univ := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_iUnion, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨γ, hγ, huC, hw⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt w
      refine ⟨γ, hγ, ⟨C.linkProj y hδ_pos hδ_lt w, fun _ => huC⟩, ?_⟩
      rw [dif_pos hγ, ← hw]
    · rintro ⟨γ, hγ, ⟨u, hu⟩, rfl⟩
      rw [dif_pos hγ]
      exact ⟨C.linkCellEmbed y hδ_pos hδ_lt γ hγ u (hu hγ), rfl⟩
  rw [himg]
  refine (C.cellSet_finite y).toFinset.isCompact_biUnion fun γ hγ_fin => ?_
  have hγ : γ ∈ C.cellSet y := (Set.Finite.mem_toFinset _).mp hγ_fin
  have hcomp_dom : IsCompact (Set.univ : Set {u : Metric.sphere (0 : C.W y) 1 //
      ∀ hγ : γ ∈ C.cellSet y, u.1.1 ∈ C.cellCone y γ hγ}) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hsp_comp : IsCompact (Set.univ : Set (Metric.sphere (0 : C.W y) 1)) :=
      isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp (isCompact_sphere (0 : C.W y) 1))
    have hcl : IsClosed ((Subtype.val : {u : Metric.sphere (0 : C.W y) 1 //
        ∀ hγ : γ ∈ C.cellSet y, u.1.1 ∈ C.cellCone y γ hγ} → Metric.sphere (0 : C.W y) 1) '' Set.univ) := by
      classical
      have heq : ((Subtype.val : {u : Metric.sphere (0 : C.W y) 1 //
          ∀ hγ : γ ∈ C.cellSet y, u.1.1 ∈ C.cellCone y γ hγ} → Metric.sphere (0 : C.W y) 1) '' Set.univ) =
          ⋂ g ∈ C.G_ret.toFinset,
            {u : Metric.sphere (0 : C.W y) 1 |
              ∀ hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0,
                inner ℝ u.1.1 (C.activeNormal y γ hγ g hfx) ≤ 0} := by
        ext u; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_iInter, List.mem_toFinset,
          Set.mem_setOf_eq]
        constructor
        · rintro ⟨⟨_, hu⟩, rfl⟩ g hg hfx; exact hu hγ g hg hfx
        · intro hu; exact ⟨⟨u, fun _ g hg hfx => hu g hg hfx⟩, rfl⟩
      rw [heq]
      refine isClosed_biInter fun g _ => ?_
      by_cases hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0
      · have heq' : {u : Metric.sphere (0 : C.W y) 1 |
            ∀ h : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0,
              inner ℝ u.1.1 (C.activeNormal y γ hγ g h) ≤ 0} =
            {u : Metric.sphere (0 : C.W y) 1 |
              inner ℝ u.1.1 (C.activeNormal y γ hγ g hfx) ≤ 0} := by
          ext u; simp [hfx]
        rw [heq']
        have hcont_in : Continuous (fun u : Metric.sphere (0 : C.W y) 1 =>
            inner ℝ u.1.1 (C.activeNormal y γ hγ g hfx)) :=
          (continuous_subtype_val.comp continuous_subtype_val).inner continuous_const
        exact isClosed_le hcont_in continuous_const
      · have heq' : {u : Metric.sphere (0 : C.W y) 1 |
            ∀ h : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0,
              inner ℝ u.1.1 (C.activeNormal y γ hγ g h) ≤ 0} = Set.univ := by
          ext u; simp [hfx]
        rw [heq']; exact isClosed_univ
    exact hsp_comp.of_isClosed_subset hcl (Set.subset_univ _)
  have hcont_emb : Continuous (fun u : {u : Metric.sphere (0 : C.W y) 1 //
      ∀ hγ : γ ∈ C.cellSet y, u.1.1 ∈ C.cellCone y γ hγ} =>
      if hγ' : γ ∈ C.cellSet y then (C.linkCellEmbed y hδ_pos hδ_lt γ hγ' u.1 (u.2 hγ')).1 else y) := by
    have heq : (fun u : {u : Metric.sphere (0 : C.W y) 1 //
        ∀ hγ : γ ∈ C.cellSet y, u.1.1 ∈ C.cellCone y γ hγ} =>
        if hγ' : γ ∈ C.cellSet y then (C.linkCellEmbed y hδ_pos hδ_lt γ hγ' u.1 (u.2 hγ')).1 else y) =
        fun u => C.mkY γ ⟨C.actΓ γ⁻¹ (gnomHomeo C.p C.hpp (C.devMap y)
          ⟨δ • u.1.1.1, mem_ball_zero_iff.mpr
            (by rw [C.norm_smul_sphere_W hδ_pos]; exact lt_trans hδ_lt (C.starRadius_lt_sqrt_mu y))⟩),
          (C.mem_cellCone_iff_DH hγ (by rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le)).mp
            (fun g hg hfx => by
              rw [inner_smul_left]; simp only [conj_trivial]
              exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (u.2 hγ g hg hfx))⟩ := by
      funext u; rw [dif_pos hγ]; rfl
    rw [heq]
    refine continuous_quotient_mk'.comp (continuous_const.prodMk ?_)
    apply Continuous.subtype_mk
    refine (C.actΓ_continuous γ⁻¹).comp ((gnomHomeo C.p C.hpp (C.devMap y)).continuous.comp ?_)
    apply Continuous.subtype_mk
    exact continuous_const.smul (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  exact hcomp_dom.image hcont_emb

/-- **Reduction from `StarCl y δ` bijectivity to `IsLocalHomeomorphAt` (`OpenPartialHomeomorph`)**. -/
lemma isLocalHomeomorphAt_of_starCl_bij (y : C.Ytilde) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ C.starRadius y)
    (hbij : Set.BijOn C.devMap (C.StarCl y δ)
      (gnomHomeo C.p C.hpp (C.devMap y) ''
        {v : Metric.ball (0 : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))) (Real.sqrt (mu C.p)) |
          ‖v.1‖ ≤ δ})) :
    ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  let q := C.devMap y
  let gh := gnomHomeo C.p C.hpp q
  let B_cl : Set (H8 C.p) := gh '' {v | ‖v.1‖ ≤ δ}
  haveI : CompactSpace (C.StarCl y δ) := isCompact_iff_compactSpace.mp (C.isCompact_starCl hδ_le)
  have hmaps : ∀ z : C.StarCl y δ, C.devMap z.1 ∈ B_cl := fun z => hbij.mapsTo z.2
  let f_cl : C.StarCl y δ → B_cl := fun z => ⟨C.devMap z.1, hmaps z⟩
  have hf_bij : Function.Bijective f_cl := by
    refine ⟨fun a b hab => Subtype.ext (hbij.injOn a.2 b.2 (congrArg Subtype.val hab)),
      fun w => ?_⟩
    obtain ⟨z, hz, hzw⟩ := hbij.surjOn w.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  have hf_cont : Continuous f_cl := (C.devMap_continuous.comp continuous_subtype_val).subtype_mk _
  let h_cl : C.StarCl y δ ≃ₜ B_cl := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_cl hf_bij) hf_cont
  -- Open neighborhood `U = StarOpen y (δ / 2)` mapping onto `V = gh '' {v | ‖v.1‖ < δ / 2}`
  let U : Set C.Ytilde := C.StarOpen y (δ / 2)
  let V : Set (H8 C.p) := gh '' {v | ‖v.1‖ < δ / 2}
  have hU_open : IsOpen U := C.isOpen_starOpen (by linarith)
  have hU_sub : U ⊆ C.StarCl y δ := fun z ⟨a, ⟨h1, h2⟩, hmk⟩ => ⟨a, ⟨h1, by linarith⟩, hmk⟩
  have hV_sub : V ⊆ B_cl := Set.image_mono fun v (hv : ‖v.1‖ < δ / 2) => by
    change ‖v.1‖ ≤ δ; linarith
  have hV_open : IsOpen V := by
    rw [gh.isOpen_image]
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hV_eq : C.devMap '' U = V := by
    ext x
    constructor
    · rintro ⟨z, ⟨a, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨gh.symm (C.actΓ a.1 a.2.1), ?_, gh.apply_symm_apply _⟩
      exact h2
    · rintro ⟨v, hv, rfl⟩
      have hv_cl : gh v ∈ B_cl := hV_sub ⟨v, hv, rfl⟩
      let z := (h_cl.symm ⟨gh v, hv_cl⟩).1
      have hz_cl : z ∈ C.StarCl y δ := (h_cl.symm ⟨gh v, hv_cl⟩).2
      have hdev_z : C.devMap z = gh v := congrArg Subtype.val (h_cl.apply_symm_apply ⟨gh v, hv_cl⟩)
      obtain ⟨a, ⟨ha1, _⟩, ha_mk⟩ := hz_cl
      have hz_U : z ∈ U := by
        refine ⟨a, ⟨ha1, ?_⟩, ha_mk⟩
        have h1 : C.actΓ a.1 a.2.1 = gh v := by
          change C.devMap (Quotient.mk C.eqvSetoid a) = gh v
          rw [ha_mk, hdev_z]
        rw [h1]
        change ‖(gh.symm (gh v)).1‖ < δ / 2
        rw [gh.symm_apply_apply]; exact hv
      exact ⟨z, hz_U, hdev_z⟩
  classical
  let invF : H8 C.p → C.Ytilde := fun x => if hx : x ∈ B_cl then (h_cl.symm ⟨x, hx⟩).1 else y
  refine ⟨{
    toFun := C.devMap
    invFun := invF
    source := U
    target := V
    map_source' := fun z hz => hV_eq ▸ ⟨z, hz, rfl⟩
    map_target' := fun x hx => by
      have hx_cl : x ∈ B_cl := hV_sub hx
      dsimp only [invF]; rw [dif_pos hx_cl]
      obtain ⟨z, hzU, hzx⟩ := hV_eq.symm ▸ hx
      have hzeq : (h_cl.symm ⟨x, hx_cl⟩).1 = z := by
        have h1 : f_cl ⟨z, hU_sub hzU⟩ = ⟨x, hx_cl⟩ := Subtype.ext hzx
        exact congrArg Subtype.val (h_cl.symm_apply_eq.mpr h1.symm)
      rwa [hzeq]
    left_inv' := fun z hz => by
      have hcl : C.devMap z ∈ B_cl := hmaps ⟨z, hU_sub hz⟩
      dsimp only [invF]; rw [dif_pos hcl]
      exact congrArg Subtype.val (h_cl.symm_apply_apply ⟨z, hU_sub hz⟩)
    right_inv' := fun x hx => by
      have hx_cl : x ∈ B_cl := hV_sub hx
      dsimp only [invF]; rw [dif_pos hx_cl]
      exact congrArg Subtype.val (h_cl.apply_symm_apply ⟨x, hx_cl⟩)
    open_source := hU_open
    open_target := hV_open
    continuousOn_toFun := C.devMap_continuous.continuousOn
    continuousOn_invFun := by
      have hcont_B : ContinuousOn invF B_cl := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : B_cl.restrict invF = fun x : B_cl => (h_cl.symm x).1 := by
          funext x; simp [invF, x.2]
        rw [heq]
        exact continuous_subtype_val.comp h_cl.symm.continuous
      exact hcont_B.mono hV_sub },
    C.mem_starOpen_self (half_pos hδ_pos), fun _ _ => rfl⟩

/-- **Master Link-to-Star Reduction**: if `π_link : Link y hδ_pos hδ_lt → S(W y)` is bijective
(for `δ = C.starRadius y / 2`), then `devMap` is a local homeomorphism at `y`! -/
lemma isLocalHomeomorphAt_of_linkProj_bij (y : C.Ytilde) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (hlink_bij : Function.Bijective (C.linkProj y hδ_pos hδ_lt)) :
    ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  haveI : (C.W y).HasOrthogonalProjection := C.W_hasOrthogonalProjection y
  let q := C.devMap y
  let gh := gnomHomeo C.p C.hpp q
  apply C.isLocalHomeomorphAt_of_starCl_bij y hδ_pos hδ_lt.le
  refine ⟨?_, ?_, ?_⟩
  · -- `MapsTo`: every `z ∈ StarCl y δ` maps into `gh '' {v | ‖v.1‖ ≤ δ}`
    rintro z ⟨a, ⟨_, hnorm⟩, rfl⟩
    refine ⟨gh.symm (C.actΓ a.1 a.2.1), hnorm, gh.apply_symm_apply _⟩
  · -- `InjOn`: if `z₁, z₂ ∈ StarCl y δ` have `devMap z₁ = devMap z₂`, then `z₁ = z₂`!
    rintro z₁ ⟨⟨γ₁, x₁⟩, ⟨hγ₁, hnorm₁⟩, rfl⟩ z₂ ⟨⟨γ₂, x₂⟩, ⟨hγ₂, hnorm₂⟩, rfl⟩ hdev
    set v := gnomInv C.p C.hpp q (C.actΓ γ₁ x₁.1)
    have hv_le : ‖v‖ ≤ C.starRadius y := le_trans hnorm₁ hδ_lt.le
    have hv_lt : ‖v‖ < Real.sqrt (mu C.p) := lt_of_le_of_lt hv_le (C.starRadius_lt_sqrt_mu y)
    have hact1 : C.actΓ γ₁ x₁.1 = gnomMap C.p C.hpp q v hv_lt := (gnomMap_gnomInv C.hpp q _).symm
    have hact2 : C.actΓ γ₂ x₂.1 = gnomMap C.p C.hpp q v hv_lt := by
      have : C.actΓ γ₂ x₂.1 = C.actΓ γ₁ x₁.1 := hdev.symm
      rw [this, hact1]
    have hvC1 : v ∈ C.cellCone y γ₁ hγ₁ := by
      rw [C.mem_cellCone_iff_DH hγ₁ hv_le]
      have : C.actΓ γ₁⁻¹ (gnomMap C.p C.hpp q v hv_lt) = x₁.1 := by rw [← hact1, C.actΓ_inv_apply]
      rw [this]; exact x₁.2
    have hvC2 : v ∈ C.cellCone y γ₂ hγ₂ := by
      rw [C.mem_cellCone_iff_DH hγ₂ hv_le]
      have : C.actΓ γ₂⁻¹ (gnomMap C.p C.hpp q v hv_lt) = x₂.1 := by rw [← hact2, C.actΓ_inv_apply]
      rw [this]; exact x₂.2
    have hx1_eq : x₁ = C.cellLiftDH hγ₁ hv_le hvC1 := by
      apply Subtype.ext; change x₁.1 = C.actΓ γ₁⁻¹ (gnomMap C.p C.hpp q v hv_lt)
      rw [← hact1, C.actΓ_inv_apply]
    have hx2_eq : x₂ = C.cellLiftDH hγ₂ hv_le hvC2 := by
      apply Subtype.ext; change x₂.1 = C.actΓ γ₂⁻¹ (gnomMap C.p C.hpp q v hv_lt)
      rw [← hact2, C.actΓ_inv_apply]
    rw [hx1_eq, hx2_eq]
    set vW : C.W y := (C.W y).orthogonalProjection v
    by_cases hvW0 : vW = 0
    · have horth : ∀ w ∈ C.W y, inner ℝ v w = 0 := fun w hw => by
        have h1 := (C.W y).inner_orthogonalProjection_eq_of_mem_right ⟨w, hw⟩ v
        change inner ℝ vW.1 w = inner ℝ v w at h1
        rw [← h1, hvW0, Submodule.coe_zero, inner_zero_left]
      exact (C.cellLiftDH_eq_of_mem_orth hv_le horth).2 γ₁ hγ₁ γ₂ hγ₂
    · have hnvW : 0 < ‖vW‖ := norm_pos_iff.mpr hvW0
      let u : Metric.sphere (0 : C.W y) 1 := unitW vW hvW0
      have hscale : ∀ w ∈ C.W y, inner ℝ v w = (‖vW‖ / δ) * inner ℝ (δ • u.1.1) w := fun w hw => by
        have h1 := (C.W y).inner_orthogonalProjection_eq_of_mem_right ⟨w, hw⟩ v
        have h2 : vW.1 = ‖vW‖ • u.1.1 := by
          change vW.1 = ‖vW‖ • ((‖vW‖⁻¹) • vW.1)
          rw [smul_smul, mul_inv_cancel₀ hnvW.ne', one_smul]
        rw [← h1]
        change inner ℝ vW.1 w = (‖vW‖ / δ) * inner ℝ (δ • u.1.1) w
        rw [h2, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        field_simp [hδ_pos.ne']
      have hdu_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by
        rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
      have hmaster := C.cellLiftDH_eq_iff_of_pos_scale hdu_le hv_le (div_pos hnvW hδ_pos) hscale
      have hduC1 : δ • u.1.1 ∈ C.cellCone y γ₁ hγ₁ := (hmaster.1 γ₁ hγ₁).mpr hvC1
      have hduC2 : δ • u.1.1 ∈ C.cellCone y γ₂ hγ₂ := (hmaster.1 γ₂ hγ₂).mpr hvC2
      have huC1 : u.1.1 ∈ C.cellCone y γ₁ hγ₁ := fun g hg hfx => by
        have h1 := hduC1 g hg hfx; rw [inner_smul_left] at h1; simp only [conj_trivial] at h1
        exact nonpos_of_mul_nonpos_right h1 hδ_pos
      have huC2 : u.1.1 ∈ C.cellCone y γ₂ hγ₂ := fun g hg hfx => by
        have h1 := hduC2 g hg hfx; rw [inner_smul_left] at h1; simp only [conj_trivial] at h1
        exact nonpos_of_mul_nonpos_right h1 hδ_pos
      have heq_link : C.linkCellEmbed y hδ_pos hδ_lt γ₁ hγ₁ u huC1 =
          C.linkCellEmbed y hδ_pos hδ_lt γ₂ hγ₂ u huC2 := by
        apply hlink_bij.1
        rw [C.linkProj_linkCellEmbed, C.linkProj_linkCellEmbed]
      exact (hmaster.2 γ₁ hγ₁ γ₂ hγ₂ hduC1 hduC2 hvC1 hvC2).mp (congrArg Subtype.val heq_link)
  · -- `SurjOn`: every `gh v` with `‖v.1‖ ≤ δ` is hit by `StarCl y δ`!
    rintro _ ⟨v, hv_le, rfl⟩
    have hv_star : ‖v.1‖ ≤ C.starRadius y := le_trans hv_le hδ_lt.le
    set vW : C.W y := (C.W y).orthogonalProjection v.1
    by_cases hvW0 : vW = 0
    · obtain ⟨γ₀, hγ₀⟩ := C.cellSet_nonempty y
      have horth : ∀ w ∈ C.W y, inner ℝ v.1 w = 0 := fun w hw => by
        have h1 := (C.W y).inner_orthogonalProjection_eq_of_mem_right ⟨w, hw⟩ v.1
        change inner ℝ vW.1 w = inner ℝ v.1 w at h1
        rw [← h1, hvW0, Submodule.coe_zero, inner_zero_left]
      have hvC := (C.cellLiftDH_eq_of_mem_orth hv_star horth).1 γ₀ hγ₀
      refine ⟨C.mkY γ₀ (C.cellLiftDH hγ₀ hv_star hvC), ?_, C.devMap_cellLiftDH hγ₀ hv_star hvC⟩
      refine ⟨(γ₀, C.cellLiftDH hγ₀ hv_star hvC), ⟨hγ₀, ?_⟩, rfl⟩
      have h1 := C.devMap_cellLiftDH hγ₀ hv_star hvC
      rw [devMap_mkY] at h1; rw [h1, gnomInv_gnomMap]; exact hv_le
    · have hnvW : 0 < ‖vW‖ := norm_pos_iff.mpr hvW0
      let u : Metric.sphere (0 : C.W y) 1 := unitW vW hvW0
      obtain ⟨z, hz_eq⟩ := hlink_bij.2 u
      obtain ⟨γ, hγ, huC, _⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt z
      rw [hz_eq] at huC
      have hscale : ∀ w ∈ C.W y, inner ℝ v.1 w = (‖vW‖ / δ) * inner ℝ (δ • u.1.1) w := fun w hw => by
        have h1 := (C.W y).inner_orthogonalProjection_eq_of_mem_right ⟨w, hw⟩ v.1
        have h2 : vW.1 = ‖vW‖ • u.1.1 := by
          change vW.1 = ‖vW‖ • ((‖vW‖⁻¹) • vW.1)
          rw [smul_smul, mul_inv_cancel₀ hnvW.ne', one_smul]
        rw [← h1]
        change inner ℝ vW.1 w = (‖vW‖ / δ) * inner ℝ (δ • u.1.1) w
        rw [h2, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        field_simp [hδ_pos.ne']
      have hdu_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by
        rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
      have hduC : δ • u.1.1 ∈ C.cellCone y γ hγ := fun g hg hfx => by
        rw [inner_smul_left]; simp only [conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (huC g hg hfx)
      have hvC : v.1 ∈ C.cellCone y γ hγ :=
        ((C.cellLiftDH_eq_iff_of_pos_scale hdu_le hv_star (div_pos hnvW hδ_pos) hscale).1 γ hγ).mp hduC
      refine ⟨C.mkY γ (C.cellLiftDH hγ hv_star hvC), ?_, C.devMap_cellLiftDH hγ hv_star hvC⟩
      refine ⟨(γ, C.cellLiftDH hγ hv_star hvC), ⟨hγ, ?_⟩, rfl⟩
      have h1 := C.devMap_cellLiftDH hγ hv_star hvC
      rw [devMap_mkY] at h1; rw [h1, gnomInv_gnomMap]; exact hv_le

/-! ### 2. Base cases `c = 0`, `c = 1`, and `c = 2` -/

lemma activeFacets_empty_of_codim_zero {y : C.Ytilde} (h0 : C.codim y = 0)
    (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret) :
    B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) < 0 := by
  have hle := (C.cellPt y γ hγ).2 g hg
  refine lt_of_le_of_ne hle fun hfx => ?_
  have hbot : C.W y = ⊥ := Submodule.finrank_eq_zero.mp h0
  have hmem : C.activeNormal y γ hγ g hfx ∈ (⊥ : Submodule ℝ _) := hbot ▸ C.activeNormal_mem_W y γ hγ g hg hfx
  exact C.activeNormal_ne_zero y γ hγ g hg hfx ((Submodule.mem_bot ℝ).mp hmem)

/-- **Case `c = 0`**: interior points are local homeomorphisms of `devMap`. -/
lemma isLocalHomeomorphAt_of_codim_zero {y : C.Ytilde} (h0 : C.codim y = 0) :
    ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  let δ := C.starRadius y / 2
  have hδ_pos : 0 < δ := half_pos (C.starRadius_pos y)
  have hδ_le : δ ≤ C.starRadius y := by dsimp [δ]; linarith [C.starRadius_pos y]
  have hbot : C.W y = ⊥ := Submodule.finrank_eq_zero.mp h0
  have horth_all : ∀ (v : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))) w,
      w ∈ C.W y → inner ℝ v w = 0 := fun v w hw => by
    rw [hbot] at hw; rw [(Submodule.mem_bot ℝ).mp hw, inner_zero_right]
  let q := C.devMap y
  let gh := gnomHomeo C.p C.hpp q
  apply C.isLocalHomeomorphAt_of_starCl_bij y hδ_pos hδ_le
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨a, ⟨_, hnorm⟩, rfl⟩
    exact ⟨gh.symm (C.actΓ a.1 a.2.1), hnorm, gh.apply_symm_apply _⟩
  · rintro z₁ ⟨⟨γ₁, x₁⟩, ⟨hγ₁, hnorm₁⟩, rfl⟩ z₂ ⟨⟨γ₂, x₂⟩, ⟨hγ₂, hnorm₂⟩, rfl⟩ hdev
    set v := gnomInv C.p C.hpp q (C.actΓ γ₁ x₁.1)
    have hv_le : ‖v‖ ≤ C.starRadius y := le_trans hnorm₁ hδ_le
    have hv_lt := lt_of_le_of_lt hv_le (C.starRadius_lt_sqrt_mu y)
    have hact1 : C.actΓ γ₁ x₁.1 = gnomMap C.p C.hpp q v hv_lt := (gnomMap_gnomInv C.hpp q _).symm
    have hact2 : C.actΓ γ₂ x₂.1 = gnomMap C.p C.hpp q v hv_lt := by
      have : C.actΓ γ₂ x₂.1 = C.actΓ γ₁ x₁.1 := hdev.symm; rw [this, hact1]
    have hvC := (C.cellLiftDH_eq_of_mem_orth hv_le (horth_all v)).1
    have hx1 : x₁ = C.cellLiftDH hγ₁ hv_le (hvC γ₁ hγ₁) := by
      apply Subtype.ext; change x₁.1 = C.actΓ γ₁⁻¹ (gnomMap C.p C.hpp q v hv_lt)
      rw [← hact1, C.actΓ_inv_apply]
    have hx2 : x₂ = C.cellLiftDH hγ₂ hv_le (hvC γ₂ hγ₂) := by
      apply Subtype.ext; change x₂.1 = C.actΓ γ₂⁻¹ (gnomMap C.p C.hpp q v hv_lt)
      rw [← hact2, C.actΓ_inv_apply]
    rw [hx1, hx2]
    exact (C.cellLiftDH_eq_of_mem_orth hv_le (horth_all v)).2 γ₁ hγ₁ γ₂ hγ₂
  · rintro _ ⟨v, hv_le, rfl⟩
    obtain ⟨γ₀, hγ₀⟩ := C.cellSet_nonempty y
    have hv_star : ‖v.1‖ ≤ C.starRadius y := le_trans hv_le hδ_le
    have hvC := (C.cellLiftDH_eq_of_mem_orth hv_star (horth_all v.1)).1 γ₀ hγ₀
    refine ⟨C.mkY γ₀ (C.cellLiftDH hγ₀ hv_star hvC), ?_, C.devMap_cellLiftDH hγ₀ hv_star hvC⟩
    refine ⟨(γ₀, C.cellLiftDH hγ₀ hv_star hvC), ⟨hγ₀, ?_⟩, rfl⟩
    have h1 := C.devMap_cellLiftDH hγ₀ hv_star hvC
    rw [devMap_mkY] at h1; rw [h1, gnomInv_gnomMap]; exact hv_le

/-- Helper: if `x` has no active facets, then `y = [γ, x]` has `codim y = 0`. -/
lemma codim_zero_of_no_active {y : C.Ytilde} {γ₀ : C.Gam} (hγ₀ : γ₀ ∈ C.cellSet y)
    (hnone : ∀ g ∈ C.G_ret, B_R (C.cellPt y γ₀ hγ₀).1.val (bisectorNormal g C.p) < 0) :
    C.codim y = 0 := by
  -- Show by `EqvGen` induction that every `γ ∈ cellSet y` equals `γ₀` or `γ₀ * JΓ` and has no active facets!
  have hall : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y),
      (γ = γ₀ ∨ γ = γ₀ * C.JΓ) ∧ ∀ g ∈ C.G_ret, B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) < 0 := by
    have hind : ∀ {a b : C.Gam × C.DH}, C.Eqv a b →
        ((∀ g ∈ C.G_ret, B_R a.2.1.val (bisectorNormal g C.p) < 0) →
         (a.1 = γ₀ ∨ a.1 = γ₀ * C.JΓ) →
         (b.1 = γ₀ ∨ b.1 = γ₀ * C.JΓ) ∧ ∀ g ∈ C.G_ret, B_R b.2.1.val (bisectorNormal g C.p) < 0) ∧
        ((∀ g ∈ C.G_ret, B_R b.2.1.val (bisectorNormal g C.p) < 0) →
         (b.1 = γ₀ ∨ b.1 = γ₀ * C.JΓ) →
         (a.1 = γ₀ ∨ a.1 = γ₀ * C.JΓ) ∧ ∀ g ∈ C.G_ret, B_R a.2.1.val (bisectorNormal g C.p) < 0) := by
      intro a b hab
      induction hab with
      | rel a b hs =>
        cases hs with
        | stab γ x =>
          constructor
          · intro hx hγ
            refine ⟨?_, fun g hg => ?_⟩
            · rcases hγ with rfl | rfl
              · exact Or.inr rfl
              · left; rw [mul_assoc, C.JΓ_mul_JΓ, mul_one]
            · obtain ⟨gT, hgT, _, hJg⟩ := C.exists_J_partner hg
              change B_R (applyReal C.J_g x.1.val) (bisectorNormal g C.p) < 0
              rw [B_R_applyReal_left, C.J_inv, hJg]; exact hx gT hgT
          · intro hx hγ
            refine ⟨?_, fun g hg => ?_⟩
            · rcases hγ with h1 | h1
              · right; rw [← h1, mul_assoc, C.JΓ_mul_JΓ, mul_one]
              · left; have := congrArg (· * C.JΓ) h1; simpa [mul_assoc, C.JΓ_mul_JΓ] using this
            · obtain ⟨gT, hgT, _, hJg⟩ := C.exists_J_partner hg
              have h1 := hx gT hgT
              change B_R (applyReal C.J_g x.1.val) (bisectorNormal gT C.p) < 0 at h1
              rw [B_R_applyReal_left, C.J_inv, ← hJg, ← applyReal_mul, C.J_mul_J, applyReal_one] at h1
              exact h1
        | side γ x g hg hfx =>
          constructor
          · intro hx _; exact absurd hfx (ne_of_lt (hx g hg))
          · intro hx _
            obtain ⟨g', hg', _, _, hiff⟩ := C.exists_side_partner hg
            have hfx' : B_R (C.sideMap g hg x hfx).1.val (bisectorNormal g' C.p) = 0 :=
              ((hiff x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2
            exact absurd hfx' (ne_of_lt (hx g' hg'))
      | refl _ => exact ⟨fun h1 h2 => ⟨h2, h1⟩, fun h1 h2 => ⟨h2, h1⟩⟩
      | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
      | trans _ _ _ _ _ ih1 ih2 =>
        exact ⟨fun h1 h2 => let r := ih1.1 h1 h2; ih2.1 r.2 r.1,
               fun h1 h2 => let r := ih2.2 h1 h2; ih1.2 r.2 r.1⟩
    intro γ hγ
    have heqv := Quotient.exact ((C.mkY_cellPt hγ₀).trans (C.mkY_cellPt hγ).symm)
    exact (hind heqv).1 hnone (Or.inl rfl)
  have hbot : C.W y = ⊥ := by
    rw [W, Submodule.span_eq_bot]
    rintro _ ⟨γ, hγ, g, hg, hfx, rfl⟩
    exact absurd hfx (ne_of_lt ((hall γ hγ).2 g hg))
  unfold codim; rw [hbot]; exact finrank_bot ℝ _

/-- Helper: if `γ₀ ∈ cellSet y` has a UNIQUE active facet `g₀`, then `codim y = 1` and every
`γ ∈ cellSet y` lies in `{γ₀, γ₀ * JΓ, γ₀ * g₀, γ₀ * g₀ * JΓ}`. -/
lemma unique_facet_cellSet_and_codim {y : C.Ytilde} {γ₀ : C.Gam} (hγ₀ : γ₀ ∈ C.cellSet y)
    {g₀ : IntOrthGroup G_UA7} (hg₀ : g₀ ∈ C.G_ret)
    (hfx₀ : B_R (C.cellPt y γ₀ hγ₀).1.val (bisectorNormal g₀ C.p) = 0)
    (huniq₀ : ∀ h ∈ C.G_ret, h ≠ g₀ → B_R (C.cellPt y γ₀ hγ₀).1.val (bisectorNormal h C.p) < 0) :
    C.codim y = 1 ∧
    ∀ γ ∈ C.cellSet y,
      γ = γ₀ ∨ γ = γ₀ * C.JΓ ∨ γ = γ₀ * C.facetΓ g₀ hg₀ ∨ γ = γ₀ * C.facetΓ g₀ hg₀ * C.JΓ := by
  obtain ⟨g₀', hg₀', hk₀, hnorm₀, hiff₀⟩ := C.exists_side_partner hg₀
  obtain ⟨g₀T, hg₀T, hkT, hJg₀⟩ := C.exists_J_partner hg₀
  obtain ⟨g₀'T, hg₀'T, hk'T, hJg₀'⟩ := C.exists_J_partner hg₀'
  let γ₁ : C.Gam := γ₀ * C.facetΓ g₀ hg₀
  have hγ₁ : γ₁ ∈ C.cellSet y := C.cellSet_mul_facet hγ₀ hg₀ hfx₀
  let P_inv : C.Gam × C.DH → Prop := fun a =>
    (a.1 = γ₀ ∧ B_R a.2.1.val (bisectorNormal g₀ C.p) = 0 ∧
      ∀ h ∈ C.G_ret, h ≠ g₀ → B_R a.2.1.val (bisectorNormal h C.p) < 0) ∨
    (a.1 = γ₀ * C.JΓ ∧ B_R a.2.1.val (bisectorNormal g₀T C.p) = 0 ∧
      ∀ h ∈ C.G_ret, h ≠ g₀T → B_R a.2.1.val (bisectorNormal h C.p) < 0) ∨
    (a.1 = γ₁ ∧ B_R a.2.1.val (bisectorNormal g₀' C.p) = 0 ∧
      ∀ h ∈ C.G_ret, h ≠ g₀' → B_R a.2.1.val (bisectorNormal h C.p) < 0) ∨
    (a.1 = γ₁ * C.JΓ ∧ B_R a.2.1.val (bisectorNormal g₀'T C.p) = 0 ∧
      ∀ h ∈ C.G_ret, h ≠ g₀'T → B_R a.2.1.val (bisectorNormal h C.p) < 0)
  have hJ_uniq : ∀ {x : C.DH} {g gT : IntOrthGroup G_UA7}, g ∈ C.G_ret → gT ∈ C.G_ret →
      applyReal C.J_g (bisectorNormal g C.p) = bisectorNormal gT C.p →
      B_R x.1.val (bisectorNormal g C.p) = 0 →
      (∀ h ∈ C.G_ret, h ≠ g → B_R x.1.val (bisectorNormal h C.p) < 0) →
      B_R (C.J_DH x).1.val (bisectorNormal gT C.p) = 0 ∧
      ∀ h ∈ C.G_ret, h ≠ gT → B_R (C.J_DH x).1.val (bisectorNormal h C.p) < 0 := by
    intro x g gT hg hgT hJg hxg hun
    constructor
    · change B_R (applyReal C.J_g x.1.val) (bisectorNormal gT C.p) = 0
      rw [B_R_applyReal_left, C.J_inv, ← hJg, ← applyReal_mul, C.J_mul_J, applyReal_one]; exact hxg
    · intro h hh hne
      obtain ⟨hT, hhT, _, hJh⟩ := C.exists_J_partner hh
      change B_R (applyReal C.J_g x.1.val) (bisectorNormal h C.p) < 0
      rw [B_R_applyReal_left, C.J_inv, hJh]
      apply hun hT hhT
      intro hEq; apply hne
      apply C.bisectorNormal_inj hh hgT
      have := congrArg (applyReal C.J_g) hJh
      rw [← applyReal_mul, C.J_mul_J, applyReal_one, hEq, hJg] at this
      exact this
  -- `J_g` applied to `gT` gives `g` back:
  have hJgT_back : ∀ {g gT : IntOrthGroup G_UA7},
      applyReal C.J_g (bisectorNormal g C.p) = bisectorNormal gT C.p →
      applyReal C.J_g (bisectorNormal gT C.p) = bisectorNormal g C.p := fun h => by
    rw [← h, ← applyReal_mul, C.J_mul_J, applyReal_one]
  -- Check `P_inv` is preserved by `Step` (forward)
  have hP_step : ∀ {a b : C.Gam × C.DH}, C.Step a b → P_inv a → P_inv b := by
    intro a b hs ha
    cases hs with
    | stab γ x =>
      rcases ha with ⟨rfl, h0, hu⟩ | ⟨rfl, h0, hu⟩ | ⟨rfl, h0, hu⟩ | ⟨rfl, h0, hu⟩
      · right; left; exact ⟨rfl, hJ_uniq hg₀ hg₀T hJg₀ h0 hu⟩
      · left; exact ⟨by rw [mul_assoc, C.JΓ_mul_JΓ, mul_one], hJ_uniq hg₀T hg₀ (hJgT_back hJg₀) h0 hu⟩
      · right; right; right; exact ⟨rfl, hJ_uniq hg₀' hg₀'T hJg₀' h0 hu⟩
      · right; right; left; exact ⟨by rw [mul_assoc, C.JΓ_mul_JΓ, mul_one],
          hJ_uniq hg₀'T hg₀' (hJgT_back hJg₀') h0 hu⟩
    | side γ x g hg hfx =>
      rcases ha with ⟨rfl, h0, hu⟩ | ⟨rfl, h0, hu⟩ | ⟨rfl, h0, hu⟩ | ⟨rfl, h0, hu⟩
      · have hgg : g = g₀ := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        right; right; left
        refine ⟨rfl, ((hiff₀ x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2, fun h hh hne =>
          C.unique_facet_preserved hg₀ hg₀' hnorm₀ hiff₀ h0 hu hh hne⟩
      · have hgg : g = g₀T := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        -- `γ₀ * JΓ * g₀T = γ₀ * g₀ * k = γ₁ * k` (`k ∈ {1, JΓ}`)!
        have hJgT_mul : C.JΓ * C.facetΓ g₀T hg₀T = C.facetΓ g₀ hg₀ ∨
            C.JΓ * C.facetΓ g₀T hg₀T = C.facetΓ g₀ hg₀ * C.JΓ := by
          rcases hkT with h1 | hJ
          · left; apply Subtype.ext; change C.J_g * g₀T = g₀
            calc C.J_g * g₀T = C.J_g * g₀T * 1 := (mul_one _).symm
              _ = C.J_g * g₀T * (g₀T⁻¹ * C.J_g * g₀) := by rw [h1]
              _ = (C.J_g * (g₀T * g₀T⁻¹) * C.J_g) * g₀ := by simp only [mul_assoc]
              _ = g₀ := by rw [mul_inv_cancel, mul_one, C.J_mul_J, one_mul]
          · right; apply Subtype.ext; change C.J_g * g₀T = g₀ * C.J_g
            calc C.J_g * g₀T = C.J_g * g₀T * (C.J_g * C.J_g) := by rw [C.J_mul_J, mul_one]
              _ = C.J_g * g₀T * C.J_g * C.J_g := by rw [← mul_assoc]
              _ = C.J_g * g₀T * (g₀T⁻¹ * C.J_g * g₀) * C.J_g := by rw [hJ]
              _ = (C.J_g * (g₀T * g₀T⁻¹) * C.J_g) * g₀ * C.J_g := by simp only [mul_assoc]
              _ = g₀ * C.J_g := by rw [mul_inv_cancel, mul_one, C.J_mul_J, one_mul]
        obtain ⟨gT', hgT', hkT', hnormT', hiffT'⟩ := C.exists_side_partner hg₀T
        have huniqT' : B_R (C.sideMap g₀T hg₀T x hfx).1.val (bisectorNormal gT' C.p) = 0 ∧
            ∀ h ∈ C.G_ret, h ≠ gT' → B_R (C.sideMap g₀T hg₀T x hfx).1.val (bisectorNormal h C.p) < 0 :=
          ⟨((hiffT' x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2,
            fun h hh hne => C.unique_facet_preserved hg₀T hgT' hnormT' hiffT' h0 hu hh hne⟩
        rcases hJgT_mul with h1 | hJ
        · -- `gT' = g₀'` since `applyReal (γ₁) r_{gT'} = -applyReal (γ₀ J) r_{g₀T} = -applyReal γ₀ r_{g₀} = applyReal γ₁ r_{g₀'}`!
          have hgg' : gT' = g₀' := by
            apply C.bisectorNormal_inj hgT' hg₀'
            have h1' : applyReal (C.J_g * g₀T) (bisectorNormal gT' C.p) = applyReal g₀ (bisectorNormal g₀' C.p) := by
              rw [applyReal_mul, show applyReal g₀T (bisectorNormal gT' C.p) = -bisectorNormal g₀T C.p by
                have := congrArg (applyReal g₀T) hnormT'; rw [applyReal_apply_inv, applyReal_neg] at this
                have := congrArg Neg.neg this; simpa using this.symm,
                applyReal_neg, hJgT_back hJg₀]
              have := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at this
              have := congrArg Neg.neg this; simpa using this
            have h2' : C.J_g * g₀T = g₀ := congrArg Subtype.val h1
            rw [h2'] at h1'
            have := congrArg (applyReal g₀⁻¹) h1'
            simpa [applyReal_inv_apply] using this
          subst hgg'
          right; right; left
          exact ⟨by rw [mul_assoc, h1], huniqT'⟩
        · have hgg' : gT' = g₀'T := by
            apply C.bisectorNormal_inj hgT' hg₀'T
            have h1' : applyReal (C.J_g * g₀T) (bisectorNormal gT' C.p) =
                applyReal (g₀ * C.J_g) (bisectorNormal g₀'T C.p) := by
              rw [applyReal_mul, show applyReal g₀T (bisectorNormal gT' C.p) = -bisectorNormal g₀T C.p by
                have := congrArg (applyReal g₀T) hnormT'; rw [applyReal_apply_inv, applyReal_neg] at this
                have := congrArg Neg.neg this; simpa using this.symm,
                applyReal_neg, hJgT_back hJg₀,
                applyReal_mul, hJgT_back hJg₀']
              have := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at this
              have := congrArg Neg.neg this; simpa using this
            have h2' : C.J_g * g₀T = g₀ * C.J_g := congrArg Subtype.val hJ
            rw [h2'] at h1'
            have := congrArg (applyReal (g₀ * C.J_g)⁻¹) h1'
            rwa [applyReal_inv_apply, applyReal_inv_apply] at this
          subst hgg'
          right; right; right
          exact ⟨by rw [mul_assoc, hJ, mul_assoc], huniqT'⟩
      · have hgg : g = g₀' := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        obtain ⟨g'', hg'', _, hnorm'', hiff''⟩ := C.exists_side_partner hg₀'
        have huniq'' : B_R (C.sideMap g₀' hg₀' x hfx).1.val (bisectorNormal g'' C.p) = 0 ∧
            ∀ h ∈ C.G_ret, h ≠ g'' → B_R (C.sideMap g₀' hg₀' x hfx).1.val (bisectorNormal h C.p) < 0 :=
          ⟨((hiff'' x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2,
            fun h hh hne => C.unique_facet_preserved hg₀' hg'' hnorm'' hiff'' h0 hu hh hne⟩
        rcases hk₀ with h1 | hJ
        · have hgg' : g₀ * g₀' = 1 := by
            have := congrArg Inv.inv h1
            rw [mul_inv_rev, inv_inv, inv_inv, inv_one] at this; exact this
          have hgg'' : g'' = g₀ := by
            apply C.bisectorNormal_inj hg'' hg₀
            have h1' : applyReal g₀' (bisectorNormal g'' C.p) = -bisectorNormal g₀' C.p := by
              have := congrArg (applyReal g₀') hnorm''; rw [applyReal_apply_inv, applyReal_neg] at this
              have := congrArg Neg.neg this; simpa using this.symm
            have h2' := congrArg (applyReal g₀) h1'
            rw [← applyReal_mul, hgg', applyReal_one, applyReal_neg] at h2'
            have h3' := congrArg (applyReal g₀) hnorm₀
            rw [applyReal_apply_inv, applyReal_neg] at h3'
            rw [h2', ← h3']
          subst hgg''
          left; exact ⟨by dsimp [γ₁]; rw [mul_assoc]; exact congrArg (γ₀ * ·) (Subtype.ext hgg') |>.trans (mul_one γ₀), huniq''⟩
        · have hgg' : g₀ * g₀' = C.J_g := by
            have := congrArg Inv.inv hJ
            rw [mul_inv_rev, inv_inv, inv_inv, C.J_inv] at this; exact this
          have hgg'' : g'' = g₀T := by
            apply C.bisectorNormal_inj hg'' hg₀T
            have h1' : applyReal g₀' (bisectorNormal g'' C.p) = -bisectorNormal g₀' C.p := by
              have := congrArg (applyReal g₀') hnorm''; rw [applyReal_apply_inv, applyReal_neg] at this
              have := congrArg Neg.neg this; simpa using this.symm
            have h2' := congrArg (applyReal g₀) h1'
            rw [← applyReal_mul, hgg', applyReal_neg] at h2'
            have h3' := congrArg (applyReal g₀) hnorm₀
            rw [applyReal_apply_inv, applyReal_neg] at h3'
            rw [← h3'] at h2'
            have h5' := congrArg (applyReal C.J_g) h2'
            rwa [← applyReal_mul, C.J_mul_J, applyReal_one, hJg₀] at h5'
          subst hgg''
          right; left
          exact ⟨by dsimp [γ₁]; rw [mul_assoc]; exact congrArg (γ₀ * ·) (Subtype.ext hgg'), huniq''⟩
      · have hgg : g = g₀'T := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        -- `γ₁ * JΓ * g₀'T = γ₀ * (g₀ * J * g₀'T)` ∈ `{γ₀, γ₀ * JΓ}`!
        obtain ⟨g'', hg'', _, hnorm'', hiff''⟩ := C.exists_side_partner hg₀'T
        have huniq'' : B_R (C.sideMap g₀'T hg₀'T x hfx).1.val (bisectorNormal g'' C.p) = 0 ∧
            ∀ h ∈ C.G_ret, h ≠ g'' → B_R (C.sideMap g₀'T hg₀'T x hfx).1.val (bisectorNormal h C.p) < 0 :=
          ⟨((hiff'' x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2,
            fun h hh hne => C.unique_facet_preserved hg₀'T hg'' hnorm'' hiff'' h0 hu hh hne⟩
        have hprod : C.J_g * g₀'T = g₀' ∨ C.J_g * g₀'T = g₀' * C.J_g := by
          rcases hk'T with h1 | hJ
          · left
            calc C.J_g * g₀'T = C.J_g * g₀'T * 1 := (mul_one _).symm
              _ = C.J_g * g₀'T * (g₀'T⁻¹ * C.J_g * g₀') := by rw [h1]
              _ = (C.J_g * (g₀'T * g₀'T⁻¹) * C.J_g) * g₀' := by simp only [mul_assoc]
              _ = g₀' := by rw [mul_inv_cancel, mul_one, C.J_mul_J, one_mul]
          · right
            calc C.J_g * g₀'T = C.J_g * g₀'T * (C.J_g * C.J_g) := by rw [C.J_mul_J, mul_one]
              _ = C.J_g * g₀'T * C.J_g * C.J_g := by rw [← mul_assoc]
              _ = C.J_g * g₀'T * (g₀'T⁻¹ * C.J_g * g₀') * C.J_g := by rw [hJ]
              _ = (C.J_g * (g₀'T * g₀'T⁻¹) * C.J_g) * g₀' * C.J_g := by simp only [mul_assoc]
              _ = g₀' * C.J_g := by rw [mul_inv_cancel, mul_one, C.J_mul_J, one_mul]
        have hgg0 : g₀ * g₀' = 1 ∨ g₀ * g₀' = C.J_g := by
          rcases hk₀ with h1 | hJ
          · left; have := congrArg Inv.inv h1; rw [mul_inv_rev, inv_inv, inv_inv, inv_one] at this; exact this
          · right; have := congrArg Inv.inv hJ; rw [mul_inv_rev, inv_inv, inv_inv, C.J_inv] at this; exact this
        have htot : g₀ * (C.J_g * g₀'T) = 1 ∨ g₀ * (C.J_g * g₀'T) = C.J_g := by
          rcases hprod with hp | hp <;> rcases hgg0 with hg1 | hg1
          · left; rw [hp, hg1]
          · right; rw [hp, hg1]
          · right; rw [hp, ← mul_assoc, hg1, one_mul]
          · left; rw [hp, ← mul_assoc, hg1, C.J_mul_J]
        have hnorm_tot : applyReal (g₀ * (C.J_g * g₀'T)) (bisectorNormal g'' C.p) = bisectorNormal g₀ C.p := by
          rw [applyReal_mul, applyReal_mul]
          have h1' : applyReal g₀'T (bisectorNormal g'' C.p) = -bisectorNormal g₀'T C.p := by
            have := congrArg (applyReal g₀'T) hnorm''; rw [applyReal_apply_inv, applyReal_neg] at this
            have := congrArg Neg.neg this; simpa using this.symm
          rw [h1', applyReal_neg, hJgT_back hJg₀', applyReal_neg]
          have h3' := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at h3'
          exact h3'.symm
        rcases htot with h1 | hJ
        · have hgg'' : g'' = g₀ := by
            apply C.bisectorNormal_inj hg'' hg₀
            rw [h1, applyReal_one] at hnorm_tot; exact hnorm_tot
          subst hgg''
          left
          refine ⟨?_, huniq''⟩
          dsimp [γ₁]; rw [mul_assoc, mul_assoc]
          exact (congrArg (γ₀ * ·) (Subtype.ext h1)).trans (mul_one γ₀)
        · have hgg'' : g'' = g₀T := by
            apply C.bisectorNormal_inj hg'' hg₀T
            rw [hJ] at hnorm_tot
            have := congrArg (applyReal C.J_g) hnorm_tot
            rwa [← applyReal_mul, C.J_mul_J, applyReal_one, hJg₀] at this
          subst hgg''
          right; left
          refine ⟨?_, huniq''⟩
          dsimp [γ₁]; rw [mul_assoc, mul_assoc]
          exact congrArg (γ₀ * ·) (Subtype.ext hJ)
  -- `Step` is reversible up to `Step`s (`P_inv b → P_inv a` as well!)
  have hP_rev : ∀ {a b : C.Gam × C.DH}, C.Step a b → P_inv b → P_inv a := by
    intro a b hs hb
    cases hs with
    | stab γ x =>
      have hs' := Step.stab (γ * C.JΓ) (C.J_DH x)
      have h1 := hP_step hs' hb
      rwa [mul_assoc, C.JΓ_mul_JΓ, mul_one, C.J_DH_invol] at h1
    | side γ x g hg hfx =>
      obtain ⟨g', hg', hk, _, hiff⟩ := C.exists_side_partner hg
      have hfx' : B_R (C.sideMap g hg x hfx).1.val (bisectorNormal g' C.p) = 0 :=
        ((hiff x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2
      have h1 := hP_step (Step.side (γ * C.facetΓ g hg) (C.sideMap g hg x hfx) g' hg' hfx') hb
      rcases hk with h1' | hJ'
      · have hgg' : C.facetΓ g hg * C.facetΓ g' hg' = 1 := by
          apply Subtype.ext; change g * g' = 1
          have := congrArg Inv.inv h1'; rw [mul_inv_rev, inv_inv, inv_inv, inv_one] at this; exact this
        have hxeq : C.sideMap g' hg' (C.sideMap g hg x hfx) hfx' = x := by
          apply Subtype.ext
          change C.actΓ (C.facetΓ g' hg')⁻¹ (C.actΓ (C.facetΓ g hg)⁻¹ x.1) = x.1
          rw [← C.actΓ_mul, ← mul_inv_rev, hgg', inv_one, C.actΓ_one]
        rwa [mul_assoc, hgg', mul_one, hxeq] at h1
      · have hgg' : C.facetΓ g hg * C.facetΓ g' hg' = C.JΓ := by
          apply Subtype.ext; change g * g' = C.J_g
          have := congrArg Inv.inv hJ'; rw [mul_inv_rev, inv_inv, inv_inv, C.J_inv] at this; exact this
        have hxeq : C.sideMap g' hg' (C.sideMap g hg x hfx) hfx' = C.J_DH x := by
          apply Subtype.ext
          change C.actΓ (C.facetΓ g' hg')⁻¹ (C.actΓ (C.facetΓ g hg)⁻¹ x.1) = C.actΓ C.JΓ x.1
          rw [← C.actΓ_mul, ← mul_inv_rev, hgg', C.JΓ_inv]
        rw [mul_assoc, hgg', hxeq] at h1
        have h2 := hP_step (Step.stab (γ * C.JΓ) (C.J_DH x)) h1
        rwa [mul_assoc, C.JΓ_mul_JΓ, mul_one, C.J_DH_invol] at h2
  have hP_eqv : ∀ {a b : C.Gam × C.DH}, C.Eqv a b → (P_inv a ↔ P_inv b) := by
    intro a b hab
    induction hab with
    | rel _ _ hs => exact ⟨hP_step hs, hP_rev hs⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hP0 : P_inv (γ₀, C.cellPt y γ₀ hγ₀) := Or.inl ⟨rfl, hfx₀, huniq₀⟩
  have hall : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), P_inv (γ, C.cellPt y γ hγ) := fun γ hγ =>
    (hP_eqv (Quotient.exact ((C.mkY_cellPt hγ₀).trans (C.mkY_cellPt hγ).symm))).mp hP0
  -- Every active normal across all `γ ∈ cellSet y` is `± activeNormal y γ₀ hγ₀ g₀ hfx₀`!
  let n₀ := C.activeNormal y γ₀ hγ₀ g₀ hfx₀
  have hW_eq : C.W y = Submodule.span ℝ ({n₀} : Set _) := by
    apply le_antisymm
    · rw [W, Submodule.span_le]
      rintro u ⟨γ, hγ, g, hg, hfx, rfl⟩
      have hPγ := hall γ hγ
      rcases hPγ with ⟨hγe, _, hu⟩ | ⟨hγe, _, hu⟩ | ⟨hγe, _, hu⟩ | ⟨hγe, _, hu⟩
      · have hgg : g = g₀ := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        have hγe' : γ = γ₀ := hγe
        have heq : C.activeNormal y γ hγ g₀ hfx = n₀ := by
          apply OrthVec.ext; simp only [activeNormal_val, n₀]; rw [hγe']
        rw [heq]; exact Submodule.subset_span (Set.mem_singleton n₀)
      · have hgg : g = g₀T := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        have hγe' : γ = γ₀ * C.JΓ := hγe
        have heq : C.activeNormal y γ hγ g₀T hfx = n₀ := by
          apply OrthVec.ext
          simp only [activeNormal_val, n₀]
          rw [hγe', Subgroup.coe_mul, applyReal_mul]
          change applyReal γ₀.1 (applyReal C.J_g (bisectorNormal g₀T C.p)) =
            applyReal γ₀.1 (bisectorNormal g₀ C.p)
          rw [hJgT_back hJg₀]
        rw [heq]; exact Submodule.subset_span (Set.mem_singleton n₀)
      · have hgg : g = g₀' := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        have hγe' : γ = γ₁ := hγe
        have heq : C.activeNormal y γ hγ g₀' hfx = -n₀ := by
          apply OrthVec.ext
          simp only [activeNormal_val, OrthVec.neg_val, n₀]
          rw [hγe', show γ₁ = γ₀ * C.facetΓ g₀ hg₀ from rfl, Subgroup.coe_mul, applyReal_mul]
          change applyReal γ₀.1 (applyReal g₀ (bisectorNormal g₀' C.p)) =
            -applyReal γ₀.1 (bisectorNormal g₀ C.p)
          have h1 := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at h1
          have h2 := congrArg Neg.neg h1; simp only [neg_neg] at h2
          rw [← h2, applyReal_neg]
        rw [heq]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton n₀))
      · have hgg : g = g₀'T := by by_contra hne; exact absurd hfx (ne_of_lt (hu g hg hne))
        subst g
        have hγe' : γ = γ₁ * C.JΓ := hγe
        have heq : C.activeNormal y γ hγ g₀'T hfx = -n₀ := by
          apply OrthVec.ext
          simp only [activeNormal_val, OrthVec.neg_val, n₀]
          rw [hγe', show γ₁ = γ₀ * C.facetΓ g₀ hg₀ from rfl, Subgroup.coe_mul, Subgroup.coe_mul,
            applyReal_mul, applyReal_mul]
          change applyReal γ₀.1 (applyReal g₀ (applyReal C.J_g (bisectorNormal g₀'T C.p))) =
            -applyReal γ₀.1 (bisectorNormal g₀ C.p)
          rw [hJgT_back hJg₀']
          have h1 := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at h1
          have h2 := congrArg Neg.neg h1; simp only [neg_neg] at h2
          rw [← h2, applyReal_neg]
        rw [heq]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton n₀))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact C.activeNormal_mem_W y γ₀ hγ₀ g₀ hg₀ hfx₀
  refine ⟨?_, fun γ hγ => ?_⟩
  · unfold codim; rw [hW_eq]
    exact finrank_span_singleton (C.activeNormal_ne_zero y γ₀ hγ₀ g₀ hg₀ hfx₀)
  · rcases hall γ hγ with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- **Case `c = 1`**: codimension-1 facet interior points are local homeomorphisms of `devMap`. -/
lemma isLocalHomeomorphAt_of_codim_one {y : C.Ytilde} (h1 : C.codim y = 1) :
    ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  -- Pick `γ₀ ∈ cellSet y` and show it has a unique active facet `g₀`!
  obtain ⟨γ₀, hγ₀⟩ := C.cellSet_nonempty y
  have hex_act : ∃ g₀ ∈ C.G_ret, B_R (C.cellPt y γ₀ hγ₀).1.val (bisectorNormal g₀ C.p) = 0 := by
    by_contra hnot; push_neg at hnot
    have hnone : ∀ g ∈ C.G_ret, B_R (C.cellPt y γ₀ hγ₀).1.val (bisectorNormal g C.p) < 0 :=
      fun g hg => lt_of_le_of_ne ((C.cellPt y γ₀ hγ₀).2 g hg) (hnot g hg)
    have := C.codim_zero_of_no_active hγ₀ hnone; omega
  obtain ⟨g₀, hg₀, hfx₀⟩ := hex_act
  have huniq₀ : ∀ h ∈ C.G_ret, h ≠ g₀ → B_R (C.cellPt y γ₀ hγ₀).1.val (bisectorNormal h C.p) < 0 := by
    intro h hh hne
    refine lt_of_le_of_ne ((C.cellPt y γ₀ hγ₀).2 h hh) fun hfh => ?_
    -- Two distinct active normals at `γ₀` span a 2D subspace of `W y`, contradicting `codim y = 1`!
    let n₁ : C.W y := ⟨C.activeNormal y γ₀ hγ₀ g₀ hfx₀, C.activeNormal_mem_W y γ₀ hγ₀ g₀ hg₀ hfx₀⟩
    let n₂ : C.W y := ⟨C.activeNormal y γ₀ hγ₀ h hfh, C.activeNormal_mem_W y γ₀ hγ₀ h hh hfh⟩
    have hli : LinearIndependent ℝ ![n₁, n₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : c 0 • (C.activeNormal y γ₀ hγ₀ g₀ hfx₀).val +
          c 1 • (C.activeNormal y γ₀ hγ₀ h hfh).val = 0 := by
        have hsum := congrArg (fun v : C.W y => v.1.val) hc
        simpa [Fin.sum_univ_two] using hsum
      by_cases hc1 : c 1 = 0
      · have hc0 : c 0 = 0 := by
          rw [hc1, zero_smul, add_zero] at hval
          have hn1 : (C.activeNormal y γ₀ hγ₀ g₀ hfx₀).val ≠ 0 := fun h0 =>
            C.activeNormal_ne_zero y γ₀ hγ₀ g₀ hg₀ hfx₀ (OrthVec.ext h0)
          exact (smul_eq_zero.mp hval).resolve_right hn1
        intro i; fin_cases i <;> assumption
      · exfalso
        have hcol : bisectorNormal h C.p = (-c 0 / c 1) • bisectorNormal g₀ C.p := by
          have h1' : applyReal γ₀.1 (bisectorNormal h C.p) =
              (-c 0 / c 1) • applyReal γ₀.1 (bisectorNormal g₀ C.p) := by
            have h2' : c 1 • applyReal γ₀.1 (bisectorNormal h C.p) =
                (-c 0) • applyReal γ₀.1 (bisectorNormal g₀ C.p) := by
              have := eq_neg_of_add_eq_zero_right hval
              simpa [neg_smul] using this
            have h3' := congrArg ((c 1)⁻¹ • ·) h2'
            dsimp only at h3'
            rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul, show (c 1)⁻¹ * -c 0 = -c 0 / c 1 by ring] at h3'
            exact h3'
          have h2' := congrArg (applyReal γ₀.1⁻¹) h1'
          rwa [applyReal_inv_apply, applyReal_smul, applyReal_inv_apply] at h2'
        exact C.bisectorNormal_not_collinear hg₀ hh hne.symm (-c 0 / c 1) hcol
    have h2le : 2 ≤ C.codim y := by
      have := hli.fintype_card_le_finrank; simpa [codim] using this
    omega
  obtain ⟨_, hcells⟩ := C.unique_facet_cellSet_and_codim hγ₀ hg₀ hfx₀ huniq₀
  obtain ⟨g₀', hg₀', _, hnorm₀, hiff₀⟩ := C.exists_side_partner hg₀
  let δ := C.starRadius y / 2
  have hδ_pos : 0 < δ := half_pos (C.starRadius_pos y)
  have hδ_lt : δ < C.starRadius y := half_lt_self (C.starRadius_pos y)
  apply C.isLocalHomeomorphAt_of_linkProj_bij y hδ_pos hδ_lt
  let n₀ : C.W y := ⟨C.activeNormal y γ₀ hγ₀ g₀ hfx₀, C.activeNormal_mem_W y γ₀ hγ₀ g₀ hg₀ hfx₀⟩
  have hn₀_ne : n₀ ≠ 0 := fun h => C.activeNormal_ne_zero y γ₀ hγ₀ g₀ hg₀ hfx₀ (congrArg Subtype.val h)
  let u₀ : Metric.sphere (0 : C.W y) 1 := unitW n₀ hn₀_ne
  -- Every unit vector in 1D `W y` equals `u₀` or `-u₀`!
  have hsp_eq : ∀ u : Metric.sphere (0 : C.W y) 1, u = u₀ ∨ u = ⟨-u₀.1, by simp [norm_eq_of_mem_sphere]⟩ := by
    intro u
    have hspan : Submodule.span ℝ ({u₀.1} : Set (C.W y)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u₀)]; exact h1.symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : u.1 ∈ _)
    have hc2 : |c| = 1 := by
      have hnu : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
      have hnu0 : ‖u₀.1‖ = 1 := norm_eq_of_mem_sphere u₀
      rw [← hc, norm_smul, Real.norm_eq_abs, hnu0, mul_one] at hnu; exact hnu
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc2 with rfl | rfl
    · left; exact Subtype.ext (by simpa using hc.symm)
    · right; exact Subtype.ext (by simpa using hc.symm)
  have hγ₁ : γ₀ * C.facetΓ g₀ hg₀ ∈ C.cellSet y := C.cellSet_mul_facet hγ₀ hg₀ hfx₀
  have hfx₁ : B_R (C.cellPt y (γ₀ * C.facetΓ g₀ hg₀) hγ₁).1.val (bisectorNormal g₀' C.p) = 0 := by
    have hpt : (C.cellPt y (γ₀ * C.facetΓ g₀ hg₀) hγ₁).1.val = applyReal g₀⁻¹ (C.cellPt y γ₀ hγ₀).1.val := by
      change applyReal (γ₀ * C.facetΓ g₀ hg₀).1⁻¹ (C.devMap y).val = applyReal g₀⁻¹ (applyReal γ₀.1⁻¹ (C.devMap y).val)
      rw [Subgroup.coe_mul, mul_inv_rev, applyReal_mul]; rfl
    rw [hpt]
    exact ((hiff₀ _).mp ⟨C.inDirichletPoly_of_DH _, hfx₀⟩).2
  have hn₁_eq : C.activeNormal y (γ₀ * C.facetΓ g₀ hg₀) hγ₁ g₀' hfx₁ = -n₀.1 := by
    apply OrthVec.ext
    simp only [activeNormal_val, OrthVec.neg_val, n₀]
    rw [Subgroup.coe_mul, applyReal_mul]
    change applyReal γ₀.1 (applyReal g₀ (bisectorNormal g₀' C.p)) = -applyReal γ₀.1 (bisectorNormal g₀ C.p)
    have h1' := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at h1'
    have h2' := congrArg Neg.neg h1'; simp only [neg_neg] at h2'
    rw [← h2', applyReal_neg]
  have hinner_u0 : 0 < inner ℝ u₀.1.1 n₀.1 := by
    change 0 < inner ℝ ((‖n₀‖⁻¹) • n₀.1) n₀.1
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn₀_ne)) (sq_pos_of_pos (norm_pos_iff.mpr (fun h => hn₀_ne (Subtype.ext h))))
  have hu0_neg_C0 : (-u₀.1).1 ∈ C.cellCone y γ₀ hγ₀ := fun g hg hfx => by
    have hgg : g = g₀ := by by_contra hne; exact absurd hfx (ne_of_lt (huniq₀ g hg hne))
    subst g
    change inner ℝ (-u₀.1.1) n₀.1 ≤ 0
    rw [inner_neg_left]; linarith
  have hu0_C1 : u₀.1.1 ∈ C.cellCone y (γ₀ * C.facetΓ g₀ hg₀) hγ₁ := fun g hg hfx => by
    have hpt : (C.cellPt y (γ₀ * C.facetΓ g₀ hg₀) hγ₁).1.val = applyReal g₀⁻¹ (C.cellPt y γ₀ hγ₀).1.val := by
      change applyReal (γ₀ * C.facetΓ g₀ hg₀).1⁻¹ (C.devMap y).val = applyReal g₀⁻¹ (applyReal γ₀.1⁻¹ (C.devMap y).val)
      rw [Subgroup.coe_mul, mul_inv_rev, applyReal_mul]; rfl
    have hgg : g = g₀' := by
      by_contra hne
      have hlt := C.unique_facet_preserved hg₀ hg₀' hnorm₀ hiff₀ hfx₀ huniq₀ hg hne
      rw [← hpt] at hlt; exact absurd hfx (ne_of_lt hlt)
    subst g
    rw [hn₁_eq, inner_neg_right]; linarith
  constructor
  · -- Injectivity of `linkProj`:
    intro z₁ z₂ hproj
    obtain ⟨γa, hγa, hua, hz1⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt z₁
    obtain ⟨γb, hγb, hub, hz2⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt z₂
    rw [hz1, hz2]
    set u := C.linkProj y hδ_pos hδ_lt z₁
    have hub' : u.1.1 ∈ C.cellCone y γb hγb := by rw [show u = C.linkProj y hδ_pos hδ_lt z₂ from hproj]; exact hub
    -- Split `u = u₀` vs `u = -u₀`; in each case only ONE of `{γ₀, γ₀ J}` vs `{γ₁, γ₁ J}` contains `u`!
    have hside_excl : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (w : Metric.sphere (0 : C.W y) 1),
        w.1.1 ∈ C.cellCone y γ hγ →
        (w = u₀ → γ = γ₀ * C.facetΓ g₀ hg₀ ∨ γ = γ₀ * C.facetΓ g₀ hg₀ * C.JΓ) ∧
        (w = ⟨-u₀.1, by simp [norm_eq_of_mem_sphere]⟩ → γ = γ₀ ∨ γ = γ₀ * C.JΓ) := by
      intro γ hγ w hw
      have hJ_n0 : ∀ (hγ' : γ₀ * C.JΓ ∈ C.cellSet y), w.1.1 ∈ C.cellCone y (γ₀ * C.JΓ) hγ' →
          inner ℝ w.1.1 n₀.1 ≤ 0 := fun hγ' hw' => by
        obtain ⟨g₀T, hg₀T, _, hJg₀⟩ := C.exists_J_partner hg₀
        have hfxT : B_R (C.cellPt y (γ₀ * C.JΓ) hγ').1.val (bisectorNormal g₀T C.p) = 0 := by
          change B_R (applyReal ((γ₀.1 * C.J_g)⁻¹) (C.devMap y).val) (bisectorNormal g₀T C.p) = 0
          rw [mul_inv_rev, C.J_inv, applyReal_mul, B_R_applyReal_left, C.J_inv]
          rw [← hJg₀, ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]; exact hfx₀
        have heq_n : C.activeNormal y (γ₀ * C.JΓ) hγ' g₀T hfxT = n₀.1 := by
          apply OrthVec.ext
          simp only [activeNormal_val, n₀]
          rw [Subgroup.coe_mul, applyReal_mul]
          change applyReal γ₀.1 (applyReal C.J_g (bisectorNormal g₀T C.p)) = applyReal γ₀.1 (bisectorNormal g₀ C.p)
          rw [← hJg₀, ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]
        simpa [heq_n] using hw' g₀T hg₀T hfxT
      have hJ_n1 : ∀ (hγ' : γ₀ * C.facetΓ g₀ hg₀ * C.JΓ ∈ C.cellSet y),
          w.1.1 ∈ C.cellCone y (γ₀ * C.facetΓ g₀ hg₀ * C.JΓ) hγ' →
          0 ≤ inner ℝ w.1.1 n₀.1 := fun hγ' hw' => by
        obtain ⟨g₀'T, hg₀'T, _, hJg₀'⟩ := C.exists_J_partner hg₀'
        have hfxT : B_R (C.cellPt y (γ₀ * C.facetΓ g₀ hg₀ * C.JΓ) hγ').1.val (bisectorNormal g₀'T C.p) = 0 := by
          change B_R (applyReal (((γ₀ * C.facetΓ g₀ hg₀).1 * C.J_g)⁻¹) (C.devMap y).val) (bisectorNormal g₀'T C.p) = 0
          rw [mul_inv_rev, C.J_inv, applyReal_mul, B_R_applyReal_left, C.J_inv]
          rw [← hJg₀', ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]; exact hfx₁
        have heq_n : C.activeNormal y (γ₀ * C.facetΓ g₀ hg₀ * C.JΓ) hγ' g₀'T hfxT = -n₀.1 := by
          apply OrthVec.ext
          simp only [activeNormal_val, OrthVec.neg_val, n₀]
          rw [Subgroup.coe_mul, Subgroup.coe_mul, applyReal_mul, applyReal_mul]
          change applyReal γ₀.1 (applyReal g₀ (applyReal C.J_g (bisectorNormal g₀'T C.p))) =
            -applyReal γ₀.1 (bisectorNormal g₀ C.p)
          rw [← hJg₀', ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]
          have h1' := congrArg (applyReal g₀) hnorm₀; rw [applyReal_apply_inv, applyReal_neg] at h1'
          have h2' := congrArg Neg.neg h1'; simp only [neg_neg] at h2'; rw [← h2', applyReal_neg]
        have hle := hw' g₀'T hg₀'T hfxT
        rw [heq_n, inner_neg_right] at hle; linarith
      constructor
      · intro hwu
        rcases hcells γ hγ with rfl | rfl | rfl | rfl
        · exfalso; have := hw g₀ hg₀ hfx₀; rw [hwu] at this; linarith
        · exfalso; have := hJ_n0 hγ hw; rw [hwu] at this; linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro hwu
        rcases hcells γ hγ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; have := hw g₀' hg₀' hfx₁; rw [hn₁_eq, hwu] at this
          change inner ℝ (-u₀.1.1) (-n₀.1) ≤ 0 at this; rw [inner_neg_left, inner_neg_right, neg_neg] at this; linarith
        · exfalso; have := hJ_n1 hγ hw; rw [hwu] at this
          change 0 ≤ inner ℝ (-u₀.1.1) n₀.1 at this; rw [inner_neg_left] at this; linarith
    have heq_u : C.linkCellEmbed y hδ_pos hδ_lt γb hγb (C.linkProj y hδ_pos hδ_lt z₂) hub =
        C.linkCellEmbed y hδ_pos hδ_lt γb hγb u hub' := by
      congr 1; exact hproj.symm
    rw [heq_u]
    rcases hsp_eq u with hu_eq | hu_eq
    · rcases (hside_excl γa hγa u hua).1 hu_eq with rfl | rfl <;>
        rcases (hside_excl γb hγb u hub').1 hu_eq with rfl | rfl
      · rfl
      · exact C.linkCellEmbed_stab y hδ_pos hδ_lt _ hγa u hua hub'
      · exact (C.linkCellEmbed_stab y hδ_pos hδ_lt _ hγb u hub' hua).symm
      · rfl
    · rcases (hside_excl γa hγa u hua).2 hu_eq with rfl | rfl <;>
        rcases (hside_excl γb hγb u hub').2 hu_eq with rfl | rfl
      · rfl
      · exact C.linkCellEmbed_stab y hδ_pos hδ_lt _ hγa u hua hub'
      · exact (C.linkCellEmbed_stab y hδ_pos hδ_lt _ hγb u hub' hua).symm
      · rfl
  · -- Surjectivity of `linkProj`:
    intro u
    rcases hsp_eq u with rfl | rfl
    · exact ⟨C.linkCellEmbed y hδ_pos hδ_lt _ hγ₁ u₀ hu0_C1, C.linkProj_linkCellEmbed _ _ _ _ _ _ _⟩
    · exact ⟨C.linkCellEmbed y hδ_pos hδ_lt γ₀ hγ₀ ⟨-u₀.1, by simp [norm_eq_of_mem_sphere]⟩ hu0_neg_C0,
        C.linkProj_linkCellEmbed _ _ _ _ _ _ _⟩


/-! ### 2c. Base case `c = 2`: exact 2D trigonometric wedge tiling -/

/-- When `codim y = 2`, no cell `γ ∈ cellSet y` can have three pairwise distinct active facets. -/
lemma at_most_two_active_of_codim_two {y : C.Ytilde} (h2 : C.codim y = 2)
    {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {g₀ g₁ g₂ : IntOrthGroup G_UA7} (hg₀ : g₀ ∈ C.G_ret) (hg₁ : g₁ ∈ C.G_ret) (hg₂ : g₂ ∈ C.G_ret)
    (h01 : g₀ ≠ g₁) (h02 : g₀ ≠ g₂) (h12 : g₁ ≠ g₂)
    (hfx₀ : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₀ C.p) = 0)
    (hfx₁ : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₁ C.p) = 0)
    (hfx₂ : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₂ C.p) = 0) : False := by
  let n : Fin 3 → C.W y :=
    ![⟨C.activeNormal y γ hγ g₀ hfx₀, C.activeNormal_mem_W y γ hγ g₀ hg₀ hfx₀⟩,
      ⟨C.activeNormal y γ hγ g₁ hfx₁, C.activeNormal_mem_W y γ hγ g₁ hg₁ hfx₁⟩,
      ⟨C.activeNormal y γ hγ g₂ hfx₂, C.activeNormal_mem_W y γ hγ g₂ hg₂ hfx₂⟩]
  have hnot_li : ¬ LinearIndependent ℝ n := by
    intro hli
    have hle : Fintype.card (Fin 3) ≤ Module.finrank ℝ (C.W y) := hli.fintype_card_le_finrank
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    have hfr : Module.finrank ℝ (C.W y) = 2 := h2
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push_neg at hnot_li
  obtain ⟨c, hsum, i₀, hci₀⟩ := hnot_li
  have hsum_vec : c 0 • bisectorNormal g₀ C.p + c 1 • bisectorNormal g₁ C.p +
      c 2 • bisectorNormal g₂ C.p = 0 := by
    have h1 := congrArg (fun w : C.W y => applyReal γ.1⁻¹ w.1.val) hsum
    simp only [Fin.sum_univ_three, n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Submodule.coe_add, Submodule.coe_smul, OrthVec.add_val,
      OrthVec.smul_val, activeNormal_val, Submodule.coe_zero, OrthVec.zero_val, applyReal_add,
      applyReal_smul, applyReal_inv_apply, applyReal_zero] at h1
    exact h1
  -- Helper: two distinct bisector normals cannot satisfy a nontrivial linear relation
  have hno_pair : ∀ {a b : IntOrthGroup G_UA7}, a ∈ C.G_ret → b ∈ C.G_ret → a ≠ b →
      ∀ α β : ℝ, α • bisectorNormal a C.p + β • bisectorNormal b C.p = 0 → α = 0 ∧ β = 0 := by
    intro a b ha hb hab α β hrel
    by_cases hβ : β = 0
    · refine ⟨?_, hβ⟩
      rw [hβ, zero_smul, add_zero] at hrel
      have ha_ne : bisectorNormal a C.p ≠ 0 := fun h0 => by
        have := C.bisectorNormal_norm_pos ha; rw [h0, B_R_zero_left] at this; linarith
      exact (smul_eq_zero.mp hrel).resolve_right ha_ne
    · exfalso
      have h1 : β • bisectorNormal b C.p = (-α) • bisectorNormal a C.p := by
        have := eq_neg_of_add_eq_zero_right hrel; simpa [neg_smul] using this
      have h2 := congrArg (β⁻¹ • ·) h1
      dsimp only at h2
      rw [smul_smul, inv_mul_cancel₀ hβ, one_smul, smul_smul] at h2
      exact C.bisectorNormal_not_collinear ha hb hab (β⁻¹ * -α) h2
  -- All three coefficients `c 0, c 1, c 2` must be nonzero!
  have hc0 : c 0 ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hsum_vec
    obtain ⟨h1, h2'⟩ := hno_pair hg₁ hg₂ h12 (c 1) (c 2) hsum_vec
    fin_cases i₀ <;> contradiction
  have hc1 : c 1 ≠ 0 := by
    intro h1; rw [h1, zero_smul, add_zero] at hsum_vec
    obtain ⟨h0, h2'⟩ := hno_pair hg₀ hg₂ h02 (c 0) (c 2) hsum_vec
    fin_cases i₀ <;> contradiction
  have hc2 : c 2 ≠ 0 := by
    intro h2'; rw [h2', zero_smul, add_zero] at hsum_vec
    obtain ⟨h0, h1⟩ := hno_pair hg₀ hg₁ h01 (c 0) (c 1) hsum_vec
    fin_cases i₀ <;> contradiction
  -- Pair with `C.pR`: `c 0 * d₀ + c 1 * d₁ + c 2 * d₂ = 0` with `d₀, d₁, d₂ < 0`!
  have hd₀ : B_R C.pR (bisectorNormal g₀ C.p) < 0 := C.B_R_pR_bisectorNormal_neg hg₀
  have hd₁ : B_R C.pR (bisectorNormal g₁ C.p) < 0 := C.B_R_pR_bisectorNormal_neg hg₁
  have hd₂ : B_R C.pR (bisectorNormal g₂ C.p) < 0 := C.B_R_pR_bisectorNormal_neg hg₂
  have hp_sum : c 0 * B_R C.pR (bisectorNormal g₀ C.p) +
      c 1 * B_R C.pR (bisectorNormal g₁ C.p) +
      c 2 * B_R C.pR (bisectorNormal g₂ C.p) = 0 := by
    have := congrArg (B_R C.pR) hsum_vec
    rwa [B_R_add_right, B_R_add_right, B_R_smul_right, B_R_smul_right, B_R_smul_right, B_R_zero_right] at this
  -- Helper: no bisector normal is a strictly positive linear combination of two other normals!
  have hcontra_pos : ∀ {ga gb gc : IntOrthGroup G_UA7}, ga ∈ C.G_ret → gb ∈ C.G_ret → gc ∈ C.G_ret →
      gb ≠ ga → gc ≠ ga → ∀ {α β : ℝ}, 0 < α → 0 < β →
      bisectorNormal ga C.p = α • bisectorNormal gb C.p + β • bisectorNormal gc C.p → False := by
    intro ga gb gc hga hgb hgc hba hca α β hα hβ heq
    obtain ⟨w, _, _, hwa, hw_rest⟩ := C.cert.genuine_facets ga hga
    have hwb : B_R (castQ w) (bisectorNormal gb C.p) < 0 := hw_rest gb hgb hba
    have hwc : B_R (castQ w) (bisectorNormal gc C.p) < 0 := hw_rest gc hgc hca
    rw [heq, B_R_add_right, B_R_smul_right, B_R_smul_right] at hwa
    nlinarith
  have hisolate0 : bisectorNormal g₀ C.p =
      (-c 1 / c 0) • bisectorNormal g₁ C.p + (-c 2 / c 0) • bisectorNormal g₂ C.p := by
    have h1 : c 0 • bisectorNormal g₀ C.p = (-c 1) • bisectorNormal g₁ C.p + (-c 2) • bisectorNormal g₂ C.p := by
      ext i; have := congrFun hsum_vec i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this ⊢; linarith
    have h2 := congrArg ((c 0)⁻¹ • ·) h1
    dsimp only at h2
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_add, smul_smul, smul_smul] at h2
    simpa [div_eq_inv_mul] using h2
  have hisolate1 : bisectorNormal g₁ C.p =
      (-c 0 / c 1) • bisectorNormal g₀ C.p + (-c 2 / c 1) • bisectorNormal g₂ C.p := by
    have h1 : c 1 • bisectorNormal g₁ C.p = (-c 0) • bisectorNormal g₀ C.p + (-c 2) • bisectorNormal g₂ C.p := by
      ext i; have := congrFun hsum_vec i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this ⊢; linarith
    have h2 := congrArg ((c 1)⁻¹ • ·) h1
    dsimp only at h2
    rw [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_add, smul_smul, smul_smul] at h2
    simpa [div_eq_inv_mul] using h2
  have hisolate2 : bisectorNormal g₂ C.p =
      (-c 0 / c 2) • bisectorNormal g₀ C.p + (-c 1 / c 2) • bisectorNormal g₁ C.p := by
    have h1 : c 2 • bisectorNormal g₂ C.p = (-c 0) • bisectorNormal g₀ C.p + (-c 1) • bisectorNormal g₁ C.p := by
      ext i; have := congrFun hsum_vec i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this ⊢; linarith
    have h2 := congrArg ((c 2)⁻¹ • ·) h1
    dsimp only at h2
    rw [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_add, smul_smul, smul_smul] at h2
    simpa [div_eq_inv_mul] using h2
  rcases lt_or_gt_of_ne hc0 with h0 | h0 <;>
    rcases lt_or_gt_of_ne hc1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hc2 with h2' | h2'
  · nlinarith
  · exact hcontra_pos hg₂ hg₀ hg₁ h02 h12 (div_pos (neg_pos.mpr h0) h2') (div_pos (neg_pos.mpr h1) h2') hisolate2
  · exact hcontra_pos hg₁ hg₀ hg₂ h01 h12.symm (div_pos (neg_pos.mpr h0) h1) (div_pos (neg_pos.mpr h2') h1) hisolate1
  · exact hcontra_pos hg₀ hg₁ hg₂ h01.symm h02.symm (div_pos_of_neg_of_neg (neg_neg_of_pos h1) h0)
      (div_pos_of_neg_of_neg (neg_neg_of_pos h2') h0) hisolate0
  · exact hcontra_pos hg₀ hg₁ hg₂ h01.symm h02.symm (div_pos (neg_pos.mpr h1) h0) (div_pos (neg_pos.mpr h2') h0) hisolate0
  · exact hcontra_pos hg₁ hg₀ hg₂ h01 h12.symm (div_pos_of_neg_of_neg (neg_neg_of_pos h0) h1)
      (div_pos_of_neg_of_neg (neg_neg_of_pos h2') h1) hisolate1
  · exact hcontra_pos hg₂ hg₀ hg₁ h02 h12 (div_pos_of_neg_of_neg (neg_neg_of_pos h0) h2')
      (div_pos_of_neg_of_neg (neg_neg_of_pos h1) h2') hisolate2
  · nlinarith

/-- When `codim y = 2`, every cell `γ ∈ cellSet y` has EXACTLY two active facets forming a `GenuineRidge`. -/
lemma exists_unique_two_active_of_codim_two {y : C.Ytilde} (h2 : C.codim y = 2)
    {γ : C.Gam} (hγ : γ ∈ C.cellSet y) :
    ∃ g₁ g₂ : IntOrthGroup G_UA7,
      C.cert.isGenuineRidge g₁ g₂ ∧
      B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₁ C.p) = 0 ∧
      B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₂ C.p) = 0 ∧
      ∀ h ∈ C.G_ret, h ≠ g₁ → h ≠ g₂ → B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) < 0 := by
  have hex1 : ∃ g₁ ∈ C.G_ret, B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₁ C.p) = 0 := by
    by_contra hnot; push_neg at hnot
    have hnone : ∀ g ∈ C.G_ret, B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) < 0 :=
      fun g hg => lt_of_le_of_ne ((C.cellPt y γ hγ).2 g hg) (hnot g hg)
    have := C.codim_zero_of_no_active hγ hnone; omega
  obtain ⟨g₁, hg₁, hfx₁⟩ := hex1
  have hex2 : ∃ g₂ ∈ C.G_ret, g₂ ≠ g₁ ∧ B_R (C.cellPt y γ hγ).1.val (bisectorNormal g₂ C.p) = 0 := by
    by_contra hnot; push_neg at hnot
    have huniq : ∀ h ∈ C.G_ret, h ≠ g₁ → B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) < 0 :=
      fun h hh hne => lt_of_le_of_ne ((C.cellPt y γ hγ).2 h hh) (hnot h hh hne)
    have := (C.unique_facet_cellSet_and_codim hγ hg₁ hfx₁ huniq).1; omega
  obtain ⟨g₂, hg₂, h21, hfx₂⟩ := hex2
  have huniq : ∀ h ∈ C.G_ret, h ≠ g₁ → h ≠ g₂ →
      B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) < 0 := fun h hh h1 h2' =>
    lt_of_le_of_ne ((C.cellPt y γ hγ).2 h hh) fun hfxh =>
      C.at_most_two_active_of_codim_two h2 hγ hg₁ hg₂ hh h21.symm h1.symm h2'.symm hfx₁ hfx₂ hfxh
  have hpd : posDefGram2 (bisectorNormal g₁ C.p) (bisectorNormal g₂ C.p) := by
    have h11 := C.bisectorNormal_norm_pos hg₁
    refine ⟨h11, ?_⟩
    set r₁ := bisectorNormal g₁ C.p
    set r₂ := bisectorNormal g₂ C.p
    let w : Fin 9 → ℝ := r₂ - (B_R r₁ r₂ / B_R r₁ r₁) • r₁
    have hwx : B_R (C.cellPt y γ hγ).1.val w = 0 := by
      dsimp only [w]; rw [B_R_sub_right, B_R_smul_right, hfx₂, hfx₁, mul_zero, sub_zero]
    have hw_ne : w ≠ 0 := fun h0 =>
      C.bisectorNormal_not_collinear hg₁ hg₂ h21.symm (B_R r₁ r₂ / B_R r₁ r₁) (sub_eq_zero.mp h0)
    have hw_pos : 0 < B_R w w := B_R_pos_of_orth_timelike (H8_B_self_neg C.hpp (C.cellPt y γ hγ).1) hwx hw_ne
    have hw_eq : B_R w w = (B_R r₁ r₁ * B_R r₂ r₂ - (B_R r₁ r₂) ^ 2) / B_R r₁ r₁ := by
      dsimp only [w]
      rw [B_R_sub_left, B_R_sub_right, B_R_sub_right, B_R_smul_left, B_R_smul_right,
        B_R_smul_left, B_R_smul_right, B_R_symm r₂ r₁]
      field_simp [h11.ne']; ring
    rw [hw_eq, div_pos_iff_of_pos_right h11] at hw_pos
    exact hw_pos
  have hgen : C.cert.isGenuineRidge g₁ g₂ := by
    rcases C.cert.ridge_classification g₁ hg₁ g₂ hg₂ h21.symm hpd with hgen | hthird
    · exact hgen
    · exfalso
      obtain ⟨h, hh, hh1, hh2, hfxh⟩ := hthird (C.cellPt y γ hγ).1.val (C.inDirichletPoly_of_DH _) hfx₁ hfx₂
      exact absurd hfxh (ne_of_lt (huniq h hh hh1 hh2))
  exact ⟨g₁, g₂, hgen, hfx₁, hfx₂, huniq⟩

/-- Helper for 2D wedge membership on `[0, 2π)`: for `0 ≤ A < B ≤ 2π` with `B - A < π` and
`α ∈ [0, 2π)`, `sin (A - α) ≤ 0 ∧ sin (α - B) ≤ 0` iff `α ∈ [A, B]` or `(B = 2π ∧ α = 0)`. -/
private lemma sin_wedge_iff {A B α : ℝ} (hA0 : 0 ≤ A) (hAB : A < B) (hBpi : B ≤ 2 * Real.pi)
    (hθ : B - A < Real.pi) (hα0 : 0 ≤ α) (hα2pi : α < 2 * Real.pi) :
    (Real.sin (A - α) ≤ 0 ∧ Real.sin (α - B) ≤ 0) ↔
      ((A ≤ α ∧ α ≤ B) ∨ (B = 2 * Real.pi ∧ α = 0)) := by
  constructor
  · rintro ⟨hs1, hs2⟩
    by_cases h1 : α < A
    · -- `0 < A - α < 2π`
      by_cases hlt : A - α < Real.pi
      · exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt) (not_lt.mpr hs1)
      · -- `A - α ≥ π` ⇒ `B - α > π`, and `B - α ≤ 2π`
        by_cases hwrap : B = 2 * Real.pi ∧ α = 0
        · exact Or.inr hwrap
        · exfalso
          have hlt2pi : B - α < 2 * Real.pi := by
            by_contra hge
            have hBeq : B = 2 * Real.pi := by linarith
            have hαeq : α = 0 := by linarith
            exact hwrap ⟨hBeq, hαeq⟩
          have hpos : 0 < α - B + 2 * Real.pi := by linarith
          have hltpi : α - B + 2 * Real.pi < Real.pi := by linarith
          have hsp := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
          rw [Real.sin_add_two_pi] at hsp
          linarith
    · by_cases h2 : B < α
      · exfalso
        by_cases hlt : α - B < Real.pi
        · exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt) (not_lt.mpr hs2)
        · -- `α - B ≥ π` ⇒ `α - A > π` and `α - A < 2π`
          have hpos : 0 < A - α + 2 * Real.pi := by linarith
          have hltpi : A - α + 2 * Real.pi < Real.pi := by linarith
          have hsp := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
          rw [Real.sin_add_two_pi] at hsp
          linarith
      · exact Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · constructor
      · have hpos : 0 ≤ α - A := by linarith
        have hle : α - A ≤ Real.pi := by linarith
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
        rw [show A - α = -(α - A) by ring, Real.sin_neg]; linarith
      · have hpos : 0 ≤ B - α := by linarith
        have hle : B - α ≤ Real.pi := by linarith
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
        rw [show α - B = -(B - α) by ring, Real.sin_neg]; linarith
    · constructor
      · have hpos : 0 ≤ 2 * Real.pi - A := by linarith
        have hle : 2 * Real.pi - A ≤ Real.pi := by linarith
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
        rw [sub_zero, show A = -(2 * Real.pi - A) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
        linarith
      · rw [zero_sub, Real.sin_neg, Real.sin_two_pi, neg_zero]

private lemma inv_mul_inv_eq_one_aux {G : Type*} [Group G] {a b : G} (h : b⁻¹ * a⁻¹ = 1) : a * b = 1 := by
  have := congrArg Inv.inv h; simpa using this

private lemma inv_mul_inv_eq_J_aux {G : Type*} [Group G] {a b j : G} (hj : j⁻¹ = j) (h : b⁻¹ * a⁻¹ = j) :
    a * b = j := by
  have := congrArg Inv.inv h; simpa [hj] using this

set_option maxHeartbeats 1200000 in
/-- **Case `c = 2`**: codimension-2 ridge points are local homeomorphisms of `devMap` via the
exact single-winding dihedral angle tiling from `cert.ridge_cycles_single_winding`. -/
lemma isLocalHomeomorphAt_of_codim_two {y : C.Ytilde} (h2 : C.codim y = 2) :
    ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  obtain ⟨γ₀, hγ₀⟩ := C.cellSet_nonempty y
  obtain ⟨g₁, g₂, hgen0, hfx₁0, hfx₂0, _⟩ := C.exists_unique_two_active_of_codim_two h2 hγ₀
  obtain ⟨L, d, hL, a, b, k, hd1, ⟨ha0, hb0⟩, hgen_t_raw, hk_t, hstep_t, ⟨hCd, _⟩, hangle_sum⟩ :=
    C.cert.ridge_cycles_single_winding g₁ g₂ hgen0
  have hgen_t : ∀ t : Fin L, a t ∈ C.G_ret ∧ b t ∈ C.G_ret ∧ a t ≠ b t ∧
      posDefGram2 (bisectorNormal (a t) C.p) (bisectorNormal (b t) C.p) :=
    fun t => C.cert.isGenuineRidge_props (a t) (b t) (hgen_t_raw t)
  -- Group-level cycle steps `kΓ t`, `sΓ t = kΓ t * (a t)⁻¹`, and cell sequence `γSeq m`
  let kΓ : Fin L → C.Gam := fun t => ⟨k t, by
    rcases hk_t t with h1 | hJ
    · rw [h1]; exact C.Γ.one_mem
    · rw [hJ]; exact C.JΓ.2⟩
  let aΓ : Fin L → C.Gam := fun t => C.facetΓ (a t) (hgen_t t).1
  let bΓ : Fin L → C.Gam := fun t => C.facetΓ (b t) (hgen_t t).2.1
  let sΓ : Fin L → C.Gam := fun t => kΓ t * (aΓ t)⁻¹
  let idx : ℕ → Fin L := fun m => ⟨m % L, Nat.mod_lt m hL⟩
  let γSeq : ℕ → C.Gam := fun m => Nat.rec γ₀ (fun i cur => cur * (sΓ (idx i))⁻¹) m
  have hγSeq_zero : γSeq 0 = γ₀ := rfl
  have hγSeq_succ : ∀ m, γSeq (m + 1) = γSeq m * (sΓ (idx m))⁻¹ := fun _ => rfl
  have hkΓ_inv : ∀ t : Fin L, (kΓ t)⁻¹ = kΓ t := fun t => by
    apply Subtype.ext; change (k t)⁻¹ = k t
    rcases hk_t t with h1 | hJ
    · rw [h1, inv_one]
    · rw [hJ, C.J_inv]
  have hsΓ_inv : ∀ t : Fin L, (sΓ t)⁻¹ = aΓ t * kΓ t := fun t => by
    dsimp only [sΓ]; rw [mul_inv_rev, inv_inv, hkΓ_inv]
  -- Monodromy product identity: `γSeq (r * L) = γ₀ * (C_mon ^ r)⁻¹`
  let C_mon : IntOrthGroup G_UA7 := ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
  have hγSeq_add_L : ∀ r : ℕ, (γSeq (r * L + L)).1 = (γSeq (r * L)).1 * C_mon⁻¹ := by
    intro r
    have htake : ∀ j ≤ L,
        (γSeq (r * L + j)).1 =
          (γSeq (r * L)).1 * ((((List.finRange L).take j).reverse.map fun t => k t * (a t)⁻¹).prod)⁻¹ := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hjlt : j < L := Nat.lt_of_succ_le hj
        rw [← Nat.add_assoc, hγSeq_succ, Subgroup.coe_mul, ih (Nat.le_of_lt hjlt), mul_assoc]
        congr 1
        have htake_s : (List.finRange L).take (j + 1) = (List.finRange L).take j ++ [⟨j, hjlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hjlt]), List.getElem_finRange]
          simp [Fin.cast]
        rw [htake_s, List.reverse_append, List.reverse_singleton, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton, mul_inv_rev]
        have hidx : idx (r * L + j) = ⟨j, hjlt⟩ := by
          ext; dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjlt]
        rw [hidx]; rfl
    have hL' := htake L le_rfl
    rwa [List.take_of_length_le (by simp)] at hL'
  have hγSeq_mul_L : ∀ r : ℕ, (γSeq (r * L)).1 = γ₀.1 * (C_mon ^ r)⁻¹ := by
    intro r
    induction r with
    | zero => simp [hγSeq_zero]
    | succ r ih =>
      rw [Nat.succ_mul, hγSeq_add_L, ih, mul_assoc, ← mul_inv_rev, ← pow_succ']
  let N : ℕ := d * L
  have hN_pos : 0 < N := Nat.mul_pos (by omega) hL
  have hγSeq_period : γSeq N = γ₀ := by
    apply Subtype.ext; rw [hγSeq_mul_L d, hCd, inv_one, mul_one]
  -- Induction: every `γSeq m ∈ cellSet y`, and `a (idx m)`, `b (idx m)` are active at `γSeq m`!
  have hγSeq_active : ∀ m : ℕ, ∃ hγm : γSeq m ∈ C.cellSet y,
      B_R (C.cellPt y (γSeq m) hγm).1.val (bisectorNormal (a (idx m)) C.p) = 0 ∧
      B_R (C.cellPt y (γSeq m) hγm).1.val (bisectorNormal (b (idx m)) C.p) = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨hγ₀, ?_, ?_⟩
      · have h0 : idx 0 = ⟨0, hL⟩ := by ext; simp [idx]
        rw [h0, ha0]; exact hfx₁0
      · have h0 : idx 0 = ⟨0, hL⟩ := by ext; simp [idx]
        rw [h0, hb0]; exact hfx₂0
    | succ m ih =>
      obtain ⟨hγm, hfa, hfb⟩ := ih
      have h1 : γSeq m * aΓ (idx m) ∈ C.cellSet y :=
        C.cellSet_mul_facet hγm (hgen_t (idx m)).1 hfa
      have hγs : γSeq (m + 1) ∈ C.cellSet y := by
        rw [hγSeq_succ, hsΓ_inv, ← mul_assoc]
        rcases hk_t (idx m) with hk1 | hkJ
        · have hk1' : kΓ (idx m) = 1 := Subtype.ext hk1
          rwa [hk1', mul_one]
        · have hkJ' : kΓ (idx m) = C.JΓ := Subtype.ext hkJ
          rw [hkJ']; exact C.cellSet_mul_JΓ h1
      refine ⟨hγs, ?_⟩
      have hpt_eq : (C.cellPt y (γSeq (m + 1)) hγs).1.val =
          applyReal (k (idx m) * (a (idx m))⁻¹) (C.cellPt y (γSeq m) hγm).1.val := by
        change applyReal (γSeq (m + 1)).1⁻¹ (C.devMap y).val =
          applyReal (k (idx m) * (a (idx m))⁻¹) (applyReal (γSeq m).1⁻¹ (C.devMap y).val)
        rw [hγSeq_succ, Subgroup.coe_mul, mul_inv_rev, Subgroup.coe_inv, inv_inv, applyReal_mul]
        rfl
      have hnext_eq : idx (m + 1) = ⟨((idx m).val + 1) % L, Nat.mod_lt _ hL⟩ := by
        ext; dsimp only [idx]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [Nat.add_mod]
      have hmap := (hstep_t (idx m)).2 (C.cellPt y (γSeq m) hγm).1.val
        ⟨C.inDirichletPoly_of_DH _, hfa⟩ hfb
      rw [hpt_eq, hnext_eq]
      exact ⟨hmap.1.2, hmap.2⟩
  have hγSeq_mem : ∀ m : ℕ, γSeq m ∈ C.cellSet y := fun m => (hγSeq_active m).1
  have hγSeq_fa : ∀ m : ℕ,
      B_R (C.cellPt y (γSeq m) (hγSeq_mem m)).1.val (bisectorNormal (a (idx m)) C.p) = 0 :=
    fun m => (hγSeq_active m).2.1
  have hγSeq_fb : ∀ m : ℕ,
      B_R (C.cellPt y (γSeq m) (hγSeq_mem m)).1.val (bisectorNormal (b (idx m)) C.p) = 0 :=
    fun m => (hγSeq_active m).2.2
  -- Uniqueness of active facets at `γSeq m` (only `a (idx m)` and `b (idx m)`!)
  have hγSeq_uniq : ∀ m h, h ∈ C.G_ret → h ≠ a (idx m) → h ≠ b (idx m) →
      B_R (C.cellPt y (γSeq m) (hγSeq_mem m)).1.val (bisectorNormal h C.p) < 0 := fun m h hh ha' hb' =>
    lt_of_le_of_ne ((C.cellPt y (γSeq m) (hγSeq_mem m)).2 h hh) fun hfx =>
      C.at_most_two_active_of_codim_two h2 (hγSeq_mem m)
        (hgen_t (idx m)).1 (hgen_t (idx m)).2.1 hh (hgen_t (idx m)).2.2.1 ha'.symm hb'.symm
        (hγSeq_fa m) (hγSeq_fb m) hfx
  -- `γSeq` is periodic with period `N`: `γSeq (m + N) = γSeq m`
  have hγSeq_add_N : ∀ m : ℕ, γSeq (m + N) = γSeq m := by
    intro m
    induction m with
    | zero => simpa using hγSeq_period
    | succ m ih =>
      rw [show m + 1 + N = (m + N) + 1 by omega, hγSeq_succ, hγSeq_succ, ih]
      have hmod : idx (m + N) = idx m := by
        ext; dsimp only [idx, N]; rw [Nat.add_mul_mod_self_right]
      rw [hmod]
  -- Prove EVERY `γ ∈ C.cellSet y` lies in `S_cyc = {γ | ∃ m < N, γ = γSeq m ∨ γ = γSeq m * JΓ}`!
  let S_cyc : Set C.Gam := {γ | ∃ m < N, γ = γSeq m ∨ γ = γSeq m * C.JΓ}
  have hS_J : ∀ {γ}, γ ∈ S_cyc → γ * C.JΓ ∈ S_cyc := by
    rintro γ ⟨m, hm, rfl | rfl⟩
    · exact ⟨m, hm, Or.inr rfl⟩
    · exact ⟨m, hm, Or.inl (by rw [mul_assoc, C.JΓ_mul_JΓ, mul_one])⟩
  have hS_side_base : ∀ (m : ℕ) (hm : m < N) (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret),
      B_R (C.cellPt y (γSeq m) (hγSeq_mem m)).1.val (bisectorNormal g C.p) = 0 →
      γSeq m * C.facetΓ g hg ∈ S_cyc := by
    intro m hm g hg hfx
    by_cases hga : g = a (idx m)
    · subst hga
      have heq : γSeq m * C.facetΓ (a (idx m)) hg = γSeq (m + 1) * kΓ (idx m) := by
        rw [hγSeq_succ, hsΓ_inv, mul_assoc, mul_assoc, show kΓ (idx m) * kΓ (idx m) = 1 by
          apply Subtype.ext; change k (idx m) * k (idx m) = 1
          rcases hk_t (idx m) with h1 | hJ
          · rw [h1, mul_one]
          · rw [hJ, C.J_mul_J], mul_one]
      rw [heq]
      have hm1 : γSeq (m + 1) ∈ S_cyc := by
        by_cases hlast : m + 1 < N
        · exact ⟨m + 1, hlast, Or.inl rfl⟩
        · have heqN : m + 1 = N := by omega
          rw [heqN, hγSeq_period]; exact ⟨0, hN_pos, Or.inl rfl⟩
      rcases hk_t (idx m) with h1 | hJ
      · have : kΓ (idx m) = 1 := Subtype.ext h1; rwa [this, mul_one]
      · have : kΓ (idx m) = C.JΓ := Subtype.ext hJ; rw [this]; exact hS_J hm1
    · have hgb : g = b (idx m) := by
        by_contra hnb; exact absurd hfx (ne_of_lt (hγSeq_uniq m g hg hga hnb))
      subst g
      -- Predecessor index `m' = (m + N - 1) % N` satisfies `(m' + 1) = m` (or `N` if `m = 0`)!
      let m' : ℕ := if m = 0 then N - 1 else m - 1
      have hm'_lt : m' < N := by dsimp only [m']; split_ifs <;> omega
      have hγm_eq : γSeq m = γSeq m' * (sΓ (idx m'))⁻¹ := by
        dsimp only [m']; split_ifs with h0
        · subst h0
          have hsub : N - 1 + 1 = N := by omega
          have hs := hγSeq_succ (N - 1)
          rw [hsub, hγSeq_period] at hs; exact hs
        · have hsub : m - 1 + 1 = m := by omega
          have hs := hγSeq_succ (m - 1)
          rwa [hsub] at hs
      have hnext_eq : (⟨((idx m').val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = idx m := by
        ext; dsimp only [idx, m']; split_ifs with h0
        · subst h0
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show N - 1 + 1 = N by omega]; exact Nat.mul_mod_left d L
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m - 1 + 1 = m by omega]
      have hrel := (hstep_t (idx m')).1
      rw [hnext_eq] at hrel
      -- `(b (idx m))⁻¹ * s(idx m') ∈ {1, J_g}` ⇒ `s(idx m')⁻¹ * b(idx m) ∈ {1, J_g}`!
      rw [hγm_eq, mul_assoc]
      rcases hrel with h1 | hJ
      · have hsb : (sΓ (idx m'))⁻¹ * C.facetΓ (b (idx m)) hg = 1 := by
          apply Subtype.ext
          change (k (idx m') * (a (idx m'))⁻¹)⁻¹ * b (idx m) = 1
          have := congrArg Inv.inv h1
          rw [mul_inv_rev, inv_inv, inv_one] at this; exact this
        rw [hsb, mul_one]; exact ⟨m', hm'_lt, Or.inl rfl⟩
      · have hsb : (sΓ (idx m'))⁻¹ * C.facetΓ (b (idx m)) hg = C.JΓ := by
          apply Subtype.ext
          change (k (idx m') * (a (idx m'))⁻¹)⁻¹ * b (idx m) = C.J_g
          have := congrArg Inv.inv hJ
          rw [mul_inv_rev, inv_inv, C.J_inv] at this; exact this
        rw [hsb]; exact ⟨m', hm'_lt, Or.inr rfl⟩
  have hS_step : ∀ {a' b' : C.Gam × C.DH}, C.Step a' b' →
      a'.1 ∈ S_cyc → C.mkY a'.1 a'.2 = y → b'.1 ∈ S_cyc := by
    intro a' b' hs haS hmk
    cases hs with
    | stab γ x => exact hS_J haS
    | side γ x g hg hfx =>
      have hx_pt : x = C.cellPt y γ ⟨x, hmk⟩ := C.cellPt_eq_of_mkY hmk
      rcases haS with ⟨m, hm, rfl | rfl⟩
      · rw [hx_pt] at hfx
        exact hS_side_base m hm g hg hfx
      · -- `γ = γSeq m * JΓ`: pass `g` through `J_g` via `exists_J_partner`!
        obtain ⟨gT, hgT, hkT, hJg⟩ := C.exists_J_partner hg
        have hfxT : B_R (C.cellPt y (γSeq m) (hγSeq_mem m)).1.val (bisectorNormal gT C.p) = 0 := by
          have h1 : (C.cellPt y (γSeq m) (hγSeq_mem m)).1.val = applyReal C.J_g x.1.val := by
            change applyReal (γSeq m).1⁻¹ (C.devMap y).val = applyReal C.J_g x.1.val
            rw [← hmk, devMap_mkY, actΓ_val, Subgroup.coe_mul, applyReal_mul, applyReal_inv_apply]
            rfl
          rw [h1, B_R_applyReal_left, C.J_inv, ← hJg, ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]
          exact hfx
        have hmul : C.JΓ * C.facetΓ g hg = C.facetΓ gT hgT ∨
            C.JΓ * C.facetΓ g hg = C.facetΓ gT hgT * C.JΓ := by
          rcases hkT with h1 | hJ
          · left; apply Subtype.ext; change C.J_g * g = gT
            calc C.J_g * g = gT * (gT⁻¹ * C.J_g * g) := by simp only [mul_assoc, mul_inv_cancel_left]
              _ = gT := by rw [h1, mul_one]
          · right; apply Subtype.ext; change C.J_g * g = gT * C.J_g
            calc C.J_g * g = gT * (gT⁻¹ * C.J_g * g) := by simp only [mul_assoc, mul_inv_cancel_left]
              _ = gT * C.J_g := by rw [hJ]
        rw [mul_assoc]
        rcases hmul with h1 | hJ
        · rw [h1]; exact hS_side_base m hm gT hgT hfxT
        · rw [hJ, ← mul_assoc]; exact hS_J (hS_side_base m hm gT hgT hfxT)
  have hS_rev : ∀ {a' b' : C.Gam × C.DH}, C.Step a' b' →
      b'.1 ∈ S_cyc → C.mkY b'.1 b'.2 = y → a'.1 ∈ S_cyc := by
    intro a' b' hs hbS hmk
    cases hs with
    | stab γ x =>
      have := hS_J hbS; rwa [mul_assoc, C.JΓ_mul_JΓ, mul_one] at this
    | side γ x g hg hfx =>
      obtain ⟨g', hg', hk', _, hiff'⟩ := C.exists_side_partner hg
      have hfx' : B_R (C.sideMap g hg x hfx).1.val (bisectorNormal g' C.p) = 0 :=
        ((hiff' x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2
      have h1 := hS_step (Step.side (γ * C.facetΓ g hg) (C.sideMap g hg x hfx) g' hg' hfx') hbS hmk
      rcases hk' with h1' | hJ'
      · have hgg' : C.facetΓ g hg * C.facetΓ g' hg' = 1 :=
          Subtype.ext (inv_mul_inv_eq_one_aux h1')
        rwa [mul_assoc, hgg', mul_one] at h1
      · have hgg' : C.facetΓ g hg * C.facetΓ g' hg' = C.JΓ :=
          Subtype.ext (inv_mul_inv_eq_J_aux C.J_inv hJ')
        rw [mul_assoc, hgg'] at h1
        have h2 := hS_J h1; rwa [mul_assoc, C.JΓ_mul_JΓ, mul_one] at h2
  have hcell_sub_S : ∀ γ ∈ C.cellSet y, γ ∈ S_cyc := by
    have hind : ∀ {a' b' : C.Gam × C.DH}, C.Eqv a' b' → C.mkY a'.1 a'.2 = y →
        (a'.1 ∈ S_cyc ↔ b'.1 ∈ S_cyc) := by
      intro a' b' hab
      induction hab with
      | rel a' b' hs =>
        intro hmk
        have hmk' : C.mkY b'.1 b'.2 = y := (C.mkY_eq_of_eqv (Relation.EqvGen.rel _ _ hs)).symm.trans hmk
        exact ⟨fun h => hS_step hs h hmk, fun h => hS_rev hs h hmk'⟩
      | refl _ => intro _; exact Iff.rfl
      | symm a' b' hab ih =>
        intro hmk
        have hmk' : C.mkY a'.1 a'.2 = y := (C.mkY_eq_of_eqv hab).trans hmk
        exact (ih hmk').symm
      | trans a' b' c' hab hbc ih1 ih2 =>
        intro hmk
        have hmk' : C.mkY b'.1 b'.2 = y := (C.mkY_eq_of_eqv hab).symm.trans hmk
        exact (ih1 hmk).trans (ih2 hmk')
    intro γ hγ
    have heqv := Quotient.exact ((C.mkY_cellPt hγ₀).trans (C.mkY_cellPt hγ).symm)
    exact (hind heqv (C.mkY_cellPt hγ₀)).mp ⟨0, hN_pos, Or.inl rfl⟩
  -- Now construct the exact 2D trigonometric wedge tiling of `S(W y)`!
  let δ := C.starRadius y / 2
  have hδ_pos : 0 < δ := half_pos (C.starRadius_pos y)
  have hδ_lt : δ < C.starRadius y := half_lt_self (C.starRadius_pos y)
  apply C.isLocalHomeomorphAt_of_linkProj_bij y hδ_pos hδ_lt
  -- Unit entry normal `uN m` (for `b (idx m)`) and unit exit normal `vN m` (for `a (idx m)`) in `W y`
  let rawU : ℕ → C.W y := fun m =>
    ⟨C.activeNormal y (γSeq m) (hγSeq_mem m) (b (idx m)) (hγSeq_fb m),
      C.activeNormal_mem_W y (γSeq m) (hγSeq_mem m) (b (idx m)) (hgen_t (idx m)).2.1 (hγSeq_fb m)⟩
  let rawV : ℕ → C.W y := fun m =>
    ⟨C.activeNormal y (γSeq m) (hγSeq_mem m) (a (idx m)) (hγSeq_fa m),
      C.activeNormal_mem_W y (γSeq m) (hγSeq_mem m) (a (idx m)) (hgen_t (idx m)).1 (hγSeq_fa m)⟩
  have hrawU_ne : ∀ m, rawU m ≠ 0 := fun m h0 =>
    C.activeNormal_ne_zero y (γSeq m) (hγSeq_mem m) (b (idx m)) (hgen_t (idx m)).2.1 (hγSeq_fb m)
      (congrArg Subtype.val h0)
  have hrawV_ne : ∀ m, rawV m ≠ 0 := fun m h0 =>
    C.activeNormal_ne_zero y (γSeq m) (hγSeq_mem m) (a (idx m)) (hgen_t (idx m)).1 (hγSeq_fa m)
      (congrArg Subtype.val h0)
  let uN : ℕ → C.W y := fun m => (unitW (rawU m) (hrawU_ne m)).1
  let vN : ℕ → C.W y := fun m => (unitW (rawV m) (hrawV_ne m)).1
  have huN_norm : ∀ m, ‖uN m‖ = 1 := fun m => norm_eq_of_mem_sphere _
  have hvN_norm : ∀ m, ‖vN m‖ = 1 := fun m => norm_eq_of_mem_sphere _
  -- Key gluing identity: `uN (m + 1) = -vN m`!
  have hraw_glue : ∀ m, rawU (m + 1) = -rawV m := by
    intro m
    apply Subtype.ext; apply OrthVec.ext
    simp only [rawU, rawV, Submodule.coe_neg, OrthVec.neg_val, activeNormal_val]
    -- Show `applyReal (s (idx m)) (r_{a (idx m)}) = -r_{b (idx (m + 1))}`!
    have hnext_eq : idx (m + 1) = ⟨((idx m).val + 1) % L, Nat.mod_lt _ hL⟩ := by
      ext; dsimp only [idx]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [Nat.add_mod]
    have hrel := (hstep_t (idx m)).1
    rw [← hnext_eq] at hrel
    have hs_p : applyReal (sΓ (idx m)).1 C.pR = applyReal (b (idx (m + 1))) C.pR := by
      rcases hrel with h1 | hJ
      · have hs : (sΓ (idx m)).1 = b (idx (m + 1)) := by
          have := congrArg (b (idx (m + 1)) * ·) h1; simpa [mul_assoc] using this
        rw [hs]
      · have hs : (sΓ (idx m)).1 = b (idx (m + 1)) * C.J_g := by
          have := congrArg (b (idx (m + 1)) * ·) hJ; simpa [mul_assoc] using this
        rw [hs, applyReal_mul, C.JpR]
    have hs_ap : applyReal (sΓ (idx m)).1 (applyReal (a (idx m)) C.pR) = C.pR := by
      change applyReal (k (idx m) * (a (idx m))⁻¹) (applyReal (a (idx m)) C.pR) = C.pR
      rw [← applyReal_mul, mul_assoc, inv_mul_cancel, mul_one]
      rcases hk_t (idx m) with h1 | hJ
      · rw [h1, applyReal_one]
      · rw [hJ, C.JpR]
    have hs_norm : applyReal (sΓ (idx m)).1 (bisectorNormal (a (idx m)) C.p) =
        -bisectorNormal (b (idx (m + 1))) C.p := by
      rw [bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, hs_ap, hs_p]; abel
    have hγ_eq : (γSeq m).1 = (γSeq (m + 1)).1 * (sΓ (idx m)).1 := by
      rw [hγSeq_succ, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [hγ_eq, applyReal_mul, hs_norm, applyReal_neg, neg_neg]
  have huN_succ : ∀ m, uN (m + 1) = -vN m := fun m => by
    dsimp only [uN, vN, unitW]
    rw [hraw_glue m, norm_neg, smul_neg]
  -- Dihedral angle `θ m = dihedralAngle r_{a (idx m)} r_{b (idx m)} ∈ (0, π)`
  let θ : ℕ → ℝ := fun m => dihedralAngle (bisectorNormal (a (idx m)) C.p) (bisectorNormal (b (idx m)) C.p)
  have hinner_uv : ∀ m, inner ℝ (vN m) (uN m) = -Real.cos (θ m) := by
    intro m
    have hpd := (hgen_t (idx m)).2.2.2
    set r₁ := bisectorNormal (a (idx m)) C.p
    set r₂ := bisectorNormal (b (idx m)) C.p
    have hn1 : ‖rawV m‖ = Real.sqrt (B_R r₁ r₁) := by
      have hsq : ‖(rawV m).1‖ ^ 2 = B_R r₁ r₁ := by
        rw [OrthVec.norm_sq_eq]; exact B_R_applyReal _ _ _
      rw [show ‖rawV m‖ = ‖(rawV m).1‖ from rfl, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : ‖rawU m‖ = Real.sqrt (B_R r₂ r₂) := by
      have hsq : ‖(rawU m).1‖ ^ 2 = B_R r₂ r₂ := by
        rw [OrthVec.norm_sq_eq]; exact B_R_applyReal _ _ _
      rw [show ‖rawU m‖ = ‖(rawU m).1‖ from rfl, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hin_raw : inner ℝ (rawV m) (rawU m) = B_R r₁ r₂ := by
      change B_R (applyReal (γSeq m).1 r₁) (applyReal (γSeq m).1 r₂) = B_R r₁ r₂
      exact B_R_applyReal _ _ _
    have hratio : inner ℝ (vN m) (uN m) = B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂) := by
      dsimp only [vN, uN, unitW]
      rw [real_inner_smul_left, real_inner_smul_right, hin_raw, hn1, hn2, Real.sqrt_mul hpd.1.le]
      ring
    have hlt1 : |B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂)| < 1 := by
      have h11 : 0 < B_R r₁ r₁ := hpd.1
      have h22 : 0 < B_R r₂ r₂ := C.bisectorNormal_norm_pos (hgen_t (idx m)).2.1
      have hsq_pos : 0 < Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂) := Real.sqrt_pos.mpr (mul_pos h11 h22)
      rw [abs_div, abs_of_pos hsq_pos, div_lt_one hsq_pos]
      have hsq : |B_R r₁ r₂| ^ 2 < Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (mul_pos h11 h22).le]; linarith [hpd.2]
      nlinarith [abs_nonneg (B_R r₁ r₂), hsq_pos]
    have hmem_Icc : B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂) ∈ Set.Icc (-1 : ℝ) 1 := by
      have := abs_lt.mp hlt1; exact ⟨this.1.le, this.2.le⟩
    dsimp only [θ, dihedralAngle]
    rw [hratio, Real.cos_pi_sub, Real.cos_arccos hmem_Icc.1 hmem_Icc.2, neg_neg]
  have hθ_range : ∀ m, 0 < θ m ∧ θ m < Real.pi := by
    intro m
    have hpd := (hgen_t (idx m)).2.2.2
    set r₁ := bisectorNormal (a (idx m)) C.p
    set r₂ := bisectorNormal (b (idx m)) C.p
    have h11 : 0 < B_R r₁ r₁ := hpd.1
    have h22 : 0 < B_R r₂ r₂ := C.bisectorNormal_norm_pos (hgen_t (idx m)).2.1
    have hsq_pos : 0 < Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂) := Real.sqrt_pos.mpr (mul_pos h11 h22)
    have hlt1 : |B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂)| < 1 := by
      rw [abs_div, abs_of_pos hsq_pos, div_lt_one hsq_pos]
      have hsq : |B_R r₁ r₂| ^ 2 < Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (mul_pos h11 h22).le]; linarith [hpd.2]
      nlinarith [abs_nonneg (B_R r₁ r₂), hsq_pos]
    have hbounds := abs_lt.mp hlt1
    have ha_pos : 0 < Real.arccos (B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂)) :=
      Real.arccos_pos.mpr hbounds.2
    have ha_lt : Real.arccos (B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂)) < Real.pi :=
      Real.arccos_lt_pi.mpr hbounds.1
    dsimp only [θ, dihedralAngle]; exact ⟨by linarith, by linarith⟩
  -- Cumulative angle sequence `A m = ∑_{i < m} θ i`, with `A N = 2π`!
  let A : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, θ i
  have hA_zero : A 0 = 0 := by simp [A]
  have hA_succ : ∀ m, A (m + 1) = A m + θ m := fun m => Finset.sum_range_succ θ m
  have hA_strictMono : StrictMono A := strictMono_nat_of_lt_succ fun m => by
    rw [hA_succ]; linarith [(hθ_range m).1]
  have hA_N : A N = 2 * Real.pi := by
    have hstep_L : ∀ r : ℕ, A (r * L) = (r : ℝ) * ∑ t : Fin L, dihedralAngle (bisectorNormal (a t) C.p) (bisectorNormal (b t) C.p) := by
      intro r
      induction r with
      | zero => simp [A]
      | succ r ih =>
        rw [Nat.succ_mul]
        dsimp only [A]
        rw [Finset.sum_range_add, show ∑ i ∈ Finset.range (r * L), θ i = A (r * L) from rfl, ih]
        have hblock : ∑ k ∈ Finset.range L, θ (r * L + k) =
            ∑ t : Fin L, dihedralAngle (bisectorNormal (a t) C.p) (bisectorNormal (b t) C.p) := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => θ (r * L + k)) L]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [θ, idx]
          have hmod : (r * L + t.val) % L = t.val := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt]
          have hfin : (⟨(r * L + t.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = t := Fin.ext hmod
          rw [hfin]
        rw [hblock, Nat.cast_succ]; ring
    dsimp only [N]; rw [hstep_L d, hangle_sum]
  -- Construct orthonormal basis `(b₀, b₁)` of 2D `C.W y` aligned with cell `m = 0`:
  let b₁ : C.W y := -uN 0
  have hb₁_norm : ‖b₁‖ = 1 := by simp [b₁, huN_norm 0]
  have hsin0_pos : 0 < Real.sin (θ 0) := Real.sin_pos_of_pos_of_lt_pi (hθ_range 0).1 (hθ_range 0).2
  let w₀ : C.W y := -vN 0 - inner ℝ (-vN 0) b₁ • b₁
  have hw₀_orth : inner ℝ w₀ b₁ = 0 := by
    dsimp only [w₀]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb₁_norm, one_pow, mul_one, sub_self]
  have hw₀_norm : ‖w₀‖ = Real.sin (θ 0) := by
    have hsq : ‖w₀‖ ^ 2 = Real.sin (θ 0) ^ 2 := by
      dsimp only [w₀]
      have hin : inner ℝ (-vN 0) b₁ = -Real.cos (θ 0) := by
        dsimp only [b₁]; rw [inner_neg_left, inner_neg_right, neg_neg, hinner_uv 0]
      rw [hin, norm_sub_sq_real, norm_neg, hvN_norm 0, norm_smul, Real.norm_eq_abs, hb₁_norm, mul_one,
        real_inner_smul_right, hin]
      have hsc := Real.sin_sq_add_cos_sq (θ 0)
      nlinarith [sq_abs (-Real.cos (θ 0))]
    nlinarith [norm_nonneg w₀, hsin0_pos]
  let b₀ : C.W y := (Real.sin (θ 0))⁻¹ • w₀
  have hb₀_norm : ‖b₀‖ = 1 := by
    dsimp only [b₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin0_pos.le), hw₀_norm, inv_mul_cancel₀ hsin0_pos.ne']
  have hb₀b₁ : inner ℝ b₀ b₁ = 0 := by
    dsimp only [b₀]; rw [real_inner_smul_left, hw₀_orth, mul_zero]
  -- Basis decomposition in 2D `C.W y`
  have hbasis_decomp : ∀ w : C.W y, w = inner ℝ w b₀ • b₀ + inner ℝ w b₁ • b₁ := by
    have hli : LinearIndependent ℝ ![b₀, b₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 = 0 := by
        have := congrArg (fun z => inner ℝ z b₀) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hb₀_norm, one_pow, mul_one,
          real_inner_comm b₀ b₁, hb₀b₁, mul_zero, add_zero, inner_zero_left] at this
        exact this
      have h1 : c 1 = 0 := by
        have := congrArg (fun z => inner ℝ z b₁) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hb₁_norm, one_pow, mul_one,
          hb₀b₁, mul_zero, zero_add, inner_zero_left] at this
        exact this
      intro i; fin_cases i <;> assumption
    have hspan_top : Submodule.span ℝ (Set.range ![b₀, b₁]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin]; exact h2.symm
    intro w
    have hw_mem : w ∈ Submodule.span ℝ ({b₀, b₁} : Set (C.W y)) := by
      have hrange : Set.range ![b₀, b₁] = {b₀, b₁} := by
        ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      rw [← hrange, hspan_top]; exact Submodule.mem_top
    rw [Submodule.mem_span_pair] at hw_mem
    obtain ⟨α, β, rfl⟩ := hw_mem
    have hα : inner ℝ (α • b₀ + β • b₁) b₀ = α := by
      rw [inner_add_left, real_inner_smul_left b₀ b₀ α, real_inner_smul_left b₁ b₀ β,
        real_inner_self_eq_norm_sq b₀, hb₀_norm, real_inner_comm b₀ b₁, hb₀b₁]; ring
    have hβ : inner ℝ (α • b₀ + β • b₁) b₁ = β := by
      rw [inner_add_left, real_inner_smul_left b₀ b₁ α, real_inner_smul_left b₁ b₁ β,
        real_inner_self_eq_norm_sq b₁, hb₁_norm, hb₀b₁]; ring
    rw [hα, hβ]
  -- Helper: inner product of two vectors written in basis `(b₀, b₁)`
  have hinner_basis : ∀ x₁ y₁ x₂ y₂ : ℝ,
      inner ℝ (x₁ • b₀ + y₁ • b₁) (x₂ • b₀ + y₂ • b₁) = x₁ * x₂ + y₁ * y₂ := fun x₁ y₁ x₂ y₂ => by
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left b₀ (x₂ • b₀) x₁, real_inner_smul_right b₀ b₀ x₂,
      real_inner_smul_left b₀ (y₂ • b₁) x₁, real_inner_smul_right b₀ b₁ y₂,
      real_inner_smul_left b₁ (x₂ • b₀) y₁, real_inner_smul_right b₁ b₀ x₂,
      real_inner_smul_left b₁ (y₂ • b₁) y₁, real_inner_smul_right b₁ b₁ y₂,
      real_inner_self_eq_norm_sq b₀, real_inner_self_eq_norm_sq b₁,
      hb₀_norm, hb₁_norm, hb₀b₁, real_inner_comm b₀ b₁, hb₀b₁]
    ring
  -- Induction on `m`: exact counterclockwise formulas for `uN m` and `vN m`!
  have huv_trig : ∀ m : ℕ,
      uN m = Real.sin (A m) • b₀ - Real.cos (A m) • b₁ ∧
      vN m = -Real.sin (A (m + 1)) • b₀ + Real.cos (A (m + 1)) • b₁ := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp only [hA_zero, Real.sin_zero, Real.cos_zero, zero_smul, one_smul, zero_sub, b₁, neg_neg]
      · rw [hA_succ, hA_zero, zero_add]
        have hin : inner ℝ (-vN 0) b₁ = -Real.cos (θ 0) := by
          dsimp only [b₁]; rw [inner_neg_left, inner_neg_right, neg_neg, hinner_uv 0]
        have h1 : Real.sin (θ 0) • b₀ = w₀ := by
          dsimp only [b₀]; rw [smul_smul, mul_inv_cancel₀ hsin0_pos.ne', one_smul]
        have h2 : -vN 0 = Real.sin (θ 0) • b₀ + (-Real.cos (θ 0)) • b₁ := by
          rw [h1]; dsimp only [w₀]; rw [hin]; abel
        have h3 := congrArg Neg.neg h2
        rw [neg_neg, neg_add, ← neg_smul, ← neg_smul, neg_neg] at h3
        exact h3
    | succ m ih =>
      have hu_next : uN (m + 1) = Real.sin (A (m + 1)) • b₀ - Real.cos (A (m + 1)) • b₁ := by
        rw [huN_succ m, ih.2, neg_add, ← neg_smul, neg_neg, ← sub_eq_add_neg]
      refine ⟨hu_next, ?_⟩
      -- Decompose `vN (m + 1) = x • b₀ + y • b₁` and use `e_m = cos A_{m+1} b₀ + sin A_{m+1} b₁`!
      set α := A (m + 1)
      set x := inner ℝ (vN (m + 1)) b₀
      set y' := inner ℝ (vN (m + 1)) b₁
      have hv_eq : vN (m + 1) = x • b₀ + y' • b₁ := hbasis_decomp (vN (m + 1))
      have hxy_norm : x ^ 2 + y' ^ 2 = 1 := by
        have h1 : inner ℝ (vN (m + 1)) (vN (m + 1)) = 1 := by
          rw [real_inner_self_eq_norm_sq, hvN_norm (m + 1), one_pow]
        rw [hv_eq, hinner_basis] at h1; nlinarith
      have hxy_u : x * Real.sin α - y' * Real.cos α = -Real.cos (θ (m + 1)) := by
        have h1 := hinner_uv (m + 1)
        rw [hv_eq, hu_next, show Real.sin α • b₀ - Real.cos α • b₁ = Real.sin α • b₀ + (-Real.cos α) • b₁ by
          rw [sub_eq_add_neg, neg_smul], hinner_basis] at h1
        linarith
      -- Show `⟪e_m, vN (m + 1)⟫ ≤ 0` using `sideMap` from cell `m` to cell `m + 1`!
      let eVec : C.W y := Real.cos α • b₀ + Real.sin α • b₁
      have heVec_norm : ‖eVec‖ = 1 := by
        have hsq : ‖eVec‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, hinner_basis]
          have := Real.sin_sq_add_cos_sq α; linarith
        nlinarith [norm_nonneg eVec]
      have heVec_cone_m : eVec.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m) := by
        intro g hg hfx
        by_cases hga : g = a (idx m)
        · subst hga
          have heq_v : C.activeNormal y (γSeq m) (hγSeq_mem m) (a (idx m)) hfx =
              ‖rawV m‖ • (vN m).1 := by
            dsimp only [vN, unitW]; rw [Submodule.coe_smul, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne m)), one_smul]
          rw [heq_v, inner_smul_right]
          have h0 : inner ℝ eVec (vN m) = 0 := by
            rw [ih.2]; dsimp only [eVec]
            rw [hinner_basis]; ring
          change ‖rawV m‖ * inner ℝ eVec (vN m) ≤ 0
          rw [h0, mul_zero]
        · have hgb : g = b (idx m) := by
            by_contra hnb; exact absurd hfx (ne_of_lt (hγSeq_uniq m g hg hga hnb))
          subst hgb
          have heq_u : C.activeNormal y (γSeq m) (hγSeq_mem m) (b (idx m)) hfx =
              ‖rawU m‖ • (uN m).1 := by
            dsimp only [uN, unitW]; rw [Submodule.coe_smul, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawU_ne m)), one_smul]
          rw [heq_u, inner_smul_right]
          have hlt0 : inner ℝ eVec (uN m) = -Real.sin (θ m) := by
            rw [ih.1]; dsimp only [eVec]
            rw [show Real.sin (A m) • b₀ - Real.cos (A m) • b₁ =
              Real.sin (A m) • b₀ + (-Real.cos (A m)) • b₁ by rw [sub_eq_add_neg, neg_smul], hinner_basis]
            have hsub := Real.sin_sub (A m) α
            have hαm : A m - α = -(θ m) := by dsimp only [α]; rw [hA_succ]; ring
            rw [hαm, Real.sin_neg] at hsub
            linarith
          change ‖rawU m‖ * inner ℝ eVec (uN m) ≤ 0
          rw [hlt0]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi (hθ_range m).1 (hθ_range m).2).le)
      -- Push `δ • eVec` across facet `a (idx m)` via `sideMap` + `kΓ` into `cellCone y (γSeq (m + 1))`!
      have hde_le : ‖δ • eVec.1‖ ≤ C.starRadius y := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, show ‖eVec.1‖ = ‖eVec‖ from rfl, heVec_norm, mul_one]
        exact hδ_lt.le
      have hde_cm : δ • eVec.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m) := fun g hg hfx => by
        rw [inner_smul_left]; simp only [conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (heVec_cone_m g hg hfx)
      have hwall_a : B_R (C.cellLiftDH (hγSeq_mem m) hde_le hde_cm).1.val (bisectorNormal (a (idx m)) C.p) = 0 := by
        refine (C.cellLiftDH_wall_iff (hγSeq_mem m) hde_le hde_cm (hgen_t (idx m)).1).mpr ⟨hγSeq_fa m, ?_⟩
        rw [inner_smul_left]; simp only [conj_trivial]
        have heq_v : C.activeNormal y (γSeq m) (hγSeq_mem m) (a (idx m)) (hγSeq_fa m) = ‖rawV m‖ • (vN m).1 := by
          dsimp only [vN, unitW]; rw [Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne m)), one_smul]
        rw [heq_v, inner_smul_right]
        have h0 : inner ℝ eVec (vN m) = 0 := by rw [ih.2]; dsimp only [eVec]; rw [hinner_basis]; ring
        change δ * (‖rawV m‖ * inner ℝ eVec (vN m)) = 0
        rw [h0, mul_zero, mul_zero]
      -- `sideMap (a (idx m))` followed by `k (idx m)` lies in `D_H`!
      have hnext_DH : ∀ h ∈ C.G_ret,
          B_R (C.actΓ (γSeq (m + 1))⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • eVec.1)
            (lt_of_le_of_lt hde_le (C.starRadius_lt_sqrt_mu y)))).val (bisectorNormal h C.p) ≤ 0 := by
        classical
        let x1 : C.DH := C.sideMap (a (idx m)) (hgen_t (idx m)).1 (C.cellLiftDH (hγSeq_mem m) hde_le hde_cm) hwall_a
        let x2 : C.DH := if k (idx m) = 1 then x1 else C.J_DH x1
        have hx2_eq : x2.1 = C.actΓ (γSeq (m + 1))⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • eVec.1)
            (lt_of_le_of_lt hde_le (C.starRadius_lt_sqrt_mu y))) := by
          dsimp only [x2, x1]
          split_ifs with hk1
          · have hk1' : kΓ (idx m) = 1 := Subtype.ext hk1
            change C.actΓ (aΓ (idx m))⁻¹ (C.actΓ (γSeq m)⁻¹ _) = C.actΓ (γSeq (m + 1))⁻¹ _
            rw [← C.actΓ_mul, hγSeq_succ, mul_inv_rev, inv_inv, show sΓ (idx m) = (aΓ (idx m))⁻¹ by
              dsimp only [sΓ]; rw [hk1', one_mul]]
          · have hkJ : k (idx m) = C.J_g := (hk_t (idx m)).resolve_left hk1
            have hkJ' : kΓ (idx m) = C.JΓ := Subtype.ext hkJ
            change C.actΓ C.JΓ (C.actΓ (aΓ (idx m))⁻¹ (C.actΓ (γSeq m)⁻¹ _)) = C.actΓ (γSeq (m + 1))⁻¹ _
            rw [← C.actΓ_mul, ← C.actΓ_mul, hγSeq_succ, mul_inv_rev, inv_inv]
            dsimp only [sΓ]; rw [hkJ', mul_assoc]
        intro h hh; rw [← hx2_eq]; exact x2.2 h hh
      have hde_next : δ • eVec.1 ∈ C.cellCone y (γSeq (m + 1)) (hγSeq_mem (m + 1)) :=
        (C.mem_cellCone_iff_DH (hγSeq_mem (m + 1)) hde_le).mpr hnext_DH
      have he_vnext : x * Real.cos α + y' * Real.sin α ≤ 0 := by
        have h1 := hde_next (a (idx (m + 1))) (hgen_t (idx (m + 1))).1 (hγSeq_fa (m + 1))
        rw [inner_smul_left] at h1; simp only [conj_trivial] at h1
        have h2 := nonpos_of_mul_nonpos_right h1 hδ_pos
        have heq_v : C.activeNormal y (γSeq (m + 1)) (hγSeq_mem (m + 1)) (a (idx (m + 1))) (hγSeq_fa (m + 1)) =
            ‖rawV (m + 1)‖ • (vN (m + 1)).1 := by
          dsimp only [vN, unitW]; rw [Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne (m + 1))), one_smul]
        rw [heq_v, inner_smul_right] at h2
        have h3 := nonpos_of_mul_nonpos_right h2 (norm_pos_iff.mpr (hrawV_ne (m + 1)))
        change inner ℝ eVec (vN (m + 1)) ≤ 0 at h3
        rw [hv_eq] at h3; dsimp only [eVec] at h3; rw [hinner_basis] at h3
        linarith
      -- Solve `(x, y')` uniquely from `x sin α - y' cos α = -cos θ_{m+1}`, `x² + y'² = 1`, `x cos α + y' sin α ≤ 0`!
      set t := x * Real.cos α + y' * Real.sin α
      have ht_sq : t ^ 2 = Real.sin (θ (m + 1)) ^ 2 := by
        have h1 : t ^ 2 + (x * Real.sin α - y' * Real.cos α) ^ 2 = (x ^ 2 + y' ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by
          dsimp only [t]; ring
        rw [hxy_u, hxy_norm, one_mul, Real.cos_sq_add_sin_sq] at h1
        have h2 := Real.sin_sq_add_cos_sq (θ (m + 1))
        linarith
      have hsin_pos : 0 < Real.sin (θ (m + 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (hθ_range (m + 1)).1 (hθ_range (m + 1)).2
      have ht_eq : t = -Real.sin (θ (m + 1)) := by nlinarith
      have hx_eq : x = -Real.sin (A (m + 2)) := by
        rw [hA_succ (m + 1), Real.sin_add]
        have h1 : x * (Real.cos α ^ 2 + Real.sin α ^ 2) =
            t * Real.cos α + (x * Real.sin α - y' * Real.cos α) * Real.sin α := by dsimp only [t]; ring
        rw [Real.cos_sq_add_sin_sq, mul_one, ht_eq, hxy_u] at h1
        change x = -(Real.sin α * Real.cos (θ (m + 1)) + Real.cos α * Real.sin (θ (m + 1)))
        linarith
      have hy_eq : y' = Real.cos (A (m + 2)) := by
        rw [hA_succ (m + 1), Real.cos_add]
        have h1 : y' * (Real.cos α ^ 2 + Real.sin α ^ 2) =
            t * Real.sin α - (x * Real.sin α - y' * Real.cos α) * Real.cos α := by dsimp only [t]; ring
        rw [Real.cos_sq_add_sin_sq, mul_one, ht_eq, hxy_u] at h1
        change y' = Real.cos α * Real.cos (θ (m + 1)) - Real.sin α * Real.sin (θ (m + 1))
        linarith
      rw [hv_eq, hx_eq, hy_eq]
  -- Exact wedge membership characterization for `w = cos α • b₀ + sin α • b₁` (`α ∈ [0, 2π)`)!
  have hcone_trig : ∀ (m : ℕ) (hm : m < N) (α : ℝ), 0 ≤ α → α < 2 * Real.pi →
      ((Real.cos α • b₀ + Real.sin α • b₁ : C.W y).1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m) ↔
        ((A m ≤ α ∧ α ≤ A (m + 1)) ∨ (m + 1 = N ∧ α = 0))) := by
    intro m hm α hα0 hα2pi
    set w : C.W y := Real.cos α • b₀ + Real.sin α • b₁
    have hAm0 : 0 ≤ A m := by rw [← hA_zero]; exact hA_strictMono.monotone (Nat.zero_le m)
    have hAB : A m < A (m + 1) := hA_strictMono (Nat.lt_succ_self m)
    have hB2pi : A (m + 1) ≤ 2 * Real.pi := by
      rw [← hA_N]; exact hA_strictMono.monotone (Nat.succ_le_of_lt hm)
    have hθ_lt : A (m + 1) - A m < Real.pi := by rw [hA_succ]; linarith [(hθ_range m).2]
    have hiff_sin : w.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m) ↔
        Real.sin (A m - α) ≤ 0 ∧ Real.sin (α - A (m + 1)) ≤ 0 := by
      have hu_in : inner ℝ w (uN m) = Real.sin (A m - α) := by
        rw [(huv_trig m).1]
        dsimp only [w]
        rw [show Real.sin (A m) • b₀ - Real.cos (A m) • b₁ =
          Real.sin (A m) • b₀ + (-Real.cos (A m)) • b₁ by rw [sub_eq_add_neg, neg_smul],
          hinner_basis, Real.sin_sub]
        ring
      have hv_in : inner ℝ w (vN m) = Real.sin (α - A (m + 1)) := by
        rw [(huv_trig m).2]
        dsimp only [w]
        rw [hinner_basis, Real.sin_sub]
        ring
      constructor
      · intro hw
        have h1 := hw (b (idx m)) (hgen_t (idx m)).2.1 (hγSeq_fb m)
        have h2 := hw (a (idx m)) (hgen_t (idx m)).1 (hγSeq_fa m)
        have heq_u : C.activeNormal y (γSeq m) (hγSeq_mem m) (b (idx m)) (hγSeq_fb m) = ‖rawU m‖ • (uN m).1 := by
          dsimp only [uN, unitW]; rw [Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawU_ne m)), one_smul]
        have heq_v : C.activeNormal y (γSeq m) (hγSeq_mem m) (a (idx m)) (hγSeq_fa m) = ‖rawV m‖ • (vN m).1 := by
          dsimp only [vN, unitW]; rw [Submodule.coe_smul, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne m)), one_smul]
        rw [heq_u, inner_smul_right] at h1
        rw [heq_v, inner_smul_right] at h2
        have h1' := nonpos_of_mul_nonpos_right h1 (norm_pos_iff.mpr (hrawU_ne m))
        have h2' := nonpos_of_mul_nonpos_right h2 (norm_pos_iff.mpr (hrawV_ne m))
        exact ⟨by rwa [← hu_in], by rwa [← hv_in]⟩
      · rintro ⟨hs1, hs2⟩ g hg hfx
        by_cases hga : g = a (idx m)
        · subst hga
          have heq_v : C.activeNormal y (γSeq m) (hγSeq_mem m) (a (idx m)) hfx = ‖rawV m‖ • (vN m).1 := by
            dsimp only [vN, unitW]; rw [Submodule.coe_smul, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne m)), one_smul]
          rw [heq_v, inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by change inner ℝ w (vN m) ≤ 0; rwa [hv_in])
        · have hgb : g = b (idx m) := by
            by_contra hnb; exact absurd hfx (ne_of_lt (hγSeq_uniq m g hg hga hnb))
          subst hgb
          have heq_u : C.activeNormal y (γSeq m) (hγSeq_mem m) (b (idx m)) hfx = ‖rawU m‖ • (uN m).1 := by
            dsimp only [uN, unitW]; rw [Submodule.coe_smul, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawU_ne m)), one_smul]
          rw [heq_u, inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by change inner ℝ w (uN m) ≤ 0; rwa [hu_in])
    rw [hiff_sin, sin_wedge_iff hAm0 hAB hB2pi hθ_lt hα0 hα2pi]
    have hAN_iff : A (m + 1) = 2 * Real.pi ↔ m + 1 = N := by
      rw [← hA_N]; exact hA_strictMono.injective.eq_iff
    rw [hAN_iff]
  -- Every `u : Metric.sphere (0 : C.W y) 1` has polar angle `α ∈ [0, 2π)`!
  have hex_angle : ∀ u : Metric.sphere (0 : C.W y) 1,
      ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧ u.1 = Real.cos α • b₀ + Real.sin α • b₁ := by
    intro u
    set x := inner ℝ u.1 b₀
    set y' := inner ℝ u.1 b₁
    have hu_eq : u.1 = x • b₀ + y' • b₁ := hbasis_decomp u.1
    have hxy : x ^ 2 + y' ^ 2 = 1 := by
      have h1 : inner ℝ u.1 u.1 = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
      rw [hu_eq, hinner_basis] at h1; nlinarith
    have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    by_cases hy0 : 0 ≤ y'
    · refine ⟨Real.arccos x, Real.arccos_nonneg x, lt_of_le_of_lt (Real.arccos_le_pi x) (by linarith [Real.pi_pos]), ?_⟩
      rw [hu_eq, Real.cos_arccos hx_Icc.1 hx_Icc.2, Real.sin_arccos]
      have hsq : Real.sqrt (1 - x ^ 2) = y' := by
        rw [show 1 - x ^ 2 = y' ^ 2 by linarith, Real.sqrt_sq hy0]
      rw [hsq]
    · push_neg at hy0
      have hx_lt : x < 1 := by nlinarith
      have hx_gt : -1 < x := by nlinarith
      have ha_pos : 0 < Real.arccos x := Real.arccos_pos.mpr hx_lt
      have ha_lt : Real.arccos x < Real.pi := Real.arccos_lt_pi.mpr hx_gt
      refine ⟨2 * Real.pi - Real.arccos x, by linarith, by linarith, ?_⟩
      rw [hu_eq, show 2 * Real.pi - Real.arccos x = -Real.arccos x + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, Real.cos_arccos hx_Icc.1 hx_Icc.2,
        Real.sin_add_two_pi, Real.sin_neg, Real.sin_arccos]
      have hsq : Real.sqrt (1 - x ^ 2) = -y' := by
        rw [show 1 - x ^ 2 = (-y') ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      rw [hsq, neg_neg]
  -- Gluing helpers on `Link y`: `stab` (`γ * JΓ ↔ γ`) and boundary ray (`γSeq m ↔ γSeq (m + 1)`)!
  have hcone_J : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (u : Metric.sphere (0 : C.W y) 1),
      u.1.1 ∈ C.cellCone y (γ * C.JΓ) (C.cellSet_mul_JΓ hγ) → u.1.1 ∈ C.cellCone y γ hγ := by
    intro γ hγ u huJ g hg hfx
    obtain ⟨gT, hgT, _, hJg⟩ := C.exists_J_partner hg
    have hfxT : B_R (C.cellPt y (γ * C.JΓ) (C.cellSet_mul_JΓ hγ)).1.val (bisectorNormal gT C.p) = 0 := by
      change B_R (applyReal (γ * C.JΓ).1⁻¹ (C.devMap y).val) (bisectorNormal gT C.p) = 0
      rw [Subgroup.coe_mul, mul_inv_rev, show C.JΓ.1 = C.J_g from rfl, C.J_inv, applyReal_mul,
        B_R_applyReal_left, C.J_inv, ← hJg, ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]
      exact hfx
    have heq_n : C.activeNormal y (γ * C.JΓ) (C.cellSet_mul_JΓ hγ) gT hfxT =
        C.activeNormal y γ hγ g hfx := by
      apply OrthVec.ext; simp only [activeNormal_val]
      rw [Subgroup.coe_mul, applyReal_mul]
      change applyReal γ.1 (applyReal C.J_g (bisectorNormal gT C.p)) = applyReal γ.1 (bisectorNormal g C.p)
      rw [← hJg, ← applyReal_mul C.J_g C.J_g, C.J_mul_J, applyReal_one]
    rw [← heq_n]; exact huJ gT hgT hfxT
  have hglue_step : ∀ (m : ℕ) (u : Metric.sphere (0 : C.W y) 1)
      (hu1 : u.1.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m))
      (hu2 : u.1.1 ∈ C.cellCone y (γSeq (m + 1)) (hγSeq_mem (m + 1))),
      inner ℝ u.1 (vN m) = 0 →
      C.linkCellEmbed y hδ_pos hδ_lt (γSeq m) (hγSeq_mem m) u hu1 =
      C.linkCellEmbed y hδ_pos hδ_lt (γSeq (m + 1)) (hγSeq_mem (m + 1)) u hu2 := by
    intro m u hu1 hu2 hzero
    apply Subtype.ext
    have hdu_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
    have hdu1 : δ • u.1.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m) := fun g hg hfx => by
      rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hu1 g hg hfx)
    have hdu2 : δ • u.1.1 ∈ C.cellCone y (γSeq (m + 1)) (hγSeq_mem (m + 1)) := fun g hg hfx => by
      rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hu2 g hg hfx)
    have hwall : B_R (C.cellLiftDH (hγSeq_mem m) hdu_le hdu1).1.val (bisectorNormal (a (idx m)) C.p) = 0 := by
      refine (C.cellLiftDH_wall_iff (hγSeq_mem m) hdu_le hdu1 (hgen_t (idx m)).1).mpr ⟨hγSeq_fa m, ?_⟩
      rw [inner_smul_left]; simp only [conj_trivial]
      have heq_v : C.activeNormal y (γSeq m) (hγSeq_mem m) (a (idx m)) (hγSeq_fa m) = ‖rawV m‖ • (vN m).1 := by
        dsimp only [vN, unitW]; rw [Submodule.coe_smul, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hrawV_ne m)), one_smul]
      rw [heq_v, inner_smul_right]
      change δ * (‖rawV m‖ * inner ℝ u.1 (vN m)) = 0
      rw [hzero, mul_zero, mul_zero]
    have hstep := C.mkY_side (γSeq m) (C.cellLiftDH (hγSeq_mem m) hdu_le hdu1) (a (idx m)) (hgen_t (idx m)).1 hwall
    rcases hk_t (idx m) with hk1 | hkJ
    · have hγeq : γSeq m * C.facetΓ (a (idx m)) (hgen_t (idx m)).1 = γSeq (m + 1) := by
        rw [hγSeq_succ, hsΓ_inv, show kΓ (idx m) = 1 from Subtype.ext hk1, mul_one]
      refine hstep.trans ?_
      change C.mkY (γSeq m * C.facetΓ (a (idx m)) (hgen_t (idx m)).1) _ = C.mkY (γSeq (m + 1)) _
      have hpt : C.sideMap (a (idx m)) (hgen_t (idx m)).1 (C.cellLiftDH (hγSeq_mem m) hdu_le hdu1) hwall =
          C.cellLiftDH (hγSeq_mem (m + 1)) hdu_le hdu2 := by
        apply Subtype.ext
        change C.actΓ (C.facetΓ (a (idx m)) (hgen_t (idx m)).1)⁻¹ (C.actΓ (γSeq m)⁻¹ _) = C.actΓ (γSeq (m + 1))⁻¹ _
        rw [← C.actΓ_mul, ← mul_inv_rev, hγeq]
      rw [hpt, hγeq]
    · have hγeq : γSeq m * C.facetΓ (a (idx m)) (hgen_t (idx m)).1 * C.JΓ = γSeq (m + 1) := by
        rw [hγSeq_succ, hsΓ_inv, show kΓ (idx m) = C.JΓ from Subtype.ext hkJ, mul_assoc]
      have hstep2 := hstep.trans (C.mkY_stab _ _)
      refine hstep2.trans ?_
      change C.mkY (γSeq m * C.facetΓ (a (idx m)) (hgen_t (idx m)).1 * C.JΓ) _ = C.mkY (γSeq (m + 1)) _
      have hpt : C.J_DH (C.sideMap (a (idx m)) (hgen_t (idx m)).1 (C.cellLiftDH (hγSeq_mem m) hdu_le hdu1) hwall) =
          C.cellLiftDH (hγSeq_mem (m + 1)) hdu_le hdu2 := by
        apply Subtype.ext
        change C.actΓ C.JΓ (C.actΓ (C.facetΓ (a (idx m)) (hgen_t (idx m)).1)⁻¹ (C.actΓ (γSeq m)⁻¹ _)) =
          C.actΓ (γSeq (m + 1))⁻¹ _
        rw [← C.actΓ_mul, ← C.actΓ_mul, ← C.JΓ_inv, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, hγeq]
      rw [hpt, hγeq]
  constructor
  · -- Injectivity of `linkProj`:
    intro z₁ z₂ hproj
    obtain ⟨γa, hγa, hua, hz1⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt z₁
    obtain ⟨γb, hγb, hub, hz2⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt z₂
    rw [hz1, hz2]
    set u := C.linkProj y hδ_pos hδ_lt z₁
    have hub' : u.1.1 ∈ C.cellCone y γb hγb := by rw [show u = C.linkProj y hδ_pos hδ_lt z₂ from hproj]; exact hub
    have heq_u : C.linkCellEmbed y hδ_pos hδ_lt γb hγb (C.linkProj y hδ_pos hδ_lt z₂) hub =
        C.linkCellEmbed y hδ_pos hδ_lt γb hγb u hub' := by congr 1; exact hproj.symm
    rw [heq_u]
    -- Reduce both `γa, γb ∈ S_cyc` to `γSeq m₁` and `γSeq m₂` (`m₁, m₂ < N`) via `linkCellEmbed_stab`!
    have hreduce : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (hu : u.1.1 ∈ C.cellCone y γ hγ),
        ∃ (m : ℕ) (_ : m < N) (hum : u.1.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m)),
          C.linkCellEmbed y hδ_pos hδ_lt γ hγ u hu =
          C.linkCellEmbed y hδ_pos hδ_lt (γSeq m) (hγSeq_mem m) u hum := by
      intro γ hγ hu
      rcases hcell_sub_S γ hγ with ⟨m, hm, rfl | rfl⟩
      · exact ⟨m, hm, hu, rfl⟩
      · have hum := hcone_J (γSeq m) (hγSeq_mem m) u hu
        exact ⟨m, hm, hum, (C.linkCellEmbed_stab y hδ_pos hδ_lt (γSeq m) (hγSeq_mem m) u hum hu).symm⟩
    obtain ⟨m₁, hm₁, hu₁, heq₁⟩ := hreduce γa hγa hua
    obtain ⟨m₂, hm₂, hu₂, heq₂⟩ := hreduce γb hγb hub'
    rw [heq₁, heq₂]
    obtain ⟨α, hα0, hα2pi, hu_trig⟩ := hex_angle u
    have hmem₁ := (hcone_trig m₁ hm₁ α hα0 hα2pi).mp (by rwa [← hu_trig])
    have hmem₂ := (hcone_trig m₂ hm₂ α hα0 hα2pi).mp (by rwa [← hu_trig])
    -- Symmetric helper when `m₁ < m₂`:
    have hlt_eq : ∀ {i j : ℕ} (hi : i < N) (hj : j < N), i < j →
        (hui : u.1.1 ∈ C.cellCone y (γSeq i) (hγSeq_mem i)) →
        (huj : u.1.1 ∈ C.cellCone y (γSeq j) (hγSeq_mem j)) →
        ((A i ≤ α ∧ α ≤ A (i + 1)) ∨ (i + 1 = N ∧ α = 0)) →
        ((A j ≤ α ∧ α ≤ A (j + 1)) ∨ (j + 1 = N ∧ α = 0)) →
        C.linkCellEmbed y hδ_pos hδ_lt (γSeq i) (hγSeq_mem i) u hui =
        C.linkCellEmbed y hδ_pos hδ_lt (γSeq j) (hγSeq_mem j) u huj := by
      intro i j hi hj hij hui huj hmi hmj
      rcases hmi with ⟨hi1, hi2⟩ | ⟨hiN, _⟩
      · rcases hmj with ⟨hj1, _⟩ | ⟨hjN, rfl⟩
        · -- `A j ≤ α ≤ A (i + 1)` with `i < j` ⇒ `j = i + 1` and `α = A (i + 1)`!
          have hji : j ≤ i + 1 := by
            by_contra hgt; push_neg at hgt
            have := hA_strictMono hgt; linarith
          have hjeq : j = i + 1 := by omega
          subst hjeq
          have hαeq : α = A (i + 1) := le_antisymm hi2 hj1
          refine hglue_step i u hui huj ?_
          rw [hu_trig, (huv_trig i).2, hinner_basis, hαeq]; ring
        · -- `j + 1 = N` and `α = 0` ⇒ `A i ≤ 0` ⇒ `i = 0`!
          have hi0 : i = 0 := by
            by_contra hne
            have := hA_strictMono (Nat.pos_of_ne_zero hne); rw [hA_zero] at this; linarith
          subst hi0
          -- Glue `γSeq j` to `γSeq (j + 1) = γSeq N = γSeq 0`!
          have hγeq0 : γSeq (j + 1) = γSeq 0 := by rw [hjN, hγSeq_period, hγSeq_zero]
          have huN_cone : u.1.1 ∈ C.cellCone y (γSeq (j + 1)) (hγSeq_mem (j + 1)) := by
            intro g hg hfx
            have hpt0 : C.cellPt y (γSeq (j + 1)) (hγSeq_mem (j + 1)) = C.cellPt y (γSeq 0) (hγSeq_mem 0) := by
              apply Subtype.ext; apply Subtype.ext
              change applyReal (γSeq (j + 1)).1⁻¹ (C.devMap y).val = applyReal (γSeq 0).1⁻¹ (C.devMap y).val
              rw [hγeq0]
            have hfx0 : B_R (C.cellPt y (γSeq 0) (hγSeq_mem 0)).1.val (bisectorNormal g C.p) = 0 := by
              rwa [← hpt0]
            have hn_eq : C.activeNormal y (γSeq (j + 1)) (hγSeq_mem (j + 1)) g hfx =
                C.activeNormal y (γSeq 0) (hγSeq_mem 0) g hfx0 := by
              apply OrthVec.ext; simp only [activeNormal_val]; rw [hγeq0]
            rw [hn_eq]; exact hui g hg hfx0
          have hg := hglue_step j u huj huN_cone (by
            rw [hu_trig, (huv_trig j).2, hinner_basis, hjN, hA_N]
            simp [Real.sin_two_pi, Real.cos_two_pi])
          have hcast : C.linkCellEmbed y hδ_pos hδ_lt (γSeq (j + 1)) (hγSeq_mem (j + 1)) u huN_cone =
              C.linkCellEmbed y hδ_pos hδ_lt (γSeq 0) (hγSeq_mem 0) u hui := by
            apply Subtype.ext
            refine congrArg₂ C.mkY hγeq0 ?_
            apply Subtype.ext
            change C.actΓ (γSeq (j + 1))⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) _) =
              C.actΓ (γSeq 0)⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) _)
            rw [hγeq0]
          exact (hg.trans hcast).symm
      · omega
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact hlt_eq hm₁ hm₂ hlt hu₁ hu₂ hmem₁ hmem₂
    · rfl
    · exact (hlt_eq hm₂ hm₁ hgt hu₂ hu₁ hmem₂ hmem₁).symm
  · -- Surjectivity of `linkProj`:
    intro u
    obtain ⟨α, hα0, hα2pi, hu_trig⟩ := hex_angle u
    -- Find `m < N` with `A m ≤ α ≤ A (m + 1)` by induction on `k ≤ N`!
    have hex_m : ∀ k ≤ N, α < A k → ∃ m < k, A m ≤ α ∧ α ≤ A (m + 1) := by
      intro k
      induction k with
      | zero => intro _ hlt; rw [hA_zero] at hlt; linarith
      | succ k ih =>
        intro hk hlt
        by_cases hle : A k ≤ α
        · exact ⟨k, Nat.lt_succ_self k, hle, hlt.le⟩
        · obtain ⟨m, hm, h1, h2'⟩ := ih (Nat.le_of_lt hk) (not_le.mp hle)
          exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self k), h1, h2'⟩
    obtain ⟨m, hm, h1, h2'⟩ := hex_m N le_rfl (by rw [hA_N]; exact hα2pi)
    have huC : u.1.1 ∈ C.cellCone y (γSeq m) (hγSeq_mem m) := by
      have hmem := (hcone_trig m hm α hα0 hα2pi).mpr (Or.inl ⟨h1, h2'⟩)
      rwa [← hu_trig] at hmem
    exact ⟨C.linkCellEmbed y hδ_pos hδ_lt (γSeq m) (hγSeq_mem m) u huC,
      C.linkProj_linkCellEmbed _ _ _ _ _ _ _⟩


/-! ### 3. Inductive step `3 ≤ c ≤ 8` and `isLocalHomeomorph_devMap` -/

/-- Ambient active-normal subspace `WAmb y ⊆ (Fin 9 → ℝ)` spanned by all active normals `γ r_g`. -/
def WAmb (y : C.Ytilde) : Submodule ℝ (Fin 9 → ℝ) :=
  Submodule.span ℝ {v : Fin 9 → ℝ | ∃ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (g : IntOrthGroup G_UA7)
    (_ : g ∈ C.G_ret), B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0 ∧
    v = applyReal γ.1 (bisectorNormal g C.p)}

lemma codim_eq_finrank_WAmb (y : C.Ytilde) : C.codim y = Module.finrank ℝ (C.WAmb y) := by
  let f := @OrthVec.toVecLM (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))
  have hf_inj : Function.Injective f := fun _ _ h => OrthVec.ext h
  have hmap : (C.W y).map f = C.WAmb y := by
    rw [W, WAmb, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨γ, hγ, g, hg, hfx, rfl⟩, rfl⟩
      exact ⟨γ, hγ, g, hg, hfx, rfl⟩
    · rintro ⟨γ, hγ, g, hg, hfx, rfl⟩
      exact ⟨C.activeNormal y γ hγ g hfx, ⟨γ, hγ, g, hg, hfx, rfl⟩, rfl⟩
  unfold codim
  rw [← hmap]
  exact (LinearEquiv.ofInjective (f.comp (C.W y).subtype)
    (hf_inj.comp Subtype.val_injective)).finrank_eq.trans (by
      have hrange : LinearMap.range (f.comp (C.W y).subtype) = (C.W y).map f := by
        ext v; simp [Submodule.mem_map]
      rw [hrange])

/-- Every point `z ∈ Link y` has strictly smaller active-normal rank `codim z.1 < codim y`. -/
lemma codim_link_lt (y : C.Ytilde) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y)
    (z : C.Link y hδ_pos hδ_lt) : C.codim z.1 < C.codim y := by
  rw [C.codim_eq_finrank_WAmb z.1, C.codim_eq_finrank_WAmb y]
  set u := C.linkProj y hδ_pos hδ_lt z
  have hdu_le : ‖δ • u.1.1‖ ≤ C.starRadius y := by rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
  have hdu_lt : ‖δ • u.1.1‖ < Real.sqrt (mu C.p) := lt_of_le_of_lt hdu_le (C.starRadius_lt_sqrt_mu y)
  have hsub : C.WAmb z.1 ≤ C.WAmb y := by
    rw [WAmb, Submodule.span_le]
    rintro v ⟨γ, hγz, g, hg, hfxz, rfl⟩
    have hpre : (γ, C.cellPt z.1 γ hγz) ∈ C.StarPreOpen y (C.starRadius y) := by
      have hmem : Quotient.mk C.eqvSetoid (γ, C.cellPt z.1 γ hγz) ∈ C.StarOpen y (C.starRadius y) := by
        change C.mkY γ (C.cellPt z.1 γ hγz) ∈ C.StarOpen y (C.starRadius y)
        rw [C.mkY_cellPt hγz]; exact z.2.1
      rwa [← C.preimage_starOpen le_rfl]
    have hγy : γ ∈ C.cellSet y := hpre.1
    have hdev : C.actΓ γ (C.cellPt z.1 γ hγz).1 =
        gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hdu_lt := by
      have h1 : C.devMap z.1 = C.actΓ γ (C.cellPt z.1 γ hγz).1 := by
        rw [← C.devMap_mkY γ (C.cellPt z.1 γ hγz), C.mkY_cellPt hγz]
      rw [← h1]; exact C.linkProj_spec y hδ_pos hδ_lt z
    have hduC : δ • u.1.1 ∈ C.cellCone y γ hγy := by
      rw [C.mem_cellCone_iff_DH hγy hdu_le]
      have hx_eq : C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hdu_lt) = (C.cellPt z.1 γ hγz).1 := by
        rw [← hdev, C.actΓ_inv_apply]
      rw [hx_eq]; exact (C.cellPt z.1 γ hγz).2
    have hpt_eq : C.cellPt z.1 γ hγz = C.cellLiftDH hγy hdu_le hduC := by
      apply Subtype.ext
      change (C.cellPt z.1 γ hγz).1 = C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hdu_lt)
      rw [← hdev, C.actΓ_inv_apply]
    rw [hpt_eq] at hfxz
    obtain ⟨hfxy, _⟩ := (C.cellLiftDH_wall_iff hγy hdu_le hduC hg).mp hfxz
    exact Submodule.subset_span ⟨γ, hγy, g, hg, hfxy, rfl⟩
  -- Every `v ∈ WAmb z.1` is `B_R`-orthogonal to `u.1.1.val`, while `u.1.1.val ∈ WAmb y` has `B_R u u = 1`!
  have horth_z : ∀ v ∈ C.WAmb z.1, B_R u.1.1.val v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (B_R_zero_right _)
      (fun x y _ _ hx hy => by rw [B_R_add_right, hx, hy, add_zero])
      (fun a x _ hx => by rw [B_R_smul_right, hx, mul_zero]) hv
    rintro _ ⟨γ, hγz, g, hg, hfxz, rfl⟩
    have hpre : (γ, C.cellPt z.1 γ hγz) ∈ C.StarPreOpen y (C.starRadius y) := by
      have hmem : Quotient.mk C.eqvSetoid (γ, C.cellPt z.1 γ hγz) ∈ C.StarOpen y (C.starRadius y) := by
        change C.mkY γ (C.cellPt z.1 γ hγz) ∈ C.StarOpen y (C.starRadius y)
        rw [C.mkY_cellPt hγz]; exact z.2.1
      rwa [← C.preimage_starOpen le_rfl]
    have hγy : γ ∈ C.cellSet y := hpre.1
    have hdev : C.actΓ γ (C.cellPt z.1 γ hγz).1 =
        gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hdu_lt := by
      have h1 : C.devMap z.1 = C.actΓ γ (C.cellPt z.1 γ hγz).1 := by
        rw [← C.devMap_mkY γ (C.cellPt z.1 γ hγz), C.mkY_cellPt hγz]
      rw [← h1]; exact C.linkProj_spec y hδ_pos hδ_lt z
    have hduC : δ • u.1.1 ∈ C.cellCone y γ hγy := by
      rw [C.mem_cellCone_iff_DH hγy hdu_le]
      have hx_eq : C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hdu_lt) = (C.cellPt z.1 γ hγz).1 := by
        rw [← hdev, C.actΓ_inv_apply]
      rw [hx_eq]; exact (C.cellPt z.1 γ hγz).2
    have hpt_eq : C.cellPt z.1 γ hγz = C.cellLiftDH hγy hdu_le hduC := by
      apply Subtype.ext
      change (C.cellPt z.1 γ hγz).1 = C.actΓ γ⁻¹ (gnomMap C.p C.hpp (C.devMap y) (δ • u.1.1) hdu_lt)
      rw [← hdev, C.actΓ_inv_apply]
    rw [hpt_eq] at hfxz
    obtain ⟨hfxy, hin⟩ := (C.cellLiftDH_wall_iff hγy hdu_le hduC hg).mp hfxz
    rw [inner_smul_left] at hin; simp only [conj_trivial] at hin
    exact (mul_eq_zero.mp hin).resolve_left hδ_pos.ne'
  have hu_mem_Wy : u.1.1.val ∈ C.WAmb y := by
    let f := @OrthVec.toVecLM (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))
    have hmap : (C.W y).map f = C.WAmb y := by
      rw [W, WAmb, Submodule.map_span]
      congr 1; ext v; simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨γ, hγ, g, hg, hfx, rfl⟩, rfl⟩
        exact ⟨γ, hγ, g, hg, hfx, rfl⟩
      · rintro ⟨γ, hγ, g, hg, hfx, rfl⟩
        exact ⟨C.activeNormal y γ hγ g hfx, ⟨γ, hγ, g, hg, hfx, rfl⟩, rfl⟩
    rw [← hmap]; exact ⟨u.1.1, u.1.2, rfl⟩
  have hu_not_Wz : u.1.1.val ∉ C.WAmb z.1 := by
    intro hmem
    have h0 := horth_z u.1.1.val hmem
    have h1 : B_R u.1.1.val u.1.1.val = 1 := by
      have : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
      have hsq : ‖u.1.1‖ ^ 2 = 1 := by rw [show ‖u.1.1‖ = ‖u.1‖ from rfl, this, one_pow]
      rwa [OrthVec.norm_sq_eq] at hsq
    linarith
  have hlt : C.WAmb z.1 < C.WAmb y := lt_of_le_of_ne hsub (fun heq => hu_not_Wz (heq ▸ hu_mem_Wy))
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- For `3 ≤ codim y`, `Link y` is nonempty and path-connected (hence connected). -/
lemma link_nonempty_and_connected {y : C.Ytilde} (hge3 : 3 ≤ C.codim y)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < C.starRadius y) :
    Nonempty (C.Link y hδ_pos hδ_lt) ∧ ConnectedSpace (C.Link y hδ_pos hδ_lt) := by
  haveI : (C.W y).HasOrthogonalProjection := C.W_hasOrthogonalProjection y
  let q := C.devMap y
  have hq : B_R q.val q.val < 0 := H8_B_self_neg C.hpp q
  -- For every `γ ∈ cellSet y`, build a strictly-interior direction `uInt γ ∈ S(W y) ∩ cellCone y γ`!
  have hex_int : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y),
      ∃ u : Metric.sphere (0 : C.W y) 1,
        ∀ (g : IntOrthGroup G_UA7) (_ : g ∈ C.G_ret)
          (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0),
          inner ℝ u.1.1 (C.activeNormal y γ hγ g hfx) < 0 := by
    intro γ hγ
    let v : OrthVec q.val hq := OrthVec.projLM q.val hq (applyReal γ.1 C.pR)
    let w : C.W y := (C.W y).orthogonalProjection v
    have hw_neg : ∀ (g : IntOrthGroup G_UA7) (_ : g ∈ C.G_ret)
        (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0),
        inner ℝ w.1 (C.activeNormal y γ hγ g hfx) < 0 := by
      intro g hg hfx
      have h1 := (C.W y).inner_orthogonalProjection_eq_of_mem_right
        ⟨C.activeNormal y γ hγ g hfx, C.activeNormal_mem_W y γ hγ g hg hfx⟩ v
      change inner ℝ w.1 (C.activeNormal y γ hγ g hfx) = inner ℝ v (C.activeNormal y γ hγ g hfx) at h1
      rw [h1]
      change B_R (applyReal γ.1 C.pR - (B_R q.val (applyReal γ.1 C.pR) / B_R q.val q.val) • q.val)
        (applyReal γ.1 (bisectorNormal g C.p)) < 0
      rw [B_R_sub_left, B_R_smul_left,
        show B_R q.val (applyReal γ.1 (bisectorNormal g C.p)) = 0 from (C.activeNormal y γ hγ g hfx).orth,
        mul_zero, sub_zero, B_R_applyReal]
      exact C.B_R_pR_bisectorNormal_neg hg
    -- `γ` has at least one active facet (else `codim y = 0`), so `w ≠ 0`!
    have hex_act : ∃ g ∈ C.G_ret, B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0 := by
      by_contra hnot; push_neg at hnot
      have hnone : ∀ g ∈ C.G_ret, B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) < 0 :=
        fun g hg => lt_of_le_of_ne ((C.cellPt y γ hγ).2 g hg) (hnot g hg)
      have := C.codim_zero_of_no_active hγ hnone; omega
    obtain ⟨g₀, hg₀, hfx₀⟩ := hex_act
    have hw_ne : w ≠ 0 := by
      intro h0
      have hlt := hw_neg g₀ hg₀ hfx₀
      rw [h0, Submodule.coe_zero, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    refine ⟨unitW w hw_ne, fun g hg hfx => ?_⟩
    change inner ℝ ((‖w‖⁻¹) • w.1) (C.activeNormal y γ hγ g hfx) < 0
    rw [inner_smul_left]; simp only [conj_trivial]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) (hw_neg g hg hfx)
  -- Pick canonical interior point `zInt γ ∈ Link y` for each `γ ∈ cellSet y`
  let uInt : ∀ (γ : C.Gam), γ ∈ C.cellSet y → Metric.sphere (0 : C.W y) 1 :=
    fun γ hγ => Classical.choose (hex_int γ hγ)
  have huInt_neg : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret)
      (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0),
      inner ℝ (uInt γ hγ).1.1 (C.activeNormal y γ hγ g hfx) < 0 :=
    fun γ hγ => Classical.choose_spec (hex_int γ hγ)
  have huInt_cone : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), (uInt γ hγ).1.1 ∈ C.cellCone y γ hγ :=
    fun γ hγ g hg hfx => le_of_lt (huInt_neg γ hγ g hg hfx)
  let zInt : ∀ (γ : C.Gam), γ ∈ C.cellSet y → C.Link y hδ_pos hδ_lt :=
    fun γ hγ => C.linkCellEmbed y hδ_pos hδ_lt γ hγ (uInt γ hγ) (huInt_cone γ hγ)
  obtain ⟨γ₀, hγ₀⟩ := C.cellSet_nonempty y
  have hne : Nonempty (C.Link y hδ_pos hδ_lt) := ⟨zInt γ₀ hγ₀⟩
  -- Every `u ∈ S(W y) ∩ cellCone y γ` is joined to `zInt γ` inside cell `γ`'s slice!
  have hjoin_cell : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (u : Metric.sphere (0 : C.W y) 1)
      (huC : u.1.1 ∈ C.cellCone y γ hγ),
      Joined (C.linkCellEmbed y hδ_pos hδ_lt γ hγ u huC) (zInt γ hγ) := by
    intro γ hγ u huC
    -- `γ` has at least one active facet `g₀`
    have hex_act : ∃ g ∈ C.G_ret, B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0 := by
      by_contra hnot; push_neg at hnot
      have := C.codim_zero_of_no_active hγ (fun g hg => lt_of_le_of_ne ((C.cellPt y γ hγ).2 g hg) (hnot g hg))
      omega
    obtain ⟨g₀, hg₀, hfx₀⟩ := hex_act
    let raw : I → C.W y := fun t => (1 - (t : ℝ)) • u.1 + (t : ℝ) • (uInt γ hγ).1
    have hraw_nz : ∀ t : I, raw t ≠ 0 := by
      intro t h0
      by_cases ht0 : (t : ℝ) = 0
      · dsimp only [raw] at h0; rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact ne_zero_of_mem_unit_sphere u h0
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have h1 : inner ℝ (raw t).1 (C.activeNormal y γ hγ g₀ hfx₀) = 0 := by
          rw [h0, Submodule.coe_zero, inner_zero_left]
        have h2 : inner ℝ (raw t).1 (C.activeNormal y γ hγ g₀ hfx₀) =
            (1 - (t : ℝ)) * inner ℝ u.1.1 (C.activeNormal y γ hγ g₀ hfx₀) +
            (t : ℝ) * inner ℝ (uInt γ hγ).1.1 (C.activeNormal y γ hγ g₀ hfx₀) := by
          dsimp only [raw]; rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
            inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
        have ha : (1 - (t : ℝ)) * inner ℝ u.1.1 (C.activeNormal y γ hγ g₀ hfx₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2]) (huC g₀ hg₀ hfx₀)
        have hb : (t : ℝ) * inner ℝ (uInt γ hγ).1.1 (C.activeNormal y γ hγ g₀ hfx₀) < 0 :=
          mul_neg_of_pos_of_neg htpos (huInt_neg γ hγ g₀ hg₀ hfx₀)
        linarith
    have hraw_cone : ∀ t : I, (unitW (raw t) (hraw_nz t)).1.1 ∈ C.cellCone y γ hγ := by
      intro t g hg hfx
      change inner ℝ ((‖raw t‖⁻¹) • (raw t).1) (C.activeNormal y γ hγ g hfx) ≤ 0
      rw [inner_smul_left]; simp only [conj_trivial]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
      dsimp only [raw]; rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
      have ha : (1 - (t : ℝ)) * inner ℝ u.1.1 (C.activeNormal y γ hγ g hfx) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [t.2.2]) (huC g hg hfx)
      have hb : (t : ℝ) * inner ℝ (uInt γ hγ).1.1 (C.activeNormal y γ hγ g hfx) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos t.2.1 (huInt_cone γ hγ g hg hfx)
      linarith
    have hpath_cont : Continuous (fun t : I =>
        C.linkCellEmbed y hδ_pos hδ_lt γ hγ (unitW (raw t) (hraw_nz t)) (hraw_cone t)) := by
      apply Continuous.subtype_mk
      have hraw_cont : Continuous raw := by
        dsimp only [raw]
        exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have hnorm_cont : Continuous (fun t : I => (unitW (raw t) (hraw_nz t)).1.1) :=
        continuous_subtype_val.comp
          ((continuous_norm.comp hraw_cont |>.inv₀ (fun t => norm_ne_zero_iff.mpr (hraw_nz t))).smul hraw_cont)
      have heq : (fun t : I => (C.linkCellEmbed y hδ_pos hδ_lt γ hγ (unitW (raw t) (hraw_nz t)) (hraw_cone t)).1) =
          fun t => C.mkY γ ⟨C.actΓ γ⁻¹ (gnomHomeo C.p C.hpp q
            ⟨δ • (unitW (raw t) (hraw_nz t)).1.1,
              mem_ball_zero_iff.mpr (by rw [C.norm_smul_sphere_W hδ_pos]; exact lt_trans hδ_lt (C.starRadius_lt_sqrt_mu y))⟩),
            (C.mem_cellCone_iff_DH hγ (by rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le)).mp
              (fun g hg hfx => by
                rw [inner_smul_left]; simp only [conj_trivial]
                exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hraw_cone t g hg hfx))⟩ := funext fun _ => rfl
      change Continuous (fun t : I => (C.linkCellEmbed y hδ_pos hδ_lt γ hγ (unitW (raw t) (hraw_nz t)) (hraw_cone t)).1)
      rw [heq]
      refine continuous_quotient_mk'.comp (continuous_const.prodMk ?_)
      apply Continuous.subtype_mk
      refine (C.actΓ_continuous γ⁻¹).comp ((gnomHomeo C.p C.hpp q).continuous.comp ?_)
      apply Continuous.subtype_mk
      exact continuous_const.smul hnorm_cont
    refine ⟨{
      toFun := fun t => C.linkCellEmbed y hδ_pos hδ_lt γ hγ (unitW (raw t) (hraw_nz t)) (hraw_cone t)
      continuous_toFun := hpath_cont
      source' := by
        have h0 : unitW (raw 0) (hraw_nz 0) = u := by
          apply Subtype.ext
          change (‖raw 0‖⁻¹) • raw 0 = u.1
          have hr0 : raw 0 = u.1 := by simp [raw]
          rw [hr0, norm_eq_of_mem_sphere u, inv_one, one_smul]
        congr 1
      target' := by
        have h1 : unitW (raw 1) (hraw_nz 1) = uInt γ hγ := by
          apply Subtype.ext
          change (‖raw 1‖⁻¹) • raw 1 = (uInt γ hγ).1
          have hr1 : raw 1 = (uInt γ hγ).1 := by simp [raw]
          rw [hr1, norm_eq_of_mem_sphere (uInt γ hγ), inv_one, one_smul]
        congr 1 }⟩
  -- For every elementary `Step` between `a, b` with `mkY a = y`, `zInt a.1` is joined to `zInt b.1`!
  have hjoin_step : ∀ {a b : C.Gam × C.DH}, C.Step a b →
      (ha : a.1 ∈ C.cellSet y) → a.2 = C.cellPt y a.1 ha →
      (hb : b.1 ∈ C.cellSet y) → Joined (zInt a.1 ha) (zInt b.1 hb) := by
    intro a b hs ha ha_pt hb
    cases hs with
    | stab γ x =>
      -- `uInt γ ha` also lies in `cellCone y (γ * JΓ)` and glues via `mkY_stab`!
      have huJ : (uInt γ ha).1.1 ∈ C.cellCone y (γ * C.JΓ) hb := by
        intro g hg hfx
        obtain ⟨gT, hgT, _, hJg⟩ := C.exists_J_partner hg
        have hfxT : B_R (C.cellPt y γ ha).1.val (bisectorNormal gT C.p) = 0 := by
          have h1 : (C.cellPt y (γ * C.JΓ) hb).1.val = applyReal C.J_g (C.cellPt y γ ha).1.val := by
            change applyReal (γ * C.JΓ).1⁻¹ q.val = applyReal C.J_g (applyReal γ.1⁻¹ q.val)
            rw [Subgroup.coe_mul, mul_inv_rev,
              show C.JΓ.1 = C.J_g from rfl, C.J_inv, applyReal_mul]
          rw [h1, B_R_applyReal_left, C.J_inv, hJg] at hfx; exact hfx
        have heq_n : C.activeNormal y (γ * C.JΓ) hb g hfx = C.activeNormal y γ ha gT hfxT := by
          apply OrthVec.ext; simp only [activeNormal_val]
          rw [Subgroup.coe_mul, applyReal_mul]
          change applyReal γ.1 (applyReal C.J_g (bisectorNormal g C.p)) = applyReal γ.1 (bisectorNormal gT C.p)
          rw [hJg]
        rw [heq_n]; exact huInt_cone γ ha gT hgT hfxT
      have hglue : zInt γ ha = C.linkCellEmbed y hδ_pos hδ_lt (γ * C.JΓ) hb (uInt γ ha) huJ :=
        C.linkCellEmbed_stab y hδ_pos hδ_lt γ ha (uInt γ ha) (huInt_cone γ ha) huJ
      rw [hglue]; exact hjoin_cell (γ * C.JΓ) hb (uInt γ ha) huJ
    | side γ x g hg hfx =>
      have hfx_pt : B_R (C.cellPt y γ ha).1.val (bisectorNormal g C.p) = 0 := by rwa [← ha_pt]
      -- Since `codim y ≥ 3 > 1`, `γ` has a second active facet `h₀ ≠ g`!
      have hex_other : ∃ h₀ ∈ C.G_ret, h₀ ≠ g ∧ B_R (C.cellPt y γ ha).1.val (bisectorNormal h₀ C.p) = 0 := by
        by_contra hnot; push_neg at hnot
        have huniq : ∀ h ∈ C.G_ret, h ≠ g → B_R (C.cellPt y γ ha).1.val (bisectorNormal h C.p) < 0 :=
          fun h hh hne => lt_of_le_of_ne ((C.cellPt y γ ha).2 h hh) (hnot h hh hne)
        have := (C.unique_facet_cellSet_and_codim ha hg hfx_pt huniq).1; omega
      obtain ⟨h₀, hh₀, hh₀_ne, hfx₀⟩ := hex_other
      obtain ⟨wg, _, _, hwg_g, hwg_rest⟩ := C.cert.genuine_facets g hg
      let v_w : OrthVec q.val hq := OrthVec.projLM q.val hq (applyReal γ.1 (castQ wg))
      let w_wall : C.W y := (C.W y).orthogonalProjection v_w
      have hw_inner : ∀ (k : IntOrthGroup G_UA7) (hk : k ∈ C.G_ret)
          (hfk : B_R (C.cellPt y γ ha).1.val (bisectorNormal k C.p) = 0),
          inner ℝ w_wall.1 (C.activeNormal y γ ha k hfk) = B_R (castQ wg) (bisectorNormal k C.p) := by
        intro k hk hfk
        have h1 := (C.W y).inner_orthogonalProjection_eq_of_mem_right
          ⟨C.activeNormal y γ ha k hfk, C.activeNormal_mem_W y γ ha k hk hfk⟩ v_w
        change inner ℝ w_wall.1 (C.activeNormal y γ ha k hfk) = inner ℝ v_w (C.activeNormal y γ ha k hfk) at h1
        rw [h1]
        change B_R (applyReal γ.1 (castQ wg) - (B_R q.val (applyReal γ.1 (castQ wg)) / B_R q.val q.val) • q.val)
          (applyReal γ.1 (bisectorNormal k C.p)) = B_R (castQ wg) (bisectorNormal k C.p)
        rw [B_R_sub_left, B_R_smul_left,
          show B_R q.val (applyReal γ.1 (bisectorNormal k C.p)) = 0 from (C.activeNormal y γ ha k hfk).orth,
          mul_zero, sub_zero, B_R_applyReal]
      have hw_ne : w_wall ≠ 0 := by
        intro h0
        have h1 := hw_inner h₀ hh₀ hfx₀
        rw [h0, Submodule.coe_zero, inner_zero_left] at h1
        linarith [hwg_rest h₀ hh₀ hh₀_ne]
      let u_wall : Metric.sphere (0 : C.W y) 1 := unitW w_wall hw_ne
      have hu_wall_a : u_wall.1.1 ∈ C.cellCone y γ ha := fun k hk hfk => by
        change inner ℝ ((‖w_wall‖⁻¹) • w_wall.1) (C.activeNormal y γ ha k hfk) ≤ 0
        rw [inner_smul_left]; simp only [conj_trivial]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
        rw [hw_inner k hk hfk]
        by_cases hkg : k = g
        · subst hkg; exact le_of_eq hwg_g
        · exact le_of_lt (hwg_rest k hk hkg)
      have hdu_le : ‖δ • u_wall.1.1‖ ≤ C.starRadius y := by rw [C.norm_smul_sphere_W hδ_pos]; exact hδ_lt.le
      have hdu_a : δ • u_wall.1.1 ∈ C.cellCone y γ ha := fun k hk hfk => by
        rw [inner_smul_left]; simp only [conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (hu_wall_a k hk hfk)
      have hwall_g : B_R (C.cellLiftDH ha hdu_le hdu_a).1.val (bisectorNormal g C.p) = 0 := by
        refine (C.cellLiftDH_wall_iff ha hdu_le hdu_a hg).mpr ⟨hfx_pt, ?_⟩
        rw [inner_smul_left]; simp only [conj_trivial]
        change δ * inner ℝ ((‖w_wall‖⁻¹) • w_wall.1) (C.activeNormal y γ ha g hfx_pt) = 0
        rw [inner_smul_left]; simp only [conj_trivial]
        rw [hw_inner g hg hfx_pt, hwg_g, mul_zero, mul_zero]
      have hdu_b : δ • u_wall.1.1 ∈ C.cellCone y (γ * C.facetΓ g hg) hb := by
        rw [C.mem_cellCone_iff_DH hb hdu_le]
        let xb : C.DH := C.sideMap g hg (C.cellLiftDH ha hdu_le hdu_a) hwall_g
        have hxb_eq : xb.1 = C.actΓ (γ * C.facetΓ g hg)⁻¹ (gnomMap C.p C.hpp q (δ • u_wall.1.1)
            (lt_of_le_of_lt hdu_le (C.starRadius_lt_sqrt_mu y))) := by
          change C.actΓ (C.facetΓ g hg)⁻¹ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.facetΓ g hg)⁻¹ _
          rw [mul_inv_rev, C.actΓ_mul]
        intro k hk; rw [← hxb_eq]; exact xb.2 k hk
      have hu_wall_b : u_wall.1.1 ∈ C.cellCone y (γ * C.facetΓ g hg) hb := fun k hk hfk => by
        have h1 := hdu_b k hk hfk; rw [inner_smul_left] at h1; simp only [conj_trivial] at h1
        exact nonpos_of_mul_nonpos_right h1 hδ_pos
      have hglue : C.linkCellEmbed y hδ_pos hδ_lt γ ha u_wall hu_wall_a =
          C.linkCellEmbed y hδ_pos hδ_lt (γ * C.facetΓ g hg) hb u_wall hu_wall_b := by
        apply Subtype.ext
        have hst := C.mkY_side γ (C.cellLiftDH ha hdu_le hdu_a) g hg hwall_g
        refine hst.trans (congrArg (C.mkY (γ * C.facetΓ g hg)) ?_)
        apply Subtype.ext; change C.actΓ (C.facetΓ g hg)⁻¹ (C.actΓ γ⁻¹ _) = C.actΓ (γ * C.facetΓ g hg)⁻¹ _
        rw [mul_inv_rev, C.actΓ_mul]
      exact (hjoin_cell γ ha u_wall hu_wall_a).symm.trans (hglue ▸ hjoin_cell (γ * C.facetΓ g hg) hb u_wall hu_wall_b)
  -- Induct on `C.Eqv` to join `zInt γ₀ hγ₀` to `zInt γ hγ` for ALL `γ ∈ cellSet y`!
  have hjoin_all : ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y), Joined (zInt γ₀ hγ₀) (zInt γ hγ) := by
    have hind : ∀ {a b : C.Gam × C.DH}, C.Eqv a b →
        (ha : a.1 ∈ C.cellSet y) → a.2 = C.cellPt y a.1 ha →
        (hb : b.1 ∈ C.cellSet y) → Joined (zInt a.1 ha) (zInt b.1 hb) := by
      intro a b hab
      induction hab with
      | rel _ _ hs => exact fun ha ha_pt hb => hjoin_step hs ha ha_pt hb
      | refl _ => intro _ _ _; exact Joined.refl _
      | symm a b hab ih =>
        intro hb hb_pt ha
        have ha_pt : a.2 = C.cellPt y a.1 ha :=
          C.cellPt_eq_of_mkY ((C.mkY_eq_of_eqv hab).trans (hb_pt ▸ C.mkY_cellPt hb))
        exact (ih ha ha_pt hb).symm
      | trans a b c hab hbc ih1 ih2 =>
        intro ha ha_pt hc
        have hb : b.1 ∈ C.cellSet y := ⟨b.2, (C.mkY_eq_of_eqv hab).symm.trans (ha_pt ▸ C.mkY_cellPt ha)⟩
        have hb_pt : b.2 = C.cellPt y b.1 hb :=
          C.cellPt_eq_of_mkY ((C.mkY_eq_of_eqv hab).symm.trans (ha_pt ▸ C.mkY_cellPt ha))
        exact (ih1 ha ha_pt hb).trans (ih2 hb hb_pt hc)
    intro γ hγ
    exact hind (Quotient.exact ((C.mkY_cellPt hγ₀).trans (C.mkY_cellPt hγ).symm)) hγ₀ rfl hγ
  have hbase : ∀ z : C.Link y hδ_pos hδ_lt, Joined (zInt γ₀ hγ₀) z := fun z => by
    obtain ⟨γ, hγ, huC, hz⟩ := C.exists_linkCellEmbed_eq y hδ_pos hδ_lt z
    rw [hz]
    exact (hjoin_all γ hγ).trans (hjoin_cell γ hγ _ huC).symm
  have hpc : PathConnectedSpace (C.Link y hδ_pos hδ_lt) :=
    ⟨hne, fun z₁ z₂ => (hbase z₁).symm.trans (hbase z₂)⟩
  exact ⟨hne, PathConnectedSpace.connectedSpace⟩

/-- **Inductive step `3 ≤ c ≤ 8`**: assuming `devMap` is a local homeomorphism at every `y'`
with `codim y' < codim y`, `linkProj` is a local homeomorphism from compact connected `Link y`
onto the simply-connected sphere `S(W y)`, hence a homeomorphism, giving `IsLocalHomeomorphAt` at `y`. -/
lemma isLocalHomeomorphAt_of_codim_ge_three {y : C.Ytilde} (hge3 : 3 ≤ C.codim y)
    (ih : ∀ y' : C.Ytilde, C.codim y' < C.codim y →
      ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y' ∈ e.source ∧ Set.EqOn e C.devMap e.source) :
    ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  let δ := C.starRadius y / 2
  have hδ_pos : 0 < δ := half_pos (C.starRadius_pos y)
  have hδ_lt : δ < C.starRadius y := half_lt_self (C.starRadius_pos y)
  apply C.isLocalHomeomorphAt_of_linkProj_bij y hδ_pos hδ_lt
  -- Prove `IsLocalHomeomorph (C.linkProj y hδ_pos hδ_lt)` by restricting IH's charts to `Link y`!
  let ι : Metric.sphere (0 : C.W y) 1 → H8 C.p := fun u =>
    gnomHomeo C.p C.hpp (C.devMap y)
      ⟨δ • u.1.1, mem_ball_zero_iff.mpr
        (by rw [C.norm_smul_sphere_W hδ_pos]; exact lt_trans hδ_lt (C.starRadius_lt_sqrt_mu y))⟩
  have hι_cont : Continuous ι :=
    (gnomHomeo C.p C.hpp (C.devMap y)).continuous.comp
      ((continuous_const.smul (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  have hloc : IsLocalHomeomorph (C.linkProj y hδ_pos hδ_lt) := by
    intro z
    obtain ⟨e, hz_src, he_eq⟩ := ih z.1 (C.codim_link_lt y hδ_pos hδ_lt z)
    let U_Y : Set C.Ytilde := e.source ∩ C.StarOpen y (C.starRadius y)
    have hUY_open : IsOpen U_Y := e.open_source.inter (C.isOpen_starOpen le_rfl)
    have hUY_sub : U_Y ⊆ e.source := Set.inter_subset_left
    have hz_UY : z.1 ∈ U_Y := ⟨hz_src, z.2.1⟩
    let eR := e.restrOpen U_Y hUY_open
    have heR_src : eR.source = U_Y := by
      simp only [eR, OpenPartialHomeomorph.restrOpen_source]
      exact Set.inter_eq_right.mpr hUY_sub
    have heR_tgt : eR.target = e '' U_Y := by
      have h1 : eR.target = eR '' eR.source := (eR.image_source_eq_target).symm
      rw [h1, heR_src]; rfl
    have heU_open : IsOpen (e '' U_Y) := heR_tgt ▸ eR.open_target
    let U_L : Set (C.Link y hδ_pos hδ_lt) := Subtype.val ⁻¹' U_Y
    let V_S : Set (Metric.sphere (0 : C.W y) 1) := ι ⁻¹' (e '' U_Y)
    have hUL_open : IsOpen U_L := hUY_open.preimage continuous_subtype_val
    have hVS_open : IsOpen V_S := heU_open.preimage hι_cont
    have hVS_sub : ∀ u ∈ V_S, ι u ∈ e.target ∧ e.symm (ι u) ∈ U_Y := by
      intro u hu
      obtain ⟨w, hw_UY, hw_eq⟩ := hu
      have htgt : ι u ∈ e.target := hw_eq ▸ e.map_source (hUY_sub hw_UY)
      have hsymm : e.symm (ι u) = w := by rw [← hw_eq]; exact e.left_inv (hUY_sub hw_UY)
      exact ⟨htgt, hsymm ▸ hw_UY⟩
    have hVS_dev : ∀ u (hu : u ∈ V_S), C.devMap (e.symm (ι u)) = ι u := fun u hu => by
      have ⟨htgt, hmem⟩ := hVS_sub u hu
      rw [← he_eq (hUY_sub hmem), e.right_inv htgt]
    classical
    let invL : Metric.sphere (0 : C.W y) 1 → C.Link y hδ_pos hδ_lt := fun u =>
      if hu : u ∈ V_S then
        ⟨e.symm (ι u), (hVS_sub u hu).2.2, ⟨u, hVS_dev u hu⟩⟩
      else z
    refine ⟨{
      toFun := C.linkProj y hδ_pos hδ_lt
      invFun := invL
      source := U_L
      target := V_S
      map_source' := fun w hw => by
        change ι (C.linkProj y hδ_pos hδ_lt w) ∈ e '' U_Y
        refine ⟨w.1, hw, ?_⟩
        rw [he_eq (hUY_sub hw)]
        exact C.linkProj_spec y hδ_pos hδ_lt w
      map_target' := fun u hu => by
        dsimp only [invL]; rw [dif_pos hu]; exact (hVS_sub u hu).2
      left_inv' := fun w hw => by
        have hproj_mem : C.linkProj y hδ_pos hδ_lt w ∈ V_S := by
          change ι (C.linkProj y hδ_pos hδ_lt w) ∈ e '' U_Y
          refine ⟨w.1, hw, ?_⟩
          rw [he_eq (hUY_sub hw)]; exact C.linkProj_spec y hδ_pos hδ_lt w
        dsimp only [invL]; rw [dif_pos hproj_mem]
        apply Subtype.ext
        change e.symm (ι (C.linkProj y hδ_pos hδ_lt w)) = w.1
        have h1 : ι (C.linkProj y hδ_pos hδ_lt w) = e w.1 := by
          rw [he_eq (hUY_sub hw)]; exact (C.linkProj_spec y hδ_pos hδ_lt w).symm
        rw [h1]; exact e.left_inv (hUY_sub hw)
      right_inv' := fun u hu => by
        dsimp only [invL]; rw [dif_pos hu]
        exact C.linkProj_eq_of_devMap y hδ_pos hδ_lt _ u (hVS_dev u hu)
      open_source := hUL_open
      open_target := hVS_open
      continuousOn_toFun := (C.linkProj_continuous y hδ_pos hδ_lt).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        apply Continuous.subtype_mk
        have heq : (fun u : V_S => (invL u.1).1) = fun u => e.symm (ι u.1) := by
          funext u; simp [invL, u.2]
        change Continuous (fun u : V_S => (invL u.1).1)
        rw [heq]
        exact e.continuousOn_invFun.comp_continuous (hι_cont.comp continuous_subtype_val)
          (fun u => (hVS_sub u.1 u.2).1) }, hz_UY, rfl⟩
  haveI : CompactSpace (C.Link y hδ_pos hδ_lt) := C.compactSpace_link y hδ_pos hδ_lt
  obtain ⟨hne, hconn⟩ := C.link_nonempty_and_connected hge3 hδ_pos hδ_lt
  haveI : Nonempty (C.Link y hδ_pos hδ_lt) := hne
  haveI : ConnectedSpace (C.Link y hδ_pos hδ_lt) := hconn
  haveI : SimplyConnectedSpace (Metric.sphere (0 : C.W y) 1) := sphere_simplyConnectedSpace hge3
  haveI : LocPathConnectedSpace (Metric.sphere (0 : C.W y) 1) := sphere_locPathConnectedSpace
  have hcov : IsCoveringMap (C.linkProj y hδ_pos hδ_lt) :=
    isCoveringMap_of_isLocalHomeomorph_of_compact hloc
  obtain ⟨h, hh⟩ := homeomorph_of_isCoveringMap_simplyConnected hcov
  have heq : C.linkProj y hδ_pos hδ_lt = h := funext fun x => (hh x).symm
  rw [heq]; exact h.bijective

/-- **Local Homeomorphism Theorem**: `devMap : Ỹ → ℍ⁸` is a local homeomorphism at every `y ∈ Ỹ`. -/
theorem isLocalHomeomorph_devMap :
    ∀ y : C.Ytilde, ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p),
      y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
  have hind : ∀ c : ℕ, ∀ y : C.Ytilde, C.codim y = c →
      ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p), y ∈ e.source ∧ Set.EqOn e C.devMap e.source := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro y hc
      match c with
      | 0 => exact C.isLocalHomeomorphAt_of_codim_zero hc
      | 1 => exact C.isLocalHomeomorphAt_of_codim_one hc
      | 2 => exact C.isLocalHomeomorphAt_of_codim_two hc
      | c + 3 =>
        exact C.isLocalHomeomorphAt_of_codim_ge_three (by omega)
          (fun y' hlt => ih (C.codim y') (by omega) y' rfl)
  intro y; exact hind (C.codim y) y rfl


/-! ### 4. Global bijection via radial geodesic lifting and unconditional `EpsteinPetronioPoincare` -/

lemma heightMap_le_add_dH_of_mem_starCl {y z : C.Ytilde}
    (hz : z ∈ C.StarCl y (C.starRadius y)) :
    C.heightMap z ≤ C.heightMap y + dH C.p (C.devMap y) (C.devMap z) := by
  obtain ⟨⟨γ, x⟩, ⟨hγ, _⟩, rfl⟩ := hz
  have hy_eq : C.mkY γ (C.cellPt y γ hγ) = y := C.mkY_cellPt hγ
  have hhy : C.heightMap y = dH C.p (baseH8 C.p C.hpp) (C.cellPt y γ hγ).1 := by
    conv_lhs => rw [← hy_eq]
    rfl
  have hdy : C.devMap y = C.actΓ γ (C.cellPt y γ hγ).1 := by
    conv_lhs => rw [← hy_eq]
    rfl
  change C.heightMap (C.mkY γ x) ≤ C.heightMap y + dH C.p (C.devMap y) (C.devMap (C.mkY γ x))
  rw [heightMap_mkY, hhy, hdy, devMap_mkY, C.dH_actΓ]
  exact dH_triangle C.hpp (baseH8 C.p C.hpp) (C.cellPt y γ hγ).1 x.1

/-- Any continuous lift `α : I → Ỹ` of a rescaled geodesic `t ↦ geodH q₀ q₁ (c * t)` satisfies
the exact 1-Lipschitz height bound `heightMap (α t) ≤ heightMap (α 0) + dH q₀ q₁ * (c * t)`. -/
lemma heightMap_geodH_lift_le {q₀ q₁ : H8 C.p} {c : ℝ} (hc0 : 0 ≤ c)
    {α : I → C.Ytilde} (hα_cont : Continuous α)
    (hα_dev : ∀ t : I, C.devMap (α t) = geodH C.p C.hpp q₀ q₁ (c * (t : ℝ))) :
    ∀ t : I, C.heightMap (α t) ≤ C.heightMap (α 0) + dH C.p q₀ q₁ * (c * (t : ℝ)) := by
  set L := dH C.p q₀ q₁
  set h₀ := C.heightMap (α 0)
  let S : Set ℝ :=
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ s : I, (s : ℝ) ≤ t → C.heightMap (α s) ≤ h₀ + L * (c * (s : ℝ))}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun s hs => ?_⟩
    have hs0 : s = 0 := Subtype.ext (le_antisymm hs s.2.1)
    subst hs0; simp [h₀]
  have hbdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  set t₀ := sSup S
  have ht₀_ge0 : 0 ≤ t₀ := le_csSup hbdd h0S
  have ht₀_le1 : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2
  let t₀I : I := ⟨t₀, ht₀_ge0, ht₀_le1⟩
  have ht₀_mem : t₀ ∈ S := by
    refine ⟨⟨ht₀_ge0, ht₀_le1⟩, fun s hs => ?_⟩
    by_cases hlt : (s : ℝ) < t₀
    · obtain ⟨t, htS, hst⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hlt
      exact htS.2 s hst.le
    · have hseq : s = t₀I := Subtype.ext (le_antisymm hs (not_lt.mp hlt))
      subst hseq
      by_cases ht0 : t₀ = 0
      · have h0eq : t₀I = 0 := Subtype.ext ht0
        rw [h0eq]; simp [h₀]
      · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge0 (Ne.symm ht0)
        let F : Set I := {u : I | C.heightMap (α u) ≤ h₀ + L * (c * (u : ℝ))}
        have hF_closed : IsClosed F :=
          isClosed_le (C.heightMap_continuous.comp hα_cont)
            (continuous_const.add (continuous_const.mul (continuous_const.mul continuous_subtype_val)))
        have hcl : t₀I ∈ closure F := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let uVal : ℝ := max 0 (t₀ - ε / 2)
          have hu_lt : uVal < t₀ := max_lt ht0_pos (by linarith)
          have hu_mem : uVal ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans hu_lt.le ht₀_le1⟩
          let u : I := ⟨uVal, hu_mem⟩
          obtain ⟨t, htS, hut⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hu_lt
          refine ⟨u, htS.2 u hut.le, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by change 0 < t₀ - uVal; linarith)]
          change t₀ - uVal < ε
          have : t₀ - ε / 2 ≤ uVal := le_max_right _ _
          linarith
        rw [hF_closed.closure_eq] at hcl
        exact hcl
  have ht₀_eq1 : t₀ = 1 := by
    by_contra hne
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 hne
    have hopen : IsOpen (α ⁻¹' C.StarOpen (α t₀I) (C.starRadius (α t₀I))) :=
      (C.isOpen_starOpen le_rfl).preimage hα_cont
    have hmem : t₀I ∈ α ⁻¹' C.StarOpen (α t₀I) (C.starRadius (α t₀I)) :=
      C.mem_starOpen_self (C.starRadius_pos _)
    obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp hopen t₀I hmem
    let t₁ : ℝ := min 1 (t₀ + η / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
    have ht₁_S : t₁ ∈ S := by
      refine ⟨⟨le_trans ht₀_ge0 ht₁_gt.le, min_le_left _ _⟩, fun s hs => ?_⟩
      by_cases hs0 : (s : ℝ) ≤ t₀
      · exact ht₀_mem.2 s hs0
      · push_neg at hs0
        have hdist : dist s t₀I < η := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by change 0 < (s : ℝ) - t₀; linarith)]
          have : t₁ ≤ t₀ + η / 2 := min_le_right _ _
          linarith
        have hs_star : α s ∈ C.StarCl (α t₀I) (C.starRadius (α t₀I)) :=
          C.starOpen_subset_starCl _ _ (hball hdist)
        have hstep := C.heightMap_le_add_dH_of_mem_starCl hs_star
        have h1 : C.heightMap (α t₀I) ≤ h₀ + L * (c * t₀) := ht₀_mem.2 t₀I le_rfl
        have hd : dH C.p (C.devMap (α t₀I)) (C.devMap (α s)) = L * (c * ((s : ℝ) - t₀)) := by
          rw [hα_dev t₀I, hα_dev s, dH_geodH]
          rw [show c * (s : ℝ) - c * (t₀I : ℝ) = c * ((s : ℝ) - t₀) by ring]
          rw [abs_of_nonneg (mul_nonneg hc0 (by linarith))]; ring
        linarith
    have hle : t₁ ≤ t₀ := le_csSup hbdd ht₁_S
    linarith
  intro t
  exact (ht₀_eq1 ▸ ht₀_mem).2 t t.2.2

set_option maxHeartbeats 600000 in
/-- **Uniform local-section radius on bounded-height sublevels**: for every `R : ℝ`, there is
`ε > 0` such that EVERY `y ∈ Ỹ` with `heightMap y ≤ R` admits a continuous local section `sec`
of `devMap` on the hyperbolic ball `{q' | dH (devMap y) q' < ε}` with `sec (devMap y) = y`. -/
lemma exists_uniform_local_section (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : C.Ytilde, C.heightMap y ≤ R →
      ∃ sec : H8 C.p → C.Ytilde,
        ContinuousOn sec {q' : H8 C.p | dH C.p (C.devMap y) q' < ε} ∧
        sec (C.devMap y) = y ∧
        ∀ q' : H8 C.p, dH C.p (C.devMap y) q' < ε → C.devMap (sec q') = q' := by
  let K : Set C.DH := {x : C.DH | dH C.p (baseH8 C.p C.hpp) x.1 ≤ R}
  have hK_comp : IsCompact K := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hDH_closed : IsClosed ((Subtype.val : C.DH → H8 C.p) '' Set.univ) := by
      classical
      have heq : (Subtype.val : C.DH → H8 C.p) '' Set.univ =
          ⋂ h ∈ C.G_ret.toFinset, {z : H8 C.p | B_R z.val (bisectorNormal h C.p) ≤ 0} := by
        ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_iInter, List.mem_toFinset,
          Set.mem_setOf_eq]
        exact ⟨fun ⟨x, hx⟩ h hh => hx ▸ x.2 h hh, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
      rw [heq]
      exact isClosed_biInter fun h _ =>
        isClosed_le (B_R_continuous.comp (continuous_subtype_val.prodMk continuous_const)) continuous_const
    have hball_comp : IsCompact {z : H8 C.p | dH C.p (baseH8 C.p C.hpp) z ≤ R} :=
      isCompact_H8_closedBall C.hpp R
    have hsub : (Subtype.val : C.DH → H8 C.p) '' K =
        ((Subtype.val : C.DH → H8 C.p) '' Set.univ) ∩ {z : H8 C.p | dH C.p (baseH8 C.p C.hpp) z ≤ R} := by
      ext z; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq, K]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hz⟩; exact ⟨x, hz, rfl⟩
    exact hsub.symm ▸ hball_comp.of_isClosed_subset
      (hDH_closed.inter (isClosed_le ((dH_continuous C.hpp).comp (continuous_const.prodMk continuous_id)) continuous_const))
      Set.inter_subset_right
  -- For each `x : C.DH`, get a chart `e_x` around `C.mkY 1 x` and radius `r_x > 0`!
  have hchart : ∀ x : C.DH, ∃ (e : OpenPartialHomeomorph C.Ytilde (H8 C.p)) (r : ℝ),
      0 < r ∧ C.mkY 1 x ∈ e.source ∧ Set.EqOn e C.devMap e.source ∧
      (∀ z : C.DH, dH C.p x.1 z.1 < r → C.mkY 1 z ∈ e.source) ∧
      (∀ q' : H8 C.p, dH C.p x.1 q' < 2 * r → q' ∈ e.target) := by
    intro x
    obtain ⟨e, hx_src, he_eq⟩ := C.isLocalHomeomorph_devMap (C.mkY 1 x)
    have hmk1_cont : Continuous (fun z : C.DH => C.mkY 1 z) :=
      continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
    have hpre_open : IsOpen ((fun z : C.DH => C.mkY 1 z) ⁻¹' e.source) :=
      e.open_source.preimage hmk1_cont
    rw [isOpen_induced_iff] at hpre_open
    obtain ⟨V_src, hVsrc_open, hVsrc_eq⟩ := hpre_open
    have hx_Vsrc : x.1 ∈ V_src := by
      have : x ∈ (Subtype.val : C.DH → H8 C.p) ⁻¹' V_src := by rw [hVsrc_eq]; exact hx_src
      exact this
    have hx_tgt : x.1 ∈ e.target := by
      have h1 : e (C.mkY 1 x) = x.1 := by rw [he_eq hx_src, devMap_mkY, C.actΓ_one]
      rw [← h1]; exact e.map_source hx_src
    let gh := gnomHomeo C.p C.hpp x.1
    have hgh0 : gh ⟨0, mem_ball_zero_iff.mpr (by simp [Real.sqrt_pos.mpr C.mu_pos])⟩ = x.1 :=
      gnomMap_zero C.hpp x.1
    have hopen_ball : IsOpen (gh ⁻¹' (V_src ∩ e.target)) :=
      (hVsrc_open.inter e.open_target).preimage gh.continuous
    have h0_mem : (⟨0, mem_ball_zero_iff.mpr (by simp [Real.sqrt_pos.mpr C.mu_pos])⟩ :
        Metric.ball (0 : OrthVec x.1.val (H8_B_self_neg C.hpp x.1)) (Real.sqrt (mu C.p))) ∈
        gh ⁻¹' (V_src ∩ e.target) := by
      change gh _ ∈ V_src ∩ e.target; rw [hgh0]; exact ⟨hx_Vsrc, hx_tgt⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen_ball _ h0_mem
    -- Pick `r > 0` with `√μ * tanh (2 * r) < ρ`!
    have htend : Filter.Tendsto (fun r : ℝ => Real.sqrt (mu C.p) * Real.tanh (2 * r)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun r : ℝ => Real.sqrt (mu C.p) * Real.tanh (2 * r)) := by
        have htanh : Continuous Real.tanh := by
          have : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
          rw [this]; exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')
        exact continuous_const.mul (htanh.comp (continuous_const.mul continuous_id))
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      simpa [Real.tanh_zero] using ht
    obtain ⟨δr, hδr_pos, hδr_lt⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend ρ hρ_pos)
    let r := δr / 2
    have hr_pos : 0 < r := half_pos hδr_pos
    have htanh_lt : Real.sqrt (mu C.p) * Real.tanh (2 * r) < ρ := by
      have h1 := hδr_lt (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; dsimp [r]; linarith)
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hball_in : ∀ q' : H8 C.p, dH C.p x.1 q' < 2 * r → q' ∈ V_src ∩ e.target := by
      intro q' hlt
      have hnorm : ‖gnomInv C.p C.hpp x.1 q'‖ < ρ :=
        lt_trans ((dH_lt_iff_norm_gnomInv_lt C.hpp x.1 q' (2 * r)).mp hlt) htanh_lt
      have hmem_gh : gh.symm q' ∈ Metric.ball
          (⟨0, mem_ball_zero_iff.mpr (by simp [Real.sqrt_pos.mpr C.mu_pos])⟩ :
            Metric.ball (0 : OrthVec x.1.val (H8_B_self_neg C.hpp x.1)) (Real.sqrt (mu C.p))) ρ := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]; exact hnorm
      have hres := hρ_sub hmem_gh
      change gh (gh.symm q') ∈ V_src ∩ e.target at hres
      rwa [gh.apply_symm_apply] at hres
    refine ⟨e, r, hr_pos, hx_src, he_eq, fun z hz => ?_, fun q' hq' => (hball_in q' hq').2⟩
    have hzV : z.1 ∈ V_src := (hball_in z.1 (by linarith)).1
    have : z ∈ (Subtype.val : C.DH → H8 C.p) ⁻¹' V_src := hzV
    rwa [hVsrc_eq] at this
  choose e_ch r_ch hr_pos he_src he_eq he_ball_src he_ball_tgt using hchart
  obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : C.DH => {z : C.DH | dH C.p x.1 z.1 < r_ch x})
    (fun x => isOpen_lt ((dH_continuous C.hpp).comp (continuous_const.prodMk continuous_subtype_val)) continuous_const)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, by change dH C.p x.1 x.1 < r_ch x; rw [dH_self C.hpp]; exact hr_pos x⟩)
  classical
  let ε : ℝ := if ht : t.Nonempty then min 1 (t.inf' ht r_ch) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with ht
    · exact lt_min zero_lt_one ((Finset.lt_inf'_iff ht).mpr fun x _ => hr_pos x)
    · exact zero_lt_one
  refine ⟨ε, hε_pos, fun y hyR => ?_⟩
  obtain ⟨⟨γ, x⟩, rfl⟩ := Quotient.exists_rep y
  have hxK : x ∈ K := hyR
  have hx_cov := ht_cov hxK
  simp only [Set.mem_iUnion] at hx_cov
  obtain ⟨x₀, hx₀t, hx_near⟩ := hx_cov
  have hε_le : ε ≤ r_ch x₀ := by
    have ht : t.Nonempty := ⟨x₀, hx₀t⟩
    dsimp only [ε]; rw [dif_pos ht]
    exact le_trans (min_le_right _ _) (Finset.inf'_le r_ch hx₀t)
  have hmk1_src : C.mkY 1 x ∈ (e_ch x₀).source := he_ball_src x₀ x hx_near
  let sec : H8 C.p → C.Ytilde := fun q' => C.leftAct γ ((e_ch x₀).symm (C.actΓ γ⁻¹ q'))
  have hmaps : ∀ q' : H8 C.p, dH C.p (C.devMap (C.mkY γ x)) q' < ε → C.actΓ γ⁻¹ q' ∈ (e_ch x₀).target := by
    intro q' hq'
    apply he_ball_tgt x₀
    have hd1 : dH C.p x.1 (C.actΓ γ⁻¹ q') < ε := by
      have h1 : dH C.p (C.actΓ γ x.1) q' < ε := hq'
      have h2 := C.dH_actΓ γ⁻¹ (C.actΓ γ x.1) q'
      rw [C.actΓ_inv_apply] at h2; linarith
    have hd2 := dH_triangle C.hpp x₀.1 x.1 (C.actΓ γ⁻¹ q')
    change dH C.p x₀.1 x.1 < r_ch x₀ at hx_near
    linarith
  refine ⟨sec, ?_, ?_, ?_⟩
  · refine (C.leftAct γ).continuous.comp_continuousOn ?_
    exact (e_ch x₀).continuousOn_invFun.comp (C.actΓ_continuous γ⁻¹).continuousOn (fun q' hq' => hmaps q' hq')
  · change C.leftAct γ ((e_ch x₀).symm (C.actΓ γ⁻¹ (C.devMap (C.mkY γ x)))) = C.mkY γ x
    rw [devMap_mkY, C.actΓ_inv_apply]
    have h1 : x.1 = (e_ch x₀) (C.mkY 1 x) := by rw [he_eq x₀ hmk1_src, devMap_mkY, C.actΓ_one]
    rw [h1, (e_ch x₀).left_inv hmk1_src]
    change C.mkY (γ * 1) x = C.mkY γ x; rw [mul_one]
  · intro q' hq'
    dsimp only [sec]
    rw [C.devMap_leftAct]
    have htgt := hmaps q' hq'
    have hsrc : (e_ch x₀).symm (C.actΓ γ⁻¹ q') ∈ (e_ch x₀).source := (e_ch x₀).map_target htgt
    rw [← he_eq x₀ hsrc, (e_ch x₀).right_inv htgt, C.actΓ_apply_inv]

/-- Uniqueness of continuous path lifts with the same starting point and same `devMap`-projection. -/
lemma eq_of_lift_eq_zero {α₁ α₂ : I → C.Ytilde} (h₁ : Continuous α₁) (h₂ : Continuous α₂)
    (h0 : α₁ 0 = α₂ 0) (hdev : ∀ t : I, C.devMap (α₁ t) = C.devMap (α₂ t)) :
    α₁ = α₂ := by
  let U : Set I := {t : I | α₁ t = α₂ t}
  have hclopen : IsClopen U := by
    refine ⟨isClosed_eq h₁ h₂, ?_⟩
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨e, he_src, he_eq⟩ := C.isLocalHomeomorph_devMap (α₁ t)
    refine ⟨α₁ ⁻¹' e.source ∩ α₂ ⁻¹' e.source, fun s hs => ?_,
      (e.open_source.preimage h₁).inter (e.open_source.preimage h₂),
      ⟨he_src, show α₂ t ∈ e.source from (ht : α₁ t = α₂ t) ▸ he_src⟩⟩
    exact e.injOn hs.1 hs.2 (by rw [he_eq hs.1, he_eq hs.2, hdev s])
  have huniv : U = Set.univ := hclopen.eq_univ ⟨0, h0⟩
  funext t; exact show t ∈ U from huniv.symm ▸ Set.mem_univ t

/-- **Radial Geodesic Lifting**: every `q ∈ ℍ⁸` admits a continuous lift `α : I → Ỹ` of the
hyperbolic geodesic `t ↦ geodH base q t` starting at `C.mkY 1 C.pDH`. -/
lemma exists_radial_lift (q : H8 C.p) :
    ∃ α : I → C.Ytilde, Continuous α ∧ α 0 = C.mkY 1 C.pDH ∧
      ∀ t : I, C.devMap (α t) = geodH C.p C.hpp (baseH8 C.p C.hpp) q (t : ℝ) := by
  let base := baseH8 C.p C.hpp
  set L := dH C.p base q
  obtain ⟨ε, hε_pos, hsec⟩ := C.exists_uniform_local_section (L + 1)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (L / ε)
  let M : ℕ := max N 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hstep_lt : L / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hM_real]
    have h1 : L < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN_gt
    have h2 : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left N 1)
    nlinarith
  -- Construct by induction on `k ≤ M` a continuous lift `α_k` of `t ↦ geodH base q (min t (k / M))`!
  have hind : ∀ k ≤ M, ∃ α : I → C.Ytilde, Continuous α ∧ α 0 = C.mkY 1 C.pDH ∧
      ∀ t : I, C.devMap (α t) = geodH C.p C.hpp base q (min (t : ℝ) ((k : ℝ) / M)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => C.mkY 1 C.pDH, continuous_const, rfl, fun t => ?_⟩
      have hmin : min (t : ℝ) ((0 : ℕ) / (M : ℝ)) = 0 := by simp [t.2.1]
      rw [hmin, geodH_zero, devMap_mkY, C.actΓ_one]; rfl
    | succ k ih =>
      intro hkM
      obtain ⟨α, hα_cont, hα0, hα_dev⟩ := ih (Nat.le_of_lt hkM)
      let tkVal : ℝ := (k : ℝ) / M
      have htk_mem : tkVal ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hM_real.le, (div_le_one hM_real).mpr (Nat.cast_le.mpr (Nat.le_of_lt hkM))⟩
      let tk : I := ⟨tkVal, htk_mem⟩
      -- Bound `heightMap (α tk) ≤ L + 1` via `heightMap_geodH_lift_le`!
      have hht_le : C.heightMap (α tk) ≤ L + 1 := by
        let β : I → C.Ytilde := fun s => α ⟨tkVal * (s : ℝ),
          ⟨mul_nonneg htk_mem.1 s.2.1, mul_le_one₀ htk_mem.2 s.2.1 s.2.2⟩⟩
        have hβ_cont : Continuous β :=
          hα_cont.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
        have hβ_dev : ∀ s : I, C.devMap (β s) = geodH C.p C.hpp base q (tkVal * (s : ℝ)) := fun s => by
          dsimp only [β]
          rw [hα_dev]
          have hle : tkVal * (s : ℝ) ≤ tkVal := mul_le_of_le_one_right htk_mem.1 s.2.2
          rw [min_eq_left hle]
        have h1 := C.heightMap_geodH_lift_le htk_mem.1 hβ_cont hβ_dev 1
        have hβ0 : β 0 = C.mkY 1 C.pDH := by
          dsimp only [β]; convert hα0; simp
        have hβ1 : β 1 = α tk := by
          dsimp only [β]; congr 1; exact Subtype.ext (by simp [tk])
        rw [hβ1, hβ0, heightMap_mkY] at h1
        have hbase0 : dH C.p (baseH8 C.p C.hpp) C.pDH.1 = 0 := dH_self C.hpp _
        rw [hbase0, zero_add, Set.Icc.coe_one, mul_one] at h1
        have hL0 : 0 ≤ L := dH_nonneg C.hpp _ _
        have hmul_le : L * tkVal ≤ L := mul_le_of_le_one_right hL0 htk_mem.2
        linarith
      obtain ⟨sec, hsec_cont, hsec_at, hsec_dev⟩ := hsec (α tk) hht_le
      have hdev_tk : C.devMap (α tk) = geodH C.p C.hpp base q tkVal := by
        rw [hα_dev tk]; simp [tk, tkVal]
      -- Glue `α` on `t ≤ tkVal` with `sec (geodH base q (min t ((k+1)/M)))` on `t ≥ tkVal`!
      let tk1Val : ℝ := ((k + 1 : ℕ) : ℝ) / M
      let γ : I → H8 C.p := fun t => geodH C.p C.hpp base q (min (max (t : ℝ) tkVal) tk1Val)
      have hγ_cont : Continuous γ :=
        (geodH_continuous_right C.p C.hpp base).comp
          (continuous_const.prodMk ((continuous_subtype_val.max continuous_const).min continuous_const))
      have hγ_near : ∀ t : I, dH C.p (C.devMap (α tk)) (γ t) < ε := fun t => by
        rw [hdev_tk]
        dsimp only [γ]
        rw [dH_geodH]
        have hlo : tkVal ≤ min (max (t : ℝ) tkVal) tk1Val :=
          le_min (le_max_right _ _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le)
        have hhi : min (max (t : ℝ) tkVal) tk1Val ≤ tk1Val := min_le_right _ _
        rw [abs_of_nonneg (by linarith)]
        have hdiff : tk1Val - tkVal = 1 / (M : ℝ) := by
          dsimp only [tk1Val, tkVal]; push_cast; ring
        have hL0 : 0 ≤ L := dH_nonneg C.hpp _ _
        calc (min (max (t : ℝ) tkVal) tk1Val - tkVal) * L
            ≤ (tk1Val - tkVal) * L := mul_le_mul_of_nonneg_right (by linarith) hL0
          _ = L / (M : ℝ) := by rw [hdiff]; ring
          _ < ε := hstep_lt
      let α' : I → C.Ytilde := fun t => if (t : ℝ) ≤ tkVal then α t else sec (γ t)
      have hsecγ_cont : Continuous (fun t : I => sec (γ t)) :=
        hsec_cont.comp_continuous hγ_cont hγ_near
      have hα'_cont : Continuous α' := by
        refine Continuous.if_le hα_cont hsecγ_cont continuous_subtype_val continuous_const ?_
        intro t ht
        have hteq : t = tk := Subtype.ext ht
        subst hteq
        have hγ_tk : γ tk = C.devMap (α tk) := by
          rw [hdev_tk]; dsimp only [γ, tk]
          rw [max_self, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le)]
        rw [hγ_tk, hsec_at]
      refine ⟨α', hα'_cont, ?_, fun t => ?_⟩
      · dsimp only [α']; rw [Set.Icc.coe_zero, if_pos htk_mem.1]; exact hα0
      · dsimp only [α']; split_ifs with hle
        · rw [hα_dev t, min_eq_left hle, min_eq_left (le_trans hle
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_real.le))]
        · push_neg at hle
          rw [hsec_dev (γ t) (hγ_near t)]
          dsimp only [γ]; rw [max_eq_left hle.le]
  obtain ⟨α, hα_cont, hα0, hα_dev⟩ := hind M le_rfl
  refine ⟨α, hα_cont, hα0, fun t => ?_⟩
  rw [hα_dev t, div_self hM_real.ne', min_eq_left t.2.2]

/-- **Global Bijection Theorem**: the developing map `devMap : Ỹ → ℍ⁸` is bijective. -/
theorem devMap_bijective : Function.Bijective C.devMap := by
  let base := baseH8 C.p C.hpp
  let lift : H8 C.p → I → C.Ytilde := fun q => Classical.choose (C.exists_radial_lift q)
  have hlift_cont : ∀ q, Continuous (lift q) := fun q => (Classical.choose_spec (C.exists_radial_lift q)).1
  have hlift_zero : ∀ q, lift q 0 = C.mkY 1 C.pDH := fun q => (Classical.choose_spec (C.exists_radial_lift q)).2.1
  have hlift_dev : ∀ q (t : I), C.devMap (lift q t) = geodH C.p C.hpp base q (t : ℝ) :=
    fun q => (Classical.choose_spec (C.exists_radial_lift q)).2.2
  let s : H8 C.p → C.Ytilde := fun q => lift q 1
  have hs_right : ∀ q, C.devMap (s q) = q := fun q => by
    dsimp only [s]; rw [hlift_dev q 1, Set.Icc.coe_one, geodH_one]
  have hs_base : s base = C.mkY 1 C.pDH := by
    have hconst : lift base = fun _ => C.mkY 1 C.pDH :=
      C.eq_of_lift_eq_zero (hlift_cont base) continuous_const (hlift_zero base) (fun t => by
        rw [hlift_dev base t, geodH_self, devMap_mkY, C.actΓ_one]; rfl)
    exact congrFun hconst 1
  -- Prove `Continuous s` by finite Lebesgue-number subdivision of `lift q₀`!
  have hs_cont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let α₀ := lift q₀
    choose e_t he_src he_eq using fun t : I => C.isLocalHomeomorph_devMap (α₀ t)
    obtain ⟨r_leb, hr_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (Set.univ : Set I))
      (fun t : I => (e_t t).open_source.preimage (hlift_cont q₀))
      (fun t _ => Set.mem_iUnion.mpr ⟨t, he_src t⟩)
    obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / r_leb)
    let M : ℕ := max M0 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M0 1)
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hstep_leb : 1 / (M : ℝ) < r_leb := by
      rw [div_lt_iff₀ hM_real]
      have h1 : 1 < (M0 : ℝ) * r_leb := (div_lt_iff₀ hr_pos).mp hM0
      have h2 : (M0 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left M0 1)
      nlinarith
    -- For each segment `j : Fin M`, pick a single chart `e_j` covering `α₀` on `[j / M, (j + 1) / M]`!
    let J : Fin M → Set I := fun j =>
      {t : I | (j.val : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / M}
    have hchart_j : ∀ j : Fin M, ∃ e : OpenPartialHomeomorph C.Ytilde (H8 C.p),
        (∀ t ∈ J j, α₀ t ∈ e.source) ∧ Set.EqOn e C.devMap e.source := by
      intro j
      let midVal : ℝ := ((j.val : ℝ) + 1 / 2) / M
      have hmid_mem : midVal ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hM_real]
          have : (j.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
          linarith
      let mid : I := ⟨midVal, hmid_mem⟩
      obtain ⟨t_c, hsub⟩ := hleb mid (Set.mem_univ mid)
      refine ⟨e_t t_c, fun t ht => hsub ?_, he_eq t_c⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (j.val : ℝ) / M ≤ (t : ℝ) := ht.1
      have h2 : (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / M := ht.2
      have hcast : ((j.val + 1 : ℕ) : ℝ) / M = (j.val : ℝ) / M + 1 / M := by push_cast; ring
      have hmid' : (mid : ℝ) = (j.val : ℝ) / M + 1 / (2 * M) := by dsimp [mid, midVal]; ring
      have h2M : 1 / (2 * (M : ℝ)) = (1 / 2) * (1 / (M : ℝ)) := by ring
      have hposM : 0 < 1 / (M : ℝ) := by positivity
      constructor <;> linarith
    choose e_j hej_src hej_eq using hchart_j
    -- Tube lemma on each compact segment `J j`: open neighborhood `W_j` of `q₀` where `geodH base q '' J j ⊆ (e_j).target`!
    have htube : ∀ j : Fin M, ∃ W : Set (H8 C.p), IsOpen W ∧ q₀ ∈ W ∧
        ∀ q ∈ W, ∀ t ∈ J j, geodH C.p C.hpp base q (t : ℝ) ∈ (e_j j).target := by
      intro j
      have hJ_comp : IsCompact (J j) :=
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const) |>.isCompact
      have hloc_t : ∀ t ∈ J j, ∃ (U : Set (H8 C.p)) (V : Set I),
          IsOpen U ∧ IsOpen V ∧ q₀ ∈ U ∧ t ∈ V ∧
          ∀ q ∈ U, ∀ s ∈ V, geodH C.p C.hpp base q (s : ℝ) ∈ (e_j j).target := by
        intro t ht
        have hcont_pair : Continuous (fun p : H8 C.p × I => geodH C.p C.hpp base p.1 (p.2 : ℝ)) :=
          (geodH_continuous_right C.p C.hpp base).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        have hmem_tgt : geodH C.p C.hpp base q₀ (t : ℝ) ∈ (e_j j).target := by
          have h1 : (e_j j) (α₀ t) = geodH C.p C.hpp base q₀ (t : ℝ) := by
            rw [hej_eq j (hej_src j t ht)]; exact hlift_dev q₀ t
          rw [← h1]; exact (e_j j).map_source (hej_src j t ht)
        have hopen_pre : IsOpen ((fun p : H8 C.p × I => geodH C.p C.hpp base p.1 (p.2 : ℝ)) ⁻¹' (e_j j).target) :=
          (e_j j).open_target.preimage hcont_pair
        obtain ⟨U, V, hU, hV, hqU, htV, hUV⟩ := isOpen_prod_iff.mp hopen_pre q₀ t hmem_tgt
        exact ⟨U, V, hU, hV, hqU, htV, fun q hq s hs => hUV (show (q, s) ∈ U ×ˢ V from ⟨hq, hs⟩)⟩
      choose U_t V_t hU_open hV_open hqU htV hUV_sub using fun t : J j => hloc_t t.1 t.2
      obtain ⟨F, hF_cov⟩ := hJ_comp.elim_finite_subcover (fun t : J j => V_t t) (fun t => hV_open t)
        (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩)
      refine ⟨⋂ t ∈ F, U_t t, isOpen_biInter_finset fun t _ => hU_open t,
        Set.mem_iInter₂.mpr fun t _ => hqU t, fun q hq s hs => ?_⟩
      have hsF := hF_cov hs
      simp only [Set.mem_iUnion] at hsF
      obtain ⟨t, htF, hsVt⟩ := hsF
      exact hUV_sub t q (Set.mem_iInter₂.mp hq t htF) s hsVt
    choose W_j hWj_open hq0_Wj hWj_tgt using htube
    -- Overlap consistency at each interior knot `t_k = (j + 1) / M` (`j + 1 < M`)!
    have hknot : ∀ (j : Fin M) (hj : j.val + 1 < M), ∃ O : Set (H8 C.p), IsOpen O ∧ q₀ ∈ O ∧
        ∀ q ∈ O,
          (e_j j).symm (geodH C.p C.hpp base q (((j.val + 1 : ℕ) : ℝ) / M)) =
          (e_j ⟨j.val + 1, hj⟩).symm (geodH C.p C.hpp base q (((j.val + 1 : ℕ) : ℝ) / M)) := by
      intro j hj
      let j' : Fin M := ⟨j.val + 1, hj⟩
      let tbVal : ℝ := ((j.val + 1 : ℕ) : ℝ) / M
      have htb_mem : tbVal ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hM_real.le, (div_le_one hM_real).mpr (Nat.cast_le.mpr (Nat.le_of_lt hj))⟩
      let tb : I := ⟨tbVal, htb_mem⟩
      have htb_Jj : tb ∈ J j := ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) hM_real.le, le_rfl⟩
      have htb_Jj' : tb ∈ J j' := ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (j.val + 1)) hM_real.le⟩
      let O_tgt : Set (H8 C.p) := (e_j j).target ∩ (e_j j).symm ⁻¹' ((e_j j).source ∩ (e_j j').source)
      have hOtgt_open : IsOpen O_tgt :=
        (e_j j).continuousOn_invFun.isOpen_inter_preimage (e_j j).open_target
          ((e_j j).open_source.inter (e_j j').open_source)
      have hgeod_tb_cont : Continuous (fun q : H8 C.p => geodH C.p C.hpp base q tbVal) :=
        (geodH_continuous_right C.p C.hpp base).comp (continuous_id.prodMk continuous_const)
      refine ⟨(fun q => geodH C.p C.hpp base q tbVal) ⁻¹' O_tgt, hOtgt_open.preimage hgeod_tb_cont, ?_, ?_⟩
      · have h1 : geodH C.p C.hpp base q₀ tbVal = (e_j j) (α₀ tb) := by
          rw [hej_eq j (hej_src j tb htb_Jj)]; exact (hlift_dev q₀ tb).symm
        change geodH C.p C.hpp base q₀ tbVal ∈ O_tgt
        rw [h1]
        refine ⟨(e_j j).map_source (hej_src j tb htb_Jj), ?_⟩
        change (e_j j).symm ((e_j j) (α₀ tb)) ∈ (e_j j).source ∩ (e_j j').source
        rw [(e_j j).left_inv (hej_src j tb htb_Jj)]
        exact ⟨hej_src j tb htb_Jj, hej_src j' tb htb_Jj'⟩
      · intro q hq
        obtain ⟨htgt, hsymm_in⟩ := hq
        set y' := (e_j j).symm (geodH C.p C.hpp base q tbVal)
        have heq_y' : (e_j j') y' = geodH C.p C.hpp base q tbVal := by
          rw [hej_eq j' hsymm_in.2, ← hej_eq j hsymm_in.1]
          exact (e_j j).right_inv htgt
        rw [← heq_y', (e_j j').left_inv hsymm_in.2]
    classical
    let O_j : Fin M → Set (H8 C.p) := fun j => if hj : j.val + 1 < M then Classical.choose (hknot j hj) else Set.univ
    have hOj_open : ∀ j : Fin M, IsOpen (O_j j) := fun j => by
      dsimp only [O_j]; split_ifs with hj
      · exact (Classical.choose_spec (hknot j hj)).1
      · exact isOpen_univ
    have hq0_Oj : ∀ j : Fin M, q₀ ∈ O_j j := fun j => by
      dsimp only [O_j]; split_ifs with hj
      · exact (Classical.choose_spec (hknot j hj)).2.1
      · trivial
    let W_all : Set (H8 C.p) := (⋂ j : Fin M, W_j j) ∩ (⋂ j : Fin M, O_j j)
    have hWall_open : IsOpen W_all :=
      (isOpen_iInter_of_finite hWj_open).inter (isOpen_iInter_of_finite hOj_open)
    have hq0_Wall : q₀ ∈ W_all :=
      ⟨Set.mem_iInter.mpr hq0_Wj, Set.mem_iInter.mpr hq0_Oj⟩
    -- On `W_all`, `s q = (e_j ⟨M - 1, _⟩).symm q`!
    let jLast : Fin M := ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩
    have hs_eq_last : ∀ q ∈ W_all, s q = (e_j jLast).symm q := by
      intro q hq
      have hqW : ∀ j : Fin M, q ∈ W_j j := fun j => Set.mem_iInter.mp hq.1 j
      have hqO : ∀ j : Fin M, q ∈ O_j j := fun j => Set.mem_iInter.mp hq.2 j
      -- Build piecewise continuous lift `β : I → C.Ytilde` of `geodH base q` using `e_j` on `J j`!
      let segIdx : I → Fin M := fun t => ⟨min (Nat.floor ((M : ℝ) * (t : ℝ))) (M - 1), by omega⟩
      have hseg_mem : ∀ t : I, t ∈ J (segIdx t) := fun t => by
        dsimp only [J, segIdx]
        by_cases htop : (t : ℝ) = 1
        · have hfl : Nat.floor ((M : ℝ) * (t : ℝ)) = M := by rw [htop, mul_one, Nat.floor_natCast]
          have hmin : min (Nat.floor ((M : ℝ) * (t : ℝ))) (M - 1) = M - 1 := by rw [hfl]; omega
          simp only [Set.mem_setOf_eq]
          rw [hmin, htop]
          constructor
          · rw [div_le_one hM_real]; exact_mod_cast Nat.sub_le M 1
          · have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
            rw [hMsub, div_self hM_real.ne']
        · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 htop
          have hMt_lt : (M : ℝ) * (t : ℝ) < (M : ℝ) := by nlinarith
          have hfl_lt : Nat.floor ((M : ℝ) * (t : ℝ)) < M :=
            (Nat.floor_lt (mul_nonneg hM_real.le t.2.1)).mpr hMt_lt
          have hmin : min (Nat.floor ((M : ℝ) * (t : ℝ))) (M - 1) = Nat.floor ((M : ℝ) * (t : ℝ)) := by omega
          simp only [hmin]
          constructor
          · rw [div_le_iff₀ hM_real]; rw [mul_comm (t : ℝ) (M : ℝ)]
            exact Nat.floor_le (mul_nonneg hM_real.le t.2.1)
          · rw [le_div_iff₀ hM_real]; rw [mul_comm (t : ℝ) (M : ℝ)]
            exact (Nat.lt_floor_add_one ((M : ℝ) * (t : ℝ))).le.trans (by push_cast; rfl)
      let β : I → C.Ytilde := fun t => (e_j (segIdx t)).symm (geodH C.p C.hpp base q (t : ℝ))
      -- Show `β` agrees with `(e_j j).symm (geodH base q t)` on ALL of `J j`!
      have hβ_on_J : ∀ (j : Fin M) (t : I), t ∈ J j →
          β t = (e_j j).symm (geodH C.p C.hpp base q (t : ℝ)) := by
        intro j t ht
        dsimp only [β]
        by_cases heq : segIdx t = j
        · rw [heq]
        · -- `t ∈ J (segIdx t) ∩ J j` with `segIdx t ≠ j` forces `t` to be the shared knot!
          have hs_mem := hseg_mem t
          have hcase : (segIdx t).val + 1 = j.val ∨ j.val + 1 = (segIdx t).val := by
            by_contra hnot
            push_neg at hnot
            rcases lt_or_gt_of_ne (fun h => heq (Fin.ext h)) with hlt | hgt
            · have h1 : ((segIdx t).val + 1 : ℕ) < j.val := by omega
              have h2 : (((segIdx t).val + 1 : ℕ) : ℝ) / M < (j.val : ℝ) / M :=
                div_lt_div_of_pos_right (by exact_mod_cast h1) hM_real
              linarith [hs_mem.2, ht.1]
            · have h1 : (j.val + 1 : ℕ) < (segIdx t).val := by omega
              have h2 : ((j.val + 1 : ℕ) : ℝ) / M < ((segIdx t).val : ℝ) / M :=
                div_lt_div_of_pos_right (by exact_mod_cast h1) hM_real
              linarith [ht.2, hs_mem.1]
          rcases hcase with h1 | h1
          · have hltM : (segIdx t).val + 1 < M := h1 ▸ j.isLt
            have ht_eq : (t : ℝ) = (((segIdx t).val + 1 : ℕ) : ℝ) / M := by
              have hle1 := hs_mem.2; have hge1 := ht.1; rw [← h1] at hge1; linarith
            have hk_eq := (Classical.choose_spec (hknot (segIdx t) hltM)).2.2 q
              (by have := hqO (segIdx t); dsimp only [O_j] at this; rwa [dif_pos hltM] at this)
            have hj_eq : (⟨(segIdx t).val + 1, hltM⟩ : Fin M) = j := Fin.ext h1
            rw [ht_eq, hk_eq, hj_eq]
          · have hltM : j.val + 1 < M := h1 ▸ (segIdx t).isLt
            have ht_eq : (t : ℝ) = ((j.val + 1 : ℕ) : ℝ) / M := by
              have hle1 := ht.2; have hge1 := hs_mem.1; rw [← h1] at hge1; linarith
            have hk_eq := (Classical.choose_spec (hknot j hltM)).2.2 q
              (by have := hqO j; dsimp only [O_j] at this; rwa [dif_pos hltM] at this)
            have hj_eq : (⟨j.val + 1, hltM⟩ : Fin M) = segIdx t := Fin.ext h1
            rw [ht_eq, ← hj_eq, ← hk_eq]
      -- Continuity of `β`: continuous on each closed interval `J j`, and `⋃ j, J j = Set.univ`!
      have hβ_cont : Continuous β := by
        rw [continuous_iff_isClosed]
        intro K hK
        have hunion : β ⁻¹' K = ⋃ j : Fin M, (J j ∩ β ⁻¹' K) := by
          ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun h => ⟨segIdx t, hseg_mem t, h⟩, fun ⟨_, _, h⟩ => h⟩
        rw [hunion]
        refine isClosed_iUnion_of_finite fun j => ?_
        have hJ_cl : IsClosed (J j) :=
          (isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)
        have hcont_j : ContinuousOn β (J j) := by
          have hcont_raw : ContinuousOn (fun t : I => (e_j j).symm (geodH C.p C.hpp base q (t : ℝ))) (J j) :=
            (e_j j).continuousOn_invFun.comp
              ((geodH_continuous_right C.p C.hpp base).comp (continuous_const.prodMk continuous_subtype_val)).continuousOn
              (fun t ht => hWj_tgt j q (hqW j) t ht)
          exact hcont_raw.congr fun t ht => hβ_on_J j t ht
        exact hcont_j.preimage_isClosed_of_isClosed hJ_cl hK
      have hβ_zero : β 0 = C.mkY 1 C.pDH := by
        have h0J : (0 : I) ∈ J ⟨0, hM_pos⟩ := ⟨by simp, by positivity⟩
        rw [hβ_on_J ⟨0, hM_pos⟩ 0 h0J, Set.Icc.coe_zero, geodH_zero]
        have h1 : base = (e_j ⟨0, hM_pos⟩) (C.mkY 1 C.pDH) := by
          rw [hej_eq ⟨0, hM_pos⟩ (by rw [← hlift_zero q₀]; exact hej_src ⟨0, hM_pos⟩ 0 h0J),
            devMap_mkY, C.actΓ_one]; rfl
        rw [h1, (e_j ⟨0, hM_pos⟩).left_inv (by rw [← hlift_zero q₀]; exact hej_src ⟨0, hM_pos⟩ 0 h0J)]
      have hβ_dev : ∀ t : I, C.devMap (β t) = geodH C.p C.hpp base q (t : ℝ) := fun t => by
        dsimp only [β]
        have htgt := hWj_tgt (segIdx t) q (hqW (segIdx t)) t (hseg_mem t)
        have hsrc := (e_j (segIdx t)).map_target htgt
        rw [← hej_eq (segIdx t) hsrc, (e_j (segIdx t)).right_inv htgt]
      have hβ_eq_lift : lift q = β :=
        C.eq_of_lift_eq_zero (hlift_cont q) hβ_cont ((hlift_zero q).trans hβ_zero.symm)
          (fun t => (hlift_dev q t).trans (hβ_dev t).symm)
      have h1J : (1 : I) ∈ J jLast := by
        dsimp only [J, jLast]
        have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
        exact ⟨(div_le_one hM_real).mpr (by exact_mod_cast Nat.sub_le M 1),
          by rw [hMsub, div_self hM_real.ne', Set.Icc.coe_one]⟩
      change lift q 1 = (e_j jLast).symm q
      rw [hβ_eq_lift, hβ_on_J jLast 1 h1J, Set.Icc.coe_one, geodH_one]
    have hcont_last : ContinuousAt (e_j jLast).symm q₀ := by
      have h1J : (1 : I) ∈ J jLast := by
        dsimp only [J, jLast]
        have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
        exact ⟨(div_le_one hM_real).mpr (by exact_mod_cast Nat.sub_le M 1),
          by rw [hMsub, div_self hM_real.ne', Set.Icc.coe_one]⟩
      have hq0_tgt : q₀ ∈ (e_j jLast).target := by
        simpa [geodH_one] using hWj_tgt jLast q₀ (hq0_Wj jLast) 1 h1J
      exact (e_j jLast).continuousOn_invFun.continuousAt ((e_j jLast).open_target.mem_nhds hq0_tgt)
    exact hcont_last.congr (Filter.eventually_of_mem (hWall_open.mem_nhds hq0_Wall) fun q hq => (hs_eq_last q hq).symm)
  -- Show `U = {y : C.Ytilde | s (C.devMap y) = y}` is clopen and nonempty, hence `Set.univ`!
  let U : Set C.Ytilde := {y : C.Ytilde | s (C.devMap y) = y}
  have hclopen : IsClopen U := by
    refine ⟨isClosed_eq (hs_cont.comp C.devMap_continuous) continuous_id, ?_⟩
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨e, hy_src, he_eq⟩ := C.isLocalHomeomorph_devMap y
    refine ⟨e.source ∩ (fun z => s (C.devMap z)) ⁻¹' e.source, fun z hz => ?_,
      e.open_source.inter (e.open_source.preimage (hs_cont.comp C.devMap_continuous)),
      ⟨hy_src, by change s (C.devMap y) ∈ e.source; rw [hy]; exact hy_src⟩⟩
    exact e.injOn hz.2 hz.1 (by rw [he_eq hz.2, he_eq hz.1, hs_right])
  have hy0_U : C.mkY 1 C.pDH ∈ U := by
    change s (C.devMap (C.mkY 1 C.pDH)) = C.mkY 1 C.pDH
    rw [devMap_mkY, C.actΓ_one]; exact hs_base
  haveI : ConnectedSpace C.Ytilde := C.connectedSpace_Ytilde
  have hU_univ : U = Set.univ := hclopen.eq_univ ⟨C.mkY 1 C.pDH, hy0_U⟩
  have hs_left : ∀ y : C.Ytilde, s (C.devMap y) = y := fun y => show y ∈ U from hU_univ.symm ▸ Set.mem_univ y
  exact ⟨Function.LeftInverse.injective hs_left, Function.RightInverse.surjective hs_right⟩

/-- Interior orbit disjointness from bijectivity of `devMap`: any `γ ∈ Γ` sending `p` into the
strict interior of `D` fixes `p` (`applyReal γ pR = pR`). -/
lemma interior_orbit_disjoint (γ : IntOrthGroup G_UA7) (hγ : γ ∈ C.Γ)
    (hstrict : ∀ g ∈ C.G_ret, B_R (applyReal γ C.pR) (bisectorNormal g C.p) < 0) :
    applyReal γ C.pR = C.pR := by
  let γG : C.Gam := ⟨γ, hγ⟩
  let x : C.DH := ⟨C.actΓ γG (baseH8 C.p C.hpp), fun g hg => le_of_lt (hstrict g hg)⟩
  have hdev_eq : C.devMap (C.mkY 1 x) = C.devMap (C.mkY γG C.pDH) := by
    rw [devMap_mkY, devMap_mkY, C.actΓ_one]; rfl
  have hmk_eq : C.mkY 1 x = C.mkY γG C.pDH := C.devMap_bijective.1 hdev_eq
  -- Since `x` has NO active facets, `C.Eqv (1, x) (γG, pDH)` forces `γG ∈ {1, JΓ}`!
  have hpair : ∀ {a b : C.Gam × C.DH}, C.Eqv a b →
      ((∀ g ∈ C.G_ret, B_R a.2.1.val (bisectorNormal g C.p) < 0) →
       (a.1 = 1 ∨ a.1 = C.JΓ) →
       (b.1 = 1 ∨ b.1 = C.JΓ) ∧ ∀ g ∈ C.G_ret, B_R b.2.1.val (bisectorNormal g C.p) < 0) ∧
      ((∀ g ∈ C.G_ret, B_R b.2.1.val (bisectorNormal g C.p) < 0) →
       (b.1 = 1 ∨ b.1 = C.JΓ) →
       (a.1 = 1 ∨ a.1 = C.JΓ) ∧ ∀ g ∈ C.G_ret, B_R a.2.1.val (bisectorNormal g C.p) < 0) := by
    intro a b hab
    induction hab with
    | rel a b hs =>
      cases hs with
      | stab α z =>
        constructor
        · intro hz hα
          refine ⟨?_, fun g hg => ?_⟩
          · rcases hα with rfl | rfl
            · exact Or.inr (one_mul C.JΓ)
            · exact Or.inl C.JΓ_mul_JΓ
          · obtain ⟨gT, hgT, _, hJg⟩ := C.exists_J_partner hg
            change B_R (applyReal C.J_g z.1.val) (bisectorNormal g C.p) < 0
            rw [B_R_applyReal_left, C.J_inv, hJg]; exact hz gT hgT
        · intro hz hα
          refine ⟨?_, fun g hg => ?_⟩
          · rcases hα with h1 | h1
            · right; have := congrArg (· * C.JΓ) h1; simpa [mul_assoc, C.JΓ_mul_JΓ] using this
            · left; have := congrArg (· * C.JΓ) h1; simpa [mul_assoc, C.JΓ_mul_JΓ] using this
          · obtain ⟨gT, hgT, _, hJg⟩ := C.exists_J_partner hg
            have h1 := hz gT hgT
            change B_R (applyReal C.J_g z.1.val) (bisectorNormal gT C.p) < 0 at h1
            rw [B_R_applyReal_left, C.J_inv, ← hJg, ← applyReal_mul, C.J_mul_J, applyReal_one] at h1
            exact h1
      | side α z g hg hfx =>
        constructor
        · intro hz _; exact absurd hfx (ne_of_lt (hz g hg))
        · intro hz _
          obtain ⟨g', hg', _, _, hiff⟩ := C.exists_side_partner hg
          have hfx' : B_R (C.sideMap g hg z hfx).1.val (bisectorNormal g' C.p) = 0 :=
            ((hiff z.1.val).mp ⟨C.inDirichletPoly_of_DH z, hfx⟩).2
          exact absurd hfx' (ne_of_lt (hz g' hg'))
    | refl _ => exact ⟨fun h1 h2 => ⟨h2, h1⟩, fun h1 h2 => ⟨h2, h1⟩⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨fun h1 h2 => let r := ih1.1 h1 h2; ih2.1 r.2 r.1,
             fun h1 h2 => let r := ih2.2 h1 h2; ih1.2 r.2 r.1⟩
  have hmem := ((hpair (Quotient.exact hmk_eq)).1 hstrict (Or.inl rfl)).1
  rcases hmem with h1 | hJ
  · have : γ = 1 := congrArg Subtype.val h1
    rw [this, applyReal_one]
  · have : γ = C.J_g := congrArg Subtype.val hJ
    rw [this, C.JpR]

end PoincareCtx

/-! ### 5. Unconditional proof of `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare` -/

/-- **Unconditional Core Proof of `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincareCore`**:
Proves the multi-polyhedron Poincaré theorem for any streamlined `PoincareDirichletCertCore`. -/
theorem epsteinPetronioPoincareCore_proved :
    HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincareCore := by
  intro _ X_g J_g p ξ hJ2 hpp hJp hJfix hXp _ hcert
  obtain ⟨cert⟩ := hcert
  let C : PoincareCtx :=
    { X_g := X_g, J_g := J_g, p := p, ξ := ξ,
      hJ2 := hJ2, hpp := hpp, hJp := hJp, hJfix := hJfix, hXp := hXp, cert := cert }
  exact index_eq_zero_of_interior_orbit_disjoint hpp cert (fun γ hγ hstrict =>
    C.interior_orbit_disjoint γ hγ hstrict)

/-- **Unconditional Proof of `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare`**:
Discharges the final remaining external literature hypothesis in `HGM-Project`. -/
theorem epsteinPetronioPoincare_proved :
    HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare := by
  intro hCox X_g J_g p ξ hJ2 hpp hJp hJfix hXp hMod3 hcert
  obtain ⟨cert⟩ := hcert
  exact epsteinPetronioPoincareCore_proved hCox X_g J_g p ξ hJ2 hpp hJp hJfix hXp hMod3 ⟨cert.toCore⟩

end HGM.Lorentzian.PoincarePolyhedron
