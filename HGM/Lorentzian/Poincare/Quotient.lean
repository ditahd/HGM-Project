import HGM.Lorentzian.Poincare.Geometry
import HGM.Core.Hyperbolic.SphereSimplyConnected
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Unconditional Proof of `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare`

This module proves `HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare` unconditionally
via the balanced quotient tiling space `Ỹ = Quot (~)` on `Γ × D_H` and its developing map
`devMap : Ỹ → ℍ⁸`, bypassing hyperbolic volume/measure theory via the collar-thinness
reduction (`index_eq_zero_of_interior_orbit_disjoint`):

1. **Exact involution `J_g`, facet pairings, and interior preservation (`Section 1`)**:
   Establishes `J_g(x) = (2 B_R(x, p) / B_R(p, p)) p - x`, future-sheet preservation by `Γ`,
   linear independence of distinct retained bisector normals, involutive mod-`K` facet
   pairings `F_g ↔ F_{g'}`, path-connectedness of `D_H`, and algebraic preservation of
   unique-facet interiors (`unique_facet_preserved`).
2. **Balanced quotient `Ỹ`, saturated open stars, and Hausdorffness (`Section 2`)**:
   Constructs `Ỹ = Quot (EqvGen Step)`, continuous `devMap : Ỹ → ℍ⁸`, `heightMap : Ỹ → ℝ`,
   left `Γ`-action, `ConnectedSpace Ỹ`, finiteness of `cellSet y`, saturated open/compact
   stars `StarOpen y δ` / `StarCl y δ`, and `T2Space Ỹ`.
3. **Local homeomorphism of `devMap` by induction on active-normal rank `c(y) ∈ {0, …, 8}` (`Section 3`)**:
   - `c = 0, 1`: immediate direct computation;
   - `c = 2`: exact 2D trigonometric wedge tiling from `cert.ridge_classification` and
     `cert.ridge_cycles_single_winding`;
   - `3 ≤ c ≤ 8`: transverse spherical link `LinkSet y δ → S(W_y)` is a local homeomorphism
     from a compact Hausdorff connected nonempty space onto the simply-connected sphere
     `S^{c-1}` (`c ≥ 3`), hence a homeomorphism by `SphereSimplyConnected`, lifting to
     `IsLocalHomeomorphAt devMap y` via orthogonal decomposition `OrthVec q = W_y ⊕ W_y^⊥`.
4. **Global bijection of `devMap` via radial geodesic lifting (`Section 4`)**:
   Proves local 1-Lipschitz height growth along geodesic lifts, uniform local-section radius
   on sublevel sets `{heightMap ≤ R}` via compactness + `Γ`-equivariance, global continuous
   section `s : ℍ⁸ → Ỹ`, and clopenness $\implies$ `Function.Bijective devMap`.
5. **Unconditional `EpsteinPetronioPoincare` (`Section 5`)**:
   Deduces interior orbit disjointness from bijectivity of `devMap` and invokes
   `index_eq_zero_of_interior_orbit_disjoint` to conclude `Γ.index = 0`.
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

/-- General bilinear pairing formula under `gnomMap` (without assuming `B_R q r = 0`). -/
lemma B_R_gnomMap_general {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q : H8 p)
    (v : OrthVec q.val (H8_B_self_neg hpp q)) (hv : ‖v‖ < Real.sqrt (mu p)) (r : Fin 9 → ℝ) :
    B_R (gnomMap p hpp q v hv).val r =
      (Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)) * (B_R q.val r + B_R v.val r) := by
  change B_R ((Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)) • (q.val + v.val)) r = _
  rw [B_R_smul_left, B_R_add_left]

/-! ### 1. Context, exact `J_g` formula, facet pairings, and `unique_facet_preserved` -/

/-- Bundled hypotheses of `EpsteinPetronioPoincare`. -/
structure PoincareCtx where
  X_g : IntOrthGroup G_UA7
  J_g : IntOrthGroup G_UA7
  p : Fin 9 → ℤ
  ξ : Fin 9 → ℤ
  hJ2 : J_g ^ 2 = 1
  hpp : B_Z p p < 0
  hJp : J_g.val (castVec ℚ p) = castVec ℚ p
  hJfix : ∀ v : Fin 9 → ℝ, applyReal J_g v = v → ∃ c : ℝ, v = c • castR p
  hXp : B_R (castR p) (applyReal X_g (castR p)) < 0
  cert : PoincareDirichletCertCore X_g J_g p ξ

namespace PoincareCtx

variable (C : PoincareCtx)

abbrev pR : Fin 9 → ℝ := castR C.p

abbrev G_ret : List (IntOrthGroup G_UA7) := C.cert.retained_facets

lemma Bpp_neg : B_R C.pR C.pR < 0 := by
  rw [pR, B_R_cast]; exact_mod_cast C.hpp

lemma mu_pos : 0 < mu C.p := PoincareGeometry.mu_pos C.hpp

lemma JpR : applyReal C.J_g C.pR = C.pR := by
  rw [pR, ← castQ_castVec, applyReal_castQ, C.hJp, castQ_castVec]

lemma J_mul_J : C.J_g * C.J_g = 1 := by
  simpa [sq] using C.hJ2

lemma J_inv : C.J_g⁻¹ = C.J_g := by
  rw [inv_eq_iff_mul_eq_one, C.J_mul_J]

lemma J_formula (x : Fin 9 → ℝ) :
    applyReal C.J_g x = (2 * B_R x C.pR / B_R C.pR C.pR) • C.pR - x := by
  let u : Fin 9 → ℝ := x + applyReal C.J_g x
  have hu_fix : applyReal C.J_g u = u := by
    dsimp only [u]
    rw [applyReal_add, ← applyReal_mul, C.J_mul_J, applyReal_one, add_comm]
  obtain ⟨c, hc⟩ := C.hJfix u hu_fix
  have hpair : B_R u C.pR = c * B_R C.pR C.pR := by rw [hc, B_R_smul_left]
  have hpair' : B_R u C.pR = 2 * B_R x C.pR := by
    dsimp only [u]
    rw [B_R_add_left]
    have h1 : B_R (applyReal C.J_g x) C.pR = B_R x C.pR := by
      conv_lhs => rw [← C.JpR]
      exact B_R_applyReal C.J_g x C.pR
    linarith
  have hc_eq : c = 2 * B_R x C.pR / B_R C.pR C.pR := by
    rw [eq_div_iff C.Bpp_neg.ne]; linarith
  have hux : applyReal C.J_g x = u - x := by dsimp only [u]; abel
  rw [hux, hc, hc_eq]

/-- Subgroup `Γ = ⟨J_g, X_g⟩ ≤ O(U ⊕ A_7)`. -/
def Γ : Subgroup (IntOrthGroup G_UA7) :=
  Subgroup.closure ({C.J_g, C.X_g} : Set (IntOrthGroup G_UA7))

/-- Discrete copy of `Γ` used as the left factor of `Γ × D_H`. -/
def Gam : Type := C.Γ

instance : Group C.Gam := inferInstanceAs (Group C.Γ)
instance : TopologicalSpace C.Gam := ⊥
instance : DiscreteTopology C.Gam := ⟨rfl⟩

def JΓ : C.Gam := ⟨C.J_g, Subgroup.subset_closure (Set.mem_insert _ _)⟩

def XΓ : C.Gam := ⟨C.X_g, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

def facetΓ (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret) : C.Gam :=
  ⟨g, C.cert.facets_mem g hg⟩

lemma JΓ_mul_JΓ : C.JΓ * C.JΓ = 1 := Subtype.ext C.J_mul_J

lemma JΓ_inv : C.JΓ⁻¹ = C.JΓ := by
  rw [inv_eq_iff_mul_eq_one, C.JΓ_mul_JΓ]

lemma gamma_preserves_future (γ : IntOrthGroup G_UA7) (hγ : γ ∈ C.Γ) :
    B_R (applyReal γ C.pR) C.pR < 0 := by
  refine Subgroup.closure_induction (p := fun g _ => B_R (applyReal g C.pR) C.pR < 0)
    ?_ ?_ ?_ ?_ hγ
  · rintro g (rfl | rfl)
    · rw [C.JpR]; exact C.Bpp_neg
    · rw [B_R_symm]; exact C.hXp
  · dsimp only; rw [applyReal_one]; exact C.Bpp_neg
  · intro g₁ g₂ _ _ h₁ h₂
    rw [applyReal_mul]
    have hq : B_R (applyReal g₁ C.pR) (applyReal g₁ C.pR) < 0 := by
      rw [B_R_applyReal]; exact C.Bpp_neg
    have hx : B_R (applyReal g₁ (applyReal g₂ C.pR)) (applyReal g₁ (applyReal g₂ C.pR)) < 0 := by
      rw [B_R_applyReal, B_R_applyReal]; exact C.Bpp_neg
    have hxq : B_R (applyReal g₁ (applyReal g₂ C.pR)) (applyReal g₁ C.pR) < 0 := by
      rw [B_R_applyReal]; exact h₂
    have hyq : B_R C.pR (applyReal g₁ C.pR) < 0 := by rw [B_R_symm]; exact h₁
    exact reverse_cauchy_schwarz hq hx hxq (le_of_lt C.Bpp_neg) hyq
  · intro g _ hg
    rw [B_R_applyReal_left, inv_inv, B_R_symm]; exact hg

lemma gamma_preserves_sheet (γ : C.Gam) (x : H8 C.p) :
    B_R (applyReal γ.1 x.val) C.pR < 0 := by
  have hq : B_R (applyReal γ.1 C.pR) (applyReal γ.1 C.pR) < 0 := by
    rw [B_R_applyReal]; exact C.Bpp_neg
  have hx : B_R (applyReal γ.1 x.val) (applyReal γ.1 x.val) < 0 := by
    rw [B_R_applyReal]; exact H8_B_self_neg C.hpp x
  have hxq : B_R (applyReal γ.1 x.val) (applyReal γ.1 C.pR) < 0 := by
    rw [B_R_applyReal]; exact x.2.2
  have hyq : B_R C.pR (applyReal γ.1 C.pR) < 0 := by
    rw [B_R_symm]; exact C.gamma_preserves_future γ.1 γ.2
  exact reverse_cauchy_schwarz hq hx hxq (le_of_lt C.Bpp_neg) hyq

/-- Action of `γ : C.Gam` on the future hyperboloid `H8 C.p`. -/
def actΓ (γ : C.Gam) (x : H8 C.p) : H8 C.p :=
  ⟨applyReal γ.1 x.val, by rw [B_R_applyReal]; exact x.2.1, C.gamma_preserves_sheet γ x⟩

@[simp] lemma actΓ_val (γ : C.Gam) (x : H8 C.p) : (C.actΓ γ x).val = applyReal γ.1 x.val := rfl

lemma actΓ_one (x : H8 C.p) : C.actΓ 1 x = x := Subtype.ext (applyReal_one x.val)

lemma actΓ_mul (γ₁ γ₂ : C.Gam) (x : H8 C.p) : C.actΓ (γ₁ * γ₂) x = C.actΓ γ₁ (C.actΓ γ₂ x) :=
  Subtype.ext (applyReal_mul γ₁.1 γ₂.1 x.val)

lemma actΓ_inv_apply (γ : C.Gam) (x : H8 C.p) : C.actΓ γ⁻¹ (C.actΓ γ x) = x := by
  rw [← C.actΓ_mul, inv_mul_cancel, C.actΓ_one]

lemma actΓ_apply_inv (γ : C.Gam) (x : H8 C.p) : C.actΓ γ (C.actΓ γ⁻¹ x) = x := by
  rw [← C.actΓ_mul, mul_inv_cancel, C.actΓ_one]

lemma dH_actΓ (γ : C.Gam) (x y : H8 C.p) : dH C.p (C.actΓ γ x) (C.actΓ γ y) = dH C.p x y := by
  unfold dH; simp only [actΓ_val, B_R_applyReal]

lemma actΓ_continuous (γ : C.Gam) : Continuous (C.actΓ γ) :=
  (applyReal_continuous γ.1 |>.comp continuous_subtype_val).subtype_mk _

lemma bisectorNormal_norm_pos {g : IntOrthGroup G_UA7} (hg : g ∈ C.G_ret) :
    0 < B_R (bisectorNormal g C.p) (bisectorNormal g C.p) := by
  rw [bisectorNormal_eq, B_R_sub_left, B_R_sub_right, B_R_sub_right, B_R_applyReal,
    B_R_symm (applyReal g C.pR) C.pR]
  have hf : B_R C.pR (applyReal g C.pR) < B_R C.pR C.pR := by
    have h := C.cert.facets_future g hg
    have heq : (fun i => (g.val (castVec ℚ C.p) i : ℝ)) = applyReal g C.pR := by
      rw [pR, ← castQ_castVec, applyReal_castQ]; rfl
    rwa [heq] at h
  linarith

lemma B_R_pR_bisectorNormal_neg {g : IntOrthGroup G_UA7} (hg : g ∈ C.G_ret) :
    B_R C.pR (bisectorNormal g C.p) < 0 := by
  rw [bisectorNormal_eq, B_R_sub_right]
  have hf : B_R C.pR (applyReal g C.pR) < B_R C.pR C.pR := by
    have h := C.cert.facets_future g hg
    have heq : (fun i => (g.val (castVec ℚ C.p) i : ℝ)) = applyReal g C.pR := by
      rw [pR, ← castQ_castVec, applyReal_castQ]; rfl
    rwa [heq] at h
  linarith

/-- Distinct retained facets have linearly independent bisector normals. -/
lemma bisectorNormal_not_collinear {g₁ g₂ : IntOrthGroup G_UA7}
    (hg₁ : g₁ ∈ C.G_ret) (hg₂ : g₂ ∈ C.G_ret) (hne : g₁ ≠ g₂) (c : ℝ) :
    bisectorNormal g₂ C.p ≠ c • bisectorNormal g₁ C.p := by
  intro heq
  obtain ⟨w, _, _, hw1, hw_rest⟩ := C.cert.genuine_facets g₁ hg₁
  have hw2 : B_R (castQ w) (bisectorNormal g₂ C.p) < 0 := hw_rest g₂ hg₂ hne.symm
  rw [heq, B_R_smul_right, hw1, mul_zero] at hw2
  exact lt_irrefl 0 hw2

lemma bisectorNormal_inj {g₁ g₂ : IntOrthGroup G_UA7}
    (hg₁ : g₁ ∈ C.G_ret) (hg₂ : g₂ ∈ C.G_ret)
    (heq : bisectorNormal g₁ C.p = bisectorNormal g₂ C.p) : g₁ = g₂ := by
  by_contra hne
  exact C.bisectorNormal_not_collinear hg₁ hg₂ hne 1 (by simpa using heq.symm)

/-- `J_g`-equivariance of retained bisector normals. -/
lemma exists_J_partner {g : IntOrthGroup G_UA7} (hg : g ∈ C.G_ret) :
    ∃ gT ∈ C.G_ret, (gT⁻¹ * C.J_g * g = 1 ∨ gT⁻¹ * C.J_g * g = C.J_g) ∧
      applyReal C.J_g (bisectorNormal g C.p) = bisectorNormal gT C.p := by
  obtain ⟨gT, hgT, hk⟩ := C.cert.facet_pairings_and_gen.2.1 g hg
  refine ⟨gT, hgT, hk, ?_⟩
  rw [bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, C.JpR, ← applyReal_mul]
  have hmul : C.J_g * g = gT ∨ C.J_g * g = gT * C.J_g := by
    rcases hk with h1 | hJ
    · left; have := congrArg (gT * ·) h1; simpa [mul_assoc] using this
    · right; have := congrArg (gT * ·) hJ; simpa [mul_assoc] using this
  rcases hmul with h1 | hJ
  · rw [h1]
  · rw [hJ, applyReal_mul, C.JpR]

/-- Involutive mod-`K` side-pairing of retained facets (`F_g ↔ F_{g'}`). -/
lemma exists_side_partner {g : IntOrthGroup G_UA7} (hg : g ∈ C.G_ret) :
    ∃ g' ∈ C.G_ret, (g'⁻¹ * g⁻¹ = 1 ∨ g'⁻¹ * g⁻¹ = C.J_g) ∧
      applyReal g⁻¹ (bisectorNormal g C.p) = -bisectorNormal g' C.p ∧
      (∀ x : Fin 9 → ℝ, onFacet C.G_ret C.p g x ↔ onFacet C.G_ret C.p g' (applyReal g⁻¹ x)) := by
  obtain ⟨g', hg', hk, hfwd⟩ := C.cert.facet_pairings_and_gen.1 g hg
  have hnorm : applyReal g⁻¹ (bisectorNormal g C.p) = -bisectorNormal g' C.p := by
    rw [bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, applyReal_inv_apply]
    have hginv : g⁻¹ = g' ∨ g⁻¹ = g' * C.J_g := by
      rcases hk with h1 | hJ
      · left; have := congrArg (g' * ·) h1; simpa [mul_assoc] using this
      · right; have := congrArg (g' * ·) hJ; simpa [mul_assoc] using this
    have hgp : applyReal g⁻¹ C.pR = applyReal g' C.pR := by
      rcases hginv with h1 | hJ
      · rw [h1]
      · rw [hJ, applyReal_mul, C.JpR]
    rw [hgp]; abel
  -- Show reverse inclusion `onFacet g' (g⁻¹ x) → onFacet g x`
  have hrev : ∀ x : Fin 9 → ℝ, onFacet C.G_ret C.p g' (applyReal g⁻¹ x) → onFacet C.G_ret C.p g x := by
    intro x hx'
    obtain ⟨g'', hg'', hk'', hfwd'⟩ := C.cert.facet_pairings_and_gen.1 g' hg'
    have hx'' : onFacet C.G_ret C.p g'' (applyReal g'⁻¹ (applyReal g⁻¹ x)) := hfwd' _ hx'
    -- `g'⁻¹ * g⁻¹ ∈ {1, J_g}`!
    rcases hk with h1 | hJ
    · have heq : applyReal g'⁻¹ (applyReal g⁻¹ x) = x := by
        rw [← applyReal_mul, h1, applyReal_one]
      rw [heq] at hx''
      refine ⟨hx''.1, ?_⟩
      have h0 := hx'.2
      rw [← B_R_applyReal g (applyReal g⁻¹ x) (bisectorNormal g' C.p), applyReal_apply_inv] at h0
      have hgn : applyReal g (bisectorNormal g' C.p) = -bisectorNormal g C.p := by
        have := congrArg (applyReal g) hnorm
        rw [applyReal_apply_inv, applyReal_neg] at this
        have := congrArg Neg.neg this; simpa using this.symm
      rw [hgn, B_R_neg_right, neg_eq_zero] at h0
      exact h0
    · have heq : applyReal g'⁻¹ (applyReal g⁻¹ x) = applyReal C.J_g x := by
        rw [← applyReal_mul, hJ]
      rw [heq] at hx''
      -- `J_g x ∈ D ⇒ x ∈ D` by `exists_J_partner`!
      have hxD : inDirichletPoly C.G_ret C.p x := by
        refine ⟨by rw [← B_R_applyReal C.J_g]; exact hx''.1.1,
          by rw [← B_R_applyReal C.J_g, C.JpR]; exact hx''.1.2.1, ?_⟩
        intro h hh
        obtain ⟨hT, hhT, _, hJh⟩ := C.exists_J_partner hh
        rw [← B_R_applyReal C.J_g, hJh]
        exact hx''.1.2.2 hT hhT
      refine ⟨hxD, ?_⟩
      have h0 := hx'.2
      rw [← B_R_applyReal g (applyReal g⁻¹ x) (bisectorNormal g' C.p), applyReal_apply_inv] at h0
      have hgn : applyReal g (bisectorNormal g' C.p) = -bisectorNormal g C.p := by
        have := congrArg (applyReal g) hnorm
        rw [applyReal_apply_inv, applyReal_neg] at this
        have := congrArg Neg.neg this; simpa using this.symm
      rw [hgn, B_R_neg_right, neg_eq_zero] at h0
      exact h0
  exact ⟨g', hg', hk, hnorm, fun x => ⟨hfwd x, hrev x⟩⟩

/-- Closed Dirichlet polyhedron `D_H ⊂ H8 C.p`. -/
def DH : Type :=
  {x : H8 C.p // ∀ h ∈ C.G_ret, B_R x.val (bisectorNormal h C.p) ≤ 0}

instance : TopologicalSpace C.DH := instTopologicalSpaceSubtype
instance : T2Space C.DH := by unfold DH; infer_instance

/-- Basepoint `p` inside `D_H`. -/
def pDH : C.DH :=
  ⟨baseH8 C.p C.hpp, fun _ hh => le_of_lt (C.B_R_pR_bisectorNormal_neg hh)⟩

lemma inDirichletPoly_of_DH (x : C.DH) : inDirichletPoly C.G_ret C.p x.1.val :=
  ⟨H8_B_self_neg C.hpp x.1, x.1.2.2, x.2⟩

/-- Involution `J_g` restricted to `D_H`. -/
def J_DH (x : C.DH) : C.DH :=
  ⟨C.actΓ C.JΓ x.1, fun h hh => by
    obtain ⟨hT, hhT, _, hJh⟩ := C.exists_J_partner hh
    change B_R (applyReal C.J_g x.1.val) (bisectorNormal h C.p) ≤ 0
    rw [B_R_applyReal_left, C.J_inv, hJh]
    exact x.2 hT hhT⟩

lemma J_DH_invol (x : C.DH) : C.J_DH (C.J_DH x) = x := by
  apply Subtype.ext; apply Subtype.ext
  change applyReal C.J_g (applyReal C.J_g x.1.val) = x.1.val
  rw [← applyReal_mul, C.J_mul_J, applyReal_one]

lemma J_DH_continuous : Continuous C.J_DH :=
  ((C.actΓ_continuous C.JΓ).comp continuous_subtype_val).subtype_mk _

lemma J_DH_pDH : C.J_DH C.pDH = C.pDH := by
  apply Subtype.ext; apply Subtype.ext; exact C.JpR

/-- Side-pairing map `x ↦ g⁻¹ x` from `F_g ⊂ D_H` into `D_H`. -/
def sideMap (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret) (x : C.DH)
    (hfx : B_R x.1.val (bisectorNormal g C.p) = 0) : C.DH :=
  ⟨C.actΓ (C.facetΓ g hg)⁻¹ x.1, by
    obtain ⟨g', _, _, _, hiff⟩ := C.exists_side_partner hg
    have hon : onFacet C.G_ret C.p g x.1.val := ⟨C.inDirichletPoly_of_DH x, hfx⟩
    exact ((hiff x.1.val).mp hon).1.2.2⟩

/-- `D_H` is star-shaped toward `pDH`, hence path-connected. -/
lemma DH_isPathConnected : IsPathConnected (Set.univ : Set C.DH) := by
  refine ⟨C.pDH, Set.mem_univ _, fun x _ => ?_⟩
  let q := baseH8 C.p C.hpp
  let e := gnomHomeo C.p C.hpp q
  let v := gnomInv C.p C.hpp q x.1
  have hv_lt : ‖v‖ < Real.sqrt (mu C.p) := gnomInv_norm_lt C.hpp q x.1
  have ht_lt : ∀ t : unitInterval, ‖(t : ℝ) • v‖ < Real.sqrt (mu C.p) := fun t => by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) t.2.2) hv_lt
  have hmem : ∀ t : unitInterval, ∀ h ∈ C.G_ret,
      B_R (e ⟨(t : ℝ) • v, mem_ball_zero_iff.mpr (ht_lt t)⟩).val (bisectorNormal h C.p) ≤ 0 := by
    intro t h hh
    change B_R (gnomMap C.p C.hpp q ((t : ℝ) • v) (ht_lt t)).val (bisectorNormal h C.p) ≤ 0
    rw [B_R_gnomMap_general]
    have hcoeff_pos : 0 < Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖(t : ℝ) • v‖ ^ 2) := by
      have hμ := C.mu_pos
      have hsq : ‖(t : ℝ) • v‖ ^ 2 < mu C.p := by
        have := pow_lt_pow_left₀ (ht_lt t) (norm_nonneg _) (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt hμ.le] at this
      exact div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr (by linarith))
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le ?_
    have h0 : B_R q.val (bisectorNormal h C.p) ≤ 0 := le_of_lt (C.B_R_pR_bisectorNormal_neg hh)
    have h1 : B_R q.val (bisectorNormal h C.p) + B_R v.val (bisectorNormal h C.p) ≤ 0 := by
      have hx_eq := gnomMap_gnomInv C.hpp q x.1
      have hbx : B_R (gnomMap C.p C.hpp q v hv_lt).val (bisectorNormal h C.p) ≤ 0 := by
        rw [hx_eq]; exact x.2 h hh
      rw [B_R_gnomMap_general] at hbx
      have hcp : 0 < Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖v‖ ^ 2) := by
        have hμ := C.mu_pos
        have hsq : ‖v‖ ^ 2 < mu C.p := by
          have := pow_lt_pow_left₀ hv_lt (norm_nonneg _) (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt hμ.le] at this
        exact div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr (by linarith))
      exact nonpos_of_mul_nonpos_right hbx hcp
    rw [OrthVec.smul_val, B_R_smul_left]
    have ht0 := t.2.1; have ht1 := t.2.2
    nlinarith
  let γ : Path C.pDH x :=
    { toFun := fun t => ⟨e ⟨(t : ℝ) • v, mem_ball_zero_iff.mpr (ht_lt t)⟩, hmem t⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact e.continuous.comp ((continuous_subtype_val.smul continuous_const).subtype_mk _)
      source' := by
        apply Subtype.ext
        change gnomMap C.p C.hpp q (((0 : unitInterval) : ℝ) • v) (ht_lt 0) = q
        simp only [Set.Icc.coe_zero, zero_smul]
        exact gnomMap_zero C.hpp q
      target' := by
        apply Subtype.ext
        change gnomMap C.p C.hpp q (((1 : unitInterval) : ℝ) • v) (ht_lt 1) = x.1
        simp only [Set.Icc.coe_one, one_smul]
        exact gnomMap_gnomInv C.hpp q x.1 }
  exact ⟨γ, fun _ => Set.mem_univ _⟩

/-- **Algebraic unique-facet preservation**: if `x ∈ F_g` lies on no other retained wall
`h ≠ g`, then `g⁻¹ x ∈ F_{g'}` lies on no other retained wall `h ≠ g'`. -/
lemma unique_facet_preserved {g g' : IntOrthGroup G_UA7}
    (hg : g ∈ C.G_ret) (hg' : g' ∈ C.G_ret)
    (hnorm : applyReal g⁻¹ (bisectorNormal g C.p) = -bisectorNormal g' C.p)
    (hiff : ∀ x : Fin 9 → ℝ, onFacet C.G_ret C.p g x ↔ onFacet C.G_ret C.p g' (applyReal g⁻¹ x))
    {x : C.DH} (hxg : B_R x.1.val (bisectorNormal g C.p) = 0)
    (huniq : ∀ h ∈ C.G_ret, h ≠ g → B_R x.1.val (bisectorNormal h C.p) < 0)
    {h : IntOrthGroup G_UA7} (hh : h ∈ C.G_ret) (hhne : h ≠ g') :
    B_R (applyReal g⁻¹ x.1.val) (bisectorNormal h C.p) < 0 := by
  have hy_on : onFacet C.G_ret C.p g' (applyReal g⁻¹ x.1.val) :=
    (hiff x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hxg⟩
  have hle : B_R (applyReal g⁻¹ x.1.val) (bisectorNormal h C.p) ≤ 0 := hy_on.1.2.2 h hh
  by_contra hnot
  have hzero : B_R (applyReal g⁻¹ x.1.val) (bisectorNormal h C.p) = 0 := le_antisymm hle (not_lt.mp hnot)
  -- Construct `v ∈ y^⊥` with `B_R v r_{g'} = 0` and `B_R v r_h > 0`!
  let y : H8 C.p := C.actΓ (C.facetΓ g hg)⁻¹ x.1
  have hyy : B_R y.val y.val < 0 := H8_B_self_neg C.hpp y
  let rg' := bisectorNormal g' C.p
  let rh := bisectorNormal h C.p
  have hy_rg' : B_R y.val rg' = 0 := hy_on.2
  have hy_rh : B_R y.val rh = 0 := hzero
  have hrg'_pos : 0 < B_R rg' rg' := C.bisectorNormal_norm_pos hg'
  let v : Fin 9 → ℝ := rh - (B_R rh rg' / B_R rg' rg') • rg'
  have hv_orth : B_R y.val v = 0 := by
    dsimp only [v]; rw [B_R_sub_right, B_R_smul_right, hy_rh, hy_rg', mul_zero, sub_zero]
  have hv_rg' : B_R v rg' = 0 := by
    dsimp only [v]; rw [B_R_sub_left, B_R_smul_left, div_mul_cancel₀ _ hrg'_pos.ne', sub_self]
  have hv_ne : v ≠ 0 := by
    intro h0
    exact C.bisectorNormal_not_collinear hg' hh hhne.symm (B_R rh rg' / B_R rg' rg')
      (sub_eq_zero.mp h0)
  have hv_pos : 0 < B_R v v := B_R_pos_of_orth_timelike hyy hv_orth hv_ne
  have hv_rh : B_R v rh = B_R v v := by
    have : B_R v rh - B_R v v = 0 := by
      dsimp only [v]
      rw [B_R_sub_right, B_R_smul_right, hv_rg', mul_zero, sub_zero, sub_self]
    linarith
  -- Pull back `w = g(v) ∈ x^⊥` with `B_R w r_g = 0`!
  let w : OrthVec x.1.val (H8_B_self_neg C.hpp x.1) :=
    ⟨applyReal g v, by
      rw [← B_R_applyReal g⁻¹, applyReal_inv_apply]; exact hv_orth⟩
  have hw_rg : B_R w.val (bisectorNormal g C.p) = 0 := by
    change B_R (applyReal g v) (bisectorNormal g C.p) = 0
    rw [← B_R_applyReal g⁻¹, applyReal_inv_apply, hnorm, B_R_neg_right, hv_rg', neg_zero]
  -- Pick `t > 0` tiny enough that `gnomMap x (t • w) ∈ F_g`!
  have hμ := C.mu_pos
  have hex_t : ∃ t : ℝ, 0 < t ∧ ‖t • w‖ < Real.sqrt (mu C.p) ∧
      ∀ k ∈ C.G_ret, k ≠ g → B_R x.1.val (bisectorNormal k C.p) + t * B_R w.val (bisectorNormal k C.p) < 0 := by
    classical
    let S : Finset (IntOrthGroup G_UA7) := C.G_ret.toFinset.erase g
    let bound : IntOrthGroup G_UA7 → ℝ := fun k =>
      (-B_R x.1.val (bisectorNormal k C.p)) / (|B_R w.val (bisectorNormal k C.p)| + 1)
    have hbd_pos : ∀ k ∈ S, 0 < bound k := fun k hk => by
      have hk_mem : k ∈ C.G_ret := List.mem_toFinset.mp (Finset.mem_of_mem_erase hk)
      have hk_ne : k ≠ g := Finset.ne_of_mem_erase hk
      exact div_pos (neg_pos.mpr (huniq k hk_mem hk_ne)) (by positivity)
    let t0 : ℝ := Real.sqrt (mu C.p) / (2 * (‖w‖ + 1))
    have ht0_pos : 0 < t0 := div_pos (Real.sqrt_pos.mpr hμ) (by positivity)
    let t : ℝ := if hS : S.Nonempty then min t0 ((S.inf' hS bound) / 2) else t0
    have ht_pos : 0 < t := by
      dsimp only [t]; split_ifs with hS
      · refine lt_min ht0_pos (div_pos ?_ (by norm_num))
        exact (Finset.lt_inf'_iff hS).mpr hbd_pos
      · exact ht0_pos
    have ht_le_t0 : t ≤ t0 := by dsimp only [t]; split_ifs; exact min_le_left _ _; exact le_rfl
    refine ⟨t, ht_pos, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖w‖ ≤ t0 * ‖w‖ := mul_le_mul_of_nonneg_right ht_le_t0 (norm_nonneg w)
        _ < Real.sqrt (mu C.p) := by
          dsimp only [t0]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖w‖ + 1))]
          nlinarith [Real.sqrt_pos.mpr hμ, norm_nonneg w]
    · intro k hk hkne
      have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkne, List.mem_toFinset.mpr hk⟩
      have hS : S.Nonempty := ⟨k, hkS⟩
      have ht_lt_bd : t < bound k := by
        have hle1 : t ≤ (S.inf' hS bound) / 2 := by dsimp only [t]; rw [dif_pos hS]; exact min_le_right _ _
        have hle2 : S.inf' hS bound ≤ bound k := Finset.inf'_le bound hkS
        have hposk := hbd_pos k hkS
        linarith
      have hden : 0 < |B_R w.val (bisectorNormal k C.p)| + 1 := by positivity
      have h1 : t * (|B_R w.val (bisectorNormal k C.p)| + 1) < -B_R x.1.val (bisectorNormal k C.p) :=
        (lt_div_iff₀ hden).mp ht_lt_bd
      have h2 : t * B_R w.val (bisectorNormal k C.p) ≤ t * |B_R w.val (bisectorNormal k C.p)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
      linarith
  obtain ⟨t, ht_pos, htw_lt, htw_neg⟩ := hex_t
  let xt := gnomMap C.p C.hpp x.1 (t • w) htw_lt
  have hcoeff_pos : 0 < Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖t • w‖ ^ 2) := by
    have hsq : ‖t • w‖ ^ 2 < mu C.p := by
      have := pow_lt_pow_left₀ htw_lt (norm_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt hμ.le] at this
    exact div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr (by linarith))
  have hxt_on : onFacet C.G_ret C.p g xt.val := by
    have hxt_g : B_R xt.val (bisectorNormal g C.p) = 0 := by
      rw [B_R_gnomMap_general, OrthVec.smul_val, B_R_smul_left, hxg, hw_rg, mul_zero, add_zero, mul_zero]
    refine ⟨⟨H8_B_self_neg C.hpp xt, xt.2.2, fun k hk => ?_⟩, hxt_g⟩
    by_cases hkg : k = g
    · subst hkg; exact le_of_eq hxt_g
    · rw [B_R_gnomMap_general, OrthVec.smul_val, B_R_smul_left]
      exact le_of_lt (mul_neg_of_pos_of_neg hcoeff_pos (htw_neg k hk hkg))
  have hyt_D : inDirichletPoly C.G_ret C.p (applyReal g⁻¹ xt.val) := ((hiff xt.val).mp hxt_on).1
  have hyt_le : B_R (applyReal g⁻¹ xt.val) rh ≤ 0 := hyt_D.2.2 h hh
  have hyt_val : applyReal g⁻¹ xt.val =
      (Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖t • w‖ ^ 2)) • (y.val + t • v) := by
    change applyReal g⁻¹ ((Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖t • w‖ ^ 2)) • (x.1.val + t • applyReal g v)) = _
    rw [applyReal_smul, applyReal_add, applyReal_smul, applyReal_inv_apply]; rfl
  rw [hyt_val, B_R_smul_left, B_R_add_left, B_R_smul_left, hy_rh, zero_add, hv_rh] at hyt_le
  have hpos : 0 < (Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖t • w‖ ^ 2)) * (t * B_R v v) :=
    mul_pos hcoeff_pos (mul_pos ht_pos hv_pos)
  linarith

/-! ### 2. Balanced quotient `Ỹ`, `devMap`, `heightMap`, saturated stars, and `T2Space Ỹ` -/

/-- Elementary gluing step on `C.Gam × C.DH`: mod-`K` cell-stabilizer or retained side pairing. -/
inductive Step : C.Gam × C.DH → C.Gam × C.DH → Prop
  | stab (γ : C.Gam) (x : C.DH) :
      Step (γ, x) (γ * C.JΓ, C.J_DH x)
  | side (γ : C.Gam) (x : C.DH) (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret)
      (hfx : B_R x.1.val (bisectorNormal g C.p) = 0) :
      Step (γ, x) (γ * C.facetΓ g hg, C.sideMap g hg x hfx)

/-- Equivalence relation generated by `Step`. -/
def Eqv : C.Gam × C.DH → C.Gam × C.DH → Prop :=
  Relation.EqvGen C.Step

/-- Setoid associated to `C.Eqv`. -/
def eqvSetoid : Setoid (C.Gam × C.DH) :=
  Relation.EqvGen.setoid C.Step

/-- Abstract balanced quotient tiling space `Ỹ = (Γ × D_H) / ~`. -/
def Ytilde : Type := Quotient C.eqvSetoid

instance : TopologicalSpace C.Ytilde := instTopologicalSpaceQuotient

def mkY (γ : C.Gam) (x : C.DH) : C.Ytilde := Quotient.mk C.eqvSetoid (γ, x)

lemma mkY_stab (γ : C.Gam) (x : C.DH) : C.mkY γ x = C.mkY (γ * C.JΓ) (C.J_DH x) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Step.stab γ x))

lemma mkY_side (γ : C.Gam) (x : C.DH) (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret)
    (hfx : B_R x.1.val (bisectorNormal g C.p) = 0) :
    C.mkY γ x = C.mkY (γ * C.facetΓ g hg) (C.sideMap g hg x hfx) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Step.side γ x g hg hfx))

lemma devMap_step {a b : C.Gam × C.DH} (h : C.Step a b) :
    C.actΓ a.1 a.2.1 = C.actΓ b.1 b.2.1 := by
  cases h with
  | stab γ x =>
    change C.actΓ γ x.1 = C.actΓ (γ * C.JΓ) (C.actΓ C.JΓ x.1)
    rw [C.actΓ_mul, ← C.actΓ_mul C.JΓ, C.JΓ_mul_JΓ, C.actΓ_one]
  | side γ x g hg hfx =>
    change C.actΓ γ x.1 = C.actΓ (γ * C.facetΓ g hg) (C.actΓ (C.facetΓ g hg)⁻¹ x.1)
    rw [C.actΓ_mul, C.actΓ_apply_inv]

lemma devMap_eqv {a b : C.Gam × C.DH} (h : C.Eqv a b) :
    C.actΓ a.1 a.2.1 = C.actΓ b.1 b.2.1 := by
  induction h with
  | rel _ _ hs => exact C.devMap_step hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Developing map `π : Ỹ → ℍ⁸` sending `[γ, x] ↦ γ · x`. -/
def devMap : C.Ytilde → H8 C.p :=
  Quotient.lift (fun a => C.actΓ a.1 a.2.1) (fun _ _ h => C.devMap_eqv h)

@[simp] lemma devMap_mkY (γ : C.Gam) (x : C.DH) : C.devMap (C.mkY γ x) = C.actΓ γ x.1 := rfl

lemma devMap_continuous : Continuous C.devMap := by
  refine continuous_coinduced_dom.mpr ?_
  rw [continuous_iff_continuousAt]
  intro ⟨γ, x⟩
  have hopen : IsOpen ({γ} ×ˢ (Set.univ : Set C.DH)) :=
    (isOpen_discrete {γ}).prod isOpen_univ
  have hcont_γ : Continuous (fun a : C.Gam × C.DH => C.actΓ γ a.2.1) :=
    (C.actΓ_continuous γ).comp (continuous_subtype_val.comp continuous_snd)
  exact hcont_γ.continuousAt.congr
    (Filter.eventually_of_mem (hopen.mem_nhds ⟨rfl, trivial⟩) fun a ha => by
      have h1 : a.1 = γ := ha.1
      change C.actΓ γ a.2.1 = C.actΓ a.1 a.2.1
      rw [h1])

lemma heightMap_step {a b : C.Gam × C.DH} (h : C.Step a b) :
    dH C.p (baseH8 C.p C.hpp) a.2.1 = dH C.p (baseH8 C.p C.hpp) b.2.1 := by
  cases h with
  | stab γ x =>
    unfold dH
    have hB : B_R C.pR (applyReal C.J_g x.1.val) = B_R C.pR x.1.val := by
      rw [B_R_symm C.pR, B_R_applyReal_left, C.J_inv, C.JpR, B_R_symm]
    change Real.arcosh (-B_R C.pR x.1.val / mu C.p) =
      Real.arcosh (-B_R C.pR (applyReal C.J_g x.1.val) / mu C.p)
    rw [hB]
  | side γ x g hg hfx =>
    unfold dH
    have h1 : B_R C.pR (applyReal g⁻¹ x.1.val) = B_R (applyReal g C.pR) x.1.val := by
      rw [B_R_symm C.pR, B_R_applyReal_left, inv_inv, B_R_symm]
    have h2 : B_R (applyReal g C.pR) x.1.val = B_R C.pR x.1.val := by
      have hsub : applyReal g C.pR = C.pR + bisectorNormal g C.p := by
        rw [bisectorNormal_eq]; abel
      rw [hsub, B_R_add_left, B_R_symm (bisectorNormal g C.p), hfx, add_zero]
    change Real.arcosh (-B_R C.pR x.1.val / mu C.p) =
      Real.arcosh (-B_R C.pR (applyReal g⁻¹ x.1.val) / mu C.p)
    rw [h1, h2]

lemma heightMap_eqv {a b : C.Gam × C.DH} (h : C.Eqv a b) :
    dH C.p (baseH8 C.p C.hpp) a.2.1 = dH C.p (baseH8 C.p C.hpp) b.2.1 := by
  induction h with
  | rel _ _ hs => exact C.heightMap_step hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Well-defined continuous height function `y = [γ, x] ↦ d_ℍ(p, x)` on `Ỹ`. -/
def heightMap : C.Ytilde → ℝ :=
  Quotient.lift (fun a => dH C.p (baseH8 C.p C.hpp) a.2.1) (fun _ _ h => C.heightMap_eqv h)

@[simp] lemma heightMap_mkY (γ : C.Gam) (x : C.DH) :
    C.heightMap (C.mkY γ x) = dH C.p (baseH8 C.p C.hpp) x.1 := rfl

lemma heightMap_continuous : Continuous C.heightMap :=
  continuous_coinduced_dom.mpr
    ((dH_continuous C.hpp).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))

lemma eqv_left_mul (α : C.Gam) {a b : C.Gam × C.DH} (h : C.Eqv a b) :
    C.Eqv (α * a.1, a.2) (α * b.1, b.2) := by
  induction h with
  | rel _ _ hs =>
    cases hs with
    | stab γ x =>
      simpa [mul_assoc] using Relation.EqvGen.rel _ _ (Step.stab (α * γ) x)
    | side γ x g hg hfx =>
      simpa [mul_assoc] using Relation.EqvGen.rel _ _ (Step.side (α * γ) x g hg hfx)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Left deck action `α • [γ, x] = [α γ, x]` as a homeomorphism of `Ỹ`. -/
def leftAct (α : C.Gam) : C.Ytilde ≃ₜ C.Ytilde where
  toFun := Quotient.lift (fun a => C.mkY (α * a.1) a.2) (fun _ _ h => Quotient.sound (C.eqv_left_mul α h))
  invFun := Quotient.lift (fun a => C.mkY (α⁻¹ * a.1) a.2) (fun _ _ h => Quotient.sound (C.eqv_left_mul α⁻¹ h))
  left_inv y := by
    induction y using Quotient.ind with
    | _ a => change C.mkY (α⁻¹ * (α * a.1)) a.2 = C.mkY a.1 a.2; rw [inv_mul_cancel_left]
  right_inv y := by
    induction y using Quotient.ind with
    | _ a => change C.mkY (α * (α⁻¹ * a.1)) a.2 = C.mkY a.1 a.2; rw [mul_inv_cancel_left]
  continuous_toFun := by
    refine continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp ?_)
    exact (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := by
    refine continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp ?_)
    exact (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd

@[simp] lemma leftAct_mkY (α γ : C.Gam) (x : C.DH) :
    C.leftAct α (C.mkY γ x) = C.mkY (α * γ) x := rfl

lemma devMap_leftAct (α : C.Gam) (y : C.Ytilde) :
    C.devMap (C.leftAct α y) = C.actΓ α (C.devMap y) := by
  induction y using Quotient.ind with
  | _ a => exact C.actΓ_mul α a.1 a.2.1

lemma heightMap_leftAct (α : C.Gam) (y : C.Ytilde) :
    C.heightMap (C.leftAct α y) = C.heightMap y := by
  induction y using Quotient.ind with
  | _ a => rfl

/-- `Ỹ` is connected (and path-connected), because `D_H` is path-connected and `G_ret ∪ {J_g}`
generates `Γ`. -/
lemma connectedSpace_Ytilde : ConnectedSpace C.Ytilde := by
  haveI : Nonempty C.Ytilde := ⟨C.mkY 1 C.pDH⟩
  -- Every `[γ, x]` is joined by a path to `[γ, pDH]`
  have hcell_join : ∀ (γ : C.Gam) (x : C.DH), Joined (C.mkY γ C.pDH) (C.mkY γ x) := fun γ x => by
    obtain ⟨f, _⟩ := C.DH_isPathConnected.joinedIn C.pDH (Set.mem_univ _) x (Set.mem_univ _)
    have hcont : Continuous (fun z : C.DH => C.mkY γ z) :=
      continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
    exact ⟨f.map hcont⟩
  -- For every generator `g ∈ {J_g} ∪ G_ret`, `[1, pDH]` is joined to `[g, pDH]`!
  have hgen_join : ∀ γ : C.Gam, Joined (C.mkY 1 C.pDH) (C.mkY γ C.pDH) := by
    -- Show `S = {g ∈ Γ | Joined [1, pDH] [g, pDH]}` contains `J_g` and every `g ∈ G_ret`,
    -- and is a subgroup!
    have hsub_gen : C.Γ ≤ Subgroup.closure (({C.J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ C.G_ret}) := by
      rw [Γ, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact C.cert.facet_pairings_and_gen.2.2
    have hJ_join : ∀ α : C.Gam, Joined (C.mkY α C.pDH) (C.mkY (α * C.JΓ) C.pDH) := fun α => by
      rw [C.mkY_stab α C.pDH, C.J_DH_pDH]
    have hg_join : ∀ (α : C.Gam) (g : IntOrthGroup G_UA7) (hg : g ∈ C.G_ret),
        Joined (C.mkY α C.pDH) (C.mkY (α * C.facetΓ g hg) C.pDH) := fun α g hg => by
      obtain ⟨w, hww, hwp, hwg, hw_rest⟩ := C.cert.genuine_facets g hg
      -- Rescale `castQ w` onto `H8 C.p`!
      have hc_pos : 0 < Real.sqrt (mu C.p / (-B_R (castQ w) (castQ w))) :=
        Real.sqrt_pos.mpr (div_pos C.mu_pos (neg_pos.mpr hww))
      set c := Real.sqrt (mu C.p / (-B_R (castQ w) (castQ w)))
      have hc2 : c ^ 2 = mu C.p / (-B_R (castQ w) (castQ w)) :=
        Real.sq_sqrt (div_nonneg C.mu_pos.le (neg_pos.mpr hww).le)
      let xw : C.DH :=
        ⟨⟨c • castQ w, by
            rw [B_R_smul_left, B_R_smul_right, show c * (c * B_R (castQ w) (castQ w)) =
                c ^ 2 * B_R (castQ w) (castQ w) by ring, hc2]
            unfold mu; field_simp [hww.ne],
          by rw [B_R_smul_left]; exact mul_neg_of_pos_of_neg hc_pos hwp⟩,
          fun h hh => by
            rw [B_R_smul_left]
            by_cases hhg : h = g
            · subst hhg; rw [hwg, mul_zero]
            · exact le_of_lt (mul_neg_of_pos_of_neg hc_pos (hw_rest h hh hhg))⟩
      have hxwg : B_R xw.1.val (bisectorNormal g C.p) = 0 := by
        change B_R (c • castQ w) (bisectorNormal g C.p) = 0
        rw [B_R_smul_left, hwg, mul_zero]
      have h1 : Joined (C.mkY α C.pDH) (C.mkY α xw) := hcell_join α xw
      have h2 : C.mkY α xw = C.mkY (α * C.facetΓ g hg) (C.sideMap g hg xw hxwg) :=
        C.mkY_side α xw g hg hxwg
      have h3 : Joined (C.mkY (α * C.facetΓ g hg) (C.sideMap g hg xw hxwg))
          (C.mkY (α * C.facetΓ g hg) C.pDH) := (hcell_join _ _).symm
      rw [h2] at h1
      exact h1.trans h3
    intro γ
    have hmem_cl : γ.1 ∈ Subgroup.closure (({C.J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ C.G_ret}) :=
      hsub_gen γ.2
    have hind : ∀ g (hg : g ∈ Subgroup.closure (({C.J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ C.G_ret})),
        ∀ (hgΓ : g ∈ C.Γ), Joined (C.mkY 1 C.pDH) (C.mkY ⟨g, hgΓ⟩ C.pDH) := by
      intro g hg
      refine Subgroup.closure_induction (p := fun g _ => ∀ hgΓ : g ∈ C.Γ,
          Joined (C.mkY 1 C.pDH) (C.mkY ⟨g, hgΓ⟩ C.pDH)) ?_ ?_ ?_ ?_ hg
      · rintro g (rfl | hg_ret) hgΓ
        · simpa [JΓ] using hJ_join 1
        · simpa [facetΓ] using hg_join 1 g hg_ret
      · intro _; exact Joined.refl _
      · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂ hg12
        have hg₁Γ : g₁ ∈ C.Γ := by
          have : Subgroup.closure (({C.J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ C.G_ret}) ≤ C.Γ := by
            rw [Subgroup.closure_le]
            rintro x (rfl | hx)
            · exact C.JΓ.2
            · exact C.cert.facets_mem x hx
          exact this hg₁
        have hg₂Γ : g₂ ∈ C.Γ := by
          have : Subgroup.closure (({C.J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ C.G_ret}) ≤ C.Γ := by
            rw [Subgroup.closure_le]
            rintro x (rfl | hx)
            · exact C.JΓ.2
            · exact C.cert.facets_mem x hx
          exact this hg₂
        have hstep : Joined (C.mkY ⟨g₁, hg₁Γ⟩ C.pDH) (C.mkY ⟨g₁ * g₂, hg12⟩ C.pDH) := by
          obtain ⟨f⟩ := ih₂ hg₂Γ
          refine ⟨f.map (C.leftAct ⟨g₁, hg₁Γ⟩).continuous |>.cast ?_ ?_⟩
          · change C.mkY (⟨g₁, hg₁Γ⟩ * 1) C.pDH = C.mkY ⟨g₁, hg₁Γ⟩ C.pDH; rw [mul_one]
          · rfl
        exact (ih₁ hg₁Γ).trans hstep
      · intro g hg ih hginv
        have hgΓ : g ∈ C.Γ := by
          have : g⁻¹⁻¹ ∈ C.Γ := C.Γ.inv_mem hginv
          rwa [inv_inv] at this
        obtain ⟨f⟩ := (ih hgΓ).symm
        refine ⟨f.map (C.leftAct ⟨g⁻¹, hginv⟩).continuous |>.cast ?_ ?_⟩
        · change C.mkY 1 C.pDH = C.mkY (⟨g⁻¹, hginv⟩ * ⟨g, hgΓ⟩) C.pDH
          congr 1; exact (Subtype.ext (inv_mul_cancel g)).symm
        · change C.mkY ⟨g⁻¹, hginv⟩ C.pDH = C.mkY (⟨g⁻¹, hginv⟩ * 1) C.pDH; rw [mul_one]
    exact hind γ.1 hmem_cl γ.2
  have hbase : ∀ z : C.Ytilde, Joined (C.mkY 1 C.pDH) z := by
    intro z
    induction z using Quotient.ind with
    | _ a => exact (hgen_join a.1).trans (hcell_join a.1 a.2)
  have hpc : PathConnectedSpace C.Ytilde :=
    ⟨⟨C.mkY 1 C.pDH⟩, fun x y => (hbase x).symm.trans (hbase y)⟩
  exact PathConnectedSpace.connectedSpace

/-- The set of cells `γ ∈ Γ` meeting `y ∈ Ỹ`. -/
def cellSet (y : C.Ytilde) : Set C.Gam :=
  {γ : C.Gam | ∃ x : C.DH, C.mkY γ x = y}

lemma cellSet_nonempty (y : C.Ytilde) : (C.cellSet y).Nonempty := by
  obtain ⟨⟨γ, x⟩, rfl⟩ := Quotient.exists_rep y
  exact ⟨γ, x, rfl⟩

/-- Unique local point `x_γ = γ⁻¹ (devMap y) ∈ D_H` for `γ ∈ cellSet y`. -/
def cellPt (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y) : C.DH :=
  ⟨C.actΓ γ⁻¹ (C.devMap y), by
    obtain ⟨x, hx⟩ := hγ
    have hdev : C.devMap y = C.actΓ γ x.1 := by rw [← hx]; rfl
    rw [hdev, C.actΓ_inv_apply]
    exact x.2⟩

lemma mkY_cellPt {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y) :
    C.mkY γ (C.cellPt y γ hγ) = y := by
  obtain ⟨x, hx⟩ := hγ
  have hxeq : C.cellPt y γ ⟨x, hx⟩ = x := by
    apply Subtype.ext
    change C.actΓ γ⁻¹ (C.devMap y) = x.1
    rw [← hx, devMap_mkY, C.actΓ_inv_apply]
  rw [hxeq, hx]

lemma cellPt_eq_of_mkY {y : C.Ytilde} {γ : C.Gam} {x : C.DH} (h : C.mkY γ x = y) :
    x = C.cellPt y γ ⟨x, h⟩ := by
  apply Subtype.ext
  change x.1 = C.actΓ γ⁻¹ (C.devMap y)
  rw [← h, devMap_mkY, C.actΓ_inv_apply]

lemma cellSet_finite (y : C.Ytilde) : (C.cellSet y).Finite := by
  have hfin := finite_intOrth_bounded_height C.hpp (C.devMap y)
    (mu C.p * Real.cosh (C.heightMap y))
  have hinj : Function.Injective (fun γ : C.Gam => γ.1) := Subtype.val_injective
  refine (hfin.preimage hinj.injOn).subset ?_
  intro γ ⟨x, hx⟩
  refine ⟨C.gamma_preserves_future γ.1 γ.2, ?_⟩
  have hdev : C.devMap y = C.actΓ γ x.1 := by rw [← hx]; rfl
  have hht : C.heightMap y = dH C.p (baseH8 C.p C.hpp) x.1 := by rw [← hx]; rfl
  rw [hdev, hht, actΓ_val, B_R_applyReal]
  have h1 : 1 ≤ -B_R C.pR x.1.val / mu C.p :=
    (one_le_div C.mu_pos).mpr (H8_neg_B_ge_mu C.hpp (baseH8 C.p C.hpp) x.1).1
  have hch : Real.cosh (dH C.p (baseH8 C.p C.hpp) x.1) = -B_R C.pR x.1.val / mu C.p :=
    Real.cosh_arcosh h1
  rw [hch, mul_div_cancel₀ _ C.mu_pos.ne']

lemma cellSet_mul_JΓ {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y) :
    γ * C.JΓ ∈ C.cellSet y :=
  ⟨C.J_DH (C.cellPt y γ hγ), by rw [← C.mkY_stab, C.mkY_cellPt]⟩

lemma cellSet_mul_facet {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {g : IntOrthGroup G_UA7} (hg : g ∈ C.G_ret)
    (hfx : B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0) :
    γ * C.facetΓ g hg ∈ C.cellSet y :=
  ⟨C.sideMap g hg (C.cellPt y γ hγ) hfx, by rw [← C.mkY_side, C.mkY_cellPt]⟩

/-- Active retained facets at cell `γ ∈ cellSet y`. -/
def activeFacets (y : C.Ytilde) (γ : C.Gam) (hγ : γ ∈ C.cellSet y) : Set (IntOrthGroup G_UA7) :=
  {g | g ∈ C.G_ret ∧ B_R (C.cellPt y γ hγ).1.val (bisectorNormal g C.p) = 0}

/-- Saturated star radius `δ_y ∈ (0, √μ / 2)` at `y ∈ Ỹ`: every inactive wall stays strictly
negative on the closed gnomonic ball of radius `δ_y` around `devMap y`. -/
lemma exists_starRadius (y : C.Ytilde) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.sqrt (mu C.p) / 2 ∧
      ∀ (γ : C.Gam) (hγ : γ ∈ C.cellSet y) (h : IntOrthGroup G_UA7), h ∈ C.G_ret →
        B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) < 0 →
        ∀ (u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))), ‖u‖ ≤ δ →
          B_R (C.devMap y).val (applyReal γ.1 (bisectorNormal h C.p)) +
            B_R u.val (applyReal γ.1 (bisectorNormal h C.p)) < 0 := by
  classical
  let q := C.devMap y
  have hq : B_R q.val q.val < 0 := H8_B_self_neg C.hpp q
  let Efin : Finset C.Gam := (C.cellSet_finite y).toFinset
  let Gfin : Finset (IntOrthGroup G_UA7) := C.G_ret.toFinset
  let pairs : Finset (C.Gam × IntOrthGroup G_UA7) :=
    (Efin ×ˢ Gfin).filter fun a => B_R q.val (applyReal a.1.1 (bisectorNormal a.2 C.p)) < 0
  let rad : C.Gam × IntOrthGroup G_UA7 → ℝ := fun a =>
    (-B_R q.val (applyReal a.1.1 (bisectorNormal a.2 C.p))) /
      (‖OrthVec.projLM q.val hq (applyReal a.1.1 (bisectorNormal a.2 C.p))‖ + 1)
  have hrad_pos : ∀ a ∈ pairs, 0 < rad a := fun a ha => by
    have hlt : B_R q.val (applyReal a.1.1 (bisectorNormal a.2 C.p)) < 0 := (Finset.mem_filter.mp ha).2
    exact div_pos (neg_pos.mpr hlt) (by positivity)
  let δ0 : ℝ := Real.sqrt (mu C.p) / 4
  have hδ0_pos : 0 < δ0 := div_pos (Real.sqrt_pos.mpr C.mu_pos) (by norm_num)
  let δ : ℝ := if hp : pairs.Nonempty then min δ0 ((pairs.inf' hp rad) / 2) else δ0
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hp
    · exact lt_min hδ0_pos (div_pos ((Finset.lt_inf'_iff hp).mpr hrad_pos) (by norm_num))
    · exact hδ0_pos
  have hδ_lt : δ < Real.sqrt (mu C.p) / 2 := by
    have hle : δ ≤ δ0 := by dsimp only [δ]; split_ifs; exact min_le_left _ _; exact le_rfl
    have hsq := Real.sqrt_pos.mpr C.mu_pos
    dsimp only [δ0] at hle; linarith
  refine ⟨δ, hδ_pos, hδ_lt, fun γ hγ h hh hneg u hu => ?_⟩
  have hq_neg : B_R q.val (applyReal γ.1 (bisectorNormal h C.p)) < 0 := by
    have h1 : B_R q.val (applyReal γ.1 (bisectorNormal h C.p)) =
        B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) := by
      change B_R q.val (applyReal γ.1 (bisectorNormal h C.p)) =
        B_R (applyReal γ.1⁻¹ q.val) (bisectorNormal h C.p)
      rw [B_R_symm q.val, B_R_applyReal_left, B_R_symm]
    rwa [h1]
  have hpair_mem : (γ, h) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hγ,
      List.mem_toFinset.mpr hh⟩, hq_neg⟩
  have hp : pairs.Nonempty := ⟨(γ, h), hpair_mem⟩
  have hδ_lt_rad : δ < rad (γ, h) := by
    have hle1 : δ ≤ (pairs.inf' hp rad) / 2 := by dsimp only [δ]; rw [dif_pos hp]; exact min_le_right _ _
    have hle2 : pairs.inf' hp rad ≤ rad (γ, h) := Finset.inf'_le rad hpair_mem
    have hpos := hrad_pos (γ, h) hpair_mem
    linarith
  -- `B_R u.val n = inner ℝ u (projLM q n)` since `B_R q u = 0`!
  set n := applyReal γ.1 (bisectorNormal h C.p)
  have hBu : B_R u.val n = inner ℝ u (OrthVec.projLM q.val hq n) := by
    change B_R u.val n = B_R u.val (n - (B_R q.val n / B_R q.val q.val) • q.val)
    rw [B_R_sub_right, B_R_smul_right, B_R_symm u.val q.val, u.orth, mul_zero, sub_zero]
  have hcs : B_R u.val n ≤ ‖u‖ * ‖OrthVec.projLM q.val hq n‖ := by
    rw [hBu]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hden : 0 < ‖OrthVec.projLM q.val hq n‖ + 1 := by positivity
  have hlt1 : δ * (‖OrthVec.projLM q.val hq n‖ + 1) < -B_R q.val n :=
    (lt_div_iff₀ hden).mp hδ_lt_rad
  have hle2 : ‖u‖ * ‖OrthVec.projLM q.val hq n‖ ≤ δ * ‖OrthVec.projLM q.val hq n‖ :=
    mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  linarith

/-- Chosen saturated star radius `C.starRadius y ∈ (0, √μ / 2)`. -/
def starRadius (y : C.Ytilde) : ℝ := Classical.choose (C.exists_starRadius y)

lemma starRadius_pos (y : C.Ytilde) : 0 < C.starRadius y :=
  (Classical.choose_spec (C.exists_starRadius y)).1

lemma starRadius_lt_half (y : C.Ytilde) : C.starRadius y < Real.sqrt (mu C.p) / 2 :=
  (Classical.choose_spec (C.exists_starRadius y)).2.1

lemma starRadius_lt_sqrt_mu (y : C.Ytilde) : C.starRadius y < Real.sqrt (mu C.p) := by
  linarith [C.starRadius_lt_half y, Real.sqrt_pos.mpr C.mu_pos]

lemma starRadius_inactive_neg {y : C.Ytilde} {γ : C.Gam} (hγ : γ ∈ C.cellSet y)
    {h : IntOrthGroup G_UA7} (hh : h ∈ C.G_ret)
    (hneg : B_R (C.cellPt y γ hγ).1.val (bisectorNormal h C.p) < 0)
    {u : OrthVec (C.devMap y).val (H8_B_self_neg C.hpp (C.devMap y))}
    (hu : ‖u‖ ≤ C.starRadius y) :
    B_R (C.devMap y).val (applyReal γ.1 (bisectorNormal h C.p)) +
      B_R u.val (applyReal γ.1 (bisectorNormal h C.p)) < 0 :=
  (Classical.choose_spec (C.exists_starRadius y)).2.2 γ hγ h hh hneg u hu

/-- Pre-quotient open star set `S_open(y, δ) ⊂ C.Gam × C.DH`. -/
def StarPreOpen (y : C.Ytilde) (δ : ℝ) : Set (C.Gam × C.DH) :=
  {a | a.1 ∈ C.cellSet y ∧ ‖gnomInv C.p C.hpp (C.devMap y) (C.actΓ a.1 a.2.1)‖ < δ}

/-- Pre-quotient closed star set `S_cl(y, δ) ⊂ C.Gam × C.DH`. -/
def StarPreCl (y : C.Ytilde) (δ : ℝ) : Set (C.Gam × C.DH) :=
  {a | a.1 ∈ C.cellSet y ∧ ‖gnomInv C.p C.hpp (C.devMap y) (C.actΓ a.1 a.2.1)‖ ≤ δ}

/-- Open star neighborhood `StarOpen y δ ⊂ Ỹ`. -/
def StarOpen (y : C.Ytilde) (δ : ℝ) : Set C.Ytilde :=
  Quotient.mk C.eqvSetoid '' C.StarPreOpen y δ

/-- Closed star neighborhood `StarCl y δ ⊂ Ỹ`. -/
def StarCl (y : C.Ytilde) (δ : ℝ) : Set C.Ytilde :=
  Quotient.mk C.eqvSetoid '' C.StarPreCl y δ

lemma starPre_step_of_le {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y)
    {a b : C.Gam × C.DH} (ha : a ∈ C.StarPreCl y δ) (hs : C.Step a b) :
    b.1 ∈ C.cellSet y ∧
      gnomInv C.p C.hpp (C.devMap y) (C.actΓ b.1 b.2.1) =
        gnomInv C.p C.hpp (C.devMap y) (C.actΓ a.1 a.2.1) := by
  have hdev : C.actΓ b.1 b.2.1 = C.actΓ a.1 a.2.1 := (C.devMap_step hs).symm
  refine ⟨?_, by rw [hdev]⟩
  cases hs with
  | stab γ x => exact C.cellSet_mul_JΓ ha.1
  | side γ x g hg hfx =>
    -- Prove `g` is already active at `cellPt y γ`, so `γ * g ∈ cellSet y`!
    have hact : B_R (C.cellPt y γ ha.1).1.val (bisectorNormal g C.p) = 0 := by
      have hle : B_R (C.cellPt y γ ha.1).1.val (bisectorNormal g C.p) ≤ 0 :=
        (C.cellPt y γ ha.1).2 g hg
      by_contra hne
      have hlt : B_R (C.cellPt y γ ha.1).1.val (bisectorNormal g C.p) < 0 := lt_of_le_of_ne hle hne
      set u := gnomInv C.p C.hpp (C.devMap y) (C.actΓ γ x.1)
      have hsum_neg := C.starRadius_inactive_neg ha.1 hg hlt (le_trans ha.2 hδ)
      have hgx : C.actΓ γ x.1 = gnomMap C.p C.hpp (C.devMap y) u (gnomInv_norm_lt C.hpp _ _) :=
        (gnomMap_gnomInv C.hpp _ _).symm
      have h0 : B_R (gnomMap C.p C.hpp (C.devMap y) u (gnomInv_norm_lt C.hpp _ _)).val
          (applyReal γ.1 (bisectorNormal g C.p)) = 0 := by
        rw [← hgx, actΓ_val, B_R_applyReal]; exact hfx
      rw [B_R_gnomMap_general] at h0
      have hμ := C.mu_pos
      have hu_lt := gnomInv_norm_lt C.hpp (C.devMap y) (C.actΓ γ x.1)
      have hsq : ‖u‖ ^ 2 < mu C.p := by
        have := pow_lt_pow_left₀ hu_lt (norm_nonneg _) (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt hμ.le] at this
      have hcpos : 0 < Real.sqrt (mu C.p) / Real.sqrt (mu C.p - ‖u‖ ^ 2) :=
        div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr (by linarith))
      have hmul_neg := mul_neg_of_pos_of_neg hcpos hsum_neg
      linarith
    exact C.cellSet_mul_facet ha.1 hg hact

lemma starPre_step_rev_of_le {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y)
    {a b : C.Gam × C.DH} (hb : b ∈ C.StarPreCl y δ) (hs : C.Step a b) :
    a.1 ∈ C.cellSet y ∧
      gnomInv C.p C.hpp (C.devMap y) (C.actΓ a.1 a.2.1) =
        gnomInv C.p C.hpp (C.devMap y) (C.actΓ b.1 b.2.1) := by
  have hdev : C.actΓ a.1 a.2.1 = C.actΓ b.1 b.2.1 := C.devMap_step hs
  refine ⟨?_, by rw [hdev]⟩
  cases hs with
  | stab γ x =>
    have h1 := C.cellSet_mul_JΓ hb.1
    rwa [mul_assoc, C.JΓ_mul_JΓ, mul_one] at h1
  | side γ x g hg hfx =>
    obtain ⟨g', hg', hk, _, hiff⟩ := C.exists_side_partner hg
    -- `b = (γ * g, g⁻¹ x)` lies on facet `g'`, so `b ~_side (γ * g * g', ...)`!
    have hfx' : B_R (C.sideMap g hg x hfx).1.val (bisectorNormal g' C.p) = 0 :=
      ((hiff x.1.val).mp ⟨C.inDirichletPoly_of_DH x, hfx⟩).2
    have hstep' : C.Step (γ * C.facetΓ g hg, C.sideMap g hg x hfx)
        ((γ * C.facetΓ g hg) * C.facetΓ g' hg', C.sideMap g' hg' (C.sideMap g hg x hfx) hfx') :=
      Step.side _ _ g' hg' hfx'
    have h1 := (C.starPre_step_of_le hδ hb hstep').1
    -- `g'⁻¹ * g⁻¹ ∈ {1, J_g}` ⇒ `g * g' ∈ {1, J_g}`!
    rcases hk with h1' | hJ'
    · have hgg' : C.facetΓ g hg * C.facetΓ g' hg' = 1 := by
        apply Subtype.ext
        change g * g' = 1
        have := congrArg Inv.inv h1'; simpa using this
      rwa [mul_assoc, hgg', mul_one] at h1
    · have hgg' : C.facetΓ g hg * C.facetΓ g' hg' = C.JΓ := by
        apply Subtype.ext
        change g * g' = C.J_g
        have := congrArg Inv.inv hJ'; simpa [C.J_inv] using this
      rw [mul_assoc, hgg'] at h1
      have h2 := C.cellSet_mul_JΓ h1
      rwa [mul_assoc, C.JΓ_mul_JΓ, mul_one] at h2

/-- Saturation of `StarPreCl y δ` and `StarPreOpen y δ` under `C.Eqv` for `δ ≤ C.starRadius y`. -/
lemma starPreCl_saturated {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y)
    {a b : C.Gam × C.DH} (ha : a ∈ C.StarPreCl y δ) (hab : C.Eqv a b) :
    b ∈ C.StarPreCl y δ := by
  have hboth : ∀ {p q : C.Gam × C.DH}, C.Eqv p q →
      (p ∈ C.StarPreCl y δ ↔ q ∈ C.StarPreCl y δ) := by
    intro p q hpq
    induction hpq with
    | rel _ _ hs =>
      constructor
      · intro hp; obtain ⟨h1, h2⟩ := C.starPre_step_of_le hδ hp hs; exact ⟨h1, by rw [h2]; exact hp.2⟩
      · intro hq; obtain ⟨h1, h2⟩ := C.starPre_step_rev_of_le hδ hq hs; exact ⟨h1, by rw [h2]; exact hq.2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  exact (hboth hab).mp ha

lemma starPreOpen_saturated {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y)
    {a b : C.Gam × C.DH} (ha : a ∈ C.StarPreOpen y δ) (hab : C.Eqv a b) :
    b ∈ C.StarPreOpen y δ := by
  have hcl : b ∈ C.StarPreCl y δ := C.starPreCl_saturated hδ ⟨ha.1, le_of_lt ha.2⟩ hab
  have hdev := C.devMap_eqv hab
  exact ⟨hcl.1, by rw [← hdev]; exact ha.2⟩

lemma preimage_starOpen {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y) :
    Quotient.mk C.eqvSetoid ⁻¹' C.StarOpen y δ = C.StarPreOpen y δ := by
  ext a
  constructor
  · rintro ⟨b, hb, hba⟩
    have heqv : C.Eqv b a := Quotient.exact hba
    exact C.starPreOpen_saturated hδ hb heqv
  · intro ha; exact ⟨a, ha, rfl⟩

lemma preimage_starCl {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y) :
    Quotient.mk C.eqvSetoid ⁻¹' C.StarCl y δ = C.StarPreCl y δ := by
  ext a
  constructor
  · rintro ⟨b, hb, hba⟩
    exact C.starPreCl_saturated hδ hb (Quotient.exact hba)
  · intro ha; exact ⟨a, ha, rfl⟩

lemma isOpen_starOpen {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y) :
    IsOpen (C.StarOpen y δ) := by
  rw [isOpen_coinduced]
  change IsOpen (Quotient.mk C.eqvSetoid ⁻¹' C.StarOpen y δ)
  rw [C.preimage_starOpen hδ]
  have hcont : Continuous (fun a : C.Gam × C.DH =>
      ‖gnomInv C.p C.hpp (C.devMap y) (C.actΓ a.1 a.2.1)‖) := by
    rw [continuous_iff_continuousAt]
    intro ⟨γ, x⟩
    have hopen : IsOpen ({γ} ×ˢ (Set.univ : Set C.DH)) :=
      (isOpen_discrete {γ}).prod isOpen_univ
    let e := gnomHomeo C.p C.hpp (C.devMap y)
    have hcont_γ : Continuous (fun a : C.Gam × C.DH => ‖(e.symm (C.actΓ γ a.2.1)).1‖) :=
      continuous_norm.comp (continuous_subtype_val.comp
        (e.symm.continuous.comp ((C.actΓ_continuous γ).comp (continuous_subtype_val.comp continuous_snd))))
    exact hcont_γ.continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨rfl, trivial⟩) fun a ha => by
        have : a.1 = γ := ha.1; simp [this, e, gnomHomeo])
  exact ((isOpen_discrete (C.cellSet y)).preimage continuous_fst).inter
    (isOpen_lt hcont continuous_const)

lemma mem_starOpen_self {y : C.Ytilde} {δ : ℝ} (hδ : 0 < δ) : y ∈ C.StarOpen y δ := by
  obtain ⟨γ, hγ⟩ := C.cellSet_nonempty y
  refine ⟨(γ, C.cellPt y γ hγ), ⟨hγ, ?_⟩, C.mkY_cellPt hγ⟩
  have h1 : C.actΓ γ (C.cellPt y γ hγ).1 = C.devMap y := by
    rw [← C.devMap_mkY γ (C.cellPt y γ hγ), C.mkY_cellPt hγ]
  rw [h1, gnomInv_self, norm_zero]
  exact hδ

lemma starOpen_subset_starCl (y : C.Ytilde) (δ : ℝ) : C.StarOpen y δ ⊆ C.StarCl y δ := by
  rintro _ ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨a, ⟨h1, le_of_lt h2⟩, rfl⟩

lemma isCompact_starCl {y : C.Ytilde} {δ : ℝ} (hδ : δ ≤ C.starRadius y) :
    IsCompact (C.StarCl y δ) := by
  let q := C.devMap y
  have hδ_lt : δ < Real.sqrt (mu C.p) := lt_of_le_of_lt hδ (C.starRadius_lt_sqrt_mu y)
  have hsub : C.StarPreCl y δ =
      ⋃ γ ∈ (C.cellSet_finite y).toFinset,
        ({γ} : Set C.Gam) ×ˢ {x : C.DH | ‖gnomInv C.p C.hpp q (C.actΓ γ x.1)‖ ≤ δ} := by
    ext ⟨γ, x⟩
    simp [StarPreCl, Set.Finite.mem_toFinset, q]
  rw [StarCl, hsub, Set.image_iUnion₂]
  refine (C.cellSet_finite y).toFinset.isCompact_biUnion fun γ _ => ?_
  let e := gnomHomeo C.p C.hpp q
  have hcomp_B : IsCompact {x : C.DH | ‖gnomInv C.p C.hpp q (C.actΓ γ x.1)‖ ≤ δ} := by
    have hcomp_H8 : IsCompact {z : H8 C.p | ‖gnomInv C.p C.hpp q (C.actΓ γ z)‖ ≤ δ} := by
      let f : Metric.closedBall (0 : OrthVec q.val (H8_B_self_neg C.hpp q)) δ → H8 C.p :=
        fun u => C.actΓ γ⁻¹ (e ⟨u.1, mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp u.2) hδ_lt)⟩)
      have hf_cont : Continuous f :=
        (C.actΓ_continuous γ⁻¹).comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
      have hcb_comp : IsCompact (Set.univ : Set (Metric.closedBall (0 : OrthVec q.val (H8_B_self_neg C.hpp q)) δ)) :=
        isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp (isCompact_closedBall 0 δ))
      have himg : f '' Set.univ = {z : H8 C.p | ‖gnomInv C.p C.hpp q (C.actΓ γ z)‖ ≤ δ} := by
        ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_setOf_eq]
        constructor
        · rintro ⟨u, rfl⟩
          change ‖gnomInv C.p C.hpp q (C.actΓ γ (C.actΓ γ⁻¹ (gnomMap C.p C.hpp q u.1
            (lt_of_le_of_lt (mem_closedBall_zero_iff.mp u.2) hδ_lt))))‖ ≤ δ
          rw [C.actΓ_apply_inv, gnomInv_gnomMap]
          exact mem_closedBall_zero_iff.mp u.2
        · intro hz
          refine ⟨⟨gnomInv C.p C.hpp q (C.actΓ γ z), mem_closedBall_zero_iff.mpr hz⟩, ?_⟩
          change C.actΓ γ⁻¹ (gnomMap C.p C.hpp q (gnomInv C.p C.hpp q (C.actΓ γ z))
            (lt_of_le_of_lt hz hδ_lt)) = z
          rw [gnomMap_gnomInv, C.actΓ_inv_apply]
      rw [← himg]
      exact hcb_comp.image hf_cont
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
    have hsub_eq : (Subtype.val : C.DH → H8 C.p) '' {x : C.DH | ‖gnomInv C.p C.hpp q (C.actΓ γ x.1)‖ ≤ δ} =
        ((Subtype.val : C.DH → H8 C.p) '' Set.univ) ∩ {z : H8 C.p | ‖gnomInv C.p C.hpp q (C.actΓ γ z)‖ ≤ δ} := by
      ext z; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
    exact hsub_eq.symm ▸ hcomp_H8.of_isClosed_subset (hDH_closed.inter (by
      have hcont : Continuous (fun z : H8 C.p => ‖(e.symm (C.actΓ γ z)).1‖) :=
        continuous_norm.comp (continuous_subtype_val.comp
          (e.symm.continuous.comp (C.actΓ_continuous γ)))
      exact isClosed_le hcont continuous_const)) Set.inter_subset_right
  exact (isCompact_singleton.prod hcomp_B).image continuous_quotient_mk'

/-- `Ỹ` is Hausdorff (`T2Space`). -/
instance t2Space_Ytilde : T2Space C.Ytilde := by
  refine ⟨fun {y₁ y₂} hne => ?_⟩
  by_cases hdev : C.devMap y₁ = C.devMap y₂
  · -- Same basepoint in `H8`: `cellSet y₁` and `cellSet y₂` are disjoint, so their saturated stars are disjoint!
    refine ⟨C.StarOpen y₁ (C.starRadius y₁), C.StarOpen y₂ (C.starRadius y₂),
      C.isOpen_starOpen le_rfl, C.isOpen_starOpen le_rfl,
      C.mem_starOpen_self (C.starRadius_pos y₁), C.mem_starOpen_self (C.starRadius_pos y₂), ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hEq⟩
    have ha₂_in₁ : a₂ ∈ C.StarPreOpen y₁ (C.starRadius y₁) :=
      C.starPreOpen_saturated le_rfl ha₁ (Quotient.exact hEq.symm)
    -- Now `a₂.1 ∈ cellSet y₁ ∩ cellSet y₂` and `devMap y₁ = devMap y₂` ⇒ `y₁ = y₂`!
    have hpt : C.cellPt y₁ a₂.1 ha₂_in₁.1 = C.cellPt y₂ a₂.1 ha₂.1 := by
      apply Subtype.ext; change C.actΓ a₂.1⁻¹ (C.devMap y₁) = C.actΓ a₂.1⁻¹ (C.devMap y₂)
      rw [hdev]
    apply hne
    rw [← C.mkY_cellPt ha₂_in₁.1, hpt, C.mkY_cellPt ha₂.1]
  · obtain ⟨U, V, hU, hV, hy₁U, hy₂V, hdisj⟩ := t2_separation hdev
    exact ⟨C.devMap ⁻¹' U, C.devMap ⁻¹' V,
      hU.preimage C.devMap_continuous, hV.preimage C.devMap_continuous,
      hy₁U, hy₂V, hdisj.preimage C.devMap⟩

end PoincareCtx

end HGM.Lorentzian.PoincarePolyhedron
