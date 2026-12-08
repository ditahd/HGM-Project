import HGM.Lorentzian.OriginInterlace.SurgeryShape
import HGM.Lorentzian.Vertical.SectionGeometry

/-!
# The hyperbolic sections for all four endpoint surgeries

This specializes the chart, the intrinsic metric and the two shapes
to the same orbit used in the companion isometry of Theorem 8.2.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth HalfSpace

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool}
  {a : E D} {G : LinearMap.BilinForm ℚ (E D)} (C : Euclidean D b a G) {T : HGM.Triple}

/-- Metric, invariant actions, dimensions, section and finite boundary in Theorem 8.2. -/
structure SectionConclusion (T : HGM.Triple) : Prop where
  complete : CompleteSpace (SectionPoint C.vertical.orbitSpan)
  intrinsic : Nonempty (SectionPoint C.vertical.orbitSpan ≃ᵢ
    SectionPoint (⊤ : Submodule ℝ (HatR (T.d - 2))))
  geodesic : ∀ x y : Upper D.m, x ∈ slice C.vertical.orbitSpan → y ∈ slice C.vertical.orbitSpan →
    (∃! γ : ℝ → Upper D.m, γ 0 = x ∧ γ 1 = y ∧
      ∀ s t, upperDistance (γ s) (γ t) = |s - t| * upperDistance x y) ∧
    ∀ t, upperGeodesic x y t ∈ slice C.vertical.orbitSpan
  boundary : finiteBoundary C.vertical.orbitSpan = {y | bdryHat y ∈ C.vertical.orbitSpan}
  chart_X : ∀ x, (chart D.m (upperX C.vertical x)).val =
    XHatR C.R C.hR C.vertical.β (chart D.m x).val
  chart_J : ∀ x, (chart D.m (upperJ D.m x)).val = JHatR D.m (chart D.m x).val
  isometry_X : ∀ x y, upperDistance (upperX C.vertical x) (upperX C.vertical y) = upperDistance x y
  isometry_J : ∀ x y, upperDistance (upperJ D.m x) (upperJ D.m y) = upperDistance x y
  invariant_X : ∀ x, upperX C.vertical x ∈ slice C.vertical.orbitSpan ↔ x ∈ slice C.vertical.orbitSpan
  invariant_J : ∀ x, upperJ D.m x ∈ slice C.vertical.orbitSpan ↔ x ∈ slice C.vertical.orbitSpan
  vertical : Module.End.HasEigenvalue C.R.toLinearMap 1 →
    Module.finrank ℝ C.vertical.S + 2 = T.d ∧
    slice C.vertical.orbitSpan = {x | x.val.1 ∈ C.vertical.S} ∧
    finiteBoundary C.vertical.orbitSpan = (C.vertical.S : Set (EuclideanSpace ℝ (Fin D.m)))
  hemisphere : ¬ Module.End.HasEigenvalue C.R.toLinearMap 1 →
    ∃ z, HemisphereShape C T.d z ∧
      slice C.vertical.orbitSpan =
        {x | x.val.1 ∈ C.vertical.S ∧ ‖x.val.1‖ ^ 2 + x.val.2 ^ 2 - 2 * inner ℝ z x.val.1 = 2} ∧
      finiteBoundary C.vertical.orbitSpan = {y | y ∈ C.vertical.S ∧ ‖y‖ ^ 2 - 2 * inner ℝ z y = 2}

theorem OrbitShape.sections (h : OrbitShape C T) (hd : 2 ≤ T.d) : SectionConclusion C T := by
  have hdim : Module.finrank ℝ C.vertical.orbitSpan = (T.d - 2) + 2 := by
    rw [h.realization.dimension, Nat.sub_add_cancel hd]
  obtain ⟨hc, hi, hg, hb⟩ :=
    lorentz_section_geodesic C.vertical.orbitSpan C.vertical.orbitE.property hdim
  refine ⟨hc, hi, hg, hb, chart_upperX C.vertical, chart_upperJ, upperX_distance C.vertical,
    upperJ_distance, upperX_mem_orbit C.vertical, upperJ_mem_orbit C.vertical, ?_, ?_⟩
  · intro he
    obtain ⟨hV, hS⟩ := h.vertical he
    exact ⟨hS, vertical_section C.vertical hV⟩
  · intro he
    obtain ⟨z, hz⟩ := h.hemisphere he
    exact ⟨z, hz, hemisphere_section C.vertical hz.graph⟩

/-- Theorem 8.2(b,c) in upper half-space for the prescribed order of the two core factors. -/
theorem section_conclusion {r : EndpointSurgery} (C : Euclidean D (firstCore r) a G)
    (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d) : SectionConclusion C T :=
  OrbitShape.sections C (orbit_shape C hs ho hd) (by omega)

/-- Pull back the Lorentz coordinates of the section by the marked isometry. -/
theorem OrbitShape.signature (h : OrbitShape C T) (hd : 2 ≤ T.d) :
    T.HasLorentzSignature 1 := by
  have hdim : Module.finrank ℝ C.vertical.orbitSpan = (T.d - 2) + 2 := by
    rw [h.realization.dimension, Nat.sub_add_cancel hd]
  obtain ⟨F, hF, _⟩ := h.realization.isometry
  obtain ⟨L, hL, _⟩ := section_coordinates C.vertical.orbitSpan C.vertical.orbitE.property hdim
  unfold HGM.Triple.HasLorentzSignature HGM.Triple.LorentzSpatial
  rw [show T.d - 1 = T.d - 2 + 1 by omega]
  refine ⟨(F.trans L).trans (hatLorentzEquiv (T.d - 2)), fun u v => ?_⟩
  rw [one_mul, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, hatLorentzEquiv_isom, hL]
  exact (hF u v).symm

end HGM.Lorentzian.RationalCore
