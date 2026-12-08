import HGM.Lorentzian.OriginInterlace.SurgeryOrder
import HGM.Lorentzian.IntrinsicADE.CompanionVertical
import HGM.Lorentzian.Vertical.HemisphereCenter
import HGM.Lorentzian.Vertical.HemisphereGraph
import HGM.Lorentzian.Vertical.HemisphereTransfer
import HGM.Lorentzian.Vertical.AmbientRealization

/-!
# The shape of the marked orbit in all four surgeries

We use the orbit itself as the representation space. In the hemisphere
case its inclusion in the graph gives an upper bound on its dimension.
The companion isometry attains that bound, giving equality of subspaces.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth VerticalRealization

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool}
  {a : E D} {G : LinearMap.BilinForm ℚ (E D)} (C : Euclidean D b a G) {T : HGM.Triple}

theorem Euclidean.rotation_finite : IsOfFinOrder C.R := by
  obtain ⟨k, hk, hp⟩ := (R_finite_squarefree D b).1.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, LinearEquiv.toLinearMap_injective ?_⟩
  apply LinearMap.ext_on C.spanning
  rintro _ ⟨x, rfl⟩
  change (C.R ^ k) (C.emb x) = C.emb x
  rw [← zpow_natCast, ← C.map_rotation_zpow, zpow_natCast, hp]
  rfl

/-- The center, its defining equation and uniqueness, the full orbit
graph and the transverse dimension in Theorem 8.2(b). -/
structure HemisphereShape (n : ℕ) (z : EuclideanSpace ℝ (Fin D.m)) : Prop where
  in_span : z ∈ C.vertical.S
  rational : z ∈ Set.range C.emb
  nonzero : z ≠ 0
  center : z - C.R z = C.vertical.β
  unique : ∀ w, w - C.R w = C.vertical.β → w = z
  graph : C.vertical.orbitSpan = C.vertical.hemisphere z
  dimension : Module.finrank ℝ C.vertical.S + 1 = n
  transverse : Module.finrank ℝ ↥(C.vertical.S ⊓ (ℝ ∙ z)ᗮ) + 2 = n
  finite : IsOfFinOrder (XHatR C.R C.hR C.vertical.β) ∧ IsOfFinOrder C.vertical.orbitX

private theorem beta_ne_zero (h : 0 < Module.finrank ℝ C.vertical.S) : C.vertical.β ≠ 0 := by
  intro he
  have hs : C.vertical.S = ⊥ := by
    change rotationSpan C.R C.vertical.β = ⊥
    rw [he]
    exact bot_unique (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp))
  rw [hs, finrank_bot] at h
  exact (Nat.lt_irrefl _ h)

theorem Euclidean.hemisphere_realization (hs : SurgeryRel P Q (hemisphereRow b) T)
    (ho : Odd T.d) (hd : 5 ≤ T.d) :
    C.vertical.AmbientRealization T ∧ ∃ z, HemisphereShape C T.d z := by
  let V := C.vertical
  have hm : V.Moments T := by
    cases b
    · exact V.moments_of_S0 hs _ C.ha rfl C.char₀ C.char₁
    · exact V.moments_of_Sminus hs _ C.ha rfl C.char₀ C.char₁
  obtain ⟨z, hS, hz, hrat, hu⟩ := C.exists_hemisphere_center hs
  have hle := V.orbitSpan_le_hemisphere hz
  have hdim : Module.finrank ℝ (V.hemisphere z) ≤ T.d := by
    rw [V.finrank_hemisphere]
    exact C.hemisphere_dim_le hs
  have h := V.ambient_realization T ho hm ((Submodule.finrank_mono hle).trans hdim)
  have hgraph : V.orbitSpan = V.hemisphere z :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [h.dimension]; exact hdim)
  have hn : Module.finrank ℝ C.vertical.S + 1 = T.d := by
    rw [← V.finrank_hemisphere z, ← hgraph, h.dimension]
  have hnz : z ≠ 0 := by
    intro hzero
    apply beta_ne_zero C (by omega)
    rw [← hz, hzero, map_zero, sub_self]
  have hsect := C.vertical.finrank_section hS hnz
  exact ⟨h, z, hS, hrat, hnz, hz, hu, hgraph, hn, by omega,
    V.hemisphere_finite hz C.rotation_finite⟩

/-- The dividing condition in the paper is the eigenvalue 1 of R. -/
structure OrbitShape (T : HGM.Triple) : Prop where
  realization : C.vertical.AmbientRealization T
  positive_gap : 2 < T.traceDifference
  endpoint : Module.End.HasEigenvalue C.R.toLinearMap 1 ↔ T.kappa2 = 3
  vertical : Module.End.HasEigenvalue C.R.toLinearMap 1 →
    C.vertical.orbitSpan = C.vertical.V ∧ Module.finrank ℝ C.vertical.S + 2 = T.d
  hemisphere : ¬ Module.End.HasEigenvalue C.R.toLinearMap 1 → ∃ z, HemisphereShape C T.d z

private theorem vertical_shape (hs : SurgeryRel P Q (verticalRow b) T) (ho : Odd T.d) :
    OrbitShape C T := by
  have h := C.vertical_conclusion hs ho
  have hs' : C.vertical.orbitSpan = C.vertical.V := h.orbitSpan.symm
  have hd : Module.finrank ℝ C.vertical.orbitSpan = T.d := by
    rw [hs', C.vertical.finrank_V, h.dimension]
  obtain ⟨v, hv, hfix⟩ := C.fixed_of_vertical hs ho
  have hspec : Module.End.HasEigenvalue C.R.toLinearMap 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hfix), hv⟩
  have hk := (surgery_multiplicities D hs ho).2
  have hk' : T.kappa2 = 3 := by cases b <;> exact hk
  exact ⟨C.vertical.ambient_realization T ho h.moments hd.le, h.traceGap.2,
    ⟨fun _ => hk', fun _ => hspec⟩, fun _ => ⟨hs', h.dimension⟩, fun he => (he hspec).elim⟩

private theorem hemisphere_shape (hs : SurgeryRel P Q (hemisphereRow b) T)
    (ho : Odd T.d) (hd : 5 ≤ T.d) : OrbitShape C T := by
  obtain ⟨h, z, hz⟩ := C.hemisphere_realization hs ho hd
  have hβ := beta_ne_zero C (by have := hz.dimension; omega)
  have hg : 2 < T.traceDifference := by
    rw [h.traceFormula]
    linarith [real_inner_self_pos.mpr hβ]
  have hspec : ¬ Module.End.HasEigenvalue C.R.toLinearMap 1 := by
    intro he
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    exact hv.2 (C.hemisphere_no_fixed hs v (by simpa using hv.apply_eq_smul))
  have hk := (surgery_multiplicities D hs ho).2
  have hk' : T.kappa2 = 1 := by cases b <;> exact hk
  exact ⟨h, hg, iff_of_false hspec (by omega), fun he => (hspec he).elim, fun _ => ⟨z, hz⟩⟩

/-- Theorem 8.2(a–c) on the marked linear orbit, for the prescribed order. -/
theorem orbit_shape {r : EndpointSurgery} (C : Euclidean D (firstCore r) a G)
    (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d) : OrbitShape C T := by
  cases r with
  | S0 => exact hemisphere_shape C hs ho hd
  | S2 => exact vertical_shape C hs ho
  | Splus => exact vertical_shape C hs ho
  | Sminus => exact hemisphere_shape C hs ho hd

theorem surgery_integral_defects {r : EndpointSurgery} (hs : SurgeryRel P Q r T) :
    ∃ p q : ℤ[X], p.map (Int.castRingHom ℝ) = T.p.poly ∧
      q.map (Int.castRingHom ℝ) = T.q.poly := by
  cases r with
  | S0 => exact surgery_S0_integral hs
  | S2 => exact surgery_S2_integral hs
  | Splus => exact surgery_integral hs
  | Sminus => exact surgery_Sminus_integral hs

end HGM.Lorentzian.RationalCore
