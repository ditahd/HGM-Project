import HGM.Lorentzian.RationalCore.EuclideanDefs
import HGM.Lorentzian.Vertical.Core
import HGM.Lorentzian.Vertical.Paper

/-!
# From the finite companion core to the two vertical surgeries

The first surgery uses the companion of P as S₀. The last uses the
companion of Q. In both cases R is the negative of S₀ after real extension.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth VerticalRealization

/-- Match the choice of first companion to the corresponding vertical surgery. -/
def verticalRow (b : Bool) : EndpointSurgery := if b then .S2 else .Splus

/-- The vertical part of Theorem 8.2 and Lemma 10.1 on the same model.
The extra polynomial identity belongs to the last surgery only. -/
structure VerticalConclusion (P Q : ℤ[X]) (b : Bool) (T : HGM.Triple)
    {N : ℕ} (V : VerticalRealization.Data N) : Prop where
  moments : V.Moments T
  traceGap : T.traceDifference = 2 + inner ℝ V.β V.β / 2 ∧ 2 < T.traceDifference
  dimension : Module.finrank ℝ V.S + 2 = T.d
  polynomial : minpoly ℝ V.X.toLinearMap = charpolyX T
  orbitSpan : V.V = Submodule.span ℝ
    (Set.range fun i : ℤ => ((XHatR V.R V.hR V.β) ^ i) (eHatR N))
  isometry : ∃ F : T.ModelSpace ≃ₗ[ℝ] V.V,
    (∀ u v, V.B (F u) (F v) = T.orthogonalForm u v) ∧ F T.e = V.e ∧
    (∀ v, F (T.system.X v) = V.X (F v)) ∧ (∀ v, F (T.system.U v) = -V.J (F v))
  rationalIsometry : ∃ (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly), V.PaperCompanionRealization T p q hp hq
  orbitLattice : VerticalOrbitLattice.OrbitProperties V.B V.X V.J V.L₀
  quotient : ∀ L : Submodule ℤ V.V, L = V.Lplus ∨ (L = V.L₀ ∧ V.r ∈ V.L₀) →
    ∃ hL : VerticalOrbitLattice.CuspLattice V.B V.X V.J V.σ V.Z L,
      CuspReflection.IsVirtuallyAbelian
        ((V.verticalGroup L hL).map (QuotientGroup.mk' (V.reflections L))) ∧
      (¬ CuspReflection.IsVirtuallyAbelian (⊤ : Subgroup (V.orthPlus L ⧸ V.reflections L)) →
        ∃ (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
          (hq : q.map (Int.castRingHom ℝ) = T.q.poly),
          HGM.CompanionCoordinates.Thin T p q hp hq)
  sphere : b = false →
    let v := aeval V.X.toLinearMap
      ((VerticalSphereIdentity.spherePolynomial Q).map (Int.castRingHom ℝ)) V.e
    v = (2 * (↑(P.eval (-1)) : ℝ)) • V.c ∧
      (P.eval (-1) = 1 → V.r = V.e - v ∧ V.r ∈ V.L₀ ∧ V.Lplus = V.L₀)

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    {G : LinearMap.BilinForm ℚ (E D)} {T : HGM.Triple}

/-- Choose the ambient data from the prescribed exceptional vector. -/
def Euclidean.vertical (C : Euclidean D b a G) : VerticalRealization.Data D.m :=
  ofCore C.R C.hR (C.emb a)

theorem Euclidean.vertical_conclusion (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (verticalRow b) T) (ho : Odd T.d) :
    VerticalConclusion P Q b T C.vertical := by
  let V := C.vertical
  have hdata : V.Moments T ∧ Module.finrank ℝ V.S + 2 ≤ T.d ∧
      VerticalOrbitLattice.OrbitProperties V.B V.X V.J V.L₀ := by
    cases b
    · exact ⟨V.moments_of_surgery hs _ C.ha rfl C.char₀ C.char₁,
        ofCore_dim_le hs _ C.hR _ C.char₀ _ C.char₁,
        (even_vertical_lattices C.R C.hR _ C.ha hs ho C.char₀ C.char₁).1⟩
    · exact ⟨V.moments_of_S2 hs _ C.ha rfl C.char₀ C.char₁,
        ofCore_dim_le_S2 C.R C.hR _ hs C.char₁,
        (odd_vertical_lattices C.R C.hR _ C.ha hs ho C.char₀ C.char₁).1⟩
  obtain ⟨hm, hd, hL⟩ := hdata
  obtain ⟨hdim, hpoly⟩ := V.vertical_orbit_parameters T ho hm hd
  have hδ : T.traceDifference = 2 + inner ℝ V.β V.β / 2 := by
    obtain ⟨F, hB, he, hX, _⟩ := V.realization T ho hm hd
    rw [← orthogonalForm_e_X_e T ho, ← hB, hX, he]
    change Q2R D.m (eHatR D.m) (XHatR V.R V.hR V.β (eHatR D.m)) = _
    simpa [betaPowR] using Q2R_eHatR_XHatR_pow V.R V.hR V.β 1
  have hsign : 0 ≤ T.traceDifference := by
    rw [hδ, real_inner_self_eq_norm_sq]
    positivity
  have hgap := V.abs_delta_gt_two T ho hm hd
  rw [abs_of_nonneg hsign] at hgap
  refine ⟨hm, ⟨hδ, hgap⟩, hdim, hpoly, V.ambient_orbit_span T ho hm hd,
    V.realization T ho hm hd, ?_, hL, ?_, ?_⟩
  · have hi : ∃ p q : ℤ[X], p.map (Int.castRingHom ℝ) = T.p.poly ∧
        q.map (Int.castRingHom ℝ) = T.q.poly := by
      cases b
      · exact surgery_integral hs
      · exact surgery_S2_integral hs
    obtain ⟨p, q, hp, hq⟩ := hi
    exact ⟨p, q, hp, hq, V.paper_companion_realization T p q hp hq ho hm hd⟩
  · apply cusp_quotient_of_core (P₀ := P) (Q₀ := Q) C.R C.hR _ C.ha ho
    cases b
    · exact Or.inl ⟨hs, C.char₀, C.char₁⟩
    · exact Or.inr ⟨hs, C.char₀, C.char₁⟩
  · intro hb
    subst b
    exact even_vertical_sphere C.R C.hR _ C.ha hs ho C.char₀ C.char₁

end HGM.Lorentzian.RationalCore
