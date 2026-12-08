import HGM.Lorentzian.OriginInterlace.SurgerySections
import HGM.Lorentzian.OriginInterlace.ForwardSurgery
import HGM.Lorentzian.OriginInterlace.SurgerySeries
import HGM.Lorentzian.IntrinsicADE.ADE
import HGM.Lorentzian.IntrinsicADE.ADEContainment
import HGM.Lorentzian.IntrinsicADE.ADENormalizer
import HGM.Lorentzian.IntrinsicADE.CompanionAmbientEmbedding
import HGM.Lorentzian.Vertical.AmbientRationalPullback

/-!
# Universal ADE realization (Theorem 8.2)

The first entry point fixes the surgery and allows any rational exceptional
vector in the indicated order. The last starts with the literal integral
companions and recovers both the core and the surgery.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} {T : HGM.Triple}

/-- The linear and geometric statements use the same rotation, pole and orbit.
The ambient group embedding intertwines the action through the displayed
marked isometry and the change from ascending coefficient coordinates. -/
structure UniversalConclusion (M : Model D b a) (T : HGM.Triple) : Prop where
  shape : OrbitShape M.space T
  sections : SectionConclusion M.space T
  lorentzian : T.Lorentzian
  series : M.space.ambientSeries = cayleySeries ^ 2 * M.space.coreSeries ∧
    M.space.ambientSeries = T.functionSeries
  rational : ∃ (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly), Ambient.PaperRealization D b a M.form T p q hp hq
  dense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
    HGM.OrthogonalGeneration.orthogonalGroup T.complexQ
  generators : XHatR M.space.R M.space.hR M.space.vertical.β ∈ M.deltaPrime ∧
    JHatR D.m ∈ M.deltaPrime
  discrete : ∀ (k : ℕ) (B : Module.Basis (Fin k) ℝ (HatR D.m)),
    DiscreteTopology (M.signedDelta.map (HGM.Zariski.matrixOfEquiv B))
  embedding : ∃ F : T.ModelSpace ≃ₗ[ℝ] M.space.vertical.orbitSpan,
    (∀ u v, M.space.vertical.orbitB (F u) (F v) = T.orthogonalForm u v) ∧
    F T.e = M.space.vertical.orbitE ∧
    (∀ v, F (T.system.X v) = M.space.vertical.orbitX (F v)) ∧
    (∀ v, F (T.system.U v) = -M.space.vertical.orbitJ (F v)) ∧
    M.CompanionEmbedding T (M.space.vertical.orbitSpan.subtype.comp F.toLinearMap)

theorem Model.universal_conclusion {r : EndpointSurgery} (M : Model D (firstCore r) a)
    (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d) : UniversalConclusion M T := by
  have h := orbit_shape M.space hs ho hd
  obtain ⟨p, q, hp, hq⟩ := surgery_integral_defects hs
  have hrat := Ambient.paperRealization M.space M.space.vertical rfl rfl
    (h.realization.rationalIsometry p q hp hq)
  have ha : T.Admissible := by
    unfold HGM.Triple.Admissible
    rw [(surgery_multiplicities D hs ho).2]
    split_ifs <;> omega
  refine ⟨h, OrbitShape.sections M.space h (by omega),
    ⟨ha, ho, OrbitShape.signature M.space h (by omega), by omega⟩, OrbitShape.series M.space h,
    ⟨p, q, hp, hq, hrat⟩,
    zariski_dense_of_abs_delta_gt_two T ho (lt_of_lt_of_le h.positive_gap (le_abs_self _)),
    ⟨M.X_mem_deltaPrime, M.J_mem_deltaPrime⟩, fun _ B => M.signedDelta_discrete B, ?_⟩
  obtain ⟨F, hF, he, hX, hU⟩ := h.realization.isometry
  have hβ : M.space.vertical.β ≠ 0 := by
    intro hz
    have hδ := h.positive_gap
    rw [h.realization.traceFormula, hz, inner_zero_left] at hδ
    linarith
  refine ⟨F, hF, he, hX, hU, M.companion_ambient_embedding T _ ?_ ?_ ?_ ?_ hβ⟩
  · exact Subtype.val_injective.comp F.injective
  · exact congrArg Subtype.val he
  · exact fun v => congrArg Subtype.val (hX v)
  · exact fun v => congrArg Subtype.val (hU v)

/-- Proposition 8.1 and Theorem 8.2 on a single companion model. -/
theorem universal_ade_realization (D : InterlacingData P Q) (r : EndpointSurgery) (a : E D)
    (ha : a ≠ 0) (he : ∃ x, x - S D (!(firstCore r)) ((S D (firstCore r)).symm x) = a)
    (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d) :
    ∃ M : Model D (firstCore r) a,
      ADEDecomposition D (firstCore r) a M.form ∧ UniversalConclusion M T := by
  obtain ⟨M, hM⟩ := universal_ade_decomposition D (firstCore r) a ha he
  exact ⟨M, hM, M.universal_conclusion hs ho hd⟩

/-- Start with the interlacing core alone. The parity rule of (7.10)
and the lower bound on the output degree suffice to construct the triple. -/
theorem realization_of_interlacing (D : InterlacingData P Q) (r : EndpointSurgery)
    (a : E D) (ha : a ≠ 0) (he : ∃ x, x - S D (!(firstCore r)) ((S D (firstCore r)).symm x) = a)
    (hr : permittedSurgery r D.m) (hd : 5 ≤ surgeryDegree r D.m) :
    ∃ T : HGM.Triple, Odd T.d ∧ T.d = surgeryDegree r D.m ∧ SurgeryRel P Q r T ∧
      ∃ M : Model D (firstCore r) a,
        ADEDecomposition D (firstCore r) a M.form ∧ UniversalConclusion M T := by
  obtain ⟨T, ho, hn, hs⟩ := exists_forward_surgery D r hr
  exact ⟨T, ho, hn, hs, universal_ade_realization D r a ha he hs ho (hn.symm ▸ hd)⟩

/-- All data required for the construction are supplied, including the
interlacing pair, its order and the exceptional vector. -/
def HasADEModel (T : HGM.Triple) : Prop :=
  ∃ (P Q : ℤ[X]) (r : EndpointSurgery), InterlacingPair P Q ∧ SurgeryRel P Q r T ∧
    ∃ (D : InterlacingData P Q) (M : Model D (firstCore r) (seed D (firstCore r))),
      ADEDecomposition D (firstCore r) (seed D (firstCore r)) M.form ∧ UniversalConclusion M T

theorem realization_of_lorentzian (T : HGM.Triple) (p q : ℤ[X])
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 5 ≤ T.d) (ho : Odd T.d)
    (hp : p.map (Int.castRingHom ℝ) = T.p.poly) (hq : q.map (Int.castRingHom ℝ) = T.q.poly) :
    HasADEModel T := by
  obtain ⟨s, B, rfl⟩ := lorentzian_exists_angleBlock T hLor huc (by omega)
  have hs : 2 ≤ s := by rw [B.toTriple_dim] at hd; omega
  obtain ⟨P, Q, r, hi, _, _, hr⟩ := angleBlock_undo_surgery hs B p q hp hq
  obtain ⟨D⟩ := data_of_interlacing hi
  exact ⟨P, Q, r, hi, hr, D, universal_ade_realization D r _ (seed_ne_zero D _) (seed_exceptional D _) hr ho hd⟩

open HGM.CompanionCoordinates

/-- No ordered core, invariant core form, or moment matching is assumed.
We orient the original pair by the simple sign convention at zero. -/
theorem realization_of_raw_integral_companions
    {n : ℕ} (F G : ℤ[X]) (hFm : F.Monic) (hGm : G.Monic)
    (hFd : F.natDegree = n + 1) (hGd : G.natDegree = n + 1) (hd5 : 5 ≤ n + 1)
    (hcop : IsCoprime (F.map (Int.castRingHom ℝ)) (G.map (Int.castRingHom ℝ)))
    (hFuc : HGM.UnitCircle.UnitCircleRoots (F.map (Int.castRingHom ℝ)))
    (hGuc : HGM.UnitCircle.UnitCircleRoots (G.map (Int.castRingHom ℝ)))
    (B : LinearMap.BilinForm ℝ (Coordinates n)) (hBs : B.IsSymm) (hBn : B.Nondegenerate)
    (hF : ∀ v w,
      B (companion (coefficients (F.map (Int.castRingHom ℝ)) n) v)
        (companion (coefficients (F.map (Int.castRingHom ℝ)) n) w) = B v w)
    (hG : ∀ v w,
      B (companion (coefficients (G.map (Int.castRingHom ℝ)) n) v)
        (companion (coefficients (G.map (Int.castRingHom ℝ)) n) w) = B v w)
    (C : Coordinates n ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) (s : ℝ) (hs : s ≠ 0)
    (hC : ∀ v w, B v w = s * HGM.Lorentz.pairing (C v) (C w)) :
    ∃ T : HGM.Triple, T.d = n + 1 ∧ Odd T.d ∧
      ((T.f = F.map (Int.castRingHom ℝ) ∧ T.g = G.map (Int.castRingHom ℝ)) ∨
       (T.f = G.map (Int.castRingHom ℝ) ∧ T.g = F.map (Int.castRingHom ℝ))) ∧
      HasADEModel T := by
  obtain ⟨hodd, T, p, q, hp, hq, hLor, huc, hd, hspec⟩ :=
    exists_integral_lorentzian_triple_of_literal_companions
      F G hFm hGm hFd hGd (by omega) hcop hFuc hGuc B hBs hBn hF hG C s hs hC
  have ho : Odd T.d := hd.symm ▸ hodd
  exact ⟨T, hd, ho, hspec, realization_of_lorentzian T p q hLor huc (hd.symm ▸ hd5) ho hp hq⟩

end HGM.Lorentzian.RationalCore
