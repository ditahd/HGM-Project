import HGM.Monoid.Triples.ThinFamilies
import HGM.Lorentzian.Vertical.AmbientFaithful
import HGM.Lorentzian.IntrinsicADE.IntertwiningPair

/-!
# Embedding the companion group in the ambient extension

The distinguished words `J X` and `-X` lift the two companion matrices.
Faithfulness on the pole orbit shows that these lifts preserve all relations,
including equality up to a scalar sign.
-/

noncomputable section

namespace HGM.Lorentzian

open ProjectiveSigns

/-- After adjoining the sign, the companion and geometric generators give the
same subgroup. This works equally on the rational and real cyclic spans. -/
theorem signed_companion_closure {G : Type*} [Group G] (X J S : G) :
    Subgroup.closure {J * X, S * X} ⊔ Subgroup.zpowers S =
      Subgroup.closure {X, J} ⊔ Subgroup.zpowers S := by
  let H := Subgroup.closure {X, J} ⊔ Subgroup.zpowers S
  let K := Subgroup.closure {J * X, S * X} ⊔ Subgroup.zpowers S
  apply le_antisymm <;> refine sup_le ((Subgroup.closure_le _).mpr ?_) le_sup_right
  · have hx : X ∈ H := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    have hj : J ∈ H := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    have hs : S ∈ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers S)
    exact Set.pair_subset_iff.mpr ⟨H.mul_mem hj hx, H.mul_mem hs hx⟩
  · have ha : J * X ∈ K := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    have hb : S * X ∈ K := Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    have hs : S ∈ K := Subgroup.mem_sup_right (Subgroup.mem_zpowers S)
    have hx : X ∈ K := by simpa using K.mul_mem (K.inv_mem hs) hb
    have hj : J ∈ K := by simpa using K.mul_mem ha (K.inv_mem hx)
    exact Set.pair_subset_iff.mpr ⟨hx, hj⟩

/-- On the realized subspace the two generating pairs give exactly the same
projective group, with no sign adjoined. -/
theorem projective_companion_closure {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X J : E ≃ₗ[ℝ] E) :
    proj (Subgroup.closure {J * X, LinearEquiv.neg ℝ * X}) =
      proj (Subgroup.closure {X, J}) := by
  have h := congrArg (proj (E := E)) (signed_companion_closure X J (LinearEquiv.neg ℝ))
  simpa only [proj_sup_signs] using h

namespace RationalCore.Model

open Polynomial McKeeSmyth HGM.CompanionCoordinates

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a)

/-- The linear lift sends the two companion matrices to the prescribed
ambient transformations and intertwines every element. Projectivization
gives a compatible embedding into the image of the unsigned extension. -/
def CompanionEmbedding (T : HGM.Triple) (i : T.ModelSpace →ₗ[ℝ] HatR D.m) : Prop :=
  let h : T.d = (T.d - 1) + 1 := by have := T.dimension_pos; omega
  let j := i.comp (sigma T h).toLinearMap
  let L := system T h
  let X := M.ambientX
  let J := JHatR D.m
  ∃ f : T.companionRealGroup →* M.signedDelta, Function.Injective f ∧
    (f ⟨L.A, Subgroup.subset_closure (by simp [L])⟩).val = J * X ∧
    (f ⟨L.B, Subgroup.subset_closure (by simp [L])⟩).val = LinearEquiv.neg ℝ * X ∧
    (M.signedDelta.subtype.comp f).range = Subgroup.closure {J * X, LinearEquiv.neg ℝ * X} ∧
    (∀ g v, j (g.val v) = (f g).val (j v)) ∧
    ∃ φ : proj T.companionRealGroup →* proj M.deltaPrime, Function.Injective φ ∧
      ((proj M.deltaPrime).subtype.comp φ).range = proj (Subgroup.closure {X, J}) ∧
      ∀ g, (φ (project T.companionRealGroup g)).val = HGM.PingPong.projectiveAction (f g).val

/-- Theorem 8.2, literal linear and projective containment. -/
theorem companion_ambient_embedding (T : HGM.Triple) (i : T.ModelSpace →ₗ[ℝ] HatR D.m)
    (hi : Function.Injective i) (he : i T.e = eHatR D.m)
    (hX : ∀ v, i (T.system.X v) = M.ambientX (i v))
    (hU : ∀ v, i (T.system.U v) = -JHatR D.m (i v))
    (hβ : M.space.emb a + M.space.R (M.space.emb a) ≠ 0) :
    M.CompanionEmbedding T i := by
  have hd : T.d = (T.d - 1) + 1 := by have := T.dimension_pos; omega
  let j := i.comp (sigma T hd).toLinearMap
  let L := system T hd
  let X := M.ambientX
  let J := JHatR D.m
  let Γ := T.companionRealGroup
  let H := Subgroup.closure {J * X, LinearEquiv.neg ℝ * X}
  have hH : H ≤ M.signedOrbitGroup := by
    have h : H ⊔ signs (HatR D.m) = M.signedOrbitGroup :=
      signed_companion_closure X J (LinearEquiv.neg ℝ)
    rw [← h]
    exact le_sup_left
  have hj : Function.Injective j := hi.comp (sigma T hd).injective
  have hje : j L.e = eHatR D.m := (congrArg i (sigma_e T hd)).trans he
  have hjX (v) : j (L.X v) = X (j v) := (congrArg i (sigma_X T hd v)).trans (hX _)
  have hjU (v) : j (L.U v) = -J (j v) := (congrArg i (sigma_U T hd v)).trans (hU _)
  have hA (v) : j (L.A v) = (J * X) (j v) := by
    rw [L.A_apply, map_neg, hjU, neg_neg, hjX, LinearEquiv.mul_apply]
  have hB (v) : j (L.B v) = ((LinearEquiv.neg ℝ : HatR D.m ≃ₗ[ℝ] HatR D.m) * X) (j v) := by
    rw [L.B_apply, map_neg, hjX]
    rfl
  have horb (k : ℕ) : j ((L.X ^ k) L.e) = (X ^ k) (eHatR D.m) := by
    induction k with
    | zero => exact hje
    | succ k ih => rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hjX, ih]
  have hker (g) (hg : g ∈ M.signedOrbitGroup) (hfix : ∀ v, g (j v) = j v) : g = 1 := by
    apply M.faithful_on_orbit hβ hg
    intro k
    rw [← horb k, hfix]
  obtain ⟨t, htA, htB, ht⟩ := intertwining_pair_literal j L.A L.B (J * X)
    (LinearEquiv.neg ℝ * X) hj hA hB (fun g hg => hker g (hH hg))
  let f : Γ →* M.signedDelta :=
    (Subgroup.inclusion (hH.trans M.signedOrbitGroup_le)).comp t.toMonoidHom
  have hf (g : Γ) (v) : j (g.val v) = (f g).val (j v) := ht g v
  have hfi : Function.Injective f := by
    intro g h hfg
    have heq : (f g).val = (f h).val := congrArg Subtype.val hfg
    exact t.injective (Subtype.ext heq)
  have hr : (M.signedDelta.subtype.comp f).range = H := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      exact (t g).property
    · intro x hx
      obtain ⟨g, hg⟩ := t.surjective ⟨x, hx⟩
      exact ⟨g, congrArg Subtype.val hg⟩
  have hsign (g : Γ) : g.val ∈ signs _ ↔ (f g).val ∈ signs (HatR D.m) := by
    rw [mem_signs, mem_signs]
    constructor
    · rintro (h | h)
      · left
        have h' : g = 1 := Subtype.ext h
        rw [h', map_one]
        rfl
      · right
        have hm : LinearEquiv.neg ℝ * (f g).val = 1 := by
          apply hker _ (M.signedOrbitGroup.mul_mem
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (hH (t g).property))
          intro v
          change -(f g).val (j v) = j v
          rw [← hf, h]
          change -j (-v) = j v
          rw [map_neg, neg_neg]
        exact eq_inv_of_mul_eq_one_right hm
    · rintro (h | h)
      · left
        apply LinearEquiv.ext
        intro v
        exact hj (by rw [hf, h]; rfl)
      · right
        apply LinearEquiv.ext
        intro v
        change g.val v = -v
        exact hj (by rw [hf, h, map_neg]; rfl)
  let C := Q2R D.m
  let B := C.comp j j
  have hu : C (eHatR D.m) (eHatR D.m) ≠ 0 := by rw [Q2R_eHatR_eHatR]; norm_num
  have hb : B L.e L.e ≠ 0 := by change C (j L.e) (j L.e) ≠ 0; rwa [hje]
  have hq (g : Γ) : B (g.val L.e) (g.val L.e) = B L.e L.e := by
    change C (j (g.val L.e)) (j (g.val L.e)) = C (j L.e) (j L.e)
    rw [hf]
    exact M.signedDelta_preserves_Q (f g).property _ _
  obtain ⟨φ, hφ, hc⟩ := embedding Γ M.deltaPrime f hsign B L.e hb hq C _ hu
    (fun g => M.signedDelta_preserves_Q (f g).property _ _)
  refine ⟨f, hfi, htA, htB, hr, hf, φ, hφ, ?_, hc⟩
  rw [← projective_companion_closure]
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    obtain ⟨g, rfl⟩ := (HGM.PingPong.projectiveAction.comp Γ.subtype).rangeRestrict_surjective p
    exact ⟨t g, (hc g).symm⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := t.surjective x
    exact ⟨project Γ g, hc g⟩

end RationalCore.Model
end HGM.Lorentzian
