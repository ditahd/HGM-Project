import HGM.Core.FreeGroups.PingPong
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Projective images of real isometry groups

The projective image acts by permutations of the real projective space. For
isometries preserving the squared length of a given nonisotropic vector, the
only elements in the kernel are scalar signs. Consequently a homomorphism
preserving and reflecting signs descends to an injection of projective images.
-/

noncomputable section

namespace HGM.Lorentzian.ProjectiveSigns

open HGM.PingPong (projectiveAction)
open LinearMap (BilinForm)

/-- The scalar signs in the linear group. -/
abbrev signs (E : Type*) [AddCommGroup E] [Module ℝ E] : Subgroup (E ≃ₗ[ℝ] E) :=
  Subgroup.zpowers (LinearEquiv.neg ℝ)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem mem_signs (g : E ≃ₗ[ℝ] E) : g ∈ signs E ↔ g = 1 ∨ g = LinearEquiv.neg ℝ := by
  constructor
  · rw [signs, Subgroup.mem_zpowers_iff]
    rintro ⟨k, rfl⟩
    have hs : (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) ^ (2 : ℕ) = 1 := by
      ext x
      exact neg_neg x
    rw [zpow_eq_zpow_emod' k hs]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  · rintro (rfl | rfl)
    · exact (signs E).one_mem
    · exact Subgroup.mem_zpowers _

theorem projectiveAction_sign {g : E ≃ₗ[ℝ] E} (hg : g ∈ signs E) :
    projectiveAction g = 1 := by
  rcases (mem_signs g).mp hg with rfl | rfl
  · exact map_one _
  · apply HGM.PingPong.projectiveAction_eq_one_of_scalar _ (-1)
    ext x
    simp

theorem projectiveAction_eq_one_iff (B : BilinForm ℝ E) (e : E) (he : B e e ≠ 0)
    (g : E ≃ₗ[ℝ] E) (hg : B (g e) (g e) = B e e) :
    projectiveAction g = 1 ↔ g ∈ signs E := by
  refine ⟨fun hp => ?_, projectiveAction_sign⟩
  obtain ⟨r, hr⟩ := HGM.PingPong.scalar_of_projectiveAction_eq_one g hp
  have hx (x : E) : g x = r • x := congrArg (fun L : E →ₗ[ℝ] E => L x) hr
  have hr2 : r * r = 1 := by
    apply mul_right_cancel₀ he
    simpa only [hx, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, one_mul] using hg
  apply (mem_signs g).mpr
  rcases mul_self_eq_one_iff.mp hr2 with h | h
  · left
    ext x
    simp [hx, h]
  · right
    ext x
    simp [hx, h]

/-- The image of a linear group acting on real projective points. -/
abbrev proj (G : Subgroup (E ≃ₗ[ℝ] E)) : Subgroup (Equiv.Perm (Projectivization ℝ E)) :=
  (projectiveAction.comp G.subtype).range

/-- The projection from a linear group onto its projective image. -/
def project (G : Subgroup (E ≃ₗ[ℝ] E)) : G →* proj G :=
  (projectiveAction.comp G.subtype).rangeRestrict

/-- Adjoining the signs leaves the projective image unchanged. -/
theorem proj_sup_signs (H : Subgroup (F ≃ₗ[ℝ] F)) : proj (H ⊔ signs F) = proj H := by
  have hle : H ⊔ signs F ≤ (proj H).comap projectiveAction := by
    apply sup_le
    · exact fun h hh => ⟨⟨h, hh⟩, rfl⟩
    · intro h hh
      change projectiveAction h ∈ proj H
      rw [projectiveAction_sign hh]
      exact (proj H).one_mem
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    exact hle h.property
  · rintro _ ⟨h, rfl⟩
    exact ⟨⟨h.val, Subgroup.mem_sup_left h.property⟩, rfl⟩

/-- A sign-compatible lift lands projectively in the image of the unsigned group. -/
theorem embedding (G : Subgroup (E ≃ₗ[ℝ] E)) (H : Subgroup (F ≃ₗ[ℝ] F))
    (f : G →* ↥(H ⊔ signs F)) (hsign : ∀ g : G, g.val ∈ signs E ↔ (f g).val ∈ signs F)
    (B : BilinForm ℝ E) (e : E) (he : B e e ≠ 0) (hG : ∀ g : G, B (g.val e) (g.val e) = B e e)
    (C : BilinForm ℝ F) (u : F) (hu : C u u ≠ 0)
    (hf : ∀ g : G, C ((f g).val u) ((f g).val u) = C u u) :
    ∃ φ : proj G →* proj H, Function.Injective φ ∧
      ∀ g : G, (φ (project G g)).val = projectiveAction (f g).val := by
  have hle : H ⊔ signs F ≤ (proj H).comap projectiveAction :=
    fun h hh => (proj_sup_signs H) ▸ (project (H ⊔ signs F) ⟨h, hh⟩).property
  let q : G →* proj H :=
    ((projectiveAction.comp (H ⊔ signs F).subtype).comp f).codRestrict _ (fun g => hle (f g).property)
  have hk (g : G) : project G g = 1 ↔ q g = 1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (projectiveAction_eq_one_iff B e he _ (hG g)).trans
      ((hsign g).trans (projectiveAction_eq_one_iff C u hu _ (hf g)).symm)
  have hs : Function.Surjective (project G) := (projectiveAction.comp G.subtype).rangeRestrict_surjective
  let φ := (project G).liftOfSurjective hs ⟨q, fun g => (hk g).mp⟩
  have hc (g : G) : φ (project G g) = q g :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  refine ⟨φ, ?_, fun g => congrArg Subtype.val (hc g)⟩
  apply φ.ker_eq_bot_iff.mp
  apply le_bot_iff.mp
  intro p hp
  obtain ⟨g, rfl⟩ := hs p
  exact (hk g).mpr ((hc g).symm.trans hp)

end HGM.Lorentzian.ProjectiveSigns
