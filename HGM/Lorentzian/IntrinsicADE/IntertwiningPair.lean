import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Real.Basic

/-!
# Lifting a two-generator representation

Track each word's actions on the model and the ambient space together.
If the ambient action on the model image is faithful and the model embeds,
this gives an equivalence preserving both generators.
-/

noncomputable section

namespace HGM.Lorentzian

namespace IntertwiningPair

variable {G H : Type*} [Group G] [Group H]

private theorem map_pair (p : G →* H) (a b : G) :
    (Subgroup.closure {a, b}).map p = Subgroup.closure {p a, p b} := by
  rw [MonoidHom.map_closure, Set.image_pair]

private def project (p : G →* H) (a b : G) :
    Subgroup.closure {a, b} →* Subgroup.closure {p a, p b} :=
  (MulEquiv.subgroupCongr (map_pair p a b)).toMonoidHom.comp
    (p.subgroupMap (Subgroup.closure {a, b}))

private theorem project_surjective (p : G →* H) (a b : G) :
    Function.Surjective (project p a b) :=
  (MulEquiv.subgroupCongr (map_pair p a b)).surjective.comp
    (p.subgroupMap_surjective _)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private theorem intertwine (i : E →ₗ[ℝ] F) (p : G →* (E ≃ₗ[ℝ] E)) (q : G →* (F ≃ₗ[ℝ] F))
    (a b : G) (ha : ∀ v, i (p a v) = q a (i v)) (hb : ∀ v, i (p b v) = q b (i v))
    {x : G} (hx : x ∈ Subgroup.closure {a, b}) : ∀ v, i (p x v) = q x (i v) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one => intro v; rw [map_one, map_one]; rfl
  | mul x y _ _ ix iy =>
      intro v
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ix, iy]
  | inv x _ ih =>
      intro v
      rw [map_inv, map_inv]
      apply (q x).injective
      change q x (i ((p x).symm v)) = q x ((q x).symm (i v))
      rw [← ih, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end IntertwiningPair

open IntertwiningPair

/-- A faithful action on the model image identifies the two generated groups
by an equivalence sending both generators to their prescribed lifts. -/
theorem intertwining_pair_literal
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (i : E →ₗ[ℝ] F) (A B : E ≃ₗ[ℝ] E) (X J : F ≃ₗ[ℝ] F) (hi : Function.Injective i)
    (hA : ∀ v, i (A v) = X (i v)) (hB : ∀ v, i (B v) = J (i v))
    (hker : ∀ g ∈ Subgroup.closure {X, J}, (∀ v, g (i v) = i v) → g = 1) :
    ∃ f : Subgroup.closure {A, B} ≃* Subgroup.closure {X, J},
      (f ⟨A, Subgroup.subset_closure (by simp)⟩).val = X ∧
      (f ⟨B, Subgroup.subset_closure (by simp)⟩).val = J ∧
      ∀ g v, i (g.val v) = (f g).val (i v) := by
  let T := (E ≃ₗ[ℝ] E) × (F ≃ₗ[ℝ] F)
  let a : T := (A, X)
  let b : T := (B, J)
  let P := Subgroup.closure {a, b}
  let p : T →* (E ≃ₗ[ℝ] E) := MonoidHom.fst _ _
  let q : T →* (F ≃ₗ[ℝ] F) := MonoidHom.snd _ _
  let f : P →* Subgroup.closure {A, B} := project p a b
  let g : P →* Subgroup.closure {X, J} := project q a b
  have hv (t : P) (v : E) : i ((f t).val v) = (g t).val (i v) :=
    intertwine i p q a b hA hB t.property v
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro t ht
    have h : (g t).val = 1 := by
      apply hker _ (g t).property
      intro v
      rw [← hv, ht]
      rfl
    exact Subtype.ext (Prod.ext (congrArg Subtype.val ht) h)
  have hg : Function.Injective g := by
    intro t u he
    have h : (f t).val = (f u).val := by
      apply LinearEquiv.ext
      intro v
      apply hi
      rw [hv, hv, he]
    exact Subtype.ext (Prod.ext h (congrArg Subtype.val he))
  let F₁ := MulEquiv.ofBijective f ⟨hf, project_surjective p a b⟩
  let F₂ := MulEquiv.ofBijective g ⟨hg, project_surjective q a b⟩
  let e := F₁.symm.trans F₂
  have he (t : P) : e (f t) = g t := by
    change F₂ (F₁.symm (F₁ t)) = F₂ t
    rw [F₁.symm_apply_apply]
  refine ⟨e, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (he ⟨a, Subgroup.subset_closure (by simp)⟩)
  · exact congrArg Subtype.val (he ⟨b, Subgroup.subset_closure (by simp)⟩)
  · intro u v
    obtain ⟨t, rfl⟩ := F₁.surjective u
    change i ((f t).val v) = (e (f t)).val (i v)
    rw [he, hv]

end HGM.Lorentzian
