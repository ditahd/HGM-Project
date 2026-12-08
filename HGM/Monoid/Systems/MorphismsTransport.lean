import HGM.Monoid.Systems.Morphisms

/-! # Isomorphism invariance of reducedness and the standing hypotheses -/

namespace HGM.Reversible
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {S : System V} {T : System W}

namespace Iso

@[ext] theorem ext {f g : Iso S T} (h : ∀ v, f v = g v) : f = g := by
  cases f
  cases g
  congr
  exact LinearEquiv.ext h

theorem unique (f g : Iso S T) (hS : Reduced S) : f = g := by
  apply ext
  intro v
  have h := f.toHom.unique g.toHom hS
  exact congrArg (fun a : Hom S T => a v) h

theorem reduced (f : Iso S T) (h : Reduced S) : Reduced T := by
  constructor
  · apply top_unique
    intro w _
    obtain ⟨v, rfl⟩ := f.toLinearEquiv.surjective w
    apply f.toHom.map_reachable
    rw [h.reachable]
    trivial
  · apply le_antisymm _ bot_le
    intro w hw
    have hv := f.symm.toHom.map_invisible hw
    rw [h.observable] at hv
    have hz : f.symm w = 0 := hv
    change w = 0
    rw [← f.apply_symm_apply w, hz]
    exact f.toLinearEquiv.map_zero

theorem reduced_iff (f : Iso S T) : Reduced S ↔ Reduced T :=
  ⟨f.reduced, f.symm.reduced⟩

private theorem bijective_conjugate (f : V ≃ₗ[ℝ] W) (p : V → V) (q : W → W)
    (h : ∀ v, f (p v) = q (f v)) (hp : Function.Bijective p) : Function.Bijective q := by
  constructor
  · intro v w hvw
    obtain ⟨a, rfl⟩ := f.surjective v
    obtain ⟨b, rfl⟩ := f.surjective w
    apply congrArg f
    apply hp.injective
    apply f.injective
    rw [h, h, hvw]
  · intro w
    obtain ⟨v, rfl⟩ := f.surjective w
    obtain ⟨a, rfl⟩ := hp.surjective v
    exact ⟨f a, (h a).symm⟩

theorem standing (f : Iso S T) (h : Standing S) : Standing T := by
  refine ⟨f.reduced h.reduced, ?_, ?_⟩
  · exact bijective_conjugate f.toLinearEquiv _ _
      (fun v => by change f.toHom (v+S.X v) = f.toHom v+T.X (f.toHom v)
                   rw [f.toHom.map_add, f.toHom.map_X]) h.shift_add_bijective
  · exact bijective_conjugate f.toLinearEquiv _ _
      (fun v => by change f.toHom (v+S.A v) = f.toHom v+T.A (f.toHom v)
                   rw [f.toHom.map_add, f.toHom.map_A]) h.generator_add_bijective

theorem standing_iff (f : Iso S T) : Standing S ↔ Standing T :=
  ⟨f.standing, f.symm.standing⟩

end Iso
end HGM.Reversible
