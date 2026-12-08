import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.Realization

/-! # Morphisms of arbitrary reversible linear systems

All maps preserve the primitive linear data. The derived operators and the
entire bilateral observation are consequences. Reduced morphisms are actual
linear equivalences, and observations give their classification.
-/

noncomputable section
namespace HGM.Reversible

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {S : System V} {T : System W} {R : System Z}

namespace Hom

@[ext] theorem ext {f g : Hom S T} (h : ∀ v, f v = g v) : f = g := by
  cases f; cases g
  congr
  exact LinearMap.ext h

@[simp] theorem map_zero (f : Hom S T) : f 0 = 0 := f.toLinearMap.map_zero
@[simp] theorem map_add (f : Hom S T) (v w : V) : f (v+w) = f v+f w :=
  f.toLinearMap.map_add v w
@[simp] theorem map_smul (f : Hom S T) (a : ℝ) (v : V) : f (a • v) = a • f v :=
  f.toLinearMap.map_smul a v
@[simp] theorem map_neg (f : Hom S T) (v : V) : f (-v) = -f v :=
  f.toLinearMap.map_neg v

def id (S : System V) : Hom S S where
  toLinearMap := LinearMap.id
  map_X := fun _ => rfl
  map_E := fun _ => rfl
  map_e := rfl
  map_c := fun _ => rfl

def comp (g : Hom T R) (f : Hom S T) : Hom S R where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_X v := by change g (f (S.X v)) = R.X (g (f v)); rw [f.map_X, g.map_X]
  map_E v := by change g (f (S.E v)) = R.E (g (f v)); rw [f.map_E, g.map_E]
  map_e := by change g (f S.e) = R.e; rw [f.map_e, g.map_e]
  map_c v := by change R.c (g (f v)) = S.c v; rw [g.map_c, f.map_c]

@[simp] theorem id_apply (v : V) : id S v = v := rfl
@[simp] theorem comp_apply (g : Hom T R) (f : Hom S T) (v : V) :
    g.comp f v = g (f v) := rfl
@[simp] theorem id_comp (f : Hom S T) : (id T).comp f = f := by ext; rfl
@[simp] theorem comp_id (f : Hom S T) : f.comp (id S) = f := by ext; rfl
theorem comp_assoc {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {Q : System Y}
    (h : Hom R Q) (g : Hom T R) (f : Hom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

theorem map_X_symm (f : Hom S T) (v : V) : f (S.X.symm v) = T.X.symm (f v) := by
  apply T.X.injective
  rw [← f.map_X]
  simp

theorem map_X_zpow (f : Hom S T) (n : ℤ) (v : V) :
    f ((S.X ^ n) v) = (T.X ^ n) (f v) := by
  induction n using Int.induction_on generalizing v with
  | zero => simp
  | succ n hn =>
      rw [show (n : ℤ)+1 = 1+(n:ℤ) by omega, zpow_add, zpow_add]
      simpa only [zpow_one, LinearEquiv.mul_apply, f.map_X] using congrArg T.X (hn v)
  | pred n hn =>
      rw [show -(n : ℤ)-1 = -1+ -(n:ℤ) by omega, zpow_add, zpow_add]
      simp only [zpow_neg_one, LinearEquiv.mul_apply]
      change f (S.X.symm ((S.X ^ (-(n:ℤ))) v)) =
        T.X.symm ((T.X ^ (-(n:ℤ))) (f v))
      rw [f.map_X_symm, hn]

theorem map_type (f : Hom S T) : S.ν = T.ν := by
  have h := f.map_E S.e
  change f (S.E S.e) = T.E (f S.e) at h
  rw [S.E_e, f.map_smul, f.map_e, T.E_e] at h
  have hc := congrArg T.c h
  rw [T.c.map_smul, T.c.map_smul, T.c_e] at hc
  simpa only [smul_eq_mul, mul_one] using hc

theorem map_observation (f : Hom S T) (v : V) :
    T.observation (f v) = S.observation v := by
  ext n
  change T.c ((T.X ^ n) (f v)) = S.c ((S.X ^ n) v)
  rw [← f.map_X_zpow, f.map_c]

theorem map_distinguished_observation (f : Hom S T) :
    S.observation S.e = T.observation T.e := by
  rw [← f.map_e, f.map_observation]

theorem map_h (f : Hom S T) (v : V) : T.h (f v) = S.h v := by
  rw [RankOneSystem.h_apply, RankOneSystem.h_apply, ← f.map_X_symm, f.map_c]

theorem map_phi (f : Hom S T) (v : V) : T.φ (f v) = S.φ v := by
  rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply, f.map_c, f.map_h]

theorem map_U (f : Hom S T) (v : V) : f (S.U v) = T.U (f v) := by
  rw [RankOneSystem.U_apply, RankOneSystem.U_apply, f.map_add, f.map_smul,
    f.map_e, f.map_phi]

theorem map_U_symm (f : Hom S T) (v : V) : f (S.U.symm v) = T.U.symm (f v) := by
  apply T.U.injective
  change T.U (f (S.U.symm v)) = T.U (T.U.symm (f v))
  rw [← f.map_U, S.U.apply_symm_apply, T.U.apply_symm_apply]

theorem map_A (f : Hom S T) (v : V) : f (S.A v) = T.A (f v) := by
  rw [RankOneSystem.A_apply, RankOneSystem.A_apply, f.map_neg, f.map_U, f.map_X]

theorem map_B (f : Hom S T) (v : V) : f (S.B v) = T.B (f v) := by
  rw [RankOneSystem.B_apply, RankOneSystem.B_apply, f.map_neg, f.map_X]

theorem map_reachable (f : Hom S T) {v : V} (hv : v ∈ S.reachable) :
    f v ∈ T.reachable := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      rw [f.map_X_zpow, f.map_e]
      exact Observation.zpow_e_mem_reachable T.X T.e n
  | zero => simpa only [f.map_zero] using T.reachable.zero_mem
  | add v w hv hw ihv ihw => simpa using T.reachable.add_mem ihv ihw
  | smul a v hv ih => simpa using T.reachable.smul_mem a ih

theorem map_invisible (f : Hom S T) {v : V} (hv : v ∈ S.invisible) :
    f v ∈ T.invisible := by
  change T.observation (f v) = 0
  rw [f.map_observation]
  exact hv

theorem injective (f : Hom S T) (hS : S.invisible = ⊥) : Function.Injective f := by
  intro v w h
  apply (LinearMap.ker_eq_bot.mp hS : Function.Injective S.observation)
  rw [← f.map_observation v, ← f.map_observation w, h]

theorem surjective (f : Hom S T) (hT : T.reachable = ⊤) : Function.Surjective f := by
  have hr : T.reachable ≤ f.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact ⟨(S.X ^ n) S.e, by
      change f ((S.X ^ n) S.e) = (T.X ^ n) T.e
      rw [f.map_X_zpow, f.map_e]⟩
  intro w
  exact hr (by rw [hT]; trivial)

theorem bijective (f : Hom S T) (hS : Reduced S) (hT : Reduced T) :
    Function.Bijective f := ⟨f.injective hS.observable, f.surjective hT.reachable⟩

theorem unique_of_reachable (f g : Hom S T) (hS : S.reachable = ⊤) : f = g := by
  apply ext
  intro v
  have hv : v ∈ S.reachable := by rw [hS]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨n, rfl⟩ := hv
      rw [f.map_X_zpow, g.map_X_zpow, f.map_e, g.map_e]
  | zero => simp
  | add v w hv hw ihv ihw => simp [ihv, ihw]
  | smul a v hv ih => simp [ih]

theorem unique (f g : Hom S T) (hS : Reduced S) : f = g :=
  f.unique_of_reachable g hS.reachable

end Hom

namespace Iso

def ofHom (f : Hom S T) (h : Function.Bijective f) : Iso S T where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap h
  map_X := f.map_X
  map_E := f.map_E
  map_e := f.map_e
  map_c := f.map_c

@[simp] theorem ofHom_apply (f : Hom S T) (h : Function.Bijective f) (v : V) :
    ofHom f h v = f v := rfl

def refl (S : System V) : Iso S S := ofHom (Hom.id S) Function.bijective_id

def trans (f : Iso S T) (g : Iso T R) : Iso S R :=
  ofHom (g.toHom.comp f.toHom) (g.toLinearEquiv.bijective.comp f.toLinearEquiv.bijective)

def symm (f : Iso S T) : Iso T S where
  toLinearEquiv := f.toLinearEquiv.symm
  map_X v := by
    apply f.toLinearEquiv.injective
    rw [f.map_X]
    simp
  map_E v := by
    apply f.toLinearEquiv.injective
    rw [f.map_E]
    simp
  map_e := by
    apply f.toLinearEquiv.injective
    simpa using f.map_e.symm
  map_c v := by
    simpa using (f.map_c (f.toLinearEquiv.symm v)).symm

@[simp] theorem symm_apply_apply (f : Iso S T) (v : V) : f.symm (f v) = v :=
  f.toLinearEquiv.symm_apply_apply v
@[simp] theorem apply_symm_apply (f : Iso S T) (w : W) : f (f.symm w) = w :=
  f.toLinearEquiv.apply_symm_apply w

theorem map_type (f : Iso S T) : S.ν = T.ν := f.toHom.map_type
theorem map_observation (f : Iso S T) (v : V) :
    T.observation (f v) = S.observation v := f.toHom.map_observation v
theorem map_h (f : Iso S T) (v : V) : T.h (f v) = S.h v := f.toHom.map_h v
theorem map_phi (f : Iso S T) (v : V) : T.φ (f v) = S.φ v := f.toHom.map_phi v
theorem map_U (f : Iso S T) (v : V) : f (S.U v) = T.U (f v) := f.toHom.map_U v
theorem map_A (f : Iso S T) (v : V) : f (S.A v) = T.A (f v) := f.toHom.map_A v
theorem map_B (f : Iso S T) (v : V) : f (S.B v) = T.B (f v) := f.toHom.map_B v

end Iso

def Hom.toIso (f : Hom S T) (hS : Reduced S) (hT : Reduced T) : Iso S T :=
  Iso.ofHom f (f.bijective hS hT)

theorem reduced_reduced (S : System V) : Reduced S.reduced :=
  ⟨S.reduced_reachable, S.reduced_observable⟩

end HGM.Reversible
