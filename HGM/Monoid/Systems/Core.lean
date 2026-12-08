import HGM.Core.Reversible.Observation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The common interface for reversible linear systems

The primitive axioms agree exactly with `RankOneSystem`. Reducedness and
the two spectral exclusions are additional predicates, rather than fields
silently imposed on every system. A morphism preserves the primitive data.
-/

namespace HGM.Reversible

abbrev System (V : Type*) [AddCommGroup V] [Module ℝ V] := HGM.RankOneSystem V

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

/-- Reachability and observability, with no spectral assumption. -/
def Reduced (S : System V) : Prop := S.reachable = ⊤ ∧ S.invisible = ⊥

/-- In finite dimension, the bijectivities say exactly that `-1` is absent
from the spectra of `X` and `A`. -/
def Standing (S : System V) : Prop :=
  Reduced S ∧ Function.Bijective (fun v : V => v + S.X v) ∧
    Function.Bijective (fun v : V => v + S.A v)

theorem Standing.reduced {S : System V} (h : Standing S) : Reduced S := h.1
theorem Reduced.reachable {S : System V} (h : Reduced S) : S.reachable = ⊤ := h.1
theorem Reduced.observable {S : System V} (h : Reduced S) : S.invisible = ⊥ := h.2
theorem Standing.shift_add_bijective {S : System V} (h : Standing S) :
    Function.Bijective (fun v : V => v + S.X v) := h.2.1
theorem Standing.generator_add_bijective {S : System V} (h : Standing S) :
    Function.Bijective (fun v : V => v + S.A v) := h.2.2

/-- A linear morphism preserving shift, reversal, distinguished point and
observable. The source type is a consequence, not an assumed field. -/
structure Hom (S : System V) (T : System W) extends V →ₗ[ℝ] W where
  map_X : ∀ v, toLinearMap (S.X v) = T.X (toLinearMap v)
  map_E : ∀ v, toLinearMap (S.E v) = T.E (toLinearMap v)
  map_e : toLinearMap S.e = T.e
  map_c : ∀ v, T.c (toLinearMap v) = S.c v

instance {S : System V} {T : System W} : CoeFun (Hom S T) (fun _ => V → W) :=
  ⟨fun f => f.toLinearMap⟩

/-- An isomorphism is an actual bijective primitive-data morphism. -/
structure Iso (S : System V) (T : System W) extends V ≃ₗ[ℝ] W where
  map_X : ∀ v, toLinearEquiv (S.X v) = T.X (toLinearEquiv v)
  map_E : ∀ v, toLinearEquiv (S.E v) = T.E (toLinearEquiv v)
  map_e : toLinearEquiv S.e = T.e
  map_c : ∀ v, T.c (toLinearEquiv v) = S.c v

instance {S : System V} {T : System W} : CoeFun (Iso S T) (fun _ => V → W) :=
  ⟨fun f => f.toLinearEquiv⟩

def Iso.toHom {S : System V} {T : System W} (f : Iso S T) : Hom S T where
  toLinearMap := f.toLinearEquiv.toLinearMap
  map_X := f.map_X
  map_E := f.map_E
  map_e := f.map_e
  map_c := f.map_c

/-- The group unit is one-dimensional and has shift minus the identity. -/
def unitSystem : System ℝ where
  ν := 1
  ν_sq := by norm_num
  X := LinearEquiv.neg ℝ
  E := LinearEquiv.refl ℝ ℝ
  e := 1
  c := LinearMap.id
  E_involutive := fun _ => rfl
  reverse := by intro v; rfl
  c_E := by intro v; simp
  c_e := rfl
  E_e := by simp

/-- The lifting system is also one-dimensional, with shift the identity. -/
def liftingSystem : System ℝ where
  ν := -1
  ν_sq := by norm_num
  X := LinearEquiv.refl ℝ ℝ
  E := LinearEquiv.neg ℝ
  e := 1
  c := LinearMap.id
  E_involutive := by intro v; simp
  reverse := by intro v; simp
  c_E := by intro v; rfl
  c_e := rfl
  E_e := by simp

@[simp] theorem unitSystem_X (v : ℝ) : unitSystem.X v = -v := rfl
@[simp] theorem unitSystem_E (v : ℝ) : unitSystem.E v = v := rfl
@[simp] theorem unitSystem_e : unitSystem.e = 1 := rfl
@[simp] theorem unitSystem_c (v : ℝ) : unitSystem.c v = v := rfl
@[simp] theorem unitSystem_type : unitSystem.ν = 1 := rfl
@[simp] theorem liftingSystem_X (v : ℝ) : liftingSystem.X v = v := rfl
@[simp] theorem liftingSystem_E (v : ℝ) : liftingSystem.E v = -v := rfl
@[simp] theorem liftingSystem_e : liftingSystem.e = 1 := rfl
@[simp] theorem liftingSystem_c (v : ℝ) : liftingSystem.c v = v := rfl
@[simp] theorem liftingSystem_type : liftingSystem.ν = -1 := rfl

end HGM.Reversible
