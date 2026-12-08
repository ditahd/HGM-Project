import HGM.Core.Reversible.BasePresentation
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic

/-!
# The marked one-cone-point presentation

This is the independent algebraic calculation for the presentation with
one meridian of order two and one unrestricted generator. Its application
to the actual geometric meridian quotient is made only after the actual
fundamental-group basis has been certified.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation.OrbifoldPresentation

open Monoid

def relators : Set (FreeGroup (Fin 2)) := {((FreeGroup.of 0 : FreeGroup (Fin 2)) ^ 2)}
abbrev Presented := PresentedGroup relators
abbrev Factors := HGM.PingPong.Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)
abbrev Product := Monoid.CoprodI Factors

def coneGenerator : Product := @Monoid.CoprodI.of Bool Factors _ false
  ((@Multiplicative.ofAdd (ZMod 2)) (1 : ZMod 2))
def punctureGenerator : Product := @Monoid.CoprodI.of Bool Factors _ true
  ((@Multiplicative.ofAdd ℤ) (1 : ℤ))

theorem coneGenerator_sq : coneGenerator ^ 2 = 1 := by
  have h : ((@Multiplicative.ofAdd (ZMod 2)) (1 : ZMod 2) : Factors false) ^ 2 = 1 := by decide
  unfold coneGenerator
  rw [← map_pow, h, map_one]

theorem presented_cone_sq : (PresentedGroup.of (rels := relators) 0) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators)
    (x := (FreeGroup.of 0 : FreeGroup (Fin 2)) ^ 2) (by simp [relators])
  simpa only [map_pow, PresentedGroup.of] using h

def generatorImages (i : Fin 2) : Product :=
  if i = 0 then coneGenerator else punctureGenerator

theorem images_relators (r : FreeGroup (Fin 2)) (hr : r ∈ relators) :
    FreeGroup.lift generatorImages r = 1 := by
  have heq : r = (FreeGroup.of 0 : FreeGroup (Fin 2)) ^ 2 := hr
  rw [heq, map_pow, FreeGroup.lift_apply_of]
  exact coneGenerator_sq

def toProduct : Presented →* Product := PresentedGroup.toGroup images_relators

@[simp] theorem toProduct_zero : toProduct (PresentedGroup.of 0) = coneGenerator := by
  simp [toProduct, generatorImages]
@[simp] theorem toProduct_one : toProduct (PresentedGroup.of 1) = punctureGenerator := by
  simp [toProduct, generatorImages]

def reverseFactors : ∀ i, Factors i →* Presented :=
  HGM.PingPong.factorMaps
    (HGM.PingPong.cyclicPowerHom (PresentedGroup.of 0) 2 presented_cone_sq)
    (zpowersHom Presented (PresentedGroup.of 1))

def fromProduct : Product →* Presented := Monoid.CoprodI.lift reverseFactors

@[simp] theorem fromProduct_cone : fromProduct coneGenerator = PresentedGroup.of 0 := by
  simp only [fromProduct, coneGenerator, Monoid.CoprodI.lift_of,
    reverseFactors, HGM.PingPong.factorMaps]
  exact HGM.PingPong.cyclicPowerHom_one _ _ _
@[simp] theorem fromProduct_puncture : fromProduct punctureGenerator = PresentedGroup.of 1 := by
  simp only [fromProduct, punctureGenerator, Monoid.CoprodI.lift_of,
    reverseFactors, HGM.PingPong.factorMaps]
  change (PresentedGroup.of 1 : Presented) ^ (1 : ℤ) = PresentedGroup.of 1
  exact zpow_one _

theorem fromProduct_toProduct : fromProduct.comp toProduct = MonoidHom.id Presented := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp

theorem toProduct_fromProduct : toProduct.comp fromProduct = MonoidHom.id Product := by
  apply Monoid.CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro x
  cases i with
  | false =>
      change toProduct (HGM.PingPong.cyclicPowerHom
        (PresentedGroup.of 0) 2 presented_cone_sq x) = Monoid.CoprodI.of x
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      have hx : x = (@Multiplicative.ofAdd (ZMod 2)) (k : ZMod 2) := congrArg (@Multiplicative.ofAdd (ZMod 2)) hk.symm
      rw [hx, HGM.PingPong.cyclicPowerHom_int, map_zpow, toProduct_zero]
      have htag : ((@Multiplicative.ofAdd (ZMod 2)) (1 : ZMod 2) : Factors false) ^ k =
          (@Multiplicative.ofAdd (ZMod 2)) (k : ZMod 2) := by
        apply (@Multiplicative.toAdd (ZMod 2)).injective
        change k • (1 : ZMod 2) = (k : ZMod 2)
        simp [zsmul_eq_mul]
      unfold coneGenerator
      rw [← map_zpow, htag]
  | true =>
      let k : ℤ := ((show Multiplicative ℤ from x).toAdd : ℤ)
      change toProduct ((PresentedGroup.of 1 : Presented) ^ k) = Monoid.CoprodI.of x
      rw [map_zpow, toProduct_one]
      have htag : ((@Multiplicative.ofAdd ℤ) (1 : ℤ) : Factors true) ^ k = x := by
        apply (@Multiplicative.toAdd ℤ).injective
        change k • (1 : ℤ) = k
        simp
      unfold punctureGenerator
      rw [← map_zpow, htag]

/-- The meridian-square presentation is the genuine free product `C₂ * ℤ`,
with both canonical generators marked. -/
def presentationEquiv : Presented ≃* Product where
  toFun := toProduct
  invFun := fromProduct
  left_inv x := congrArg (fun f : Presented →* Presented => f x) fromProduct_toProduct
  right_inv x := congrArg (fun f : Product →* Product => f x) toProduct_fromProduct
  map_mul' := toProduct.map_mul

@[simp] theorem presentationEquiv_cone : presentationEquiv (PresentedGroup.of 0) = coneGenerator :=
  toProduct_zero
@[simp] theorem presentationEquiv_puncture : presentationEquiv (PresentedGroup.of 1) = punctureGenerator :=
  toProduct_one

end HGM.Extras.PuncturedSphere.Generation.OrbifoldPresentation
