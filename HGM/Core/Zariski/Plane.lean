import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic

/-!
# Explicit split two-plane tori

These are actual linear automorphisms, rather than an assumed torus
parametrization.  A split two-plane has two coordinate functionals which
vanish on its chosen complement.  The torus scales the two distinguished
directions by reciprocal parameters and fixes that complement pointwise.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

open Module
open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two independent vectors together with compatible coordinate functionals.
Their common kernel is the specified complementary subspace. -/
structure SplitPlane (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  left : V
  right : V
  leftCoord : Module.Dual K V
  rightCoord : Module.Dual K V
  left_left : leftCoord left = 1
  left_right : leftCoord right = 0
  right_left : rightCoord left = 0
  right_right : rightCoord right = 1

namespace SplitPlane

variable (S : SplitPlane K V)

/-- The infinitesimal reciprocal scaling, with eigenvalues `1,-1,0`. -/
def generator : Module.End K V :=
  S.leftCoord.smulRight S.left - S.rightCoord.smulRight S.right

@[simp] theorem generator_apply (x : V) :
    S.generator x = S.leftCoord x • S.left - S.rightCoord x • S.right := by
  rfl

/-- Reciprocal scaling on a split plane and identity on its complement. -/
def scaleMap (t : Kˣ) : Module.End K V :=
  LinearMap.id + ((t : K) - 1) • S.leftCoord.smulRight S.left +
    (((t⁻¹ : Kˣ) : K) - 1) • S.rightCoord.smulRight S.right

@[simp] theorem scaleMap_apply (t : Kˣ) (x : V) :
    S.scaleMap t x = x + (((t : K) - 1) * S.leftCoord x) • S.left +
      ((((t⁻¹ : Kˣ) : K) - 1) * S.rightCoord x) • S.right := by
  simp [scaleMap, smul_smul]

@[simp] theorem leftCoord_scaleMap (t : Kˣ) (x : V) :
    S.leftCoord (S.scaleMap t x) = (t : K) * S.leftCoord x := by
  simp only [scaleMap_apply, map_add, map_smul, smul_eq_mul,
    S.left_left, S.left_right]
  ring

@[simp] theorem rightCoord_scaleMap (t : Kˣ) (x : V) :
    S.rightCoord (S.scaleMap t x) = ((t⁻¹ : Kˣ) : K) * S.rightCoord x := by
  simp only [scaleMap_apply, map_add, map_smul, smul_eq_mul,
    S.right_left, S.right_right]
  ring

theorem scaleMap_mul_apply (s t : Kˣ) (x : V) :
    S.scaleMap s (S.scaleMap t x) = S.scaleMap (s * t) x := by
  conv_lhs => rw [scaleMap_apply]
  rw [leftCoord_scaleMap, rightCoord_scaleMap]
  simp only [scaleMap_apply, Units.val_mul, mul_inv_rev]
  module

@[simp] theorem scaleMap_one (x : V) : S.scaleMap 1 x = x := by
  simp

/-- The split torus as genuine invertible linear maps. -/
def scale (t : Kˣ) : V ≃ₗ[K] V where
  toLinearMap := S.scaleMap t
  invFun := S.scaleMap t⁻¹
  left_inv x := by
    change S.scaleMap t⁻¹ (S.scaleMap t x) = x
    rw [scaleMap_mul_apply, inv_mul_cancel, scaleMap_one]
  right_inv x := by
    change S.scaleMap t (S.scaleMap t⁻¹ x) = x
    rw [scaleMap_mul_apply, mul_inv_cancel, scaleMap_one]

@[simp] theorem scale_apply (t : Kˣ) (x : V) :
    S.scale t x = x + (((t : K) - 1) * S.leftCoord x) • S.left +
      ((((t⁻¹ : Kˣ) : K) - 1) * S.rightCoord x) • S.right :=
  S.scaleMap_apply t x

@[simp] theorem scale_symm (t : Kˣ) : (S.scale t).symm = S.scale t⁻¹ := by
  ext x
  rfl

@[simp] theorem scale_inv (t : Kˣ) : (S.scale t)⁻¹ = S.scale t⁻¹ := by
  ext x
  rfl

@[simp] theorem scale_one : S.scale 1 = 1 := by
  ext x
  exact S.scaleMap_one x

theorem scale_mul (s t : Kˣ) : S.scale (s * t) = S.scale s * S.scale t := by
  ext x
  exact (S.scaleMap_mul_apply s t x).symm

/-- The one-dimensional split torus homomorphism. -/
def scaleHom : Kˣ →* (V ≃ₗ[K] V) where
  toFun := S.scale
  map_one' := S.scale_one
  map_mul' := S.scale_mul

@[simp] theorem scale_pow (t : Kˣ) (k : ℕ) : S.scale (t ^ k) = S.scale t ^ k :=
  S.scaleHom.map_pow t k

@[simp] theorem scale_left (t : Kˣ) : S.scale t S.left = (t : K) • S.left := by
  rw [scale_apply, S.left_left, S.right_left]
  simp only [mul_one, mul_zero, zero_smul, add_zero]
  module

@[simp] theorem scale_right (t : Kˣ) : S.scale t S.right = ((t⁻¹ : Kˣ) : K) • S.right := by
  rw [scale_apply, S.left_right, S.right_right]
  simp only [mul_one, mul_zero, zero_smul, add_zero]
  module

/-- The concrete right-invariant velocity along the split torus. -/
theorem scale_generator_apply (t : Kˣ) (x : V) :
    S.scale t (S.generator x) =
      ((t : K) * S.leftCoord x) • S.left -
        (((t⁻¹ : Kˣ) : K) * S.rightCoord x) • S.right := by
  simp only [generator_apply, map_sub, map_smul, scale_left, scale_right, smul_smul]
  module

theorem generator_scale_apply (t : Kˣ) (x : V) :
    S.generator (S.scale t x) =
      ((t : K) * S.leftCoord x) • S.left -
        (((t⁻¹ : Kˣ) : K) * S.rightCoord x) • S.right := by
  rw [generator_apply]
  change S.leftCoord (S.scaleMap t x) • S.left -
    S.rightCoord (S.scaleMap t x) • S.right = _
  rw [leftCoord_scaleMap, rightCoord_scaleMap]

/-- The perpendicular complement is fixed pointwise. -/
theorem scale_fixed (t : Kˣ) (x : V) (hp : S.leftCoord x = 0)
    (hq : S.rightCoord x = 0) : S.scale t x = x := by
  simp [hp, hq]

/-- The nonzero left direction makes the parameterization faithful. -/
theorem scale_injective : Function.Injective S.scale := by
  intro s t h
  apply Units.ext
  have hcoord := congrArg (fun g : V ≃ₗ[K] V => S.leftCoord (g S.left)) h
  simpa only [scale_left, map_smul, smul_eq_mul, S.left_left, mul_one] using hcoord

end SplitPlane

/-- An isotropic pair with nonzero pairing determines a split plane. -/
def nullPlane (B : BilinForm K V) (a b : V)
    (haa : B a a = 0) (hbb : B b b = 0)
    (hab : B a b ≠ 0) (hba : B b a = B a b) : SplitPlane K V where
  left := a
  right := b
  leftCoord := (B a b)⁻¹ • B b
  rightCoord := (B a b)⁻¹ • B a
  left_left := by simp [hba, hab]
  left_right := by simp [hbb]
  right_left := by simp [haa]
  right_right := by simp [hab]

/-- Reciprocal scaling of a hyperbolic pair preserves the entire ambient
form, including on the orthogonal complement. -/
theorem nullPlane_scale_isometry (B : BilinForm K V) (hB : B.IsSymm)
    (a b : V) (haa : B a a = 0) (hbb : B b b = 0) (hab : B a b ≠ 0)
    (t : Kˣ) (x y : V) :
    B ((nullPlane B a b haa hbb hab (hB.eq b a)).scale t x)
      ((nullPlane B a b haa hbb hab (hB.eq b a)).scale t y) = B x y := by
  simp only [SplitPlane.scale_apply, nullPlane, LinearMap.smul_apply,
    smul_eq_mul, map_add, map_smul, LinearMap.add_apply, haa, hbb]
  rw [hB.eq x a, hB.eq x b, hB.eq b a]
  simp only [Units.val_inv_eq_inv_val]
  field_simp
  ring

end HGM.Core.ZariskiPlane
