import HGM.Core.Zariski.Plane
import Mathlib.LinearAlgebra.Reflection

/-!
# Realizing a pair of norm-two reflections as a split-plane torus element

If the consecutive pairing is `r+r⁻¹`, the vectors `u-r⁻¹v` and
`u-rv` are isotropic eigenvectors of the product of the two reflections.
The formulas hold on the entire ambient space and fix the common
orthogonal complement.  No Lie-algebra-to-group implication is used.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

open Module
open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A norm-two reflection needs no division in its formula. -/
def normTwoReflection (B : BilinForm K V) (u : V) (hu : B u u = 2) : V ≃ₗ[K] V :=
  Module.reflection (x := u) (f := B u) hu

@[simp] theorem normTwoReflection_apply (B : BilinForm K V) (u : V)
    (hu : B u u = 2) (x : V) : normTwoReflection B u hu x = x - B u x • u := rfl

def leftNull (u v : V) (r : Kˣ) : V := u - ((r⁻¹ : Kˣ) : K) • v

def rightNull (u v : V) (r : Kˣ) : V := u - (r : K) • v

/-- An infinite-order squared parameter cannot have repeated reciprocal
eigenvalues. -/
theorem parameter_ne_inverse_of_square_infinite (r : Kˣ)
    (hr : ¬ IsOfFinOrder (r ^ 2)) :
    (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0 := by
  intro h
  apply hr
  have heq := sub_eq_zero.mp h
  have hsq : r ^ 2 = 1 := by
    apply Units.ext
    simp only [Units.val_one, pow_two]
    calc
      (r : K) * (r : K) = (r : K) * ((r⁻¹ : Kˣ) : K) :=
        congrArg (fun x : K => (r : K) * x) heq
      _ = 1 := by simp
  rw [hsq]
  exact IsOfFinOrder.one

theorem leftNull_isotropic (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K)) :
    B (leftNull u v r) (leftNull u v r) = 0 := by
  simp only [leftNull, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hu, hv, hB.eq v u, huv,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem rightNull_isotropic (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K)) :
    B (rightNull u v r) (rightNull u v r) = 0 := by
  simp only [rightNull, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hu, hv, hB.eq v u, huv,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- The two isotropic eigenvectors are a nondegenerate hyperbolic pair
exactly away from the repeated-root case. -/
theorem null_pairing (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K)) :
    B (leftNull u v r) (rightNull u v r) =
      -((r : K) - ((r⁻¹ : Kˣ) : K)) ^ 2 := by
  simp only [leftNull, rightNull, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hu, hv, hB.eq v u, huv,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem null_pairing_ne_zero (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K))
    (hr : (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0) :
    B (leftNull u v r) (rightNull u v r) ≠ 0 := by
  rw [null_pairing B hB u v hu hv r huv]
  exact neg_ne_zero.mpr (pow_ne_zero _ hr)

/-- The actual hyperbolic two-plane associated with a pair of reflections. -/
def reflectionPlane (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K))
    (hr : (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0) : SplitPlane K V :=
  nullPlane B (leftNull u v r) (rightNull u v r)
    (leftNull_isotropic B hB u v hu hv r huv)
    (rightNull_isotropic B hB u v hu hv r huv)
    (null_pairing_ne_zero B hB u v hu hv r huv hr) (hB.eq _ _)

/-- The reflection product is a specific element of the actual split
torus. This equality includes its action on the ambient complement. -/
theorem reflection_pair_eq_scale (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K))
    (hr : (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0) :
    normTwoReflection B u hu * normTwoReflection B v hv =
      (reflectionPlane B hB u v hu hv r huv hr).scale (r ^ 2) := by
  ext x
  simp only [LinearEquiv.mul_apply, normTwoReflection_apply,
    SplitPlane.scale_apply, reflectionPlane, nullPlane,
    LinearMap.smul_apply, smul_eq_mul]
  rw [null_pairing B hB u v hu hv r huv]
  simp only [leftNull, rightNull, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    smul_eq_mul]
  have hr0 : (r : K) ≠ 0 := r.ne_zero
  have hden : (r : K) ^ 2 - 1 ≠ 0 := by
    intro he
    apply hr
    simp only [Units.val_inv_eq_inv_val]
    apply (sub_eq_zero.mpr ?_)
    rw [← one_div]
    apply (eq_div_iff hr0).mpr
    simpa only [pow_two] using sub_eq_zero.mp he
  have hgap : (r : K) - (r : K)⁻¹ ≠ 0 := by simpa only [Units.val_inv_eq_inv_val] using hr
  simp only [huv, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp [hr0, hden, hgap] <;> ring

end HGM.Core.ZariskiPlane
