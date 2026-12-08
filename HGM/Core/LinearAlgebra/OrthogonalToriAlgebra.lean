import HGM.Core.LinearAlgebra.OrthogonalGeneration
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Elementary reflection and Gram identities for orthogonal torus generation

The exceptional case of a degenerate plane spanned by two reflecting
directions can be factored through a third anisotropic direction, with both
resulting planes nondegenerate. No closure or limiting argument is needed.
-/

noncomputable section

namespace HGM.Core.OrthogonalTori

open LinearMap (BilinForm)
open HGM.OrthogonalGeneration

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The determinant of the Gram matrix on two directions. -/
def gram (B : BilinForm K V) (u v : V) : K :=
  B u u * B v v - (B u v) ^ 2

theorem gram_smul (B : BilinForm K V) (u v : V) (a b : K) :
    gram B (a • u) (b • v) = (a * b) ^ 2 * gram B u v := by
  simp only [gram, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem gram_symm (B : BilinForm K V) (hB : B.IsSymm) (u v : V) :
    gram B u v = gram B v u := by
  simp only [gram, hB.eq v u]
  ring

variable [CharZero K]

/-- Rescaling a reflecting direction does not change its reflection. -/
theorem reflectionEquiv_smul (B : BilinForm K V) (u : V) (hu : B u u ≠ 0)
    (a : K) (ha : a ≠ 0) (hau : B (a • u) (a • u) ≠ 0) :
    reflectionEquiv B (a • u) hau = reflectionEquiv B u hu := by
  have hc (x : V) :
      ((2 / B (a • u) (a • u)) * B (a • u) x) * a =
        (2 / B u u) * B u x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [ha, hu]
  ext x
  simp only [reflectionEquiv_apply, smul_smul, hc]

omit [CharZero K] in
theorem norm_add_orthogonal (B : BilinForm K V) (hB : B.IsSymm)
    (u w : V) (huw : B u w = 0) (t : K) :
    B (w + t • u) (w + t • u) = B w w + t ^ 2 * B u u := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hB.eq w u, huw]
  ring

omit [CharZero K] in
theorem gram_add_right_orthogonal (B : BilinForm K V) (hB : B.IsSymm)
    (u w : V) (huw : B u w = 0) (t : K) :
    gram B u (w + t • u) = B u u * B w w := by
  rw [gram, norm_add_orthogonal B hB u w huw]
  simp only [map_add, map_smul, smul_eq_mul, huw]
  ring

omit [CharZero K] in
theorem gram_add_left_orthogonal (B : BilinForm K V) (hB : B.IsSymm)
    (u v w : V) (huw : B u w = 0) (t : K) :
    gram B (w + t • u) v = gram B w v -
      2 * t * B w v * B u v + t ^ 2 * gram B u v := by
  rw [gram, norm_add_orthogonal B hB u w huw]
  simp only [gram, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- If the original reflection plane is degenerate, an anisotropic
perpendicular direction can be adjusted to make both intermediate planes
nondegenerate. The two possible nonzero adjustment parameters are `1,2`. -/
theorem exists_intermediate_of_degenerate [FiniteDimensional K V]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (u v : V) (hu : B u u ≠ 0) (hv : B v v ≠ 0)
    (hdeg : gram B u v = 0) [Nontrivial (perp B u)] :
    ∃ w : V, B w w ≠ 0 ∧ gram B u w ≠ 0 ∧ gram B w v ≠ 0 := by
  have hndU : (B.restrict (perp B u)).Nondegenerate :=
    B.restrict_nondegenerate_orthogonal_spanSingleton hnd hB.isRefl hu
  obtain ⟨w, hw⟩ := exists_anisotropic (B.restrict (perp B u))
    (hB.restrict (perp B u)) hndU
  have hw0 : B (w : V) w ≠ 0 := hw
  have huw : B u (w : V) = 0 := (mem_perp B u w).mp w.property
  have hgramuw : gram B u (w : V) ≠ 0 := by
    simpa only [gram, huw, zero_pow (by decide : 2 ≠ 0), sub_zero] using
      mul_ne_zero hu hw0
  by_cases hgood : gram B (w : V) v ≠ 0
  · exact ⟨w, hw0, hgramuw, hgood⟩
  have hbad : gram B (w : V) v = 0 := not_ne_iff.mp hgood
  have huv0 : B u v ≠ 0 := by
    intro h
    have hh : B u u * B v v = 0 := by simpa [gram, h] using hdeg
    exact mul_ne_zero hu hv hh
  have hwv0 : B (w : V) v ≠ 0 := by
    intro h
    have hh : B (w : V) w * B v v = 0 := by simpa [gram, h] using hbad
    exact mul_ne_zero hw0 hv hh
  obtain ⟨t, ht, htNorm⟩ : ∃ t : K, t ≠ 0 ∧ B (w : V) w + t ^ 2 * B u u ≠ 0 := by
    by_cases h1 : B (w : V) w + B u u = 0
    · refine ⟨2, by norm_num, ?_⟩
      have he : B (w : V) w + (2 : K) ^ 2 * B u u = 3 * B u u := by
        linear_combination h1
      rw [he]
      exact mul_ne_zero (by norm_num) hu
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  refine ⟨(w : V) + t • u, ?_, ?_, ?_⟩
  · rwa [norm_add_orthogonal B hB u w huw]
  · rw [gram_add_right_orthogonal B hB u w huw]
    exact mul_ne_zero hu hw0
  · rw [gram_add_left_orthogonal B hB u v w huw, hbad, hdeg]
    simpa only [zero_sub, mul_zero, add_zero] using
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht) hwv0) huv0)

/-- When the perpendicular complement of an anisotropic direction is
trivial, all reflecting directions are parallel and all reflections agree. -/
theorem reflectionEquiv_eq_of_subsingleton_perp (B : BilinForm K V)
    (u v : V) (hu : B u u ≠ 0) (hv : B v v ≠ 0) [Subsingleton (perp B u)] :
    reflectionEquiv B v hv = reflectionEquiv B u hu := by
  let c : K := B u v / B u u
  have hy : v - c • u ∈ perp B u := by
    apply (mem_perp B u _).mpr
    simp only [map_sub, map_smul, smul_eq_mul, c]
    field_simp [hu]; ring
  have he : (⟨v - c • u, hy⟩ : perp B u) = 0 := Subsingleton.elim _ _
  have hvu : v = c • u := sub_eq_zero.mp (congrArg Subtype.val he)
  have hc : c ≠ 0 := by
    intro hc
    have hv0 : v = 0 := by simpa [hc] using hvu
    exact hv (by simp [hv0])
  have hscale : B (c • u) (c • u) ≠ 0 := by rwa [← hvu]
  have hr := reflectionEquiv_smul B u hu c hc hscale
  simpa only [← hvu] using hr

section AlgebraicallyClosed

variable [IsAlgClosed K]

/-- An anisotropic vector can be rescaled to have norm two. -/
theorem exists_normTwo_scale (B : BilinForm K V) (u : V) (hu : B u u ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ B (a • u) (a • u) = 2 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 / B u u) (by decide : 0 < 2)
  have ha0 : a ≠ 0 := by
    intro hz
    apply (div_ne_zero (by norm_num : (2 : K) ≠ 0) hu)
    simpa [hz] using ha.symm
  refine ⟨a, ha0, ?_⟩
  calc
    B (a • u) (a • u) = a ^ 2 * B u u := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ = 2 := by rw [ha, div_mul_cancel₀ _ hu]

/-- Away from the repeated-root values, every trace is a sum of distinct
reciprocal unit parameters. -/
theorem exists_reciprocal_parameter (d : K) (hd : d ^ 2 ≠ 4) :
    ∃ r : Kˣ, d = (r : K) + ((r⁻¹ : Kˣ) : K) ∧
      (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0 := by
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C d * Polynomial.X + 1
  have hp : p.degree ≠ 0 := by
    have he : p.degree = 2 := by dsimp [p]; compute_degree!
    rw [he]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp
  have hroot : r ^ 2 - d * r + 1 = 0 := by
    simpa [Polynomial.IsRoot, p] using hr
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hroot
  let R : Kˣ := Units.mk0 r hr0
  have htrace : d = (R : K) + ((R⁻¹ : Kˣ) : K) := by
    change d = r + r⁻¹
    field_simp [hr0]
    linear_combination -hroot
  have hdisc : ((R : K) - ((R⁻¹ : Kˣ) : K)) ^ 2 = d ^ 2 - 4 := by
    rw [htrace]
    simp only [Units.val_inv_eq_inv_val]
    field_simp
    ring
  refine ⟨R, htrace, ?_⟩
  intro hzero
  apply hd
  apply sub_eq_zero.mp
  rw [← hdisc, hzero]
  ring

end AlgebraicallyClosed

end HGM.Core.OrthogonalTori
