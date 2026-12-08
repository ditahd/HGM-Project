import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The two-vector plane hypothesis in the density criterion

The plane is the actual submodule spanned by the vectors. In particular,
nondegeneracy below is nondegeneracy of the restricted form, rather than a
condition imposed on a separately supplied matrix.
-/

noncomputable section

namespace HGM.Reversible.DensityPlanes

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The actual subspace spanned by two consecutive cyclic vectors. -/
def spanPair (u v : V) : Submodule ℝ V := Submodule.span ℝ {u, v}

theorem left_mem_spanPair (u v : V) : u ∈ spanPair u v :=
  Submodule.subset_span (by simp)

theorem right_mem_spanPair (u v : V) : v ∈ spanPair u v :=
  Submodule.subset_span (by simp)

theorem mem_spanPair_iff (u v w : V) :
    w ∈ spanPair u v ↔ ∃ a b : ℝ, a • u + b • v = w :=
  Submodule.mem_span_pair

/-- The usual Gram determinant proves nondegeneracy on the literal span. -/
theorem restrict_nondegenerate_of_gram_det_ne_zero
    (B : BilinForm ℝ V) (u v : V)
    (hdet : B u u * B v v - B u v * B v u ≠ 0) :
    (B.restrict (spanPair u v)).Nondegenerate := by
  constructor
  · intro w hw
    obtain ⟨a, b, hab⟩ := (mem_spanPair_iff u v w).mp w.property
    have hu : a * B u u + b * B v u = 0 := by
      have h := hw ⟨u, left_mem_spanPair u v⟩
      change B (w : V) u = 0 at h
      rw [← hab] at h
      simpa only [map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul] using h
    have hv : a * B u v + b * B v v = 0 := by
      have h := hw ⟨v, right_mem_spanPair u v⟩
      change B (w : V) v = 0 at h
      rw [← hab] at h
      simpa only [map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul] using h
    have ha : a * (B u u * B v v - B u v * B v u) = 0 := by
      linear_combination B v v * hu - B v u * hv
    have hb : b * (B u u * B v v - B u v * B v u) = 0 := by
      linear_combination B u u * hv - B u v * hu
    have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right hdet
    have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hdet
    apply Subtype.ext
    simpa only [ha0, hb0, zero_smul, zero_add] using hab.symm
  · intro w hw
    obtain ⟨a, b, hab⟩ := (mem_spanPair_iff u v w).mp w.property
    have hu : a * B u u + b * B u v = 0 := by
      have h := hw ⟨u, left_mem_spanPair u v⟩
      change B u (w : V) = 0 at h
      rw [← hab] at h
      simpa only [map_add, map_smul, smul_eq_mul] using h
    have hv : a * B v u + b * B v v = 0 := by
      have h := hw ⟨v, right_mem_spanPair u v⟩
      change B v (w : V) = 0 at h
      rw [← hab] at h
      simpa only [map_add, map_smul, smul_eq_mul] using h
    have ha : a * (B u u * B v v - B u v * B v u) = 0 := by
      linear_combination B v v * hu - B u v * hv
    have hb : b * (B u u * B v v - B u v * B v u) = 0 := by
      linear_combination B u u * hv - B v u * hu
    have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right hdet
    have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hdet
    apply Subtype.ext
    simpa only [ha0, hb0, zero_smul, zero_add] using hab.symm

/-- For an alternating form, the plane restriction is nondegenerate exactly
when the consecutive pairing is nonzero. The first vector must be nonzero. -/
theorem alternating_restrict_nondegenerate_iff
    (B : BilinForm ℝ V) (hB : B.IsAlt) (u v : V) (hu : u ≠ 0) :
    (B.restrict (spanPair u v)).Nondegenerate ↔ B u v ≠ 0 := by
  constructor
  · intro hn hp
    have he : (⟨u, left_mem_spanPair u v⟩ : spanPair u v) = 0 := by
      apply hn.1
      intro w
      obtain ⟨a, b, hab⟩ := (mem_spanPair_iff u v w).mp w.property
      change B u (w : V) = 0
      rw [← hab]
      simp only [map_add, map_smul, hB u, hp, smul_zero, add_zero]
    exact hu (congrArg Subtype.val he)
  · intro hp
    apply restrict_nondegenerate_of_gram_det_ne_zero B u v
    rw [hB u, hB v, ← hB.neg_eq u v]
    simpa using (mul_ne_zero hp hp)

/-- Indefiniteness on an actual subspace means that both signs occur. -/
def IndefiniteOn (B : BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  (∃ w ∈ W, 0 < B w w) ∧ (∃ w ∈ W, B w w < 0)

private theorem normTwo_square (B : BilinForm ℝ V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (a b : ℝ) :
    B (a • u + b • v) (a • u + b • v) =
      2 * a ^ 2 + 2 * B u v * a * b + 2 * b ^ 2 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, hv, ← hB.eq u v]
  ring

/-- The norm-two symmetric plane is indefinite exactly when the absolute
consecutive pairing exceeds two. -/
theorem normTwo_indefinite_iff (B : BilinForm ℝ V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) :
    IndefiniteOn B (spanPair u v) ↔ 2 < |B u v| := by
  constructor
  · rintro ⟨_, w, hw, hneg⟩
    obtain ⟨a, b, hab⟩ := (mem_spanPair_iff u v w).mp hw
    by_contra hn
    have hbounds := abs_le.mp (le_of_not_gt hn)
    have hq := normTwo_square B hB u v hu hv a b
    rw [hab] at hq
    have hnonneg : 0 ≤ B w w := by
      rcases le_total 0 (a * b) with hp | hp
      · have hh := mul_nonneg (show 0 ≤ B u v + 2 by linarith [hbounds.1]) hp
        nlinarith [sq_nonneg (a - b)]
      · have hh := mul_nonneg (show 0 ≤ 2 - B u v by linarith [hbounds.2])
          (neg_nonneg.mpr hp)
        nlinarith [sq_nonneg (a + b)]
    exact (not_lt_of_ge hnonneg) hneg
  · intro hp
    refine ⟨⟨u, left_mem_spanPair u v, by rw [hu]; norm_num⟩, ?_⟩
    by_cases hsign : 0 ≤ B u v
    · have hgt : 2 < B u v := by simpa only [abs_of_nonneg hsign] using hp
      refine ⟨u - v, (spanPair u v).sub_mem
        (left_mem_spanPair u v) (right_mem_spanPair u v), ?_⟩
      have hq := normTwo_square B hB u v hu hv 1 (-1)
      simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at hq
      nlinarith
    · have hlt : B u v < -2 := by
        rw [abs_of_neg (lt_of_not_ge hsign)] at hp
        linarith
      refine ⟨u + v, (spanPair u v).add_mem
        (left_mem_spanPair u v) (right_mem_spanPair u v), ?_⟩
      have hq := normTwo_square B hB u v hu hv 1 1
      simp only [one_smul] at hq
      nlinarith

/-- In the indefinite norm-two case the restriction is automatically
nondegenerate, since its Gram determinant is strictly negative. -/
theorem normTwo_restrict_nondegenerate_of_indefinite
    (B : BilinForm ℝ V) (hB : B.IsSymm) (u v : V)
    (hu : B u u = 2) (hv : B v v = 2)
    (hi : IndefiniteOn B (spanPair u v)) :
    (B.restrict (spanPair u v)).Nondegenerate := by
  apply restrict_nondegenerate_of_gram_det_ne_zero B u v
  rw [hu, hv, ← hB.eq u v]
  have hp := (normTwo_indefinite_iff B hB u v hu hv).mp hi
  have hs : 4 < (B u v) ^ 2 := by
    have h := sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (B u v)) |>.mpr hp
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  intro hz
  nlinarith

end HGM.Reversible.DensityPlanes
