import HGM.Core.Reversible.InvariantForm
import HGM.Monoid.Systems.Core

/-!
# Uniqueness and all symmetries of the normalized Levelt form

These statements apply whenever the distinguished vector is cyclic for `A`.
No nondegeneracy, endpoint exclusion, or unit-circle assumption is imposed.
-/

noncomputable section

namespace HGM.Reversible

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Preservation by an automorphism entails preservation by every integer power. -/
theorem bilinear_preserved_zpow (B : LinearMap.BilinForm ℝ V) (A : V ≃ₗ[ℝ] V)
    (hA : ∀ u v, B (A u) (A v) = B u v) (n : ℤ) (u v : V) :
    B ((A ^ n) u) ((A ^ n) v) = B u v := by
  let H : Subgroup (V ≃ₗ[ℝ] V) :=
    { carrier := {f | ∀ x y, B (f x) (f y) = B x y}
      one_mem' := by intro x y; rfl
      mul_mem' := by
        intro f g hf hg x y
        change B (f (g x)) (f (g y)) = B x y
        rw [hf, hg]
      inv_mem' := by
        intro f hf x y
        have h := hf (f.symm x) (f.symm y)
        simpa only [LinearEquiv.apply_symm_apply] using h.symm }
  exact H.zpow_mem hA n u v

/-- The normalization and `A`-invariance determine all values on the cyclic orbit. -/
theorem normalized_bilinear_orbit (S : System V) (B : LinearMap.BilinForm ℝ V)
    (hA : ∀ u v, B (S.A u) (S.A v) = B u v)
    (he : ∀ v, B S.e v = S.φ v) (n : ℤ) (v : V) :
    B ((S.A ^ n) S.e) v = S.φ ((S.A ^ (-n)) v) := by
  have h := bilinear_preserved_zpow B S.A hA n S.e ((S.A ^ (-n)) v)
  have hinv : (S.A ^ n) ((S.A ^ (-n)) v) = v := by
    rw [← LinearEquiv.mul_apply, ← zpow_add]
    simp
  rw [hinv, he] at h
  exact h

/-- The constructed form is the unique normalized `A`-invariant form. -/
theorem normalized_bilinear_eq (S : System V) (hcyc : S.LaurentCyclic)
    (B : LinearMap.BilinForm ℝ V)
    (hA : ∀ u v, B (S.A u) (S.A v) = B u v)
    (he : ∀ v, B S.e v = S.φ v) : B = S.invariantForm hcyc := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  obtain ⟨p, rfl⟩ := hcyc u
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single n a =>
    simp only [S.orbitMap_single, map_smul, LinearMap.smul_apply, smul_eq_mul,
      S.invariantForm_orbit, normalized_bilinear_orbit S B hA he]

/-- The shift preserves the constructed form in both types. -/
theorem invariantForm_X (S : System V) (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.X u) (S.X v) = S.invariantForm hcyc u v := by
  have h := S.invariantForm_B hcyc u v
  simpa only [S.B_apply, map_neg, LinearMap.neg_apply, neg_neg] using h

/-- The reversal has the prescribed type-dependent multiplier. -/
theorem invariantForm_E (S : System V) (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.E u) (S.E v) = -S.ν * S.invariantForm hcyc u v := by
  have h := S.invariantForm_iota hcyc u v
  simpa only [S.iota_apply, S.invariantForm_U] using h

/-- All clauses of the normalized-form theorem before nondegeneracy is asserted. -/
theorem existsUnique_normalized_form_of_laurentCyclic (S : System V)
    (hcyc : S.LaurentCyclic) :
    ∃! B : LinearMap.BilinForm ℝ V,
      (∀ u v, B (S.A u) (S.A v) = B u v) ∧ (∀ v, B S.e v = S.φ v) := by
  refine ⟨S.invariantForm hcyc, ⟨S.invariantForm_A hcyc, S.invariantForm_e_left hcyc⟩, ?_⟩
  intro B hB
  exact normalized_bilinear_eq S hcyc B hB.1 hB.2

/-- Coprime characteristic polynomials supply nondegeneracy without a
separately assumed invariant-form conclusion. -/
theorem normalized_form_nondegenerate_of_coprime [FiniteDimensional ℝ V]
    (S : System V) (hcyc : S.LaurentCyclic)
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    (S.invariantForm hcyc).Nondegenerate := by
  obtain ⟨_, hirred, hAB⟩ := S.invariantForm_data_of_coprime_charpoly hcop
  exact S.invariantForm_nondegenerate hcyc hirred hAB

end HGM.Reversible
