import HGM.Core.Companion.LeveltRankOne
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Common spectrum forces reducibility

A rank-one pair with a common eigenvalue has an explicit nonzero proper common
invariant subspace.  The argument works over every field containing that
eigenvalue, with no simplicity hypothesis on either spectrum.
-/

noncomputable section

namespace HGM.LeveltTheorem

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem reducible_of_common_root (A B : V →ₗ[K] V)
    (hrank : finrank K (B - A).range = 1) (z : K)
    (hAz : A.charpoly.IsRoot z) (hBz : B.charpoly.IsRoot z) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) := by
  obtain ⟨e, ℓ, he, hℓ, hD⟩ := exists_rankOne_factorization (B - A) hrank
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly A z).2 hAz).exists_hasEigenvector
  have hvA : A v = z • v := hv.apply_eq_smul
  by_cases hℓv : ℓ v = 0
  · let W : Submodule K V := Submodule.span K {v}
    have hvW : v ∈ W := Submodule.mem_span_singleton_self v
    have hvB : B v = z • v := by
      have h := hD v
      simp only [LinearMap.sub_apply, hℓv, zero_smul, sub_eq_zero] at h
      exact h.trans hvA
    have hWℓ : W ≤ LinearMap.ker ℓ := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hℓv
    have hWbot : W ≠ ⊥ := by
      intro h
      exact hv.2 (by simpa [h] using hvW)
    have hWtop : W ≠ ⊤ := by
      intro h
      apply hℓ
      apply LinearMap.ext
      intro x
      exact hWℓ (by simp [h])
    refine ⟨W, hWbot, hWtop, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hvA, smul_smul]
      exact W.smul_mem _ hvW
    · intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hvB, smul_smul]
      exact W.smul_mem _ hvW
  · let C : V →ₗ[K] V := B - z • LinearMap.id
    let W : Submodule K V := C.range
    have heW : e ∈ W := by
      have hCv : C v = ℓ v • e := by
        simpa only [C, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, hvA] using hD v
      have hmem : ℓ v • e ∈ W := hCv ▸ LinearMap.mem_range_self C v
      have hmem' := W.smul_mem (ℓ v)⁻¹ hmem
      simpa [smul_smul, hℓv] using hmem'
    have hWB : ∀ x ∈ W, B x ∈ W := by
      rintro x ⟨y, rfl⟩
      refine ⟨B y, ?_⟩
      simp only [C, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_sub, map_smul]
    have hWA : ∀ x ∈ W, A x ∈ W := by
      intro x hx
      have hAx : A x = B x - ℓ x • e := by
        have h := hD x
        dsimp only [LinearMap.sub_apply] at h
        calc
          A x = B x - (B x - A x) := (sub_sub_cancel _ _).symm
          _ = B x - ℓ x • e := by rw [h]
      rw [hAx]
      exact W.sub_mem (hWB x hx) (W.smul_mem _ heW)
    have hWbot : W ≠ ⊥ := by
      intro h
      exact he (by simpa [h] using heW)
    have hWtop : W ≠ ⊤ := by
      intro h
      have hker : C.ker = ⊥ := LinearMap.ker_eq_bot_iff_range_eq_top.mpr h
      obtain ⟨w, hw⟩ :=
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly B z).2 hBz).exists_hasEigenvector
      apply hw.2
      have hwker : w ∈ C.ker := by
        change B w - z • w = 0
        rw [hw.apply_eq_smul, sub_self]
      simpa [hker] using hwker
    exact ⟨W, hWbot, hWtop, hWA, hWB⟩

/-- The common-root assertion in the paper, using its multiplicative rank-one
definition of a hypergeometric pair. -/
theorem hypergeometric_pair_reducible_of_common_root (A B : V ≃ₗ[K] V)
    (hrank : finrank K
      (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1)
    (z : K) (hAz : A.toLinearMap.charpoly.IsRoot z)
    (hBz : B.toLinearMap.charpoly.IsRoot z) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) := by
  exact reducible_of_common_root A.toLinearMap B.toLinearMap
    (rank_difference_of_rank_quotient A B hrank) z hAz hBz

end HGM.LeveltTheorem
