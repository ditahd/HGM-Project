import HGM.Core.Companion.LeveltRankOne
import HGM.Core.Companion.LeveltBasisConjugacy

/-! # Simultaneous conjugacy for arbitrary coprime rank-one pairs -/

noncomputable section

namespace HGM.LeveltTheorem

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Two rank-one pairs with the same coprime characteristic polynomials are
simultaneously conjugate. -/
theorem same_charpolys_simultaneous_conjugacy (A B A' B' : V →ₗ[K] V)
    (hrank : finrank K (B - A).range = 1)
    (hrank' : finrank K (B' - A').range = 1)
    (hcop : IsCoprime A.charpoly B.charpoly)
    (hA : A.charpoly = A'.charpoly) (hB : B.charpoly = B'.charpoly) :
    ∃ T : V ≃ₗ[K] V,
      (∀ x, T (A x) = A' (T x)) ∧ (∀ x, T (B x) = B' (T x)) := by
  have hpos : 0 < finrank K V := by
    have hle := Submodule.finrank_le (B - A).range
    omega
  obtain ⟨n, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨e, ℓ, _, _, hD⟩ := exists_rankOne_factorization (B - A) hrank
  obtain ⟨e', ℓ', _, _, hD'⟩ := exists_rankOne_factorization (B' - A') hrank'
  have hBA : ∀ x, B x - A x = ℓ x • e := hD
  have hBA' : ∀ x, B' x - A' x = ℓ' x • e' := hD'
  obtain ⟨σ, hσB, hσA⟩ := exists_simultaneous_companion_intertwining
    B A e ℓ hBA hcop.symm hd
  obtain ⟨τ, hτB, hτA⟩ := exists_simultaneous_companion_intertwining
    B' A' e' ℓ' hBA' (by simpa only [hA, hB] using hcop.symm) hd
  refine ⟨σ.trans τ.symm, ?_, ?_⟩
  · intro x
    apply τ.injective
    change τ (τ.symm (σ (A x))) = τ (A' (τ.symm (σ x)))
    rw [τ.apply_symm_apply, hσA, hτA, τ.apply_symm_apply, hA]
  · intro x
    apply τ.injective
    change τ (τ.symm (σ (B x))) = τ (B' (τ.symm (σ x)))
    rw [τ.apply_symm_apply, hσB, hτB, τ.apply_symm_apply, hB]

end HGM.LeveltTheorem
