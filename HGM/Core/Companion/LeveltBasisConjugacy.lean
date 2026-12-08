import HGM.Core.Companion.LeveltBasis
import HGM.Core.Companion.LeveltCompanion
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! The common cyclic basis gives simultaneous conjugacy to the manuscript's
two standard companion matrices. -/

noncomputable section

namespace HGM.LeveltTheorem

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Algebraic Levelt rigidity, for arbitrary rank-one pairs over any field. -/
theorem exists_simultaneous_companion_equiv
    (A B : V →ₗ[K] V) (e : V) (ℓ : Module.Dual K V)
    (hAB : ∀ x, A x - B x = ℓ x • e)
    (hcop : IsCoprime A.charpoly B.charpoly) {n : ℕ}
    (hd : Module.finrank K V = n + 1) :
    ∃ σ : V ≃ₗ[K] Coordinates K n,
      σ.conj A = companion (coefficients A.charpoly n) ∧
      σ.conj B = companion (coefficients B.charpoly n) := by
  obtain ⟨b, hA, hB⟩ := exists_common_shift_basis A B e ℓ hAB hcop hd
  let σ : V ≃ₗ[K] Coordinates K n := b.equivFun
  have hepsilon (i : Fin (n + 1)) : σ (b i) = epsilon i := by
    ext j
    simp [σ, epsilon_apply, eq_comm]
  have hsymm (i : Fin (n + 1)) : σ.symm (epsilon i) = b i := by
    rw [← hepsilon, σ.symm_apply_apply]
  refine ⟨σ, ?_, ?_⟩
  · have hh := companion_determined_by_shift (σ.conj A) (fun i => by
      rw [LinearEquiv.conj_apply_apply, hsymm, hA, hepsilon])
    simpa only [LinearEquiv.charpoly_conj] using hh
  · have hh := companion_determined_by_shift (σ.conj B) (fun i => by
      rw [LinearEquiv.conj_apply_apply, hsymm, hB, hepsilon])
    simpa only [LinearEquiv.charpoly_conj] using hh

/-- The same conjugacy in the direct intertwining form. -/
theorem exists_simultaneous_companion_intertwining
    (A B : V →ₗ[K] V) (e : V) (ℓ : Module.Dual K V)
    (hAB : ∀ x, A x - B x = ℓ x • e)
    (hcop : IsCoprime A.charpoly B.charpoly) {n : ℕ}
    (hd : Module.finrank K V = n + 1) :
    ∃ σ : V ≃ₗ[K] Coordinates K n,
      (∀ x, σ (A x) = companion (coefficients A.charpoly n) (σ x)) ∧
      (∀ x, σ (B x) = companion (coefficients B.charpoly n) (σ x)) := by
  obtain ⟨σ, hA, hB⟩ := exists_simultaneous_companion_equiv A B e ℓ hAB hcop hd
  refine ⟨σ, ?_, ?_⟩
  · intro x
    simpa only [LinearEquiv.conj_apply_apply, σ.symm_apply_apply] using
      congrArg (fun T : Module.End K (Coordinates K n) => T (σ x)) hA
  · intro x
    simpa only [LinearEquiv.conj_apply_apply, σ.symm_apply_apply] using
      congrArg (fun T : Module.End K (Coordinates K n) => T (σ x)) hB

end HGM.LeveltTheorem
