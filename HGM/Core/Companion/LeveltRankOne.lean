import HGM.Core.LinearAlgebra.CyclicBasis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Rank-one reduction for the algebraic Levelt theorem

These lemmas concern arbitrary finite-dimensional pairs over a field.  In
particular, they impose no real structure or reciprocity condition on the
characteristic polynomials.
-/

noncomputable section

namespace HGM.LeveltTheorem

open Polynomial Module

section Generic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Every linear map of rank one has an actual vector-covector factorization. -/
theorem exists_rankOne_factorization (D : V →ₗ[K] V)
    (hrank : finrank K D.range = 1) :
    ∃ (e : V) (ℓ : Module.Dual K V),
      e ≠ 0 ∧ ℓ ≠ 0 ∧ ∀ x, D x = ℓ x • e := by
  let b : Basis Unit K D.range := Module.basisUnique Unit hrank
  let e : V := (b () : V)
  let ℓ : Module.Dual K V := (b.coord ()).comp D.rangeRestrict
  have he : e ≠ 0 := by
    intro h
    apply b.ne_zero ()
    exact Subtype.ext h
  have hD (x : V) : D x = ℓ x • e := by
    have h := congrArg (fun y : D.range => (y : V)) (b.sum_repr (D.rangeRestrict x))
    simpa [ℓ, e] using h.symm
  have hℓ : ℓ ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := (b ()).property
    apply he
    change (b () : V) = 0
    rw [← hx, hD, h]
    simp
  exact ⟨e, ℓ, he, hℓ, hD⟩

omit [FiniteDimensional K V] in
/-- Left multiplication by an invertible map preserves the rank of a map. -/
theorem finrank_range_equiv_comp (T : V ≃ₗ[K] V) (D : V →ₗ[K] V) :
    finrank K (T.toLinearMap.comp D).range = finrank K D.range := by
  rw [LinearMap.range_comp]
  exact T.finrank_map_eq D.range

omit [FiniteDimensional K V] in
/-- The multiplicative definition of a hypergeometric pair gives a rank-one
additive difference. -/
theorem rank_difference_of_rank_quotient (A B : V ≃ₗ[K] V)
    (hrank : finrank K
      (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1) :
    finrank K (B.toLinearMap - A.toLinearMap).range = 1 := by
  have h : A.toLinearMap.comp
      (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id) =
      B.toLinearMap - A.toLinearMap := by
    ext x
    simp
  rw [← h, finrank_range_equiv_comp]
  exact hrank

/-- Rank one and coprime characteristic polynomials imply irreducibility.
This is the simultaneous-invariant-subspace formulation, over any field. -/
theorem irreducible_of_rank_one (A B : V →ₗ[K] V)
    (hrank : finrank K (B - A).range = 1)
    (hcoprime : IsCoprime A.charpoly B.charpoly)
    (W : Submodule K V)
    (hWA : ∀ x ∈ W, A x ∈ W) (hWB : ∀ x ∈ W, B x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨e, ℓ, _, _, hD⟩ := exists_rankOne_factorization (B - A) hrank
  have hBA : ∀ x, B x - A x = ℓ x • e := hD
  exact (HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    B A e ℓ hBA hcoprime.symm).2.2 W hWB hWA

end Generic

/-- For complex polynomials, absence of a common root is exactly coprimality. -/
theorem isCoprime_of_no_common_root {f g : ℂ[X]}
    (hroot : ∀ z : ℂ, ¬ (f.IsRoot z ∧ g.IsRoot z)) : IsCoprime f g := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ f g).2
  intro z
  change f.eval z ≠ 0 ∨ g.eval z ≠ 0
  exact not_and_or.mp (hroot z)

/-- The irreducibility assertion in the complex hypergeometric-pair theorem. -/
theorem hypergeometric_pair_irreducible {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : V ≃ₗ[ℂ] V)
    (hrank : finrank ℂ
      (A.symm.toLinearMap.comp B.toLinearMap - LinearMap.id).range = 1)
    (hroot : ∀ z : ℂ,
      ¬ (A.toLinearMap.charpoly.IsRoot z ∧ B.toLinearMap.charpoly.IsRoot z))
    (W : Submodule ℂ V)
    (hWA : ∀ x ∈ W, A x ∈ W) (hWB : ∀ x ∈ W, B x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  exact irreducible_of_rank_one A.toLinearMap B.toLinearMap
    (rank_difference_of_rank_quotient A B hrank)
    (isCoprime_of_no_common_root hroot) W hWA hWB

end HGM.LeveltTheorem
