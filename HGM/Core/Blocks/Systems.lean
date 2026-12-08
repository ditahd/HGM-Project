import HGM.Core.LinearAlgebra.MonomialSpectralTrace
import Mathlib.Algebra.DirectSum.Module

/-!
# Genuine complex linear block systems

`BasisBlockSystem A B` records a finite internal direct sum of nonzero complex
subspaces, with actual subspace images under the two generators.  A basis of
each summand is included solely to make matrix arguments convenient.  Block
dimensions may vary: no transitivity, uniform-dimension, or polynomial-dilation
assumption is hidden in the definition.

The theorem proved below excludes systems consisting of lines under a trace
gap greater than two.  Full block primitivity also needs the higher-dimensional
block argument and the irreducibility argument excluding mixed dimensions;
neither is claimed here.
-/

noncomputable section

namespace HGM.BlockSystems

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A genuine nontrivial imprimitivity system with chosen component bases. -/
structure BasisBlockSystem (A B : V ≃ₗ[ℂ] V) where
  blockCount : ℕ
  blockCount_ge_two : 2 ≤ blockCount
  block : Fin blockCount → Submodule ℂ V
  internal : DirectSum.IsInternal block
  blockDim : Fin blockCount → ℕ
  blockDim_pos : ∀ i, 0 < blockDim i
  basis : ∀ i, Basis (Fin (blockDim i)) ℂ (block i)
  permA : Equiv.Perm (Fin blockCount)
  permB : Equiv.Perm (Fin blockCount)
  mapA : ∀ i, (block i).map A.toLinearMap = block (permA i)
  mapB : ∀ i, (block i).map B.toLinearMap = block (permB i)

/-- Irreducibility of the actual pair of linear transformations. -/
def IrreduciblePair (A B : V ≃ₗ[ℂ] V) : Prop :=
  ∀ W : Submodule ℂ V,
    (∀ x ∈ W, A x ∈ W) → (∀ x ∈ W, B x ∈ W) → W = ⊥ ∨ W = ⊤

/-- Primitivity means a nonzero space, irreducibility, and absence of a genuine linear block
system.  It is distinct from primitiveness of a polynomial under `X ↦ X^k`. -/
def PrimitivePair (A B : V ≃ₗ[ℂ] V) : Prop :=
  (∃ x : V, x ≠ 0) ∧ IrreduciblePair A B ∧ ¬ Nonempty (BasisBlockSystem A B)

namespace BasisBlockSystem

variable {A B : V ≃ₗ[ℂ] V} (S : BasisBlockSystem A B)

/-- The basis of the whole space obtained from the internal direct sum. -/
noncomputable def collectedBasis :
    Basis (Σ i : Fin S.blockCount, Fin (S.blockDim i)) ℂ V :=
  S.internal.collectedBasis S.basis

theorem mapA_mem {i : Fin S.blockCount} {x : V} (hx : x ∈ S.block i) :
    A x ∈ S.block (S.permA i) := by
  rw [← S.mapA i]
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

theorem mapB_mem {i : Fin S.blockCount} {x : V} (hx : x ∈ S.block i) :
    B x ∈ S.block (S.permB i) := by
  rw [← S.mapB i]
  exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩

theorem repr_A_basis_eq_zero
    (j i : Σ k : Fin S.blockCount, Fin (S.blockDim k))
    (hij : i.1 ≠ S.permA j.1) :
    S.collectedBasis.repr (A (S.collectedBasis j)) i = 0 :=
  S.internal.collectedBasis_repr_of_mem_ne S.basis (Ne.symm hij)
    (S.mapA_mem (S.internal.collectedBasis_mem S.basis j))

theorem repr_B_basis_eq_zero
    (j i : Σ k : Fin S.blockCount, Fin (S.blockDim k))
    (hij : i.1 ≠ S.permB j.1) :
    S.collectedBasis.repr (B (S.collectedBasis j)) i = 0 :=
  S.internal.collectedBasis_repr_of_mem_ne S.basis (Ne.symm hij)
    (S.mapB_mem (S.internal.collectedBasis_mem S.basis j))

private theorem index_eq_of_fst_eq_of_lines
    (hline : ∀ i, S.blockDim i = 1)
    (x y : Σ k : Fin S.blockCount, Fin (S.blockDim k))
    (hxy : x.1 = y.1) : x = y := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  dsimp only at hxy
  subst j
  haveI : Subsingleton (Fin (S.blockDim i)) := by rw [hline i]; infer_instance
  exact congrArg (Sigma.mk i) (Subsingleton.elim a b)

theorem columnSparse_A_of_lines (hline : ∀ i, S.blockDim i = 1) :
    HGM.MonomialTrace.ColumnSparse
      (LinearMap.toMatrix S.collectedBasis S.collectedBasis A.toLinearMap) := by
  intro j i k hi hk
  simp only [LinearMap.toMatrix_apply] at hi hk
  have hi' : i.1 = S.permA j.1 := by
    by_contra h
    exact hi (S.repr_A_basis_eq_zero j i h)
  have hk' : k.1 = S.permA j.1 := by
    by_contra h
    exact hk (S.repr_A_basis_eq_zero j k h)
  exact S.index_eq_of_fst_eq_of_lines hline i k (hi'.trans hk'.symm)

theorem columnSparse_B_of_lines (hline : ∀ i, S.blockDim i = 1) :
    HGM.MonomialTrace.ColumnSparse
      (LinearMap.toMatrix S.collectedBasis S.collectedBasis B.toLinearMap) := by
  intro j i k hi hk
  simp only [LinearMap.toMatrix_apply] at hi hk
  have hi' : i.1 = S.permB j.1 := by
    by_contra h
    exact hi (S.repr_B_basis_eq_zero j i h)
  have hk' : k.1 = S.permB j.1 := by
    by_contra h
    exact hk (S.repr_B_basis_eq_zero j k h)
  exact S.index_eq_of_fst_eq_of_lines hline i k (hi'.trans hk'.symm)

/-- A trace gap greater than two excludes genuine block systems of lines.
This is the complete monomial branch, with spectral and rank-one inputs stated
for the actual linear maps. -/
theorem not_all_lines_of_trace_gap [FiniteDimensional ℂ V]
    (hAunit : ∀ z : ℂ, A.toLinearMap.charpoly.IsRoot z → ‖z‖ = 1)
    (hBunit : ∀ z : ℂ, B.toLinearMap.charpoly.IsRoot z → ‖z‖ = 1)
    (e : V) (φ : V →ₗ[ℂ] ℂ)
    (hfactor : ∀ x, A x - B x = φ x • e)
    (hgap : 2 < ‖LinearMap.trace ℂ V A.toLinearMap -
      LinearMap.trace ℂ V B.toLinearMap‖) :
    ¬ (∀ i, S.blockDim i = 1) := by
  intro hline
  exact (not_le_of_gt hgap)
    (HGM.MonomialTrace.norm_linear_trace_sub_le_two S.collectedBasis
      A.toLinearMap B.toLinearMap (S.columnSparse_A_of_lines hline)
      (S.columnSparse_B_of_lines hline) hAunit hBunit e φ hfactor)

end BasisBlockSystem

end HGM.BlockSystems
