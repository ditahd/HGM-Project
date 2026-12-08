import HGM.Core.Companion.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The finite basis supplied by a cyclic vector

The cyclic-vector assertions in Proposition `prop:pair` give an actual basis
consisting of exactly the first `dim V` powers. Cayley--Hamilton supplies the
finite spanning statement; independence follows from the dimension count.
-/

noncomputable section

namespace HGM.Companion

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- The first `dim V` vectors of a Krylov orbit. -/
def finiteCyclicSpan (A : V →ₗ[K] V) (e : V) : Submodule K V :=
  Submodule.span K (Set.range fun i : Fin (Module.finrank K V) => (A ^ (i : ℕ)) e)

/-- Cayley--Hamilton expresses every forward iterate using the first `dim V`
iterates, without an independence or invertibility assumption. -/
theorem pow_mem_finiteCyclicSpan (A : V →ₗ[K] V) (e : V) (n : ℕ) :
    (A ^ n) e ∈ finiteCyclicSpan A e := by
  by_cases hd : Module.finrank K V = 0
  · have hz : ∀ v : V, v = 0 := (finrank_zero_iff_forall_zero (K := K) (V := V)).mp hd
    rw [hz ((A ^ n) e)]
    exact Submodule.zero_mem _
  · have hchar : A.charpoly ≠ 1 := by
      intro h
      apply hd
      rw [← A.charpoly_natDegree, h, natDegree_one]
    have hdeg : (X ^ n %ₘ A.charpoly).natDegree < Module.finrank K V := by
      simpa only [A.charpoly_natDegree] using
        Polynomial.natDegree_modByMonic_lt (X ^ n) A.charpoly_monic hchar
    rw [A.pow_eq_aeval_mod_charpoly n, Polynomial.aeval_eq_sum_range' hdeg]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    apply (finiteCyclicSpan A e).sum_mem
    intro i hi
    apply (finiteCyclicSpan A e).smul_mem
    exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩

/-- The infinite and finite forward cyclic spans coincide. -/
theorem cyclicSpan_eq_finiteCyclicSpan (A : V →ₗ[K] V) (e : V) :
    cyclicSpan A e = finiteCyclicSpan A e := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact pow_mem_finiteCyclicSpan A e n
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_cyclicSpan A e i

/-- A cyclic vector spans through precisely its first `dim V` iterates. -/
theorem finiteCyclicSpan_eq_top (A : V →ₗ[K] V) (e : V) (hcyc : Cyclic A e) :
    finiteCyclicSpan A e = ⊤ := by
  rw [← cyclicSpan_eq_finiteCyclicSpan]
  exact hcyc

/-- The first `dim V` powers of a cyclic vector form an actual basis. -/
def cyclicBasis (A : V →ₗ[K] V) (e : V) (hcyc : Cyclic A e) :
    Module.Basis (Fin (Module.finrank K V)) K V :=
  basisOfTopLeSpanOfCardEqFinrank (fun i : Fin (Module.finrank K V) => (A ^ (i : ℕ)) e)
    (by change ⊤ ≤ finiteCyclicSpan A e; rw [finiteCyclicSpan_eq_top A e hcyc])
    (Fintype.card_fin _)

@[simp] theorem cyclicBasis_apply (A : V →ₗ[K] V) (e : V) (hcyc : Cyclic A e)
    (i : Fin (Module.finrank K V)) : cyclicBasis A e hcyc i = (A ^ (i : ℕ)) e := by
  simp [cyclicBasis]

/-- The required independence is a consequence of cyclicity, not an added
hypothesis of the basis construction. -/
theorem linearIndependent_first_powers (A : V →ₗ[K] V) (e : V) (hcyc : Cyclic A e) :
    LinearIndependent K (fun i : Fin (Module.finrank K V) => (A ^ (i : ℕ)) e) := by
  simpa only [cyclicBasis, coe_basisOfTopLeSpanOfCardEqFinrank] using
    (cyclicBasis A e hcyc).linearIndependent

end HGM.Companion
