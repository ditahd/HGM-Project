import HGM.Monoid.Triples.FiniteConeClosureAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Closedness of finitely generated real cones

A finite cone is the finite union of the cones on its linearly independent
generating subsets. Each such cone is a closed linear embedding of a
nonnegative orthant. No salience or positive-functional assumption is used.
-/

noncomputable section
namespace HGM.ReversibleChecks

open Finset
open HGM.FiniteCertificates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A cone on independent generators is a closed embedded orthant. -/
theorem isClosed_finiteCone_of_independent (M : Finset V)
    (hM : LinearIndependent ℝ ((↑) : M → V)) :
    IsClosed (finiteCone M : Set V) := by
  classical
  let L : (M → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ ((↑) : M → V)
  have hL : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hM
  have hclosed : IsClosed {a : M → ℝ | ∀ i, 0 ≤ a i} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have himage : (finiteCone M : Set V) = L '' {a : M → ℝ | ∀ i, 0 ≤ a i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨f, hf, hsum⟩ := (mem_finiteCone_sum M x).mp hx
      refine ⟨fun i => f i, fun i => hf i i.property, ?_⟩
      change (∑ i : M, f (i : V) • (i : V)) = x
      exact (Finset.sum_coe_sort (f := fun v : V => f v • v) (s := M)).trans hsum
    · rintro ⟨a, ha, rfl⟩
      change (∑ i : M, a i • (i : V)) ∈ finiteCone M
      apply Submodule.sum_mem
      intro i _
      exact (finiteCone M).smul_mem (ha i) (PointedCone.subset_span i.property)
  rw [himage]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)).isClosedMap
    _ hclosed

/-- Every finitely generated real cone is closed, even in an ambient normed
space of arbitrary dimension. -/
theorem isClosed_finiteCone (M : Finset V) : IsClosed (finiteCone M : Set V) := by
  classical
  let I : Finset (Finset V) := M.powerset.filter fun (N : Finset V) =>
    LinearIndependent ℝ ((↑) : N → V)
  have heq : (finiteCone M : Set V) = ⋃ N ∈ I, (finiteCone N : Set V) := by
    ext x
    constructor
    · intro hx
      obtain ⟨N, hNM, hN, hxN⟩ := exists_independent_finiteCone_subset M hx
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr hNM, hN⟩, hxN⟩⟩
    · intro hx
      obtain ⟨N, hNI, hxN⟩ := Set.mem_iUnion₂.mp hx
      have hNM : N ⊆ M := mem_powerset.mp (mem_filter.mp hNI).1
      exact (Submodule.span_mono hNM) hxN
  rw [heq]
  exact I.finite_toSet.isClosed_biUnion fun N hN =>
    isClosed_finiteCone_of_independent N (mem_filter.mp hN).2

end HGM.ReversibleChecks
