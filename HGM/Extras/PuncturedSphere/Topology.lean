import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.LocPathConnected

/-! # Basic topology of the actual punctured plane -/

namespace HGM.Extras.PuncturedSphere

theorem space_isOpen : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
  (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).inter (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})

theorem inclusion_isOpenEmbedding :
    Topology.IsOpenEmbedding ((↑) : {z : ℂ // z ≠ 0 ∧ z ≠ 1} → ℂ) :=
  space_isOpen.isOpenEmbedding_subtypeVal

instance : PathConnectedSpace {z : ℂ // z ≠ 0 ∧ z ≠ 1} := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  have h := ((Set.countable_singleton (1 : ℂ)).insert 0).isPathConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])
  have heq : ({0, 1} : Set ℂ)ᶜ = {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by ext z; simp
  rw [heq] at h
  exact h

instance : LocPathConnectedSpace {z : ℂ // z ≠ 0 ∧ z ≠ 1} :=
  space_isOpen.locPathConnectedSpace

end HGM.Extras.PuncturedSphere
