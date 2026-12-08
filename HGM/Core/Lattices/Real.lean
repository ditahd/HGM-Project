import HGM.Core.Lattices.Thin
import Mathlib.Algebra.Module.ZLattice.Basic

/-! # The assertions for actual discrete full lattices

`IsZLattice ℝ M`, with its discrete topology, is the usual full lattice
condition. Finite generation in the algebraic comparison theorems is
therefore a consequence, rather than an extra lattice hypothesis.
-/

noncomputable section

namespace HGM.Core.Lattices

open scoped Pointwise

variable {V n : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype n] [DecidableEq n]

local instance rationalModuleFullReal : Module ℚ V := rationalModule V

theorem full_lattice_sandwich (M N : Submodule ℤ V)
    [DiscreteTopology M] [DiscreteTopology N] [IsZLattice ℝ M] [IsZLattice ℝ N]
    (hspan : rationalSpan M = rationalSpan N) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℚ) • M ≤ N ∧ N ≤ (d : ℚ)⁻¹ • M :=
  exists_sandwich M N (ZLattice.FG ℝ M) (ZLattice.FG ℝ N) hspan

theorem full_lattice_stabilizers_commensurable (M N : Submodule ℤ V)
    [DiscreteTopology M] [DiscreteTopology N] [IsZLattice ℝ M] [IsZLattice ℝ N]
    (hspan : rationalSpan M = rationalSpan N) (S : Subgroup (V ≃ₗ[ℝ] V)) :
    (S ⊓ latticeStabilizer M).Commensurable (S ⊓ latticeStabilizer N) :=
  restricted_stabilizers_commensurable M N (ZLattice.FG ℝ M) (ZLattice.FG ℝ N) hspan S

theorem thin_full_lattice_iff (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M N : Submodule ℤ V) [DiscreteTopology M] [DiscreteTopology N]
    [IsZLattice ℝ M] [IsZLattice ℝ N] (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    Thin b Γ M ↔ Thin b Γ N :=
  thin_lattice_iff b Γ M N (ZLattice.FG ℝ M) (ZLattice.FG ℝ N) hspan hΓM hΓN

theorem arithmetic_full_lattice_iff (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M N : Submodule ℤ V)
    [DiscreteTopology M] [DiscreteTopology N] [IsZLattice ℝ M] [IsZLattice ℝ N]
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    Arithmetic b Γ M ↔ Arithmetic b Γ N :=
  arithmetic_lattice_iff b Γ M N (ZLattice.FG ℝ M) (ZLattice.FG ℝ N) hspan hΓM hΓN

end HGM.Core.Lattices
