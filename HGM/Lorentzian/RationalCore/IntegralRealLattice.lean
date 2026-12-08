import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discreteness of a full integral lattice

Pairing with a finite spanning subset isolates zero in the lattice. Only
nondegeneracy in the second variable is needed.
-/

namespace HGM.Lorentzian.VerticalOrbitLattice

/-- A full integral submodule for a bilinear form with trivial right radical is discrete. -/
theorem discreteTopology_of_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) (Q : LinearMap.BilinForm ℝ V)
    (hn : ∀ x, (∀ y, Q y x = 0) → x = 0)
    (hfull : Submodule.span ℝ (L : Set V) = ⊤)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ a : ℤ, Q x y = a) :
    DiscreteTopology L := by
  obtain ⟨s, hs, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (L : Set V)
  have hzero : ({0} : Set L) = ⋂ y ∈ s, {x : L | |Q y x| < 1} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro rfl y _
      simp
    · intro hx
      have hker : Submodule.span ℝ (s : Set V) ≤ (Q.flip (x : V)).ker := by
        refine Submodule.span_le.mpr ?_
        intro y hy
        change Q y x = 0
        obtain ⟨a, ha⟩ := hint y (hs hy) x x.property
        have hlt := hx y hy
        rw [ha, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hlt
        simp [ha, hlt]
      rw [hspan, hfull] at hker
      exact Subtype.ext (hn x fun y => hker (Submodule.mem_top : y ∈ ⊤))
  rw [discreteTopology_iff_isOpen_singleton_zero, hzero]
  refine isOpen_biInter_finset fun y _ => ?_
  exact isOpen_lt ((Q y).continuous_of_finiteDimensional.comp continuous_subtype_val).abs
    continuous_const

end HGM.Lorentzian.VerticalOrbitLattice
