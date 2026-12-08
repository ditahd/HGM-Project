import HGM.Core.Lattices.Conjugacy
import HGM.Core.Lattices.ScalarExtension

/-! # Conjugacy by every automorphism of the lattice's rational span -/

noncomputable section
namespace HGM.Core.Lattices

variable {V n : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype n] [DecidableEq n]
local instance : Module ℚ V := rationalModule V

variable (M : Submodule ℤ V) [DiscreteTopology M] [IsZLattice ℝ M]

instance transportedLatticeDiscrete (e : V ≃ₗ[ℝ] V) :
    DiscreteTopology (transportedLattice e M) := by
  have heq : transportedLattice e M = ZLattice.comap ℝ M e.symm.toLinearMap := by
    exact Submodule.map_equiv_eq_comap_symm (e.restrictScalars ℤ) M
  rw [heq]
  exact ZLattice.comap_discreteTopology ℝ M
    (LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap) e.symm.injective

instance transportedLatticeIsZLattice (e : V ≃ₗ[ℝ] V) :
    IsZLattice ℝ (transportedLattice e M) where
  span_top := by
    have heq : (Submodule.span ℝ (M : Set V)).map e.toLinearMap =
        Submodule.span ℝ ((transportedLattice e M : Submodule ℤ V) : Set V) := by
      rw [Submodule.map_span]
      simp only [transportedLattice, Submodule.map_coe, LinearEquiv.coe_coe,
        LinearEquiv.restrictScalars_apply]
    rw [← heq, IsZLattice.span_top, Submodule.map_top, e.range]

omit [FiniteDimensional ℝ V] [DiscreteTopology ↥M] [IsZLattice ℝ M] in
theorem rationalSpan_transported (e : V ≃ₗ[ℝ] V) :
    rationalSpan (transportedLattice e M) =
      (rationalSpan M).map (e.restrictScalars ℚ).toLinearMap := by
  unfold rationalSpan transportedLattice
  rw [Submodule.map_span, Submodule.map_coe]
  rfl

theorem rationalAutExtension_rationalFor
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) : RationalFor (rationalAutExtension M f) M := by
  unfold RationalFor
  rw [rationalSpan_transported]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change rationalAutExtension M f y ∈ rationalSpan M
    rw [show rationalAutExtension M f y = (f ⟨y,hy⟩ : V) from
      rationalAutExtension_apply M f ⟨y,hy⟩]
    exact (f ⟨y,hy⟩).property
  · intro hx
    refine ⟨(f.symm ⟨x,hx⟩ : V), (f.symm ⟨x,hx⟩).property, ?_⟩
    change rationalAutExtension M f (f.symm ⟨x,hx⟩ : V) = x
    rw [rationalAutExtension_apply]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨x,hx⟩)

theorem thin_rationalSpanAut_conjugate (b : Module.Basis n ℝ V)
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (Γ : Subgroup (V ≃ₗ[ℝ] V)) :
    Thin b Γ M ↔ Thin b
      (Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom)
      (transportedLattice (rationalAutExtension M f) M) :=
  thin_conjugate_basis b b (rationalAutExtension M f) Γ M

theorem arithmetic_rationalSpanAut_conjugate (b : Module.Basis n ℝ V)
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (Γ : Subgroup (V ≃ₗ[ℝ] V)) :
    Arithmetic b Γ M ↔ Arithmetic b
      (Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom)
      (transportedLattice (rationalAutExtension M f) M) :=
  arithmetic_conjugate_basis b b (rationalAutExtension M f) Γ M

theorem thin_rationalSpanAut_same_lattice (b : Module.Basis n ℝ V)
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (hΓ : Γ ≤ latticeStabilizer M)
    (hconj : Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom ≤
      latticeStabilizer M) :
    Thin b Γ M ↔ Thin b (Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom) M :=
  thin_rational_conjugate b _ Γ M (ZLattice.FG ℝ M)
    (rationalAutExtension_rationalFor M f) hΓ hconj

theorem arithmetic_rationalSpanAut_same_lattice (b : Module.Basis n ℝ V)
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (hΓ : Γ ≤ latticeStabilizer M)
    (hconj : Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom ≤
      latticeStabilizer M) :
    Arithmetic b Γ M ↔ Arithmetic b
      (Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom) M :=
  arithmetic_rational_conjugate b _ Γ M (ZLattice.FG ℝ M)
    (rationalAutExtension_rationalFor M f) hΓ hconj

end HGM.Core.Lattices
