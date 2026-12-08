import HGM.Core.Lattices.Thin

/-! # Conjugacy of actual lattice points and thinness -/

noncomputable section

namespace HGM.Core.Lattices

variable {V W n m : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

def transportedLattice (e : V ≃ₗ[ℝ] W) (M : Submodule ℤ V) : Submodule ℤ W :=
  M.map (e.restrictScalars ℤ).toLinearMap

@[simp] theorem mem_transportedLattice (e : V ≃ₗ[ℝ] W) (M : Submodule ℤ V) (x : W) :
    x ∈ transportedLattice e M ↔ e.symm x ∈ M :=
  Submodule.mem_map_equiv M

theorem latticeStabilizer_conjugate (e : V ≃ₗ[ℝ] W) (M : Submodule ℤ V) :
    (latticeStabilizer M).map (HGM.linearAutConj e).toMonoidHom =
      latticeStabilizer (transportedLattice e M) := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    apply (mem_latticeStabilizer (transportedLattice e M) (HGM.linearAutConj e h)).mpr
    intro x
    rw [mem_transportedLattice, mem_transportedLattice]
    change e.symm (e (h (e.symm x))) ∈ M ↔ e.symm x ∈ M
    rw [e.symm_apply_apply]
    exact (mem_latticeStabilizer M h).mp hh (e.symm x)
  · intro hg
    refine ⟨(HGM.linearAutConj e).symm g, ?_, (HGM.linearAutConj e).apply_symm_apply g⟩
    apply (mem_latticeStabilizer M ((HGM.linearAutConj e).symm g)).mpr
    intro x
    change e.symm (g (e x)) ∈ M ↔ x ∈ M
    simpa only [mem_transportedLattice, e.symm_apply_apply] using
      (mem_latticeStabilizer (transportedLattice e M) g).mp hg (e x)

theorem preserving_conjugate_iff (e : V ≃ₗ[ℝ] W) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) :
    Γ.map (HGM.linearAutConj e).toMonoidHom ≤ latticeStabilizer (transportedLattice e M) ↔
      Γ ≤ latticeStabilizer M := by
  rw [← latticeStabilizer_conjugate]
  constructor
  · intro h g hg
    have hh := h (show HGM.linearAutConj e g ∈ Γ.map (HGM.linearAutConj e).toMonoidHom
      from ⟨g,hg,rfl⟩)
    simpa only [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] using hh
  · exact Subgroup.map_mono

theorem integralClosureGroup_conjugate (b : Module.Basis n ℝ V) (e : V ≃ₗ[ℝ] W)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    (integralClosureGroup b Γ M).map (HGM.linearAutConj e).toMonoidHom =
      integralClosureGroup (b.map e) (Γ.map (HGM.linearAutConj e).toMonoidHom)
        (transportedLattice e M) := by
  unfold integralClosureGroup
  rw [Subgroup.map_inf _ _ _ (HGM.linearAutConj e).injective,
    HGM.Zariski.linearClosure_conjugate, latticeStabilizer_conjugate]

theorem conjugate_index_eq (b : Module.Basis n ℝ V) (e : V ≃ₗ[ℝ] W)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    (Γ.map (HGM.linearAutConj e).toMonoidHom).relIndex
      (integralClosureGroup (b.map e) (Γ.map (HGM.linearAutConj e).toMonoidHom)
        (transportedLattice e M)) = Γ.relIndex (integralClosureGroup b Γ M) := by
  rw [← integralClosureGroup_conjugate]
  exact Subgroup.relIndex_map_map_of_injective _ _ (HGM.linearAutConj e).injective

theorem thin_conjugate (b : Module.Basis n ℝ V) (e : V ≃ₗ[ℝ] W)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    Thin b Γ M ↔ Thin (b.map e) (Γ.map (HGM.linearAutConj e).toMonoidHom)
      (transportedLattice e M) := by
  unfold Thin
  exact and_congr (preserving_conjugate_iff e Γ M).symm
    (and_congr ((HGM.linearAutConj e).subgroupMap Γ).toEquiv.infinite_iff
      (by rw [conjugate_index_eq]))

theorem arithmetic_conjugate (b : Module.Basis n ℝ V) (e : V ≃ₗ[ℝ] W)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    Arithmetic b Γ M ↔ Arithmetic (b.map e) (Γ.map (HGM.linearAutConj e).toMonoidHom)
      (transportedLattice e M) := by
  unfold Arithmetic
  exact and_congr (preserving_conjugate_iff e Γ M).symm
    (and_congr ((HGM.linearAutConj e).subgroupMap Γ).toEquiv.infinite_iff
      (by rw [conjugate_index_eq]))

theorem thin_basis_independent (b : Module.Basis n ℝ V) (c : Module.Basis m ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) : Thin b Γ M ↔ Thin c Γ M := by
  unfold Thin integralClosureGroup
  rw [HGM.Zariski.linearClosure_basis_independent b c]

theorem arithmetic_basis_independent (b : Module.Basis n ℝ V) (c : Module.Basis m ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    Arithmetic b Γ M ↔ Arithmetic c Γ M := by
  unfold Arithmetic integralClosureGroup
  rw [HGM.Zariski.linearClosure_basis_independent b c]

theorem thin_conjugate_basis (b : Module.Basis n ℝ V) (c : Module.Basis m ℝ W)
    (e : V ≃ₗ[ℝ] W) (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    Thin b Γ M ↔ Thin c (Γ.map (HGM.linearAutConj e).toMonoidHom)
      (transportedLattice e M) :=
  (thin_conjugate b e Γ M).trans (thin_basis_independent (b.map e) c _ _)

theorem arithmetic_conjugate_basis (b : Module.Basis n ℝ V) (c : Module.Basis m ℝ W)
    (e : V ≃ₗ[ℝ] W) (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    Arithmetic b Γ M ↔ Arithmetic c (Γ.map (HGM.linearAutConj e).toMonoidHom)
      (transportedLattice e M) :=
  (arithmetic_conjugate b e Γ M).trans (arithmetic_basis_independent (b.map e) c _ _)

/-- A real automorphism is rational for this lattice precisely when it
preserves its specified rational structure. -/
def RationalFor (e : V ≃ₗ[ℝ] V) (M : Submodule ℤ V) : Prop :=
  rationalSpan (transportedLattice e M) = rationalSpan M

theorem thin_rational_conjugate (b : Module.Basis n ℝ V) (e : V ≃ₗ[ℝ] V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) (hM : M.FG) (he : RationalFor e M)
    (hΓ : Γ ≤ latticeStabilizer M)
    (hconj : Γ.map (HGM.linearAutConj e).toMonoidHom ≤ latticeStabilizer M) :
    Thin b Γ M ↔ Thin b (Γ.map (HGM.linearAutConj e).toMonoidHom) M :=
  (thin_conjugate_basis b b e Γ M).trans
    (thin_lattice_iff b _ (transportedLattice e M) M (hM.map _) hM he
      ((preserving_conjugate_iff e Γ M).mpr hΓ) hconj)

theorem arithmetic_rational_conjugate (b : Module.Basis n ℝ V) (e : V ≃ₗ[ℝ] V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) (hM : M.FG) (he : RationalFor e M)
    (hΓ : Γ ≤ latticeStabilizer M)
    (hconj : Γ.map (HGM.linearAutConj e).toMonoidHom ≤ latticeStabilizer M) :
    Arithmetic b Γ M ↔ Arithmetic b (Γ.map (HGM.linearAutConj e).toMonoidHom) M :=
  (arithmetic_conjugate_basis b b e Γ M).trans
    (arithmetic_lattice_iff b _ (transportedLattice e M) M (hM.map _) hM he
      ((preserving_conjugate_iff e Γ M).mpr hΓ) hconj)

end HGM.Core.Lattices
