import HGM.Core.Lattices.Commensurable
import HGM.Core.Lattices.Closure
import HGM.Core.Reversible.DualSignedGroups

/-! # Thinness in the actual closure, independently of lattice and finite index -/

noncomputable section

namespace HGM.Core.Lattices

section Groups

variable {G : Type*} [Group G]

theorem finite_iff_of_commensurable {Γ Δ : Subgroup G} (h : Γ.Commensurable Δ) :
    Finite Γ ↔ Finite Δ := by
  have step (A B : Subgroup G) (hAB : A.relIndex B ≠ 0) (hA : Finite A) : Finite B := by
    letI := hA
    let f : A.subgroupOf B → A := fun x => ⟨x.val.val, x.property⟩
    haveI : Finite (A.subgroupOf B) := Finite.of_injective f (by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : A => (z : G)) hxy)
    haveI : (A.subgroupOf B).FiniteIndex := (Subgroup.finiteIndex_iff).mpr hAB
    exact (Subgroup.finite_iff_finite_and_finiteIndex (A.subgroupOf B)).mpr
      ⟨inferInstance, inferInstance⟩
  exact ⟨step Γ Δ h.1, step Δ Γ h.2⟩

theorem infinite_iff_of_commensurable {Γ Δ : Subgroup G} (h : Γ.Commensurable Δ) :
    Infinite Γ ↔ Infinite Δ := by
  rw [← not_finite_iff_infinite, ← not_finite_iff_infinite]
  exact not_congr (finite_iff_of_commensurable h)

end Groups

variable {V n : Type*} [AddCommGroup V] [Module ℝ V] [Fintype n] [DecidableEq n]

/-- Literal lattice points of the group's actual real polynomial closure. -/
def integralClosureGroup (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) : Subgroup (V ≃ₗ[ℝ] V) :=
  HGM.Zariski.linearClosure b Γ ⊓ latticeStabilizer M

/-- The manuscript's definition, including infinitude and preservation of
the chosen lattice as part of the domain of the assertion. -/
def Thin (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) : Prop :=
  Γ ≤ latticeStabilizer M ∧ Infinite Γ ∧ Γ.relIndex (integralClosureGroup b Γ M) = 0

def Arithmetic (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) : Prop :=
  Γ ≤ latticeStabilizer M ∧ Infinite Γ ∧ Γ.relIndex (integralClosureGroup b Γ M) ≠ 0

theorem preserving_le_integralClosureGroup (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) (hΓ : Γ ≤ latticeStabilizer M) :
    Γ ≤ integralClosureGroup b Γ M := le_inf (HGM.Zariski.le_linearClosure b Γ) hΓ

theorem thin_iff_not_arithmetic (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V)
    (hΓ : Γ ≤ latticeStabilizer M) (hI : Infinite Γ) :
    Thin b Γ M ↔ ¬ Arithmetic b Γ M := by
  simp only [Thin, Arithmetic, hΓ, hI, true_and, not_not]

theorem thin_lattice_iff (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    Thin b Γ M ↔ Thin b Γ N := by
  have hidx := HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
    (Γ := Γ) (restricted_stabilizers_commensurable M N hM hN hspan
      (HGM.Zariski.linearClosure b Γ))
  simpa only [Thin, hΓM, hΓN, true_and, integralClosureGroup] using
    and_congr Iff.rfl hidx

theorem arithmetic_lattice_iff (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    Arithmetic b Γ M ↔ Arithmetic b Γ N := by
  have hidx := HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
    (Γ := Γ) (restricted_stabilizers_commensurable M N hM hN hspan
      (HGM.Zariski.linearClosure b Γ))
  simpa only [Arithmetic, hΓM, hΓN, true_and, integralClosureGroup] using
    and_congr Iff.rfl (not_congr hidx)

theorem integralClosures_commensurable (b : Module.Basis n ℝ V)
    {Γ Δ : Subgroup (V ≃ₗ[ℝ] V)} (h : Γ.Commensurable Δ) (M : Submodule ℤ V) :
    (integralClosureGroup b Γ M).Commensurable (integralClosureGroup b Δ M) :=
  HGM.Core.LatticeIndex.commensurable_inf_right (linearClosures_commensurable b h)
    (latticeStabilizer M)

theorem thin_index_iff_of_commensurable (b : Module.Basis n ℝ V)
    {Γ Δ : Subgroup (V ≃ₗ[ℝ] V)} (h : Γ.Commensurable Δ) (M : Submodule ℤ V) :
    Γ.relIndex (integralClosureGroup b Γ M) = 0 ↔
      Δ.relIndex (integralClosureGroup b Δ M) = 0 :=
  (HGM.DualSignedGroups.relIndex_eq_zero_iff_of_commensurable_left h).trans
    (HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
      (integralClosures_commensurable b h M))

theorem thin_iff_of_commensurable (b : Module.Basis n ℝ V)
    {Γ Δ : Subgroup (V ≃ₗ[ℝ] V)} (h : Γ.Commensurable Δ) (M : Submodule ℤ V)
    (hΓ : Γ ≤ latticeStabilizer M) (hΔ : Δ ≤ latticeStabilizer M) :
    Thin b Γ M ↔ Thin b Δ M := by
  simpa only [Thin, hΓ, hΔ, true_and] using
    and_congr (infinite_iff_of_commensurable h) (thin_index_iff_of_commensurable b h M)

theorem arithmetic_iff_of_commensurable (b : Module.Basis n ℝ V)
    {Γ Δ : Subgroup (V ≃ₗ[ℝ] V)} (h : Γ.Commensurable Δ) (M : Submodule ℤ V)
    (hΓ : Γ ≤ latticeStabilizer M) (hΔ : Δ ≤ latticeStabilizer M) :
    Arithmetic b Γ M ↔ Arithmetic b Δ M := by
  simpa only [Arithmetic, hΓ, hΔ, true_and] using
    and_congr (infinite_iff_of_commensurable h)
      (not_congr (thin_index_iff_of_commensurable b h M))

theorem thin_finiteIndex_iff (b : Module.Basis n ℝ V)
    (Δ Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V)
    (hΔΓ : Δ ≤ Γ) (hindex : Δ.relIndex Γ ≠ 0) (hΓ : Γ ≤ latticeStabilizer M) :
    Thin b Δ M ↔ Thin b Γ M := by
  apply thin_iff_of_commensurable b
    (⟨hindex, by rw [Subgroup.relIndex_eq_one.mpr hΔΓ]; exact one_ne_zero⟩) M
  · exact hΔΓ.trans hΓ
  · exact hΓ

theorem arithmetic_finiteIndex_iff (b : Module.Basis n ℝ V)
    (Δ Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V)
    (hΔΓ : Δ ≤ Γ) (hindex : Δ.relIndex Γ ≠ 0) (hΓ : Γ ≤ latticeStabilizer M) :
    Arithmetic b Δ M ↔ Arithmetic b Γ M := by
  apply arithmetic_iff_of_commensurable b
    (⟨hindex, by rw [Subgroup.relIndex_eq_one.mpr hΔΓ]; exact one_ne_zero⟩) M
  · exact hΔΓ.trans hΓ
  · exact hΓ

end HGM.Core.Lattices
