import HGM.Core.Lattices.Thin

/-! # The three sign-related groups are thin or arithmetic together -/

noncomputable section

namespace HGM.Core.Lattices

variable {V n : Type*} [AddCommGroup V] [Module ℝ V] [Fintype n] [DecidableEq n]

theorem negAut_mem_latticeStabilizer (M : Submodule ℤ V) :
    (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ∈ latticeStabilizer M := by
  rw [mem_latticeStabilizer]
  intro x
  change -x ∈ M ↔ x ∈ M
  constructor
  · intro hx; simpa only [neg_neg] using M.neg_mem hx
  · exact M.neg_mem

theorem group_commensurable_adjoin_sign (Γ : Subgroup (V ≃ₗ[ℝ] V)) :
    Γ.Commensurable (Γ ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V)) := by
  have h := HGM.centralExtension_commensurable Γ (LinearEquiv.neg ℝ)
    HGM.Zariski.negAut_mul_self HGM.Zariski.negAut_central
  rw [HGM.centralExtension_eq_sup_zpowers] at h
  exact h

theorem thin_adjoin_sign_iff (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) (hΓ : Γ ≤ latticeStabilizer M) :
    Thin b Γ M ↔ Thin b
      (Γ ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V)) M :=
  thin_iff_of_commensurable b (group_commensurable_adjoin_sign Γ) M hΓ
    (sup_le hΓ (Subgroup.zpowers_le.mpr (negAut_mem_latticeStabilizer M)))

theorem arithmetic_adjoin_sign_iff (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) (hΓ : Γ ≤ latticeStabilizer M) :
    Arithmetic b Γ M ↔ Arithmetic b
      (Γ ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V)) M :=
  arithmetic_iff_of_commensurable b (group_commensurable_adjoin_sign Γ) M hΓ
    (sup_le hΓ (Subgroup.zpowers_le.mpr (negAut_mem_latticeStabilizer M)))

theorem pair_group_preserves (A B : V ≃ₗ[ℝ] V) (M : Submodule ℤ V)
    (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    Subgroup.closure {A,B} ≤ latticeStabilizer M := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact hA
  · rw [Set.mem_singleton_iff.mp hg]; exact hB

theorem pair_signed_commensurable (A B : V ≃ₗ[ℝ] V) :
    (Subgroup.closure {A,B}).Commensurable
      (Subgroup.closure {LinearEquiv.neg ℝ * A, LinearEquiv.neg ℝ * B}) :=
  HGM.DualSignedGroups.commensurable A B (LinearEquiv.neg ℝ)
    (by simpa only [pow_two] using (HGM.Zariski.negAut_mul_self (K := ℝ) (V := V)))
    (fun g => HGM.Zariski.negAut_central g)

theorem pair_thin_iff_signed (b : Module.Basis n ℝ V) (A B : V ≃ₗ[ℝ] V)
    (M : Submodule ℤ V) (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    Thin b (Subgroup.closure {A,B}) M ↔ Thin b
      (Subgroup.closure {LinearEquiv.neg ℝ * A, LinearEquiv.neg ℝ * B}) M :=
  thin_iff_of_commensurable b (pair_signed_commensurable A B) M
    (pair_group_preserves A B M hA hB)
    (pair_group_preserves _ _ M
      ((latticeStabilizer M).mul_mem (negAut_mem_latticeStabilizer M) hA)
      ((latticeStabilizer M).mul_mem (negAut_mem_latticeStabilizer M) hB))

theorem pair_arithmetic_iff_signed (b : Module.Basis n ℝ V) (A B : V ≃ₗ[ℝ] V)
    (M : Submodule ℤ V) (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    Arithmetic b (Subgroup.closure {A,B}) M ↔ Arithmetic b
      (Subgroup.closure {LinearEquiv.neg ℝ * A, LinearEquiv.neg ℝ * B}) M :=
  arithmetic_iff_of_commensurable b (pair_signed_commensurable A B) M
    (pair_group_preserves A B M hA hB)
    (pair_group_preserves _ _ M
      ((latticeStabilizer M).mul_mem (negAut_mem_latticeStabilizer M) hA)
      ((latticeStabilizer M).mul_mem (negAut_mem_latticeStabilizer M) hB))

theorem pair_adjoin_sign_eq (A B : V ≃ₗ[ℝ] V) :
    Subgroup.closure {A,B,LinearEquiv.neg ℝ} =
      Subgroup.closure {A,B} ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    · rw [Set.mem_singleton_iff.mp hg]
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  · apply sup_le
    · exact Subgroup.closure_mono (by intro g hg; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg ⊢; tauto)
    · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))

theorem pair_thin_iff_sign_adjoined (b : Module.Basis n ℝ V) (A B : V ≃ₗ[ℝ] V)
    (M : Submodule ℤ V) (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    Thin b (Subgroup.closure {A,B}) M ↔ Thin b (Subgroup.closure {A,B,LinearEquiv.neg ℝ}) M := by
  rw [pair_adjoin_sign_eq]
  exact thin_adjoin_sign_iff b _ M (pair_group_preserves A B M hA hB)

theorem pair_arithmetic_iff_sign_adjoined (b : Module.Basis n ℝ V) (A B : V ≃ₗ[ℝ] V)
    (M : Submodule ℤ V) (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    Arithmetic b (Subgroup.closure {A,B}) M ↔
      Arithmetic b (Subgroup.closure {A,B,LinearEquiv.neg ℝ}) M := by
  rw [pair_adjoin_sign_eq]
  exact arithmetic_adjoin_sign_iff b _ M (pair_group_preserves A B M hA hB)

end HGM.Core.Lattices
