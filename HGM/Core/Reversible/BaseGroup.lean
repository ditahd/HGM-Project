import HGM.Core.FreeGroups.PingPong
import HGM.Core.Reversible.InvariantForm
import HGM.Core.Model.Companion

/-! # The scalar kernel in the linear group of a base

The kernel bound in `prop:base-group` follows from the projective action and
preservation of the nonzero invariant bilinear form. The amalgamated-product
presentation for even least antiperiod is a separate obligation.
-/

noncomputable section

namespace HGM.PingPong

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Automorphisms preserving a specified real bilinear form form a subgroup. -/
def bilinearIsometries (Ω : LinearMap.BilinForm ℝ V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {T | ∀ u v, Ω (T u) (T v) = Ω u v}
  one_mem' := by intro u v; rfl
  mul_mem' := by
    intro f g hf hg u v
    change Ω (f (g u)) (f (g v)) = Ω u v
    rw [hf, hg]
  inv_mem' := by
    intro f hf u v
    simpa only [LinearEquiv.apply_symm_apply] using (hf (f.symm u) (f.symm v)).symm

/-- The projective kernel of any subgroup preserving a nonzero real bilinear
form has at most two elements, represented by `I` and `-I`. -/
theorem projective_kernel_card_le_two (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω ≠ 0)
    (H : Subgroup (V ≃ₗ[ℝ] V)) (hH : H ≤ bilinearIsometries Ω) :
    Finite (projectiveAction.comp H.subtype).ker ∧
      Nat.card (projectiveAction.comp H.subtype).ker ≤ 2 := by
  classical
  let π := projectiveAction.comp H.subtype
  let z : V ≃ₗ[ℝ] V := LinearEquiv.neg ℝ
  have hchoices (x : π.ker) : x.1.1 = 1 ∨ x.1.1 = z := by
    have hp : projectiveAction x.1.1 = 1 := x.2
    obtain ⟨r, hr⟩ := scalar_of_projectiveAction_eq_one x.1.1 hp
    have hinv := hH x.1.2
    have hs : r = 1 ∨ r = -1 := RankOneSystem.scalar_isometry_eq_one_or_neg_one Ω hΩ r (by
      intro u v
      have hu := congrArg (fun F : V →ₗ[ℝ] V => F u) hr
      have hv := congrArg (fun F : V →ₗ[ℝ] V => F v) hr
      change x.1.1 u = r • u at hu
      change x.1.1 v = r • v at hv
      simpa only [hu, hv] using hinv u v)
    rcases hs with h | h
    · left
      ext v
      have hv := congrArg (fun F : V →ₗ[ℝ] V => F v) hr
      simpa [h] using hv
    · right
      ext v
      have hv := congrArg (fun F : V →ₗ[ℝ] V => F v) hr
      simpa [h, z] using hv
  let f : π.ker → Bool := fun x => decide (x.1.1 = 1)
  have hf : Function.Injective f := by
    intro x y hxy
    have heq : x.1.1 = y.1.1 := by
      by_cases hx : x.1.1 = 1
      · have hy : y.1.1 = 1 := by
          have hb : f y = true := by
            rw [← hxy]
            change decide (x.1.1 = 1) = true
            simp only [hx, decide_true]
          simpa only [f, decide_eq_true_eq] using hb
        exact hx.trans hy.symm
      · have hy : y.1.1 ≠ 1 := by
          have hb : f y = false := by
            rw [← hxy]
            change decide (x.1.1 = 1) = false
            simp only [hx, decide_false]
          simpa only [f, decide_eq_false_iff_not] using hb
        exact (hchoices x).resolve_left hx |>.trans ((hchoices y).resolve_left hy).symm
    exact Subtype.ext (Subtype.ext heq)
  letI : Finite π.ker := Finite.of_injective f hf
  refine ⟨inferInstance, ?_⟩
  simpa using Nat.card_le_card_of_injective f hf

/-- The invariant form controls the projective kernel of the group generated
by the two rank-one generators. -/
theorem rankOne_projective_kernel_card_le_two (S : RankOneSystem V)
    (hcyc : S.LaurentCyclic) (hΩ : S.invariantForm hcyc ≠ 0) :
    let H := Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B
    Finite (projectiveAction.comp H.subtype).ker ∧
      Nat.card (projectiveAction.comp H.subtype).ker ≤ 2 := by
  apply projective_kernel_card_le_two (S.invariantForm hcyc) hΩ
  apply sup_le
  · rw [Subgroup.zpowers_le]
    exact S.invariantForm_U hcyc
  · rw [Subgroup.zpowers_le]
    exact S.invariantForm_B hcyc

end HGM.PingPong

namespace HGM.Triple

/-- The kernel bound in `prop:base-group` holds for every actual model pair,
including positive bases, because its canonically constructed form is nonzero. -/
theorem model_projective_kernel_card_le_two (T : Triple) :
    let H := Subgroup.zpowers T.system.U ⊔ Subgroup.zpowers T.system.B
    Finite (PingPong.projectiveAction.comp H.subtype).ker ∧
      Nat.card (PingPong.projectiveAction.comp H.subtype).ker ≤ 2 := by
  obtain ⟨hcyc, _, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly T.model_charpoly_coprime
  apply PingPong.rankOne_projective_kernel_card_le_two T.system hcyc
  intro hΩ
  apply T.system.φ_ne_zero_of_A_ne_B hAB
  ext v
  have he := T.system.invariantForm_e_left hcyc v
  simpa only [hΩ, LinearMap.zero_apply] using he.symm

end HGM.Triple
