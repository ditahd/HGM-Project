import HGM.Monoid.Triples.ThinFamilies
import HGM.Core.Zariski.HyperbolicParameter

/-! # Infinitude from positive triples

In odd dimension the product of the seed reflection and its conjugate by
`A` has a real eigenvalue of infinite order. This proves infinitude before
any integrality or thinness hypothesis is imposed.
-/

noncomputable section

open HGM.Core.ZariskiPlane
open LinearMap (BilinForm)

namespace HGM.Core.ZariskiPlane

theorem normTwoReflection_conjugate_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : BilinForm ℝ V) (g : V ≃ₗ[ℝ] V)
    (hg : HGM.OrthogonalGeneration.Isometry Q g) (u : V) (hu : Q u u = 2) :
    g * normTwoReflection Q u hu * g⁻¹ =
      normTwoReflection Q (g u) ((hg u u).trans hu) := by
  ext x
  change g (normTwoReflection Q u hu (g.symm x)) = _
  have hp : Q (g u) x = Q u (g.symm x) := by simpa using hg u (g.symm x)
  simp only [normTwoReflection_apply, map_sub, map_smul, g.apply_symm_apply, hp]

theorem normTwoReflection_mul_infinite_order {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : BilinForm ℝ V) (hQ : Q.IsSymm) (u v : V)
    (hu : Q u u = 2) (hv : Q v v = 2) (hpair : 2 < |Q u v|) :
    ¬ IsOfFinOrder (normTwoReflection Q u hu * normTwoReflection Q v hv) := by
  obtain ⟨r, hr, hgt⟩ := exists_real_parameter (Q u v) hpair
  let S := reflectionPlane Q hQ u v hu hv r hr.symm (real_parameter_ne_inverse r hgt)
  rw [reflection_pair_eq_scale Q hQ u v hu hv r hr.symm (real_parameter_ne_inverse r hgt)]
  intro hf
  apply real_parameter_square_infinite r hgt
  have hinj : Function.Injective S.scaleHom := S.scale_injective
  exact hinj.isOfFinOrder_iff.mp hf

end HGM.Core.ZariskiPlane

namespace HGM.Triple

private theorem subgroup_infinite_of_mem_infinite_order {G : Type*} [Group G]
    (Γ : Subgroup G) (g : G) (hg : g ∈ Γ) (hf : ¬ IsOfFinOrder g) : Infinite Γ := by
  apply not_finite_iff_infinite.mp
  intro hfin
  letI := hfin
  exact hf (Γ.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : Γ)))

/-- The trace inequality constructs an actual infinite-order element in the
original real canonical monodromy group. -/
theorem positive_odd_reflection_product_infinite_order (T : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 3 ≤ T.d) :
    ¬ IsOfFinOrder (T.system.U * (T.system.A * T.system.U * T.system.A⁻¹)) := by
  let Q := T.orthogonalForm
  have hs : Q.IsSymm :=
    T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd ho)
  have hee : Q T.e T.e = 2 := T.orthogonalForm_e_e ho
  have hae : Q (T.system.A T.e) (T.system.A T.e) = 2 :=
    (T.system.orthogonalForm_A T.modelLaurentCyclic T.e T.e).trans hee
  have hU : T.system.U = normTwoReflection Q T.e hee := by
    apply LinearEquiv.ext
    intro x
    change T.system.U x = x - Q T.e x • T.e
    rw [T.system.U_reflection T.modelLaurentCyclic (T.system_sign_odd ho)]
    change x - Q x T.e • T.e = x - Q T.e x • T.e
    rw [hs.eq x T.e]
  have hAU : T.system.A * T.system.U * T.system.A⁻¹ =
      normTwoReflection Q (T.system.A T.e) hae := by
    rw [hU]
    exact normTwoReflection_conjugate_real Q T.system.A
      (T.system.orthogonalForm_A T.modelLaurentCyclic) T.e hee
  have hp : 2 < |Q T.e (T.system.A T.e)| := by
    change 2 < |T.orthogonalForm T.e (T.system.A T.e)|
    rw [T.orthogonalForm_e_Ae ho]
    exact (T.positiveAdmissible_odd_trace_strict hT ho hd).trans_le (le_abs_self _)
  have hf := normTwoReflection_mul_infinite_order Q hs T.e (T.system.A T.e) hee hae hp
  rwa [← hU, ← hAU] at hf

theorem modelGeneratedGroup_infinite_of_positive_odd (T : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 3 ≤ T.d) :
    Infinite T.modelGeneratedGroup := by
  have hA : T.system.A ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
  have hB : T.system.B ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
  have hU : T.system.U ∈ T.modelGeneratedGroup := by
    have hu : T.system.U = T.system.A * T.system.B⁻¹ := by
      rw [HGM.PingPong.A_eq_U_mul_B, mul_inv_cancel_right]
    rw [hu]
    exact T.modelGeneratedGroup.mul_mem hA (T.modelGeneratedGroup.inv_mem hB)
  exact subgroup_infinite_of_mem_infinite_order T.modelGeneratedGroup _
    (T.modelGeneratedGroup.mul_mem hU
      (T.modelGeneratedGroup.mul_mem (T.modelGeneratedGroup.mul_mem hA hU)
        (T.modelGeneratedGroup.inv_mem hA)))
    (T.positive_odd_reflection_product_infinite_order hT ho hd)

/-- Infinitude of the actual real companion group, without integrality. -/
theorem companionRealGroup_infinite_of_positive_odd (T : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 3 ≤ T.d) :
    Infinite T.companionRealGroup := by
  letI := T.modelGeneratedGroup_infinite_of_positive_odd hT ho hd
  exact Infinite.of_injective T.companionRealGroupEquiv T.companionRealGroupEquiv.injective

theorem modelGeneratedGroup_infinite_of_positive (T : HGM.Triple)
    (hT : T.PositiveAdmissible) (hd : 2 ≤ T.d) : Infinite T.modelGeneratedGroup := by
  rcases Nat.even_or_odd T.d with he | ho
  · exact subgroup_infinite_of_mem_infinite_order T.modelGeneratedGroup T.system.A
      (Subgroup.subset_closure (by simp)) (T.key_even_structure hT he).infinite_A
  · exact T.modelGeneratedGroup_infinite_of_positive_odd hT ho
      (by obtain ⟨n, hn⟩ := ho; omega)

theorem companionRealGroup_infinite_of_positive (T : HGM.Triple)
    (hT : T.PositiveAdmissible) (hd : 2 ≤ T.d) : Infinite T.companionRealGroup := by
  letI := T.modelGeneratedGroup_infinite_of_positive hT hd
  exact Infinite.of_injective T.companionRealGroupEquiv T.companionRealGroupEquiv.injective

end HGM.Triple
