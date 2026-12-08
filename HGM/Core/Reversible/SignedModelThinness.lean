import HGM.Core.Reversible.DualThinness
import HGM.Core.Model.IntegerGL

/-! # Thinness of the literal signed sequence group

The signed group is the already defined `⟨X,-U⟩`, restricted to the actual
rational states.  Its arithmetic ambient uses its own complex polynomial
closure and the pointwise integer sequence lattice.  Adjoining `-I` compares
both the generated groups and these actual arithmetic ambients.
-/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace HGM.SignedModelThinness

variable {G : Type*} [Group G]

private theorem closure_div_pair (a b : G) :
    Subgroup.closure {a * b⁻¹, b} = Subgroup.closure {a, b} := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact (Subgroup.closure {a,b}).mul_mem (Subgroup.subset_closure (by simp))
        ((Subgroup.closure {a,b}).inv_mem (Subgroup.subset_closure (by simp)))
    · rw [Set.mem_singleton_iff.mp hg]
      exact Subgroup.subset_closure (by simp)
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with hga | hg
    · rw [hga]
      have h := (Subgroup.closure {a*b⁻¹,b}).mul_mem
        (Subgroup.subset_closure (by simp : a*b⁻¹ ∈ ({a*b⁻¹,b} : Set G)))
        (Subgroup.subset_closure (by simp : b ∈ ({a*b⁻¹,b} : Set G)))
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
    · rw [Set.mem_singleton_iff.mp hg]
      exact Subgroup.subset_closure (by simp)

theorem signed_pair_commensurable (a b z : G) (hz : z ^ 2 = 1)
    (hc : ∀ g, Commute z g) :
    (Subgroup.closure {z*b, z*(a*b⁻¹)}).Commensurable (Subgroup.closure {a,b}) := by
  have h := (DualSignedGroups.commensurable (a*b⁻¹) b z hz hc).symm
  rw [closure_div_pair] at h
  simpa only [Set.pair_comm] using h

end HGM.SignedModelThinness

namespace HGM.Triple

/-- Restriction of an element of the literal signed group to rational states. -/
def restrictSignedRational (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (g : T.signedGeneratedGroup) :
    T.rationalStates ≃ₗ[ℚ] T.rationalStates where
  toFun a := ⟨g.val a, T.signedGroup_preserves_rational P Q hP hQ g.val g.property a.property⟩
  invFun a := ⟨g.val.symm a, T.signedGroup_preserves_rational P Q hP hQ g.val⁻¹
    (T.signedGeneratedGroup.inv_mem g.property) a.property⟩
  left_inv a := Subtype.ext (g.val.symm_apply_apply a)
  right_inv a := Subtype.ext (g.val.apply_symm_apply a)
  map_add' a b := Subtype.ext (g.val.map_add a b)
  map_smul' r a := by
    apply Subtype.ext
    change g.val ((r : ℝ) • (a : T.ModelSpace)) = (r : ℝ) • g.val a
    exact g.val.map_smul (r : ℝ) a

def rationalSignedHom (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.signedGeneratedGroup →* (T.rationalStates ≃ₗ[ℚ] T.rationalStates) where
  toFun := T.restrictSignedRational P Q hP hQ
  map_one' := by ext a; rfl
  map_mul' g h := by ext a; rfl

@[simp] theorem rationalSignedHom_apply (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.signedGeneratedGroup) (a : T.rationalStates) :
    (T.rationalSignedHom P Q hP hQ g a : T.ModelSpace) = g.val a := rfl

theorem rationalSignedHom_X (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.rationalSignedHom P Q hP hQ ⟨T.system.X, T.system.X_mem_signedGroup⟩ =
      LinearEquiv.neg ℚ * T.rationalModelB P Q hP hQ := by
  apply LinearEquiv.ext
  intro a
  apply Subtype.ext
  change T.system.X (a : T.ModelSpace) = -T.system.B a
  rw [RankOneSystem.B_apply, neg_neg]

theorem rationalSignedHom_reflection (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.rationalSignedHom P Q hP hQ
        ⟨T.system.signedReflection, T.system.signedReflection_mem_signedGroup⟩ =
      LinearEquiv.neg ℚ *
        (T.rationalModelA P Q hP hQ * (T.rationalModelB P Q hP hQ)⁻¹) := by
  apply LinearEquiv.ext
  intro a
  apply Subtype.ext
  change -(T.system.U (a : T.ModelSpace)) = -(T.system.A (T.system.B.symm a))
  have hu : T.system.U = T.system.A * T.system.B⁻¹ := by
    rw [PingPong.A_eq_U_mul_B, mul_inv_cancel_right]
  exact congrArg (fun f : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace => -(f a)) hu

theorem rationalSignedHom_range_eq_closure (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalSignedHom P Q hP hQ).range =
      Subgroup.closure
        {LinearEquiv.neg ℚ * T.rationalModelB P Q hP hQ,
         LinearEquiv.neg ℚ *
          (T.rationalModelA P Q hP hQ * (T.rationalModelB P Q hP hQ)⁻¹)} := by
  let ρ := T.rationalSignedHom P Q hP hQ
  have htop : Subgroup.closure (T.signedGeneratedGroup.subtype ⁻¹'
      ({T.system.X, T.system.signedReflection} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace))) = ⊤ :=
    Subgroup.closure_preimage_eq_top _
  have himage : ρ '' (T.signedGeneratedGroup.subtype ⁻¹'
      ({T.system.X, T.system.signedReflection} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace))) =
      {LinearEquiv.neg ℚ * T.rationalModelB P Q hP hQ,
       LinearEquiv.neg ℚ *
        (T.rationalModelA P Q hP hQ * (T.rationalModelB P Q hP hQ)⁻¹)} := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      rcases Set.mem_insert_iff.mp hg with hX | hR
      · have hgX : g = ⟨T.system.X, T.system.X_mem_signedGroup⟩ := Subtype.ext hX
        rw [hgX]
        exact Set.mem_insert_iff.mpr (Or.inl (T.rationalSignedHom_X P Q hP hQ))
      · have hgR : g = ⟨T.system.signedReflection, T.system.signedReflection_mem_signedGroup⟩ :=
          Subtype.ext (Set.mem_singleton_iff.mp hR)
        rw [hgR]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (T.rationalSignedHom_reflection P Q hP hQ))
    · intro hf
      rcases Set.mem_insert_iff.mp hf with hX | hR
      · exact ⟨⟨T.system.X, T.system.X_mem_signedGroup⟩, by simp,
          (T.rationalSignedHom_X P Q hP hQ).trans hX.symm⟩
      · exact ⟨⟨T.system.signedReflection, T.system.signedReflection_mem_signedGroup⟩, by simp,
          (T.rationalSignedHom_reflection P Q hP hQ).trans (Set.mem_singleton_iff.mp hR).symm⟩
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure, himage]

theorem rationalSignedGroup_commensurable_model (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalSignedHom P Q hP hQ).range.Commensurable
      (T.rationalModelHom P Q hP hQ).range := by
  rw [T.rationalSignedHom_range_eq_closure, T.rationalModelHom_range_eq_closure]
  exact SignedModelThinness.signed_pair_commensurable _ _ (LinearEquiv.neg ℚ)
    (by apply LinearEquiv.ext; intro a; exact neg_neg a)
    (by intro g; apply LinearEquiv.ext; intro a; exact (map_neg g a).symm)

/-- The closure is taken from the literal signed real group, after actual
complex scalar extension. -/
def complexSignedGroup (T : Triple) :
    Subgroup (T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace) :=
  T.signedGeneratedGroup.map T.complexExtensionHom

theorem complexExtensionHom_neg (T : Triple) :
    T.complexExtensionHom (LinearEquiv.neg ℝ) = LinearEquiv.neg ℂ := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    change z ⊗ₜ[ℝ] (-x) = -(z ⊗ₜ[ℝ] x)
    exact TensorProduct.tmul_neg _ _
  | add x y hx hy => simp only [map_add, hx, hy]

theorem modelGeneratedGroup_complex_map (T : Triple) :
    T.modelGeneratedGroup.map T.complexExtensionHom = T.complexGeneratedGroup := by
  rw [modelGeneratedGroup, MonoidHom.map_closure, Set.image_pair]
  rfl

/-- The literal complex signed and original groups have the same scalar extension. -/
theorem complexSignedGroup_adjoin_scalar (T : Triple) :
    T.complexSignedGroup ⊔ Subgroup.zpowers (LinearEquiv.neg ℂ) =
      T.complexGeneratedGroup ⊔ Subgroup.zpowers (LinearEquiv.neg ℂ) := by
  have hr : T.signedGeneratedGroup ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ) =
      T.modelGeneratedGroup ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ) :=
    T.system.signedGroup_adjoin_scalar
  have h := congrArg (fun H : Subgroup (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) =>
    H.map T.complexExtensionHom) hr
  simpa only [Subgroup.map_sup, MonoidHom.map_zpowers, T.complexExtensionHom_neg,
    T.modelGeneratedGroup_complex_map, complexSignedGroup] using h

theorem realExtension_signed (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (g : T.signedGeneratedGroup) :
    T.realExtension P Q hP hQ (T.rationalSignedHom P Q hP hQ g) = g.val := by
  apply LinearEquiv.toLinearMap_injective
  apply T.realMap_ext_rational P Q hP hQ
  intro a
  exact T.realExtension_apply_rational P Q hP hQ _ a

theorem rationalSignedHom_injective (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Function.Injective (T.rationalSignedHom P Q hP hQ) := by
  intro g h hgh
  apply Subtype.ext
  have he := congrArg (T.realExtension P Q hP hQ) hgh
  simpa only [T.realExtension_signed] using he

theorem signedGeneratedGroup_preserves_omega (T : Triple)
    (g : T.signedGeneratedGroup) (a b : T.ModelSpace) :
    T.omegaForm (g.val a) (g.val b) = T.omegaForm a b := by
  have hp (f : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
      (hf : f ∈ T.signedGeneratedGroup) :
      ∀ x y, T.omegaForm (f x) (f y) = T.omegaForm x y := by
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · intro x y
        simpa only [RankOneSystem.B_apply, map_neg, LinearMap.neg_apply, neg_neg] using
          T.omegaForm_B x y
      · rw [Set.mem_singleton_iff.mp hf]
        intro x y
        simpa only [RankOneSystem.signedReflection_apply, map_neg, LinearMap.neg_apply, neg_neg] using
          T.omegaForm_U x y
    | one => intro x y; rfl
    | mul f h hf hh ihf ihh =>
      intro x y
      change T.omegaForm (f (h x)) (f (h y)) = _
      rw [ihf, ihh]
    | inv f hf ih =>
      intro x y
      simpa using (ih (f.symm x) (f.symm y)).symm
  exact hp g.val g.property a b

/-- The signed action on the full integral form group.  Its underlying
rational automorphism is definitionally `rationalSignedHom`. -/
def signedIntegralHom (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.signedGeneratedGroup →*
      integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates :=
  (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).codRestrict _ (by
      intro g
      refine ⟨?_, ?_⟩
      · intro a b
        apply Rat.cast_injective (α := ℝ)
        rw [T.integralOmegaForm_cast, T.integralOmegaForm_cast]
        exact T.signedGeneratedGroup_preserves_omega g a b
      · intro a
        constructor
        · intro ha
          have hi := T.signedGroup_preserves_integral P Q hP hQ g.val⁻¹
            (T.signedGeneratedGroup.inv_mem g.property) ha
          change T.IntegralSequence (g.val.symm (g.val (a : T.ModelSpace))) at hi
          simpa using hi
        · exact T.signedGroup_preserves_integral P Q hP hQ g.val g.property)

@[simp] theorem signedIntegralHom_apply (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.signedGeneratedGroup) (a : T.rationalStates) :
    (((T.signedIntegralHom P Q hP hQ g).val a) : T.ModelSpace) = g.val a := rfl

def signedClosureIntegralGroup (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Subgroup (T.rationalStates ≃ₗ[ℚ] T.rationalStates) :=
  (Zariski.linearClosure T.modelComplexBasis T.complexSignedGroup).comap
    (T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)) ⊓
    HGM.Core.Lattice.latticeStabilizer T.integralStates

/-- Thinness of the literal signed group in its own actual complex closure. -/
def SignedModelThin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : Prop :=
  (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range.relIndex
      (T.signedClosureIntegralGroup P Q hP hQ) = 0

theorem rationalSignedGroup_le_signedClosureIntegralGroup (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range ≤
      T.signedClosureIntegralGroup P Q hP hQ := by
  rintro _ ⟨g, rfl⟩
  constructor
  · change T.complexEquiv (T.realExtension (P.map (Int.castRingHom ℚ))
      (Q.map (Int.castRingHom ℚ)) ((intPolynomial_map_rat_real P).trans hP)
      ((intPolynomial_map_rat_real Q).trans hQ)
      (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) g)) ∈
        Zariski.linearClosure T.modelComplexBasis T.complexSignedGroup
    rw [T.realExtension_signed]
    apply Zariski.le_linearClosure
    exact ⟨g.val, g.property, rfl⟩
  · change T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) g ∈
        HGM.Core.Lattice.latticeStabilizer T.integralStates
    rw [HGM.Core.Lattice.mem_latticeStabilizer]
    exact (T.signedIntegralHom P Q hP hQ g).property.2

/-- Both the generated groups and their own arithmetic closure groups are
compared through the proved common scalar extension. -/
theorem signedModelThin_iff_modelThin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.SignedModelThin P Q hP hQ ↔ T.ModelThin P Q hP hQ := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  let hPq := (intPolynomial_map_rat_real P).trans hP
  let hQq := (intPolynomial_map_rat_real Q).trans hQ
  let ρ := T.rationalComplexHom Pq Qq hPq hQq
  let L := HGM.Core.Lattice.latticeStabilizer T.integralStates
  have hambient := Zariski.integral_ambient_commensurable_of_sup_zpowers_eq
    T.modelComplexBasis T.complexSignedGroup T.complexGeneratedGroup
    (LinearEquiv.neg ℂ) Zariski.negAut_mul_self Zariski.negAut_central
    T.complexSignedGroup_adjoin_scalar ρ L
  have hgroups := T.rationalSignedGroup_commensurable_model Pq Qq hPq hQq
  unfold SignedModelThin signedClosureIntegralGroup
  rw [T.modelThin_iff_relativeIndex, T.modelClosureIntegralGroup_eq_closure_lattice]
  exact (HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable hambient).trans
    (DualSignedGroups.relIndex_eq_zero_iff_of_commensurable_left hgroups)

/-- The exact introductory thinness equivalence: the literal signed group
`⟨X,-U⟩` is thin iff the original standard companion group `⟨A,B⟩` is thin. -/
theorem signedModelThin_iff_companionThin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.SignedModelThin P Q hP hQ ↔ CompanionCoordinates.Thin T P Q hP hQ :=
  (T.signedModelThin_iff_modelThin P Q hP hQ).trans
    (CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).symm

theorem signedModelThin_iff_integerGL_index (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.SignedModelThin P Q hP hQ ↔ (T.integerClosureModelHom P Q hP hQ).range.index = 0 :=
  (T.signedModelThin_iff_modelThin P Q hP hQ).trans
    (T.modelThin_iff_integerGL_index P Q hP hQ)

/-- Infinite index of the signed action in the full integral form group
implies original thinness when the original complex closure is full. -/
theorem modelThin_of_signed_integral_index_eq_zero (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdensity : Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      OrthogonalGeneration.orthogonalGroup T.complexOmega)
    (hindex : (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range.relIndex
        (integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates) = 0) :
    T.ModelThin P Q hP hQ := by
  rw [T.modelThin_iff_relativeIndex,
    T.modelClosureIntegralGroup_eq_integralFormGroup P Q hP hQ (hdensity.trans (by rfl))]
  exact (DualSignedGroups.relIndex_eq_zero_iff_of_commensurable_left
    (T.rationalSignedGroup_commensurable_model _ _ _ _)).mp hindex

end HGM.Triple
