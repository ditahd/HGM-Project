import HGM.Extras.PuncturedSphere.GenerationFreeBasis
import HGM.Extras.PuncturedSphere.GenerationOrbifoldPresentation
import HGM.Extras.PuncturedSphere.GenerationOrbifoldModel

/-!
# The actual marked-meridian square quotient

The relation is imposed on the class of the actual positive loop around
one in the actual regular locus. The one/infinity free basis identifies
this quotient with the marked `C₂ * ℤ` presentation. The geometric local
chart `w ↦ 1+w²` supplies its order-two cone-point interpretation separately.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

def coneRelations : Set PiOne := {localOneClass ^ 2}
def coneNormal : Subgroup PiOne := Subgroup.normalClosure coneRelations
instance : coneNormal.Normal := by unfold coneNormal; infer_instance
abbrev ConeMeridianQuotient := PiOne ⧸ coneNormal

/-- The regular-locus/meridian-relation definition of the fundamental
group of the marked sphere with punctures zero and infinity and a cone
point of order two at one. Its actual local uniformizer is constructed
in `OrbifoldModel`, whose regular locus is explicitly identified with
`Space`. The boundary of its uniformizing disc maps to the precise
squared meridian imposed here. -/
abbrev MarkedConeOrbifoldFundamentalGroup := ConeMeridianQuotient

def coneMeridian : ConeMeridianQuotient := QuotientGroup.mk' coneNormal localOneClass
def coneInfinity : ConeMeridianQuotient := QuotientGroup.mk' coneNormal positiveInfinityClass

theorem oneInfinityBasis_map_relations :
    (Subgroup.normalClosure OrbifoldPresentation.relators).map oneInfinityBasis.toMonoidHom =
      coneNormal := by
  unfold coneNormal
  rw [Subgroup.map_normalClosure _ _ oneInfinityBasis.surjective]
  congr 1
  simp [OrbifoldPresentation.relators, coneRelations]

/-- The identification is induced by the actual marked one/infinity basis. -/
def presentationToCone : OrbifoldPresentation.Presented ≃* ConeMeridianQuotient :=
  QuotientGroup.congr (Subgroup.normalClosure OrbifoldPresentation.relators) coneNormal
    oneInfinityBasis oneInfinityBasis_map_relations

@[simp] theorem presentationToCone_zero :
    presentationToCone (PresentedGroup.of 0) = coneMeridian := by
  exact congrArg (QuotientGroup.mk' coneNormal) oneInfinityBasis_zero

@[simp] theorem presentationToCone_one :
    presentationToCone (PresentedGroup.of 1) = coneInfinity := by
  exact congrArg (QuotientGroup.mk' coneNormal) oneInfinityBasis_one

/-- The actual meridian-square quotient is the genuine marked free product. -/
def coneQuotientEquiv : ConeMeridianQuotient ≃* OrbifoldPresentation.Product :=
  presentationToCone.symm.trans OrbifoldPresentation.presentationEquiv

@[simp] theorem coneQuotientEquiv_meridian :
    coneQuotientEquiv coneMeridian = OrbifoldPresentation.coneGenerator := by
  change OrbifoldPresentation.presentationEquiv (presentationToCone.symm coneMeridian) = _
  rw [← presentationToCone_zero, presentationToCone.symm_apply_apply]
  exact OrbifoldPresentation.presentationEquiv_cone

@[simp] theorem coneQuotientEquiv_infinity :
    coneQuotientEquiv coneInfinity = OrbifoldPresentation.punctureGenerator := by
  change OrbifoldPresentation.presentationEquiv (presentationToCone.symm coneInfinity) = _
  rw [← presentationToCone_one, presentationToCone.symm_apply_apply]
  exact OrbifoldPresentation.presentationEquiv_puncture

theorem coneMeridian_sq : coneMeridian ^ 2 = 1 := by
  unfold coneMeridian
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp [coneRelations]))

theorem coneMeridian_ne_one : coneMeridian ≠ 1 := by
  intro h
  have hp : OrbifoldPresentation.coneGenerator = 1 := by
    rw [← coneQuotientEquiv_meridian, h, map_one]
  have hz : ((@Multiplicative.ofAdd (ZMod 2)) (1 : ZMod 2) : OrbifoldPresentation.Factors false) = 1 :=
    (@Monoid.CoprodI.of_injective Bool OrbifoldPresentation.Factors _ false)
      (by simpa only [map_one] using hp)
  exact (by decide :
    ((@Multiplicative.ofAdd (ZMod 2)) (1 : ZMod 2) : OrbifoldPresentation.Factors false) ≠ 1) hz

theorem coneMeridian_order : orderOf coneMeridian = 2 :=
  orderOf_eq_prime coneMeridian_sq coneMeridian_ne_one

theorem uniformizer_meridian_class :
    HGM.Extras.PuncturedSphere.loopClass OrbifoldChart.sourceImageMeridian = localOneClass ^ 2 := by
  change HGM.Extras.PuncturedSphere.loopClass OrbifoldChart.sourceImageMeridian =
    (HGM.Extras.PuncturedSphere.loopClass localOne) ^ 2
  rw [OrbifoldChart.sourceImageMeridian_eq_square, HGM.Extras.PuncturedSphere.loopClass_trans, pow_two]

/-- The relation defining the marked orbifold is exactly the image of
the explicit positive boundary loop of the actual uniformizing disc. -/
theorem uniformizer_meridian_killed :
    QuotientGroup.mk' coneNormal
      (HGM.Extras.PuncturedSphere.loopClass OrbifoldChart.sourceImageMeridian) = 1 := by
  rw [uniformizer_meridian_class, map_pow]
  exact coneMeridian_sq

variable {G : Type*} [Group G]

theorem coneNormal_le_ker (ρ : PiOne →* G) (hρ : (ρ localOneClass) ^ 2 = 1) :
    coneNormal ≤ ρ.ker := by
  change Subgroup.normalClosure coneRelations ≤ ρ.ker
  apply Subgroup.normalClosure_le_normal
  intro g hg
  have heq : g = localOneClass ^ 2 := hg
  subst g
  change ρ (localOneClass ^ 2) = 1
  simpa only [map_pow] using hρ

/-- Any actual monodromy representation whose marked local monodromy at
one squares to the identity descends to this actual geometric quotient. -/
def coneFactor (ρ : PiOne →* G) (hρ : (ρ localOneClass) ^ 2 = 1) :
    ConeMeridianQuotient →* G :=
  QuotientGroup.lift coneNormal ρ (coneNormal_le_ker ρ hρ)

theorem coneFactor_comp (ρ : PiOne →* G) (hρ : (ρ localOneClass) ^ 2 = 1) :
    (coneFactor ρ hρ).comp (QuotientGroup.mk' coneNormal) = ρ :=
  QuotientGroup.lift_comp_mk' coneNormal ρ (coneNormal_le_ker ρ hρ)

@[simp] theorem coneFactor_meridian (ρ : PiOne →* G) (hρ : (ρ localOneClass) ^ 2 = 1) :
    coneFactor ρ hρ coneMeridian = ρ localOneClass := rfl
@[simp] theorem coneFactor_infinity (ρ : PiOne →* G) (hρ : (ρ localOneClass) ^ 2 = 1) :
    coneFactor ρ hρ coneInfinity = ρ positiveInfinityClass := rfl

end HGM.Extras.PuncturedSphere.Generation
