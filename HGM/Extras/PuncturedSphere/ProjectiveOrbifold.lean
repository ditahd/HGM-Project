import HGM.Extras.PuncturedSphere.ProjectiveFundamentalGroup
import HGM.Extras.PuncturedSphere.ProjectiveConeModel
import HGM.Extras.PuncturedSphere.GenerationOrbifold

/-!
# The marked cone-point group of the native projective sphere

The regular locus is the actual native projective line with its three
specified lines deleted.  Its actual positive local-one meridian is
squared by the boundary of the genuine quadratic uniformizing disc.
The regular-locus/meridian-relation group is transported through the
proved pointed chart, giving its marked `C₂ * ℤ` identification.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Projective

def coneRelations : Set PiOne := {localOneClass ^ 2}
def coneNormal : Subgroup PiOne := Subgroup.normalClosure coneRelations
instance : coneNormal.Normal := by unfold coneNormal; infer_instance
abbrev MarkedConeOrbifoldFundamentalGroup := PiOne ⧸ coneNormal

def coneMeridian : MarkedConeOrbifoldFundamentalGroup := QuotientGroup.mk' coneNormal localOneClass
def coneInfinity : MarkedConeOrbifoldFundamentalGroup := QuotientGroup.mk' coneNormal positiveInfinityClass

theorem fundamentalGroupEquiv_map_coneNormal :
    Generation.coneNormal.map fundamentalGroupEquiv.toMonoidHom = coneNormal := by
  unfold Generation.coneNormal coneNormal
  have h := Subgroup.map_normalClosure Generation.coneRelations
    fundamentalGroupEquiv.toMonoidHom fundamentalGroupEquiv.surjective
  calc
    _ = Subgroup.normalClosure
        (fundamentalGroupEquiv.toMonoidHom '' Generation.coneRelations) := h
    _ = _ := by
      congr 1
      simp [Generation.coneRelations, coneRelations]

def coneChartGroupEquiv :
    Generation.MarkedConeOrbifoldFundamentalGroup ≃* MarkedConeOrbifoldFundamentalGroup :=
  QuotientGroup.congr Generation.coneNormal coneNormal fundamentalGroupEquiv
    fundamentalGroupEquiv_map_coneNormal

@[simp] theorem coneChartGroupEquiv_meridian :
    coneChartGroupEquiv Generation.coneMeridian = coneMeridian :=
  congrArg (QuotientGroup.mk' coneNormal) fundamentalGroupEquiv_one
@[simp] theorem coneChartGroupEquiv_infinity :
    coneChartGroupEquiv Generation.coneInfinity = coneInfinity :=
  congrArg (QuotientGroup.mk' coneNormal) fundamentalGroupEquiv_infinity

/-- The native projective marked cone-point group is the genuine free
product, preserving both its order-two meridian and its infinity meridian. -/
def coneQuotientEquiv :
    MarkedConeOrbifoldFundamentalGroup ≃* Generation.OrbifoldPresentation.Product :=
  coneChartGroupEquiv.symm.trans Generation.coneQuotientEquiv

@[simp] theorem coneQuotientEquiv_meridian :
    coneQuotientEquiv coneMeridian = Generation.OrbifoldPresentation.coneGenerator := by
  change Generation.coneQuotientEquiv (coneChartGroupEquiv.symm coneMeridian) = _
  rw [← coneChartGroupEquiv_meridian, coneChartGroupEquiv.symm_apply_apply]
  exact Generation.coneQuotientEquiv_meridian
@[simp] theorem coneQuotientEquiv_infinity :
    coneQuotientEquiv coneInfinity = Generation.OrbifoldPresentation.punctureGenerator := by
  change Generation.coneQuotientEquiv (coneChartGroupEquiv.symm coneInfinity) = _
  rw [← coneChartGroupEquiv_infinity, coneChartGroupEquiv.symm_apply_apply]
  exact Generation.coneQuotientEquiv_infinity

theorem coneMeridian_sq : coneMeridian ^ 2 = 1 := by
  have h := congrArg coneChartGroupEquiv Generation.coneMeridian_sq
  simpa only [map_pow, map_one, coneChartGroupEquiv_meridian] using h

/-- This is the actual image of the uniformizing-disc boundary in the
native projective regular locus, with the fixed projective basepoint. -/
def uniformizerMeridian : Path basepoint basepoint :=
  Generation.OrbifoldChart.sourceImageMeridian.map affineHomeomorph.continuous

theorem uniformizerMeridian_apply (t : unitInterval) :
    uniformizerMeridian t = ConeModel.regularHomeomorph
      ⟨ConeModel.uniformizer
        ⟨(Generation.OrbifoldChart.sourceMeridian t).1,
          (Generation.OrbifoldChart.sourceMeridian t).2.1⟩,
        ConeModel.regular_uniformizer (Generation.OrbifoldChart.sourceMeridian t)⟩ := rfl

theorem uniformizerMeridian_eq_square : uniformizerMeridian = localOne.trans localOne := by
  unfold uniformizerMeridian
  rw [Generation.OrbifoldChart.sourceImageMeridian_eq_square, Path.map_trans]
  rfl

theorem uniformizerMeridian_class : loopClass uniformizerMeridian = localOneClass ^ 2 := by
  rw [uniformizerMeridian_eq_square, pow_two]
  rfl

theorem uniformizerMeridian_killed :
    QuotientGroup.mk' coneNormal (loopClass uniformizerMeridian) = 1 := by
  rw [uniformizerMeridian_class, map_pow]
  exact coneMeridian_sq

end HGM.Extras.PuncturedSphere.Projective
