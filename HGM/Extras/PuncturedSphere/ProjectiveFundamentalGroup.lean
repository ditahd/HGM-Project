import HGM.Extras.PuncturedSphere.Projective
import HGM.Extras.PuncturedSphere.Words

/-! # Pointed fundamental-group transport through the actual projective chart -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Projective

abbrev PiOne := FundamentalGroup Space basepoint

def loopClass (γ : Path basepoint basepoint) : PiOne :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)

def toProjectiveGroup : HGM.Extras.PuncturedSphere.PiOne →* PiOne :=
  FundamentalGroup.map ⟨affineHomeomorph, affineHomeomorph.continuous⟩
    HGM.Extras.PuncturedSphere.basepoint

def toAffineGroup : PiOne →* HGM.Extras.PuncturedSphere.PiOne :=
  FundamentalGroup.mapOfEq ⟨affineHomeomorph.symm, affineHomeomorph.symm.continuous⟩
    affineHomeomorph_symm_basepoint

def recoverLoop (γ : Path basepoint basepoint) :
    Path HGM.Extras.PuncturedSphere.basepoint HGM.Extras.PuncturedSphere.basepoint :=
  (γ.map affineHomeomorph.symm.continuous).cast
    affineHomeomorph_symm_basepoint.symm affineHomeomorph_symm_basepoint.symm

theorem toProjectiveGroup_loop
    (γ : Path HGM.Extras.PuncturedSphere.basepoint HGM.Extras.PuncturedSphere.basepoint) :
    toProjectiveGroup (HGM.Extras.PuncturedSphere.loopClass γ) =
      loopClass (γ.map affineHomeomorph.continuous) := rfl

theorem toAffineGroup_loop (γ : Path basepoint basepoint) :
    toAffineGroup (loopClass γ) = HGM.Extras.PuncturedSphere.loopClass (recoverLoop γ) :=
  FundamentalGroup.mapOfEq_apply _ _ _

theorem toAffine_toProjective (g : HGM.Extras.PuncturedSphere.PiOne) :
    toAffineGroup (toProjectiveGroup g) = g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  change toAffineGroup (toProjectiveGroup (HGM.Extras.PuncturedSphere.loopClass γ)) =
    HGM.Extras.PuncturedSphere.loopClass γ
  rw [toProjectiveGroup_loop, toAffineGroup_loop]
  apply congrArg HGM.Extras.PuncturedSphere.loopClass
  apply Path.ext
  funext t
  exact affineHomeomorph.symm_apply_apply (γ t)

theorem toProjective_toAffine (g : PiOne) : toProjectiveGroup (toAffineGroup g) = g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  change toProjectiveGroup (toAffineGroup (loopClass γ)) = loopClass γ
  rw [toAffineGroup_loop, toProjectiveGroup_loop]
  apply congrArg loopClass
  apply Path.ext
  funext t
  exact affineHomeomorph.apply_symm_apply (γ t)

/-- The isomorphism is induced by the proved pointed homeomorphism, with
its inverse checked on actual continuous based loops. -/
def fundamentalGroupEquiv : HGM.Extras.PuncturedSphere.PiOne ≃* PiOne where
  toFun := toProjectiveGroup
  invFun := toAffineGroup
  left_inv := toAffine_toProjective
  right_inv := toProjective_toAffine
  map_mul' := toProjectiveGroup.map_mul

theorem fundamentalGroupEquiv_loop
    (γ : Path HGM.Extras.PuncturedSphere.basepoint HGM.Extras.PuncturedSphere.basepoint) :
    fundamentalGroupEquiv (HGM.Extras.PuncturedSphere.loopClass γ) =
      loopClass (γ.map affineHomeomorph.continuous) := toProjectiveGroup_loop γ

def localZeroClass : PiOne := loopClass localZero
def localOneClass : PiOne := loopClass localOne
def positiveInfinityClass : PiOne := loopClass positiveInfinity

@[simp] theorem fundamentalGroupEquiv_zero :
    fundamentalGroupEquiv HGM.Extras.PuncturedSphere.localZeroClass = localZeroClass :=
  toProjectiveGroup_loop _
@[simp] theorem fundamentalGroupEquiv_one :
    fundamentalGroupEquiv HGM.Extras.PuncturedSphere.localOneClass = localOneClass :=
  toProjectiveGroup_loop _
@[simp] theorem fundamentalGroupEquiv_infinity :
    fundamentalGroupEquiv HGM.Extras.PuncturedSphere.positiveInfinityClass = positiveInfinityClass :=
  toProjectiveGroup_loop _

@[simp] theorem fundamentalGroupEquiv_symm_zero :
    fundamentalGroupEquiv.symm localZeroClass = HGM.Extras.PuncturedSphere.localZeroClass := by
  rw [← fundamentalGroupEquiv_zero, fundamentalGroupEquiv.symm_apply_apply]
@[simp] theorem fundamentalGroupEquiv_symm_one :
    fundamentalGroupEquiv.symm localOneClass = HGM.Extras.PuncturedSphere.localOneClass := by
  rw [← fundamentalGroupEquiv_one, fundamentalGroupEquiv.symm_apply_apply]
@[simp] theorem fundamentalGroupEquiv_symm_infinity :
    fundamentalGroupEquiv.symm positiveInfinityClass = HGM.Extras.PuncturedSphere.positiveInfinityClass := by
  rw [← fundamentalGroupEquiv_infinity, fundamentalGroupEquiv.symm_apply_apply]

end HGM.Extras.PuncturedSphere.Projective
