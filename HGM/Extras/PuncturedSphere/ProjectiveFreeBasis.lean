import HGM.Extras.PuncturedSphere.ProjectiveFundamentalGroup
import HGM.Extras.PuncturedSphere.GenerationFreeBasis

/-! # Actual free bases of the three-punctured native projective line -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Projective

def wordMap : FreeGroup (Fin 2) →* PiOne :=
  fundamentalGroupEquiv.toMonoidHom.comp HGM.Extras.PuncturedSphere.wordMap

@[simp] theorem wordMap_zero : wordMap (FreeGroup.of 0) = localZeroClass := by
  simp [wordMap]
@[simp] theorem wordMap_one : wordMap (FreeGroup.of 1) = localOneClass := by
  simp [wordMap]

/-- The free basis of the actual native projective-line deletion is
transported by the actual pointed affine-chart homeomorphism. -/
def finiteLocalBasis : FreeGroup (Fin 2) ≃* PiOne :=
  Generation.finiteLocalBasis.trans fundamentalGroupEquiv

@[simp] theorem finiteLocalBasis_apply (w : FreeGroup (Fin 2)) :
    finiteLocalBasis w = wordMap w := rfl
@[simp] theorem finiteLocalBasis_zero : finiteLocalBasis (FreeGroup.of 0) = localZeroClass :=
  wordMap_zero
@[simp] theorem finiteLocalBasis_one : finiteLocalBasis (FreeGroup.of 1) = localOneClass :=
  wordMap_one

theorem wordMap_injective : Function.Injective wordMap := finiteLocalBasis.injective
theorem wordMap_surjective : Function.Surjective wordMap := finiteLocalBasis.surjective

/-- This is the manuscript's marked zero/infinity basis in the native
projective line, with the actual positive infinity meridian. -/
def zeroInfinityBasis : FreeGroup (Fin 2) ≃* PiOne :=
  Generation.zeroInfinityBasis.trans fundamentalGroupEquiv

@[simp] theorem zeroInfinityBasis_zero : zeroInfinityBasis (FreeGroup.of 0) = localZeroClass := by
  change fundamentalGroupEquiv (Generation.zeroInfinityBasis (FreeGroup.of 0)) = _
  rw [Generation.zeroInfinityBasis_zero, fundamentalGroupEquiv_zero]
@[simp] theorem zeroInfinityBasis_one : zeroInfinityBasis (FreeGroup.of 1) = positiveInfinityClass := by
  change fundamentalGroupEquiv (Generation.zeroInfinityBasis (FreeGroup.of 1)) = _
  rw [Generation.zeroInfinityBasis_one, fundamentalGroupEquiv_infinity]

def oneInfinityBasis : FreeGroup (Fin 2) ≃* PiOne :=
  Generation.oneInfinityBasis.trans fundamentalGroupEquiv

@[simp] theorem oneInfinityBasis_zero : oneInfinityBasis (FreeGroup.of 0) = localOneClass := by
  change fundamentalGroupEquiv (Generation.oneInfinityBasis (FreeGroup.of 0)) = _
  rw [Generation.oneInfinityBasis_zero, fundamentalGroupEquiv_one]
@[simp] theorem oneInfinityBasis_one : oneInfinityBasis (FreeGroup.of 1) = positiveInfinityClass := by
  change fundamentalGroupEquiv (Generation.oneInfinityBasis (FreeGroup.of 1)) = _
  rw [Generation.oneInfinityBasis_one, fundamentalGroupEquiv_infinity]

theorem positiveInfinity_class : positiveInfinityClass = (localZeroClass * localOneClass)⁻¹ := by
  have h := congrArg fundamentalGroupEquiv Generation.positiveInfinity_class
  simpa only [map_inv, map_mul, fundamentalGroupEquiv_zero, fundamentalGroupEquiv_one,
    fundamentalGroupEquiv_infinity] using h

theorem geometric_boundary_relation : localZeroClass * localOneClass * positiveInfinityClass = 1 := by
  rw [positiveInfinity_class]
  exact mul_inv_cancel _

/-- The ordered boundary relation also holds at the actual native
projective path-homotopy level, fixing the specified basepoint. -/
theorem positiveInfinity_homotopic_inverseFiniteProduct :
    positiveInfinity.Homotopic (localOne.trans localZero).symm := by
  have h := Generation.positiveInfinity_homotopic_inverseFiniteProduct.map
    (⟨affineHomeomorph, affineHomeomorph.continuous⟩ :
      C(HGM.Extras.PuncturedSphere.Space, Space))
  change (HGM.Extras.PuncturedSphere.positiveInfinity.map affineHomeomorph.continuous).Homotopic
    (HGM.Extras.PuncturedSphere.inverseFiniteProduct.map affineHomeomorph.continuous) at h
  rw [HGM.Extras.PuncturedSphere.inverseFiniteProduct, ← Path.map_symm, Path.map_trans] at h
  exact h

end HGM.Extras.PuncturedSphere.Projective
