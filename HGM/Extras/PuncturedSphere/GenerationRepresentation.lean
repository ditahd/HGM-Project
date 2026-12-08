import HGM.Extras.PuncturedSphere.GenerationFreeBasis
import HGM.Extras.PuncturedSphere.GenerationMonodromy

/-! # The actual three-point representation attached to an algebraic pair -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

variable {G : Type*} [Group G]

def pairGeneratorImages (A B : G) (i : Fin 2) : G := if i = 0 then A⁻¹ else B

/-- The representation of the actual punctured-sphere fundamental group
attached to a pair `A,B`, using the proved geometric zero/infinity basis. -/
def representationFromAB (A B : G) : PiOne →* G :=
  (FreeGroup.lift (pairGeneratorImages A B)).comp zeroInfinityBasis.symm.toMonoidHom

theorem representation_ext (ρ σ : PiOne →* G)
    (h₀ : ρ localZeroClass = σ localZeroClass)
    (hInf : ρ positiveInfinityClass = σ positiveInfinityClass) : ρ = σ := by
  have h : ρ.comp zeroInfinityBasis.toMonoidHom = σ.comp zeroInfinityBasis.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    change ρ (zeroInfinityBasis (FreeGroup.of i)) = σ (zeroInfinityBasis (FreeGroup.of i))
    fin_cases i
    · exact (congrArg ρ zeroInfinityBasis_zero).trans
        (h₀.trans (congrArg σ zeroInfinityBasis_zero).symm)
    · exact (congrArg ρ zeroInfinityBasis_one).trans
        (hInf.trans (congrArg σ zeroInfinityBasis_one).symm)
  exact (MonoidHom.cancel_right zeroInfinityBasis.surjective).mp h

@[simp] theorem representationFromAB_zero (A B : G) :
    representationFromAB A B localZeroClass = A⁻¹ := by
  change FreeGroup.lift (pairGeneratorImages A B) (zeroInfinityBasis.symm localZeroClass) = _
  rw [← zeroInfinityBasis_zero, zeroInfinityBasis.symm_apply_apply]
  simp [pairGeneratorImages]

@[simp] theorem representationFromAB_infinity (A B : G) :
    representationFromAB A B positiveInfinityClass = B := by
  change FreeGroup.lift (pairGeneratorImages A B) (zeroInfinityBasis.symm positiveInfinityClass) = _
  rw [← zeroInfinityBasis_one, zeroInfinityBasis.symm_apply_apply]
  simp [pairGeneratorImages]

@[simp] theorem representationFromAB_one (A B : G) :
    representationFromAB A B localOneClass = A * B⁻¹ := by
  simpa only [representationFromAB_zero, representationFromAB_infinity, inv_inv] using
    monodromy_local_one (representationFromAB A B)

theorem representationFromAB_image (A B : G) :
    (representationFromAB A B).range = Subgroup.closure ({A, B} : Set G) := by
  simpa only [representationFromAB_zero, representationFromAB_infinity, inv_inv] using
    monodromy_image_A_B (representationFromAB A B)

theorem representationFromAB_unique (A B : G) (ρ : PiOne →* G)
    (h₀ : ρ localZeroClass = A⁻¹) (hInf : ρ positiveInfinityClass = B) :
    ρ = representationFromAB A B := by
  apply representation_ext
  · exact h₀.trans (representationFromAB_zero A B).symm
  · exact hInf.trans (representationFromAB_infinity A B).symm

end HGM.Extras.PuncturedSphere.Generation
