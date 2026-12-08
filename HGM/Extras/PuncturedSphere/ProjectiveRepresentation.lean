import HGM.Extras.PuncturedSphere.ProjectiveFreeBasis
import HGM.Extras.PuncturedSphere.ProjectiveOrbifold
import HGM.Extras.PuncturedSphere.GenerationRepresentationCone
import HGM.Monoid.Systems.GroupsPositive

/-! # Faithfulness of the paper's actual three-point representations

The source is the fundamental group of the native three-punctured projective
line, with the proved geometric zero/infinity meridians. The free-pair inputs
below are precisely the algebraic conclusions of the paper's ping-pong proofs.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Projective

open HGM.PingPong

variable {G : Type*} [Group G]

def representationFromAB (A B : G) : PiOne →* G :=
  (Generation.representationFromAB A B).comp fundamentalGroupEquiv.symm.toMonoidHom

@[simp] theorem representationFromAB_zero (A B : G) :
    representationFromAB A B localZeroClass = A⁻¹ := by
  simp [representationFromAB]

@[simp] theorem representationFromAB_one (A B : G) :
    representationFromAB A B localOneClass = A * B⁻¹ := by
  simp [representationFromAB]

@[simp] theorem representationFromAB_infinity (A B : G) :
    representationFromAB A B positiveInfinityClass = B := by
  simp [representationFromAB]

def wordsToIntegerPair : FreeGroup (Fin 2) →* IntFreeProduct :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then intFreeU⁻¹ else intFreeB)

def integerPairToWords : IntFreeProduct →* FreeGroup (Fin 2) :=
  intPairLift (FreeGroup.of 0)⁻¹ (FreeGroup.of 1)

theorem integerPairToWords_comp_wordsToIntegerPair :
    integerPairToWords.comp wordsToIntegerPair = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [integerPairToWords, wordsToIntegerPair]

theorem wordsToIntegerPair_injective : Function.Injective wordsToIntegerPair := by
  have h : Function.LeftInverse integerPairToWords wordsToIntegerPair :=
    fun w => DFunLike.congr_fun integerPairToWords_comp_wordsToIntegerPair w
  exact h.injective

theorem generatorLift_eq_integerPair (A B : G) :
    FreeGroup.lift (Generation.pairGeneratorImages A B) =
      (intPairLift A B).comp wordsToIntegerPair := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [Generation.pairGeneratorImages, wordsToIntegerPair]

/-- The actual projective-sphere representation is faithful when the two
original matrices are a free pair of infinite-order elements. -/
theorem representationFromAB_injective_of_freePair (A B : G)
    (hfree : IsFreePair A B) (hA : ¬ IsOfFinOrder A) (hB : ¬ IsOfFinOrder B) :
    Function.Injective (representationFromAB A B) := by
  have hLift : Function.Injective (FreeGroup.lift (Generation.pairGeneratorImages A B)) := by
    rw [generatorLift_eq_integerPair]
    exact (intPairLift_injective_of_freePair A B hfree hA hB).comp
      wordsToIntegerPair_injective
  exact (hLift.comp Generation.zeroInfinityBasis.symm.injective).comp
    fundamentalGroupEquiv.symm.injective

/-- The reflected representation descends to the actual native marked
cone-point quotient, through the proved chart-induced group isomorphism. -/
def coneRepresentationFromAB (A B : G) (h : (A * B⁻¹) ^ 2 = 1) :
    MarkedConeOrbifoldFundamentalGroup →* G :=
  (Generation.representationFromAB_cone A B h).comp coneChartGroupEquiv.symm.toMonoidHom

@[simp] theorem coneRepresentationFromAB_meridian (A B : G) (h : (A * B⁻¹) ^ 2 = 1) :
    coneRepresentationFromAB A B h coneMeridian = A * B⁻¹ := by
  change Generation.representationFromAB_cone A B h
    (coneChartGroupEquiv.symm coneMeridian) = _
  rw [← coneChartGroupEquiv_meridian, coneChartGroupEquiv.symm_apply_apply]
  exact Generation.representationFromAB_cone_meridian A B h

@[simp] theorem coneRepresentationFromAB_infinity (A B : G) (h : (A * B⁻¹) ^ 2 = 1) :
    coneRepresentationFromAB A B h coneInfinity = B := by
  change Generation.representationFromAB_cone A B h
    (coneChartGroupEquiv.symm coneInfinity) = _
  rw [← coneChartGroupEquiv_infinity, coneChartGroupEquiv.symm_apply_apply]
  exact Generation.representationFromAB_cone_infinity A B h

section Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Reversible.System V}

/-- The paper's even paired-table faithfulness theorem, on the actual
fundamental group of the native three-punctured projective line. -/
theorem evenPaired_representation_faithful (hred : Reversible.Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    Function.Injective (representationFromAB S.A S.B) := by
  have h := hred.evenPaired_A_B_free C
  exact representationFromAB_injective_of_freePair S.A S.B h.1 h.2.1 h.2.2

theorem evenPositive_representation_faithful (hpos : Reversible.PathPositive S)
    (hred : Reversible.Reduced S) (hν : S.ν = 1) :
    Function.Injective (representationFromAB S.A S.B) := by
  have h := hpos.even_A_B_free hred hν
  exact representationFromAB_injective_of_freePair S.A S.B h.1 h.2.1 h.2.2

end Reversible

end HGM.Extras.PuncturedSphere.Projective
