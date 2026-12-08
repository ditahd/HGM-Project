import HGM.Core.Reversible.DualityRecognition
import HGM.Core.Model.Topology
import HGM.Core.Reversible.ObservationCones
import HGM.Core.Reversible.OddOrbitCone

/-! # Positivity tests on the starred data

These are precisely the even cone and odd orbit criteria in
`lem:dual-data` (c), obtained from the actual recognition equivalence.
-/

noncomputable section

namespace HGM.Triple

/-- Recognition as a map of primitive rank-one data. -/
def starredHom (T : HGM.Triple) (ha : T.Admissible) :
    ObservationCones.SystemHom (T.starredSystem ha) (T.dual ha).system where
  toLinearMap := (T.starredEquiv ha).toLinearMap
  map_X := T.starredEquiv_X ha
  map_E := T.starredEquiv_E ha
  map_e := T.starredEquiv_e ha
  pull_c := T.starredEquiv_c ha

/-- The inverse recognition map also preserves the primitive data. -/
def starredInverseHom (T : HGM.Triple) (ha : T.Admissible) :
    ObservationCones.SystemHom (T.dual ha).system (T.starredSystem ha) where
  toLinearMap := (T.starredEquiv ha).symm.toLinearMap
  map_X := by
    intro a
    apply (T.starredEquiv ha).injective
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      T.starredEquiv_X, LinearEquiv.apply_symm_apply]
  map_E := by
    intro a
    apply (T.starredEquiv ha).injective
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      T.starredEquiv_E, LinearEquiv.apply_symm_apply]
  map_e := by
    apply (T.starredEquiv ha).injective
    change T.starredEquiv ha ((T.starredEquiv ha).symm (T.dual ha).e) =
      T.starredEquiv ha T.e
    rw [LinearEquiv.apply_symm_apply]
    exact (T.starredEquiv_e ha).symm
  pull_c := by
    intro a
    change T.dualObservation ((T.starredEquiv ha).symm a) = (T.dual ha).system.c a
    rw [← T.starredEquiv_c ha, LinearEquiv.apply_symm_apply]

/-- `lem:dual-data` (c), even cone test, written directly as existence of
paired systems. -/
theorem dual_evenPaired_iff (T : HGM.Triple) (ha : T.Admissible) :
    Nonempty (ConeSystems.EvenPaired
      (T.dual ha).system.X.toLinearMap (T.dual ha).system.U.toLinearMap
      (T.dual ha).system.E.toLinearMap (T.dual ha).system.e
      (T.dual ha).system.c (T.dual ha).system.h (T.dual ha).system.φ) ↔
    Nonempty (ConeSystems.EvenPaired
      (T.starredSystem ha).X.toLinearMap (T.starredSystem ha).U.toLinearMap
      (T.starredSystem ha).E.toLinearMap T.e T.dualObservation
      (T.starredSystem ha).h (T.starredSystem ha).φ) := by
  constructor
  · rintro ⟨P⟩
    exact ⟨(T.starredInverseHom ha).evenMap P⟩
  · rintro ⟨P⟩
    exact ⟨(T.starredHom ha).evenMap P⟩

/-- Odd positivity is preserved by the actual dual-data recognition map. -/
theorem dual_positiveOdd_iff_starred (T : HGM.Triple) (ha : T.Admissible)
    (ho : Odd T.d) :
    (T.dual ha).system.PositiveOdd ↔ (T.starredSystem ha).PositiveOdd := by
  have hν : (T.starredSystem ha).ν = -1 := by
    change (-1 : ℝ) ^ T.d = -1
    exact ho.neg_one_pow
  have hνdual : (T.dual ha).system.ν = -1 := hν
  rw [(T.dual ha).system.positiveOdd_iff_paired hνdual,
    (T.starredSystem ha).positiveOdd_iff_paired hν]
  constructor
  · rintro ⟨P⟩
    exact ⟨(T.starredInverseHom ha).oddMap P⟩
  · rintro ⟨P⟩
    exact ⟨(T.starredHom ha).oddMap P⟩

/-- `lem:dual-data` (c), odd test: the dual is positive exactly when
`cstar` is nonnegative on the original signed orbit. -/
theorem dual_positiveOdd_iff_orbit (T : HGM.Triple) (ha : T.Admissible)
    (ho : Odd T.d) :
    (T.dual ha).system.PositiveOdd ↔
      ∀ g ∈ T.system.signedGroup, 0 ≤ T.dualObservation (g T.e) := by
  rw [T.dual_positiveOdd_iff_starred ha ho]
  have hν : T.system.ν = -1 := by
    change (-1 : ℝ) ^ T.d = -1
    exact ho.neg_one_pow
  have hg : (T.starredSystem ha).signedGroup = T.system.signedGroup :=
    Duality.dualSystem_signedGroup T.system hν T.dualObservation
      (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E
  change (∀ g ∈ (T.starredSystem ha).signedGroup,
    0 ≤ T.dualObservation (g T.e)) ↔ _
  rw [hg]

end HGM.Triple
