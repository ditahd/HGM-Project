import HGM.Extras.BelowThreshold.Certificate
import HGM.Extras.BelowThreshold.Bound
import HGM.Core.Model.NoZTwo
import HGM.Core.Model.RepeatedRoots
import HGM.Core.Model.OddDensity
import HGM.Core.Model.CompanionThinness
import HGM.Core.Reversible.RankOnePositivity

/-! # A genuine thin companion group below the block threshold

The cone and its transitions are checked explicitly. The conclusion uses
the proved projective ping-pong, nonsemisimplicity, density and arithmetic
index obstruction; it does not assume the cited classification result.
-/

noncomputable section
namespace HGM.Extras.BelowThreshold

open Polynomial HGM.ConeSystems HGM.ObservationCones

def table : triple.OddPhasedSystem 5 :=
  observationHom.oddPhasedMap (CompanionCoordinates.sigma triple rfl).bijective
    observationHom.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective observationHom.toLinearMap
      (CompanionCoordinates.sigma triple rfl).bijective).symm.toLinearMap.continuous_of_finiteDimensional
    rawTable

theorem table_separated : table.Separated :=
  observationHom.oddPhasedMap_separated (CompanionCoordinates.sigma triple rfl).bijective
    observationHom.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective observationHom.toLinearMap
      (CompanionCoordinates.sigma triple rfl).bijective).symm.toLinearMap.continuous_of_finiteDimensional
    rawTable rawTable_separated

theorem positive : triple.PositiveAdmissible := by
  refine ⟨triple_admissible, Or.inr ⟨by decide, ?_⟩⟩
  apply triple.system.positiveOdd_of_oddPhased
    (by change (-1 : ℝ)^5 = -1; norm_num) table

theorem no_zTwo : ∀ f : Multiplicative (ℤ × ℤ) →* triple.modelGeneratedGroup,
    ¬ Function.Injective f :=
  triple.model_no_zTwo_of_projective_isFreePair
    (triple.oddFiniteOrder_projective_pingpong table table_separated).1

def integerDenominator : ℤ[X] := X^4-X^3+X^2-X+1

theorem integer_numerator_map : (1 : ℤ[X]).map (Int.castRingHom ℝ) = triple.p.poly := by simp

theorem integer_denominator_map : integerDenominator.map (Int.castRingHom ℝ) = triple.q.poly := by
  simp [integerDenominator]

/-- The actual companion group of `(1, Φ₁₀, 5)` has infinite index in the
integer points of its actual complex Zariski closure. -/
theorem thin : CompanionCoordinates.Thin triple 1 integerDenominator
    integer_numerator_map integer_denominator_map := by
  apply CompanionCoordinates.thin_of_odd_generator_nonsemisimple_no_zTwo triple
    1 integerDenominator integer_numerator_map integer_denominator_map
    (by decide) (by decide)
  · left
    apply triple.model_A_not_semisimple_of_square_factor 1
    rw [triple_f]
    refine ⟨(X-1)^3, ?_⟩
    simp only [C_1]
    ring
  · exact no_zTwo
  · exact triple.model_positive_density_odd (Or.inl positive) (by decide) (by decide)

/-- The literal active introductory example, including the exact threshold. -/
theorem intro_below_threshold :
    triple.p.poly = 1 ∧ triple.q.poly = cyclotomic 10 ℝ ∧ triple.d = 5 ∧
      CompanionCoordinates.Thin triple 1 integerDenominator
        integer_numerator_map integer_denominator_map ∧
      triple.thinThreshold triple_unitCircle.1 triple_unitCircle.2 = 6 ∧
      (triple.d : ℤ) < triple.thinThreshold triple_unitCircle.1 triple_unitCircle.2 :=
  ⟨triple_p, denominator_cyclotomic, triple_d, thin, block_threshold, below_block_threshold⟩

end HGM.Extras.BelowThreshold
