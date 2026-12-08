import HGM.Extras.Examples.Rotation
import HGM.Monoid.Triples.Data
import HGM.Monoid.Triples.ProductExamples
import HGM.Core.FreeGroups.PingPongModel

/-! # The dimension-two examples are the smallest bases

The generic rotation pair is identified with the canonical triple having
unit numerator core polynomial and its actual angle-quadratic denominator.  Thus the
matrix and recurrence examples refer to the bases of the paper, including
their Regularity hypotheses, and their dimension is minimal among all bases.
-/

noncomputable section
namespace HGM.Extras.Examples

open Polynomial HGM.ProductExamples

def rotationBase (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) : HGM.Triple :=
  unitTriple (FunctionGroup.angleDefect ⟨θ, hθ0, hθπ⟩) 2 (by decide) (by simp)

@[simp] theorem rotationBase_d (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).d = 2 := rfl

@[simp] theorem rotationBase_q (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).q.poly = rotationPolynomial θ := rfl

@[simp] theorem rotationBase_f (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).f = (X - 1) ^ 2 := by
  simp [rotationBase, unitTriple, Triple.f, Triple.kappa1]

@[simp] theorem rotationBase_g (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).g = rotationPolynomial θ := by
  change (X + 1) ^ (2 - (FunctionGroup.defectFactor ⟨θ, hθ0, hθπ⟩).natDegree) *
    FunctionGroup.defectFactor ⟨θ, hθ0, hθπ⟩ = rotationPolynomial θ
  rw [FunctionGroup.defectFactor_natDegree]
  calc
    _ = FunctionGroup.defectFactor ⟨θ, hθ0, hθπ⟩ := by
      simp only [Nat.sub_self, pow_zero, one_mul]
    _ = rotationPolynomial θ := rfl

theorem rotationBase_isBase (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).Base := by
  rw [Triple.base_iff]
  simp [rotationBase, unitTriple]

theorem rotationBase_unitCircle (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).UnitCircle := by
  constructor
  · intro z hz
    change aeval z (1 : ℝ[X]) = 0 at hz
    simp only [map_one, one_ne_zero] at hz
  · exact UnitCircle.defectFactor_unitCircleRoots ⟨θ, hθ0, hθπ⟩

theorem rotationBase_standing (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Reversible.Standing (rotationBase θ hθ0 hθπ).system :=
  (rotationBase θ hθ0 hθπ).system_levelt_standing

/-- The two literal matrices of the background example are the standard
companions of this base's two spectral polynomials. -/
theorem rotationBase_companion_pair (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    LinearMap.toMatrix' (CompanionCoordinates.companion
      (CompanionCoordinates.coefficients (rotationBase θ hθ0 hθπ).f 1)) =
        unipotentCompanion ∧
      LinearMap.toMatrix' (CompanionCoordinates.companion
        (CompanionCoordinates.coefficients (rotationBase θ hθ0 hθπ).g 1)) =
          rotationCompanion θ := by
  rw [rotationBase_f, rotationBase_g]
  exact ⟨unipotentPolynomial_companion, rotationPolynomial_companion θ⟩

/-- Every base has dimension at least two, and every generic rotation base
attains that minimum. -/
theorem rotationBase_smallest (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).Base ∧
      ∀ T : HGM.Triple, T.Base → (rotationBase θ hθ0 hθπ).d ≤ T.d := by
  refine ⟨rotationBase_isBase θ hθ0 hθπ, fun T hT => ?_⟩
  exact T.base_dimension_gt_one hT

end HGM.Extras.Examples
