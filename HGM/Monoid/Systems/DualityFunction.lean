import HGM.Monoid.Systems.Duality
import HGM.Monoid.Systems.FunctionsIdentitiesNormalization
import HGM.Core.FreeGroups.FunctionGroup

/-! # Duality of the actual rational transfer function -/

noncomputable section

namespace HGM.Reversible

open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Negating the operator negates the variable in `det(I+tT)`. -/
theorem determinantPolynomial_neg (T : V →ₗ[ℝ] V) :
    determinantPolynomial (-T) = (determinantPolynomial T).comp (-X) := by
  apply Polynomial.funext
  intro t
  change aeval t (determinantPolynomial (-T)) =
    aeval t ((determinantPolynomial T).comp (-X))
  rw [aeval_comp]
  simp only [map_neg, aeval_X]
  rw [aeval_determinantPolynomial (Module.finBasis ℝ V),
    aeval_determinantPolynomial (Module.finBasis ℝ V)]
  simp only [map_neg, neg_smul]
  congr 1
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply]

/-- The exchange `A*=-B, B*=-A` gives `W*(t)=1/W(-t)`. -/
theorem dual_function (S : System V) (hred : Reduced S)
    (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1) :
    function (dual S hred h1) = (HGM.FunctionGroup.negSubstitution (function S))⁻¹ := by
  have hA : (dual S hred h1).A.toLinearMap = -S.B.toLinearMap := by
    ext v
    simp only [LinearEquiv.coe_coe, dual_A, LinearMap.neg_apply, S.B_apply, neg_neg]
  have hB : (dual S hred h1).B.toLinearMap = -S.A.toLinearMap := by
    ext v
    rfl
  rw [function, hA, hB, determinantPolynomial_neg, determinantPolynomial_neg,
    function, map_div₀, HGM.FunctionGroup.negSubstitution_algebraMap,
    HGM.FunctionGroup.negSubstitution_algebraMap, inv_div]

end HGM.Reversible
