import HGM.Monoid.Systems.DualityPositive

/-! # Duality on finite-dimensional real vector spaces

The path condition is algebraic. A coordinate norm can therefore be chosen
locally to apply the cone argument, without adding topology to the statement.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The generic duality theorem requires no chosen norm on the vector space. -/
theorem duality_finite (S : System V) (hstanding : Standing S)
    (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1)
    (hXroots : UnitCircle.UnitCircleRoots S.X.toLinearMap.charpoly)
    (hAroots : UnitCircle.UnitCircleRoots S.A.toLinearMap.charpoly) :
    Standing (dual S hstanding.reduced h1) ∧
      (PathPositive S ↔ PathPositive (dual S hstanding.reduced h1)) := by
  let coordinates := (Module.finBasis ℝ V).equivFun
  letI : NormedAddCommGroup V :=
    NormedAddCommGroup.induced V (Fin (Module.finrank ℝ V) → ℝ)
      coordinates.toAddMonoidHom coordinates.injective
  letI : NormedSpace ℝ V :=
    NormedSpace.induced ℝ V (Fin (Module.finrank ℝ V) → ℝ) coordinates.toLinearMap
  exact duality S hstanding h1 hXroots hAroots

end HGM.Reversible
