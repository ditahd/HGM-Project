import HGM.Core.Model.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The finite-dimensional topology of the sequence model

The norm is pulled back from the initial-value coordinates. This equips the
actual bilateral recurrence space with its ordinary finite-dimensional real
vector-space topology, needed for the closed cones and interiors.
-/

noncomputable section

namespace HGM.Triple

def modelCoordinates (T : HGM.Triple) : T.ModelSpace ≃ₗ[ℝ] (Fin T.d → ℝ) :=
  HGM.Sequence.initialEquiv T.d T.delta.coeff T.dimension_pos T.delta_coeff_zero
    T.signUnit (by simp [signUnit])

instance modelNormedAddCommGroup (T : HGM.Triple) : NormedAddCommGroup T.ModelSpace :=
  NormedAddCommGroup.induced _ _ T.modelCoordinates.toAddMonoidHom
    T.modelCoordinates.injective

instance modelNormedSpace (T : HGM.Triple) : NormedSpace ℝ T.ModelSpace :=
  NormedSpace.induced ℝ T.ModelSpace (Fin T.d → ℝ) T.modelCoordinates.toLinearMap

@[simp] theorem modelCoordinates_apply (T : HGM.Triple) (a : T.ModelSpace)
    (i : Fin T.d) : T.modelCoordinates a i = a i := by
  apply HGM.Sequence.initialEquiv_apply

/-- Use the coordinate norm's topology consistently, rather than independently
inferring the subtype product topology of bilateral sequences. -/
instance (priority := 2000) modelTopologicalSpace (T : HGM.Triple) :
    TopologicalSpace T.ModelSpace :=
  T.modelNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

end HGM.Triple
