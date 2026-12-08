import HGM.Monoid.Systems.RegularEndpoints
import HGM.Monoid.Systems.OperationsFunctions

/-! # Closure of the regularity hypotheses under the reduced product -/

namespace HGM.Reversible

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem reducedProduct_standing (S : System V) (T : System W)
    (hS : Standing S) (hT : Standing T) : Standing (reducedProduct S T) := by
  apply (standing_iff_function_endpoints _ (reducedProduct_reduced S T)).mpr
  rw [function_reducedProduct]
  exact ⟨vanishesAt_mul hS.function_vanishes_neg_one hT.function_vanishes_neg_one,
    not_vanishesAt_mul hS.function_not_vanishes_one hT.function_not_vanishes_one⟩

end HGM.Reversible
