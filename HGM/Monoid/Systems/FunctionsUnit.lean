import HGM.Monoid.Systems.FunctionsIdentitiesNormalization

/-! # The normalized function one has a one-dimensional realization -/

noncomputable section
namespace HGM.Reversible

@[simp] theorem unitSystem_phi (v : ℝ) : unitSystem.φ v = 0 := by
  rw [RankOneSystem.φ_apply, RankOneSystem.h_eq_neg_c_E]
  simp

@[simp] theorem unitSystem_U (v : ℝ) : unitSystem.U v = v := by
  rw [RankOneSystem.U_apply, unitSystem_phi]
  simp

/-- The two generators coincide in the group unit realization. -/
theorem unitSystem_A_eq_B : unitSystem.A.toLinearMap = unitSystem.B.toLinearMap := by
  apply LinearMap.ext
  intro v
  change unitSystem.A v = unitSystem.B v
  rw [RankOneSystem.A_apply, RankOneSystem.B_apply, unitSystem_U]

/-- Its scalar function is literally the rational function one. -/
@[simp] theorem function_unitSystem : function unitSystem = 1 := by
  rw [function, unitSystem_A_eq_B]
  exact div_self (RatFunc.algebraMap_ne_zero
    (determinantPolynomial_ne_zero unitSystem.B.toLinearMap))

/-- The one-dimensional realization of `W=1` is already reduced. -/
theorem unitSystem_reduced : Reduced unitSystem := by
  constructor
  · apply top_unique
    intro v _
    have hv := unitSystem.reachable.smul_mem v unitSystem.e_mem_reachable
    simpa using hv
  · apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have h := (unitSystem.mem_invisible v).mp hv 0
    simpa using h

@[simp] theorem unitSystem_dimension : Module.finrank ℝ ℝ = 1 := by simp

end HGM.Reversible
