import HGM.Monoid.Products.ModelCoupled

/-! # The actual first-lift coordinate isomorphism (`lem:lift-coords`) -/

noncomputable section
open Polynomial

namespace HGM.Triple

@[simp] theorem elementary_delta : elementary.delta = (1 - X : ℝ[X]) := by
  simp [delta, g, kappa2, elementary, CorePoly.one, sub_eq_add_neg, add_comm]

@[simp] theorem elementary_responseNumerator : elementary.responseNumerator = 1 := by
  simp [responseNumerator, kappa1, elementary, CorePoly.one]

private theorem constantFactor_coeff_response (n : ℕ) :
    PowerSeries.coeff n Coupled.constantFactor.response = 1 := by
  rw [RankOneSystem.coeff_response]
  change ((1 : ℝ ≃ₗ[ℝ] ℝ) ^ n) 1 = 1
  simp

private theorem constantFactor_response :
    Coupled.constantFactor.response = elementary.system.response := by
  have hd : (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    intro h
    have hz := congrArg (PowerSeries.coeff 0) h
    simp at hz
  apply mul_left_cancel₀ hd
  rw [elementary.system_response]
  have he := elementary.delta_mul_responseSeries
  rw [elementary_delta, elementary_responseNumerator, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X] at he
  rw [he]
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      constantFactor_coeff_response, sub_self, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte]

private theorem constantFactor_pair_response (T : HGM.Triple) :
    (Coupled.coupled Coupled.constantFactor T.system).response = T.lift.system.response := by
  rw [Coupled.coupled_response, constantFactor_response,
    ← Coupled.coupled_response, paired_system_response,
    product_comm elementary T, product_elementary]

private theorem firstLift_sign (T : HGM.Triple) :
    (Coupled.coupled Coupled.constantFactor T.system).ν = T.lift.system.ν := by
  change (-1 : ℝ) * T.nu = T.lift.nu
  rw [T.lift_nu]
  ring

private theorem firstLift_dimension (T : HGM.Triple) :
    Module.finrank ℝ (ℝ × T.ModelSpace) = Module.finrank ℝ T.lift.ModelSpace := by
  rw [Module.finrank_prod, CommSemiring.finrank_self, T.model_finrank, T.lift.model_finrank]
  change 1 + T.d = T.d + 1
  omega

/-- The first lift is the full paired realization, with its one-dimensional
factor identified with the scalar constant sequences. -/
def firstLiftEquiv (T : HGM.Triple) :
    (ℝ × T.ModelSpace) ≃ₗ[ℝ] T.lift.ModelSpace :=
  Realization.equivOfFinrankEq _ _ T.lift.system_reachable T.lift.system_observable
    (firstLift_sign T) (constantFactor_pair_response T) (firstLift_dimension T)

/-- This isomorphism is exactly the bilateral observation map of the pair. -/
theorem firstLiftEquiv_observation (T : HGM.Triple) (v : ℝ × T.ModelSpace) :
    (T.firstLiftEquiv v : ℤ → ℝ) =
      (Coupled.coupled Coupled.constantFactor T.system).observation v := by
  rw [← T.lift.system_observation]
  exact Realization.equivOfFinrankEq_observation _ _ _ _ _ _ _ v

private theorem base_system_even (T : HGM.Triple) (hT : T.Base) : T.system.ν = 1 := by
  change T.nu = 1
  exact (T.base_even hT).neg_one_pow

/-- The lifted shift has precisely the coordinates in `lem:lift-coords`. -/
theorem firstLiftEquiv_X (T : HGM.Triple) (z : ℝ) (w : T.ModelSpace) :
    T.firstLiftEquiv (z, T.system.X w + z • (T.system.X T.e + T.e)) =
      T.lift.system.X (T.firstLiftEquiv (z,w)) := by
  have h := Realization.equivOfFinrankEq_X
    (Coupled.coupled Coupled.constantFactor T.system) T.lift.system
    T.lift.system_reachable T.lift.system_observable
    (firstLift_sign T) (constantFactor_pair_response T) (firstLift_dimension T) (z,w)
  simpa only [Coupled.firstLift_X, system_e] using h

/-- The lifted reversal has precisely the coordinates in `lem:lift-coords`. -/
theorem firstLiftEquiv_E (T : HGM.Triple) (hT : T.Base) (z : ℝ) (w : T.ModelSpace) :
    T.firstLiftEquiv (-z, T.system.E w) = T.lift.system.E (T.firstLiftEquiv (z,w)) := by
  have h := Realization.equivOfFinrankEq_E
    (Coupled.coupled Coupled.constantFactor T.system) T.lift.system
    T.lift.system_reachable T.lift.system_observable
    (firstLift_sign T) (constantFactor_pair_response T) (firstLift_dimension T) (z,w)
  simpa only [Coupled.firstLift_E T.system (base_system_even T hT)] using h

/-- The lifted rank-one operator has precisely the coordinates in `lem:lift-coords`. -/
theorem firstLiftEquiv_U (T : HGM.Triple) (hT : T.Base) (z : ℝ) (w : T.ModelSpace) :
    T.firstLiftEquiv (-z + T.system.φ w, w) =
      T.lift.system.U (T.firstLiftEquiv (z,w)) := by
  have h := Realization.equivOfFinrankEq_U
    (Coupled.coupled Coupled.constantFactor T.system) T.lift.system
    T.lift.system_reachable T.lift.system_observable
    (firstLift_sign T) (constantFactor_pair_response T) (firstLift_dimension T) (z,w)
  simpa only [Coupled.firstLift_U T.system (base_system_even T hT)] using h

/-- The distinguished pair maps to the canonical distinguished state. -/
theorem firstLiftEquiv_e (T : HGM.Triple) : T.firstLiftEquiv (1,0) = T.lift.e := by
  exact Realization.equivOfFinrankEq_e _ _ _ _ _ _ _

/-- The current observation is `z+c(w)`. -/
theorem firstLiftEquiv_c (T : HGM.Triple) (z : ℝ) (w : T.ModelSpace) :
    T.lift.system.c (T.firstLiftEquiv (z,w)) = z + T.system.c w := by
  exact Realization.equivOfFinrankEq_c _ _ _ _ _ _ _ (z,w)

/-- For a base, the previous observation is `z+h(w)`. -/
theorem firstLiftEquiv_h (T : HGM.Triple) (hT : T.Base) (z : ℝ) (w : T.ModelSpace) :
    T.lift.system.h (T.firstLiftEquiv (z,w)) = z + T.system.h w := by
  have h := Realization.equivOfFinrankEq_h
    (Coupled.coupled Coupled.constantFactor T.system) T.lift.system
    T.lift.system_reachable T.lift.system_observable
    (firstLift_sign T) (constantFactor_pair_response T) (firstLift_dimension T) (z,w)
  exact h.trans (Coupled.firstLift_h T.system (base_system_even T hT) z w)

end HGM.Triple
