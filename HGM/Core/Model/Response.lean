import HGM.Core.Model.Basic
import HGM.Core.Reversible.SequenceSeries
import HGM.Core.Reversible.CoupledResponse

/-! # The actual forward response of the canonical sequence model -/

noncomputable section
open Polynomial

namespace HGM.Triple

@[simp] theorem modelX_pow_apply (T : HGM.Triple) (a : T.ModelSpace) (n : ℕ) (k : ℤ) :
    (T.modelX ^ n) a k = a (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, T.modelX_apply, ih]
    apply congrArg (fun z : ℤ => a z)
    push_cast
    omega

/-- The finite-coordinate construction of `e` has exactly the distinguished
formal response required by Definition `def:data`. -/
theorem positivePart_e (T : HGM.Triple) :
    Sequence.positivePart T.d T.delta.coeff T.e = T.responseSeries := by
  rw [responseSeries, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  rw [mul_comm, Sequence.polynomial_mul_positivePart T.delta T.d
    (by rw [T.delta_natDegree]) T.e, T.numerator_e]
  rfl

/-- Observation along the shift is evaluation of the original sequence. -/
@[simp] theorem system_c_pow (T : HGM.Triple) (a : T.ModelSpace) (n : ℕ) :
    T.system.c ((T.system.X ^ n) a) = a n := by
  change ((T.modelX ^ n) a) 0 = a n
  rw [T.modelX_pow_apply, zero_add]

/-- Every canonical state has the claimed fixed-denominator generating polynomial. -/
theorem system_observationSeries (T : HGM.Triple) (a : T.ModelSpace) :
    T.system.observationSeries a = Sequence.positivePart T.d T.delta.coeff a := by
  apply PowerSeries.ext
  intro n
  rw [RankOneSystem.coeff_observationSeries, T.system_c_pow, Sequence.positivePart_coeff]

/-- The precise response assertion made just after `def:system`. -/
theorem system_response (T : HGM.Triple) : T.system.response = T.responseSeries := by
  rw [RankOneSystem.response, T.system_e, T.system_observationSeries, T.positivePart_e]

/-- The canonical realization is observable: its forward values determine the state. -/
theorem system_forward_observable (T : HGM.Triple) (a : T.ModelSpace)
    (ha : ∀ n : ℕ, T.system.c ((T.system.X ^ n) a) = 0) : a = 0 := by
  apply T.modelInitialEquiv.injective
  ext i
  change Sequence.initialEquiv T.d T.delta.coeff T.dimension_pos T.delta_coeff_zero
    T.signUnit T.delta_coeff_top a i = _
  rw [Sequence.initialEquiv_apply]
  simpa only [T.system_c_pow, map_zero, Pi.zero_apply] using ha i

/-- The actual model has the first-shift coefficient recorded in `lem:identities(d)`. -/
@[simp] theorem model_c_X_e (T : HGM.Triple) :
    T.system.c (T.system.X T.e) = T.traceDifference - 1 := by
  have h := congrArg (PowerSeries.coeff 1) T.system_response
  rw [RankOneSystem.coeff_response, pow_one, T.responseSeries_coeff_one] at h
  exact h

@[simp] theorem system_delta (T : HGM.Triple) : T.system.delta = T.traceDifference := by
  rw [RankOneSystem.delta, T.system_e, T.model_c_X_e]
  ring

/-- The second identity in `lem:identities(d)`, for the genuine triple model. -/
theorem model_phi_A_e (T : HGM.Triple) :
    T.system.φ (T.system.A T.e) = T.nu * T.traceDifference := by
  simpa only [T.system_e, T.system_sign, T.system_delta] using T.system.φ_A_e

end HGM.Triple
