import HGM.Core.Reversible.Coupled
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Responses of coupled rank-one systems

The response is defined by its actual coefficients `c (X^n e)`.
-/

noncomputable section

namespace HGM.RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The nonnegative-index observation generating series of a state. -/
def observationSeries (S : RankOneSystem V) (v : V) : PowerSeries ℝ :=
  PowerSeries.mk fun n => S.c ((S.X ^ n) v)

/-- The distinguished response of Definition `def:system`. -/
def response (S : RankOneSystem V) : PowerSeries ℝ := S.observationSeries S.e

/-- The normalized transfer function `W=(1+t)F`. -/
def transfer (S : RankOneSystem V) : PowerSeries ℝ :=
  (1 + PowerSeries.X) * S.response

@[simp] theorem coeff_observationSeries (S : RankOneSystem V) (v : V) (n : ℕ) :
    PowerSeries.coeff n (S.observationSeries v) = S.c ((S.X ^ n) v) := by
  simp [observationSeries]

@[simp] theorem observationSeries_zero (S : RankOneSystem V) :
    S.observationSeries 0 = 0 := by
  ext n
  simp only [coeff_observationSeries, map_zero]

@[simp] theorem coeff_response (S : RankOneSystem V) (n : ℕ) :
    PowerSeries.coeff n S.response = S.c ((S.X ^ n) S.e) := by
  simp [response]

@[simp] theorem constantCoeff_response (S : RankOneSystem V) :
    PowerSeries.constantCoeff S.response = 1 := by
  simpa only [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_response,
    pow_zero, LinearEquiv.coe_one, id_eq] using S.c_e

/-- The transfer normalization `eq:transfer-normalization`, as an equality
of formal power series. -/
theorem transfer_normalization (S : RankOneSystem V) :
    S.transfer = 1 + PowerSeries.X * S.observationSeries (S.e + S.X S.e) := by
  ext n
  cases n with
  | zero => simp [transfer, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [transfer, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_response, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, coeff_observationSeries, map_add, pow_succ, LinearEquiv.mul_apply]
    ring

end HGM.RankOneSystem

namespace HGM.Coupled

open Finset

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂]

/-- The exact iterates of the triangular shift, expressed without subtraction
of indices by summing over the natural antidiagonal. -/
theorem coupled_pow_succ (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (z : V₁) (w : V₂) (n : ℕ) :
    ((coupled S T).X ^ (n+1)) (z,w) =
      ((S.X ^ (n+1)) z, (T.X ^ (n+1)) w +
        ∑ p ∈ Finset.antidiagonal n,
          S.c ((S.X ^ p.1) z) • ((T.X ^ p.2) (T.e + T.X T.e))) := by
  induction n with
  | zero => simp [pow_one]
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, coupled_X_apply,
      Finset.Nat.sum_antidiagonal_succ']
    ext
    · simp only [pow_succ', LinearEquiv.mul_apply]
    · simp only [map_add, map_sum, map_smul, pow_zero, LinearEquiv.coe_one, id_eq,
        pow_succ', LinearEquiv.mul_apply]
      abel

/-- Observation of every state in the pair space (`eq:paired-observation-series`,
its first equality). This includes the driving contribution of the first state. -/
theorem paired_observation_series (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (z : V₁) (w : V₂) :
    (coupled S T).observationSeries (z,w) =
      S.observationSeries z * T.transfer + T.observationSeries w := by
  have hr : S.observationSeries z * T.transfer =
      S.observationSeries z * T.response +
        PowerSeries.X * (S.observationSeries z * T.response) := by
    unfold RankOneSystem.transfer
    ring
  rw [hr]
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff,
      RankOneSystem.observationSeries, RankOneSystem.response, T.c_e]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_succ_X_mul]
    simp only [RankOneSystem.coeff_observationSeries, coupled_pow_succ,
      coupled_c_apply, map_add, map_sum, map_smul, smul_eq_mul,
      PowerSeries.coeff_mul, RankOneSystem.coeff_response]
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [pow_zero, LinearEquiv.coe_one, id_eq, T.c_e, mul_one,
      pow_succ, LinearEquiv.mul_apply, mul_add, Finset.sum_add_distrib]
    ring

/-- The response of the ordered connection is `F₁ W₂`, as in
Proposition `prop:composite` (a). -/
theorem coupled_response (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    (coupled S T).response = S.response * T.transfer := by
  simpa only [RankOneSystem.response, coupled_e, RankOneSystem.observationSeries_zero,
    add_zero] using paired_observation_series S T S.e 0

/-- The paired normalized transfer function is the product `W₁W₂`. -/
theorem coupled_transfer (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    (coupled S T).transfer = S.transfer * T.transfer := by
  rw [RankOneSystem.transfer, coupled_response]
  unfold RankOneSystem.transfer
  ring

end HGM.Coupled
