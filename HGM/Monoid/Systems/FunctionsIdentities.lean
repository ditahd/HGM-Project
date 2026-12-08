import HGM.Core.Companion.Basic
import HGM.Core.Reversible.CoupledResponse
import Mathlib.LinearAlgebra.Trace

/-! # Transfer identities for arbitrary finite-dimensional reversible linear systems

These identities use the primitive rank-one system axioms.  In particular,
they impose neither the standing assumption nor a spectral restriction.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (S : RankOneSystem V)

/-- The two derived generators differ by the prescribed rank-one correction. -/
theorem A_eq_B_add_rankOne :
    S.A.toLinearMap = S.B.toLinearMap + (S.φ.smulRight S.e).comp S.B.toLinearMap := by
  ext v
  change -(S.X v + S.φ (S.X v) • S.e) =
    -S.X v + S.φ (-S.X v) • S.e
  rw [map_neg, neg_add, neg_smul]

/-- Normalization of the transfer series holds for every system. -/
@[simp] theorem transfer_constantCoeff : PowerSeries.constantCoeff S.transfer = 1 := by
  simp [RankOneSystem.transfer]

/-- The coefficient called `δ` in the paper is the first transfer coefficient. -/
@[simp] theorem transfer_coeff_one : PowerSeries.coeff 1 S.transfer = S.delta := by
  rw [RankOneSystem.transfer_normalization]
  simp [RankOneSystem.delta, S.c_e, add_comm]

variable [FiniteDimensional ℝ V]

/-- The first transfer coefficient is the trace difference of the two generators. -/
theorem delta_eq_trace :
    S.delta = LinearMap.trace ℝ V S.A.toLinearMap -
      LinearMap.trace ℝ V S.B.toLinearMap := by
  rw [A_eq_B_add_rankOne, map_add, add_sub_cancel_left]
  have h : (S.φ.smulRight S.e).comp S.B.toLinearMap =
      (S.φ.comp S.B.toLinearMap).smulRight S.e := by rfl
  rw [h, LinearMap.trace_smulRight]
  simp [S.c_e, RankOneSystem.delta, add_comm]

/-- The rank-one determinant identity for the actual observed transfer series.
It is independent of the basis used to interpret the two determinants. -/
theorem transfer_det_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    (((S.A.toLinearMap.charpoly.reverse.comp (-Polynomial.X) : Polynomial ℝ) :
        PowerSeries ℝ)) =
      (((S.B.toLinearMap.charpoly.reverse.comp (-Polynomial.X) : Polynomial ℝ) :
        PowerSeries ℝ)) * S.transfer := by
  have hc : S.c.comp
      (S.B.toLinearMap + (S.φ.smulRight S.e).comp S.B.toLinearMap) = S.c := by
    rw [← A_eq_B_add_rankOne]
    ext v
    exact S.c_A v
  have hx : -S.B.toLinearMap = S.X.toLinearMap := by
    ext v
    simp
  have hp (n : ℕ) : ((S.X.toLinearMap ^ n) S.e) = (S.X ^ n) S.e := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [pow_succ', Module.End.mul_apply,
        LinearEquiv.mul_apply] using congrArg S.X ih
  have hr : PowerSeries.mk (fun k => S.c (((-S.B.toLinearMap) ^ k) S.e)) =
      S.response := by
    ext n
    simp only [PowerSeries.coeff_mk, RankOneSystem.coeff_response, hx, hp]
  have h := Companion.model_SM_endomorphism b S.B.toLinearMap S.e S.c S.φ S.c_e hc
  rw [← A_eq_B_add_rankOne, Companion.det_series_eq_reverse_charpoly,
    Companion.det_series_eq_reverse_charpoly, hr] at h
  simpa only [RankOneSystem.transfer, mul_assoc, mul_comm, mul_left_comm] using h

end HGM.Reversible
