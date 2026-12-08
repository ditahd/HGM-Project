import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Abstract rank-one systems

The primitive data are exactly Definition `def:system` of Part I.
All rank-one and reversing identities are derived below.
-/

namespace HGM

/-- A rank-one system of sign `ν`.  Finite dimensionality is only needed for
reduction and realization theorems, and is not required by the identities. -/
structure RankOneSystem (V : Type*) [AddCommGroup V] [Module ℝ V] where
  ν : ℝ
  ν_sq : ν * ν = 1
  X : V ≃ₗ[ℝ] V
  E : V ≃ₗ[ℝ] V
  e : V
  c : Module.Dual ℝ V
  E_involutive : ∀ v, E (E v) = v
  reverse : ∀ v, E (X (E v)) = X.symm v
  c_E : ∀ v, c (E v) = -c (X.symm v)
  c_e : c e = 1
  E_e : E e = ν • e

namespace RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : RankOneSystem V)

/-- The previous observation. -/
def h : Module.Dual ℝ V := S.c.comp S.X.symm.toLinearMap
/-- The sum of consecutive observations. -/
def μ : Module.Dual ℝ V := S.c + S.h
/-- The correction functional. -/
def φ : Module.Dual ℝ V := -S.μ

@[simp] theorem h_apply (v : V) : S.h v = S.c (S.X.symm v) := rfl
@[simp] theorem μ_apply (v : V) : S.μ v = S.c v + S.h v := rfl
@[simp] theorem φ_apply (v : V) : S.φ v = -(S.c v + S.h v) := rfl

@[simp] theorem h_X (v : V) : S.h (S.X v) = S.c v := by simp

 theorem h_eq_neg_c_E (v : V) : S.h v = -S.c (S.E v) := by
  rw [S.c_E]; simp

@[simp] theorem h_E (v : V) : S.h (S.E v) = -S.c v := by
  rw [S.h_eq_neg_c_E, S.E_involutive]

@[simp] theorem h_e : S.h S.e = -S.ν := by
  rw [S.h_eq_neg_c_E, S.E_e, map_smul, S.c_e]; simp

@[simp] theorem φ_e : S.φ S.e = S.ν - 1 := by
  rw [φ_apply, h_e, S.c_e]; ring

@[simp] theorem φ_E (v : V) : S.φ (S.E v) = -S.φ v := by
  rw [φ_apply, S.c_E, ← h_apply, h_E, φ_apply]; ring

 theorem E_X (v : V) : S.E (S.X v) = S.X.symm (S.E v) := by
  simpa only [S.E_involutive] using S.reverse (S.E v)

 theorem E_X_symm (v : V) : S.E (S.X.symm v) = S.X (S.E v) := by
  apply S.E.injective
  rw [S.E_involutive, S.E_X, S.E_involutive]

/-- The rank-one map `I + e φ` before invertibility is proved. -/
def Ulinear : V →ₗ[ℝ] V := LinearMap.id + S.φ.smulRight S.e

/-- The inverse rank-one formula. -/
def UinverseLinear : V →ₗ[ℝ] V := LinearMap.id - S.ν • S.φ.smulRight S.e

@[simp] theorem Ulinear_apply (v : V) : S.Ulinear v = v + S.φ v • S.e := rfl
@[simp] theorem UinverseLinear_apply (v : V) :
    S.UinverseLinear v = v - (S.ν * S.φ v) • S.e := by
  simp [UinverseLinear, smul_smul]

@[simp] theorem φ_Ulinear (v : V) : S.φ (S.Ulinear v) = S.ν * S.φ v := by
  change S.φ (v + S.φ v • S.e) = _
  rw [map_add, map_smul, φ_e]
  change S.φ v + S.φ v * (S.ν - 1) = _
  ring

@[simp] theorem φ_UinverseLinear (v : V) :
    S.φ (S.UinverseLinear v) = S.ν * S.φ v := by
  simp only [UinverseLinear_apply, map_sub, map_smul, smul_eq_mul, φ_e]
  have hmul := congrArg (fun x : ℝ => x * S.φ v) S.ν_sq
  nlinarith [hmul]

 theorem Uinverse_U (v : V) : S.UinverseLinear (S.Ulinear v) = v := by
  rw [UinverseLinear_apply, φ_Ulinear, Ulinear_apply]
  rw [← mul_assoc, S.ν_sq, one_mul, add_sub_cancel_right]

 theorem U_Uinverse (v : V) : S.Ulinear (S.UinverseLinear v) = v := by
  rw [Ulinear_apply, φ_UinverseLinear, UinverseLinear_apply]
  exact sub_add_cancel _ _

/-- The derived automorphism `U = I + e φ`, whose inverse follows from the primitives. -/
def U : V ≃ₗ[ℝ] V :=
  { S.Ulinear with
    invFun := S.UinverseLinear
    left_inv := S.Uinverse_U
    right_inv := S.U_Uinverse }

@[simp] theorem U_apply (v : V) : S.U v = v + S.φ v • S.e := rfl
@[simp] theorem U_symm_apply (v : V) :
    S.U.symm v = v - (S.ν * S.φ v) • S.e := S.UinverseLinear_apply v

/-- The model generator `A = -UX`. -/
def A : V ≃ₗ[ℝ] V := S.X.trans (S.U.trans (LinearEquiv.neg ℝ))
/-- The model generator `B = -X`. -/
def B : V ≃ₗ[ℝ] V := S.X.trans (LinearEquiv.neg ℝ)
/-- The reversing involution from Proposition `prop:form`. -/
def iota : V ≃ₗ[ℝ] V := S.E.trans S.U

@[simp] theorem A_apply (v : V) : S.A v = -S.U (S.X v) := rfl
@[simp] theorem B_apply (v : V) : S.B v = -S.X v := rfl
@[simp] theorem iota_apply (v : V) : S.iota v = S.U (S.E v) := rfl

@[simp] theorem U_e : S.U S.e = S.ν • S.e := by
  rw [U_apply, φ_e, sub_smul, one_smul]; abel

@[simp] theorem φ_U (v : V) : S.φ (S.U v) = S.ν * S.φ v :=
  S.φ_Ulinear v

@[simp] theorem φ_U_symm (v : V) : S.φ (S.U.symm v) = S.ν * S.φ v :=
  S.φ_UinverseLinear v

@[simp] theorem c_U (v : V) : S.c (S.U v) = -S.h v := by
  rw [U_apply, map_add, map_smul, S.c_e, φ_apply]
  change S.c v + -(S.c v + S.h v) * 1 = -S.h v
  ring

@[simp] theorem c_A (v : V) : S.c (S.A v) = S.c v := by
  rw [A_apply, map_neg, c_U, neg_neg, h_X]

 theorem E_U_E (v : V) : S.E (S.U (S.E v)) = S.U.symm v := by
  rw [U_apply, map_add, S.E_involutive, map_smul, S.E_e, φ_E,
    U_symm_apply, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

 theorem E_U (v : V) : S.E (S.U v) = S.U.symm (S.E v) := by
  simpa only [S.E_involutive] using S.E_U_E (S.E v)

 theorem U_involutive_of_odd (hν : S.ν = -1) : Function.Involutive S.U := by
  intro v
  have hi : S.U.symm v = S.U v := by
    rw [U_symm_apply, U_apply, hν]
    simp only [neg_one_mul, neg_smul, sub_neg_eq_add]
  rw [← hi, S.U.apply_symm_apply]

 theorem E_U_commute_of_odd (hν : S.ν = -1) (v : V) : S.E (S.U v) = S.U (S.E v) := by
  rw [E_U, U_symm_apply, U_apply, hν]
  simp only [neg_one_mul, neg_smul, sub_neg_eq_add]

@[simp] theorem iota_involutive (v : V) : S.iota (S.iota v) = v := by
  simp only [iota_apply]
  rw [S.E_U_E, S.U.apply_symm_apply]

@[simp] theorem iota_e : S.iota S.e = S.e := by
  rw [iota_apply, S.E_e, map_smul, U_e, smul_smul, S.ν_sq, one_smul]

@[simp] theorem φ_iota (v : V) : S.φ (S.iota v) = -S.ν * S.φ v := by
  rw [iota_apply, φ_U, φ_E]; ring

 theorem iota_A_iota (v : V) : S.iota (S.A (S.iota v)) = S.A.symm v := by
  simp only [iota_apply, A_apply, map_neg]
  rw [S.E_U, S.U.apply_symm_apply, S.E_X, S.E_U_E]
  change -S.X.symm (S.U.symm v) = S.X.symm (S.U.symm (-v))
  rw [map_neg, map_neg]

/-- The rank-one correction `e φ`. -/
def correction : V →ₗ[ℝ] V := S.φ.smulRight S.e

@[simp] theorem correction_apply (v : V) :
    S.correction v = S.φ v • S.e := rfl

/-- The quadratic identity that proves the inverse formula. -/
 theorem correction_square :
    S.correction.comp S.correction = (S.ν - 1) • S.correction := by
  ext v
  simp only [LinearMap.comp_apply, correction_apply, map_smul, φ_e,
    LinearMap.smul_apply, smul_smul]
  rw [mul_comm]

 theorem Ulinear_eq_id_add_correction :
    S.Ulinear = LinearMap.id + S.correction := rfl

/-- The trace parameter is the first response coefficient plus one. -/
def delta : ℝ := S.c (S.X S.e) + 1

 theorem c_X_e : S.c (S.X S.e) = S.delta - 1 := by
  unfold delta
  ring

@[simp] theorem μ_X_e : S.μ (S.X S.e) = S.delta := by
  rw [μ_apply, h_X, S.c_e]
  rfl

@[simp] theorem φ_X_e : S.φ (S.X S.e) = -S.delta := by
  change -S.μ (S.X S.e) = _
  rw [μ_X_e]

 theorem A_e : S.A S.e = S.delta • S.e - S.X S.e := by
  rw [A_apply, U_apply, φ_X_e, neg_add, neg_smul, neg_neg]
  abel

@[simp] theorem φ_A_e : S.φ (S.A S.e) = S.ν * S.delta := by
  rw [A_e, map_sub, map_smul, φ_e, φ_X_e]
  change S.delta * (S.ν - 1) - -S.delta = _
  ring

 theorem ν_eq_one_or_neg_one : S.ν = 1 ∨ S.ν = -1 := by
  have h : (S.ν - 1) * (S.ν + 1) = 0 := by nlinarith [S.ν_sq]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

 theorem ν_ne_zero : S.ν ≠ 0 := by
  intro h
  have := S.ν_sq
  rw [h, zero_mul] at this
  exact zero_ne_one this

 theorem e_ne_zero : S.e ≠ 0 := by
  intro h
  have := S.c_e
  rw [h, map_zero] at this
  exact zero_ne_one this

 theorem U_eq_self_iff (v : V) : S.U v = v ↔ S.φ v = 0 := by
  constructor
  · intro hv
    have hc := congrArg S.c hv
    rw [c_U] at hc
    rw [φ_apply]
    linarith
  · intro hv
    rw [U_apply, hv, zero_smul, add_zero]

 theorem U_symm_apply_of_even (hν : S.ν = 1) (v : V) :
    S.U.symm v = v - S.φ v • S.e := by
  rw [U_symm_apply, hν, one_mul]

 theorem φ_ne_zero_of_odd (hν : S.ν = -1) : S.φ ≠ 0 := by
  intro hφ
  have h := S.φ_e
  rw [hφ, LinearMap.zero_apply, hν] at h
  norm_num at h

/-- In odd sign the correction fixes the hyperplane `ker φ` and negates `e`. -/
 theorem reflection_data (hν : S.ν = -1) :
    S.φ ≠ 0 ∧ S.U S.e = -S.e ∧
      ∀ v ∈ LinearMap.ker S.φ, S.U v = v := by
  refine ⟨S.φ_ne_zero_of_odd hν, ?_, ?_⟩
  · rw [U_e, hν, neg_one_smul]
  · intro v hv
    exact (S.U_eq_self_iff v).2 hv

/-- The image of `U - I` lies in the one-dimensional span of `e`. -/
 theorem U_sub_mem_span_e (v : V) : S.U v - v ∈ Submodule.span ℝ {S.e} := by
  rw [U_apply, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end RankOneSystem
end HGM
