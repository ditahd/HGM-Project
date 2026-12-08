import HGM.Core.Reversible.RankOne

/-!
# The ordered coupled realization

The block operators are those of `eq:block` in Part I.  Their construction
uses only the primitive rank-one-system axioms; no reachability or
observability assumption is imposed on either factor.
-/

namespace HGM.Coupled

open LinearMap

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂]

/-- The shift in the ordered series connection (`eq:block`). -/
def shift (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    (V₁ × V₂) ≃ₗ[ℝ] (V₁ × V₂) where
  toFun v := (S.X v.1, T.X v.2 + S.c v.1 • (T.e + T.X T.e))
  invFun v := (S.X.symm v.1,
    T.X.symm v.2 - S.c (S.X.symm v.1) • (T.e + T.X.symm T.e))
  map_add' u v := by
    ext <;> simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' a v := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add,
      smul_smul, RingHom.id_apply]
    simp
  left_inv v := by
    ext
    · simp
    · simp only [map_add, map_smul, LinearEquiv.symm_apply_apply]
      simp [smul_add, add_comm]
  right_inv v := by
    ext
    · simp
    · simp only [map_sub, map_smul, LinearEquiv.apply_symm_apply]
      simp [smul_add, add_comm]

@[simp] theorem shift_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) :
    shift S T v = (S.X v.1, T.X v.2 + S.c v.1 • (T.e + T.X T.e)) := rfl

@[simp] theorem shift_symm_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) :
    (shift S T).symm v = (S.X.symm v.1,
      T.X.symm v.2 - S.c (S.X.symm v.1) • (T.e + T.X.symm T.e)) := rfl

/-- Reversal in the ordered series connection (`eq:block`). -/
def reversal (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    (V₁ × V₂) ≃ₗ[ℝ] (V₁ × V₂) where
  toFun v := (T.ν • S.E v.1, T.E v.2)
  invFun v := (T.ν • S.E v.1, T.E v.2)
  map_add' u v := by ext <;> simp [smul_add]
  map_smul' a v := by ext <;> simp [smul_smul, mul_comm]
  left_inv v := by
    ext
    · simp only [map_smul, S.E_involutive, smul_smul, T.ν_sq, one_smul]
    · exact T.E_involutive v.2
  right_inv v := by
    ext
    · simp only [map_smul, S.E_involutive, smul_smul, T.ν_sq, one_smul]
    · exact T.E_involutive v.2

@[simp] theorem reversal_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) : reversal S T v = (T.ν • S.E v.1, T.E v.2) := rfl

/-- Observation in the ordered series connection. -/
def observation (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    Module.Dual ℝ (V₁ × V₂) where
  toFun v := S.c v.1 + T.c v.2
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' a v := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_add, RingHom.id_apply]

@[simp] theorem observation_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) : observation S T v = S.c v.1 + T.c v.2 := rfl

/-- The paired realization of Proposition `prop:composite` (a). -/
def coupled (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    RankOneSystem (V₁ × V₂) where
  ν := S.ν * T.ν
  ν_sq := by
    calc
      (S.ν * T.ν) * (S.ν * T.ν) = (S.ν * S.ν) * (T.ν * T.ν) := by ring
      _ = 1 := by rw [S.ν_sq, T.ν_sq]; norm_num
  X := shift S T
  E := reversal S T
  e := (S.e, 0)
  c := observation S T
  E_involutive v := by
    ext
    · simp only [reversal_apply, map_smul, S.E_involutive, smul_smul,
        T.ν_sq, one_smul]
    · exact T.E_involutive v.2
  reverse v := by
    ext
    · simp only [reversal_apply, shift_apply, shift_symm_apply, map_smul,
        S.reverse, smul_smul, T.ν_sq, one_smul]
    · simp only [reversal_apply, shift_apply, shift_symm_apply, map_add,
        map_smul, T.reverse, S.c_E, T.E_e]
      have hEX : T.E (T.X T.e) = T.ν • T.X.symm T.e := by
        rw [T.E_X, T.E_e, map_smul]
      rw [hEX]
      simp only [smul_add, smul_smul, smul_eq_mul]
      rw [show T.ν * (-S.c (S.X.symm v.1)) * T.ν =
        -S.c (S.X.symm v.1) by
          calc
            T.ν * (-S.c (S.X.symm v.1)) * T.ν =
                -(S.c (S.X.symm v.1) * (T.ν * T.ν)) := by ring
            _ = -S.c (S.X.symm v.1) := by rw [T.ν_sq]; ring]
      simp [sub_eq_add_neg, neg_smul, add_comm]
  c_E v := by
    simp only [observation_apply, reversal_apply, map_smul, S.c_E, T.c_E,
      shift_symm_apply, map_sub, map_smul, map_add, T.c_e, smul_eq_mul]
    have he : T.c (T.X.symm T.e) = -T.ν := by
      exact T.h_e
    rw [he]
    ring
  c_e := by simp only [observation_apply, map_zero, add_zero, S.c_e]
  E_e := by
    ext <;> simp [S.E_e, smul_smul, mul_comm]

@[simp] theorem coupled_ν (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    (coupled S T).ν = S.ν * T.ν := rfl

@[simp] theorem coupled_X_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) :
    (coupled S T).X v =
      (S.X v.1, T.X v.2 + S.c v.1 • (T.e + T.X T.e)) := rfl

@[simp] theorem coupled_E_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) : (coupled S T).E v = (T.ν • S.E v.1, T.E v.2) := rfl

@[simp] theorem coupled_e (S : RankOneSystem V₁) (T : RankOneSystem V₂) :
    (coupled S T).e = (S.e, 0) := rfl

@[simp] theorem coupled_c_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) : (coupled S T).c v = S.c v.1 + T.c v.2 := rfl

/-- The previous observation in the coupled system is the formula of `eq:block`. -/
@[simp] theorem coupled_h_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) : (coupled S T).h v = T.ν * S.h v.1 + T.h v.2 := by
  rw [RankOneSystem.h_eq_neg_c_E]
  simp only [coupled_c_apply, coupled_E_apply, map_smul, S.c_E, T.c_E,
    RankOneSystem.h_apply, smul_eq_mul]
  ring

@[simp] theorem coupled_φ_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) :
    (coupled S T).φ v = -(S.c v.1 + T.c v.2) - (T.ν * S.h v.1 + T.h v.2) := by
  simp only [RankOneSystem.φ_apply, coupled_c_apply, coupled_h_apply]
  ring

/-- The even second-factor correction in Proposition `prop:composite` (a). -/
theorem coupled_φ_even (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (hT : T.ν = 1) (v : V₁ × V₂) :
    (coupled S T).φ v = S.φ v.1 + T.φ v.2 := by
  rw [coupled_φ_apply]
  simp only [RankOneSystem.φ_apply, hT]
  ring

/-- The odd second-factor correction in Proposition `prop:composite` (a). -/
theorem coupled_φ_odd (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (hT : T.ν = -1) (v : V₁ × V₂) :
    (coupled S T).φ v = -S.c v.1 + S.h v.1 - T.μ v.2 := by
  rw [coupled_φ_apply]
  simp only [RankOneSystem.μ_apply, hT]
  ring

@[simp] theorem coupled_U_apply (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (v : V₁ × V₂) :
    (coupled S T).U v = (v.1 + (coupled S T).φ v • S.e, v.2) := by
  rw [RankOneSystem.U_apply, coupled_e]
  ext <;> simp

/-- The even second-factor rank-one operator in Proposition `prop:composite` (a). -/
theorem coupled_U_even (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (hT : T.ν = 1) (v : V₁ × V₂) :
    (coupled S T).U v = (S.U v.1 + T.φ v.2 • S.e, v.2) := by
  rw [coupled_U_apply, coupled_φ_even S T hT, RankOneSystem.U_apply, add_smul]
  simp only [add_assoc]

/-- The one-dimensional constant-sequence factor `(1,1,1)` used in
Lemma `lem:lift-coords`. -/
def constantFactor : RankOneSystem ℝ where
  ν := -1
  ν_sq := by norm_num
  X := LinearEquiv.refl ℝ ℝ
  E := LinearEquiv.neg ℝ
  e := 1
  c := LinearMap.id
  E_involutive v := by simp
  reverse v := by simp
  c_E v := by simp
  c_e := rfl
  E_e := by simp

@[simp] theorem constantFactor_X (z : ℝ) : constantFactor.X z = z := rfl
@[simp] theorem constantFactor_E (z : ℝ) : constantFactor.E z = -z := rfl
@[simp] theorem constantFactor_c (z : ℝ) : constantFactor.c z = z := rfl
@[simp] theorem constantFactor_h (z : ℝ) : constantFactor.h z = z := rfl
@[simp] theorem constantFactor_e : constantFactor.e = 1 := rfl
@[simp] theorem constantFactor_φ (z : ℝ) : constantFactor.φ z = -2 * z := by
  simp only [RankOneSystem.φ_apply, constantFactor_c, constantFactor_h]
  ring
@[simp] theorem constantFactor_U (z : ℝ) : constantFactor.U z = -z := by
  simp only [RankOneSystem.U_apply, constantFactor_φ, constantFactor_e,
    smul_eq_mul, mul_one]
  ring

/-- The first-lift shift coordinates of `lem:lift-coords`. -/
theorem firstLift_X (T : RankOneSystem V₂) (z : ℝ) (w : V₂) :
    (coupled constantFactor T).X (z,w) = (z, T.X w + z • (T.X T.e + T.e)) := by
  simp only [coupled_X_apply, constantFactor_X, constantFactor_c, add_comm T.e]

/-- The first-lift reversal coordinates of `lem:lift-coords`. -/
theorem firstLift_E (T : RankOneSystem V₂) (hT : T.ν = 1) (z : ℝ) (w : V₂) :
    (coupled constantFactor T).E (z,w) = (-z,T.E w) := by
  simp [hT]

/-- The first-lift rank-one coordinates of `lem:lift-coords`. -/
theorem firstLift_U (T : RankOneSystem V₂) (hT : T.ν = 1) (z : ℝ) (w : V₂) :
    (coupled constantFactor T).U (z,w) = (-z + T.φ w,w) := by
  rw [coupled_U_even constantFactor T hT, constantFactor_U]
  simp only [constantFactor_e, smul_eq_mul, mul_one]

@[simp] theorem firstLift_c (T : RankOneSystem V₂) (z : ℝ) (w : V₂) :
    (coupled constantFactor T).c (z,w) = z + T.c w := rfl

theorem firstLift_h (T : RankOneSystem V₂) (hT : T.ν = 1) (z : ℝ) (w : V₂) :
    (coupled constantFactor T).h (z,w) = z + T.h w := by
  rw [coupled_h_apply]
  simp only [hT, one_mul, constantFactor_h]

end HGM.Coupled
