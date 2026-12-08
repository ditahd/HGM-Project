import HGM.Core.Reversible.Coupled
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Prod

/-!
# The sheared coordinates of the coupled reversible linear system

The coordinate map sends the original pair `(z,w)` to
`(z,w+c₁(z)e₂)`.  All formulas are proved for arbitrary primitive Levelt
systems, before any positivity or spectral hypothesis is imposed.
-/

namespace HGM.ReversibleShear

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

/-- A primitive reversible linear system in linearly equivalent coordinates. -/
def recoordinate (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) : RankOneSystem W where
  ν := S.ν
  ν_sq := S.ν_sq
  X := F.symm.trans (S.X.trans F)
  E := F.symm.trans (S.E.trans F)
  e := F S.e
  c := S.c.comp F.symm.toLinearMap
  E_involutive w := by
    change F (S.E (F.symm (F (S.E (F.symm w))))) = w
    rw [F.symm_apply_apply, S.E_involutive, F.apply_symm_apply]
  reverse w := by
    change F (S.E (F.symm (F (S.X (F.symm (F (S.E (F.symm w)))))))) =
      F (S.X.symm (F.symm w))
    simp only [F.symm_apply_apply, S.reverse]
  c_E w := by
    change S.c (F.symm (F (S.E (F.symm w)))) =
      -S.c (F.symm (F (S.X.symm (F.symm w))))
    simp only [F.symm_apply_apply, S.c_E]
  c_e := by
    change S.c (F.symm (F S.e)) = 1
    rw [F.symm_apply_apply, S.c_e]
  E_e := by
    change F (S.E (F.symm (F S.e))) = S.ν • F S.e
    rw [F.symm_apply_apply, S.E_e, map_smul]

@[simp] theorem recoordinate_ν (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) :
    (recoordinate S F).ν = S.ν := rfl

@[simp] theorem recoordinate_e (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) :
    (recoordinate S F).e = F S.e := rfl

@[simp] theorem recoordinate_c_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).c w = S.c (F.symm w) := rfl

@[simp] theorem recoordinate_X_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).X w = F (S.X (F.symm w)) := rfl

@[simp] theorem recoordinate_E_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).E w = F (S.E (F.symm w)) := rfl

@[simp] theorem recoordinate_h_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).h w = S.h (F.symm w) := by
  change S.c (F.symm (F (S.X.symm (F.symm w)))) = S.h (F.symm w)
  rw [F.symm_apply_apply]
  rfl

@[simp] theorem recoordinate_phi_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).φ w = S.φ (F.symm w) := by
  simp only [RankOneSystem.φ_apply, recoordinate_c_apply, recoordinate_h_apply]

@[simp] theorem recoordinate_U_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).U w = F (S.U (F.symm w)) := by
  simp only [RankOneSystem.U_apply, recoordinate_phi_apply, recoordinate_e,
    map_add, map_smul, F.apply_symm_apply]

@[simp] theorem recoordinate_A_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).A w = F (S.A (F.symm w)) := by
  simp only [RankOneSystem.A_apply, recoordinate_U_apply, recoordinate_X_apply,
    F.symm_apply_apply, map_neg]

@[simp] theorem recoordinate_B_apply (S : RankOneSystem V) (F : V ≃ₗ[ℝ] W) (w : W) :
    (recoordinate S F).B w = F (S.B (F.symm w)) := by
  simp only [RankOneSystem.B_apply, recoordinate_X_apply, map_neg]

/-- Original coupled coordinates to the paper's sheared coordinates. -/
def coordinates (S : RankOneSystem V) (T : RankOneSystem W) :
    (V × W) ≃ₗ[ℝ] (V × W) where
  toFun x := (x.1, x.2 + S.c x.1 • T.e)
  invFun x := (x.1, x.2 - S.c x.1 • T.e)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' a x := by
    ext <;> simp [smul_add, smul_smul]

@[simp] theorem coordinates_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (w : W) : coordinates S T (z,w) = (z,w + S.c z • T.e) := rfl

@[simp] theorem coordinates_symm_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) : (coordinates S T).symm (z,u) = (z,u - S.c z • T.e) := rfl

/-- The actual coupled system expressed in the new paper's coordinates. -/
def system (S : RankOneSystem V) (T : RankOneSystem W) : RankOneSystem (V × W) :=
  recoordinate (Coupled.coupled S T) (coordinates S T)

@[simp] theorem system_ν (S : RankOneSystem V) (T : RankOneSystem W) :
    (system S T).ν = S.ν * T.ν := rfl

@[simp] theorem system_e (S : RankOneSystem V) (T : RankOneSystem W) :
    (system S T).e = (S.e,T.e) := by simp [system, Coupled.coupled_e, S.c_e]

@[simp] theorem system_c_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) : (system S T).c (z,u) = T.c u := by
  simp only [system, recoordinate_c_apply, coordinates_symm_apply,
    Coupled.coupled_c_apply, map_sub, map_smul, T.c_e, smul_eq_mul]
  ring

theorem system_X_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) :
    (system S T).X (z,u) = (S.X z, T.X u + S.μ (S.X z) • T.e) := by
  simp only [system, recoordinate_X_apply, coordinates_symm_apply,
    Coupled.coupled_X_apply, coordinates_apply, map_sub, map_smul,
    RankOneSystem.μ_apply, S.h_X]
  ext
  · rfl
  · module

theorem system_E_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) :
    (system S T).E (z,u) =
      (T.ν • S.E z, T.E u - (T.ν * S.μ z) • T.e) := by
  simp only [system, recoordinate_E_apply, coordinates_symm_apply,
    Coupled.coupled_E_apply, coordinates_apply, map_sub, map_smul,
    T.E_e, S.c_E, RankOneSystem.μ_apply, ← RankOneSystem.h_apply, smul_eq_mul]
  ext
  · rfl
  · module

@[simp] theorem system_h_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) : (system S T).h (z,u) = T.ν * S.μ z + T.h u := by
  simp only [system, recoordinate_h_apply, coordinates_symm_apply,
    Coupled.coupled_h_apply, map_sub, map_smul, T.h_e, smul_eq_mul,
    RankOneSystem.μ_apply]
  ring

@[simp] theorem system_phi_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) : (system S T).φ (z,u) = T.ν * S.φ z + T.φ u := by
  simp only [RankOneSystem.φ_apply, system_c_apply, system_h_apply, RankOneSystem.μ_apply]
  ring

theorem system_U_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) :
    (system S T).U (z,u) =
      (z + (T.ν * S.φ z + T.φ u) • S.e,
       u + (T.ν * S.φ z + T.φ u) • T.e) := by
  rw [RankOneSystem.U_apply, system_phi_apply, system_e]
  rfl

/-- A point of the endpoint-slice auxiliary cone. -/
def yPoint (S : RankOneSystem V) (T : RankOneSystem W) (z : V) (y : W) : V × W :=
  (z,y + S.μ z • T.e)

@[simp] theorem c_yPoint (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) : (system S T).c (yPoint S T z y) = S.μ z + T.c y := by
  simp only [yPoint, system_c_apply, map_add, map_smul, T.c_e, smul_eq_mul]
  ring

@[simp] theorem h_yPoint (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) : (system S T).h (yPoint S T z y) = T.h y := by
  simp only [yPoint, system_h_apply, map_add, map_smul, T.h_e, smul_eq_mul]
  ring

@[simp] theorem phi_yPoint (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) : (system S T).φ (yPoint S T z y) = S.φ z + T.φ y := by
  simp only [RankOneSystem.φ_apply, c_yPoint, h_yPoint, RankOneSystem.μ_apply]
  ring

theorem E_yPoint (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) :
    (system S T).E (yPoint S T z y) = (T.ν • S.E z,T.E y) := by
  simp only [yPoint, system_E_apply, map_add, map_smul, T.E_e]
  ext
  · rfl
  · module

theorem negU_yPoint (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) :
    -(system S T).U (yPoint S T z y) =
      (-S.U z - T.φ y • S.e,-T.U y) := by
  rw [RankOneSystem.U_apply, phi_yPoint, system_e]
  simp only [yPoint, RankOneSystem.U_apply, Prod.smul_mk, Prod.mk_add_mk,
    Prod.neg_mk, RankOneSystem.φ_apply, RankOneSystem.μ_apply]
  ext <;> dsimp only <;> module

theorem UE_yPoint (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) :
    (system S T).U ((system S T).E (yPoint S T z y)) =
      (T.ν • S.E z + (S.μ z - T.φ y) • S.e,
        T.U (T.E y) + S.μ z • T.e) := by
  rw [RankOneSystem.U_apply, RankOneSystem.φ_E, phi_yPoint, E_yPoint, system_e]
  simp only [RankOneSystem.U_apply, T.φ_E, Prod.smul_mk, Prod.mk_add_mk,
    RankOneSystem.φ_apply, RankOneSystem.μ_apply]
  ext <;> dsimp only <;> module

theorem system_delta (S : RankOneSystem V) (T : RankOneSystem W) :
    (system S T).delta = S.delta + T.delta := by
  simp only [RankOneSystem.delta, system_e, system_X_apply, system_c_apply,
    map_add, map_smul, T.c_e, smul_eq_mul, S.μ_X_e]
  ring

/-- The common separating functional in the source product argument. -/
def separator (_S : RankOneSystem V) (T : RankOneSystem W) : Module.Dual ℝ (V × W) :=
  T.φ.comp (LinearMap.snd ℝ V W)

@[simp] theorem separator_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (u : W) : separator S T (z,u) = T.φ u := rfl

theorem separator_X_e (S : RankOneSystem V) (T : RankOneSystem W) (hT : T.ν = 1) :
    separator S T ((system S T).X (system S T).e) = -T.delta := by
  rw [system_e, system_X_apply, separator_apply, map_add, map_smul, T.φ_e, hT]
  simp only [sub_self, smul_zero, add_zero, T.φ_X_e]

end HGM.ReversibleShear
