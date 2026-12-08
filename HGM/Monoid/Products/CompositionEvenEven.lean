import HGM.Core.Reversible.Coupled
import HGM.Core.Reversible.ConeSystems
import Mathlib.Tactic.Module

/-!
# Even times even: the product cone construction

The shears and the six transitions in the even--even proof of
`thm:products` in Part I, Section `sec:prod-even-even`.
-/

namespace HGM.CompositionEvenEven

open HGM.Coupled

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The linear shear `(z,u) ↦ (z,a(z)e+u)`. -/
def shear (a : Module.Dual ℝ V) (e : W) : (V × W) →ₗ[ℝ] (V × W) :=
  (LinearMap.fst ℝ V W).prod
    ((a.comp (LinearMap.fst ℝ V W)).smulRight e + LinearMap.snd ℝ V W)

@[simp] theorem shear_apply (a : Module.Dual ℝ V) (e : W) (z : V) (u : W) :
    shear a e (z,u) = (z,a z • e + u) := rfl

/-- The product `C`-cone, a linear image of the product of factor cones. -/
def cCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C : PointedCone ℝ V) (D : PointedCone ℝ W) : PointedCone ℝ (V × W) :=
  PointedCone.map (shear (-S.c) T.e) (C.prod D)

/-- The product `Y`-cone. -/
def yCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C : PointedCone ℝ V) (D : PointedCone ℝ W) : PointedCone ℝ (V × W) :=
  PointedCone.map (shear S.h T.e) (C.prod D)

@[simp] theorem mem_cCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C : PointedCone ℝ V) (D : PointedCone ℝ W) (v : V × W) :
    v ∈ cCone S T C D ↔ ∃ z ∈ C, ∃ u ∈ D, (z,-S.c z • T.e + u) = v := by
  constructor
  · rintro ⟨⟨z,u⟩,h, rfl⟩
    exact ⟨z,h.1,u,h.2,rfl⟩
  · rintro ⟨z,hz,u,hu,rfl⟩
    exact ⟨(z,u),⟨hz,hu⟩,rfl⟩

@[simp] theorem mem_yCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C : PointedCone ℝ V) (D : PointedCone ℝ W) (v : V × W) :
    v ∈ yCone S T C D ↔ ∃ z ∈ C, ∃ u ∈ D, (z,S.h z • T.e + u) = v := by
  constructor
  · rintro ⟨⟨z,u⟩,h,rfl⟩
    exact ⟨z,h.1,u,h.2,rfl⟩
  · rintro ⟨z,hz,u,hu,rfl⟩
    exact ⟨(z,u),⟨hz,hu⟩,rfl⟩

variable (S : RankOneSystem V) (T : RankOneSystem W)

/-- The previous observation of the coupled system. -/
theorem h_coupled (z : V) (w : W) :
    (coupled S T).h (z,w) = T.ν * S.h z + T.h w := by
  exact coupled_h_apply S T (z,w)

/-- In even second-factor parity the correction functional is additive. -/
theorem phi_coupled (hT : T.ν = 1) (z : V) (w : W) :
    (coupled S T).φ (z,w) = S.φ z + T.φ w := by
  simp only [RankOneSystem.φ_apply, coupled_c_apply,
    h_coupled, hT, one_mul]
  ring

@[simp] theorem c_on_c (z : V) (u : W) :
    (coupled S T).c (z,-S.c z • T.e + u) = T.c u := by
  simp only [coupled_c_apply, map_add, map_smul, T.c_e, smul_eq_mul, mul_one]
  ring

theorem phi_on_c (hT : T.ν = 1) (z : V) (u : W) :
    (coupled S T).φ (z,-S.c z • T.e + u) = S.φ z + T.φ u := by
  rw [phi_coupled S T hT, map_add, map_smul, T.φ_e, hT]
  simp

@[simp] theorem c_on_y (z : V) (y : W) :
    (coupled S T).c (z,S.h z • T.e + y) = S.μ z + T.c y := by
  simp only [coupled_c_apply, map_add, map_smul, T.c_e, smul_eq_mul,
    mul_one, RankOneSystem.μ_apply]
  ring

theorem h_on_y (hT : T.ν = 1) (z : V) (y : W) :
    (coupled S T).h (z,S.h z • T.e + y) = T.h y := by
  rw [h_coupled]
  simp only [map_add, map_smul, T.h_e, hT, smul_eq_mul]
  ring

/-- The common shift identity `eq:prod-X`, in the `C` shear. -/
theorem X_on_c (z : V) (u : W) :
    (coupled S T).X (z,-S.c z • T.e + u) =
      (S.X z,S.h (S.X z) • T.e + T.X u) := by
  ext
  · rfl
  · simp only [coupled_X_apply, map_add, map_neg, map_smul, S.h_X,
      smul_add, neg_smul]
    module

/-- The common shift identity `eq:prod-X`, in the `Y` shear. -/
theorem X_on_y (z : V) (y : W) :
    (coupled S T).X (z,S.h z • T.e + y) =
      (S.X z,S.h (S.X z) • T.e + (T.X y + S.μ z • T.X T.e)) := by
  ext
  · rfl
  · simp only [coupled_X_apply, map_add, map_smul, S.h_X,
      RankOneSystem.μ_apply, smul_add, add_smul]
    abel

/-- The return within `C`, with explicit factor-cone parameters. -/
theorem U_on_c (hT : T.ν = 1) (z : V) (u : W) :
    (coupled S T).U (z,-S.c z • T.e + u) =
      (S.U z + T.φ u • S.e,
        -S.c (S.U z + T.φ u • S.e) • T.e + (T.U u + S.φ z • T.e)) := by
  simp only [RankOneSystem.U_apply, phi_on_c S T hT, coupled_e,
    Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
    map_add, map_smul, S.c_e, smul_eq_mul, mul_one,
    RankOneSystem.φ_apply]
  ext
  · simp [add_smul, add_assoc]
  · module

/-- Reversal in the `C` shear. -/
theorem E_on_c (hT : T.ν = 1) (z : V) (u : W) :
    (coupled S T).E (z,-S.c z • T.e + u) =
      (S.E z,-S.c (S.E z) • T.e + (T.E u + S.φ z • T.e)) := by
  simp only [coupled_E_apply, hT, one_smul, map_add, map_smul,
    T.E_e, S.c_E, RankOneSystem.φ_apply, RankOneSystem.h_apply]
  ext
  · rfl
  · module

/-- The shift of the reversed `C` state. -/
theorem XE_on_c (hT : T.ν = 1) (z : V) (u : W) :
    (coupled S T).X ((coupled S T).E (z,-S.c z • T.e + u)) =
      (S.X (S.E z),S.h (S.X (S.E z)) • T.e +
        (T.X (T.E u) + S.φ z • T.X T.e)) := by
  rw [E_on_c S T hT, X_on_c]
  simp

/-- The signed return from `Y` to `C`. -/
theorem negU_on_y (hT : T.ν = 1) (z : V) (y : W) :
    -(coupled S T).U (z,S.h z • T.e + y) =
      (-S.U z - T.φ y • S.e,
        -S.c (-S.U z - T.φ y • S.e) • T.e + (-T.U y)) := by
  have hp : (coupled S T).φ (z,S.h z • T.e + y) = S.φ z + T.φ y := by
    rw [phi_coupled S T hT, map_add, map_smul, T.φ_e, hT]
    simp
  simp only [RankOneSystem.U_apply, hp, coupled_e, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, add_zero, Prod.neg_mk, map_sub, map_neg,
    map_add, map_smul, S.c_e, smul_eq_mul, mul_one,
    RankOneSystem.φ_apply]
  ext <;> module

/-- The reversed return from `Y` to `C`. -/
theorem UE_on_y (hT : T.ν = 1) (z : V) (y : W) :
    (coupled S T).U ((coupled S T).E (z,S.h z • T.e + y)) =
      (S.U (S.E z) - T.φ y • S.e,
        -S.c (S.U (S.E z) - T.φ y • S.e) • T.e +
          (S.μ z • T.e + T.U (T.E y))) := by
  have hp : (coupled S T).φ ((coupled S T).E (z,S.h z • T.e + y)) =
      -S.φ z - T.φ y := by
    rw [(coupled S T).φ_E, phi_coupled S T hT, map_add, map_smul,
      T.φ_e, hT]
    simp only [sub_self, smul_zero]
    ring
  rw [RankOneSystem.U_apply, hp, coupled_E_apply]
  simp only [one_smul, coupled_e, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, add_zero, map_add, map_smul, T.E_e, hT, one_smul,
    map_sub, S.c_U, S.h_E, S.c_e, smul_eq_mul, mul_one]
  rw [S.U_apply, T.U_apply, S.φ_E, T.φ_E]
  simp only [RankOneSystem.φ_apply, RankOneSystem.μ_apply]
  ext <;> module


open HGM.ConeSystems

/-- The even--even product construction in `thm:products` (a).

Its cones are the two shears written in `sec:prod-even-even`; its seed,
signs and all six transitions follow from the corresponding factor data.
The only parity used algebraically is that the second factor has sign `1`.
-/
def product (hT : T.ν = 1)
    (CS : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (CT : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    EvenPaired (coupled S T).X.toLinearMap (coupled S T).U.toLinearMap
      (coupled S T).E.toLinearMap (coupled S T).e
      (coupled S T).c (coupled S T).h (coupled S T).φ where
  C := cCone S T CS.C CT.C
  Y := yCone S T CS.Y CT.Y
  seed := by
    apply (mem_cCone S T CS.C CT.C _).mpr
    exact ⟨S.e,CS.seed,T.e,CT.seed,by simp [S.c_e]⟩
  c_C := by
    intro v hv
    rcases (mem_cCone S T CS.C CT.C v).mp hv with ⟨z,hz,u,hu,rfl⟩
    rw [c_on_c]
    exact CT.c_C u hu
  phi_C := by
    intro v hv
    rcases (mem_cCone S T CS.C CT.C v).mp hv with ⟨z,hz,u,hu,rfl⟩
    rw [phi_on_c S T hT]
    exact add_nonneg (CS.phi_C z hz) (CT.phi_C u hu)
  c_Y := by
    intro v hv
    rcases (mem_yCone S T CS.Y CT.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    rw [c_on_y]
    exact add_nonneg (add_nonneg (CS.c_Y z hz) (CS.h_Y z hz)) (CT.c_Y y hy)
  h_Y := by
    intro v hv
    rcases (mem_yCone S T CS.Y CT.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    rw [h_on_y S T hT]
    exact CT.h_Y y hy
  U_C := by
    intro v hv
    rcases (mem_cCone S T CS.C CT.C v).mp hv with ⟨z,hz,u,hu,rfl⟩
    change (coupled S T).U _ ∈ _
    rw [U_on_c S T hT]
    apply (mem_cCone S T CS.C CT.C _).mpr
    exact ⟨_,CS.C.add_mem (CS.U_C z hz) (CS.C.smul_mem (CT.phi_C u hu) CS.seed),
      _,CT.C.add_mem (CT.U_C u hu) (CT.C.smul_mem (CS.phi_C z hz) CT.seed),rfl⟩
  X_C := by
    intro v hv
    rcases (mem_cCone S T CS.C CT.C v).mp hv with ⟨z,hz,u,hu,rfl⟩
    change (coupled S T).X _ ∈ _
    rw [X_on_c]
    exact (mem_yCone S T CS.Y CT.Y _).mpr ⟨_,CS.X_C z hz,_,CT.X_C u hu,rfl⟩
  XE_C := by
    intro v hv
    rcases (mem_cCone S T CS.C CT.C v).mp hv with ⟨z,hz,u,hu,rfl⟩
    change (coupled S T).X ((coupled S T).E _) ∈ _
    rw [XE_on_c S T hT]
    apply (mem_yCone S T CS.Y CT.Y _).mpr
    exact ⟨_,CS.XE_C z hz,_,CT.Y.add_mem (CT.XE_C u hu)
      (CT.Y.smul_mem (CS.phi_C z hz) (CT.X_C T.e CT.seed)),rfl⟩
  X_Y := by
    intro v hv
    rcases (mem_yCone S T CS.Y CT.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change (coupled S T).X _ ∈ _
    rw [X_on_y]
    apply (mem_yCone S T CS.Y CT.Y _).mpr
    exact ⟨_,CS.X_Y z hz,_,CT.Y.add_mem (CT.X_Y y hy)
      (CT.Y.smul_mem (add_nonneg (CS.c_Y z hz) (CS.h_Y z hz))
        (CT.X_C T.e CT.seed)),rfl⟩
  negU_Y := by
    intro v hv
    rcases (mem_yCone S T CS.Y CT.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change -(coupled S T).U _ ∈ _
    rw [negU_on_y S T hT]
    apply (mem_cCone S T CS.C CT.C _).mpr
    have hp : 0 ≤ -T.φ y := by
      simp only [RankOneSystem.φ_apply, neg_neg]
      exact add_nonneg (CT.c_Y y hy) (CT.h_Y y hy)
    refine ⟨_,?_,_,CT.negU_Y y hy,rfl⟩
    simpa only [sub_eq_add_neg, neg_smul] using
      CS.C.add_mem (CS.negU_Y z hz) (CS.C.smul_mem hp CS.seed)
  UE_Y := by
    intro v hv
    rcases (mem_yCone S T CS.Y CT.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change (coupled S T).U ((coupled S T).E _) ∈ _
    rw [UE_on_y S T hT]
    apply (mem_cCone S T CS.C CT.C _).mpr
    have hp : 0 ≤ -T.φ y := by
      simp only [RankOneSystem.φ_apply, neg_neg]
      exact add_nonneg (CT.c_Y y hy) (CT.h_Y y hy)
    refine ⟨_,?_,_,?_,rfl⟩
    · simpa only [sub_eq_add_neg, neg_smul] using
        CS.C.add_mem (CS.UE_Y z hz) (CS.C.smul_mem hp CS.seed)
    · exact CT.C.add_mem
        (CT.C.smul_mem (add_nonneg (CS.c_Y z hz) (CS.h_Y z hz)) CT.seed)
        (CT.UE_Y y hy)

end HGM.CompositionEvenEven
