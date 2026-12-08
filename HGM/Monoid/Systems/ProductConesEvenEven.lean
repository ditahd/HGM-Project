import HGM.Monoid.Systems.ProductConesBase
import Mathlib.Tactic.Module

/-!
# The even–even product in the paper's sheared coordinates

For two even paired tables the half-space in `eq:product-cones` already
contains the whole product of the two seed cones.  The construction below
uses that product and proves its equality with the prescribed half-space
cone.  Its auxiliary cone is the endpoint slice in the same equation.
-/

namespace HGM.ReversibleProductCones.EvenEven

open HGM.ConeSystems HGM.ReversibleShear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

variable (S : RankOneSystem V) (T : RankOneSystem W)

/-- A shift of a product-cone point is already in endpoint-slice form. -/
theorem X_on_product (z : V) (u : W) :
    (system S T).X (z,u) = yPoint S T (S.X z) (T.X u) :=
  system_X_apply S T z u

/-- The auxiliary shift is the sum of a factor shift and a nonnegative
multiple of the shifted second seed. -/
theorem X_on_yPoint (z : V) (y : W) :
    (system S T).X (yPoint S T z y) =
      yPoint S T (S.X z) (T.X y + S.μ z • T.X T.e) := by
  simp only [yPoint, system_X_apply, map_add, map_smul]

/-- Reversal followed by a shift, for even second-factor parity. -/
theorem XE_on_product (hT : T.ν = 1) (z : V) (u : W) :
    (system S T).X ((system S T).E (z,u)) =
      yPoint S T (S.X (S.E z))
        (T.X (T.E u) + S.φ z • T.X T.e) := by
  rw [system_E_apply, hT, one_smul, one_mul, system_X_apply]
  simp only [yPoint, map_sub, map_smul, RankOneSystem.φ_apply,
    RankOneSystem.μ_apply]
  ext <;> dsimp only; module

/-- The source return formula, expressed using the even factor return. -/
theorem UE_on_yPoint (hT : T.ν = 1) (z : V) (y : W) :
    (system S T).U ((system S T).E (yPoint S T z y)) =
      (S.U (S.E z) - T.φ y • S.e,
        T.U (T.E y) + S.μ z • T.e) := by
  rw [UE_yPoint, hT, one_smul]
  simp only [S.U_apply, S.φ_E, RankOneSystem.φ_apply, RankOneSystem.μ_apply]
  ext <;> dsimp only; module

/-- The paired certificate for two even factors, with the exact new
endpoint auxiliary cone and the product seed cone. -/
def product (hT : T.ν = 1)
    (A : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    EvenPaired (system S T).X.toLinearMap (system S T).U.toLinearMap
      (system S T).E.toLinearMap (system S T).e
      (system S T).c (system S T).h (system S T).φ where
  C := A.C.prod B.C
  Y := yCone S T A.Y B.Y
  seed := by
    rw [system_e]
    exact ⟨A.seed, B.seed⟩
  c_C := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    rw [system_c_apply]
    exact B.c_C u hu
  phi_C := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    rw [system_phi_apply, hT, one_mul]
    exact add_nonneg (A.phi_C z hz) (B.phi_C u hu)
  c_Y := by
    intro v hv
    rcases (mem_yCone S T A.Y B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    rw [c_yPoint]
    exact add_nonneg (add_nonneg (A.c_Y z hz) (A.h_Y z hz)) (B.c_Y y hy)
  h_Y := by
    intro v hv
    rcases (mem_yCone S T A.Y B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    rw [h_yPoint]
    exact B.h_Y y hy
  U_C := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    change (system S T).U (z,u) ∈ A.C.prod B.C
    rw [(system S T).U_apply, system_e, system_phi_apply, hT, one_mul]
    exact ⟨A.C.add_mem hz (A.C.smul_mem
      (add_nonneg (A.phi_C z hz) (B.phi_C u hu)) A.seed),
      B.C.add_mem hu (B.C.smul_mem
        (add_nonneg (A.phi_C z hz) (B.phi_C u hu)) B.seed)⟩
  X_C := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    change (system S T).X (z,u) ∈ _
    rw [X_on_product]
    exact (mem_yCone S T A.Y B.Y _).mpr
      ⟨_,A.X_C z hz,_,B.X_C u hu,rfl⟩
  XE_C := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    change (system S T).X ((system S T).E (z,u)) ∈ _
    rw [XE_on_product S T hT]
    exact (mem_yCone S T A.Y B.Y _).mpr
      ⟨_,A.XE_C z hz,_,B.Y.add_mem (B.XE_C u hu)
        (B.Y.smul_mem (A.phi_C z hz) (B.X_C T.e B.seed)),rfl⟩
  X_Y := by
    intro v hv
    rcases (mem_yCone S T A.Y B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change (system S T).X _ ∈ _
    rw [X_on_yPoint]
    exact (mem_yCone S T A.Y B.Y _).mpr
      ⟨_,A.X_Y z hz,_,B.Y.add_mem (B.X_Y y hy)
        (B.Y.smul_mem (add_nonneg (A.c_Y z hz) (A.h_Y z hz))
          (B.X_C T.e B.seed)),rfl⟩
  negU_Y := by
    intro v hv
    rcases (mem_yCone S T A.Y B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change -(system S T).U _ ∈ _
    rw [negU_yPoint]
    have hp : 0 ≤ -T.φ y := by
      simp only [RankOneSystem.φ_apply, neg_neg]
      exact add_nonneg (B.c_Y y hy) (B.h_Y y hy)
    refine ⟨?_, B.negU_Y y hy⟩
    simpa only [sub_eq_add_neg, neg_smul] using
      A.C.add_mem (A.negU_Y z hz) (A.C.smul_mem hp A.seed)
  UE_Y := by
    intro v hv
    rcases (mem_yCone S T A.Y B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change (system S T).U ((system S T).E _) ∈ _
    rw [UE_on_yPoint S T hT]
    have hp : 0 ≤ -T.φ y := by
      simp only [RankOneSystem.φ_apply, neg_neg]
      exact add_nonneg (B.c_Y y hy) (B.h_Y y hy)
    constructor
    · simpa only [sub_eq_add_neg, neg_smul] using
        A.C.add_mem (A.UE_Y z hz) (A.C.smul_mem hp A.seed)
    · exact B.C.add_mem (B.UE_Y y hy)
        (B.C.smul_mem (add_nonneg (A.c_Y z hz) (A.h_Y z hz)) B.seed)

@[simp] theorem product_C (hT : T.ν = 1)
    (A : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    (product S T hT A B).C = A.C.prod B.C := rfl

@[simp] theorem product_Y (hT : T.ν = 1)
    (A : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    (product S T hT A B).Y = yCone S T A.Y B.Y := rfl

/-- In the even–even case the paper's half-space constraint is automatic
on the product cone. Thus the constructed certificate has exactly the
seed cone prescribed in `eq:product-cones`. -/
theorem product_C_eq_evenCone (hT : T.ν = 1)
    (A : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    (product S T hT A B).C = evenCone S T A.C B.C := by
  ext v
  constructor
  · intro hv
    exact ⟨hv.1, hv.2, (product S T hT A B).phi_C v hv⟩
  · intro hv
    exact ⟨hv.1, hv.2.1⟩

/-- The parity of the resulting paired table. -/
theorem product_even (hS : S.ν = 1) (hT : T.ν = 1) :
    (system S T).ν = 1 := by simp [hS,hT]

end HGM.ReversibleProductCones.EvenEven
