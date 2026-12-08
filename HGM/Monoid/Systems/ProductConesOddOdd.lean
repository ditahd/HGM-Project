import HGM.Monoid.Systems.ProductConesBase
import Mathlib.Tactic.Module

/-!
# The sheared odd–odd product cones

The orthogonal–orthogonal case of `eq:product-cones` in Section 5 of
the new paper.  In sheared coordinates the cone containing the seed has
only the inequality `μ₂ u ≤ μ₁ z`; no complement-cone condition is added.
-/

noncomputable section
namespace HGM.ReversibleProductConesOddOdd

open HGM.ConeSystems HGM.ReversibleShear HGM.ReversibleProductCones

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

variable (S : RankOneSystem V) (T : RankOneSystem W)

/-- The exact orthogonal–orthogonal cone in `eq:product-cones`. -/
def C (Z₁ : PointedCone ℝ V) (Z₂ : PointedCone ℝ W) :
    PointedCone ℝ (V × W) where
  carrier := {x | x.1 ∈ Z₁ ∧ x.2 ∈ Z₂ ∧ T.μ x.2 ≤ S.μ x.1}
  zero_mem' := by
    exact ⟨Z₁.zero_mem, Z₂.zero_mem, by simp⟩
  add_mem' := by
    rintro x x' ⟨hz, hu, hle⟩ ⟨hz', hu', hle'⟩
    refine ⟨Z₁.add_mem hz hz', Z₂.add_mem hu hu', ?_⟩
    simpa only [Prod.fst_add, Prod.snd_add, map_add] using add_le_add hle hle'
  smul_mem' := by
    rintro ⟨a, ha⟩ x ⟨hz, hu, hle⟩
    refine ⟨Z₁.smul_mem ha hz, Z₂.smul_mem ha hu, ?_⟩
    change T.μ (a • x.2) ≤ S.μ (a • x.1)
    simpa only [map_smul, smul_eq_mul] using
      mul_le_mul_of_nonneg_left hle ha

@[simp] theorem mem_C (Z₁ : PointedCone ℝ V) (Z₂ : PointedCone ℝ W)
    (x : V × W) :
    x ∈ C S T Z₁ Z₂ ↔ x.1 ∈ Z₁ ∧ x.2 ∈ Z₂ ∧ T.μ x.2 ≤ S.μ x.1 := Iff.rfl

/-- The normal invariant-cone data of an orthogonal factor. -/
abbrev Invariant (S : RankOneSystem V) :=
  OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h

variable {S T}

private theorem mu_e (S : RankOneSystem V) (hS : S.ν = -1) : S.μ S.e = 2 := by
  rw [RankOneSystem.μ_apply, S.c_e, S.h_e, hS]
  norm_num

private theorem negU_formula (S : RankOneSystem V) (z : V) :
    -S.U z = S.μ z • S.e - z := by
  rw [S.U_apply]
  change -(z + -S.μ z • S.e) = S.μ z • S.e - z
  module

variable (A : Invariant S) (B : Invariant T)

theorem mu_nonneg {z : V} (hz : z ∈ A.Z) : 0 ≤ S.μ z :=
  add_nonneg (A.c_Z z hz) (A.h_Z z hz)

theorem phi_nonpos {z : V} (hz : z ∈ A.Z) : S.φ z ≤ 0 :=
  neg_nonpos.mpr (mu_nonneg A hz)

theorem phi_pair (hT : T.ν = -1) (z : V) (u : W) :
    (system S T).φ (z,u) = S.μ z - T.μ u := by
  rw [system_phi_apply, hT]
  simp only [RankOneSystem.φ_apply, RankOneSystem.μ_apply]
  ring

/-- Membership in the displayed odd–odd cone is exactly product membership
plus the nonnegative correction functional of `eq:product-cones`. -/
theorem mem_C_iff (hT : T.ν = -1) (Z₁ : PointedCone ℝ V)
    (Z₂ : PointedCone ℝ W) (x : V × W) :
    x ∈ C S T Z₁ Z₂ ↔
      x.1 ∈ Z₁ ∧ x.2 ∈ Z₂ ∧ 0 ≤ (system S T).φ x := by
  rcases x with ⟨z,u⟩
  rw [mem_C, phi_pair hT]
  exact and_congr_right fun _ => and_congr_right fun _ => sub_nonneg.symm

/-- The displayed cone is exactly the even-output halfspace construction. -/
theorem C_eq_evenCone (hT : T.ν = -1) (Z₁ : PointedCone ℝ V)
    (Z₂ : PointedCone ℝ W) : C S T Z₁ Z₂ = evenCone S T Z₁ Z₂ := by
  ext x
  exact mem_C_iff hT Z₁ Z₂ x

theorem mem_C_of_phi (hT : T.ν = -1) {x : V × W}
    (hz : x.1 ∈ A.Z) (hu : x.2 ∈ B.Z)
    (hphi : 0 ≤ (system S T).φ x) : x ∈ C S T A.Z B.Z :=
  (mem_C_iff hT A.Z B.Z x).mpr ⟨hz, hu, hphi⟩

theorem seed_mem (hS : S.ν = -1) (hT : T.ν = -1) :
    (system S T).e ∈ C S T A.Z B.Z := by
  rw [system_e]
  refine ⟨A.seed, B.seed, ?_⟩
  change T.μ T.e ≤ S.μ S.e
  simpa only [mu_e S hS, mu_e T hT] using (le_rfl : (2 : ℝ) ≤ 2)

theorem phi_yPoint_nonpos {z : V} {y : W} (hz : z ∈ A.Z) (hy : y ∈ B.Z) :
    (system S T).φ (yPoint S T z y) ≤ 0 := by
  rw [phi_yPoint]
  exact add_nonpos (phi_nonpos A hz) (phi_nonpos B hy)

/-- The inequality defining the new paper's cone gives the required second
coordinate of `E C` in the odd invariant cone. -/
theorem E_second_mem (hT : T.ν = -1) {z : V} {u : W}
    (hu : u ∈ B.Z) (hle : T.μ u ≤ S.μ z) :
    T.E u + S.μ z • T.e ∈ B.Z := by
  have hr : (S.μ z - T.μ u) • T.e + (-T.U u) ∈ B.Z :=
    B.Z.add_mem (B.Z.smul_mem (sub_nonneg.mpr hle) B.seed) (B.negU_Z u hu)
  have heq : T.E u + S.μ z • T.e =
      -T.E ((S.μ z - T.μ u) • T.e + (-T.U u)) := by
    rw [negU_formula]
    simp only [map_add, map_sub, map_smul, T.E_e, hT, neg_one_smul]
    module
  rw [heq]
  exact B.negE_Z _ hr

/-- The new paper's exact odd–odd cones satisfy all six even-table
transitions in the actual sheared coupled system. -/
def paired (hS : S.ν = -1) (hT : T.ν = -1) :
    EvenPaired (system S T).X.toLinearMap (system S T).U.toLinearMap
      (system S T).E.toLinearMap (system S T).e
      (system S T).c (system S T).h (system S T).φ where
  C := C S T A.Z B.Z
  Y := yCone S T A.Z B.Z
  seed := seed_mem A B hS hT
  c_C := by
    rintro ⟨z,u⟩ ⟨hz,hu,hle⟩
    simpa only [system_c_apply] using B.c_Z u hu
  phi_C := by
    rintro ⟨z,u⟩ ⟨hz,hu,hle⟩
    rw [phi_pair hT]
    exact sub_nonneg.mpr hle
  c_Y := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (mem_yCone S T A.Z B.Z x).mp hx
    rw [c_yPoint]
    exact add_nonneg (mu_nonneg A hz) (B.c_Z y hy)
  h_Y := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (mem_yCone S T A.Z B.Z x).mp hx
    rw [h_yPoint]
    exact B.h_Z y hy
  U_C := by
    intro x hx
    have hφ := ((mem_C_iff hT A.Z B.Z x).mp hx).2.2
    change (system S T).U x ∈ C S T A.Z B.Z
    rw [RankOneSystem.U_apply]
    exact (C S T A.Z B.Z).add_mem hx
      ((C S T A.Z B.Z).smul_mem hφ (seed_mem A B hS hT))
  X_C := by
    rintro ⟨z,u⟩ ⟨hz,hu,hle⟩
    change (system S T).X (z,u) ∈ yCone S T A.Z B.Z
    rw [system_X_apply, mem_yCone]
    exact ⟨S.X z, A.X_Z z hz, T.X u, B.X_Z u hu, rfl⟩
  XE_C := by
    rintro ⟨z,u⟩ ⟨hz,hu,hle⟩
    change (system S T).X ((system S T).E (z,u)) ∈ yCone S T A.Z B.Z
    rw [system_E_apply]
    simp only [hT, neg_one_mul, neg_smul, one_smul, sub_neg_eq_add]
    rw [system_X_apply, mem_yCone]
    exact ⟨S.X (-S.E z), A.X_Z _ (A.negE_Z z hz),
      T.X (T.E u + S.μ z • T.e), B.X_Z _ (E_second_mem B hT hu hle), rfl⟩
  X_Y := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (mem_yCone S T A.Z B.Z x).mp hx
    change (system S T).X (z,y + S.μ z • T.e) ∈ yCone S T A.Z B.Z
    rw [system_X_apply, mem_yCone]
    refine ⟨S.X z, A.X_Z z hz, T.X y + S.μ z • T.X T.e,
      B.Z.add_mem (B.X_Z y hy)
        (B.Z.smul_mem (mu_nonneg A hz) (B.X_Z T.e B.seed)), ?_⟩
    simp only [yPoint, map_add, map_smul]
  negU_Y := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (mem_yCone S T A.Z B.Z x).mp hx
    have hφ : 0 ≤ (system S T).φ (-(system S T).U (yPoint S T z y)) := by
      simpa only [map_neg, RankOneSystem.φ_U, system_ν, hS, hT,
        neg_one_mul, neg_neg, one_mul] using
        neg_nonneg.mpr (phi_yPoint_nonpos A B hz hy)
    change -(system S T).U (yPoint S T z y) ∈ C S T A.Z B.Z
    refine mem_C_of_phi A B hT ?_ ?_ hφ
    · rw [negU_yPoint]
      change -S.U z - T.φ y • S.e ∈ A.Z
      simpa only [sub_eq_add_neg, neg_smul] using
        A.Z.add_mem (A.negU_Z z hz)
          (A.Z.smul_mem (neg_nonneg.mpr (phi_nonpos B hy)) A.seed)
    · rw [negU_yPoint]
      exact B.negU_Z y hy
  UE_Y := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (mem_yCone S T A.Z B.Z x).mp hx
    have hφ : 0 ≤ (system S T).φ
        ((system S T).U ((system S T).E (yPoint S T z y))) := by
      simpa only [RankOneSystem.φ_U, RankOneSystem.φ_E, system_ν, hS, hT,
        neg_one_mul, neg_neg, one_mul] using
        neg_nonneg.mpr (phi_yPoint_nonpos A B hz hy)
    change (system S T).U ((system S T).E (yPoint S T z y)) ∈ C S T A.Z B.Z
    refine mem_C_of_phi A B hT ?_ ?_ hφ
    · rw [UE_yPoint]
      change T.ν • S.E z + (S.μ z - T.φ y) • S.e ∈ A.Z
      rw [hT, neg_one_smul]
      exact A.Z.add_mem (A.negE_Z z hz)
        (A.Z.smul_mem (by linarith [mu_nonneg A hz, phi_nonpos B hy]) A.seed)
    · rw [UE_yPoint]
      change T.U (T.E y) + S.μ z • T.e ∈ B.Z
      have hUE : T.U (T.E y) ∈ B.Z := by
        simpa only [map_neg, neg_neg] using B.negU_Z _ (B.negE_Z y hy)
      exact B.Z.add_mem hUE (B.Z.smul_mem (mu_nonneg A hz) B.seed)

@[simp] theorem paired_C (hS : S.ν = -1) (hT : T.ν = -1) :
    (paired A B hS hT).C = C S T A.Z B.Z := rfl

@[simp] theorem paired_Y (hS : S.ν = -1) (hT : T.ν = -1) :
    (paired A B hS hT).Y = yCone S T A.Z B.Z := rfl

theorem paired_C_eq_evenCone (hS : S.ν = -1) (hT : T.ν = -1) :
    (paired A B hS hT).C = evenCone S T A.Z B.Z :=
  C_eq_evenCone hT A.Z B.Z

end HGM.ReversibleProductConesOddOdd
