import HGM.Core.Reversible.Coupled
import HGM.Core.Reversible.ConeSystems
import Mathlib.Tactic.Module

/-!
# The odd–odd product cone construction

The cones and transitions in the proof of Theorem `thm:products` (a),
subsection `sec:prod-odd-odd` of Part I.  The hypotheses on the two
factor cones are precisely the invariant-cone conclusions used there.
-/

noncomputable section
namespace HGM.CompositionOddOdd

open HGM.Coupled HGM.ConeSystems

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

variable (S : RankOneSystem V) (T : RankOneSystem W)

/-- The product C-cone, including both extra inequalities of the odd–odd case. -/
def C (Z₁ : PointedCone ℝ V) (Z₂ : PointedCone ℝ W) :
    PointedCone ℝ (V × W) where
  carrier := {x | ∃ z ∈ Z₁, ∃ u ∈ Z₂,
    T.μ u ≤ S.μ z ∧ S.μ z • T.e - u ∈ Z₂ ∧
      x = (z, -S.c z • T.e + u)}
  zero_mem' := by
    refine ⟨0, Z₁.zero_mem, 0, Z₂.zero_mem, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp; rfl
  add_mem' := by
    rintro x x' ⟨z, hz, u, hu, hle, hr, rfl⟩
      ⟨z', hz', u', hu', hle', hr', rfl⟩
    refine ⟨z + z', Z₁.add_mem hz hz', u + u', Z₂.add_mem hu hu',
      ?_, ?_, ?_⟩
    · simpa only [map_add] using add_le_add hle hle'
    · convert Z₂.add_mem hr hr' using 1
      simp only [map_add, add_smul]
      abel
    · ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add_rev,
        add_smul]; abel
  smul_mem' := by
    rintro ⟨a, ha⟩ x ⟨z, hz, u, hu, hle, hr, rfl⟩
    refine ⟨a • z, Z₁.smul_mem ha hz, a • u, Z₂.smul_mem ha hu, ?_, ?_, ?_⟩
    · simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left hle ha
    · convert Z₂.smul_mem ha hr using 1
      simp only [map_smul, smul_eq_mul, smul_sub, smul_smul]
    · ext <;> simp [smul_add, smul_smul]

/-- The product Y-cone in `sec:prod-odd-odd`. -/
def Y (Z₁ : PointedCone ℝ V) (Z₂ : PointedCone ℝ W) :
    PointedCone ℝ (V × W) where
  carrier := {x | ∃ z ∈ Z₁, ∃ y ∈ Z₂, x = (z, S.h z • T.e + y)}
  zero_mem' := by
    refine ⟨0, Z₁.zero_mem, 0, Z₂.zero_mem, ?_⟩
    simp; rfl
  add_mem' := by
    rintro x x' ⟨z, hz, y, hy, rfl⟩ ⟨z', hz', y', hy', rfl⟩
    refine ⟨z + z', Z₁.add_mem hz hz', y + y', Z₂.add_mem hy hy', ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  smul_mem' := by
    rintro ⟨a, ha⟩ x ⟨z, hz, y, hy, rfl⟩
    refine ⟨a • z, Z₁.smul_mem ha hz, a • y, Z₂.smul_mem ha hy, ?_⟩
    ext <;> simp [smul_add, smul_smul]

variable {S T}

private theorem mu_e (S : RankOneSystem V) (hS : S.ν = -1) : S.μ S.e = 2 := by
  rw [RankOneSystem.μ_apply, S.c_e, S.h_e, hS]
  norm_num

private theorem c_negE (S : RankOneSystem V) (z : V) :
    S.c (-S.E z) = S.h z := by
  simp only [map_neg, S.c_E, neg_neg]; rfl

private theorem mu_negE (S : RankOneSystem V) (z : V) :
    S.μ (-S.E z) = S.μ z := by
  simp only [map_neg, RankOneSystem.μ_apply, S.c_E, S.h_E]
  simp only [← RankOneSystem.h_apply]; ring

private theorem mu_negU (S : RankOneSystem V) (hS : S.ν = -1) (z : V) :
    S.μ (-S.U z) = S.μ z := by
  simp only [map_neg, RankOneSystem.μ_apply, S.U_apply, map_add,
    map_smul, smul_eq_mul, S.c_e, S.h_e, RankOneSystem.φ_apply, hS]
  ring

private theorem negU_formula (S : RankOneSystem V) (z : V) :
    -S.U z = S.μ z • S.e - z := by
  rw [S.U_apply]
  change -(z + -S.μ z • S.e) = S.μ z • S.e - z
  module

private theorem coupled_h (hT : T.ν = -1) (z : V) (w : W) :
    (coupled S T).h (z,w) = -S.h z + T.h w := by
  rw [(coupled S T).h_eq_neg_c_E]
  simp only [coupled_E_apply, coupled_c_apply, hT, neg_one_smul,
    map_neg, S.c_E, T.c_E, ← RankOneSystem.h_apply]
  ring

private theorem phi_Cpair (hT : T.ν = -1) (z : V) (u : W) :
    (coupled S T).φ (z, -S.c z • T.e + u) = S.μ z - T.μ u := by
  rw [RankOneSystem.φ_apply, coupled_h hT]
  simp only [coupled_c_apply, map_add, map_smul, smul_eq_mul, T.c_e,
    T.h_e, hT, RankOneSystem.μ_apply]
  ring

private theorem phi_Ypair (hT : T.ν = -1) (z : V) (y : W) :
    (coupled S T).φ (z, S.h z • T.e + y) = -S.μ z - T.μ y := by
  rw [RankOneSystem.φ_apply, coupled_h hT]
  simp only [coupled_c_apply, map_add, map_smul, smul_eq_mul, T.c_e,
    T.h_e, hT, RankOneSystem.μ_apply]
  ring

private theorem shift_Cpair (z : V) (u : W) :
    (coupled S T).X (z, -S.c z • T.e + u) =
      (S.X z, S.h (S.X z) • T.e + T.X u) := by
  ext
  · rfl
  · simp only [coupled_X_apply, map_add, map_neg, map_smul, RankOneSystem.h_X,
      smul_add, neg_smul]
    abel

private theorem shift_Ypair (z : V) (y : W) :
    (coupled S T).X (z, S.h z • T.e + y) =
      (S.X z, S.h (S.X z) • T.e + (T.X y + S.μ z • T.X T.e)) := by
  ext
  · rfl
  · simp only [coupled_X_apply, map_add, map_smul, RankOneSystem.h_X,
      RankOneSystem.μ_apply, smul_add, add_smul]
    abel

/-- The normal odd invariant-cone hypotheses used by the construction. -/
abbrev Invariant (S : RankOneSystem V) :=
  OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h

variable (A : Invariant S) (B : Invariant T)

private theorem mu_nonneg {z : V} (hz : z ∈ A.Z) : 0 ≤ S.μ z :=
  add_nonneg (A.c_Z z hz) (A.h_Z z hz)

/-- The exact odd–odd cones form an even paired cone system. -/
def paired (hS : S.ν = -1) (hT : T.ν = -1) :
    EvenPaired (coupled S T).X.toLinearMap (coupled S T).U.toLinearMap
      (coupled S T).E.toLinearMap (coupled S T).e
      (coupled S T).c (coupled S T).h (coupled S T).φ where
  C := C S T A.Z B.Z
  Y := Y S T A.Z B.Z
  seed := by
    refine ⟨S.e, A.seed, T.e, B.seed, ?_, ?_, ?_⟩
    · simp [mu_e S hS, mu_e T hT]
    · convert B.seed using 1
      rw [mu_e S hS]
      module
    · simp [S.c_e]
  c_C := by
    rintro x ⟨z, hz, u, hu, hle, hr, rfl⟩
    simpa [T.c_e] using B.c_Z u hu
  phi_C := by
    rintro x ⟨z, hz, u, hu, hle, hr, rfl⟩
    rw [phi_Cpair hT]
    exact sub_nonneg.mpr hle
  c_Y := by
    rintro x ⟨z, hz, y, hy, rfl⟩
    have hzμ := mu_nonneg A hz
    have hyc := B.c_Z y hy
    simp only [coupled_c_apply, map_add, map_smul, T.c_e, smul_eq_mul, mul_one]
    change 0 ≤ S.c z + (S.h z + T.c y)
    simp only [RankOneSystem.μ_apply] at hzμ
    linarith [hzμ]
  h_Y := by
    rintro x ⟨z, hz, y, hy, rfl⟩
    rw [coupled_h hT]
    simp only [map_add, map_smul, smul_eq_mul, T.h_e, hT]
    linarith [B.h_Z y hy]
  U_C := by
    rintro x ⟨z, hz, u, hu, hle, hr, rfl⟩
    let s := S.μ z - T.μ u
    have hs : 0 ≤ s := sub_nonneg.mpr hle
    have hz' := A.Z.add_mem hz (A.Z.smul_mem hs A.seed)
    have hu' := B.Z.add_mem hu (B.Z.smul_mem hs B.seed)
    refine ⟨z + s • S.e, hz', u + s • T.e, hu', ?_, ?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul, mu_e S hS, mu_e T hT]
      linarith
    · convert B.Z.add_mem hr (B.Z.smul_mem hs B.seed) using 1
      simp only [map_add, map_smul, smul_eq_mul, mu_e S hS]
      module
    · change (coupled S T).U _ = _
      rw [RankOneSystem.U_apply, phi_Cpair hT]
      ext <;> simp only [coupled_e, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_zero, add_zero, map_add, map_smul, S.c_e,
        smul_eq_mul, mul_one]
      · rfl
      · module
  X_C := by
    rintro x ⟨z, hz, u, hu, hle, hr, rfl⟩
    rw [show (coupled S T).X.toLinearMap _ = (coupled S T).X _ from rfl,
      shift_Cpair]
    exact ⟨S.X z, A.X_Z z hz, T.X u, B.X_Z u hu, rfl⟩
  XE_C := by
    rintro x ⟨z, hz, u, hu, hle, hr, rfl⟩
    have hzbar := A.negE_Z z hz
    have hubar := B.negE_Z (S.μ z • T.e - u) hr
    have hE : (coupled S T).E (z, -S.c z • T.e + u) =
        (-S.E z, -S.c (-S.E z) • T.e + -T.E (S.μ z • T.e - u)) := by
      ext
      · simp [hT]
      · simp only [coupled_E_apply, map_add, map_sub, map_smul, T.E_e,
          hT, neg_one_smul, c_negE, RankOneSystem.μ_apply]
        module
    change (coupled S T).X ((coupled S T).E _) ∈ Y S T A.Z B.Z
    rw [hE, shift_Cpair]
    exact ⟨S.X (-S.E z), A.X_Z _ hzbar,
      T.X (-T.E (S.μ z • T.e - u)), B.X_Z _ hubar, rfl⟩
  X_Y := by
    rintro x ⟨z, hz, y, hy, rfl⟩
    change (coupled S T).X _ ∈ Y S T A.Z B.Z
    rw [shift_Ypair]
    exact ⟨S.X z, A.X_Z z hz, T.X y + S.μ z • T.X T.e,
      B.Z.add_mem (B.X_Z y hy)
        (B.Z.smul_mem (mu_nonneg A hz) (B.X_Z T.e B.seed)), rfl⟩
  negU_Y := by
    rintro x ⟨z, hz, y, hy, rfl⟩
    have hmz := mu_nonneg A hz
    have hmy := mu_nonneg B hy
    let z' := -S.U z + T.μ y • S.e
    let u := -T.U y
    have hz' : z' ∈ A.Z := A.Z.add_mem (A.negU_Z z hz) (A.Z.smul_mem hmy A.seed)
    have hu : u ∈ B.Z := B.negU_Z y hy
    have hc : S.c z' = S.h z + T.μ y := by
      simp only [z', map_add, map_neg, S.c_U, map_smul, S.c_e, smul_eq_mul, mul_one, neg_neg]
    have hm : S.μ z' = S.μ z + 2 * T.μ y := by
      simp only [z']; rw [map_add, mu_negU S hS, map_smul, mu_e S hS, smul_eq_mul]; ring
    refine ⟨z', hz', u, hu, ?_, ?_, ?_⟩
    · simp only [u]; rw [mu_negU T hT, hm]; linarith
    · have hr : S.μ z' • T.e - u = (S.μ z + T.μ y) • T.e + y := by
        simp only [u]; rw [negU_formula, hm]; module
      rw [hr]
      exact B.Z.add_mem (B.Z.smul_mem (add_nonneg hmz hmy) B.seed) hy
    · change -(coupled S T).U _ = _
      rw [RankOneSystem.U_apply, phi_Ypair hT]
      ext
      · simp only [z']; rw [negU_formula]; simp only [coupled_e, Prod.fst_add,
          Prod.smul_fst, Prod.fst_neg]; module
      · simp only [coupled_e, Prod.snd_neg, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
        simp only [u]; rw [negU_formula, hc]; module
  UE_Y := by
    rintro x ⟨z, hz, y, hy, rfl⟩
    have hmz := mu_nonneg A hz
    have hmy := mu_nonneg B hy
    let s := S.μ z + T.μ y
    have hs : 0 ≤ s := add_nonneg hmz hmy
    let z' := -S.E z + s • S.e
    let u := T.E y + s • T.e
    have hz' : z' ∈ A.Z := A.Z.add_mem (A.negE_Z z hz) (A.Z.smul_mem hs A.seed)
    have hu : u ∈ B.Z := by
      have heq : u = -T.U (-T.E y) + S.μ z • T.e := by
        simp only [u, s]; rw [negU_formula, mu_negE]; module
      rw [heq]
      exact B.Z.add_mem (B.negU_Z _ (B.negE_Z y hy)) (B.Z.smul_mem hmz B.seed)
    have hc : S.c z' = S.h z + s := by
      simp only [z', map_add, map_smul, S.c_e, smul_eq_mul, mul_one, c_negE]
    have hm : S.μ z' = S.μ z + 2 * s := by
      simp only [z']; rw [map_add, mu_negE, map_smul, mu_e S hS, smul_eq_mul]; ring
    have hmu : T.μ u = 2 * S.μ z + T.μ y := by
      simp only [u]; rw [map_add, map_smul, mu_e T hT, smul_eq_mul]
      have he : T.μ (T.E y) = -T.μ y := by
        have hh := mu_negE T y
        rw [map_neg] at hh
        linarith
      rw [he]; simp only [s]; ring
    refine ⟨z', hz', u, hu, ?_, ?_, ?_⟩
    · rw [hmu, hm]; simp only [s]; linarith
    · have hr : S.μ z' • T.e - u = (2 * S.μ z + T.μ y) • T.e + -T.E y := by
        simp only [u]; rw [hm]; simp only [s]; module
      rw [hr]
      exact B.Z.add_mem (B.Z.smul_mem (by linarith) B.seed) (B.negE_Z y hy)
    · change (coupled S T).U ((coupled S T).E _) = _
      rw [RankOneSystem.U_apply, RankOneSystem.φ_E, phi_Ypair hT]
      ext
      · simp only [coupled_E_apply, coupled_e, hT, neg_one_smul,
          Prod.fst_add, Prod.smul_fst]
        change -S.E z + -(-S.μ z - T.μ y) • S.e = z'
        simp only [z', s]; module
      · simp only [coupled_E_apply, coupled_e, Prod.snd_add, Prod.smul_snd,
          smul_zero, add_zero, map_add, map_smul, T.E_e, hT, neg_one_smul]
        simp only [u]; rw [hc]; module

end HGM.CompositionOddOdd
