import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The upper half-space chart for the ambient form of Theorem 8.2

Each future positive ray has representatives at last coordinate one and at
Lorentz norm one. The second normalization gives the distance on the first.
-/

noncomputable section

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ}

abbrev Upper (N : ℕ) := {x : EuclideanSpace ℝ (Fin N) × ℝ // 0 < x.2}

abbrev Sheet (N : ℕ) := {v : HatR N // Q2R N v v = 1 ∧ 0 < v.2.2}

/-- The representative at last coordinate one, also defined at height zero. -/
def ray (x : EuclideanSpace ℝ (Fin N) × ℝ) : HatR N :=
  (inner ℝ x.1 x.1 + x.2 ^ 2, x.1, 1)

@[simp] theorem ray_zero (y : EuclideanSpace ℝ (Fin N)) : ray (y, 0) = bdryHat y := by
  simp [ray, bdryHat]

theorem ray_self (x : EuclideanSpace ℝ (Fin N) × ℝ) :
    Q2R N (ray x) (ray x) = x.2 ^ 2 := by
  simp only [ray, Q2R_apply]
  ring

theorem sheet_ext {x y : Sheet N} (hu : x.val.2.1 = y.val.2.1)
    (ht : x.val.2.2 = y.val.2.2) : x = y := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext hu ht))
  have h := x.property.1.trans y.property.1.symm
  rw [Q2R_apply, Q2R_apply, hu, ht] at h
  apply mul_right_cancel₀ y.property.2.ne'
  linarith

/-- Unit normalization of the upper half-space chart. -/
def chart (N : ℕ) : Upper N ≃ Sheet N where
  toFun x := ⟨x.val.2⁻¹ • ray x.val, by
    rw [map_smul, map_smul, LinearMap.smul_apply, ray_self, smul_eq_mul, smul_eq_mul]
    field_simp [x.property.ne'], by
    change 0 < x.val.2⁻¹ * 1
    exact mul_pos (inv_pos.mpr x.property) zero_lt_one⟩
  invFun v := ⟨(v.val.2.2⁻¹ • v.val.2.1, v.val.2.2⁻¹), inv_pos.mpr v.property.2⟩
  left_inv x := by
    apply Subtype.ext
    change ((x.val.2⁻¹ * 1)⁻¹ • x.val.2⁻¹ • x.val.1, (x.val.2⁻¹ * 1)⁻¹) = x.val
    simp [smul_smul, x.property.ne']
  right_inv v := by
    apply sheet_ext
    · change v.val.2.2⁻¹⁻¹ • v.val.2.2⁻¹ • v.val.2.1 = v.val.2.1
      simp [smul_smul, v.property.2.ne']
    · change v.val.2.2⁻¹⁻¹ * 1 = v.val.2.2
      simp

theorem chart_val (x : Upper N) : (chart N x).val = x.val.2⁻¹ • ray x.val := rfl

/-- The chord formula for the hyperbolic cosine of distance. -/
theorem chart_pair (x y : Upper N) :
    Q2R N (chart N x).val (chart N y).val =
      1 + (‖x.val.1 - y.val.1‖ ^ 2 + (x.val.2 - y.val.2) ^ 2) / (2 * x.val.2 * y.val.2) := by
  rw [chart_val, chart_val, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, ← real_inner_self_eq_norm_sq]
  simp only [ray, Q2R_apply, inner_sub_left, inner_sub_right, real_inner_comm y.val.1 x.val.1]
  field_simp [x.property.ne', y.property.ne']
  ring

theorem one_le_pair (x y : Sheet N) : 1 ≤ Q2R N x.val y.val := by
  obtain ⟨x, rfl⟩ := (chart N).surjective x
  obtain ⟨y, rfl⟩ := (chart N).surjective y
  rw [chart_pair]
  have hx := x.property
  have hy := y.property
  exact le_add_of_nonneg_right (by positivity)

theorem pair_eq_one_iff (x y : Sheet N) : Q2R N x.val y.val = 1 ↔ x = y := by
  refine ⟨?_, fun h => h ▸ y.property.1⟩
  obtain ⟨x, rfl⟩ := (chart N).surjective x
  obtain ⟨y, rfl⟩ := (chart N).surjective y
  rw [chart_pair]
  intro h
  field_simp [x.property.ne', y.property.ne'] at h
  apply congrArg (chart N)
  apply Subtype.ext
  apply Prod.ext
  · exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg (x.val.2 - y.val.2)]))
  · nlinarith [sq_nonneg ‖x.val.1 - y.val.1‖]

def distance (x y : Sheet N) : ℝ := Real.arcosh (Q2R N x.val y.val)

def upperDistance (x y : Upper N) : ℝ := distance (chart N x) (chart N y)

def slice (V : Submodule ℝ (HatR N)) : Set (Upper N) := {x | (chart N x).val ∈ V}

theorem mem_slice (V : Submodule ℝ (HatR N)) (x : Upper N) :
    x ∈ slice V ↔ ray x.val ∈ V :=
  V.smul_mem_iff (inv_ne_zero x.property.ne')

end HGM.Lorentzian.HalfSpace
