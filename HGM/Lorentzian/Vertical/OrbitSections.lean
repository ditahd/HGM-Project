import HGM.Lorentzian.Vertical.SectionBoundary
import HGM.Lorentzian.Vertical.AmbientOrbit
import HGM.Lorentzian.Vertical.HemisphereGraph

/-!
# Upper half-space actions and sections in Theorem 8.2

The chart intertwines both generators. Invariance and the intrinsic
distance therefore descend from the ambient representation.
-/

noncomputable section

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ} (D : VerticalRealization.Data N)

/-- The affine screw motion preserves height. -/
def upperX : Upper N ≃ Upper N where
  toFun x := ⟨(D.R x.val.1 + D.β, x.val.2), x.property⟩
  invFun x := ⟨(D.R.symm (x.val.1 - D.β), x.val.2), x.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

theorem chart_upperX (x : Upper N) :
    (chart N (upperX D x)).val = XHatR D.R D.hR D.β (chart N x).val := by
  rw [chart_val, chart_val, map_smul]
  change x.val.2⁻¹ • ray (D.R x.val.1 + D.β, x.val.2) = _
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [ray, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      inner_add_left, inner_add_right, D.hR, real_inner_comm (D.R x.val.1) D.β]
    ring
  · simp [ray, XHatR]

private theorem first_pos (x : Sheet N) : 0 < x.val.1 := by
  have h := x.property.1
  rw [Q2R_apply] at h
  have h' : 0 ≤ inner ℝ x.val.2.1 x.val.2.1 := real_inner_self_nonneg
  exact pos_of_mul_pos_left (by linarith : 0 < x.val.1 * x.val.2.2) x.property.2.le

private def sheetJ (x : Sheet N) : Sheet N :=
  ⟨JHatR N x.val, (JHatR_isom _ _).trans x.property.1, half_pos (first_pos x)⟩

private theorem sheetJ_inv : Function.Involutive (@sheetJ N) :=
  fun x => Subtype.ext ((JHatR N).symm_apply_apply x.val)

/-- Central symmetry followed by inversion of squared radius two. -/
def upperJ (N : ℕ) : Upper N ≃ Upper N :=
  ((chart N).trans ⟨sheetJ, sheetJ, sheetJ_inv, sheetJ_inv⟩).trans (chart N).symm

theorem chart_upperJ (x : Upper N) : (chart N (upperJ N x)).val = JHatR N (chart N x).val :=
  congrArg Subtype.val ((chart N).apply_symm_apply (sheetJ (chart N x)))

theorem upperJ_apply (x : Upper N) :
    (upperJ N x).val =
      ((-2 / (‖x.val.1‖ ^ 2 + x.val.2 ^ 2)) • x.val.1,
        2 * x.val.2 / (‖x.val.1‖ ^ 2 + x.val.2 ^ 2)) := by
  rw [← real_inner_self_eq_norm_sq]
  let a := inner ℝ x.val.1 x.val.1 + x.val.2 ^ 2
  have ha : 0 < a := add_pos_of_nonneg_of_pos real_inner_self_nonneg (sq_pos_of_pos x.property)
  change ((x.val.2⁻¹ * a / 2)⁻¹ • -(x.val.2⁻¹ • x.val.1), (x.val.2⁻¹ * a / 2)⁻¹) =
    ((-2 / a) • x.val.1, 2 * x.val.2 / a)
  rw [← neg_smul, smul_smul]
  have h : (x.val.2⁻¹ * a / 2)⁻¹ = 2 * x.val.2 / a := by
    field_simp [ha.ne', x.property.ne']
  rw [h, show 2 * x.val.2 / a * -x.val.2⁻¹ = -2 / a by
    field_simp [ha.ne', x.property.ne']]

theorem upperX_distance (x y : Upper N) :
    upperDistance (upperX D x) (upperX D y) = upperDistance x y := by
  simp only [upperDistance, distance, chart_upperX, XHatR_isom]

theorem upperJ_distance (x y : Upper N) :
    upperDistance (upperJ N x) (upperJ N y) = upperDistance x y := by
  simp only [upperDistance, distance, chart_upperJ, JHatR_isom]

theorem upperX_mem_orbit (x : Upper N) :
    upperX D x ∈ slice D.orbitSpan ↔ x ∈ slice D.orbitSpan := by
  change (chart N (upperX D x)).val ∈ D.orbitSpan ↔ (chart N x).val ∈ D.orbitSpan
  rw [chart_upperX]
  constructor
  · intro h
    simpa only [zpow_neg_one, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply] using
      D.orbitSpan_X (-1) h
  · intro h
    simpa only [zpow_one] using D.orbitSpan_X 1 h

theorem upperJ_mem_orbit (x : Upper N) :
    upperJ N x ∈ slice D.orbitSpan ↔ x ∈ slice D.orbitSpan := by
  change (chart N (upperJ N x)).val ∈ D.orbitSpan ↔ (chart N x).val ∈ D.orbitSpan
  rw [chart_upperJ]
  refine ⟨fun h => ?_, D.orbitSpan_J⟩
  have h' : (JHatR N).symm (JHatR N (chart N x).val) ∈ D.orbitSpan := D.orbitSpan_J h
  rwa [LinearEquiv.symm_apply_apply] at h'

theorem vertical_section (hV : D.orbitSpan = D.V) :
    slice D.orbitSpan = {x | x.val.1 ∈ D.S} ∧
      finiteBoundary D.orbitSpan = (D.S : Set (EuclideanSpace ℝ (Fin N))) := by
  constructor
  · ext x
    rw [mem_slice, hV]
    rfl
  · ext y
    rw [mem_finiteBoundary _ D.orbitE.property, hV]
    rfl

theorem hemisphere_section {z : EuclideanSpace ℝ (Fin N)} (hV : D.orbitSpan = D.hemisphere z) :
    slice D.orbitSpan =
      {x | x.val.1 ∈ D.S ∧ ‖x.val.1‖ ^ 2 + x.val.2 ^ 2 - 2 * inner ℝ z x.val.1 = 2} ∧
    finiteBoundary D.orbitSpan = {y | y ∈ D.S ∧ ‖y‖ ^ 2 - 2 * inner ℝ z y = 2} := by
  constructor
  · ext x
    rw [mem_slice, hV]
    change (x.val.1 ∈ D.S ∧ inner ℝ x.val.1 x.val.1 + x.val.2 ^ 2 =
      2 * 1 + 2 * inner ℝ z x.val.1) ↔ _
    simp only [Set.mem_setOf_eq, real_inner_self_eq_norm_sq, mul_one, sub_eq_iff_eq_add]
  · ext y
    rw [mem_finiteBoundary _ D.orbitE.property, hV]
    change (y ∈ D.S ∧ inner ℝ y y = 2 * 1 + 2 * inner ℝ z y) ↔ _
    simp only [Set.mem_setOf_eq, real_inner_self_eq_norm_sq, mul_one, sub_eq_iff_eq_add]

end HGM.Lorentzian.HalfSpace
