import HGM.Extras.PuncturedSphere.Generation

/-! # The geometric positive infinity loop and the actual boundary relation -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

open Real Complex
open HGM.Extras.PathSubdivision

def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
def threeQuarter : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
def outerLeft : Space := ⟨(-2 : ℂ), by norm_num⟩
def outerRight : Space := ⟨(2 : ℂ), by norm_num⟩

theorem outerLeft_mem : (outerLeft : ℂ) ∈ leftOverlap := by norm_num [outerLeft, leftOverlap]
theorem outerRight_mem : (outerRight : ℂ) ∈ rightOverlap := by norm_num [outerRight, rightOverlap]

theorem outerBase_not_upper : outerBasepoint ∉ Upper := by
  norm_num [Upper, region, upperRegion, outerBasepoint, clearance]
theorem outerBase_lower : outerBasepoint ∈ Lower := (cover _).resolve_left outerBase_not_upper

theorem clockwise_quarter : clockwiseOuterCircle quarter = outerLeft := by
  apply Subtype.ext
  rw [clockwiseOuterCircle_apply]
  have h : -π / 2 - 2 * π * (quarter : ℝ) = -π := by unfold quarter; dsimp; ring
  rw [h]
  norm_num [circleMap, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    Complex.exp_pi_mul_I, outerLeft]

theorem clockwise_threeQuarter : clockwiseOuterCircle threeQuarter = outerRight := by
  apply Subtype.ext
  rw [clockwiseOuterCircle_apply]
  have h : -π / 2 - 2 * π * (threeQuarter : ℝ) = -(2 * π) := by
    unfold threeQuarter; dsimp; ring
  rw [h]
  norm_num [circleMap, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, outerRight]

def outerLowerStart : Path outerBasepoint outerLeft :=
  (subpath clockwiseOuterCircle 0 quarter).cast clockwiseOuterCircle.source.symm clockwise_quarter.symm
def outerUpper : Path outerLeft outerRight :=
  (subpath clockwiseOuterCircle quarter threeQuarter).cast clockwise_quarter.symm clockwise_threeQuarter.symm
def outerLowerEnd : Path outerRight outerBasepoint :=
  (subpath clockwiseOuterCircle threeQuarter 1).cast clockwise_threeQuarter.symm clockwiseOuterCircle.target.symm

theorem outerWhisker_lower (t : unitInterval) : outerWhisker t ∈ Lower := by
  apply lower_of_im_nonpos
  change ((1 - ((t : ℝ) : ℂ)) * (1 / 2) + (t : ℝ) * (-(2 * I))).im ≤ 0
  norm_num [Complex.add_im, Complex.mul_im, Complex.mul_re]
  nlinarith [t.2.1]

theorem clockwise_lower_start {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 4) :
    clockwiseOuterCircle s ∈ Lower := by
  apply lower_of_im_nonpos
  rw [clockwiseOuterCircle_apply, circle_im]
  have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * π by positivity)
  have hn : 0 ≤ 2 * π * (s : ℝ) := mul_nonneg (by positivity) s.2.1
  have h₀ : -π ≤ -π / 2 - 2 * π * (s : ℝ) := by nlinarith [Real.pi_pos]
  have h₁ : -π / 2 - 2 * π * (s : ℝ) ≤ 0 := by nlinarith [Real.pi_pos]
  simpa using mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le h₁ h₀)

theorem clockwise_upper {s : unitInterval} (h₀ : 1 / 4 ≤ (s : ℝ))
    (h₁ : (s : ℝ) ≤ 3 / 4) : clockwiseOuterCircle s ∈ Upper := by
  apply upper_of_im_nonneg
  rw [clockwiseOuterCircle_apply, circle_im]
  have hc₀ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2 * π by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * π by positivity)
  have ha : 0 ≤ (-π / 2 - 2 * π * (s : ℝ)) + 2 * π := by nlinarith [Real.pi_pos]
  have hb : (-π / 2 - 2 * π * (s : ℝ)) + 2 * π ≤ π := by nlinarith [Real.pi_pos]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ha hb
  rw [Real.sin_add_two_pi] at hsin
  simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsin

theorem clockwise_lower_end {s : unitInterval} (hs : 3 / 4 ≤ (s : ℝ)) :
    clockwiseOuterCircle s ∈ Lower := by
  apply lower_of_im_nonpos
  rw [clockwiseOuterCircle_apply, circle_im]
  have hc₀ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * π by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left s.2.2 (show 0 ≤ 2 * π by positivity)
  have ha : -π ≤ (-π / 2 - 2 * π * (s : ℝ)) + 2 * π := by nlinarith [Real.pi_pos]
  have hb : (-π / 2 - 2 * π * (s : ℝ)) + 2 * π ≤ 0 := by nlinarith [Real.pi_pos]
  have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hb ha
  rw [Real.sin_add_two_pi] at hsin
  simpa using mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hsin

theorem outerLowerStart_mem (t : unitInterval) : outerLowerStart t ∈ Lower := by
  change clockwiseOuterCircle (Set.Icc.convexCombo 0 quarter t) ∈ Lower
  exact clockwise_lower_start (Set.Icc.convexCombo_le
    (show (0 : unitInterval) ≤ quarter by norm_num [quarter]) t)
theorem outerUpper_mem (t : unitInterval) : outerUpper t ∈ Upper := by
  change clockwiseOuterCircle (Set.Icc.convexCombo quarter threeQuarter t) ∈ Upper
  exact clockwise_upper
    (Set.Icc.le_convexCombo (show quarter ≤ threeQuarter by norm_num [quarter, threeQuarter]) t)
    (Set.Icc.convexCombo_le (show quarter ≤ threeQuarter by norm_num [quarter, threeQuarter]) t)
theorem outerLowerEnd_mem (t : unitInterval) : outerLowerEnd t ∈ Lower := by
  change clockwiseOuterCircle (Set.Icc.convexCombo threeQuarter 1 t) ∈ Lower
  exact clockwise_lower_end (Set.Icc.le_convexCombo
    (show threeQuarter ≤ (1 : unitInterval) from le_top) t)

theorem outer_three_parts :
    ((outerLowerStart.trans outerUpper).trans outerLowerEnd).Homotopic clockwiseOuterCircle := by
  have h := ((subpath_trans clockwiseOuterCircle 0 quarter threeQuarter).hcomp
    (Path.Homotopic.refl (subpath clockwiseOuterCircle threeQuarter 1))).trans
      (subpath_trans clockwiseOuterCircle 0 threeQuarter 1)
  have h' := h.pathCast clockwiseOuterCircle.source.symm clockwiseOuterCircle.target.symm
  have hleft : ((outerLowerStart.trans outerUpper).trans outerLowerEnd) =
      ((((subpath clockwiseOuterCircle 0 quarter).trans
        (subpath clockwiseOuterCircle quarter threeQuarter)).trans
          (subpath clockwiseOuterCircle threeQuarter 1)).cast
            clockwiseOuterCircle.source.symm clockwiseOuterCircle.target.symm) := by
    ext t; rfl
  rw [← hleft, subpath_zero_one_cast] at h'
  exact h'

theorem referenceTransition_base (hL : basepoint ∈ Lower) : referenceTransition hL = 1 := by
  rw [referenceTransition_of_upper base_upper hL]
  exact middleTransition_eq_one

theorem referenceTransition_outerLeft (hL : outerLeft ∈ Lower) :
    referenceTransition hL = leftTransition := by
  rw [referenceTransition_of_upper (left_subset_overlap outerLeft_mem).1 hL]
  exact transition_left outerLeft_mem _ _

theorem referenceTransition_outerRight (hL : outerRight ∈ Lower) :
    referenceTransition hL = rightTransition := by
  rw [referenceTransition_of_upper (right_subset_overlap outerRight_mem).1 hL]
  exact transition_right outerRight_mem _ _

theorem basedClass_outerWhisker : basedClass reference outerWhisker = 1 := by
  rw [basedClass_lower outerWhisker outerWhisker_lower,
    referenceTransition_of_not_upper outerBase_not_upper,
    referenceTransition_base]
  simp

theorem basedClass_clockwiseOuterCircle :
    basedClass reference clockwiseOuterCircle = rightTransition * leftTransition⁻¹ := by
  rw [← basedClass_homotopic reference outer_three_parts, basedClass_trans, basedClass_trans,
    basedClass_upper outerUpper outerUpper_mem,
    basedClass_lower outerLowerStart outerLowerStart_mem,
    basedClass_lower outerLowerEnd outerLowerEnd_mem,
    referenceTransition_of_not_upper outerBase_not_upper,
    referenceTransition_outerLeft, referenceTransition_outerRight]
  simp

theorem positiveInfinity_class_transition :
    HGM.Extras.PuncturedSphere.loopClass positiveInfinity = rightTransition * leftTransition⁻¹ := by
  change HGM.Extras.PathSubdivision.loopClass positiveInfinity =
    rightTransition * leftTransition⁻¹
  rw [← basedClass_loop reference reference_base positiveInfinity]
  unfold positiveInfinity
  rw [basedClass_trans, basedClass_trans, basedClass_symm,
    basedClass_outerWhisker, basedClass_clockwiseOuterCircle]
  simp

theorem positiveInfinity_class : positiveInfinityClass = (localZeroClass * localOneClass)⁻¹ := by
  rw [positiveInfinityClass, positiveInfinity_class_transition,
    rightTransition_eq_localOne_inv, leftTransition_eq_localZero, mul_inv_rev]

/-- The positive geometric based local loops obey the manuscript's ordered
relation in the actual fundamental group. -/
theorem geometric_boundary_relation : localZeroClass * localOneClass * positiveInfinityClass = 1 := by
  rw [positiveInfinity_class]
  exact mul_inv_cancel _

/-- The actual clockwise large-circle loop is path-homotopic, fixing the
basepoint, to the inverse product of the two specified finite local loops. -/
theorem positiveInfinity_homotopic_inverseFiniteProduct :
    positiveInfinity.Homotopic inverseFiniteProduct := by
  apply Path.Homotopic.Quotient.exact
  have hi : HGM.Extras.PuncturedSphere.loopClass inverseFiniteProduct =
      (localZeroClass * localOneClass)⁻¹ := by
    change (HGM.Extras.PuncturedSphere.loopClass (localOne.trans localZero))⁻¹ =
      (HGM.Extras.PuncturedSphere.loopClass localZero * HGM.Extras.PuncturedSphere.loopClass localOne)⁻¹
    rw [HGM.Extras.PuncturedSphere.loopClass_trans]
  exact positiveInfinity_class.trans hi.symm

end HGM.Extras.PuncturedSphere.Generation
