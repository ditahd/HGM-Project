import HGM.Extras.PuncturedSphere.GenerationComponents
import HGM.Extras.PuncturedSphere.PathSubdivision

/-! # The finite local circles are the two nontrivial cover transitions -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

open Real Complex
open HGM.Extras.PathSubdivision

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

theorem circle_im (c : ℂ) (r θ : ℝ) :
    (circleMap c r θ).im = c.im + r * Real.sin θ := by
  simp [circleMap, Complex.mul_im, Complex.mul_re, Complex.exp_im]

theorem localZero_half : localZero half = leftPoint := by
  apply Subtype.ext
  rw [localZero_apply]
  have h : 2 * π * (half : ℝ) = π := by unfold half; dsimp; ring
  rw [h]
  norm_num [circleMap, Complex.exp_pi_mul_I, leftPoint]

theorem localOne_half : localOne half = rightPoint := by
  apply Subtype.ext
  rw [localOne_apply]
  have h : 2 * π * (half : ℝ) = π := by unfold half; dsimp; ring
  rw [h]
  norm_num [circleMap, Complex.exp_pi_mul_I, rightPoint]

def zeroUpper : Path basepoint leftPoint :=
  (subpath localZero 0 half).cast localZero.source.symm localZero_half.symm
def zeroLower : Path leftPoint basepoint :=
  (subpath localZero half 1).cast localZero_half.symm localZero.target.symm
def oneLower : Path basepoint rightPoint :=
  (subpath localOne 0 half).cast localOne.source.symm localOne_half.symm
def oneUpper : Path rightPoint basepoint :=
  (subpath localOne half 1).cast localOne_half.symm localOne.target.symm

theorem sin_nonpos_second_half {θ : ℝ} (h₀ : π ≤ θ) (h₁ : θ ≤ 2 * π) : Real.sin θ ≤ 0 := by
  rw [← Real.sin_sub_two_pi θ]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

theorem localZero_upper {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 2) : localZero s ∈ Upper := by
  apply upper_of_im_nonneg
  rw [localZero_apply, circle_im]
  have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * π by positivity)
  have hθ : 2 * π * (s : ℝ) ≤ π := by nlinarith
  have hθ₀ : 0 ≤ 2 * π * (s : ℝ) := mul_nonneg (by positivity) s.2.1
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ hθ
  simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsin

theorem localZero_lower {s : unitInterval} (hs : 1 / 2 ≤ (s : ℝ)) : localZero s ∈ Lower := by
  apply lower_of_im_nonpos
  rw [localZero_apply, circle_im]
  have hc₀ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * π by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left s.2.2 (show 0 ≤ 2 * π by positivity)
  have h₀ : π ≤ 2 * π * (s : ℝ) := by nlinarith
  have h₁ : 2 * π * (s : ℝ) ≤ 2 * π := by nlinarith
  simpa using mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (sin_nonpos_second_half h₀ h₁)

theorem localOne_lower {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 2) : localOne s ∈ Lower := by
  apply lower_of_im_nonpos
  rw [localOne_apply, circle_im]
  have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * π by positivity)
  have hθ : 2 * π * (s : ℝ) ≤ π := by nlinarith
  have hθ₀ : 0 ≤ 2 * π * (s : ℝ) := mul_nonneg (by positivity) s.2.1
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ hθ
  simpa using mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 / 2 : ℝ) ≤ 0) hsin

theorem localOne_upper {s : unitInterval} (hs : 1 / 2 ≤ (s : ℝ)) : localOne s ∈ Upper := by
  apply upper_of_im_nonneg
  rw [localOne_apply, circle_im]
  have hc₀ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * π by positivity)
  have hc₁ := mul_le_mul_of_nonneg_left s.2.2 (show 0 ≤ 2 * π by positivity)
  have h₀ : π ≤ 2 * π * (s : ℝ) := by nlinarith
  have h₁ : 2 * π * (s : ℝ) ≤ 2 * π := by nlinarith
  simpa using mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    (sin_nonpos_second_half h₀ h₁)

theorem zeroUpper_mem (t : unitInterval) : zeroUpper t ∈ Upper := by
  change localZero (Set.Icc.convexCombo 0 half t) ∈ Upper
  exact localZero_upper (Set.Icc.convexCombo_le (show (0 : unitInterval) ≤ half by norm_num [half]) t)
theorem zeroLower_mem (t : unitInterval) : zeroLower t ∈ Lower := by
  change localZero (Set.Icc.convexCombo half 1 t) ∈ Lower
  exact localZero_lower (Set.Icc.le_convexCombo (show half ≤ (1 : unitInterval) from le_top) t)
theorem oneLower_mem (t : unitInterval) : oneLower t ∈ Lower := by
  change localOne (Set.Icc.convexCombo 0 half t) ∈ Lower
  exact localOne_lower (Set.Icc.convexCombo_le (show (0 : unitInterval) ≤ half by norm_num [half]) t)
theorem oneUpper_mem (t : unitInterval) : oneUpper t ∈ Upper := by
  change localOne (Set.Icc.convexCombo half 1 t) ∈ Upper
  exact localOne_upper (Set.Icc.le_convexCombo (show half ≤ (1 : unitInterval) from le_top) t)

theorem split_at {x y z : Space} (p : Path x y) (s : unitInterval) (hz : p s = z) :
    (((subpath p 0 s).cast p.source.symm hz.symm).trans
      ((subpath p s 1).cast hz.symm p.target.symm)).Homotopic p := by
  have h := (subpath_trans p 0 s 1).pathCast p.source.symm p.target.symm
  have hleft :
      (((subpath p 0 s).cast p.source.symm hz.symm).trans
        ((subpath p s 1).cast hz.symm p.target.symm)) =
      (((subpath p 0 s).trans (subpath p s 1)).cast p.source.symm p.target.symm) := by
    ext t; rfl
  rw [← hleft, subpath_zero_one_cast] at h
  exact h

theorem zero_halves : (zeroUpper.trans zeroLower).Homotopic localZero :=
  split_at localZero half localZero_half
theorem one_halves : (oneLower.trans oneUpper).Homotopic localOne :=
  split_at localOne half localOne_half

theorem leftTransition_eq_localZero : leftTransition = localZeroClass := by
  have hU := homotopicIn Upper upper_contractible
    (upperRoute (left_subset_overlap leftPoint_mem).1) zeroUpper
      (upperRoute_mem _) zeroUpper_mem
  have hL := homotopicIn Lower lower_contractible
    (lowerRoute (left_subset_overlap leftPoint_mem).2) zeroLower.symm
      (lowerRoute_mem _) (fun t => zeroLower_mem (unitInterval.symm t))
  have h := hU.hcomp hL.symm₂
  have heq : zeroLower.symm.symm = zeroLower := Path.symm_symm _
  rw [heq] at h
  exact loopClass_homotopic (h.trans zero_halves)

theorem rightTransition_eq_localOne_inv : rightTransition = localOneClass⁻¹ := by
  have hU := homotopicIn Upper upper_contractible
    (upperRoute (right_subset_overlap rightPoint_mem).1) oneUpper.symm
      (upperRoute_mem _) (fun t => oneUpper_mem (unitInterval.symm t))
  have hL := homotopicIn Lower lower_contractible
    (lowerRoute (right_subset_overlap rightPoint_mem).2) oneLower
      (lowerRoute_mem _) oneLower_mem
  have hreverse : (oneUpper.symm.trans oneLower.symm).Homotopic localOne.symm := by
    simpa only [Path.trans_symm] using one_halves.symm₂
  have h := (hU.hcomp hL.symm₂).trans hreverse
  exact loopClass_homotopic h

end HGM.Extras.PuncturedSphere.Generation
