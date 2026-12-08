import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-!
# Explicit local loops in the twice-punctured affine line

The space and all loops below are actual topological spaces and continuous
paths. `localZero` and `localOne` run counterclockwise once around their
respective punctures. `positiveInfinity` is a whiskered clockwise large
circle; its reciprocal has a counterclockwise circle parametrization.

This file does not assert the free-group classification of the space, nor
identify `positiveInfinity` with the inverse of the product of the two
finite local loops. Those are separate topological assertions.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere

open scoped Topology
open Complex Real

/-- The affine chart of the sphere with `0`, `1`, and infinity removed. -/
abbrev Space := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

def basepoint : Space := ⟨(1 / 2 : ℂ), by norm_num⟩

private theorem zeroCircle_avoids (θ : ℝ) :
    circleMap 0 (1 / 2) θ ≠ 0 ∧ circleMap 0 (1 / 2) θ ≠ 1 := by
  constructor
  · exact circleMap_ne_center (by norm_num)
  · intro h
    have hn := norm_circleMap_zero (1 / 2) θ
    rw [h] at hn
    norm_num at hn

private theorem oneCircle_avoids (θ : ℝ) :
    circleMap 1 (-1 / 2) θ ≠ 0 ∧ circleMap 1 (-1 / 2) θ ≠ 1 := by
  constructor
  · intro h
    have hn : ‖circleMap 1 (-1 / 2) θ - 1‖ = (1 / 2 : ℝ) := by
      rw [circleMap_sub_center, norm_circleMap_zero]
      norm_num
    rw [h] at hn
    norm_num at hn
  · exact circleMap_ne_center (by norm_num)

/-- Positive local loop at zero, based at `1/2`. -/
def localZero : Path basepoint basepoint where
  toFun t := ⟨circleMap 0 (1 / 2) (2 * π * (t : ℝ)), zeroCircle_avoids _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold circleMap
    fun_prop
  source' := by apply Subtype.ext; norm_num [circleMap, basepoint]
  target' := by
    apply Subtype.ext
    change circleMap 0 (1 / 2) (2 * π * (1 : ℝ)) = (1 / 2 : ℂ)
    rw [mul_one]
    calc
      _ = circleMap 0 (1 / 2) 0 := by simpa using periodic_circleMap 0 (1 / 2) 0
      _ = _ := by norm_num [circleMap]

/-- Positive local loop at one. The negative radius only shifts the initial
phase by pi; the angular parameter still increases by `2*pi`. -/
def localOne : Path basepoint basepoint where
  toFun t := ⟨circleMap 1 (-1 / 2) (2 * π * (t : ℝ)), oneCircle_avoids _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold circleMap
    fun_prop
  source' := by apply Subtype.ext; norm_num [circleMap, basepoint]
  target' := by
    apply Subtype.ext
    change circleMap 1 (-1 / 2) (2 * π * (1 : ℝ)) = (1 / 2 : ℂ)
    rw [mul_one]
    calc
      _ = circleMap 1 (-1 / 2) 0 := by simpa using periodic_circleMap 1 (-1 / 2) 0
      _ = _ := by norm_num [circleMap]

@[simp] theorem localZero_apply (t : unitInterval) :
    (localZero t : ℂ) = circleMap 0 (1 / 2) (2 * π * (t : ℝ)) := rfl

@[simp] theorem localOne_apply (t : unitInterval) :
    (localOne t : ℂ) = circleMap 1 (-1 / 2) (2 * π * (t : ℝ)) := rfl

/-- The loop at one also has a positive-radius counterclockwise
parametrization; its initial phase is pi. -/
theorem localOne_positive_formula (t : unitInterval) :
    (localOne t : ℂ) = circleMap 1 (1 / 2) (π + 2 * π * (t : ℝ)) := by
  rw [localOne_apply]
  simp only [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.exp_pi_mul_I]
  push_cast
  ring

theorem localZero_radius (t : unitInterval) : ‖(localZero t : ℂ)‖ = (1 / 2 : ℝ) := by
  simp

theorem localOne_radius (t : unitInterval) : ‖(localOne t : ℂ) - 1‖ = (1 / 2 : ℝ) := by
  simp only [localOne_apply, circleMap_sub_center, norm_circleMap_zero]
  norm_num

def outerBasepoint : Space := ⟨-(2 * I), by
  constructor
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi⟩

private theorem outerWhisker_avoids (t : ℝ) :
    (1 - (t : ℂ)) * (1 / 2) + t * (-(2 * I)) ≠ 0 ∧
      (1 - (t : ℂ)) * (1 / 2) + t * (-(2 * I)) ≠ 1 := by
  constructor <;> intro h
  all_goals
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im] at hi hr
    linarith

/-- A fixed lower stem from `1/2` to `-2i`, avoiding both finite punctures. -/
def outerWhisker : Path basepoint outerBasepoint where
  toFun t := ⟨(1 - ((t : ℝ) : ℂ)) * (1 / 2) + (t : ℝ) * (-(2 * I)),
    outerWhisker_avoids _⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; norm_num [basepoint]
  target' := by apply Subtype.ext; norm_num [outerBasepoint]

private theorem outerCircle_avoids (θ : ℝ) :
    circleMap 0 2 θ ≠ 0 ∧ circleMap 0 2 θ ≠ 1 := by
  constructor
  · exact circleMap_ne_center (by norm_num)
  · intro h
    have hn := norm_circleMap_zero 2 θ
    rw [h] at hn
    norm_num at hn

/-- One clockwise turn on a large affine circle, starting at `-2i`. -/
def clockwiseOuterCircle : Path outerBasepoint outerBasepoint where
  toFun t := ⟨circleMap 0 2 (-π / 2 - 2 * π * (t : ℝ)), outerCircle_avoids _⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold circleMap; fun_prop
  source' := by
    apply Subtype.ext
    simpa [outerBasepoint] using circleMap_neg_pi_div_two (0 : ℂ) (2 : ℝ)
  target' := by
    apply Subtype.ext
    simpa [outerBasepoint] using
      ((periodic_circleMap 0 2).sub_eq (-π / 2)).trans (circleMap_neg_pi_div_two 0 2)

@[simp] theorem clockwiseOuterCircle_apply (t : unitInterval) :
    (clockwiseOuterCircle t : ℂ) = circleMap 0 2 (-π / 2 - 2 * π * (t : ℝ)) := rfl

theorem clockwiseOuterCircle_radius (t : unitInterval) :
    ‖(clockwiseOuterCircle t : ℂ)‖ = 2 := by simp

/-- In the local coordinate `w = 1/z`, the angular parameter increases
by `2*pi`, so this is the positive local orientation at infinity. -/
theorem clockwiseOuterCircle_reciprocal (t : unitInterval) :
    (clockwiseOuterCircle t : ℂ)⁻¹ =
      circleMap 0 (1 / 2) (π / 2 + 2 * π * (t : ℝ)) := by
  rw [clockwiseOuterCircle_apply, circleMap_zero_inv]
  congr 1
  · norm_num
  · ring

/-- The actual positive based local loop at infinity. -/
def positiveInfinity : Path basepoint basepoint :=
  (outerWhisker.trans clockwiseOuterCircle).trans outerWhisker.symm

end HGM.Extras.PuncturedSphere
