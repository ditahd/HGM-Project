import HGM.Extras.MinusArcs.Angles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # The Chebyshev maximum on a truncated angle interval

This proves `lem:chebyshev-max` of the minus-arc flag construction on its full real interval.
The derivative numerator is decreasing on the first quarter wave. Beyond
that quarter wave, the elementary bound `|sin| ≤ 1` suffices after reflecting
the angle into the left half of `(0,π)`.
-/

noncomputable section

namespace HGM.Dwork

open Set

private def ratioNumerator (r x : ℝ) : ℝ :=
  r * Real.cos (r * x) * Real.sin x - Real.sin (r * x) * Real.cos x

private theorem ratioNumerator_deriv (r x : ℝ) :
    HasDerivAt (ratioNumerator r)
      (-(r ^ 2 - 1) * Real.sin (r * x) * Real.sin x) x := by
  have hr : HasDerivAt (fun t : ℝ => r * t) r x := by
    simpa using (hasDerivAt_id x).const_mul r
  convert ((hr.cos.const_mul r).mul (Real.hasDerivAt_sin x)).sub
    (hr.sin.mul (Real.hasDerivAt_cos x)) using 1
  dsimp only [ratioNumerator]
  ring

private theorem quarter_pos {r : ℝ} (hr : 1 ≤ r) : 0 < Real.pi / (2 * r) :=
  div_pos Real.pi_pos (by linarith)

private theorem quarter_le_half {r : ℝ} (hr : 1 ≤ r) :
    Real.pi / (2 * r) ≤ Real.pi / 2 :=
  div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

private theorem mul_quarter {r : ℝ} (hr : 1 ≤ r) :
    r * (Real.pi / (2 * r)) = Real.pi / 2 := by
  have hr0 : r ≠ 0 := by linarith
  field_simp [hr0]

/-- The numerator of the sine-ratio derivative is nonpositive throughout
the first quarter wave. Its derivative is `-(r²-1) sin(rx) sin(x)`. -/
private theorem ratioNumerator_nonpos {r x : ℝ} (hr : 1 ≤ r)
    (hx0 : 0 ≤ x) (hxq : x ≤ Real.pi / (2 * r)) : ratioNumerator r x ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hq := quarter_le_half hr
  have hanti : AntitoneOn (ratioNumerator r) (Icc 0 (Real.pi / (2 * r))) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _hx => (ratioNumerator_deriv r x).continuousAt.continuousWithinAt)
      (fun x _hx => (ratioNumerator_deriv r x).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Icc 0 (Real.pi / (2 * r)) := interior_subset ht
    have hrt : r * t ≤ Real.pi / 2 := by
      calc
        r * t ≤ r * (Real.pi / (2 * r)) := mul_le_mul_of_nonneg_left ht'.2 hr0.le
        _ = Real.pi / 2 := mul_quarter hr
    have hsinr : 0 ≤ Real.sin (r * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hr0.le ht'.1)
        (hrt.trans (by linarith [Real.pi_pos]))
    have hsint : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht'.1
        (ht'.2.trans (hq.trans (by linarith [Real.pi_pos])))
    have hcoef : -(r ^ 2 - 1) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hcoef hsinr) hsint
  have h := hanti ⟨le_rfl, (quarter_pos hr).le⟩ ⟨hx0, hxq⟩ hx0
  simpa only [ratioNumerator, mul_zero, Real.cos_zero, Real.sin_zero,
    mul_one, zero_mul, sub_self] using h

/-- The sine ratio decreases on its first quarter wave, including the
quarter-wave endpoint. The origin is excluded because the quotient is
defined there by division by zero. -/
theorem sineRatio_antitone_first_quarter {r : ℝ} (hr : 1 ≤ r) :
    AntitoneOn (fun x => Real.sin (r * x) / Real.sin x)
      (Ioc 0 (Real.pi / (2 * r))) := by
  have hsin : ∀ x ∈ Ioc 0 (Real.pi / (2 * r)), 0 < Real.sin x := by
    intro x hx
    exact Real.sin_pos_of_pos_of_lt_pi hx.1
      (hx.2.trans_lt ((quarter_le_half hr).trans_lt (by linarith [Real.pi_pos])))
  have hd : ∀ x ∈ Ioc 0 (Real.pi / (2 * r)),
      HasDerivAt (fun t => Real.sin (r * t) / Real.sin t)
        (ratioNumerator r x / Real.sin x ^ 2) x := by
    intro x hx
    have hrx : HasDerivAt (fun t : ℝ => r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    convert hrx.sin.div (Real.hasDerivAt_sin x) (hsin x hx).ne' using 1
    dsimp only [ratioNumerator]
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx' : x ∈ Ioc 0 (Real.pi / (2 * r)) := interior_subset hx
  exact div_nonpos_of_nonpos_of_nonneg
    (ratioNumerator_nonpos hr hx'.1.le hx'.2) (sq_nonneg _)

/-- The first-quadrant value dominates every sine ratio to its right in
the left half of `(0,π)`. -/
theorem sineRatio_abs_le_of_le_half_pi {r a θ : ℝ} (hr : 1 ≤ r)
    (ha : 0 < a) (haq : a ≤ Real.pi / (2 * r)) (haθ : a ≤ θ)
    (hθ : θ ≤ Real.pi / 2) :
    |Real.sin (r * θ) / Real.sin θ| ≤ Real.sin (r * a) / Real.sin a := by
  have hr0 : 0 < r := by linarith
  have hθ0 : 0 < θ := ha.trans_le haθ
  have hθsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (hθ.trans_lt (by linarith [Real.pi_pos]))
  have hanti := sineRatio_antitone_first_quarter hr
  by_cases hθq : θ ≤ Real.pi / (2 * r)
  · have hrθ : r * θ ≤ Real.pi / 2 := by
      calc
        r * θ ≤ r * (Real.pi / (2 * r)) := mul_le_mul_of_nonneg_left hθq hr0.le
        _ = Real.pi / 2 := mul_quarter hr
    have hnum : 0 ≤ Real.sin (r * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hr0.le hθ0.le)
        (hrθ.trans (by linarith [Real.pi_pos]))
    rw [abs_of_nonneg (div_nonneg hnum hθsin.le)]
    exact hanti ⟨ha, haq⟩ ⟨hθ0, hθq⟩ haθ
  · have hqθ : Real.pi / (2 * r) ≤ θ := (lt_of_not_ge hθq).le
    have hqsin : 0 < Real.sin (Real.pi / (2 * r)) :=
      Real.sin_pos_of_pos_of_lt_pi (quarter_pos hr)
        ((quarter_le_half hr).trans_lt (by linarith [Real.pi_pos]))
    have hsinle : Real.sin (Real.pi / (2 * r)) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [quarter_pos hr, Real.pi_pos]) hθ hqθ
    calc
      |Real.sin (r * θ) / Real.sin θ| = |Real.sin (r * θ)| / Real.sin θ := by
        rw [abs_div, abs_of_pos hθsin]
      _ ≤ 1 / Real.sin θ := (div_le_div_iff_of_pos_right hθsin).mpr (Real.abs_sin_le_one _)
      _ ≤ 1 / Real.sin (Real.pi / (2 * r)) :=
        div_le_div_of_nonneg_left (by norm_num) hqsin hsinle
      _ = Real.sin (r * (Real.pi / (2 * r))) / Real.sin (Real.pi / (2 * r)) := by
        rw [mul_quarter hr, Real.sin_pi_div_two]
      _ ≤ Real.sin (r * a) / Real.sin a :=
        hanti ⟨ha, haq⟩ ⟨quarter_pos hr, le_rfl⟩ haq

/-- `lem:chebyshev-max`: the full interval maximum, for every real angle
between the two truncated endpoints. -/
theorem chebyshev_max (N k : ℕ) (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : 2 * k ≤ N)
    {θ : ℝ} (hlo : Real.pi / N ≤ θ) (hhi : θ ≤ Real.pi - Real.pi / N) :
    |U (k : ℤ) θ| ≤ U (k : ℤ) (Real.pi / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hNk : (2 : ℝ) * k ≤ N := by exact_mod_cast hkN
  have ha : 0 < Real.pi / N := div_pos Real.pi_pos hNr
  have haq : Real.pi / N ≤ Real.pi / (2 * (k : ℝ)) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hNk
  have hleft : ∀ t : ℝ, Real.pi / N ≤ t → t ≤ Real.pi / 2 →
      |U (k : ℤ) t| ≤ U (k : ℤ) (Real.pi / N) := by
    intro t hat ht
    simpa only [U, Int.cast_natCast] using
      sineRatio_abs_le_of_le_half_pi hkr ha haq hat ht
  by_cases ht : θ ≤ Real.pi / 2
  · exact hleft θ hlo ht
  · have hreflect : |U (k : ℤ) (Real.pi - θ)| = |U (k : ℤ) θ| := by
      simp only [U, mul_sub, Real.sin_int_mul_pi_sub, Real.sin_pi_sub, abs_div,
        abs_neg, abs_mul, abs_zpow, abs_one, one_zpow, one_mul]
    rw [← hreflect]
    exact hleft (Real.pi - θ) (by linarith) (by linarith)

/-- The integer-half formulation used in the manuscript. -/
theorem chebyshev_max_of_le_half (N k : ℕ) (hN : 2 ≤ N) (hk : 1 ≤ k)
    (hkN : k ≤ N / 2) {θ : ℝ}
    (hlo : Real.pi / N ≤ θ) (hhi : θ ≤ Real.pi - Real.pi / N) :
    |U (k : ℤ) θ| ≤ U (k : ℤ) (Real.pi / N) :=
  chebyshev_max N k hN hk (by omega) hlo hhi

end HGM.Dwork
