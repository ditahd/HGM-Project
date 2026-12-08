import HGM.Extras.MinusArcs.Angles
import HGM.Extras.MinusArcs.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The minus-floor inequalities

The analytic two-angle estimate and the seven cone inequalities in
the minus-arc flag construction, Section `sec:minus`. Numerical decimals in the source are
replaced below by rational bounds.
-/

noncomputable section

namespace HGM.Dwork

open Real Set

/-- The chord of the sine graph between `0` and `b`. -/
theorem sin_chord {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hb : 0 < b) (hbπ : b ≤ π) : sin b / b * x ≤ sin x := by
  have hb0 : b ≠ 0 := hb.ne'
  have ht0 : 0 ≤ x / b := div_nonneg hx hb.le
  have ht1 : x / b ≤ 1 := (div_le_one hb).mpr hxb
  have hh := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show b ∈ Icc 0 π from ⟨hb.le, hbπ⟩)
    (show 0 ≤ 1 - x / b from sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hb0] at hh
  convert hh using 1; ring

theorem sin_lower_near_zero {x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ π / 6) :
    3 / π * x ≤ sin x := by
  have hh := sin_chord hx hxp (by positivity : 0 < π / 6) (by linarith [pi_pos])
  rw [sin_pi_div_six] at hh
  convert hh using 1; field_simp; ring

theorem sin_pi_div_three_gt_four_fifths : (4 / 5 : ℝ) < sin (π / 3) := by
  have hs := sin_nonneg_of_mem_Icc (show π / 3 ∈ Icc (0 : ℝ) π by constructor <;> linarith [pi_pos])
  nlinarith [sq_sin_pi_div_three]

theorem sin_lower_first_third {x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ π / 3) :
    12 / (5 * π) * x ≤ sin x := by
  have hh := sin_chord hx hxp (by positivity : 0 < π / 3) (by linarith [pi_pos])
  have hc : (12 / (5 * π) : ℝ) ≤ sin (π / 3) / (π / 3) := by
    apply (le_div_iff₀ (by positivity : 0 < π / 3)).mpr
    have he : (12 / (5 * π) : ℝ) * (π / 3) = 4 / 5 := by field_simp; ring
    rw [he]
    exact sin_pi_div_three_gt_four_fifths.le
  exact (mul_le_mul_of_nonneg_right hc hx).trans hh

theorem pi_sq_lt_ten : π ^ 2 < (10 : ℝ) := by
  have hh := mul_self_lt_mul_self pi_pos.le Real.pi_lt_d2
  nlinarith

theorem cos_first_fifth_gt_four_fifths {x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ π / 5) :
    (4 / 5 : ℝ) < cos x := by
  have hx2 : x ^ 2 ≤ (π / 5) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxp) (by positivity : 0 ≤ π / 5 + x)]
  nlinarith [one_sub_sq_div_two_le_cos (x := x), pi_sq_lt_ten]

/-- A rational lower bound for the middle-arc cubic appearing in the
two-angle proof. -/
theorem middle_sine_cubic {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) (ht' : t ≤ 9 / 10) :
    (1 / 6 : ℝ) ≤ (1 - t ^ 2) * t := by
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
  have hq : 0 ≤ t ^ 2 + (9 / 10 : ℝ) * t + (9 / 10 : ℝ) ^ 2 - 1 := by nlinarith
  have hp := mul_nonneg (show 0 ≤ (9 / 10 : ℝ) - t by linarith) hq
  nlinarith

theorem middle_trig_product {x : ℝ} (hx : π / 6 ≤ x) (hx' : x ≤ π / 3) :
    (1 / 6 : ℝ) ≤ cos x ^ 2 * sin x := by
  have hs0 : (1 / 2 : ℝ) ≤ sin x := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) hx
  have hs1 : sin x ≤ (9 / 10 : ℝ) := by
    have hh := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π / 2) ≤ x by linarith [pi_pos])
      (show π / 3 ≤ π / 2 by linarith [pi_pos]) hx'
    have hb : sin (π / 3) ≤ (9 / 10 : ℝ) := by
      nlinarith [sq_sin_pi_div_three, sin_nonneg_of_mem_Icc
        (show π / 3 ∈ Icc (0 : ℝ) π by constructor <;> linarith [pi_pos])]
    exact hh.trans hb
  have hc := middle_sine_cubic hs0 hs1
  nlinarith [sin_sq_add_cos_sq x]

theorem D_abs_le_inverse_sin {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (n : ℤ) :
    |D n θ| ≤ 1 / sin (θ / 2) := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi
    (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
  rw [D, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) hs.le

theorem U_le_inverse_sin {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (n : ℤ) :
    U n θ ≤ 1 / sin θ := by
  exact div_le_div_of_nonneg_right (sin_le_one _) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

/-- Rational algebra for the small-arc part of the two-angle estimate. -/
theorem smallArc_domination {β gap A B diff s : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 16 / 15) (hg : 0 < gap) (hg' : gap ≤ β ^ 2 / 2)
    (hA : 3 / 2 ≤ A) (hB : 3 / 2 ≤ B)
    (hd : 1 / 3 ≤ diff * β) (hs : 15 / 32 * β ≤ s) :
    1 / s ≤ 2 * A * B * diff / gap := by
  have hd0 : 0 ≤ diff := by nlinarith
  have hs0 : 0 < s := by nlinarith
  have hds : 5 / 32 ≤ diff * s := by
    have hh := mul_le_mul_of_nonneg_left hs hd0
    nlinarith
  have hAB : 9 / 4 ≤ A * B := by
    have hh := mul_nonneg (show 0 ≤ A - 3 / 2 by linarith)
      (show 0 ≤ B - 3 / 2 by linarith)
    nlinarith
  have hmul := mul_le_mul hAB hds (by norm_num : (0 : ℝ) ≤ 5 / 32)
    (show 0 ≤ A * B by positivity)
  have hβsq : β ^ 2 ≤ (16 / 15 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ') (show 0 ≤ 16 / 15 + β by positivity)]
  apply (div_le_div_iff₀ hs0 hg).mpr
  nlinarith

/-- Rational algebra for the middle-arc part. Using the paired Dirichlet
identity avoids the extra sign subdivision in the manuscript proof. -/
theorem middleArc_domination {a b u v d d' s : ℝ}
    (ha : 4 / 5 ≤ a) (hab : 0 < a - b) (hb : 0 ≤ 1 + b)
    (hu : 2 * a ≤ u) (huv : 0 ≤ u - v)
    (hs : 0 < s) (hcs : 1 / 6 ≤ ((1 + b) / 2) * s)
    (hpair : d + d' = 2 * (1 + b) * v) (hd' : d' ≤ 1 / s) :
    0 ≤ 2 * (1 + a) * (1 + b) * (u - v) / (a - b) + d := by
  have ha0 : 0 ≤ a := by linarith
  have hlow : 1 / s ≤ 4 * a * (1 + b) := by
    apply (div_le_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left hcs ha0
    nlinarith
  have hWu : 4 * a * (1 + b) ≤ 2 * (1 + b) * u :=
    by nlinarith [mul_le_mul_of_nonneg_left hu hb]
  have hdif := mul_nonneg hb huv
  have hmain : 2 * (1 + b) * u ≤
      2 * (1 + a) * (1 + b) * (u - v) / (a - b) + 2 * (1 + b) * v := by
    have haux : (2 * (1 + b) * u - 2 * (1 + b) * v) * (a - b) ≤
        2 * (1 + a) * (1 + b) * (u - v) := by
      calc
        _ ≤ (2 * (1 + b) * u - 2 * (1 + b) * v) * (a - b) +
            2 * (1 + b) ^ 2 * (u - v) := by
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) huv)
        _ = _ := by ring
    have ht := (le_div_iff₀ hab).mpr haux
    linarith
  linarith

theorem negative_D_argument_gt_pi {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π)
    {n : ℤ} (hn : 0 ≤ n) (hD : D n θ < 0) : π < ((n : ℝ) + 1 / 2) * θ := by
  by_contra hh
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have harg : 0 ≤ ((n : ℝ) + 1 / 2) * θ :=
    mul_nonneg (by linarith) hθ.1.le
  have hs := sin_nonneg_of_mem_Icc ⟨harg, le_of_not_gt hh⟩
  have hden : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi
    (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
  have := div_nonneg hs hden.le
  exact (not_le_of_gt hD) this

theorem U_lower_first_half {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) π) {k : ℕ}
    (hk : (k : ℝ) * α ≤ π / 2) : 2 * k / π ≤ U (k : ℤ) α := by
  have hka : 0 ≤ (k : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hα.1.le
  have hs := mul_le_sin hka hk
  have hden := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsin := sin_le hα.1.le
  rw [U, Int.cast_natCast]
  apply (le_div_iff₀ hden).mpr
  have hcoef : 0 ≤ 2 * (k : ℝ) / π := by positivity
  have hh := mul_le_mul_of_nonneg_left hsin hcoef
  have heq : 2 / π * ((k : ℝ) * α) = (2 * k / π) * α := by ring
  rw [heq] at hs
  exact hh.trans hs

theorem U_ge_twice_cos_first_half {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) π)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : (k : ℝ) * α ≤ π / 2) :
    2 * cos α ≤ U (k : ℤ) α := by
  have h2a : 2 * α ≤ (k : ℝ) * α :=
    mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ k by exact_mod_cast hk2) hα.1.le
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π / 2) ≤ 2 * α by linarith [pi_pos, hα.1]) hk h2a
  rw [U, Int.cast_natCast]
  apply (le_div_iff₀ (sin_pos_of_pos_of_lt_pi hα.1 hα.2)).mpr
  rw [sin_two_mul] at hsin
  nlinarith

theorem U_reflect_of_minus_frequency (N k : ℤ) {θ : ℝ}
    (hs : sin ((N : ℝ) * θ) = 0) (hc : cos ((N : ℝ) * θ) = -1) :
    U (N - k) θ = U k θ := by
  unfold U
  rw [Int.cast_sub, sub_mul, sin_sub, hs, hc]
  ring

theorem D_reflect_of_minus_frequency (N k : ℤ) {θ : ℝ}
    (hs : sin ((N : ℝ) * θ) = 0) (hc : cos ((N : ℝ) * θ) = -1) :
    D (N - 1 - k) θ = D k θ := by
  unfold D
  push_cast
  rw [show (((N : ℝ) - 1 - k) + 1 / 2) * θ =
    (N : ℝ) * θ - ((k : ℝ) + 1 / 2) * θ by ring, sin_sub, hs, hc]
  ring

theorem firstMinus_angle {N : ℕ} (hN : 3 ≤ N) :
    0 < π / (N : ℝ) ∧ π / (N : ℝ) < π := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · exact div_pos pi_pos hn
  · apply (div_lt_iff₀ hn).mpr
    have hn3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [pi_pos]

theorem firstMinus_w_gt_one {N : ℕ} (hN : 3 ≤ N) : 1 < w (π / (N : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : π / (N : ℝ) ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hn3
  have hc := cos_le_cos_of_nonneg_of_le_pi (firstMinus_angle hN).1.le
    (show π / 3 ≤ π by linarith [pi_pos]) ha
  rw [cos_pi_div_three] at hc
  dsimp [w]
  linarith

theorem firstMinus_U_nonneg {N k : ℕ} (hN : 3 ≤ N) (hk : k ≤ N) :
    0 ≤ U (k : ℤ) (π / (N : ℝ)) := by
  have hθ := firstMinus_angle hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkp : (k : ℝ) * (π / (N : ℝ)) ≤ π := by
    have hkr : (k : ℝ) ≤ N := by exact_mod_cast hk
    have hh := mul_le_mul_of_nonneg_left hkr pi_pos.le
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    nlinarith
  apply div_nonneg _ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  apply sin_nonneg_of_mem_Icc
  constructor
  · push_cast
    exact mul_nonneg (Nat.cast_nonneg _) hθ.1.le
  · simpa only [Int.cast_natCast] using hkp

theorem firstMinus_D_nonneg {N k : ℕ} (hN : 3 ≤ N) (hk : k < N) :
    0 ≤ D (k : ℤ) (π / (N : ℝ)) := by
  have hθ := firstMinus_angle hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkp : ((k : ℝ) + 1 / 2) * (π / (N : ℝ)) ≤ π := by
    have hkr : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
    have hh := mul_le_mul_of_nonneg_left hkr pi_pos.le
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    nlinarith [pi_pos]
  apply div_nonneg _ (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])).le
  apply sin_nonneg_of_mem_Icc
  constructor
  · push_cast
    exact mul_nonneg (by positivity) hθ.1.le
  · simpa only [Int.cast_natCast] using hkp

theorem firstMinus_ue_nonneg {N j a : ℕ} (hN : 3 ≤ N) (hj : j < N)
    (ha : a = j ∨ a = j + 1) :
    0 ≤ D (j : ℤ) (π / (N : ℝ)) - U (a : ℤ) (π / (N : ℝ)) := by
  have hh := D_eq_U_add_U_succ (j : ℤ) (firstMinus_angle hN)
  rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega] at hh
  have h0 := firstMinus_U_nonneg hN (show j ≤ N by omega)
  have h1 := firstMinus_U_nonneg hN (show j + 1 ≤ N by omega)
  rcases ha with rfl | rfl <;> linarith

theorem firstMinus_ee_nonneg {N k i : ℕ} (hN : 3 ≤ N) (hk : 1 ≤ k) (hkn : k < N)
    (hi : i = k - 1 ∨ i = k) :
    0 ≤ w (π / (N : ℝ)) * U (k : ℤ) (π / (N : ℝ)) - D (i : ℤ) (π / (N : ℝ)) := by
  have hh := D_add_D_prev (k : ℤ) (firstMinus_angle hN)
  rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega] at hh
  have h0 := firstMinus_D_nonneg hN (show k - 1 < N by omega)
  have h1 := firstMinus_D_nonneg hN hkn
  rcases hi with rfl | rfl <;> linarith

set_option maxHeartbeats 1500000 in
/-- The two-angle estimate on the first half of the phase range. The
Chebyshev comparison is supplied by `chebyshev_max`; all remaining
quantitative estimates are proved here with rational constants. -/
theorem two_angle_first_half {α β : ℝ} {k i : ℕ}
    (hα0 : 0 < α) (hα5 : α ≤ π / 5) (hαβ : α < β) (hβ3 : β ≤ 2 * π / 3)
    (hk : 1 ≤ k) (hkα : (k : ℝ) * α ≤ π / 2) (hi : i = k ∨ i + 1 = k)
    (hmax : U (k : ℤ) β ≤ U (k : ℤ) α) :
    0 ≤ 4 * (1 + cos α) * (1 + cos β) *
      ((U (k : ℤ) α - U (k : ℤ) β) / (2 * (cos α - cos β))) + D (i : ℤ) β := by
  have hαπ : α < π := by linarith [pi_pos]
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hβπ : β < π := by linarith [pi_pos]
  have hgap : 0 < cos α - cos β :=
    sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hα0.le hβπ.le hαβ)
  have hdiff : 0 ≤ U (k : ℤ) α - U (k : ℤ) β := sub_nonneg.mpr hmax
  have hA : 0 ≤ 1 + cos α := by linarith [neg_one_le_cos α]
  have hB : 0 ≤ 1 + cos β := by linarith [neg_one_le_cos β]
  have hs : 0 < sin (β / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hnorm : 4 * (1 + cos α) * (1 + cos β) *
      ((U (k : ℤ) α - U (k : ℤ) β) / (2 * (cos α - cos β))) =
      2 * (1 + cos α) * (1 + cos β) * (U (k : ℤ) α - U (k : ℤ) β) / (cos α - cos β) := by
    field_simp [hgap.ne']
    ring
  rw [hnorm]
  have hq : 0 ≤ 2 * (1 + cos α) * (1 + cos β) *
      (U (k : ℤ) α - U (k : ℤ) β) / (cos α - cos β) := by positivity
  by_cases hd : 0 ≤ D (i : ℤ) β
  · exact add_nonneg hq hd
  have hDi : D (i : ℤ) β < 0 := lt_of_not_ge hd
  have hk2 : 2 ≤ k := by
    by_contra hh
    have hk1 : k = 1 := by omega
    have hi1 : i ≤ 1 := by omega
    have harg0 : 0 ≤ ((i : ℝ) + 1 / 2) * β := by positivity
    have hargπ : ((i : ℝ) + 1 / 2) * β ≤ π := by
      have hi1r : (i : ℝ) ≤ 1 := by exact_mod_cast hi1
      nlinarith
    have hsin := sin_nonneg_of_mem_Icc ⟨harg0, hargπ⟩
    exact not_le_of_gt hDi (div_nonneg hsin hs.le)
  have hu := U_ge_twice_cos_first_half ⟨hα0, hαπ⟩ hk2 hkα
  have hca := cos_first_fifth_gt_four_fifths hα0.le hα5
  by_cases hβsmall : β ≤ π / 3
  · have hcb : 1 / 2 ≤ cos β := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi hβ0.le (by linarith [pi_pos]) hβsmall
    have hca' : 1 / 2 ≤ cos α := by linarith
    have hcosgap : cos α - cos β ≤ β ^ 2 / 2 := by
      nlinarith [cos_le_one α, one_sub_sq_div_two_le_cos (x := β)]
    have hsinB := sin_lower_first_third hβ0.le hβsmall
    have hsinBpos := sin_pos_of_pos_of_lt_pi hβ0 hβπ
    have hratio : β / sin β ≤ 5 * π / 12 := by
      apply (div_le_iff₀ hsinBpos).mpr
      have hh := mul_le_mul_of_nonneg_left hsinB
        (show 0 ≤ 5 * π / 12 by positivity)
      convert hh using 1; field_simp
    have hvβ : U (k : ℤ) β * β ≤ 5 * π / 12 := by
      have hh := mul_le_mul_of_nonneg_right (U_le_inverse_sin ⟨hβ0, hβπ⟩ (k : ℤ)) hβ0.le
      have he : (1 / sin β) * β = β / sin β := by ring
      rw [he] at hh
      exact hh.trans hratio
    have harg := negative_D_argument_gt_pi ⟨hβ0, hβπ⟩
      (show (0 : ℤ) ≤ i by exact_mod_cast Nat.zero_le i) hDi
    simp only [Int.cast_natCast] at harg
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
    have hthreshold : π < ((k : ℝ) + 1 / 2) * β := by nlinarith
    have hlow := U_lower_first_half ⟨hα0, hαπ⟩ hkα
    have hlow' := (div_le_iff₀ pi_pos).mp hlow
    have hlowβ := mul_le_mul_of_nonneg_right hlow' hβ0.le
    have hnum : 2 * π - β ≤ (U (k : ℤ) α * β) * π := by nlinarith
    have huβ : 2 - β / π ≤ U (k : ℤ) α * β := by
      have hh := (div_le_iff₀ pi_pos).mpr hnum
      have he : (2 * π - β) / π = 2 - β / π := by field_simp
      rwa [he] at hh
    have hβdiv : β / π ≤ 1 / 3 := (div_le_iff₀ pi_pos).mpr (by linarith)
    have hdiffβ : 1 / 3 ≤ (U (k : ℤ) α - U (k : ℤ) β) * β := by
      nlinarith [Real.pi_lt_d2]
    have hsbase := sin_lower_near_zero (show 0 ≤ β / 2 by linarith) (show β / 2 ≤ π / 6 by linarith)
    have hsrat : (15 / 32 : ℝ) * β ≤ sin (β / 2) := by
      have hconst : (15 / 16 : ℝ) ≤ 3 / π :=
        (le_div_iff₀ pi_pos).mpr (by nlinarith [Real.pi_lt_d2])
      have hh := mul_le_mul_of_nonneg_right hconst (show 0 ≤ β / 2 by linarith)
      nlinarith
    have hdom := smallArc_domination hβ0 (show β ≤ 16 / 15 by nlinarith [Real.pi_lt_d2])
      hgap hcosgap (by linarith : 3 / 2 ≤ 1 + cos α) (by linarith : 3 / 2 ≤ 1 + cos β) hdiffβ hsrat
    have habs := D_abs_le_inverse_sin ⟨hβ0, hβπ⟩ (i : ℤ)
    have hlower := neg_le_of_abs_le habs
    linarith
  · have hx0 : π / 6 ≤ β / 2 := by linarith
    have hx1 : β / 2 ≤ π / 3 := by linarith
    have hcubic := middle_trig_product hx0 hx1
    have hcosdouble : cos β = 2 * cos (β / 2) ^ 2 - 1 := by
      have hh := cos_two_mul (β / 2)
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
    have hcs : 1 / 6 ≤ ((1 + cos β) / 2) * sin (β / 2) := by nlinarith
    have hpair := D_add_D_prev (k : ℤ) (show 0 < β ∧ β < π from ⟨hβ0, hβπ⟩)
    have hkm : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rcases hi with hi | hi
    · subst i
      apply middleArc_domination hca.le hgap hB hu hdiff hs hcs
        (d' := D ((k - 1 : ℕ) : ℤ) β)
      · simpa [hkm, w, mul_add, add_mul] using hpair
      · exact (le_abs_self _).trans (D_abs_le_inverse_sin ⟨hβ0, hβπ⟩ _)
    · have hiZ : (i : ℤ) = (k : ℤ) - 1 := by omega
      apply middleArc_domination hca.le hgap hB hu hdiff hs hcs (d' := D (k : ℤ) β)
      · rw [hiZ, add_comm]
        simpa [w, mul_add, add_mul] using hpair
      · exact (le_abs_self _).trans (D_abs_le_inverse_sin ⟨hβ0, hβπ⟩ _)

/-- `lem:two-angle` of the companion source, with its full phase range.
The parameter `j` is the odd numerator of the second minus angle. -/
theorem two_angle {N j k i : ℕ} (hN : 5 ≤ N) (hj : 3 ≤ j) (hodd : Odd j)
    (hk : 1 ≤ k) (hkn : k < N) (hi : i = k ∨ i + 1 = k)
    (hβ : (j : ℝ) * π / N ≤ 2 * π / 3) :
    0 ≤ 4 * (1 + cos (π / N)) * (1 + cos ((j : ℝ) * π / N)) *
      ((U (k : ℤ) (π / N) - U (k : ℤ) ((j : ℝ) * π / N)) /
        (2 * (cos (π / N) - cos ((j : ℝ) * π / N)))) + D (i : ℤ) ((j : ℝ) * π / N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hα0 : 0 < π / (N : ℝ) := div_pos pi_pos hNp
  have hα5 : π / (N : ℝ) ≤ π / 5 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hN5
  have hαβ : π / (N : ℝ) < (j : ℝ) * π / N := by
    apply (div_lt_div_iff_of_pos_right hNp).mpr
    have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [pi_pos]
  have hβhi : (j : ℝ) * π / N ≤ π - π / N := by linarith [pi_pos]
  have half_phase (l z : ℕ) (hl : 1 ≤ l) (hlN : 2 * l ≤ N) (hiz : z = l ∨ z + 1 = l) :
      0 ≤ 4 * (1 + cos (π / N)) * (1 + cos ((j : ℝ) * π / N)) *
        ((U (l : ℤ) (π / N) - U (l : ℤ) ((j : ℝ) * π / N)) /
          (2 * (cos (π / N) - cos ((j : ℝ) * π / N)))) + D (z : ℤ) ((j : ℝ) * π / N) := by
    have hla : (l : ℝ) * (π / (N : ℝ)) ≤ π / 2 := by
      have hlr : 2 * (l : ℝ) ≤ N := by exact_mod_cast hlN
      have hh := mul_le_mul_of_nonneg_left hlr pi_pos.le
      have hmul : (l : ℝ) * (π / (N : ℝ)) = (l * π) / N := by ring
      rw [hmul]
      apply (div_le_iff₀ hNp).mpr
      nlinarith
    apply two_angle_first_half hα0 hα5 hαβ hβ hl hla hiz
    exact (le_abs_self _).trans (chebyshev_max N l (by omega) hl hlN hαβ.le hβhi)
  by_cases hkh : 2 * k ≤ N
  · exact half_phase k i hk hkh hi
  · let l := N - k
    let z := N - 1 - i
    have hl : 1 ≤ l := by dsimp [l]; omega
    have hlN : 2 * l ≤ N := by dsimp [l]; omega
    have hiz : z = l ∨ z + 1 = l := by dsimp [l, z]; omega
    have hh := half_phase l z hl hlN hiz
    have hNa : (N : ℝ) * (π / N) = π := by field_simp
    have hNb : (N : ℝ) * ((j : ℝ) * π / N) = (j : ℝ) * π := by field_simp
    have hαsin : sin (((N : ℤ) : ℝ) * (π / N)) = 0 := by simp only [Int.cast_natCast, hNa, sin_pi]
    have hαcos : cos (((N : ℤ) : ℝ) * (π / N)) = -1 := by simp only [Int.cast_natCast, hNa, cos_pi]
    have hβsin : sin (((N : ℤ) : ℝ) * ((j : ℝ) * π / N)) = 0 := by
      simpa only [Int.cast_natCast, hNb] using sin_nat_mul_pi j
    have hβcos : cos (((N : ℤ) : ℝ) * ((j : ℝ) * π / N)) = -1 := by
      simpa only [Int.cast_natCast, hNb, hodd.neg_one_pow] using cos_nat_mul_pi j
    have hlZ : (l : ℤ) = (N : ℤ) - k := by dsimp [l]; omega
    have hzZ : (z : ℤ) = (N : ℤ) - 1 - i := by dsimp [z]; omega
    rw [hlZ, hzZ, U_reflect_of_minus_frequency _ _ hαsin hαcos,
      U_reflect_of_minus_frequency _ _ hβsin hβcos,
      D_reflect_of_minus_frequency _ _ hβsin hβcos] at hh
    exact hh

/-- The coefficient table in Case II for the new generator `f_r`.
Only the actual coefficient and Dirichlet endpoint data are used. -/
theorem late_newF_bounds (N : ℤ) (hN : 4 ≤ N) (b H : ℤ → ℝ) (w : ℝ)
    (hw0 : 0 ≤ w) (_hw1 : w ≤ 1)
    (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 = 1) (hbtop : b (N - 3) = 1)
    (hbint : ∀ j, 1 ≤ j → j ≤ N - 4 → 2 ≤ b j)
    (hH : ∀ j, H j ≤ 2) (hH0 : H 0 = 1) (hH1 : H 1 = w - 1)
    (hH2 : H 2 ≤ 1) (hHlast : H (N - 1) = 1)
    (hHpenult : H (N - 2) = w - 1) (hHante : H (N - 3) ≤ 1)
    (k : ℤ) (hk0 : 1 ≤ k) (hkn : k < N) :
    H k ≤ b (k - 2) + w * b (k - 1) ∧
      H (k - 1) ≤ b (k - 1) + w * b (k - 2) := by
  have hp (j : ℤ) : 0 ≤ w * b j := mul_nonneg hw0 (hb j)
  constructor
  · by_cases hk1 : k = 1
    · subst k
      norm_num only [Int.reduceSub] at *
      rw [hb0, hH1]
      nlinarith [hb (-1)]
    by_cases hk2 : k = 2
    · subst k
      norm_num only [Int.reduceSub]
      rw [hb0]
      linarith [hp 1]
    by_cases hkl : k = N - 1
    · subst k
      rw [hHlast, show N - 1 - 2 = N - 3 by omega, hbtop]
      linarith [hp (N - 1 - 1)]
    · have hh := hbint (k - 2) (by omega) (by omega)
      linarith [hH k, hp (k - 1)]
  · by_cases hk1 : k = 1
    · subst k
      norm_num only [Int.reduceSub]
      rw [hH0, hb0]
      linarith [hp (-1)]
    by_cases hkl : k = N - 1
    · subst k
      rw [show N - 1 - 1 = N - 2 by omega, hHpenult,
        show N - 1 - 2 = N - 3 by omega, hbtop]
      nlinarith [hb (N - 2)]
    by_cases hkpen : k = N - 2
    · subst k
      rw [show N - 2 - 1 = N - 3 by omega, hbtop]
      linarith [hp (N - 2 - 2)]
    · have hh := hbint (k - 1) (by omega) (by omega)
      linarith [hH (k - 1), hp (k - 2)]

/-- The three-consecutive-coefficient estimate for the new generator
`g_r` in the late-angle case. -/
theorem late_newG_bounds (N : ℤ) (hN : 4 ≤ N) (b H : ℤ → ℝ) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 = 1) (hbtop : b (N - 3) = 1)
    (hbint : ∀ j, 1 ≤ j → j ≤ N - 4 → 2 ≤ b j)
    (hH : ∀ j, |H j| ≤ 2) (hH1 : H 1 = w - 1)
    (hHpenult : H (N - 2) = w - 1)
    (k : ℤ) (hk0 : 1 ≤ k) (hkn : k < N) :
    |H k| ≤ b (k - 3) + b (k - 2) + b (k - 1) ∧
      |H (k - 1)| ≤ b (k - 2) + b (k - 1) + b k := by
  have hleft : 2 ≤ b 0 + b 1 := by
    by_cases hn : N = 4
    · subst N
      norm_num at hbtop
      rw [hb0, hbtop]
      norm_num
    · have hh := hbint 1 (by omega) (by omega)
      linarith [hb 0]
  have hright : 2 ≤ b (N - 4) + b (N - 3) := by
    by_cases hn : N = 4
    · subst N
      norm_num only [Int.reduceSub] at *
      rw [hb0, hbtop]
      norm_num
    · have hh := hbint (N - 4) (by omega) (by omega)
      linarith [hb (N - 3)]
  have hwabs : |w - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · by_cases hk1 : k = 1
    · subst k
      norm_num only [Int.reduceSub]
      rw [hH1, hb0]
      linarith [hb (-2), hb (-1)]
    by_cases hk2 : k = 2
    · subst k
      norm_num only [Int.reduceSub]
      linarith [hH 2, hb (-1)]
    by_cases hkl : k = N - 1
    · subst k
      rw [show N - 1 - 3 = N - 4 by omega, show N - 1 - 2 = N - 3 by omega]
      linarith [hH (N - 1), hb (N - 1 - 1)]
    · have hh := hbint (k - 2) (by omega) (by omega)
      linarith [hH k, hb (k - 3), hb (k - 1)]
  · by_cases hkl : k = N - 1
    · subst k
      rw [show N - 1 - 1 = N - 2 by omega, hHpenult,
        show N - 1 - 2 = N - 3 by omega, hbtop]
      linarith [hb (N - 2), hb (N - 1)]
    by_cases hk1 : k = 1
    · subst k
      norm_num only [Int.reduceSub]
      linarith [hH 0, hb (-1)]
    by_cases hkpen : k = N - 2
    · subst k
      rw [show N - 2 - 2 = N - 4 by omega, show N - 2 - 1 = N - 3 by omega]
      linarith [hH (N - 3), hb (N - 2)]
    · have hh := hbint (k - 1) (by omega) (by omega)
      linarith [hH (k - 1), hb (k - 2), hb k]
end HGM.Dwork
