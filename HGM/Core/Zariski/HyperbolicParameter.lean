import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The infinite-order torus parameter of an indefinite norm-two plane

The source hypothesis is the real inequality `|δ| > 2`; infinite order
is proved from that inequality, rather than being retained as an extra
hypothesis on the orthogonal density statement.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

private theorem exists_positive_real_parameter (δ : ℝ) (hδ : 2 < δ) :
    ∃ r : ℝˣ, (r : ℝ) + ((r⁻¹ : ℝˣ) : ℝ) = δ ∧ 1 < (r : ℝ) := by
  let s := Real.sqrt (δ ^ 2 - 4)
  have hdisc : 0 < δ ^ 2 - 4 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.2 hdisc
  have hsq : s ^ 2 = δ ^ 2 - 4 := Real.sq_sqrt hdisc.le
  let x := (δ + s) / 2
  have hx : 1 < x := by dsimp [x]; linarith
  have hx0 : x ≠ 0 := by linarith
  have hpoly : x ^ 2 - δ * x + 1 = 0 := by
    dsimp [x]
    nlinarith
  refine ⟨Units.mk0 x hx0, ?_, hx⟩
  change x + x⁻¹ = δ
  field_simp
  nlinarith

/-- Every real pairing of absolute value greater than two has reciprocal
roots with a square strictly greater than one. -/
theorem exists_real_parameter (δ : ℝ) (hδ : 2 < |δ|) :
    ∃ r : ℝˣ, (r : ℝ) + ((r⁻¹ : ℝˣ) : ℝ) = δ ∧ 1 < (r : ℝ) ^ 2 := by
  by_cases hsign : 0 ≤ δ
  · rw [abs_of_nonneg hsign] at hδ
    obtain ⟨r, hr, hgt⟩ := exists_positive_real_parameter δ hδ
    exact ⟨r, hr, by nlinarith⟩
  · have hneg : δ < 0 := lt_of_not_ge hsign
    rw [abs_of_neg hneg] at hδ
    obtain ⟨r, hr, hgt⟩ := exists_positive_real_parameter (-δ) hδ
    refine ⟨-r, ?_, ?_⟩
    · simpa [add_comm] using congrArg Neg.neg hr
    · simp only [Units.val_neg, neg_sq]
      nlinarith

/-- A real unit whose square is greater than one has an infinite-order
square. -/
theorem real_parameter_square_infinite (r : ℝˣ) (hr : 1 < (r : ℝ) ^ 2) :
    ¬ IsOfFinOrder (r ^ 2) := by
  rintro h
  obtain ⟨n, hn, heq⟩ := h.exists_pow_eq_one
  have hgt := one_lt_pow₀ hr hn.ne'
  have hv := congrArg (fun t : ℝˣ => (t : ℝ)) heq
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at hv
  rw [hv] at hgt
  exact (lt_irrefl _ hgt)

/-- The distinct-eigenvalue condition is also a consequence of the
same source inequality. -/
theorem real_parameter_ne_inverse (r : ℝˣ) (hr : 1 < (r : ℝ) ^ 2) :
    (r : ℝ) - ((r⁻¹ : ℝˣ) : ℝ) ≠ 0 := by
  intro h
  have heq := sub_eq_zero.mp h
  have hprod : (r : ℝ) * ((r⁻¹ : ℝˣ) : ℝ) = 1 := by simp
  rw [← heq] at hprod
  nlinarith

/-- The same parameter, embedded in the complex field used for the
manuscript's Zariski closure. -/
def complexParameter (r : ℝˣ) : ℂˣ := Units.map Complex.ofRealHom r

@[simp] theorem complexParameter_val (r : ℝˣ) :
    (complexParameter r : ℂ) = ((r : ℝ) : ℂ) := rfl

theorem complex_parameter_square_infinite (r : ℝˣ) (hr : 1 < (r : ℝ) ^ 2) :
    ¬ IsOfFinOrder (complexParameter r ^ 2) := by
  rintro h
  apply real_parameter_square_infinite r hr
  obtain ⟨n, hn, heq⟩ := h.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  apply Units.ext
  have hv := congrArg (fun t : ℂˣ => (t : ℂ)) heq
  simp only [Units.val_pow_eq_pow_val, complexParameter_val, Units.val_one] at hv
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow, Complex.ofReal_one] using hv)

/-- The precise complex spectral parameter required for the consecutive
reflection plane in `prop:density`. -/
theorem exists_complex_parameter (δ : ℝ) (hδ : 2 < |δ|) :
    ∃ r : ℂˣ, (r : ℂ) + ((r⁻¹ : ℂˣ) : ℂ) = (δ : ℂ) ∧
      (r : ℂ) - ((r⁻¹ : ℂˣ) : ℂ) ≠ 0 ∧ ¬ IsOfFinOrder (r ^ 2) := by
  obtain ⟨r, hsum, hgt⟩ := exists_real_parameter δ hδ
  refine ⟨complexParameter r, ?_, ?_, complex_parameter_square_infinite r hgt⟩
  · change ((r : ℝ) : ℂ) + (((r⁻¹ : ℝˣ) : ℝ) : ℂ) = (δ : ℂ)
    exact_mod_cast hsum
  · intro heq
    apply real_parameter_ne_inverse r hgt
    exact Complex.ofReal_injective (by simpa using heq)

end HGM.Core.ZariskiPlane
