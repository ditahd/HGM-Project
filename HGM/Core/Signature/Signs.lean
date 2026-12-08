import HGM.Core.Blocks.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Order.Interval.Finset.Fin

/-!
# Signs of the sine products in the signature formula

For distinct ordered first parameters and disjoint second parameters in
`[0, 1)`, the diagonal sine quotient has the signs appearing in
`lem:signature`, up to one common minus sign.  Repeated second parameters
are allowed.  These are elementary trigonometric and finite-product
statements, independent of the invariant-form construction.
-/

noncomputable section

open scoped BigOperators

namespace HGM.SignatureSigns

theorem realSign_mul (x y : ℝ) : Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, hx, hy,
      mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]

theorem realSign_div (x y : ℝ) : Real.sign (x / y) = Real.sign x * Real.sign y := by
  rw [div_eq_mul_inv, realSign_mul, Real.sign_inv]

theorem realSign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.prod_insert hi, realSign_mul, ih]

/-- The product sign is determined by the number of negative factors. -/
theorem realSign_prod_eq_neg_one_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    Real.sign (∏ i ∈ s, f i) = (-1 : ℝ) ^ (s.filter fun i => f i < 0).card := by
  classical
  rw [realSign_prod]
  have hsign : ∀ i ∈ s, Real.sign (f i) = if f i < 0 then (-1 : ℝ) else 1 := by
    intro i hi
    split_ifs with hn
    · exact Real.sign_of_neg hn
    · exact Real.sign_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (hf i hi)))
  rw [Finset.prod_congr rfl hsign, Finset.prod_ite]
  simp

/-- On `(-1,1)`, the sign of `sin (π t)` is the sign of `t`. -/
theorem sine_difference_sign {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) (hne : b ≠ a) :
    Real.sign (Real.sin (Real.pi * (b - a))) = if b < a then -1 else 1 := by
  split_ifs with hba
  · apply Real.sign_of_neg
    apply Real.sin_neg_of_neg_of_neg_pi_lt
    · exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hba)
    · have hdiff : -1 < b - a := by linarith
      nlinarith [Real.pi_pos]
  · apply Real.sign_of_pos
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hba) hne.symm))
    · have hdiff : b - a < 1 := by linarith
      nlinarith [Real.pi_pos]

theorem sine_difference_ne_zero {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) (hne : b ≠ a) :
    Real.sin (Real.pi * (b - a)) ≠ 0 := by
  intro hz
  have h := sine_difference_sign ha ha1 hb hb1 hne
  rw [hz, Real.sign_zero] at h
  split_ifs at h <;> norm_num at h

theorem sine_difference_neg_iff {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) (hne : b ≠ a) :
    Real.sin (Real.pi * (b - a)) < 0 ↔ b < a := by
  constructor
  · intro hn
    have h := sine_difference_sign ha ha1 hb hb1 hne
    rw [Real.sign_of_neg hn] at h
    split_ifs at h with hba
    · exact hba
    · norm_num at h
  · intro hba
    exact Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hba)) (by
        have hdiff : -1 < b - a := by linarith
        nlinarith [Real.pi_pos])

/-- The diagonal quotient in the trigonometric expression for the form. -/
def sineRatio {d : ℕ} (α β : Fin d → ℝ) (j : Fin d) : ℝ :=
  (∏ k, Real.sin (Real.pi * (β k - α j))) /
    ∏ k ∈ Finset.univ.erase j, Real.sin (Real.pi * (α k - α j))

theorem numerator_sign {d : ℕ} (α β : Fin d → ℝ) (j : Fin d)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    Real.sign (∏ k, Real.sin (Real.pi * (β k - α j))) =
      (-1 : ℝ) ^ Blocks.countBelow β (α j) := by
  classical
  rw [realSign_prod_eq_neg_one_pow]
  · congr 1
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sine_difference_neg_iff (hα j).1 (hα j).2 (hβ k).1 (hβ k).2
      (hdisjoint j k)
  · intro k _
    exact sine_difference_ne_zero (hα j).1 (hα j).2 (hβ k).1 (hβ k).2
      (hdisjoint j k)

theorem denominator_sign {d : ℕ} (α : Fin d → ℝ) (j : Fin d)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hstrict : StrictMono α) :
    Real.sign (∏ k ∈ Finset.univ.erase j, Real.sin (Real.pi * (α k - α j))) =
      (-1 : ℝ) ^ j.val := by
  classical
  rw [realSign_prod_eq_neg_one_pow]
  · have hfilter : ((Finset.univ.erase j).filter fun k =>
        Real.sin (Real.pi * (α k - α j)) < 0) = Finset.Iio j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true, Finset.mem_Iio]
      constructor
      · rintro ⟨hkj, hs⟩
        have hk := (sine_difference_neg_iff (hα j).1 (hα j).2 (hα k).1 (hα k).2
          (hstrict.injective.ne hkj)).mp hs
        exact hstrict.lt_iff_lt.mp hk
      · intro hkj
        exact ⟨ne_of_lt hkj, (sine_difference_neg_iff
          (hα j).1 (hα j).2 (hα k).1 (hα k).2
          (hstrict.injective.ne (ne_of_lt hkj))).mpr (hstrict hkj)⟩
    rw [hfilter, Fin.card_Iio]
  · intro k hk
    exact sine_difference_ne_zero (hα j).1 (hα j).2 (hα k).1 (hα k).2
      (hstrict.injective.ne (Finset.mem_erase.mp hk).1)

/-- The quotient is nonzero for distinct first parameters and disjoint lists. -/
theorem sineRatio_ne_zero {d : ℕ} (α β : Fin d → ℝ) (j : Fin d)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hstrict : StrictMono α) (hdisjoint : ∀ i k, β k ≠ α i) :
    sineRatio α β j ≠ 0 := by
  classical
  apply div_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact sine_difference_ne_zero (hα j).1 (hα j).2 (hβ k).1 (hβ k).2
      (hdisjoint j k)
  · apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sine_difference_ne_zero (hα j).1 (hα j).2 (hα k).1 (hα k).2
      (hstrict.injective.ne (Finset.mem_erase.mp hk).1)

/-- The exact common-minus version of the signs in `lem:signature`.
The manuscript index is `j.val + 1`. -/
theorem sineRatio_sign {d : ℕ} (α β : Fin d → ℝ) (j : Fin d)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hstrict : StrictMono α) (hdisjoint : ∀ i k, β k ≠ α i) :
    Real.sign (sineRatio α β j) =
      -(Blocks.rootSign (j.val + 1) (Blocks.countBelow β (α j)) : ℝ) := by
  unfold sineRatio
  rw [realSign_div, numerator_sign α β j hα hβ hdisjoint,
    denominator_sign α j hα hstrict, ← pow_add]
  simp only [Blocks.rootSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [show j.val + 1 + Blocks.countBelow β (α j) =
    Blocks.countBelow β (α j) + j.val + 1 by omega, pow_succ]
  ring

/-- The common minus sign disappears after taking the absolute sign sum. -/
theorem abs_sum_sineRatio_sign {d : ℕ} (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hstrict : StrictMono α) (hdisjoint : ∀ i k, β k ≠ α i) :
    |∑ j, Real.sign (sineRatio α β j)| =
      |∑ j, (Blocks.rootSign (j.val + 1) (Blocks.countBelow β (α j)) : ℝ)| := by
  simp_rw [sineRatio_sign α β _ hα hβ hstrict hdisjoint]
  rw [Finset.sum_neg_distrib, abs_neg]

end HGM.SignatureSigns
