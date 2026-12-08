import HGM.Lorentzian.Classification.McKeeSmythLattice

/-! # Generating series of the integer McKee–Smyth moments -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Finset McKeeSmyth.InterlacingData

/-- The recurrence has generating series one plus the quotient of reversed
polynomials. This identity works for either order of the monic pair. -/
theorem momentSeq_series {P Q : ℤ[X]} {m : ℕ} (hPm : P.Monic) (hQm : Q.Monic)
    (hPd : P.natDegree = m) (hQd : Q.natDegree = m) :
    (Q.reverse : PowerSeries ℤ) * (PowerSeries.mk (momentSeq P Q m) - 1) =
      (P.reverse : PowerSeries ℤ) := by
  have hp0 : P.reverse.coeff 0 = 1 := (coeff_zero_reverse P).trans hPm
  have hq0 : Q.reverse.coeff 0 = 1 := (coeff_zero_reverse Q).trans hQm
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, map_add]
  cases n with
  | zero => simp [hp0, hq0, momentSeq]
  | succ k =>
    let f := fun t => Q.reverse.coeff t * momentSeq P Q m (k + 1 - t)
    change ∑ t ∈ range (k + 1 + 1), f t = P.reverse.coeff (k + 1) + Q.reverse.coeff (k + 1)
    have hsum (l : ℕ) (hl : 1 ≤ l) (hm : l ≤ m + 1) :
        ∑ t ∈ range l, f t = momentSeq P Q m (k + 1) +
          ∑ t ∈ Ico 1 l, Q.coeff (m - t) * momentSeq P Q m (k + 1 - t) := by
      rw [← sum_range_add_sum_Ico _ hl, sum_range_one]
      have hf : f 0 = momentSeq P Q m (k + 1) := by simp [f, hq0]
      rw [hf]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have ht' := (mem_Ico.mp ht).2
      simp only [f, coeff_reverse, hQd, revAt_le (show t ≤ m by omega)]
    by_cases h : k + 1 ≤ m
    · have hf : f (k + 1) = Q.reverse.coeff (k + 1) * 2 := by
        simp [f, momentSeq]
      rw [sum_range_succ, hsum (k + 1) (by omega) (by omega), hf,
        momentSeq_succ_le _ _ _ _ h, sub_add_cancel, Polynomial.coeff_sub]
      simp only [coeff_reverse, hPd, hQd, revAt_le h]
      ring
    · have hz (T : ℤ[X]) (hT : T.natDegree = m) (t : ℕ) (ht : m < t) :
          T.reverse.coeff t = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt T.reverse_natDegree_le (hT.symm ▸ ht))
      have heq : ∑ t ∈ range (m + 1), f t = ∑ t ∈ range (k + 1 + 1), f t := by
        refine sum_subset (range_mono (by omega)) fun t _ ht => ?_
        have ht' := mem_range.not.mp ht
        simp only [f, hz Q hQd t (by omega), zero_mul]
      rw [← heq, hsum (m + 1) (by omega) le_rfl, momentSeq_succ_gt _ _ _ _ (by omega),
        neg_add_cancel, hz P hPd _ (by omega), hz Q hQd _ (by omega), add_zero]

end HGM.Lorentzian.RationalCore
