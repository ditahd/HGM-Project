import HGM.Extras.MinusArcs.Arcs

/-!
# The minus-floor facet coefficient bound

The exact tail-average generating identity and coefficient bound
`eq:facet-bound` in the minus-arc flag construction. This is coefficient algebra for all allowed
indices, including the two ends of the finite phase interval.
-/

noncomputable section
namespace HGM.Dwork
open Polynomial

/-- The nonnegative multiplier remaining after removing the first `t` nodes. -/
def facetMultiplier (N r t : ℕ) : ℝ[X] :=
  (1 + X) ^ (2 * (r - t) - 3) * minusG N r

/-- The numerator of the difference between the full-arc `U` average and
one of the two neighboring tail `D/w` averages. -/
def facetNumerator (N r t e : ℕ) : ℝ[X] :=
  X * facetMultiplier N r t *
    ((1 + X) ^ (2 * t + 1) - X ^ e * deltaSet (minusArc N t))

private theorem tail_angles {N r t : ℕ} (hN : 0 < N) (hNr : 2 * r ≤ N) :
    ∀ θ ∈ minusArc N r \ minusArc N t, 0 < θ ∧ θ < Real.pi := by
  intro θ hθ
  exact minusArc_bounds hN hNr θ (Finset.mem_sdiff.mp hθ).1

/-- The exact generating series of the reciprocal Dirichlet average on the
remaining arc. The factor bridge is the actual minus-root polynomial identity. -/
theorem minus_tail_D_div_w_series_mul {N r t : ℕ} (hNr : 2 * r ≤ N)
    (ht : t + 2 ≤ r) :
    PowerSeries.mk (fun k : ℕ =>
      average (minusArc N r \ minusArc N t) (fun θ => D (k : ℤ) θ / w θ)) *
      (1 + PowerSeries.X ^ N) =
      ((X * facetMultiplier N r t * deltaSet (minusArc N t) : ℝ[X]) : PowerSeries ℝ) := by
  have hN : 0 < N := by omega
  have hcard : 2 ≤ (minusArc N r \ minusArc N t).card := by
    rw [minusArc_sdiff_card hN (by omega)]
    omega
  have hD := average_D_div_w_series_mul_deltaSet hcard (tail_angles hN hNr)
  rw [minusArc_sdiff_card hN (by omega)] at hD
  have hsplit := deltaSet_sdiff_mul (minusArc_subset N (by omega : t ≤ r))
  have hpoly : deltaSet (minusArc N r \ minusArc N t) *
      (deltaSet (minusArc N t) * minusG N r) = 1 + (X : ℝ[X]) ^ N := by
    rw [mul_left_comm, ← mul_assoc, ← hsplit]
    exact minusArc_mul_minusG hN (by omega) hNr
  have hf := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) hpoly
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X] at hf
  rw [← hf, ← mul_assoc, hD]
  simp only [facetMultiplier, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  ring

/-- The source's displayed facet generating-function identity, denominator cleared. -/
theorem minus_facet_series_mul {N r t : ℕ} (hNr : 2 * r ≤ N) (ht : t + 2 ≤ r)
    (e : ℕ) :
    (PowerSeries.mk (fun k : ℕ => average (minusArc N r) (fun θ => U (k : ℤ) θ)) -
      PowerSeries.X ^ e * PowerSeries.mk (fun k : ℕ =>
        average (minusArc N r \ minusArc N t) (fun θ => D (k : ℤ) θ / w θ))) *
      (1 + PowerSeries.X ^ N) =
      ((facetNumerator N r t e : ℝ[X]) : PowerSeries ℝ) := by
  have hN : 0 < N := by omega
  have hU := minus_average_U_series_mul hN (by omega : 1 ≤ r) hNr
  have hD := minus_tail_D_div_w_series_mul hNr ht
  rw [sub_mul, hU, mul_assoc, hD]
  have hexp : 2 * r - 2 = (2 * (r - t) - 3) + (2 * t + 1) := by omega
  simp only [facetNumerator, facetMultiplier, minusB, hexp, pow_add,
    Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  ring

/-- The exact coefficient identity before applying coefficientwise domination. -/
theorem minus_facet_coeff_zero {N r t k : ℕ} (hNr : 2 * r ≤ N)
    (ht : t + 2 ≤ r) (hk : k < N) :
    average (minusArc N r) (fun θ => U (k : ℤ) θ) -
      average (minusArc N r \ minusArc N t) (fun θ => D (k : ℤ) θ / w θ) =
        (facetNumerator N r t 0).coeff k := by
  have hc := series_coeff_cutoff _ _ (minus_facet_series_mul hNr ht 0) hk
  simpa only [pow_zero, one_mul, map_sub, PowerSeries.coeff_mk] using hc

/-- The exact neighboring-index coefficient identity, including its first
nonnegative phase `k = 1`. -/
theorem minus_facet_coeff_one {N r t k : ℕ} (hNr : 2 * r ≤ N)
    (ht : t + 2 ≤ r) (hk : k < N) (hk0 : 1 ≤ k) :
    average (minusArc N r) (fun θ => U (k : ℤ) θ) -
      average (minusArc N r \ minusArc N t) (fun θ => D ((k : ℤ) - 1) θ / w θ) =
        (facetNumerator N r t 1).coeff k := by
  have hc := series_coeff_cutoff _ _ (minus_facet_series_mul hNr ht 1) hk
  rw [map_sub, PowerSeries.coeff_X_pow_mul', if_pos hk0,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
  simpa only [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] using hc

private theorem facet_coeff_mul_mono {M A B : ℝ[X]}
    (hM : CoeffNonneg M) (hAB : ∀ j : ℕ, A.coeff j ≤ B.coeff j)
    (k : ℕ) : (M * A).coeff k ≤ (M * B).coeff k := by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hAB p.2) (hM p.1)

private theorem facetMultiplier_coeffNonneg {N r t : ℕ}
    (hr : 2 * r ≤ N) (ht : t + 2 ≤ r) :
    CoeffNonneg (facetMultiplier N r t) := by
  unfold facetMultiplier
  exact (coeffNonneg_one_add_X_pow _).mul
    (minusG_coeffNonneg (by omega : 1 ≤ r) hr)

private theorem facetMultiplier_mul_even_power {N r t : ℕ}
    (ht : t + 2 ≤ r) :
    facetMultiplier N r t * (1 + X) ^ (2 * t) = minusb N r := by
  unfold facetMultiplier minusb
  rw [show 2 * r - 3 = (2 * (r - t) - 3) + 2 * t by omega, pow_add]
  ring

/-- For epsilon zero, the spare factor leaves TWO copies of X times b. -/
theorem facetNumerator_zero_coeff_le {N r t : ℕ}
    (hr : 2 * r ≤ N) (ht : t + 2 ≤ r) (k : ℕ) :
    (X * (X * minusb N r)).coeff k ≤ (facetNumerator N r t 0).coeff k := by
  have hN : 0 < N := by omega
  have hcard : (minusArc N t).card = t := minusArc_card N t hN
  have hspare : ∀ j : ℕ,
      (X * (1 + X) ^ (2 * t) : ℝ[X]).coeff j ≤
        ((1 + X) ^ (2 * t + 1) - deltaSet (minusArc N t)).coeff j := by
    intro j
    simpa only [hcard] using deltaSet_spare_left (minusArc N t) j
  have hm := facet_coeff_mul_mono
    (coeffNonneg_X.mul (facetMultiplier_coeffNonneg hr ht)) hspare k
  have hid : (X * facetMultiplier N r t) * (X * (1 + X) ^ (2 * t)) =
      X * (X * minusb N r) := by
    calc
      _ = X * (X * (facetMultiplier N r t * (1 + X) ^ (2 * t))) := by ring
      _ = _ := by rw [facetMultiplier_mul_even_power ht]
  simpa only [facetNumerator, pow_zero, one_mul, hid] using hm

/-- For epsilon one, the spare factor leaves one copy of X times b. -/
theorem facetNumerator_one_coeff_le {N r t : ℕ}
    (hr : 2 * r ≤ N) (ht : t + 2 ≤ r) (k : ℕ) :
    (X * minusb N r).coeff k ≤ (facetNumerator N r t 1).coeff k := by
  have hN : 0 < N := by omega
  have hcard : (minusArc N t).card = t := minusArc_card N t hN
  have hspare : ∀ j : ℕ,
      ((1 + X) ^ (2 * t) : ℝ[X]).coeff j ≤
        ((1 + X) ^ (2 * t + 1) - X * deltaSet (minusArc N t)).coeff j := by
    intro j
    simpa only [hcard] using deltaSet_spare_right (minusArc N t) j
  have hm := facet_coeff_mul_mono
    (coeffNonneg_X.mul (facetMultiplier_coeffNonneg hr ht)) hspare k
  have hid : (X * facetMultiplier N r t) * (1 + X) ^ (2 * t) =
      X * minusb N r := by
    rw [mul_assoc, facetMultiplier_mul_even_power ht]
  simpa only [facetNumerator, pow_one, hid] using hm


private theorem minusb_high_zero {N r : ℕ} (hr : 2 ≤ r) (hNr : 2 * r ≤ N)
    (j : ℤ) (hj : (N : ℤ) - 3 < j) : icoeff (minusb N r) j = 0 := by
  have hN : 4 ≤ N := by omega
  have hj0 : 0 ≤ j := by omega
  rw [icoeff, if_pos hj0]
  apply coeff_eq_zero_of_natDegree_lt
  rw [minusb_natDegree hr hNr]
  omega

/-- The two Dirichlet endpoint averages on a tail with at least two nodes. -/
theorem minus_tail_D_endpoints {N r t : ℕ} (hNr : 2 * r ≤ N) (ht : t + 2 ≤ r) :
    average (minusArc N r \ minusArc N t) (fun θ => D (N : ℤ) θ / w θ) = 0 ∧
    average (minusArc N r \ minusArc N t) (fun θ => D ((N : ℤ) - 1) θ / w θ) = 0 := by
  have hN : 0 < N := by omega
  have hcard : 2 ≤ (minusArc N r \ minusArc N t).card := by
    rw [minusArc_sdiff_card hN (by omega)]
    omega
  have hangle := tail_angles (t := t) hN hNr
  constructor
  · calc
      _ = average (minusArc N r \ minusArc N t) (fun θ => D (-1) θ / w θ) := by
        apply average_congr
        intro θ hθ
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hθ).1
        have he := minusAngle_D_reflect N j hN (-1)
        rw [show (N : ℤ) - 1 - -1 = (N : ℤ) by omega] at he
        rw [he]
      _ = 0 := average_D_neg_one_div_w hcard hangle
  · calc
      _ = average (minusArc N r \ minusArc N t) (fun θ => 1 / w θ) := by
        apply average_congr
        intro θ hθ
        have ha := hangle θ hθ
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hθ).1
        have he := minusAngle_D_reflect N j hN 0
        rw [sub_zero, D_zero ha] at he
        rw [he]
      _ = 0 := average_inv_w hcard hangle

/-- `eq:facet-bound`, the choice `i = k`, including both endpoints. -/
theorem minus_facet_bound_same {N r t : ℕ} (hNr : 2 * r ≤ N) (ht : t + 2 ≤ r)
    {k : ℤ} (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ)) :
    icoeff (minusb N r) (k - 2) ≤
      average (minusArc N r) (fun θ => U k θ) -
        average (minusArc N r \ minusArc N t) (fun θ => D k θ / w θ) := by
  have hN : 0 < N := by omega
  lift k to ℕ using hk0
  by_cases hk : k < N
  · rw [minus_facet_coeff_zero hNr ht hk]
    have h := facetNumerator_zero_coeff_le hNr ht k
    rw [coeff_X_mul_eq_icoeff, icoeff_X_mul] at h
    simpa only [show ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 by omega] using h
  · have hk' : k = N := by omega
    subst k
    rw [minus_average_U_N hN, (minus_tail_D_endpoints hNr ht).1,
      minusb_high_zero (by omega : 2 ≤ r) hNr _ (by omega)]
    norm_num

/-- `eq:facet-bound`, the choice `i = k-1`, including `D_{-1}` at zero. -/
theorem minus_facet_bound_prev {N r t : ℕ} (hNr : 2 * r ≤ N) (ht : t + 2 ≤ r)
    {k : ℤ} (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ)) :
    icoeff (minusb N r) (k - 1) ≤
      average (minusArc N r) (fun θ => U k θ) -
        average (minusArc N r \ minusArc N t) (fun θ => D (k - 1) θ / w θ) := by
  have hN : 0 < N := by omega
  lift k to ℕ using hk0
  by_cases hk : k < N
  · by_cases hk0' : k = 0
    · subst k
      have hcard : 2 ≤ (minusArc N r \ minusArc N t).card := by
        rw [minusArc_sdiff_card hN (by omega)]
        omega
      change icoeff (minusb N r) (-1) ≤
        average (minusArc N r) (fun θ => U 0 θ) -
          average (minusArc N r \ minusArc N t) (fun θ => D (-1) θ / w θ)
      rw [average_D_neg_one_div_w hcard (tail_angles hN hNr)]
      simp [icoeff, average, U_zero]
    · rw [minus_facet_coeff_one hNr ht hk (by omega)]
      have h := facetNumerator_one_coeff_le hNr ht k
      simpa only [coeff_X_mul_eq_icoeff] using h
  · have hk' : k = N := by omega
    subst k
    rw [minus_average_U_N hN, (minus_tail_D_endpoints hNr ht).2,
      minusb_high_zero (by omega : 2 ≤ r) hNr _ (by omega)]
    norm_num

private theorem facet_pow_natDegree_le (a : ℕ) :
    ((1 + X : ℝ[X]) ^ a).natDegree ≤ a := by
  have hbase : (1 + X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  simpa only [Nat.mul_one] using natDegree_pow_le_of_le a hbase

private theorem facet_deltaSet_natDegree_le (T : Finset ℝ) :
    (deltaSet T).natDegree ≤ 2 * T.card := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have h := deltaSet_absCoeffLE T j
  rw [coeff_eq_zero_of_natDegree_lt ((facet_pow_natDegree_le _).trans_lt hj)] at h
  exact abs_nonpos_iff.mp h

/-- The numerator has no coefficient in degree `N` or above. This is an upper
bound because the neighboring-index case can cancel its leading term. -/
theorem facetNumerator_natDegree_le {N r t e : ℕ} (hNr : 2 * r ≤ N)
    (ht : t + 2 ≤ r) (he : e ≤ 1) :
    (facetNumerator N r t e).natDegree ≤ N - 1 := by
  have hG : (minusG N r).natDegree ≤ N - 2 * r := by
    unfold minusG sinePolynomial
    have h := Polynomial.ofFn_natDegree_lt (R := ℝ) (by omega : 1 ≤ N - 2 * r + 1)
      (fun j => sineBinomialNat N (N - 2 * r) j)
    omega
  have hQ : (facetMultiplier N r t).natDegree ≤
      (2 * (r - t) - 3) + (N - 2 * r) := by
    exact natDegree_mul_le_of_le (facet_pow_natDegree_le _) hG
  have hδ : (deltaSet (minusArc N t)).natDegree ≤ 2 * t := by
    simpa only [minusArc_card N t (by omega : 0 < N)] using
      facet_deltaSet_natDegree_le (minusArc N t)
  have hXδ : ((X : ℝ[X]) ^ e * deltaSet (minusArc N t)).natDegree ≤ e + 2 * t :=
    natDegree_mul_le_of_le (by simp) hδ
  have hbr : ((1 + X : ℝ[X]) ^ (2 * t + 1) -
      X ^ e * deltaSet (minusArc N t)).natDegree ≤ 2 * t + 1 := by
    exact (natDegree_sub_le _ _).trans (max_le (facet_pow_natDegree_le _)
      (hXδ.trans (by omega)))
  unfold facetNumerator
  have hXQ : ((X : ℝ[X]) * facetMultiplier N r t).natDegree ≤
      1 + ((2 * (r - t) - 3) + (N - 2 * r)) :=
    natDegree_mul_le_of_le (by simp : (X : ℝ[X]).natDegree ≤ 1) hQ
  exact (natDegree_mul_le_of_le hXQ hbr).trans (by omega)

@[simp] theorem facetNumerator_coeff_zero (N r t e : ℕ) :
    (facetNumerator N r t e).coeff 0 = 0 := by
  simp [facetNumerator, mul_assoc]

end HGM.Dwork
