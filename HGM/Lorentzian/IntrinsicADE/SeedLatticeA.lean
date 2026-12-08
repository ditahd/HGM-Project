import HGM.Lorentzian.Classification.McKeeSmythLattice

/-! # Moments of the primitive generic A pair -/

namespace HGM.Lorentzian

open Polynomial Classification McKeeSmyth.InterlacingData

private lemma geomSum_coeff_ite (n k : ℕ) :
    (geomSum n).coeff k = if k < n then 1 else 0 := by
  simp [geomSum, finset_sum_coeff, coeff_X_pow]

/-- With a geometric sum as denominator, the recurrence gives partial sums
of the positive-index moments directly. -/
private lemma geomSum_moments (p : ℤ[X]) {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ t ∈ Finset.Ico 1 (k + 1), momentSeq p (geomSum (m + 1)) m t =
      p.coeff (m - k) - 1 := by
  let f := momentSeq p (geomSum (m + 1)) m
  have hc (t : ℕ) : (geomSum (m + 1)).coeff (m - t) = 1 := by
    rw [geomSum_coeff_ite, if_pos (by omega)]
  have hr := momentSeq_succ_le p (geomSum (m + 1)) m (k - 1) (by omega)
  simp only [show k - 1 + 1 = k by omega, coeff_sub, hc, one_mul] at hr
  have he : ∑ t ∈ Finset.Ico 1 k, f (k - t) = ∑ t ∈ Finset.Ico 1 k, f t := by
    rw [Finset.sum_Ico_reflect f 1 (by omega)]
    simp
  rw [Finset.sum_Ico_succ_top hk, hr, he]
  simp [f]

private lemma geomSum_moment_diff (p : ℤ[X]) {m k : ℕ}
    (hp : p.coeff m = 1) (hk : 1 ≤ k) (hkm : k ≤ m) :
    momentSeq p (geomSum (m + 1)) m k = p.coeff (m - k) - p.coeff (m - k + 1) := by
  have h := geomSum_moments p hk hkm
  rw [Finset.sum_Ico_succ_top hk] at h
  by_cases h1 : k = 1
  · subst k
    simpa [show m - 1 + 1 = m by omega, hp] using h
  · have h' := geomSum_moments p (m := m) (k := k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega, show m - (k - 1) = m - k + 1 by omega] at h'
    rw [h'] at h
    linarith

/-- Up through the core rank the only positive-index contributions occur at
`j` and `m + 1 - j`. They add even when the two indices coincide. -/
theorem genericA_moment {m j k : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) (hkm : k ≤ m) :
    momentSeq (GenericSeed.A m j).rawPair.2 (GenericSeed.A m j).rawPair.1 m k =
      if k = 0 then 2 else -(if k = j then 1 else 0) - (if k = m + 1 - j then 1 else 0) := by
  by_cases hk : k = 0
  · subst k
    simp [momentSeq]
  rw [if_neg hk]
  let p := (X ^ j - 1) * geomSum (m + 1 - j)
  have hp : p.coeff m = 1 := by
    simp only [p, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', if_pos hjm,
      geomSum_coeff_ite, if_pos (show m - j < m + 1 - j by omega),
      if_neg (show ¬ m < m + 1 - j by omega), sub_zero]
  change momentSeq p (geomSum (m + 1)) m k = _
  rw [geomSum_moment_diff p hp (by omega) hkm]
  have he : (X - 1) * p = X ^ (m + 1) - X ^ (m + 1 - j) - X ^ j + 1 := by
    dsimp only [p]
    rw [mul_left_comm, X_sub_one_mul_geomSum, sub_mul, mul_sub, ← pow_add,
      show j + (m + 1 - j) = m + 1 by omega]
    ring
  have h := congrArg (fun q : ℤ[X] => q.coeff (m - k + 1)) he
  simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul, coeff_add, coeff_one, coeff_X_pow,
    if_neg (show m - k + 1 ≠ m + 1 by omega), if_neg (show m - k + 1 ≠ 0 by omega),
    show m - k + 1 = m + 1 - j ↔ k = j by omega,
    show m - k + 1 = j ↔ k = m + 1 - j by omega, zero_sub, add_zero] at h
  exact h

end HGM.Lorentzian
