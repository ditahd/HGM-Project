import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.Linarith

/-! # Primitive integral null vectors for the binary discriminant

The zero locus of `b² - 4ac` has primitive integral vectors precisely given
by the positive and negative Veronese parametrizations of coprime pairs.
The primitivity here is the full three-coordinate Bézout condition.
-/

namespace HGM.LThreeNull

/-- A discriminant-null integer vector has even middle coordinate. -/
theorem null_middle_even {a b c : ℤ} (h : b ^ 2 = 4 * a * c) :
    ∃ d : ℤ, b = 2 * d ∧ d ^ 2 = a * c := by
  have he : Even (b ^ 2) := ⟨2 * a * c, by nlinarith [h]⟩
  obtain ⟨d, hd⟩ := (Int.even_pow' (by decide : (2 : ℕ) ≠ 0)).mp he
  have hb : b = 2 * d := by nlinarith
  refine ⟨d, hb, ?_⟩
  rw [hb] at h
  nlinarith [h]

/-- In a primitive discriminant-null vector, the outer coordinates are coprime.
This uses divisibility of squares, so it applies also when a coordinate vanishes. -/
theorem null_outer_coprime {a b c : ℤ} (h : b ^ 2 = 4 * a * c)
    (hp : ∃ x y z : ℤ, x * a + y * b + z * c = 1) : IsCoprime a c := by
  obtain ⟨d, hb, hd⟩ := null_middle_even h
  have hga : (Int.gcd a c : ℤ) ∣ a := Int.gcd_dvd_left a c
  have hgc : (Int.gcd a c : ℤ) ∣ c := Int.gcd_dvd_right a c
  have hgd : (Int.gcd a c : ℤ) ∣ d := by
    apply (Int.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [hd, sq]
    exact mul_dvd_mul hga hgc
  have hgb : (Int.gcd a c : ℤ) ∣ b := by
    rw [hb]
    exact hgd.mul_left 2
  obtain ⟨x, y, z, hp⟩ := hp
  have hg1 : (Int.gcd a c : ℤ) ∣ 1 := by
    rw [← hp]
    exact dvd_add (dvd_add (hga.mul_left x) (hgb.mul_left y)) (hgc.mul_left z)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hg1)

private theorem exists_sq_of_nonneg_coprime_mul {a c d : ℤ}
    (hac : IsCoprime a c) (hd : d ^ 2 = a * c) (ha : 0 ≤ a) :
    ∃ u : ℤ, a = u ^ 2 := by
  obtain ⟨u, hu | hu⟩ := Int.sq_of_isCoprime hac hd.symm
  · exact ⟨u, hu⟩
  · exact ⟨u, by nlinarith [sq_nonneg u]⟩

/-- Nonnegative primitive factorizations of a square are products of coprime squares,
with the sign of the square root absorbed in the second parameter. -/
theorem coprime_square_factorization {a c d : ℤ} (hac : IsCoprime a c)
    (hd : d ^ 2 = a * c) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ u v : ℤ, IsCoprime u v ∧ a = u ^ 2 ∧ d = u * v ∧ c = v ^ 2 := by
  obtain ⟨u, hu⟩ := exists_sq_of_nonneg_coprime_mul hac hd ha
  obtain ⟨v, hv⟩ := exists_sq_of_nonneg_coprime_mul hac.symm
    (by simpa only [mul_comm] using hd) hc
  have huv : IsCoprime u v := by
    apply (IsCoprime.pow_iff (by decide : 0 < (2 : ℕ)) (by decide : 0 < (2 : ℕ))).mp
    simpa only [← hu, ← hv] using hac
  have hdsq : d ^ 2 = (u * v) ^ 2 := by rw [hd, hu, hv]; ring
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hdsq) with hpos | hneg
  · exact ⟨u, v, huv, hu, hpos, hv⟩
  · exact ⟨u, -v, huv.neg_right, hu, by nlinarith [hneg], by simpa using hv⟩

/-- Exact primitive integral classification of the discriminant-null cone. -/
theorem primitive_null_classification {a b c : ℤ}
    (h : b ^ 2 = 4 * a * c)
    (hp : ∃ x y z : ℤ, x * a + y * b + z * c = 1) :
    ∃ u v : ℤ, IsCoprime u v ∧
      ((a = u ^ 2 ∧ b = 2 * u * v ∧ c = v ^ 2) ∨
       (a = -(u ^ 2) ∧ b = -(2 * u * v) ∧ c = -(v ^ 2))) := by
  obtain ⟨d, hb, hd⟩ := null_middle_even h
  have hac := null_outer_coprime h hp
  have hsign : 0 ≤ a * c := by rw [← hd]; exact sq_nonneg d
  rcases mul_nonneg_iff.mp hsign with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · obtain ⟨u, v, huv, hu, hd', hv⟩ := coprime_square_factorization hac hd ha hc
    exact ⟨u, v, huv, Or.inl ⟨hu, by rw [hb, hd']; ring, hv⟩⟩
  · obtain ⟨u, v, huv, hu, hd', hv⟩ := coprime_square_factorization hac.neg_neg
      (show (-d) ^ 2 = (-a) * (-c) by nlinarith [hd])
      (neg_nonneg.mpr ha) (neg_nonneg.mpr hc)
    exact ⟨u, v, huv, Or.inr ⟨by nlinarith, by rw [hb]; nlinarith [hd'], by nlinarith⟩⟩

end HGM.LThreeNull
