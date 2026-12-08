import HGM.Core.Meyer.LegendreNormalizePositive

/-!
# Rational coefficients and signs in ternary Legendre normalization

This is a reduction theorem.  Its sole arithmetic input is the explicitly
stated normalized Legendre sufficiency theorem.
-/

namespace HGM.Core.Meyer

open HGM.Core.MeyerDescent

theorem positive_rational_square_integer (a : ℚ) (ha : 0 < a) :
    ∃ n d : ℕ, 0 < n ∧ 0 < d ∧ (n : ℚ) = a * (d : ℚ) ^ 2 := by
  refine ⟨a.num.natAbs * a.den, a.den, ?_, a.den_pos, ?_⟩
  · exact Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr ha))) a.den_pos
  · have hnum : (a.num.natAbs : ℚ) = (a.num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (Int.castRingHom ℚ) (Int.natAbs_of_nonneg (Rat.num_pos.mpr ha).le)
    have hm : a * (a.den : ℚ) = (a.num : ℚ) :=
      (eq_div_iff (Nat.cast_ne_zero.mpr a.den_ne_zero)).mp a.num_div_den.symm
    rw [Nat.cast_mul, hnum, ← hm]
    ring

theorem positive_rat_localGlobal_of_legendre (hleg : LegendreSufficiency)
    (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      Isotropic (![(a : ℚ_[p]), (b : ℚ_[p]), -(c : ℚ_[p])] : Fin 3 → ℚ_[p])) :
    Isotropic (![a, b, -c] : Fin 3 → ℚ) := by
  obtain ⟨A, r, hA, hr, heA⟩ := positive_rational_square_integer a ha
  obtain ⟨B, s, hB, hs, heB⟩ := positive_rational_square_integer b hb
  obtain ⟨C, t, hC, ht, heC⟩ := positive_rational_square_integer c hc
  have equiv (K : Type) [Field K] [CharZero K] :
      Isotropic (![(A : K), (B : K), -(C : K)] : Fin 3 → K) ↔
        Isotropic (![(a : K), (b : K), -(c : K)] : Fin 3 → K) := by
    have hAK : (A : K) = (a : K) * (r : K) ^ 2 := by
      simpa using congrArg (algebraMap ℚ K) heA
    have hBK : (B : K) = (b : K) * (s : K) ^ 2 := by
      simpa using congrArg (algebraMap ℚ K) heB
    have hCK : -(C : K) = -(c : K) * (t : K) ^ 2 := by
      have hCK' : (C : K) = (c : K) * (t : K) ^ 2 := by
        simpa using congrArg (algebraMap ℚ K) heC
      rw [hCK']
      ring
    rw [hAK, hBK, hCK]
    exact isotropic_three_square_coordinates_iff _ _ _ _ _ _
      (Nat.cast_ne_zero.mpr hr.ne') (Nat.cast_ne_zero.mpr hs.ne')
      (Nat.cast_ne_zero.mpr ht.ne')
  apply (equiv ℚ).mp
  apply positive_nat_localGlobal_of_legendre hleg A B C hA hB hC
  intro p hp
  exact (equiv ℚ_[p]).mpr (hloc p)

theorem ternary_swap_right_iff {K : Type*} [Field K] (a b c : K) :
    TernaryIsotropic a b c ↔ TernaryIsotropic a c b := by
  constructor <;> rintro ⟨x, y, z, hne, hz⟩ <;>
    refine ⟨x, z, y, ?_, ?_⟩
  all_goals first | tauto | linear_combination hz

theorem ternary_neg_iff {K : Type*} [Field K] (a b c : K) :
    TernaryIsotropic (-a) (-b) (-c) ↔ TernaryIsotropic a b c := by
  simpa only [neg_one_mul] using
    ternary_scale_iff a b c (-1) (neg_ne_zero.mpr one_ne_zero)

theorem not_ternary_isotropic_of_positive (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ¬ TernaryIsotropic a b c := by
  rintro ⟨x, y, z, hne, hz⟩
  have hax : 0 ≤ a * x ^ 2 := mul_nonneg ha.le (sq_nonneg x)
  have hby : 0 ≤ b * y ^ 2 := mul_nonneg hb.le (sq_nonneg y)
  have hcz : 0 ≤ c * z ^ 2 := mul_nonneg hc.le (sq_nonneg z)
  have hx : x = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show a * x ^ 2 = 0 by linarith)).resolve_left ha.ne')
  have hy : y = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show b * y ^ 2 = 0 by linarith)).resolve_left hb.ne')
  have hz' : z = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show c * z ^ 2 = 0 by linarith)).resolve_left hc.ne')
  simp_all

private theorem ternary_pos_pos_neg_of_legendre (hleg : LegendreSufficiency)
    (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : c < 0)
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) :
    TernaryIsotropic a b c := by
  have h := positive_rat_localGlobal_of_legendre hleg a b (-c) ha hb (neg_pos.mpr hc)
    (fun p _ => (isotropic_three_iff _ _ _).mpr (by simpa using hloc p))
  simpa using (isotropic_three_iff _ _ _).mp h

private theorem ternary_pos_neg_pos_of_legendre (hleg : LegendreSufficiency)
    (a b c : ℚ) (ha : 0 < a) (hb : b < 0) (hc : 0 < c)
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) :
    TernaryIsotropic a b c := by
  apply (ternary_swap_right_iff a b c).mpr
  exact ternary_pos_pos_neg_of_legendre hleg a c b ha hc hb
    (fun p _ => (ternary_swap_right_iff _ _ _).mp (hloc p))

private theorem ternary_neg_pos_pos_of_legendre (hleg : LegendreSufficiency)
    (a b c : ℚ) (ha : a < 0) (hb : 0 < b) (hc : 0 < c)
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) :
    TernaryIsotropic a b c := by
  apply (ternary_swap_outer_iff a b c).mpr
  exact ternary_pos_pos_neg_of_legendre hleg c b a hc hb ha
    (fun p _ => (ternary_swap_outer_iff _ _ _).mp (hloc p))

/-- The complete rational ternary reduction to normalized Legendre
sufficiency. Real solubility excludes the two definite sign patterns. -/
theorem ternary_rational_localGlobal_of_legendre (hleg : LegendreSufficiency)
    (a b c : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hreal : TernaryIsotropic (a : ℝ) (b : ℝ) (c : ℝ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) :
    TernaryIsotropic a b c := by
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc
  · exfalso
    apply not_ternary_isotropic_of_positive (-(a : ℝ)) (-(b : ℝ)) (-(c : ℝ))
      (by exact_mod_cast neg_pos.mpr ha) (by exact_mod_cast neg_pos.mpr hb)
      (by exact_mod_cast neg_pos.mpr hc)
    exact (ternary_neg_iff _ _ _).mpr hreal
  · apply (ternary_neg_iff a b c).mp
    apply ternary_pos_pos_neg_of_legendre hleg (-a) (-b) (-c)
      (neg_pos.mpr ha) (neg_pos.mpr hb) (neg_neg_of_pos hc)
    intro p hp
    simpa using (ternary_neg_iff _ _ _).mpr (hloc p)
  · apply (ternary_neg_iff a b c).mp
    apply ternary_pos_neg_pos_of_legendre hleg (-a) (-b) (-c)
      (neg_pos.mpr ha) (neg_neg_of_pos hb) (neg_pos.mpr hc)
    intro p hp
    simpa using (ternary_neg_iff _ _ _).mpr (hloc p)
  · exact ternary_neg_pos_pos_of_legendre hleg a b c ha hb hc hloc
  · apply (ternary_neg_iff a b c).mp
    apply ternary_neg_pos_pos_of_legendre hleg (-a) (-b) (-c)
      (neg_neg_of_pos ha) (neg_pos.mpr hb) (neg_pos.mpr hc)
    intro p hp
    simpa using (ternary_neg_iff _ _ _).mpr (hloc p)
  · exact ternary_pos_neg_pos_of_legendre hleg a b c ha hb hc hloc
  · exact ternary_pos_pos_neg_of_legendre hleg a b c ha hb hc hloc
  · exact False.elim (not_ternary_isotropic_of_positive (a : ℝ) (b : ℝ) (c : ℝ)
      (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) hreal)

end HGM.Core.Meyer
