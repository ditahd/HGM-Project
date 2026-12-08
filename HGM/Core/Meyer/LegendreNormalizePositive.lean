import HGM.Core.Meyer.LegendreNormalize

/-! # Product induction for positive ternary Legendre normalization -/

namespace HGM.Core.Meyer

variable {K : Type*} [Field K] [CharZero K]

private theorem positive_square_first (a b c p : ℕ) (hp : p ≠ 0) :
    Isotropic (![((p * p * a : ℕ) : K), (b : K), -(c : K)] : Fin 3 → K) ↔
      Isotropic (![(a : K), (b : K), -(c : K)] : Fin 3 → K) := by
  simpa only [Nat.cast_mul] using
    isotropic_three_square_first_iff (a : K) (b : K) (-(c : K)) (p : K)
      (Nat.cast_ne_zero.mpr hp)

private theorem positive_square_second (a b c p : ℕ) (hp : p ≠ 0) :
    Isotropic (![(a : K), ((p * p * b : ℕ) : K), -(c : K)] : Fin 3 → K) ↔
      Isotropic (![(a : K), (b : K), -(c : K)] : Fin 3 → K) := by
  simpa only [Nat.cast_mul, one_pow, mul_one, pow_two, mul_assoc,
    mul_left_comm, mul_comm] using
    isotropic_three_square_coordinates_iff (a : K) (b : K) (-(c : K))
      1 (p : K) 1 one_ne_zero (Nat.cast_ne_zero.mpr hp) one_ne_zero

private theorem positive_square_third (a b c p : ℕ) (hp : p ≠ 0) :
    Isotropic (![(a : K), (b : K), -((p * p * c : ℕ) : K)] : Fin 3 → K) ↔
      Isotropic (![(a : K), (b : K), -(c : K)] : Fin 3 → K) := by
  simpa only [Nat.cast_mul, one_pow, mul_one, pow_two, neg_mul, mul_neg,
    mul_assoc, mul_left_comm, mul_comm] using
    isotropic_three_square_coordinates_iff (a : K) (b : K) (-(c : K))
      1 1 (p : K) one_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hp)

private theorem positive_transfer_first_second (a b c p : ℕ) (hp : p ≠ 0) :
    Isotropic (![((p * a : ℕ) : K), ((p * b : ℕ) : K), -(c : K)] : Fin 3 → K) ↔
      Isotropic (![(a : K), (b : K), -((p * c : ℕ) : K)] : Fin 3 → K) := by
  simpa only [Nat.cast_mul, mul_neg] using
    isotropic_three_transfer_iff (a : K) (b : K) (-(c : K)) (p : K)
      (Nat.cast_ne_zero.mpr hp)

private theorem positive_transfer_first_third (a b c p : ℕ) (hp : p ≠ 0) :
    Isotropic (![((p * a : ℕ) : K), (b : K), -((p * c : ℕ) : K)] : Fin 3 → K) ↔
      Isotropic (![(a : K), ((p * b : ℕ) : K), -(c : K)] : Fin 3 → K) := by
  rw [isotropic_three_iff, isotropic_three_iff]
  simp only [Nat.cast_mul]
  calc
    _ ↔ HGM.Core.MeyerDescent.TernaryIsotropic
        ((p : K) * ((p : K) * (a : K))) ((p : K) * (b : K))
        ((p : K) * (-((p : K) * (c : K)))) :=
      (ternary_scale_iff ((p : K) * (a : K)) (b : K)
        (-((p : K) * (c : K))) (p : K) (Nat.cast_ne_zero.mpr hp)).symm
    _ ↔ _ := by
      convert ternary_square_coordinates_iff (a : K) ((p : K) * (b : K))
        (-(c : K)) (p : K) 1 (p : K) (Nat.cast_ne_zero.mpr hp)
        one_ne_zero (Nat.cast_ne_zero.mpr hp) using 1; ring

private theorem positive_transfer_second_third (a b c p : ℕ) (hp : p ≠ 0) :
    Isotropic (![(a : K), ((p * b : ℕ) : K), -((p * c : ℕ) : K)] : Fin 3 → K) ↔
      Isotropic (![ ((p * a : ℕ) : K), (b : K), -(c : K)] : Fin 3 → K) := by
  rw [isotropic_three_iff, isotropic_three_iff]
  simp only [Nat.cast_mul]
  calc
    _ ↔ HGM.Core.MeyerDescent.TernaryIsotropic
        ((p : K) * (a : K)) ((p : K) * ((p : K) * (b : K)))
        ((p : K) * (-((p : K) * (c : K)))) :=
      (ternary_scale_iff (a : K) ((p : K) * (b : K))
        (-((p : K) * (c : K))) (p : K) (Nat.cast_ne_zero.mpr hp)).symm
    _ ↔ _ := by
      convert ternary_square_coordinates_iff ((p : K) * (a : K)) (b : K)
        (-(c : K)) 1 (p : K) (p : K) one_ne_zero
        (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hp) using 1; ring

private theorem product_lt_mul (a b c p : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hp : 1 < p) : a * b * c < p * (a * b * c) :=
  lt_mul_of_one_lt_left (by positivity) hp

/-- Positive integral ternary local–global follows from just the squarefree,
pairwise-coprime case.  Every recursive call has a smaller coefficient product. -/
theorem positive_nat_localGlobal_of_legendre (hleg : LegendreSufficiency)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      Isotropic (![(a : ℚ_[p]), (b : ℚ_[p]), -(c : ℚ_[p])] : Fin 3 → ℚ_[p])) :
    Isotropic (![(a : ℚ), (b : ℚ), -(c : ℚ)] : Fin 3 → ℚ) := by
  have aux : ∀ n : ℕ, ∀ a b c : ℕ, a * b * c = n →
      0 < a → 0 < b → 0 < c →
      (∀ (p : ℕ) [Fact p.Prime],
        Isotropic (![(a : ℚ_[p]), (b : ℚ_[p]), -(c : ℚ_[p])] : Fin 3 → ℚ_[p])) →
      Isotropic (![(a : ℚ), (b : ℚ), -(c : ℚ)] : Fin 3 → ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b c hn ha hb hc hloc
      by_cases hsa : Squarefree a
      · by_cases hsb : Squarefree b
        · by_cases hsc : Squarefree c
          · by_cases hab : a.Coprime b
            · by_cases hac : a.Coprime c
              · by_cases hbc : b.Coprime c
                · exact hleg a b c ha hb hc hsa hsb hsc hab hac hbc hloc
                · obtain ⟨p, hp, hpb, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbc
                  obtain ⟨b', rfl⟩ := hpb
                  obtain ⟨c', rfl⟩ := hpc
                  have hb' : 0 < b' := by nlinarith
                  have hc' : 0 < c' := by nlinarith
                  have hsmall : (p * a) * b' * c' < n := by
                    rw [← hn]
                    have h := product_lt_mul (p * a) b' c' p (Nat.mul_pos hp.pos ha)
                      hb' hc' hp.one_lt
                    convert h using 1; ring
                  apply (positive_transfer_second_third (K := ℚ) a b' c' p hp.ne_zero).mpr
                  apply ih _ hsmall (p * a) b' c' rfl (Nat.mul_pos hp.pos ha) hb' hc'
                  intro q hq
                  exact (positive_transfer_second_third a b' c' p hp.ne_zero).mp (hloc q)
              · obtain ⟨p, hp, hpa, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hac
                obtain ⟨a', rfl⟩ := hpa
                obtain ⟨c', rfl⟩ := hpc
                have ha' : 0 < a' := by nlinarith
                have hc' : 0 < c' := by nlinarith
                have hsmall : a' * (p * b) * c' < n := by
                  rw [← hn]
                  have h := product_lt_mul a' (p * b) c' p ha'
                    (Nat.mul_pos hp.pos hb) hc' hp.one_lt
                  convert h using 1; ring
                apply (positive_transfer_first_third (K := ℚ) a' b c' p hp.ne_zero).mpr
                apply ih _ hsmall a' (p * b) c' rfl ha' (Nat.mul_pos hp.pos hb) hc'
                intro q hq
                exact (positive_transfer_first_third a' b c' p hp.ne_zero).mp (hloc q)
            · obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
              obtain ⟨a', rfl⟩ := hpa
              obtain ⟨b', rfl⟩ := hpb
              have ha' : 0 < a' := by nlinarith
              have hb' : 0 < b' := by nlinarith
              have hsmall : a' * b' * (p * c) < n := by
                rw [← hn]
                have h := product_lt_mul a' b' (p * c) p ha' hb'
                  (Nat.mul_pos hp.pos hc) hp.one_lt
                convert h using 1; ring
              apply (positive_transfer_first_second (K := ℚ) a' b' c p hp.ne_zero).mpr
              apply ih _ hsmall a' b' (p * c) rfl ha' hb' (Nat.mul_pos hp.pos hc)
              intro q hq
              exact (positive_transfer_first_second a' b' c p hp.ne_zero).mp (hloc q)
          · obtain ⟨p, hp, hpc⟩ : ∃ p, p.Prime ∧ p * p ∣ c := by
              by_contra! h
              exact hsc (Nat.squarefree_iff_prime_squarefree.mpr h)
            obtain ⟨c', rfl⟩ := hpc
            have hc' : 0 < c' := by nlinarith
            have hsmall : a * b * c' < n := by
              rw [← hn]
              have h := product_lt_mul a b c' (p * p) ha hb hc' (by nlinarith [hp.two_le] : 1 < p * p)
              convert h using 1; ring
            apply (positive_square_third (K := ℚ) a b c' p hp.ne_zero).mpr
            apply ih _ hsmall a b c' rfl ha hb hc'
            intro q hq
            exact (positive_square_third a b c' p hp.ne_zero).mp (hloc q)
        · obtain ⟨p, hp, hpb⟩ : ∃ p, p.Prime ∧ p * p ∣ b := by
            by_contra! h
            exact hsb (Nat.squarefree_iff_prime_squarefree.mpr h)
          obtain ⟨b', rfl⟩ := hpb
          have hb' : 0 < b' := by nlinarith
          have hsmall : a * b' * c < n := by
            rw [← hn]
            have h := product_lt_mul a b' c (p * p) ha hb' hc (by nlinarith [hp.two_le] : 1 < p * p)
            convert h using 1; ring
          apply (positive_square_second (K := ℚ) a b' c p hp.ne_zero).mpr
          apply ih _ hsmall a b' c rfl ha hb' hc
          intro q hq
          exact (positive_square_second a b' c p hp.ne_zero).mp (hloc q)
      · obtain ⟨p, hp, hpa⟩ : ∃ p, p.Prime ∧ p * p ∣ a := by
          by_contra! h
          exact hsa (Nat.squarefree_iff_prime_squarefree.mpr h)
        obtain ⟨a', rfl⟩ := hpa
        have ha' : 0 < a' := by nlinarith
        have hsmall : a' * b * c < n := by
          rw [← hn]
          have h := product_lt_mul a' b c (p * p) ha' hb hc (by nlinarith [hp.two_le] : 1 < p * p)
          convert h using 1; ring
        apply (positive_square_first (K := ℚ) a' b c p hp.ne_zero).mpr
        apply ih _ hsmall a' b c rfl ha' hb hc
        intro q hq
        exact (positive_square_first a' b c p hp.ne_zero).mp (hloc q)
  exact aux (a * b * c) a b c rfl ha hb hc hloc

end HGM.Core.Meyer
