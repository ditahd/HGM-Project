import HGM.Lorentzian.Classification.PolynomialModel

/-!
# Part II, Table 1 & §7.1: The Seven Named Hypergeometric Families

This module defines all seven parameterized FMS families (`M1`, `M2`, `M3`, `N1`, `N2`, `N3`, `N4`)
in odd degree `n ≥ 5` with their exact Table 1 admissibility predicates, constructs their explicit
integer core polynomials `(P, Q) ∈ ℤ[X] × ℤ[X]` and canonical `HGM.Triple`s, verifies the exact
Table 1 spectral-pair formulas for `f` and `g`, and establishes all cross-family and spectral-duality
coincidences among the Table 1 families.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-! ### 1. Elementary cyclotomic building blocks in `ℤ[X]` -/

/-- `∑_{i=0}^{m-1} X^i` (`(X^m - 1) / (X - 1)`). -/
def geomSum (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, X ^ i

/-- `∑_{i=0}^{m-1} (-1)^i X^i` (`(X^m + 1) / (X + 1)` for odd `m`). -/
def altSum (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, C ((-1 : ℤ) ^ i) * X ^ i

/-- `∑_{i=0}^{m-1} X^{2i}` (`(X^{2m} - 1) / (X^2 - 1)`). -/
def evenGeomSum (m : ℕ) : ℤ[X] := ∑ i ∈ Finset.range m, X ^ (2 * i)

/-- `∑_{i=0}^{k-1} X^{ℓ i}` (`(X^{ℓ k} - 1) / (X^ℓ - 1)`). -/
def blockGeomSum (ℓ k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range k, X ^ (ℓ * i)

/-- `∑_{i=0}^{k-1} (-1)^i X^{ℓ i}` (`(X^{ℓ k} + 1) / (X^ℓ + 1)` for odd `k`). -/
def blockAltSum (ℓ k : ℕ) : ℤ[X] := ∑ i ∈ Finset.range k, C ((-1 : ℤ) ^ i) * X ^ (ℓ * i)

theorem X_sub_one_mul_geomSum (m : ℕ) : (X - 1 : ℤ[X]) * geomSum m = X ^ m - 1 := by
  unfold geomSum; rw [mul_comm]; exact geom_sum_mul X m

theorem X_add_one_mul_altSum {m : ℕ} (hodd : Odd m) : (X + 1 : ℤ[X]) * altSum m = X ^ m + 1 := by
  have h1 : altSum m = (geomSum m).comp (-X) := by
    unfold altSum geomSum
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.pow_comp, Polynomial.X_comp, neg_pow (X : ℤ[X]) i]; simp
  have h2 := congrArg (fun P : ℤ[X] => P.comp (-X)) (X_sub_one_mul_geomSum m)
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp] at h2
  rw [← h1] at h2
  have hneg : (-X : ℤ[X]) ^ m = -(X ^ m) := by
    rw [neg_pow, hodd.neg_one_pow, neg_one_mul]
  rw [hneg] at h2
  linear_combination -h2

theorem X_sq_sub_one_mul_evenGeomSum (m : ℕ) :
    (X ^ 2 - 1 : ℤ[X]) * evenGeomSum m = X ^ (2 * m) - 1 := by
  unfold evenGeomSum
  have h := geom_sum_mul (X ^ 2 : ℤ[X]) m
  rw [mul_comm] at h
  simpa only [← pow_mul] using h

theorem X_pow_sub_one_mul_blockGeomSum (ℓ k : ℕ) :
    (X ^ ℓ - 1 : ℤ[X]) * blockGeomSum ℓ k = X ^ (ℓ * k) - 1 := by
  unfold blockGeomSum
  have h := geom_sum_mul (X ^ ℓ : ℤ[X]) k
  rw [mul_comm] at h
  simpa only [← pow_mul] using h

theorem X_pow_add_one_mul_blockAltSum {ℓ k : ℕ} (hodd : Odd k) :
    (X ^ ℓ + 1 : ℤ[X]) * blockAltSum ℓ k = X ^ (ℓ * k) + 1 := by
  have h1 : blockAltSum ℓ k = (altSum k).comp (X ^ ℓ) := by
    unfold blockAltSum altSum
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]
  have h2 := congrArg (fun P : ℤ[X] => P.comp (X ^ ℓ)) (X_add_one_mul_altSum hodd)
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.one_comp] at h2
  rw [← h1, ← pow_mul] at h2
  exact h2

theorem geomSum_eq_blockGeomSum (m : ℕ) : geomSum m = blockGeomSum 1 m := by
  unfold geomSum blockGeomSum; simp

theorem evenGeomSum_eq_blockGeomSum (m : ℕ) : evenGeomSum m = blockGeomSum 2 m := rfl

theorem altSum_eq_blockAltSum (m : ℕ) : altSum m = blockAltSum 1 m := by
  unfold altSum blockAltSum; simp

/-! ### 2. Coefficient, degree, monicity, reciprocity, and evaluation lemmas -/

theorem coeff_blockGeomSum (ℓ k : ℕ) (hℓ : 0 < ℓ) (n : ℕ) :
    (blockGeomSum ℓ k).coeff n = if ℓ ∣ n ∧ n / ℓ < k then 1 else 0 := by
  unfold blockGeomSum
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases h : ℓ ∣ n ∧ n / ℓ < k
  · rw [if_pos h, Finset.sum_eq_single (n / ℓ)]
    · rw [if_pos (Nat.mul_div_cancel' h.1).symm]
    · intro i _ hne; rw [if_neg]; intro heq; apply hne
      have : n / ℓ = (ℓ * i) / ℓ := by rw [heq]
      rw [Nat.mul_div_cancel_left i hℓ] at this; exact this.symm
    · intro hmem; exact (hmem (Finset.mem_range.mpr h.2)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro i hi
    rw [if_neg]; intro heq; apply h
    refine ⟨⟨i, heq⟩, ?_⟩
    rw [heq, Nat.mul_div_cancel_left i hℓ]
    exact Finset.mem_range.mp hi

theorem blockGeomSum_natDegree_and_monic {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 1 ≤ k) :
    (blockGeomSum ℓ k).natDegree = ℓ * (k - 1) ∧ (blockGeomSum ℓ k).Monic := by
  have htop : (blockGeomSum ℓ k).coeff (ℓ * (k - 1)) = 1 := by
    rw [coeff_blockGeomSum ℓ k hℓ, if_pos ⟨dvd_mul_right ℓ _, by rw [Nat.mul_div_cancel_left _ hℓ]; omega⟩]
  have hgt : ∀ n, ℓ * (k - 1) < n → (blockGeomSum ℓ k).coeff n = 0 := by
    intro n hn
    rw [coeff_blockGeomSum ℓ k hℓ, if_neg]
    rintro ⟨hdvd, hlt⟩
    have : n = ℓ * (n / ℓ) := (Nat.mul_div_cancel' hdvd).symm
    have hle : n / ℓ ≤ k - 1 := by omega
    have : n ≤ ℓ * (k - 1) := by rw [this]; exact Nat.mul_le_mul_left ℓ hle
    omega
  have hdeg : (blockGeomSum ℓ k).natDegree = ℓ * (k - 1) := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [htop]; norm_num)
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]

theorem blockGeomSum_reverse {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 1 ≤ k) :
    (blockGeomSum ℓ k).reverse = blockGeomSum ℓ k := by
  have hdeg := (blockGeomSum_natDegree_and_monic hℓ hk).1
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hle : n ≤ ℓ * (k - 1)
  · rw [Polynomial.revAt_le hle, coeff_blockGeomSum ℓ k hℓ, coeff_blockGeomSum ℓ k hℓ]
    have hiff : (ℓ ∣ ℓ * (k - 1) - n ∧ (ℓ * (k - 1) - n) / ℓ < k) ↔ (ℓ ∣ n ∧ n / ℓ < k) := by
      constructor
      · rintro ⟨hd, _⟩
        have hdn : ℓ ∣ n := by
          have : n = ℓ * (k - 1) - (ℓ * (k - 1) - n) := (Nat.sub_sub_self hle).symm
          rw [this]; exact Nat.dvd_sub (dvd_mul_right ℓ _) hd
        refine ⟨hdn, ?_⟩
        obtain ⟨q, rfl⟩ := hdn
        rw [Nat.mul_div_cancel_left q hℓ]
        have : q ≤ k - 1 := Nat.le_of_mul_le_mul_left hle hℓ
        omega
      · rintro ⟨hd, hlt⟩
        obtain ⟨q, rfl⟩ := hd
        have hq : q ≤ k - 1 := by rw [Nat.mul_div_cancel_left q hℓ] at hlt; omega
        have hsub : ℓ * (k - 1) - ℓ * q = ℓ * (k - 1 - q) := (Nat.mul_sub_left_distrib ℓ (k - 1) q).symm
        rw [hsub]
        exact ⟨dvd_mul_right ℓ _, by rw [Nat.mul_div_cancel_left _ hℓ]; omega⟩
    by_cases hc : ℓ ∣ n ∧ n / ℓ < k
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hle)]

theorem eval_one_blockGeomSum (ℓ k : ℕ) : (blockGeomSum ℓ k).eval 1 = (k : ℤ) := by
  unfold blockGeomSum; simp [Polynomial.eval_finset_sum]

theorem eval_neg_one_blockGeomSum (ℓ k : ℕ) :
    (blockGeomSum ℓ k).eval (-1) = if Even ℓ then (k : ℤ) else if Even k then 0 else 1 := by
  unfold blockGeomSum
  rw [Polynomial.eval_finset_sum]
  split_ifs with hℓ hk
  · have h1 : ∀ i, (-1 : ℤ) ^ (ℓ * i) = 1 := fun i => by
      rw [pow_mul, hℓ.neg_one_pow, one_pow]
    simp [h1]
  · have hodd_ℓ : Odd ℓ := Nat.not_even_iff_odd.mp hℓ
    have h1 : ∀ i, (-1 : ℤ) ^ (ℓ * i) = (-1 : ℤ) ^ i := fun i => by
      rw [pow_mul, hodd_ℓ.neg_one_pow]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, h1]
    obtain ⟨m, rfl⟩ := hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + (m + 1) = (m + m) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hev : Even (m + m) := ⟨m, rfl⟩
      rw [hev.neg_one_pow, pow_succ, hev.neg_one_pow]; ring
  · have hodd_ℓ : Odd ℓ := Nat.not_even_iff_odd.mp hℓ
    have hodd_k : Odd k := Nat.not_even_iff_odd.mp hk
    have h1 : ∀ i, (-1 : ℤ) ^ (ℓ * i) = (-1 : ℤ) ^ i := fun i => by
      rw [pow_mul, hodd_ℓ.neg_one_pow]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, h1]
    obtain ⟨m, rfl⟩ := hodd_k
    clear hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hodd' : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [hodd'.neg_one_pow, pow_succ, hodd'.neg_one_pow]; ring

theorem coeff_blockAltSum (ℓ k : ℕ) (hℓ : 0 < ℓ) (n : ℕ) :
    (blockAltSum ℓ k).coeff n = if ℓ ∣ n ∧ n / ℓ < k then (-1 : ℤ) ^ (n / ℓ) else 0 := by
  unfold blockAltSum
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ℓ ∣ n ∧ n / ℓ < k
  · rw [if_pos h, Finset.sum_eq_single (n / ℓ)]
    · rw [if_pos (Nat.mul_div_cancel' h.1).symm]
    · intro i _ hne; rw [if_neg]; intro heq; apply hne
      have : n / ℓ = (ℓ * i) / ℓ := by rw [heq]
      rw [Nat.mul_div_cancel_left i hℓ] at this; exact this.symm
    · intro hmem; exact (hmem (Finset.mem_range.mpr h.2)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro i hi
    rw [if_neg]; intro heq; apply h
    refine ⟨⟨i, heq⟩, ?_⟩
    rw [heq, Nat.mul_div_cancel_left i hℓ]
    exact Finset.mem_range.mp hi

theorem blockAltSum_natDegree_and_monic {ℓ k : ℕ} (hℓ : 0 < ℓ) (hodd : Odd k) :
    (blockAltSum ℓ k).natDegree = ℓ * (k - 1) ∧ (blockAltSum ℓ k).Monic := by
  have hk : 1 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
  have hev : Even (k - 1) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by omega⟩
  have htop : (blockAltSum ℓ k).coeff (ℓ * (k - 1)) = 1 := by
    rw [coeff_blockAltSum ℓ k hℓ, if_pos ⟨dvd_mul_right ℓ _, by rw [Nat.mul_div_cancel_left _ hℓ]; omega⟩,
      Nat.mul_div_cancel_left _ hℓ, hev.neg_one_pow]
  have hgt : ∀ n, ℓ * (k - 1) < n → (blockAltSum ℓ k).coeff n = 0 := by
    intro n hn
    rw [coeff_blockAltSum ℓ k hℓ, if_neg]
    rintro ⟨hdvd, hlt⟩
    have : n = ℓ * (n / ℓ) := (Nat.mul_div_cancel' hdvd).symm
    have hle : n / ℓ ≤ k - 1 := by omega
    have : n ≤ ℓ * (k - 1) := by rw [this]; exact Nat.mul_le_mul_left ℓ hle
    omega
  have hdeg : (blockAltSum ℓ k).natDegree = ℓ * (k - 1) := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [htop]; norm_num)
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]

theorem blockAltSum_reverse {ℓ k : ℕ} (hℓ : 0 < ℓ) (hodd : Odd k) :
    (blockAltSum ℓ k).reverse = blockAltSum ℓ k := by
  have hk : 1 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
  have hev : Even (k - 1) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by omega⟩
  have hdeg := (blockAltSum_natDegree_and_monic hℓ hodd).1
  ext n
  rw [Polynomial.coeff_reverse, hdeg]
  by_cases hle : n ≤ ℓ * (k - 1)
  · rw [Polynomial.revAt_le hle, coeff_blockAltSum ℓ k hℓ, coeff_blockAltSum ℓ k hℓ]
    by_cases hc : ℓ ∣ n ∧ n / ℓ < k
    · obtain ⟨⟨q, rfl⟩, hlt⟩ := hc
      have hq : q ≤ k - 1 := by rw [Nat.mul_div_cancel_left q hℓ] at hlt; omega
      have hsub : ℓ * (k - 1) - ℓ * q = ℓ * (k - 1 - q) := (Nat.mul_sub_left_distrib ℓ (k - 1) q).symm
      rw [hsub, if_pos ⟨dvd_mul_right ℓ _, by rw [Nat.mul_div_cancel_left _ hℓ]; omega⟩,
        if_pos ⟨dvd_mul_right ℓ _, hlt⟩, Nat.mul_div_cancel_left _ hℓ, Nat.mul_div_cancel_left _ hℓ]
      have hpar : (-1 : ℤ) ^ (k - 1 - q) * (-1 : ℤ) ^ q = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hq, hev.neg_one_pow]
      rcases neg_one_pow_eq_or ℤ q with hq1 | hq1 <;> rw [hq1] at hpar ⊢ <;> linarith
    · rw [if_neg, if_neg hc]
      rintro ⟨hd, _⟩
      apply hc
      have hdn : ℓ ∣ n := by
        have : n = ℓ * (k - 1) - (ℓ * (k - 1) - n) := (Nat.sub_sub_self hle).symm
        rw [this]; exact Nat.dvd_sub (dvd_mul_right ℓ _) hd
      refine ⟨hdn, ?_⟩
      obtain ⟨q, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left q hℓ]
      have : q ≤ k - 1 := Nat.le_of_mul_le_mul_left hle hℓ
      omega
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hle)]

theorem eval_one_blockAltSum {ℓ k : ℕ} (hodd : Odd k) : (blockAltSum ℓ k).eval 1 = 1 := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (X_pow_add_one_mul_blockAltSum (ℓ := ℓ) hodd)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow] at h
  linarith

theorem eval_neg_one_blockAltSum {ℓ k : ℕ} (hodd_ℓ : Odd ℓ) (_hodd_k : Odd k) :
    (blockAltSum ℓ k).eval (-1) = (k : ℤ) := by
  unfold blockAltSum
  rw [Polynomial.eval_finset_sum]
  have h1 : ∀ i, (-1 : ℤ) ^ i * (-1 : ℤ) ^ (ℓ * i) = 1 := fun i => by
    rw [pow_mul, hodd_ℓ.neg_one_pow, ← pow_add, ← two_mul, pow_mul]; norm_num
  simp [h1]

theorem X_pow_add_one_natDegree_monic_rev {m : ℕ} (hm : 1 ≤ m) :
    (X ^ m + 1 : ℤ[X]).natDegree = m ∧ (X ^ m + 1 : ℤ[X]).Monic ∧
      (X ^ m + 1 : ℤ[X]).reverse = X ^ m + 1 := by
  have hmon : (X ^ m + 1 : ℤ[X]).Monic := by
    refine (Polynomial.monic_X_pow m).add_of_left ?_
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]; exact_mod_cast (show 0 < m by omega)
  have hdeg : (X ^ m + 1 : ℤ[X]).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
  refine ⟨hdeg, hmon, ?_⟩
  ext n
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_one]
  by_cases hle : n ≤ m
  · rw [Polynomial.revAt_le hle]
    by_cases hn0 : n = 0
    · subst hn0; simp [show m ≠ 0 by omega, show (0 : ℕ) ≠ m by omega]
    · by_cases hnm : n = m
      · subst hnm; simp [show n ≠ 0 by omega, show (0 : ℕ) ≠ n by omega]
      · have h1 : m - n ≠ m := by omega
        have h2 : m - n ≠ 0 := by omega
        simp [hn0, hnm, h1, h2]
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hle)]

/-! ### 3. General `HGM.CorePoly` and `HGM.Triple` constructors from `ℤ[X]` -/

/-- Lift an integer polynomial `P ∈ ℤ[X]` satisfying the core properties to an `HGM.CorePoly`. -/
def defectOfInt (P : ℤ[X]) (hmon : P.Monic) (hrev : P.reverse = P) (heven : Even P.natDegree)
    (h1 : P.eval 1 ≠ 0) (hm1 : P.eval (-1) ≠ 0) : HGM.CorePoly where
  poly := P.map (Int.castRingHom ℝ)
  monic := hmon.map (Int.castRingHom ℝ)
  reciprocal := by
    have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
    have hdeg : (P.map (Int.castRingHom ℝ)).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hinj P
    ext n
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_map, Polynomial.coeff_map]
    have hc : P.reverse.coeff n = P.coeff n := congrArg (fun Q : ℤ[X] => Q.coeff n) hrev
    rw [Polynomial.coeff_reverse] at hc
    rw [hc]
  even_degree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective P]; exact heven
  at_one_ne_zero := by
    have h := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) 1
    simp only [RingHom.comp_id, Polynomial.eval₂_id, map_one, Int.coe_castRingHom] at h
    rw [Polynomial.eval_map, ← h]
    exact_mod_cast h1
  at_neg_one_ne_zero := by
    have h := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℝ) (-1)
    simp only [RingHom.comp_id, Polynomial.eval₂_id, map_neg, map_one, Int.coe_castRingHom] at h
    rw [Polynomial.eval_map, ← h]
    exact_mod_cast hm1

/-- Coprimality in `ℝ[X]` from absence of common complex roots. -/
theorem isCoprime_real_of_no_common_complex_root {P Q : ℤ[X]} (hP : P.Monic) (_hQ : Q.Monic)
    (hno : ∀ z : ℂ, Polynomial.aeval z P = 0 → Polynomial.aeval z Q ≠ 0) :
    IsCoprime (P.map (Int.castRingHom ℝ)) (Q.map (Int.castRingHom ℝ)) := by
  let PR := P.map (Int.castRingHom ℝ)
  let QR := Q.map (Int.castRingHom ℝ)
  let g := EuclideanDomain.gcd PR QR
  have hg_dvd_P : g ∣ PR := EuclideanDomain.gcd_dvd_left PR QR
  have hg_dvd_Q : g ∣ QR := EuclideanDomain.gcd_dvd_right PR QR
  have hg_ne : g ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hg_dvd_P
    exact (hP.map (Int.castRingHom ℝ)).ne_zero hg_dvd_P
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < (g.map (algebraMap ℝ ℂ)).degree := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_eq_natDegree hg_ne]
      exact_mod_cast Nat.pos_of_ne_zero hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℝ ℂ)) (ne_of_gt hdeg_pos)
    have hgz : Polynomial.aeval z g = 0 := by
      rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hz
    have hPz : Polynomial.aeval z P = 0 := by
      obtain ⟨A, hA⟩ := hg_dvd_P
      have h1 : Polynomial.aeval z PR = 0 := by rw [hA, map_mul, hgz, zero_mul]
      have heq : Polynomial.aeval z P = Polynomial.aeval z PR := by
        change Polynomial.eval₂ (algebraMap ℤ ℂ) z P =
          Polynomial.eval₂ (algebraMap ℝ ℂ) z (P.map (Int.castRingHom ℝ))
        rw [Polynomial.eval₂_map]; congr 1
      rw [heq]; exact h1
    have hQz : Polynomial.aeval z Q = 0 := by
      obtain ⟨B, hB⟩ := hg_dvd_Q
      have h1 : Polynomial.aeval z QR = 0 := by rw [hB, map_mul, hgz, zero_mul]
      have heq : Polynomial.aeval z Q = Polynomial.aeval z QR := by
        change Polynomial.eval₂ (algebraMap ℤ ℂ) z Q =
          Polynomial.eval₂ (algebraMap ℝ ℂ) z (Q.map (Int.castRingHom ℝ))
        rw [Polynomial.eval₂_map]; congr 1
      rw [heq]; exact h1
    exact hno z hPz hQz
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0]
    have hc0 : g.coeff 0 ≠ 0 := fun h0 => hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0, h0, map_zero])
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  obtain ⟨u, hu⟩ := hg_unit
  refine ⟨EuclideanDomain.gcdA PR QR * (u⁻¹ : ℝ[X]ˣ), EuclideanDomain.gcdB PR QR * (u⁻¹ : ℝ[X]ˣ), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab PR QR
  have hmul : (PR * EuclideanDomain.gcdA PR QR + QR * EuclideanDomain.gcdB PR QR) * (u⁻¹ : ℝ[X]ˣ) = 1 := by
    rw [← hbez]
    change g * (u⁻¹ : ℝ[X]ˣ) = 1
    rw [← hu, Units.mul_inv]
  linear_combination hmul

/-- Helper: product of two integer polynomials preserves monicity, reciprocity, even degree,
and nonvanishing at `±1`. -/
theorem mul_defect_props {A B : ℤ[X]}
    (hAm : A.Monic) (hAr : A.reverse = A) (hAe : Even A.natDegree) (hA1 : A.eval 1 ≠ 0) (hAm1 : A.eval (-1) ≠ 0)
    (hBm : B.Monic) (hBr : B.reverse = B) (hBe : Even B.natDegree) (hB1 : B.eval 1 ≠ 0) (hBm1 : B.eval (-1) ≠ 0) :
    (A * B).Monic ∧ (A * B).reverse = A * B ∧ Even (A * B).natDegree ∧
      (A * B).eval 1 ≠ 0 ∧ (A * B).eval (-1) ≠ 0 := by
  have hdeg : (A * B).natDegree = A.natDegree + B.natDegree :=
    Polynomial.natDegree_mul hAm.ne_zero hBm.ne_zero
  have hrev : (A * B).reverse = A * B := by
    rw [Polynomial.reverse_mul_of_domain, hAr, hBr]
  exact ⟨hAm.mul hBm, hrev, hdeg ▸ hAe.add hBe,
    by rw [Polynomial.eval_mul]; exact mul_ne_zero hA1 hB1,
    by rw [Polynomial.eval_mul]; exact mul_ne_zero hAm1 hBm1⟩

/-- Helper: every complex root of `X^m - 1` or `X^m + 1` (`m ≥ 1`) lies on the unit circle. -/
theorem norm_eq_one_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 1 ≤ m) (h : z ^ m = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega)
    rw [one_pow] at this; linarith
  · have : 1 ^ m < ‖z‖ ^ m := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    rw [one_pow] at this; linarith

theorem norm_eq_one_of_pow_eq_neg_one {z : ℂ} {m : ℕ} (hm : 1 ≤ m) (h : z ^ m = -1) : ‖z‖ = 1 := by
  have h2 : z ^ (2 * m) = 1 := by rw [mul_comm, pow_mul, h]; norm_num
  exact norm_eq_one_of_pow_eq_one (by omega) h2

/-- Helper: Bezout coprimality on roots of unity! If `z^a = 1`, `z^b = 1`, and `gcd(a, b) = 1`, then `z = 1`. -/
theorem eq_one_of_pow_eq_one_coprime {z : ℂ} {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : z ^ a = 1) (hb : z ^ b = 1) : z = 1 := by
  have hz_ne : z ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rcases Nat.eq_zero_or_pos b with rfl | hposb
      · simp at hcop
      · rw [h0, zero_pow hposb.ne'] at hb; exact zero_ne_one hb
    · rw [h0, zero_pow hpos.ne'] at ha; exact zero_ne_one ha
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one] at hbez
  have h1 : z ^ (1 : ℤ) = (z ^ a) ^ (Nat.gcdA a b) * (z ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz_ne]
    congr 1
  rw [ha, hb, one_zpow, one_zpow, mul_one, zpow_one] at h1
  exact h1

/-- Helper: if `z^j = -1`, `z^(k+1) = 1`, `gcd(j, k + 1) = 1`, and `Even (k + 1)`, then `z = -1`! -/
theorem eq_neg_one_of_pow_neg_one_and_one {z : ℂ} {j m : ℕ} (hcop : Nat.Coprime j m)
    (hev : Even m) (hj : z ^ j = -1) (hm : z ^ m = 1) : z = -1 := by
  have hz_ne : z ≠ 0 := by
    intro h0
    have hmpos : 0 < m := by
      by_contra h0m; have : m = 0 := by omega
      subst this; rw [Nat.coprime_zero_right] at hcop; subst hcop; simp [h0] at hj
    rw [h0, zero_pow hmpos.ne'] at hm; exact zero_ne_one hm
  have hbez := Nat.gcd_eq_gcd_ab j m
  rw [hcop.gcd_eq_one] at hbez
  -- Since `m` is even and `1 = j * gcdA + m * gcdB`, `gcdA` must be odd!
  have hoddA : Odd (Nat.gcdA j m) := by
    obtain ⟨h, rfl⟩ := hev
    by_contra hnot
    rw [Int.not_odd_iff_even] at hnot
    obtain ⟨r, hr⟩ := hnot
    have h2 : (2 : ℤ) ∣ (1 : ℤ) := by
      rw [show (1 : ℤ) = ↑j * Nat.gcdA j (h + h) + ↑(h + h) * Nat.gcdB j (h + h) by exact_mod_cast hbez]
      exact dvd_add ⟨↑j * r, by rw [hr]; ring⟩ ⟨↑h * Nat.gcdB j (h + h), by push_cast; ring⟩
    omega
  have h1 : z ^ (1 : ℤ) = (z ^ j) ^ (Nat.gcdA j m) * (z ^ m) ^ (Nat.gcdB j m) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz_ne]
    congr 1
  rw [hj, hm, one_zpow, mul_one, zpow_one] at h1
  have hneg : (-1 : ℂ) ^ (Nat.gcdA j m) = -1 := hoddA.neg_one_zpow
  rw [hneg] at h1; exact h1

/-- Helper: if `z^m = -1` and `z^j = 1`, with `j / gcd(j, m)` odd, contradiction! -/
theorem false_of_pow_neg_one_and_pow_one_odd_quot {z : ℂ} {j m : ℕ}
    (hodd : Odd (j / Nat.gcd j m)) (hm : z ^ m = -1) (hj : z ^ j = 1) : False := by
  let d := Nat.gcd j m
  have hd_dvd_j : d ∣ j := Nat.gcd_dvd_left j m
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right j m
  have h1 : (z ^ j) ^ (m / d) = (z ^ m) ^ (j / d) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    calc j * (m / d) = (d * (j / d)) * (m / d) := by rw [Nat.mul_div_cancel' hd_dvd_j]
      _ = (d * (m / d)) * (j / d) := by ring
      _ = m * (j / d) := by rw [Nat.mul_div_cancel' hd_dvd_m]
  rw [hj, hm, one_pow, hodd.neg_one_pow] at h1
  norm_num at h1

/-! ### 4. The Seven FMS Families (Table 1) -/

/-- Unified enumeration of all seven parameterized FMS families of Table 1 (`tab:seven-families`).
Notice `M3(n - 2, n)` is included inside `M3` (endpoint `j = n - 2`, equal to `N4(1, 1, n)`). -/
inductive FMSParam where
  | M1 (j n : ℕ)
  | M2 (j n : ℕ)
  | M3 (j n : ℕ)
  | N1 (j k n : ℕ)
  | N2 (j k n : ℕ)
  | N3 (j k n : ℕ)
  | N4 (j k n : ℕ)
  deriving DecidableEq, Repr

namespace FMSParam

/-- Ambient odd dimension `n` of an FMS family member. -/
def dim : FMSParam → ℕ
  | M1 _ n | M2 _ n | M3 _ n | N1 _ _ n | N2 _ _ n | N3 _ _ n | N4 _ _ n => n

/-- Exact Table 1 admissibility predicate for each of the seven FMS families in odd degree `n ≥ 5`. -/
def Admissible : FMSParam → Prop
  | M1 j n => Odd n ∧ 5 ≤ n ∧ 1 ≤ j ∧ j < n ∧ Odd j
  | M2 j n => Odd n ∧ 5 ≤ n ∧ 1 ≤ j ∧ j < n - 1 ∧ Odd (j / Nat.gcd j (n - 1))
  | M3 j n => Odd n ∧ 5 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 2 ∧ Odd j
  | N1 j k n => Odd n ∧ 5 ≤ n ∧ 1 ≤ k ∧ k ∣ n ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.Coprime j (k + 1)
  | N2 j k n => Odd n ∧ 5 ≤ n ∧ 1 ≤ k ∧ k ∣ (n - 1) ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.Coprime j (k + 1)
  | N3 j k n => Odd n ∧ 5 ≤ n ∧ 1 ≤ k ∧ k ∣ (n - 1) ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.Coprime j (k + 1)
  | N4 j k n => Odd n ∧ 5 ≤ n ∧ 1 ≤ k ∧ k ∣ (n - 2) ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.Coprime j (k + 1)

theorem Admissible.odd_dim {F : FMSParam} (h : F.Admissible) : Odd F.dim := by
  cases F <;> exact h.1

theorem Admissible.five_le_dim {F : FMSParam} (h : F.Admissible) : 5 ≤ F.dim := by
  cases F <;> exact h.2.1

/-- Explicit integer core polynomial `P ∈ ℤ[X]` (so `f = (X - 1)^{κ₁} * P`) matching Table 1. -/
def pInt : FMSParam → ℤ[X]
  | M1 j n => altSum j * (X ^ (n - j) + 1)
  | M2 j n =>
      if Odd j then geomSum j * altSum (n - 1 - j)
      else evenGeomSum (j / 2) * (X ^ (n - 1 - j) + 1)
  | M3 j n =>
      if j < n - 2 then geomSum j * (X ^ (n - 2 - j) + 1)
      else geomSum (n - 2)
  | N1 j k n =>
      let ℓ := n / k
      let b := ℓ * (k + 1 - j)
      blockAltSum ℓ j * altSum b
  | N2 _ k n =>
      let ℓ := (n - 1) / k
      blockGeomSum ℓ (k + 1)
  | N3 j k n =>
      let ℓ := (n - 1) / k
      let b := ℓ * (k + 1 - j)
      if Even ℓ then blockGeomSum ℓ j * evenGeomSum (b / 2)
      else if Even j then altSum ℓ * blockGeomSum (2 * ℓ) (j / 2) * geomSum b
      else blockGeomSum ℓ j * evenGeomSum (b / 2)
  | N4 j k n =>
      let ℓ := (n - 2) / k
      let b := ℓ * (k + 1 - j)
      blockGeomSum ℓ j * geomSum b

/-- Explicit integer core polynomial `Q ∈ ℤ[X]` (so `g = (X + 1)^{κ₂} * Q`) matching Table 1. -/
def qInt : FMSParam → ℤ[X]
  | M1 _ n => geomSum n
  | M2 _ n => X ^ (n - 1) + 1
  | M3 _ n => altSum (n - 2)
  | N1 _ k n =>
      let ℓ := n / k
      geomSum ℓ * blockGeomSum (2 * ℓ) ((k + 1) / 2)
  | N2 j k n =>
      let ℓ := (n - 1) / k
      let b := ℓ * (k + 1 - j)
      if Even ℓ then blockGeomSum ℓ j * evenGeomSum (b / 2)
      else if Even j then altSum ℓ * blockGeomSum (2 * ℓ) (j / 2) * geomSum b
      else blockGeomSum ℓ j * evenGeomSum (b / 2)
  | N3 _ k n =>
      let ℓ := (n - 1) / k
      blockGeomSum ℓ (k + 1)
  | N4 _ k n =>
      let ℓ := (n - 2) / k
      altSum ℓ * blockGeomSum (2 * ℓ) ((k + 1) / 2)

/-- Endpoint multiplicity `κ₁ = n - deg P ∈ {1, 3}` of `f = (X - 1)^{κ₁} P`. -/
def kappa1 : FMSParam → ℕ
  | M1 _ _ | N1 _ _ _ | N2 _ _ _ => 1
  | M2 _ _ | M3 _ _ | N3 _ _ _ | N4 _ _ _ => 3

/-- Endpoint multiplicity `κ₂ = n - deg Q ∈ {1, 3}` of `g = (X + 1)^{κ₂} Q`. -/
def kappa2 : FMSParam → ℕ
  | M1 _ _ | M2 _ _ | N1 _ _ _ | N3 _ _ _ => 1
  | M3 _ _ | N2 _ _ _ | N4 _ _ _ => 3

private theorem pInt_props_N3 {j k n : ℕ} (h : (N3 j k n).Admissible) :
    (N3 j k n).pInt.Monic ∧ (N3 j k n).pInt.reverse = (N3 j k n).pInt ∧
      Even (N3 j k n).pInt.natDegree ∧ (N3 j k n).pInt.eval 1 ≠ 0 ∧
      (N3 j k n).pInt.eval (-1) ≠ 0 ∧ (N3 j k n).pInt.natDegree + (N3 j k n).kappa1 = (N3 j k n).dim := by
  obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  dsimp only [pInt, kappa1, dim]
  set ℓ := (n - 1) / k
  have hℓk : ℓ * k = n - 1 := Nat.div_mul_cancel hk_dvd
  have hℓ_pos : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · rw [h0, zero_mul] at hℓk; omega
    · exact hpos
  have hb_pos : 1 ≤ ℓ * (k + 1 - j) := Nat.mul_pos hℓ_pos (by omega)
  by_cases hℓ_ev : Even ℓ
  · rw [if_pos hℓ_ev]
    have hb_ev : Even (ℓ * (k + 1 - j)) := hℓ_ev.mul_right _
    have hb2 : 1 ≤ ℓ * (k + 1 - j) / 2 := by obtain ⟨m, hm⟩ := hb_ev; omega
    have hA := blockGeomSum_natDegree_and_monic hℓ_pos hj1
    have hAr := blockGeomSum_reverse hℓ_pos hj1
    have hAev : Even (blockGeomSum ℓ j).natDegree := by rw [hA.1]; exact hℓ_ev.mul_right _
    have hA1 : (blockGeomSum ℓ j).eval 1 ≠ 0 := by rw [eval_one_blockGeomSum]; omega
    have hAm1 : (blockGeomSum ℓ j).eval (-1) ≠ 0 := by
      rw [eval_neg_one_blockGeomSum, if_pos hℓ_ev]; omega
    have hB := blockGeomSum_natDegree_and_monic (ℓ := 2) (k := ℓ * (k + 1 - j) / 2) (by decide) hb2
    have hBr := blockGeomSum_reverse (ℓ := 2) (k := ℓ * (k + 1 - j) / 2) (by decide) hb2
    have hBev : Even (evenGeomSum (ℓ * (k + 1 - j) / 2)).natDegree := by
      rw [evenGeomSum_eq_blockGeomSum, hB.1]; exact even_two_mul _
    have hB1 : (evenGeomSum (ℓ * (k + 1 - j) / 2)).eval 1 ≠ 0 := by
      rw [evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
    have hBm1 : (evenGeomSum (ℓ * (k + 1 - j) / 2)).eval (-1) ≠ 0 := by
      rw [evenGeomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_pos even_two]; omega
    have hmul := mul_defect_props hA.2 hAr hAev hA1 hAm1
      (evenGeomSum_eq_blockGeomSum _ ▸ hB.2) (evenGeomSum_eq_blockGeomSum _ ▸ hBr) hBev hB1 hBm1
    refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
    rw [Polynomial.natDegree_mul hA.2.ne_zero (evenGeomSum_eq_blockGeomSum _ ▸ hB.2).ne_zero,
      hA.1, evenGeomSum_eq_blockGeomSum, hB.1]
    have h1 : ℓ * (j - 1) + ℓ * (k + 1 - j) = ℓ * k := by rw [← Nat.mul_add]; congr 1; omega
    obtain ⟨m, hm⟩ := hb_ev; omega
  · rw [if_neg hℓ_ev]
    have hℓ_odd : Odd ℓ := Nat.not_even_iff_odd.mp hℓ_ev
    have hk_ev : Even k := by
      rcases Nat.even_or_odd k with hev | hod
      · exact hev
      · exfalso
        have hodd_n1 : Odd (n - 1) := hℓk ▸ hℓ_odd.mul hod
        have hev_n1 : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
        exact Nat.not_even_iff_odd.mpr hodd_n1 hev_n1
    by_cases hj_ev : Even j
    · rw [if_pos hj_ev]
      have hj2 : 1 ≤ j / 2 := by obtain ⟨m, rfl⟩ := hj_ev; omega
      have hb_odd : Odd (ℓ * (k + 1 - j)) := by
        have hkj_odd : Odd (k + 1 - j) := by
          obtain ⟨a, rfl⟩ := hk_ev; obtain ⟨b, rfl⟩ := hj_ev; exact ⟨a - b, by omega⟩
        exact hℓ_odd.mul hkj_odd
      have hA := blockAltSum_natDegree_and_monic (ℓ := 1) (k := ℓ) one_pos hℓ_odd
      have hAr := blockAltSum_reverse (ℓ := 1) (k := ℓ) one_pos hℓ_odd
      have hAev : Even (altSum ℓ).natDegree := by
        rw [altSum_eq_blockAltSum, hA.1, one_mul]; obtain ⟨a, ha⟩ := hℓ_odd; exact ⟨a, by omega⟩
      have hA1 : (altSum ℓ).eval 1 ≠ 0 := by rw [altSum_eq_blockAltSum, eval_one_blockAltSum hℓ_odd]; norm_num
      have hAm1 : (altSum ℓ).eval (-1) ≠ 0 := by
        rw [altSum_eq_blockAltSum, eval_neg_one_blockAltSum odd_one hℓ_odd]; omega
      have hB := blockGeomSum_natDegree_and_monic (ℓ := 2 * ℓ) (k := j / 2) (by omega) hj2
      have hBr := blockGeomSum_reverse (ℓ := 2 * ℓ) (k := j / 2) (by omega) hj2
      have hBev : Even (blockGeomSum (2 * ℓ) (j / 2)).natDegree := by
        rw [hB.1]; exact (even_two_mul ℓ).mul_right _
      have hB1 : (blockGeomSum (2 * ℓ) (j / 2)).eval 1 ≠ 0 := by rw [eval_one_blockGeomSum]; omega
      have hBm1 : (blockGeomSum (2 * ℓ) (j / 2)).eval (-1) ≠ 0 := by
        rw [eval_neg_one_blockGeomSum, if_pos (even_two_mul ℓ)]; omega
      have hAB := mul_defect_props (altSum_eq_blockAltSum _ ▸ hA.2) (altSum_eq_blockAltSum _ ▸ hAr)
        hAev hA1 hAm1 hB.2 hBr hBev hB1 hBm1
      have hC := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := ℓ * (k + 1 - j)) one_pos hb_pos
      have hCr := blockGeomSum_reverse (ℓ := 1) (k := ℓ * (k + 1 - j)) one_pos hb_pos
      have hCev : Even (geomSum (ℓ * (k + 1 - j))).natDegree := by
        rw [geomSum_eq_blockGeomSum, hC.1, one_mul]; obtain ⟨c, hc⟩ := hb_odd; exact ⟨c, by omega⟩
      have hC1 : (geomSum (ℓ * (k + 1 - j))).eval 1 ≠ 0 := by
        rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
      have hCm1 : (geomSum (ℓ * (k + 1 - j))).eval (-1) ≠ 0 := by
        rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
          if_neg (Nat.not_even_iff_odd.mpr hb_odd)]; norm_num
      have hmul := mul_defect_props hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2.1 hAB.2.2.2.2
        (geomSum_eq_blockGeomSum _ ▸ hC.2) (geomSum_eq_blockGeomSum _ ▸ hCr) hCev hC1 hCm1
      refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
      rw [Polynomial.natDegree_mul hAB.1.ne_zero (geomSum_eq_blockGeomSum _ ▸ hC.2).ne_zero,
        Polynomial.natDegree_mul (altSum_eq_blockAltSum _ ▸ hA.2).ne_zero hB.2.ne_zero,
        altSum_eq_blockAltSum, hA.1, hB.1, geomSum_eq_blockGeomSum, hC.1, one_mul, one_mul]
      obtain ⟨m, rfl⟩ := hj_ev
      have hm1 : 1 ≤ m := by omega
      have hmul2 : 2 * ℓ * (m - 1) + 2 * ℓ = 2 * ℓ * m := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel hm1
        calc 2 * ℓ * (m - 1) + 2 * ℓ = 2 * ℓ * (m - 1 + 1) := by ring
          _ = 2 * ℓ * m := by rw [this]
      have hsum : ℓ * (2 * m) + ℓ * (k + 1 - (m + m)) = ℓ * (k + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h1 : 2 * ℓ * m = ℓ * (2 * m) := by ring
      have h2 : ℓ * (k + 1) = ℓ * k + ℓ := by ring
      have hdiv : (m + m) / 2 = m := by omega
      rw [hdiv]
      clear hA hAr hAev hA1 hAm1 hB hBr hBev hB1 hBm1 hAB hC hCr hCev hC1 hCm1 hmul
      omega
    · rw [if_neg hj_ev]
      have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj_ev
      have hb_ev : Even (ℓ * (k + 1 - j)) := by
        have hkj_ev : Even (k + 1 - j) := by
          obtain ⟨a, rfl⟩ := hk_ev; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩
        exact hkj_ev.mul_left ℓ
      have hb2 : 1 ≤ ℓ * (k + 1 - j) / 2 := by obtain ⟨m, hm⟩ := hb_ev; omega
      have hA := blockGeomSum_natDegree_and_monic hℓ_pos hj1
      have hAr := blockGeomSum_reverse hℓ_pos hj1
      have hAev : Even (blockGeomSum ℓ j).natDegree := by
        rw [hA.1]; obtain ⟨b, rfl⟩ := hj_odd; exact Even.mul_left ⟨b, by omega⟩ ℓ
      have hA1 : (blockGeomSum ℓ j).eval 1 ≠ 0 := by rw [eval_one_blockGeomSum]; omega
      have hAm1 : (blockGeomSum ℓ j).eval (-1) ≠ 0 := by
        rw [eval_neg_one_blockGeomSum, if_neg hℓ_ev, if_neg hj_ev]; norm_num
      have hB := blockGeomSum_natDegree_and_monic (ℓ := 2) (k := ℓ * (k + 1 - j) / 2) (by decide) hb2
      have hBr := blockGeomSum_reverse (ℓ := 2) (k := ℓ * (k + 1 - j) / 2) (by decide) hb2
      have hBev : Even (evenGeomSum (ℓ * (k + 1 - j) / 2)).natDegree := by
        rw [evenGeomSum_eq_blockGeomSum, hB.1]; exact even_two_mul _
      have hB1 : (evenGeomSum (ℓ * (k + 1 - j) / 2)).eval 1 ≠ 0 := by
        rw [evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
      have hBm1 : (evenGeomSum (ℓ * (k + 1 - j) / 2)).eval (-1) ≠ 0 := by
        rw [evenGeomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_pos even_two]; omega
      have hmul := mul_defect_props hA.2 hAr hAev hA1 hAm1
        (evenGeomSum_eq_blockGeomSum _ ▸ hB.2) (evenGeomSum_eq_blockGeomSum _ ▸ hBr) hBev hB1 hBm1
      refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
      rw [Polynomial.natDegree_mul hA.2.ne_zero (evenGeomSum_eq_blockGeomSum _ ▸ hB.2).ne_zero,
        hA.1, evenGeomSum_eq_blockGeomSum, hB.1]
      have h1 : ℓ * (j - 1) + ℓ * (k + 1 - j) = ℓ * k := by rw [← Nat.mul_add]; congr 1; omega
      obtain ⟨m, hm⟩ := hb_ev; omega

/-- Core polynomial properties for `pInt` across all 7 families! -/
theorem pInt_props {F : FMSParam} (h : F.Admissible) :
    F.pInt.Monic ∧ F.pInt.reverse = F.pInt ∧ Even F.pInt.natDegree ∧
      F.pInt.eval 1 ≠ 0 ∧ F.pInt.eval (-1) ≠ 0 ∧ F.pInt.natDegree + F.kappa1 = F.dim := by
  cases F with
  | M1 j n =>
    obtain ⟨hn_odd, hn5, hj1, hjn, hj_odd⟩ := h
    have hnj_ev : Even (n - j) := by
      obtain ⟨a, rfl⟩ := hn_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩
    have hnj_pos : 1 ≤ n - j := by omega
    have hA := blockAltSum_natDegree_and_monic (ℓ := 1) (k := j) one_pos hj_odd
    have hAr := blockAltSum_reverse (ℓ := 1) (k := j) one_pos hj_odd
    have hAev : Even (altSum j).natDegree := by
      rw [altSum_eq_blockAltSum, hA.1, one_mul]; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨b, by omega⟩
    have hA1 : (altSum j).eval 1 ≠ 0 := by rw [altSum_eq_blockAltSum, eval_one_blockAltSum hj_odd]; norm_num
    have hAm1 : (altSum j).eval (-1) ≠ 0 := by
      rw [altSum_eq_blockAltSum, eval_neg_one_blockAltSum odd_one hj_odd]; omega
    have hB := X_pow_add_one_natDegree_monic_rev hnj_pos
    have hB1 : (X ^ (n - j) + 1 : ℤ[X]).eval 1 ≠ 0 := by simp
    have hBm1 : (X ^ (n - j) + 1 : ℤ[X]).eval (-1) ≠ 0 := by simp [hnj_ev.neg_one_pow]
    have hmul := mul_defect_props (altSum_eq_blockAltSum j ▸ hA.2) (altSum_eq_blockAltSum j ▸ hAr)
      hAev hA1 hAm1 hB.2.1 hB.2.2 (by rw [hB.1]; exact hnj_ev) hB1 hBm1
    refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
    change (altSum j * (X ^ (n - j) + 1)).natDegree + 1 = n
    rw [Polynomial.natDegree_mul (altSum_eq_blockAltSum j ▸ hA.2).ne_zero hB.2.1.ne_zero,
      altSum_eq_blockAltSum, hA.1, hB.1]; omega
  | M2 j n =>
    obtain ⟨hn_odd, hn5, hj1, hjm, _⟩ := h
    have hm_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
    by_cases hj_odd : Odd j
    · simp only [pInt, if_pos hj_odd, kappa1, dim]
      have hmj_odd : Odd (n - 1 - j) := by
        obtain ⟨a, ha⟩ := hm_ev; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b - 1, by omega⟩
      have hA := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := j) one_pos hj1
      have hAr := blockGeomSum_reverse (ℓ := 1) (k := j) one_pos hj1
      have hAev : Even (geomSum j).natDegree := by
        rw [geomSum_eq_blockGeomSum, hA.1, one_mul]; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨b, by omega⟩
      have hA1 : (geomSum j).eval 1 ≠ 0 := by rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
      have hAm1 : (geomSum j).eval (-1) ≠ 0 := by
        rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
          if_neg (Nat.not_even_iff_odd.mpr hj_odd)]; norm_num
      have hB := blockAltSum_natDegree_and_monic (ℓ := 1) (k := n - 1 - j) one_pos hmj_odd
      have hBr := blockAltSum_reverse (ℓ := 1) (k := n - 1 - j) one_pos hmj_odd
      have hBev : Even (altSum (n - 1 - j)).natDegree := by
        rw [altSum_eq_blockAltSum, hB.1, one_mul]; obtain ⟨c, hc⟩ := hmj_odd; exact ⟨c, by omega⟩
      have hB1 : (altSum (n - 1 - j)).eval 1 ≠ 0 := by
        rw [altSum_eq_blockAltSum, eval_one_blockAltSum hmj_odd]; norm_num
      have hBm1 : (altSum (n - 1 - j)).eval (-1) ≠ 0 := by
        rw [altSum_eq_blockAltSum, eval_neg_one_blockAltSum odd_one hmj_odd]; omega
      have hmul := mul_defect_props (geomSum_eq_blockGeomSum j ▸ hA.2) (geomSum_eq_blockGeomSum j ▸ hAr)
        hAev hA1 hAm1 (altSum_eq_blockAltSum _ ▸ hB.2) (altSum_eq_blockAltSum _ ▸ hBr) hBev hB1 hBm1
      refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
      rw [Polynomial.natDegree_mul (geomSum_eq_blockGeomSum j ▸ hA.2).ne_zero
        (altSum_eq_blockAltSum _ ▸ hB.2).ne_zero, geomSum_eq_blockGeomSum, altSum_eq_blockAltSum,
        hA.1, hB.1]
      omega
    · simp only [pInt, if_neg hj_odd, kappa1, dim]
      have hj_ev : Even j := Nat.not_odd_iff_even.mp hj_odd
      have hj2 : 1 ≤ j / 2 := by obtain ⟨b, rfl⟩ := hj_ev; omega
      have hmj_ev : Even (n - 1 - j) := by
        obtain ⟨a, ha⟩ := hm_ev; obtain ⟨b, rfl⟩ := hj_ev; exact ⟨a - b, by omega⟩
      have hmj_pos : 1 ≤ n - 1 - j := by omega
      have hA := blockGeomSum_natDegree_and_monic (ℓ := 2) (k := j / 2) (by decide) hj2
      have hAr := blockGeomSum_reverse (ℓ := 2) (k := j / 2) (by decide) hj2
      have hAev : Even (evenGeomSum (j / 2)).natDegree := by
        rw [evenGeomSum_eq_blockGeomSum, hA.1]; exact even_two_mul _
      have hA1 : (evenGeomSum (j / 2)).eval 1 ≠ 0 := by
        rw [evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
      have hAm1 : (evenGeomSum (j / 2)).eval (-1) ≠ 0 := by
        rw [evenGeomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_pos even_two]; omega
      have hB := X_pow_add_one_natDegree_monic_rev hmj_pos
      have hB1 : (X ^ (n - 1 - j) + 1 : ℤ[X]).eval 1 ≠ 0 := by simp
      have hBm1 : (X ^ (n - 1 - j) + 1 : ℤ[X]).eval (-1) ≠ 0 := by simp [hmj_ev.neg_one_pow]
      have hmul := mul_defect_props (evenGeomSum_eq_blockGeomSum _ ▸ hA.2) (evenGeomSum_eq_blockGeomSum _ ▸ hAr)
        hAev hA1 hAm1 hB.2.1 hB.2.2 (by rw [hB.1]; exact hmj_ev) hB1 hBm1
      refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
      rw [Polynomial.natDegree_mul (evenGeomSum_eq_blockGeomSum _ ▸ hA.2).ne_zero hB.2.1.ne_zero,
        evenGeomSum_eq_blockGeomSum, hA.1, hB.1]
      obtain ⟨b, rfl⟩ := hj_ev; omega
  | M3 j n =>
    obtain ⟨hn_odd, hn5, hj1, hjm, hj_odd⟩ := h
    by_cases hlt : j < n - 2
    · simp only [pInt, if_pos hlt, kappa1, dim]
      have hmj_ev : Even (n - 2 - j) := by
        obtain ⟨a, rfl⟩ := hn_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - 1 - b, by omega⟩
      have hmj_pos : 1 ≤ n - 2 - j := by omega
      have hA := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := j) one_pos hj1
      have hAr := blockGeomSum_reverse (ℓ := 1) (k := j) one_pos hj1
      have hAev : Even (geomSum j).natDegree := by
        rw [geomSum_eq_blockGeomSum, hA.1, one_mul]; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨b, by omega⟩
      have hA1 : (geomSum j).eval 1 ≠ 0 := by rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
      have hAm1 : (geomSum j).eval (-1) ≠ 0 := by
        rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
          if_neg (Nat.not_even_iff_odd.mpr hj_odd)]; norm_num
      have hB := X_pow_add_one_natDegree_monic_rev hmj_pos
      have hB1 : (X ^ (n - 2 - j) + 1 : ℤ[X]).eval 1 ≠ 0 := by simp
      have hBm1 : (X ^ (n - 2 - j) + 1 : ℤ[X]).eval (-1) ≠ 0 := by simp [hmj_ev.neg_one_pow]
      have hmul := mul_defect_props (geomSum_eq_blockGeomSum j ▸ hA.2) (geomSum_eq_blockGeomSum j ▸ hAr)
        hAev hA1 hAm1 hB.2.1 hB.2.2 (by rw [hB.1]; exact hmj_ev) hB1 hBm1
      refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
      rw [Polynomial.natDegree_mul (geomSum_eq_blockGeomSum j ▸ hA.2).ne_zero hB.2.1.ne_zero,
        geomSum_eq_blockGeomSum, hA.1, hB.1]; omega
    · simp only [pInt, if_neg hlt, kappa1, dim]
      have hm_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
      have hA := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := n - 2) one_pos (by omega)
      have hAr := blockGeomSum_reverse (ℓ := 1) (k := n - 2) one_pos (by omega)
      refine ⟨geomSum_eq_blockGeomSum _ ▸ hA.2, geomSum_eq_blockGeomSum _ ▸ hAr, ?_, ?_, ?_, ?_⟩
      · rw [geomSum_eq_blockGeomSum, hA.1, one_mul]; obtain ⟨a, ha⟩ := hm_odd; exact ⟨a, by omega⟩
      · rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
      · rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
          if_neg (Nat.not_even_iff_odd.mpr hm_odd)]; norm_num
      · rw [geomSum_eq_blockGeomSum, hA.1]; omega
  | N1 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    dsimp only [pInt, kappa1, dim]
    set ℓ := n / k
    have hℓk : ℓ * k = n := Nat.div_mul_cancel hk_dvd
    have hℓ_odd : Odd ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_right k)
      · exact hod
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_left ℓ)
      · exact hod
    have hℓ_pos : 0 < ℓ := by obtain ⟨a, ha⟩ := hℓ_odd; omega
    have hj_odd : Odd j := by
      rcases Nat.even_or_odd j with hev | hod
      · exfalso
        have h2j : 2 ∣ j := even_iff_two_dvd.mp hev
        have h2k1 : 2 ∣ k + 1 := even_iff_two_dvd.mp (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩)
        have h2d : 2 ∣ Nat.gcd j (k + 1) := Nat.dvd_gcd h2j h2k1
        rw [hcop.gcd_eq_one] at h2d; omega
      · exact hod
    have hb_odd : Odd (ℓ * (k + 1 - j)) := by
      have hkj_odd : Odd (k + 1 - j) := by
        obtain ⟨a, rfl⟩ := hk_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩
      exact hℓ_odd.mul hkj_odd
    have hA := blockAltSum_natDegree_and_monic hℓ_pos hj_odd
    have hAr := blockAltSum_reverse hℓ_pos hj_odd
    have hAev : Even (blockAltSum ℓ j).natDegree := by
      rw [hA.1]; obtain ⟨b, rfl⟩ := hj_odd; exact Even.mul_left ⟨b, by omega⟩ ℓ
    have hA1 : (blockAltSum ℓ j).eval 1 ≠ 0 := by rw [eval_one_blockAltSum hj_odd]; norm_num
    have hAm1 : (blockAltSum ℓ j).eval (-1) ≠ 0 := by
      rw [eval_neg_one_blockAltSum hℓ_odd hj_odd]; omega
    have hB := blockAltSum_natDegree_and_monic (ℓ := 1) (k := ℓ * (k + 1 - j)) one_pos hb_odd
    have hBr := blockAltSum_reverse (ℓ := 1) (k := ℓ * (k + 1 - j)) one_pos hb_odd
    have hBev : Even (altSum (ℓ * (k + 1 - j))).natDegree := by
      rw [altSum_eq_blockAltSum, hB.1, one_mul]; obtain ⟨c, hc⟩ := hb_odd; exact ⟨c, by omega⟩
    have hB1 : (altSum (ℓ * (k + 1 - j))).eval 1 ≠ 0 := by
      rw [altSum_eq_blockAltSum, eval_one_blockAltSum hb_odd]; norm_num
    have hBm1 : (altSum (ℓ * (k + 1 - j))).eval (-1) ≠ 0 := by
      rw [altSum_eq_blockAltSum, eval_neg_one_blockAltSum odd_one hb_odd]
      have : 0 < ℓ * (k + 1 - j) := Nat.mul_pos hℓ_pos (by omega)
      omega
    have hmul := mul_defect_props hA.2 hAr hAev hA1 hAm1
      (altSum_eq_blockAltSum _ ▸ hB.2) (altSum_eq_blockAltSum _ ▸ hBr) hBev hB1 hBm1
    refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
    rw [Polynomial.natDegree_mul hA.2.ne_zero (altSum_eq_blockAltSum _ ▸ hB.2).ne_zero,
      hA.1, altSum_eq_blockAltSum, hB.1, one_mul]
    have h1 : ℓ * (j - 1) + ℓ * (k + 1 - j) = ℓ * k := by
      rw [← Nat.mul_add]; congr 1; omega
    have hb1 : 1 ≤ ℓ * (k + 1 - j) := Nat.mul_pos hℓ_pos (by omega)
    omega
  | N2 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    dsimp only [pInt, kappa1, dim]
    set ℓ := (n - 1) / k
    have hℓk : ℓ * k = n - 1 := Nat.div_mul_cancel hk_dvd
    have hℓ_pos : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
      · rw [h0, zero_mul] at hℓk; omega
      · exact hpos
    have hA := blockGeomSum_natDegree_and_monic hℓ_pos (by omega : 1 ≤ k + 1)
    have hAr := blockGeomSum_reverse hℓ_pos (by omega : 1 ≤ k + 1)
    have hdeg_eq : ℓ * (k + 1 - 1) = n - 1 := by simpa using hℓk
    refine ⟨hA.2, hAr, ?_, ?_, ?_, ?_⟩
    · rw [hA.1, hdeg_eq]; obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
    · rw [eval_one_blockGeomSum]; omega
    · rw [eval_neg_one_blockGeomSum]
      split_ifs with hℓ_ev hk1_ev
      · omega
      · exfalso
        have hℓ_odd : Odd ℓ := Nat.not_even_iff_odd.mp hℓ_ev
        have hk_odd : Odd k := by obtain ⟨m, hm⟩ := hk1_ev; exact ⟨m - 1, by omega⟩
        have hodd_prod : Odd (n - 1) := hℓk ▸ hℓ_odd.mul hk_odd
        have hev_n1 : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
        exact Nat.not_even_iff_odd.mpr hodd_prod hev_n1
      · norm_num
    · rw [hA.1, hdeg_eq]; omega
  | N3 j k n => exact pInt_props_N3 h
  | N4 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    dsimp only [pInt, kappa1, dim]
    set ℓ := (n - 2) / k
    have hℓk : ℓ * k = n - 2 := Nat.div_mul_cancel hk_dvd
    have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
    have hℓ_odd : Odd ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_right k)
      · exact hod
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_left ℓ)
      · exact hod
    have hℓ_pos : 0 < ℓ := by obtain ⟨a, ha⟩ := hℓ_odd; omega
    have hj_odd : Odd j := by
      rcases Nat.even_or_odd j with hev | hod
      · exfalso
        have h2d : 2 ∣ Nat.gcd j (k + 1) :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hev)
            (even_iff_two_dvd.mp (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩))
        rw [hcop.gcd_eq_one] at h2d; omega
      · exact hod
    have hb_odd : Odd (ℓ * (k + 1 - j)) := by
      have hkj_odd : Odd (k + 1 - j) := by
        obtain ⟨a, rfl⟩ := hk_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩
      exact hℓ_odd.mul hkj_odd
    have hb_pos : 1 ≤ ℓ * (k + 1 - j) := Nat.mul_pos hℓ_pos (by omega)
    have hA := blockGeomSum_natDegree_and_monic hℓ_pos hj1
    have hAr := blockGeomSum_reverse hℓ_pos hj1
    have hAev : Even (blockGeomSum ℓ j).natDegree := by
      rw [hA.1]; obtain ⟨b, rfl⟩ := hj_odd; exact Even.mul_left ⟨b, by omega⟩ ℓ
    have hA1 : (blockGeomSum ℓ j).eval 1 ≠ 0 := by rw [eval_one_blockGeomSum]; omega
    have hAm1 : (blockGeomSum ℓ j).eval (-1) ≠ 0 := by
      rw [eval_neg_one_blockGeomSum, if_neg (Nat.not_even_iff_odd.mpr hℓ_odd),
        if_neg (Nat.not_even_iff_odd.mpr hj_odd)]; norm_num
    have hB := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := ℓ * (k + 1 - j)) one_pos hb_pos
    have hBr := blockGeomSum_reverse (ℓ := 1) (k := ℓ * (k + 1 - j)) one_pos hb_pos
    have hBev : Even (geomSum (ℓ * (k + 1 - j))).natDegree := by
      rw [geomSum_eq_blockGeomSum, hB.1, one_mul]; obtain ⟨c, hc⟩ := hb_odd; exact ⟨c, by omega⟩
    have hB1 : (geomSum (ℓ * (k + 1 - j))).eval 1 ≠ 0 := by
      rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
    have hBm1 : (geomSum (ℓ * (k + 1 - j))).eval (-1) ≠ 0 := by
      rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
        if_neg (Nat.not_even_iff_odd.mpr hb_odd)]; norm_num
    have hmul := mul_defect_props hA.2 hAr hAev hA1 hAm1
      (geomSum_eq_blockGeomSum _ ▸ hB.2) (geomSum_eq_blockGeomSum _ ▸ hBr) hBev hB1 hBm1
    refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
    rw [Polynomial.natDegree_mul hA.2.ne_zero (geomSum_eq_blockGeomSum _ ▸ hB.2).ne_zero,
      hA.1, geomSum_eq_blockGeomSum, hB.1, one_mul]
    have h1 : ℓ * (j - 1) + ℓ * (k + 1 - j) = ℓ * k := by rw [← Nat.mul_add]; congr 1; omega
    omega

/-- Core polynomial properties for `qInt` across all 7 families! -/
theorem qInt_props {F : FMSParam} (h : F.Admissible) :
    F.qInt.Monic ∧ F.qInt.reverse = F.qInt ∧ Even F.qInt.natDegree ∧
      F.qInt.eval 1 ≠ 0 ∧ F.qInt.eval (-1) ≠ 0 ∧ F.qInt.natDegree + F.kappa2 = F.dim := by
  cases F with
  | M1 j n =>
    obtain ⟨hn_odd, hn5, _, _, _⟩ := h
    dsimp only [qInt, kappa2, dim]
    have hA := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := n) one_pos (by omega)
    have hAr := blockGeomSum_reverse (ℓ := 1) (k := n) one_pos (by omega)
    refine ⟨geomSum_eq_blockGeomSum _ ▸ hA.2, geomSum_eq_blockGeomSum _ ▸ hAr, ?_, ?_, ?_, ?_⟩
    · rw [geomSum_eq_blockGeomSum, hA.1, one_mul]; obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
    · rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
    · rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
        if_neg (Nat.not_even_iff_odd.mpr hn_odd)]; norm_num
    · rw [geomSum_eq_blockGeomSum, hA.1]; omega
  | M2 j n =>
    obtain ⟨hn_odd, hn5, _, _, _⟩ := h
    dsimp only [qInt, kappa2, dim]
    have hm_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
    have hB := X_pow_add_one_natDegree_monic_rev (by omega : 1 ≤ n - 1)
    refine ⟨hB.2.1, hB.2.2, by rw [hB.1]; exact hm_ev, by simp, by simp [hm_ev.neg_one_pow], by rw [hB.1]; omega⟩
  | M3 j n =>
    obtain ⟨hn_odd, hn5, _, _, _⟩ := h
    dsimp only [qInt, kappa2, dim]
    have hm_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
    have hA := blockAltSum_natDegree_and_monic (ℓ := 1) (k := n - 2) one_pos hm_odd
    have hAr := blockAltSum_reverse (ℓ := 1) (k := n - 2) one_pos hm_odd
    refine ⟨altSum_eq_blockAltSum _ ▸ hA.2, altSum_eq_blockAltSum _ ▸ hAr, ?_, ?_, ?_, ?_⟩
    · rw [altSum_eq_blockAltSum, hA.1, one_mul]; obtain ⟨a, ha⟩ := hm_odd; exact ⟨a, by omega⟩
    · rw [altSum_eq_blockAltSum, eval_one_blockAltSum hm_odd]; norm_num
    · rw [altSum_eq_blockAltSum, eval_neg_one_blockAltSum odd_one hm_odd]; omega
    · rw [altSum_eq_blockAltSum, hA.1]; omega
  | N1 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, _, _, _⟩ := h
    dsimp only [qInt, kappa2, dim]
    set ℓ := n / k
    have hℓk : ℓ * k = n := Nat.div_mul_cancel hk_dvd
    have hℓ_odd : Odd ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_right k)
      · exact hod
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_left ℓ)
      · exact hod
    have hℓ_pos : 0 < ℓ := by obtain ⟨a, ha⟩ := hℓ_odd; omega
    have hk2 : 1 ≤ (k + 1) / 2 := by obtain ⟨m, rfl⟩ := hk_odd; omega
    have hA := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := ℓ) one_pos hℓ_pos
    have hAr := blockGeomSum_reverse (ℓ := 1) (k := ℓ) one_pos hℓ_pos
    have hAev : Even (geomSum ℓ).natDegree := by
      rw [geomSum_eq_blockGeomSum, hA.1, one_mul]; obtain ⟨a, ha⟩ := hℓ_odd; exact ⟨a, by omega⟩
    have hA1 : (geomSum ℓ).eval 1 ≠ 0 := by rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; omega
    have hAm1 : (geomSum ℓ).eval (-1) ≠ 0 := by
      rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide),
        if_neg (Nat.not_even_iff_odd.mpr hℓ_odd)]; norm_num
    have hB := blockGeomSum_natDegree_and_monic (ℓ := 2 * ℓ) (k := (k + 1) / 2) (by omega) hk2
    have hBr := blockGeomSum_reverse (ℓ := 2 * ℓ) (k := (k + 1) / 2) (by omega) hk2
    have hBev : Even (blockGeomSum (2 * ℓ) ((k + 1) / 2)).natDegree := by
      rw [hB.1]; exact (even_two_mul ℓ).mul_right _
    have hB1 : (blockGeomSum (2 * ℓ) ((k + 1) / 2)).eval 1 ≠ 0 := by rw [eval_one_blockGeomSum]; omega
    have hBm1 : (blockGeomSum (2 * ℓ) ((k + 1) / 2)).eval (-1) ≠ 0 := by
      rw [eval_neg_one_blockGeomSum, if_pos (even_two_mul ℓ)]; omega
    have hmul := mul_defect_props (geomSum_eq_blockGeomSum _ ▸ hA.2) (geomSum_eq_blockGeomSum _ ▸ hAr)
      hAev hA1 hAm1 hB.2 hBr hBev hB1 hBm1
    refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
    rw [Polynomial.natDegree_mul (geomSum_eq_blockGeomSum _ ▸ hA.2).ne_zero hB.2.ne_zero,
      geomSum_eq_blockGeomSum, hA.1, hB.1, one_mul]
    obtain ⟨m, rfl⟩ := hk_odd
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv, Nat.add_sub_cancel]
    have h1 : ℓ + 2 * ℓ * m = ℓ * (2 * m + 1) := by ring
    omega
  | N2 j k n =>
    -- Literally identical to `N3 j k n`'s `pInt`!
    exact pInt_props (F := N3 j k n) h
  | N3 j k n =>
    -- Literally identical to `N2 j k n`'s `pInt`!
    exact pInt_props (F := N2 j k n) h
  | N4 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, _, _, _⟩ := h
    dsimp only [qInt, kappa2, dim]
    set ℓ := (n - 2) / k
    have hℓk : ℓ * k = n - 2 := Nat.div_mul_cancel hk_dvd
    have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
    have hℓ_odd : Odd ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_right k)
      · exact hod
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_left ℓ)
      · exact hod
    have hℓ_pos : 0 < ℓ := by obtain ⟨a, ha⟩ := hℓ_odd; omega
    have hk2 : 1 ≤ (k + 1) / 2 := by obtain ⟨m, rfl⟩ := hk_odd; omega
    have hA := blockAltSum_natDegree_and_monic (ℓ := 1) (k := ℓ) one_pos hℓ_odd
    have hAr := blockAltSum_reverse (ℓ := 1) (k := ℓ) one_pos hℓ_odd
    have hAev : Even (altSum ℓ).natDegree := by
      rw [altSum_eq_blockAltSum, hA.1, one_mul]; obtain ⟨a, ha⟩ := hℓ_odd; exact ⟨a, by omega⟩
    have hA1 : (altSum ℓ).eval 1 ≠ 0 := by rw [altSum_eq_blockAltSum, eval_one_blockAltSum hℓ_odd]; norm_num
    have hAm1 : (altSum ℓ).eval (-1) ≠ 0 := by
      rw [altSum_eq_blockAltSum, eval_neg_one_blockAltSum odd_one hℓ_odd]; omega
    have hB := blockGeomSum_natDegree_and_monic (ℓ := 2 * ℓ) (k := (k + 1) / 2) (by omega) hk2
    have hBr := blockGeomSum_reverse (ℓ := 2 * ℓ) (k := (k + 1) / 2) (by omega) hk2
    have hBev : Even (blockGeomSum (2 * ℓ) ((k + 1) / 2)).natDegree := by
      rw [hB.1]; exact (even_two_mul ℓ).mul_right _
    have hB1 : (blockGeomSum (2 * ℓ) ((k + 1) / 2)).eval 1 ≠ 0 := by rw [eval_one_blockGeomSum]; omega
    have hBm1 : (blockGeomSum (2 * ℓ) ((k + 1) / 2)).eval (-1) ≠ 0 := by
      rw [eval_neg_one_blockGeomSum, if_pos (even_two_mul ℓ)]; omega
    have hmul := mul_defect_props (altSum_eq_blockAltSum _ ▸ hA.2) (altSum_eq_blockAltSum _ ▸ hAr)
      hAev hA1 hAm1 hB.2 hBr hBev hB1 hBm1
    refine ⟨hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2.1, hmul.2.2.2.2, ?_⟩
    rw [Polynomial.natDegree_mul (altSum_eq_blockAltSum _ ▸ hA.2).ne_zero hB.2.ne_zero,
      altSum_eq_blockAltSum, hA.1, hB.1, one_mul]
    obtain ⟨m, rfl⟩ := hk_odd
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv, Nat.add_sub_cancel]
    have h1 : ℓ + 2 * ℓ * m = ℓ * (2 * m + 1) := by ring
    omega

/-- Helper: characterize roots of `N2.qInt` / `N3.pInt`: any root satisfies `z^a = 1 ∨ z^b = 1`! -/
private theorem n3_pInt_root_dichotomy {j k n : ℕ} (h : (N3 j k n).Admissible) {z : ℂ}
    (hz : Polynomial.aeval z (N3 j k n).pInt = 0) :
    let ℓ := (n - 1) / k
    z ^ (ℓ * j) = 1 ∨ z ^ (ℓ * (k + 1 - j)) = 1 := by
  obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  set ℓ := (n - 1) / k
  have hℓk : ℓ * k = n - 1 := Nat.div_mul_cancel hk_dvd
  have hℓ_pos : 0 < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · rw [h0, zero_mul] at hℓk; omega
    · exact hpos
  have hbg : ∀ (m r : ℕ), Polynomial.aeval z (blockGeomSum m r) = 0 → z ^ (m * r) = 1 := by
    intro m r hr
    have hmul := congrArg (Polynomial.aeval z) (X_pow_sub_one_mul_blockGeomSum m r)
    simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hr, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hev_g : ∀ (r : ℕ), Polynomial.aeval z (evenGeomSum r) = 0 → z ^ (2 * r) = 1 := fun r hr =>
    hbg 2 r hr
  have hg : ∀ (r : ℕ), Polynomial.aeval z (geomSum r) = 0 → z ^ r = 1 := fun r hr => by
    have := hbg 1 r (by rwa [← geomSum_eq_blockGeomSum]); simpa using this
  have ha : ∀ {r : ℕ}, Odd r → Polynomial.aeval z (altSum r) = 0 → z ^ r = -1 := by
    intro r hodd hr
    have hmul := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hodd)
    simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, hr, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul.symm
  dsimp only [pInt] at hz
  by_cases hℓ_ev : Even ℓ
  · rw [if_pos hℓ_ev] at hz
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · left; exact hbg ℓ j h1
    · right
      have h2b : 2 * (ℓ * (k + 1 - j) / 2) = ℓ * (k + 1 - j) := by
        obtain ⟨m, hm⟩ := hℓ_ev.mul_right (k + 1 - j); omega
      rw [← h2b]; exact hev_g _ h2
  · rw [if_neg hℓ_ev] at hz
    have hℓ_odd : Odd ℓ := Nat.not_even_iff_odd.mp hℓ_ev
    have hk_ev : Even k := by
      rcases Nat.even_or_odd k with hev | hod
      · exact hev
      · exfalso
        have hodd_n1 : Odd (n - 1) := hℓk ▸ hℓ_odd.mul hod
        have hev_n1 : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
        exact Nat.not_even_iff_odd.mpr hodd_n1 hev_n1
    by_cases hj_ev : Even j
    · rw [if_pos hj_ev] at hz
      rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hz
      have h2j : 2 * (j / 2) = j := by obtain ⟨m, rfl⟩ := hj_ev; omega
      rcases hz with (h1 | h2) | h3
      · left
        have hzl := ha hℓ_odd h1
        rw [pow_mul, hzl, hj_ev.neg_one_pow]
      · left
        have := hbg (2 * ℓ) (j / 2) h2
        rwa [show 2 * ℓ * (j / 2) = ℓ * j by rw [mul_comm 2 ℓ, mul_assoc, h2j]] at this
      · right; exact hg _ h3
    · rw [if_neg hj_ev] at hz
      rw [map_mul, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · left; exact hbg ℓ j h1
      · right
        have hkj_ev : Even (k + 1 - j) := by
          obtain ⟨a, rfl⟩ := hk_ev; obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.mp hj_ev
          exact ⟨a - b, by omega⟩
        have h2b : 2 * (ℓ * (k + 1 - j) / 2) = ℓ * (k + 1 - j) := by
          obtain ⟨m, hm⟩ := hkj_ev.mul_left ℓ; omega
        rw [← h2b]; exact hev_g _ h2

/-- Coprimality of `pInt` and `qInt` in `ℝ[X]` across ALL 7 families! -/
theorem coprime_pInt_qInt {F : FMSParam} (h : F.Admissible) :
    IsCoprime (F.pInt.map (Int.castRingHom ℝ)) (F.qInt.map (Int.castRingHom ℝ)) := by
  apply isCoprime_real_of_no_common_complex_root (pInt_props h).1 (qInt_props h).1
  intro z hPz hQz
  have hbg : ∀ (m r : ℕ), Polynomial.aeval z (blockGeomSum m r) = 0 → z ^ (m * r) = 1 := by
    intro m r hr
    have hmul := congrArg (Polynomial.aeval z) (X_pow_sub_one_mul_blockGeomSum m r)
    simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hr, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hbg_ne : ∀ (m r : ℕ), 1 ≤ r → Polynomial.aeval z (blockGeomSum m r) = 0 → z ^ m ≠ 1 := by
    intro m r hr h0 h1
    unfold blockGeomSum at h0
    rw [map_sum] at h0
    have hsum : (∑ i ∈ Finset.range r, Polynomial.aeval z (X ^ (m * i) : ℤ[X])) = (r : ℂ) := by
      have : ∀ i, Polynomial.aeval z (X ^ (m * i) : ℤ[X]) = 1 := fun i => by
        rw [map_pow, Polynomial.aeval_X, pow_mul, h1, one_pow]
      simp [this]
    rw [hsum] at h0
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hr0 h0
  cases F with
  | M1 j n =>
    obtain ⟨hn_odd, hn5, hj1, hjn, hj_odd⟩ := h
    have hzn : z ^ n = 1 := by
      have := hbg 1 n (by simpa [qInt, geomSum_eq_blockGeomSum] using hQz); simpa using this
    have hz1 : z ≠ 1 := by
      have := hbg_ne 1 n (by omega) (by simpa [qInt, geomSum_eq_blockGeomSum] using hQz); simpa using this
    dsimp only [pInt] at hPz; rw [map_mul, mul_eq_zero] at hPz
    have hzj : z ^ j = -1 := by
      rcases hPz with h1 | h2
      · have hm := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hj_odd)
        simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, h1, mul_zero] at hm
        exact eq_neg_of_add_eq_zero_left hm.symm
      · simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at h2
        have hznj : z ^ (n - j) = -1 := eq_neg_of_add_eq_zero_left h2
        have hmul : z ^ j * z ^ (n - j) = 1 := by rw [← pow_add, Nat.add_sub_of_le hjn.le, hzn]
        rw [hznj] at hmul; linear_combination -hmul
    have hz2j : z ^ (2 * j) = 1 := by rw [mul_comm, pow_mul, hzj]; norm_num
    have hodd_q : Odd (n / Nat.gcd n j) := by
      have hdv : Nat.gcd n j ∣ n := Nat.gcd_dvd_left n j
      rcases Nat.even_or_odd (n / Nat.gcd n j) with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd)
          ((Nat.mul_div_cancel' hdv) ▸ hev.mul_left _)
      · exact hod
    exact false_of_pow_neg_one_and_pow_one_odd_quot hodd_q hzj hzn
  | M2 j n =>
    obtain ⟨hn_odd, hn5, hj1, hjm, hodd_q⟩ := h
    have hzm : z ^ (n - 1) = -1 := by
      dsimp only [qInt] at hQz
      simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at hQz
      exact eq_neg_of_add_eq_zero_left hQz
    have hzj : z ^ j = 1 := by
      dsimp only [pInt] at hPz
      by_cases hj_odd : Odd j
      · rw [if_pos hj_odd, map_mul, mul_eq_zero] at hPz
        rcases hPz with h1 | h2
        · have := hbg 1 j (by rwa [← geomSum_eq_blockGeomSum]); simpa using this
        · have hmj_odd : Odd (n - 1 - j) := by
            obtain ⟨a, rfl⟩ := hn_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b - 1, by omega⟩
          have hm := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hmj_odd)
          simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, h2, mul_zero] at hm
          have hzmj : z ^ (n - 1 - j) = -1 := eq_neg_of_add_eq_zero_left hm.symm
          have hmul : z ^ j * z ^ (n - 1 - j) = -1 := by
            rw [← pow_add, Nat.add_sub_of_le hjm.le, hzm]
          rw [hzmj] at hmul; linear_combination -hmul
      · rw [if_neg hj_odd, map_mul, mul_eq_zero] at hPz
        rcases hPz with h1 | h2
        · have h2j : 2 * (j / 2) = j := by obtain ⟨b, rfl⟩ := Nat.not_odd_iff_even.mp hj_odd; omega
          have := hbg 2 (j / 2) h1; rwa [h2j] at this
        · simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at h2
          have hzmj : z ^ (n - 1 - j) = -1 := eq_neg_of_add_eq_zero_left h2
          have hmul : z ^ j * z ^ (n - 1 - j) = -1 := by
            rw [← pow_add, Nat.add_sub_of_le hjm.le, hzm]
          rw [hzmj] at hmul; linear_combination -hmul
    exact false_of_pow_neg_one_and_pow_one_odd_quot hodd_q hzm hzj
  | M3 j n =>
    obtain ⟨hn_odd, hn5, hj1, hjm, hj_odd⟩ := h
    have hm_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
    have hzm : z ^ (n - 2) = -1 := by
      have hm := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hm_odd)
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one] at hm
      dsimp only [qInt] at hQz; rw [hQz, mul_zero] at hm
      exact eq_neg_of_add_eq_zero_left hm.symm
    have hzj : z ^ j = 1 := by
      dsimp only [pInt] at hPz
      by_cases hlt : j < n - 2
      · rw [if_pos hlt, map_mul, mul_eq_zero] at hPz
        rcases hPz with h1 | h2
        · have := hbg 1 j (by rwa [← geomSum_eq_blockGeomSum]); simpa using this
        · simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at h2
          have hzmj : z ^ (n - 2 - j) = -1 := eq_neg_of_add_eq_zero_left h2
          have hmul : z ^ j * z ^ (n - 2 - j) = -1 := by
            rw [← pow_add, Nat.add_sub_of_le hjm, hzm]
          rw [hzmj] at hmul; linear_combination -hmul
      · rw [if_neg hlt] at hPz
        have hjeq : j = n - 2 := by omega
        rw [hjeq]
        have := hbg 1 (n - 2) (by rwa [← geomSum_eq_blockGeomSum]); simpa using this
    have hodd_q : Odd (j / Nat.gcd j (n - 2)) := by
      have hdv : Nat.gcd j (n - 2) ∣ j := Nat.gcd_dvd_left j (n - 2)
      rcases Nat.even_or_odd (j / Nat.gcd j (n - 2)) with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hj_odd) ((Nat.mul_div_cancel' hdv) ▸ hev.mul_left _)
      · exact hod
    exact false_of_pow_neg_one_and_pow_one_odd_quot hodd_q hzm hzj
  | N1 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    set ℓ := n / k
    have hℓk : ℓ * k = n := Nat.div_mul_cancel hk_dvd
    have hℓ_odd : Odd ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_right k)
      · exact hod
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_left ℓ)
      · exact hod
    have hℓ_pos : 0 < ℓ := by obtain ⟨a, ha⟩ := hℓ_odd; omega
    have hk1_ev : Even (k + 1) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩
    have hj_odd : Odd j := by
      rcases Nat.even_or_odd j with hev | hod
      · exfalso
        have h2d : 2 ∣ Nat.gcd j (k + 1) := Nat.dvd_gcd (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp hk1_ev)
        rw [hcop.gcd_eq_one] at h2d; omega
      · exact hod
    -- From `qInt(z) = 0`: `z^(ℓ*(k+1)) = 1` AND `z^ℓ ≠ -1`!
    dsimp only [qInt] at hQz
    have hzl_ne : z ^ ℓ ≠ -1 := by
      intro hneg
      rw [map_mul, mul_eq_zero] at hQz
      rcases hQz with h1 | h2
      · have h1' := hbg 1 ℓ (by rwa [← geomSum_eq_blockGeomSum])
        simp only [one_mul] at h1'; rw [hneg] at h1'; norm_num at h1'
      · have h2' : z ^ (2 * ℓ) = 1 := by rw [mul_comm, pow_mul, hneg]; norm_num
        exact hbg_ne (2 * ℓ) ((k + 1) / 2) (by obtain ⟨m, rfl⟩ := hk_odd; omega) h2 h2'
    have hzL : (z ^ ℓ) ^ (k + 1) = 1 := by
      rw [map_mul, mul_eq_zero] at hQz
      rcases hQz with h1 | h2
      · have h1' : z ^ ℓ = 1 := by simpa using hbg 1 ℓ (by rwa [← geomSum_eq_blockGeomSum])
        rw [h1', one_pow]
      · have h2' := hbg (2 * ℓ) ((k + 1) / 2) h2
        have h2k : 2 * ((k + 1) / 2) = k + 1 := by obtain ⟨m, hm⟩ := hk1_ev; omega
        rw [show 2 * ℓ * ((k + 1) / 2) = ℓ * (k + 1) by rw [mul_comm 2 ℓ, mul_assoc, h2k], pow_mul] at h2'
        exact h2'
    -- From `pInt(z) = 0`: `(z^ℓ)^j = -1`!
    dsimp only [pInt] at hPz; rw [map_mul, mul_eq_zero] at hPz
    have hzlj : (z ^ ℓ) ^ j = -1 := by
      rcases hPz with h1 | h2
      · change Polynomial.aeval z (blockAltSum ℓ j) = 0 at h1
        have hm := congrArg (Polynomial.aeval z) (X_pow_add_one_mul_blockAltSum (ℓ := ℓ) hj_odd)
        simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, h1, mul_zero] at hm
        rw [pow_mul] at hm; exact eq_neg_of_add_eq_zero_left hm.symm
      · change Polynomial.aeval z (altSum (ℓ * (k + 1 - j))) = 0 at h2
        have hb_odd : Odd (ℓ * (k + 1 - j)) := hℓ_odd.mul (by
          obtain ⟨a, rfl⟩ := hk_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩)
        have hm := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hb_odd)
        simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, h2, mul_zero] at hm
        have hzb : (z ^ ℓ) ^ (k + 1 - j) = -1 := by
          rw [← pow_mul]; exact eq_neg_of_add_eq_zero_left hm.symm
        have hmul : (z ^ ℓ) ^ j * (z ^ ℓ) ^ (k + 1 - j) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega), hzL]
        rw [hzb] at hmul; linear_combination -hmul
    exact hzl_ne (eq_neg_one_of_pow_neg_one_and_one hcop hk1_ev hzlj hzL)
  | N2 j k n =>
    have hcop_data := h
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    set ℓ := (n - 1) / k
    have hzl_ne : z ^ ℓ ≠ 1 := hbg_ne ℓ (k + 1) (by omega) hPz
    have hzL : (z ^ ℓ) ^ (k + 1) = 1 := by rw [← pow_mul]; exact hbg ℓ (k + 1) hPz
    have hdich := n3_pInt_root_dichotomy hcop_data hQz
    have hzlj : (z ^ ℓ) ^ j = 1 := by
      rcases hdich with h1 | h2
      · rwa [← pow_mul]
      · have hzb : (z ^ ℓ) ^ (k + 1 - j) = 1 := by rwa [← pow_mul]
        have hmul : (z ^ ℓ) ^ j * (z ^ ℓ) ^ (k + 1 - j) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega), hzL]
        rw [hzb, mul_one] at hmul; exact hmul
    exact hzl_ne (eq_one_of_pow_eq_one_coprime hcop hzlj hzL)
  | N3 j k n =>
    have hcop_data := h
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    set ℓ := (n - 1) / k
    have hzl_ne : z ^ ℓ ≠ 1 := hbg_ne ℓ (k + 1) (by omega) hQz
    have hzL : (z ^ ℓ) ^ (k + 1) = 1 := by rw [← pow_mul]; exact hbg ℓ (k + 1) hQz
    have hdich := n3_pInt_root_dichotomy hcop_data hPz
    have hzlj : (z ^ ℓ) ^ j = 1 := by
      rcases hdich with h1 | h2
      · rwa [← pow_mul]
      · have hzb : (z ^ ℓ) ^ (k + 1 - j) = 1 := by rwa [← pow_mul]
        have hmul : (z ^ ℓ) ^ j * (z ^ ℓ) ^ (k + 1 - j) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega), hzL]
        rw [hzb, mul_one] at hmul; exact hmul
    exact hzl_ne (eq_one_of_pow_eq_one_coprime hcop hzlj hzL)
  | N4 j k n =>
    obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    set ℓ := (n - 2) / k
    have hℓk : ℓ * k = n - 2 := Nat.div_mul_cancel hk_dvd
    have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
    have hℓ_odd : Odd ℓ := by
      rcases Nat.even_or_odd ℓ with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_right k)
      · exact hod
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_left ℓ)
      · exact hod
    have hk1_ev : Even (k + 1) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩
    -- From `qInt(z) = 0`: `(z^ℓ)^(k+1) = 1` AND `z^ℓ ≠ 1`!
    dsimp only [qInt] at hQz; rw [map_mul, mul_eq_zero] at hQz
    have hzl_ne : z ^ ℓ ≠ 1 := by
      intro h1
      rcases hQz with ha | hb
      · change Polynomial.aeval z (altSum ℓ) = 0 at ha
        have hm := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hℓ_odd)
        simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, ha, mul_zero] at hm
        rw [h1] at hm; norm_num at hm
      · have h2 : z ^ (2 * ℓ) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
        exact hbg_ne (2 * ℓ) ((k + 1) / 2) (by obtain ⟨m, rfl⟩ := hk_odd; omega) hb h2
    have hzL : (z ^ ℓ) ^ (k + 1) = 1 := by
      rcases hQz with ha | hb
      · change Polynomial.aeval z (altSum ℓ) = 0 at ha
        have hm := congrArg (Polynomial.aeval z) (X_add_one_mul_altSum hℓ_odd)
        simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, ha, mul_zero] at hm
        have hneg : z ^ ℓ = -1 := eq_neg_of_add_eq_zero_left hm.symm
        rw [hneg, hk1_ev.neg_one_pow]
      · have h2 := hbg (2 * ℓ) ((k + 1) / 2) hb
        have h2k : 2 * ((k + 1) / 2) = k + 1 := by obtain ⟨m, hm⟩ := hk1_ev; omega
        rw [show 2 * ℓ * ((k + 1) / 2) = ℓ * (k + 1) by rw [mul_comm 2 ℓ, mul_assoc, h2k], pow_mul] at h2
        exact h2
    -- From `pInt(z) = 0`: `(z^ℓ)^j = 1`!
    dsimp only [pInt] at hPz; rw [map_mul, mul_eq_zero] at hPz
    have hzlj : (z ^ ℓ) ^ j = 1 := by
      rcases hPz with h1 | h2
      · rw [← pow_mul]; exact hbg ℓ j h1
      · have hzb : (z ^ ℓ) ^ (k + 1 - j) = 1 := by
          rw [← pow_mul]
          have := hbg 1 (ℓ * (k + 1 - j)) (by rwa [← geomSum_eq_blockGeomSum])
          simpa using this
        have hmul : (z ^ ℓ) ^ j * (z ^ ℓ) ^ (k + 1 - j) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega), hzL]
        rw [hzb, mul_one] at hmul; exact hmul
    exact hzl_ne (eq_one_of_pow_eq_one_coprime hcop hzlj hzL)

/-- Canonical `HGM.Triple` associated to any admissible FMS family member! -/
def toTriple {F : FMSParam} (h : F.Admissible) : HGM.Triple where
  p := defectOfInt F.pInt (pInt_props h).1 (pInt_props h).2.1 (pInt_props h).2.2.1
    (pInt_props h).2.2.2.1 (pInt_props h).2.2.2.2.1
  q := defectOfInt F.qInt (qInt_props h).1 (qInt_props h).2.1 (qInt_props h).2.2.1
    (qInt_props h).2.2.2.1 (qInt_props h).2.2.2.2.1
  d := F.dim
  coprime := coprime_pInt_qInt h
  p_degree_lt := by
    change (F.pInt.map (Int.castRingHom ℝ)).natDegree < F.dim
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hdeg := (pInt_props h).2.2.2.2.2
    have hk : 1 ≤ F.kappa1 := by cases F <;> simp [kappa1]
    omega
  q_degree_le := by
    change (F.qInt.map (Int.castRingHom ℝ)).natDegree ≤ F.dim
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hdeg := (qInt_props h).2.2.2.2.2
    omega

@[simp] theorem toTriple_d {F : FMSParam} (h : F.Admissible) : (toTriple h).d = F.dim := rfl

theorem toTriple_p_map {F : FMSParam} (h : F.Admissible) :
    F.pInt.map (Int.castRingHom ℝ) = (toTriple h).p.poly := rfl

theorem toTriple_q_map {F : FMSParam} (h : F.Admissible) :
    F.qInt.map (Int.castRingHom ℝ) = (toTriple h).q.poly := rfl

theorem toTriple_kappa1 {F : FMSParam} (h : F.Admissible) : (toTriple h).kappa1 = F.kappa1 := by
  change F.dim - (F.pInt.map (Int.castRingHom ℝ)).natDegree = F.kappa1
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have := (pInt_props h).2.2.2.2.2; omega

theorem toTriple_kappa2 {F : FMSParam} (h : F.Admissible) : (toTriple h).kappa2 = F.kappa2 := by
  change F.dim - (F.qInt.map (Int.castRingHom ℝ)).natDegree = F.kappa2
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have := (qInt_props h).2.2.2.2.2; omega

theorem toTriple_admissible {F : FMSParam} (h : F.Admissible) : (toTriple h).Admissible := by
  change 0 < (toTriple h).kappa2
  rw [toTriple_kappa2]; cases F <;> simp [kappa2]

/-- Integer spectral polynomials `fInt = (X - 1)^{κ₁} * pInt` and `gInt = (X + 1)^{κ₂} * qInt`. -/
def fInt (F : FMSParam) : ℤ[X] := (X - 1) ^ F.kappa1 * F.pInt
def gInt (F : FMSParam) : ℤ[X] := (X + 1) ^ F.kappa2 * F.qInt

theorem toTriple_f_eq_map {F : FMSParam} (h : F.Admissible) :
    (toTriple h).f = F.fInt.map (Int.castRingHom ℝ) := by
  change (X - 1) ^ (toTriple h).kappa1 * (toTriple h).p.poly = _
  rw [toTriple_kappa1 h, ← toTriple_p_map h]
  simp [fInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

theorem toTriple_g_eq_map {F : FMSParam} (h : F.Admissible) :
    (toTriple h).g = F.gInt.map (Int.castRingHom ℝ) := by
  change (X + 1) ^ (toTriple h).kappa2 * (toTriple h).q.poly = _
  rw [toTriple_kappa2 h, ← toTriple_q_map h]
  simp [gInt, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

/-! ### 5. Exact Table 1 cleared-denominator identities for `(fInt, gInt)` -/

theorem M1_fInt_mul {j n : ℕ} (h : (M1 j n).Admissible) :
    (X + 1 : ℤ[X]) * (M1 j n).fInt = (X - 1) * (X ^ j + 1) * (X ^ (n - j) + 1) := by
  obtain ⟨_, _, _, _, hj_odd⟩ := h
  simp only [fInt, pInt, kappa1, pow_one]
  calc (X + 1 : ℤ[X]) * ((X - 1) * (altSum j * (X ^ (n - j) + 1)))
      = (X - 1) * ((X + 1) * altSum j) * (X ^ (n - j) + 1) := by ring
    _ = (X - 1) * (X ^ j + 1) * (X ^ (n - j) + 1) := by rw [X_add_one_mul_altSum hj_odd]

theorem M1_gInt_mul (j n : ℕ) :
    (X - 1 : ℤ[X]) * (M1 j n).gInt = (X + 1) * (X ^ n - 1) := by
  simp only [gInt, qInt, kappa2, pow_one]
  calc (X - 1 : ℤ[X]) * ((X + 1) * geomSum n) = (X + 1) * ((X - 1) * geomSum n) := by ring
    _ = (X + 1) * (X ^ n - 1) := by rw [X_sub_one_mul_geomSum]

theorem M2_fInt_mul {j n : ℕ} (h : (M2 j n).Admissible) :
    (X + 1 : ℤ[X]) * (M2 j n).fInt = (X - 1) ^ 2 * (X ^ j - 1) * (X ^ (n - 1 - j) + 1) := by
  obtain ⟨hn_odd, _, _, hjm, _⟩ := h
  simp only [fInt, pInt, kappa1]
  by_cases hj_odd : Odd j
  · rw [if_pos hj_odd]
    have hmj_odd : Odd (n - 1 - j) := by
      obtain ⟨a, rfl⟩ := hn_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b - 1, by omega⟩
    calc (X + 1 : ℤ[X]) * ((X - 1) ^ 3 * (geomSum j * altSum (n - 1 - j)))
        = (X - 1) ^ 2 * ((X - 1) * geomSum j) * ((X + 1) * altSum (n - 1 - j)) := by ring
      _ = (X - 1) ^ 2 * (X ^ j - 1) * (X ^ (n - 1 - j) + 1) := by
          rw [X_sub_one_mul_geomSum, X_add_one_mul_altSum hmj_odd]
  · rw [if_neg hj_odd]
    have h2j : 2 * (j / 2) = j := by obtain ⟨b, rfl⟩ := Nat.not_odd_iff_even.mp hj_odd; omega
    calc (X + 1 : ℤ[X]) * ((X - 1) ^ 3 * (evenGeomSum (j / 2) * (X ^ (n - 1 - j) + 1)))
        = (X - 1) ^ 2 * ((X ^ 2 - 1) * evenGeomSum (j / 2)) * (X ^ (n - 1 - j) + 1) := by ring
      _ = (X - 1) ^ 2 * (X ^ j - 1) * (X ^ (n - 1 - j) + 1) := by
          rw [X_sq_sub_one_mul_evenGeomSum, h2j]

theorem M2_gInt_eq (j n : ℕ) : (M2 j n).gInt = (X + 1) * (X ^ (n - 1) + 1) := by
  simp [gInt, qInt, kappa2]

theorem M3_fInt_eq_proper {j n : ℕ} (hlt : j < n - 2) :
    (M3 j n).fInt = (X - 1) ^ 2 * (X ^ j - 1) * (X ^ (n - 2 - j) + 1) := by
  simp only [fInt, pInt, if_pos hlt, kappa1]
  calc (X - 1 : ℤ[X]) ^ 3 * (geomSum j * (X ^ (n - 2 - j) + 1))
      = (X - 1) ^ 2 * ((X - 1) * geomSum j) * (X ^ (n - 2 - j) + 1) := by ring
    _ = (X - 1) ^ 2 * (X ^ j - 1) * (X ^ (n - 2 - j) + 1) := by rw [X_sub_one_mul_geomSum]

theorem M3_fInt_eq_endpoint (n : ℕ) :
    (M3 (n - 2) n).fInt = (X - 1) ^ 2 * (X ^ (n - 2) - 1) := by
  simp only [fInt, pInt, lt_irrefl, ↓reduceIte, kappa1]
  calc (X - 1 : ℤ[X]) ^ 3 * geomSum (n - 2) = (X - 1) ^ 2 * ((X - 1) * geomSum (n - 2)) := by ring
    _ = (X - 1) ^ 2 * (X ^ (n - 2) - 1) := by rw [X_sub_one_mul_geomSum]

theorem M3_gInt_eq {j n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (M3 j n).gInt = (X + 1) ^ 2 * (X ^ (n - 2) + 1) := by
  have hm_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  simp only [gInt, qInt, kappa2]
  calc (X + 1 : ℤ[X]) ^ 3 * altSum (n - 2) = (X + 1) ^ 2 * ((X + 1) * altSum (n - 2)) := by ring
    _ = (X + 1) ^ 2 * (X ^ (n - 2) + 1) := by rw [X_add_one_mul_altSum hm_odd]

theorem N1_fInt_mul {j k n : ℕ} (h : (N1 j k n).Admissible) :
    let ℓ := n / k
    (X + 1 : ℤ[X]) * (X ^ ℓ + 1) * (N1 j k n).fInt =
      (X - 1) * (X ^ (ℓ * j) + 1) * (X ^ (ℓ * (k + 1 - j)) + 1) := by
  obtain ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  set ℓ := n / k
  have hℓk : ℓ * k = n := Nat.div_mul_cancel hk_dvd
  have hℓ_odd : Odd ℓ := by
    rcases Nat.even_or_odd ℓ with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_right k)
    · exact hod
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_left ℓ)
    · exact hod
  have hj_odd : Odd j := by
    rcases Nat.even_or_odd j with hev | hod
    · exfalso
      have h2d : 2 ∣ Nat.gcd j (k + 1) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hev)
          (even_iff_two_dvd.mp (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩))
      rw [hcop.gcd_eq_one] at h2d; omega
    · exact hod
  have hb_odd : Odd (ℓ * (k + 1 - j)) := hℓ_odd.mul (by
    obtain ⟨a, rfl⟩ := hk_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩)
  simp only [fInt, pInt, kappa1, pow_one]
  calc (X + 1 : ℤ[X]) * (X ^ ℓ + 1) * ((X - 1) * (blockAltSum ℓ j * altSum (ℓ * (k + 1 - j))))
      = (X - 1) * ((X ^ ℓ + 1) * blockAltSum ℓ j) * ((X + 1) * altSum (ℓ * (k + 1 - j))) := by ring
    _ = (X - 1) * (X ^ (ℓ * j) + 1) * (X ^ (ℓ * (k + 1 - j)) + 1) := by
        rw [X_pow_add_one_mul_blockAltSum hj_odd, X_add_one_mul_altSum hb_odd]

theorem N1_gInt_mul {j k n : ℕ} (h : (N1 j k n).Admissible) :
    let ℓ := n / k
    (X - 1 : ℤ[X]) * (X ^ ℓ + 1) * (N1 j k n).gInt = (X + 1) * (X ^ (ℓ * (k + 1)) - 1) := by
  obtain ⟨hn_odd, _, _, hk_dvd, _, _, _⟩ := h
  set ℓ := n / k
  have hℓk : ℓ * k = n := Nat.div_mul_cancel hk_dvd
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_left ℓ)
    · exact hod
  have h2k : 2 * ((k + 1) / 2) = k + 1 := by obtain ⟨m, rfl⟩ := hk_odd; omega
  simp only [gInt, qInt, kappa2, pow_one]
  have hsq : (X ^ ℓ + 1 : ℤ[X]) * (X ^ ℓ - 1) = X ^ (2 * ℓ) - 1 := by
    rw [mul_comm 2 ℓ, pow_mul]; ring
  calc (X - 1 : ℤ[X]) * (X ^ ℓ + 1) * ((X + 1) * (geomSum ℓ * blockGeomSum (2 * ℓ) ((k + 1) / 2)))
      = (X + 1) * ((X ^ ℓ + 1) * ((X - 1) * geomSum ℓ) * blockGeomSum (2 * ℓ) ((k + 1) / 2)) := by ring
    _ = (X + 1) * ((X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) ((k + 1) / 2)) := by
        rw [X_sub_one_mul_geomSum, hsq]
    _ = (X + 1) * (X ^ (ℓ * (k + 1)) - 1) := by
        rw [X_pow_sub_one_mul_blockGeomSum,
          show 2 * ℓ * ((k + 1) / 2) = ℓ * (k + 1) by rw [mul_comm 2 ℓ, mul_assoc, h2k]]

theorem N2_fInt_mul (j k n : ℕ) :
    let ℓ := (n - 1) / k
    (X ^ ℓ - 1 : ℤ[X]) * (N2 j k n).fInt = (X - 1) * (X ^ (ℓ * (k + 1)) - 1) := by
  set ℓ := (n - 1) / k
  simp only [fInt, pInt, kappa1, pow_one]
  calc (X ^ ℓ - 1 : ℤ[X]) * ((X - 1) * blockGeomSum ℓ (k + 1))
      = (X - 1) * ((X ^ ℓ - 1) * blockGeomSum ℓ (k + 1)) := by ring
    _ = (X - 1) * (X ^ (ℓ * (k + 1)) - 1) := by rw [X_pow_sub_one_mul_blockGeomSum]

/-- Shared cleared-denominator identity for `(X + 1) * (X - 1) * (X^ℓ - 1) * N3.pInt` (= `N2.qInt`)! -/
private theorem n3_pInt_mul_factors {j k n : ℕ} (h : (N3 j k n).Admissible) :
    let ℓ := (n - 1) / k
    (X + 1 : ℤ[X]) * (X - 1) * (X ^ ℓ - 1) * (N3 j k n).pInt =
      (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
  obtain ⟨hn_odd, _, _, hk_dvd, _, _, _⟩ := h
  set ℓ := (n - 1) / k
  have hℓk : ℓ * k = n - 1 := Nat.div_mul_cancel hk_dvd
  dsimp only [pInt]
  by_cases hℓ_ev : Even ℓ
  · rw [if_pos hℓ_ev]
    have h2b : 2 * (ℓ * (k + 1 - j) / 2) = ℓ * (k + 1 - j) := by
      obtain ⟨m, hm⟩ := hℓ_ev.mul_right (k + 1 - j); omega
    calc (X + 1 : ℤ[X]) * (X - 1) * (X ^ ℓ - 1) * (blockGeomSum ℓ j * evenGeomSum (ℓ * (k + 1 - j) / 2))
        = ((X ^ ℓ - 1) * blockGeomSum ℓ j) * ((X ^ 2 - 1) * evenGeomSum (ℓ * (k + 1 - j) / 2)) := by ring
      _ = (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
          rw [X_pow_sub_one_mul_blockGeomSum, X_sq_sub_one_mul_evenGeomSum, h2b]
  · rw [if_neg hℓ_ev]
    have hℓ_odd : Odd ℓ := Nat.not_even_iff_odd.mp hℓ_ev
    have hk_ev : Even k := by
      rcases Nat.even_or_odd k with hev | hod
      · exact hev
      · exfalso
        have hodd_n1 : Odd (n - 1) := hℓk ▸ hℓ_odd.mul hod
        have hev_n1 : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
        exact Nat.not_even_iff_odd.mpr hodd_n1 hev_n1
    by_cases hj_ev : Even j
    · rw [if_pos hj_ev]
      have h2j : 2 * (j / 2) = j := by obtain ⟨m, rfl⟩ := hj_ev; omega
      have hsq : (X ^ ℓ + 1 : ℤ[X]) * (X ^ ℓ - 1) = X ^ (2 * ℓ) - 1 := by
        rw [mul_comm 2 ℓ, pow_mul]; ring
      calc (X + 1 : ℤ[X]) * (X - 1) * (X ^ ℓ - 1) *
            (altSum ℓ * blockGeomSum (2 * ℓ) (j / 2) * geomSum (ℓ * (k + 1 - j)))
          = (((X + 1) * altSum ℓ) * (X ^ ℓ - 1) * blockGeomSum (2 * ℓ) (j / 2)) *
              ((X - 1) * geomSum (ℓ * (k + 1 - j))) := by ring
        _ = ((X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) (j / 2)) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
            rw [X_add_one_mul_altSum hℓ_odd, hsq, X_sub_one_mul_geomSum]
        _ = (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
            rw [X_pow_sub_one_mul_blockGeomSum,
              show 2 * ℓ * (j / 2) = ℓ * j by rw [mul_comm 2 ℓ, mul_assoc, h2j]]
    · rw [if_neg hj_ev]
      have hkj_ev : Even (k + 1 - j) := by
        obtain ⟨a, rfl⟩ := hk_ev; obtain ⟨b, rfl⟩ := Nat.not_even_iff_odd.mp hj_ev
        exact ⟨a - b, by omega⟩
      have h2b : 2 * (ℓ * (k + 1 - j) / 2) = ℓ * (k + 1 - j) := by
        obtain ⟨m, hm⟩ := hkj_ev.mul_left ℓ; omega
      calc (X + 1 : ℤ[X]) * (X - 1) * (X ^ ℓ - 1) * (blockGeomSum ℓ j * evenGeomSum (ℓ * (k + 1 - j) / 2))
          = ((X ^ ℓ - 1) * blockGeomSum ℓ j) * ((X ^ 2 - 1) * evenGeomSum (ℓ * (k + 1 - j) / 2)) := by ring
        _ = (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
            rw [X_pow_sub_one_mul_blockGeomSum, X_sq_sub_one_mul_evenGeomSum, h2b]

theorem N2_gInt_mul {j k n : ℕ} (h : (N2 j k n).Admissible) :
    let ℓ := (n - 1) / k
    (X - 1 : ℤ[X]) * (X ^ ℓ - 1) * (N2 j k n).gInt =
      (X + 1) ^ 2 * (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
  have h0 := n3_pInt_mul_factors (j := j) (k := k) (n := n) h
  dsimp only [gInt, kappa2]
  change (X - 1) * (X ^ ((n - 1) / k) - 1) * ((X + 1) ^ 3 * (N3 j k n).pInt) = _
  calc (X - 1 : ℤ[X]) * (X ^ ((n - 1) / k) - 1) * ((X + 1) ^ 3 * (N3 j k n).pInt)
      = (X + 1) ^ 2 * ((X + 1) * (X - 1) * (X ^ ((n - 1) / k) - 1) * (N3 j k n).pInt) := by ring
    _ = (X + 1) ^ 2 * ((X ^ (((n - 1) / k) * j) - 1) * (X ^ (((n - 1) / k) * (k + 1 - j)) - 1)) := by
        rw [h0]
    _ = _ := by ring

theorem N3_fInt_mul {j k n : ℕ} (h : (N3 j k n).Admissible) :
    let ℓ := (n - 1) / k
    (X + 1 : ℤ[X]) * (X ^ ℓ - 1) * (N3 j k n).fInt =
      (X - 1) ^ 2 * (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
  have h0 := n3_pInt_mul_factors (j := j) (k := k) (n := n) h
  dsimp only [fInt, kappa1]
  calc (X + 1 : ℤ[X]) * (X ^ ((n - 1) / k) - 1) * ((X - 1) ^ 3 * (N3 j k n).pInt)
      = (X - 1) ^ 2 * ((X + 1) * (X - 1) * (X ^ ((n - 1) / k) - 1) * (N3 j k n).pInt) := by ring
    _ = (X - 1) ^ 2 * ((X ^ (((n - 1) / k) * j) - 1) * (X ^ (((n - 1) / k) * (k + 1 - j)) - 1)) := by
        rw [h0]
    _ = _ := by ring

theorem N3_gInt_mul (j k n : ℕ) :
    let ℓ := (n - 1) / k
    (X ^ ℓ - 1 : ℤ[X]) * (N3 j k n).gInt = (X + 1) * (X ^ (ℓ * (k + 1)) - 1) := by
  set ℓ := (n - 1) / k
  simp only [gInt, qInt, kappa2, pow_one]
  calc (X ^ ℓ - 1 : ℤ[X]) * ((X + 1) * blockGeomSum ℓ (k + 1))
      = (X + 1) * ((X ^ ℓ - 1) * blockGeomSum ℓ (k + 1)) := by ring
    _ = (X + 1) * (X ^ (ℓ * (k + 1)) - 1) := by rw [X_pow_sub_one_mul_blockGeomSum]

theorem N4_fInt_mul (j k n : ℕ) :
    let ℓ := (n - 2) / k
    (X ^ ℓ - 1 : ℤ[X]) * (N4 j k n).fInt =
      (X - 1) ^ 2 * (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
  set ℓ := (n - 2) / k
  simp only [fInt, pInt, kappa1]
  calc (X ^ ℓ - 1 : ℤ[X]) * ((X - 1) ^ 3 * (blockGeomSum ℓ j * geomSum (ℓ * (k + 1 - j))))
      = (X - 1) ^ 2 * ((X ^ ℓ - 1) * blockGeomSum ℓ j) * ((X - 1) * geomSum (ℓ * (k + 1 - j))) := by ring
    _ = (X - 1) ^ 2 * (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (k + 1 - j)) - 1) := by
        rw [X_pow_sub_one_mul_blockGeomSum, X_sub_one_mul_geomSum]

theorem N4_gInt_mul {j k n : ℕ} (h : (N4 j k n).Admissible) :
    let ℓ := (n - 2) / k
    (X ^ ℓ - 1 : ℤ[X]) * (N4 j k n).gInt = (X + 1) ^ 2 * (X ^ (ℓ * (k + 1)) - 1) := by
  obtain ⟨hn_odd, _, _, hk_dvd, _, _, _⟩ := h
  set ℓ := (n - 2) / k
  have hℓk : ℓ * k = n - 2 := Nat.div_mul_cancel hk_dvd
  have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hℓ_odd : Odd ℓ := by
    rcases Nat.even_or_odd ℓ with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_right k)
    · exact hod
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_left ℓ)
    · exact hod
  have h2k : 2 * ((k + 1) / 2) = k + 1 := by obtain ⟨m, rfl⟩ := hk_odd; omega
  have hsq : (X ^ ℓ + 1 : ℤ[X]) * (X ^ ℓ - 1) = X ^ (2 * ℓ) - 1 := by
    rw [mul_comm 2 ℓ, pow_mul]; ring
  simp only [gInt, qInt, kappa2]
  calc (X ^ ℓ - 1 : ℤ[X]) * ((X + 1) ^ 3 * (altSum ℓ * blockGeomSum (2 * ℓ) ((k + 1) / 2)))
      = (X + 1) ^ 2 * (((X + 1) * altSum ℓ) * (X ^ ℓ - 1) * blockGeomSum (2 * ℓ) ((k + 1) / 2)) := by ring
    _ = (X + 1) ^ 2 * ((X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) ((k + 1) / 2)) := by
        rw [X_add_one_mul_altSum hℓ_odd, hsq]
    _ = (X + 1) ^ 2 * (X ^ (ℓ * (k + 1)) - 1) := by
        rw [X_pow_sub_one_mul_blockGeomSum,
          show 2 * ℓ * ((k + 1) / 2) = ℓ * (k + 1) by rw [mul_comm 2 ℓ, mul_assoc, h2k]]

/-! ### 6. Cross-family, symmetry, and spectral-duality coincidences (Table 1) -/

/-- Helper: two admissible `FMSParam`s with identical `dim`, `fInt`, and `gInt` produce the exact
same `HGM.Triple` and `(pInt, qInt)`! -/
theorem eq_pInt_qInt_of_fInt_gInt_eq {F G : FMSParam} (hF : F.Admissible) (hG : G.Admissible)
    (hdim : F.dim = G.dim) (hf : F.fInt = G.fInt) (hg : F.gInt = G.gInt) :
    F.pInt = G.pInt ∧ F.qInt = G.qInt := by
  have hk1 : F.kappa1 = G.kappa1 := by
    have hF1 := (pInt_props hF).2.2.2.1
    have hG1 := (pInt_props hG).2.2.2.1
    -- Compare multiplicity of `(X - 1)` in `fInt`!
    by_contra hne
    have hF_in : F.kappa1 = 1 ∨ F.kappa1 = 3 := by cases F <;> simp [kappa1]
    have hG_in : G.kappa1 = 1 ∨ G.kappa1 = 3 := by cases G <;> simp [kappa1]
    rcases hF_in with h1 | h3 <;> rcases hG_in with g1 | g3
    · omega
    · have hdiv : (X - 1 : ℤ[X]) * F.pInt = (X - 1) ^ 3 * G.pInt := by
        simpa [fInt, h1, g3] using hf
      have hcancel : F.pInt = (X - 1) ^ 2 * G.pInt := by
        apply mul_left_cancel₀ (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero
        calc (X - 1) * F.pInt = (X - 1) ^ 3 * G.pInt := hdiv
          _ = (X - 1) * ((X - 1) ^ 2 * G.pInt) := by ring
      have := congrArg (Polynomial.eval (1 : ℤ)) hcancel
      simp at this; exact hF1 this
    · have hdiv : (X - 1 : ℤ[X]) ^ 3 * F.pInt = (X - 1) * G.pInt := by
        simpa [fInt, h3, g1] using hf
      have hcancel : G.pInt = (X - 1) ^ 2 * F.pInt := by
        apply mul_left_cancel₀ (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero
        calc (X - 1) * G.pInt = (X - 1) ^ 3 * F.pInt := hdiv.symm
          _ = (X - 1) * ((X - 1) ^ 2 * F.pInt) := by ring
      have := congrArg (Polynomial.eval (1 : ℤ)) hcancel
      simp at this; exact hG1 this
    · omega
  have hk2 : F.kappa2 = G.kappa2 := by
    have hFm1 := (qInt_props hF).2.2.2.2.1
    have hGm1 := (qInt_props hG).2.2.2.2.1
    by_contra hne
    have hF_in : F.kappa2 = 1 ∨ F.kappa2 = 3 := by cases F <;> simp [kappa2]
    have hG_in : G.kappa2 = 1 ∨ G.kappa2 = 3 := by cases G <;> simp [kappa2]
    rcases hF_in with h1 | h3 <;> rcases hG_in with g1 | g3
    · omega
    · have hdiv : (X + 1 : ℤ[X]) * F.qInt = (X + 1) ^ 3 * G.qInt := by
        simpa [gInt, h1, g3] using hg
      have hcancel : F.qInt = (X + 1) ^ 2 * G.qInt := by
        apply mul_left_cancel₀ (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero
        calc (X + 1) * F.qInt = (X + 1) ^ 3 * G.qInt := hdiv
          _ = (X + 1) * ((X + 1) ^ 2 * G.qInt) := by ring
      have := congrArg (Polynomial.eval (-1 : ℤ)) hcancel
      simp at this; exact hFm1 this
    · have hdiv : (X + 1 : ℤ[X]) ^ 3 * F.qInt = (X + 1) * G.qInt := by
        simpa [gInt, h3, g1] using hg
      have hcancel : G.qInt = (X + 1) ^ 2 * F.qInt := by
        apply mul_left_cancel₀ (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero
        calc (X + 1) * G.qInt = (X + 1) ^ 3 * F.qInt := hdiv.symm
          _ = (X + 1) * ((X + 1) ^ 2 * F.qInt) := by ring
      have := congrArg (Polynomial.eval (-1 : ℤ)) hcancel
      simp at this; exact hGm1 this
    · omega
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ ((Polynomial.monic_X_sub_C (1 : ℤ)).pow F.kappa1).ne_zero
    simpa [fInt, hk1] using hf
  · apply mul_left_cancel₀ ((Polynomial.monic_X_add_C (1 : ℤ)).pow F.kappa2).ne_zero
    simpa [gInt, hk2] using hg

/-- `toTriple` equality and thinness equivalence from identical `dim`, `pInt`, `qInt`. -/
theorem toTriple_eq_of_pInt_qInt_eq {F G : FMSParam} (hF : F.Admissible) (hG : G.Admissible)
    (hdim : F.dim = G.dim) (hp : F.pInt = G.pInt) (hq : F.qInt = G.qInt) :
    toTriple hF = toTriple hG := by
  apply HGM.Triple.ext
  · apply HGM.CorePoly.ext; change F.pInt.map (Int.castRingHom ℝ) = G.pInt.map (Int.castRingHom ℝ); rw [hp]
  · apply HGM.CorePoly.ext; change F.qInt.map (Int.castRingHom ℝ) = G.qInt.map (Int.castRingHom ℝ); rw [hq]
  · exact hdim

/-- **Coincidence 1 (Table 1)**: `N4(1, 1, n) = M3(n - 2, n)` for all odd `n ≥ 5`. -/
theorem N4_one_one_eq_M3_end {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (N4 1 1 n).pInt = (M3 (n - 2) n).pInt ∧ (N4 1 1 n).qInt = (M3 (n - 2) n).qInt := by
  have h1 : (N4 1 1 n).Admissible := ⟨hn_odd, hn5, le_rfl, one_dvd _, le_rfl, le_rfl, Nat.coprime_one_left _⟩
  have h2 : (M3 (n - 2) n).Admissible := ⟨hn_odd, hn5, by omega, le_rfl, by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩⟩
  apply eq_pInt_qInt_of_fInt_gInt_eq h1 h2 rfl
  · simp [fInt, pInt, kappa1, blockGeomSum]
  · simp [gInt, qInt, kappa2, blockGeomSum]

private theorem X_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) : (X ^ m - 1 : ℤ[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun P : ℤ[X] => P.coeff m) h0
  simp [Polynomial.coeff_one, show m ≠ 0 by omega] at this

/-- **Coincidence 2 (Table 1)**: `N3(1, 1, n) = M2((n - 1) / 2, n)` for all odd `n ≥ 5`. -/
theorem N3_one_one_eq_M2_mid {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (N3 1 1 n).pInt = (M2 ((n - 1) / 2) n).pInt ∧ (N3 1 1 n).qInt = (M2 ((n - 1) / 2) n).qInt := by
  have h1 : (N3 1 1 n).Admissible := ⟨hn_odd, hn5, le_rfl, one_dvd _, le_rfl, le_rfl, Nat.coprime_one_left _⟩
  have hm_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  have h2 : (M2 ((n - 1) / 2) n).Admissible := by
    refine ⟨hn_odd, hn5, by omega, by omega, ?_⟩
    have hgcd : Nat.gcd ((n - 1) / 2) (n - 1) = (n - 1) / 2 := by
      apply Nat.gcd_eq_left; obtain ⟨a, ha⟩ := hm_ev; exact ⟨2, by omega⟩
    rw [hgcd, Nat.div_self (by omega)]; exact odd_one
  apply eq_pInt_qInt_of_fInt_gInt_eq h1 h2 rfl
  · have hmul1 := N3_fInt_mul h1
    have hmul2 := M2_fInt_mul h2
    have hℓ : (n - 1) / 1 = n - 1 := Nat.div_one _
    have hmid : n - 1 - (n - 1) / 2 = (n - 1) / 2 := by obtain ⟨a, ha⟩ := hm_ev; omega
    have hne : (X + 1 : ℤ[X]) * (X ^ (n - 1) - 1) ≠ 0 :=
      mul_ne_zero (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero (X_pow_sub_one_ne_zero (by omega))
    apply mul_left_cancel₀ hne
    rw [show (X + 1 : ℤ[X]) * (X ^ (n - 1) - 1) * (N3 1 1 n).fInt =
        (X - 1) ^ 2 * (X ^ (n - 1) - 1) * (X ^ (n - 1) - 1) by simpa [hℓ] using hmul1]
    have hfac : (X ^ (n - 1) - 1 : ℤ[X]) = (X ^ ((n - 1) / 2) - 1) * (X ^ ((n - 1) / 2) + 1) := by
      have h2m : (n - 1) / 2 + (n - 1) / 2 = n - 1 := by obtain ⟨a, ha⟩ := hm_ev; omega
      calc (X ^ (n - 1) - 1 : ℤ[X]) = X ^ ((n - 1) / 2 + (n - 1) / 2) - 1 := by rw [h2m]
        _ = (X ^ ((n - 1) / 2)) ^ 2 - 1 := by rw [pow_add, sq]
        _ = (X ^ ((n - 1) / 2) - 1) * (X ^ ((n - 1) / 2) + 1) := by ring
    calc (X - 1 : ℤ[X]) ^ 2 * (X ^ (n - 1) - 1) * (X ^ (n - 1) - 1)
        = (X ^ (n - 1) - 1) * ((X - 1) ^ 2 * (X ^ ((n - 1) / 2) - 1) * (X ^ (n - 1 - (n - 1) / 2) + 1)) := by
            rw [hmid, hfac]; ring
      _ = (X ^ (n - 1) - 1) * ((X + 1) * (M2 ((n - 1) / 2) n).fInt) := by rw [hmul2]
      _ = (X + 1) * (X ^ (n - 1) - 1) * (M2 ((n - 1) / 2) n).fInt := by ring
  · simp only [gInt, qInt, kappa2, Nat.div_one, blockGeomSum, Finset.sum_range_succ,
      Finset.sum_range_zero, mul_zero, pow_zero, mul_one, pow_one]
    ring

/-- **Coincidence 3 (Table 1)**: `N3(j, k, n) = N2(j, k, n)^∨` whenever `ℓ = (n - 1) / k` is even!
In fact `toTriple hN3 = (toTriple hN2).dual (toTriple_admissible hN2)` literally! -/
theorem N3_eq_N2_dual_of_even_ell {j k n : ℕ} (_hN2 : (N2 j k n).Admissible)
    (hℓ_ev : Even ((n - 1) / k)) :
    (N3 j k n).pInt = (N2 j k n).qInt.comp (-X) ∧
    (N3 j k n).qInt = (N2 j k n).pInt.comp (-X) := by
  have heven_comp : ∀ (m r : ℕ), Even m → (blockGeomSum m r).comp (-X) = blockGeomSum m r := by
    intro m r hm
    unfold blockGeomSum
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.pow_comp, Polynomial.X_comp, neg_pow, (hm.mul_right i).neg_one_pow, one_mul]
  constructor
  · change (N3 j k n).pInt = (N3 j k n).pInt.comp (-X)
    simp only [pInt, if_pos hℓ_ev, Polynomial.mul_comp, heven_comp _ _ hℓ_ev,
      evenGeomSum_eq_blockGeomSum, heven_comp _ _ even_two]
  · change (N2 j k n).pInt = (N2 j k n).pInt.comp (-X)
    simp only [pInt, heven_comp _ _ hℓ_ev]

/-- **Symmetry `j ↔ k + 1 - j` in `N1, N2, N3, N4`**: preserves `pInt`, `qInt`, and `Admissible`! -/
theorem N_symm_admissible_coprime {j k : ℕ} (hjk : j ≤ k) (hcop : Nat.Coprime j (k + 1)) :
    Nat.Coprime (k + 1 - j) (k + 1) := by
  have h1 : k + 1 = (k + 1 - j) + j := (Nat.sub_add_cancel (by omega)).symm
  rw [Nat.Coprime] at hcop ⊢
  calc Nat.gcd (k + 1 - j) (k + 1)
      = Nat.gcd (k + 1 - j) ((k + 1 - j) + j) := by rw [← h1]
    _ = Nat.gcd (k + 1 - j) j := Nat.gcd_self_add_right _ _
    _ = Nat.gcd j (k + 1 - j) := Nat.gcd_comm _ _
    _ = Nat.gcd j ((k + 1 - j) + j) := (Nat.gcd_add_self_right _ _).symm
    _ = Nat.gcd j (k + 1) := by rw [← h1]
    _ = 1 := hcop

theorem N1_symm {j k n : ℕ} (h : (N1 j k n).Admissible) :
    (N1 (k + 1 - j) k n).Admissible ∧
    (N1 (k + 1 - j) k n).pInt = (N1 j k n).pInt ∧
    (N1 (k + 1 - j) k n).qInt = (N1 j k n).qInt := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  have h' : (N1 (k + 1 - j) k n).Admissible :=
    ⟨hn_odd, hn5, hk1, hk_dvd, by omega, by omega, N_symm_admissible_coprime hjk hcop⟩
  refine ⟨h', ?_⟩
  apply eq_pInt_qInt_of_fInt_gInt_eq h' h rfl
  · have h1 := N1_fInt_mul h'
    have h2 := N1_fInt_mul h
    have hsub : k + 1 - (k + 1 - j) = j := by omega
    have hne : (X + 1 : ℤ[X]) * (X ^ (n / k) + 1) ≠ 0 := by
      have hℓ_pos : 1 ≤ n / k := by
        have hℓk := Nat.div_mul_cancel hk_dvd
        rcases Nat.eq_zero_or_pos (n / k) with h0 | hpos
        · rw [h0, zero_mul] at hℓk; omega
        · exact hpos
      exact mul_ne_zero (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero
        (X_pow_add_one_natDegree_monic_rev hℓ_pos).2.1.ne_zero
    apply mul_left_cancel₀ hne
    rw [h1, h2, hsub]; ring
  · rfl

theorem N2_symm {j k n : ℕ} (h : (N2 j k n).Admissible) :
    (N2 (k + 1 - j) k n).Admissible ∧
    (N2 (k + 1 - j) k n).pInt = (N2 j k n).pInt ∧
    (N2 (k + 1 - j) k n).qInt = (N2 j k n).qInt := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  have h' : (N2 (k + 1 - j) k n).Admissible :=
    ⟨hn_odd, hn5, hk1, hk_dvd, by omega, by omega, N_symm_admissible_coprime hjk hcop⟩
  refine ⟨h', ?_⟩
  apply eq_pInt_qInt_of_fInt_gInt_eq h' h rfl rfl
  have h1 := N2_gInt_mul h'
  have h2 := N2_gInt_mul h
  have hsub : k + 1 - (k + 1 - j) = j := by omega
  have hne : (X - 1 : ℤ[X]) * (X ^ ((n - 1) / k) - 1) ≠ 0 := by
    have hℓ_pos : 1 ≤ (n - 1) / k := by
      have hℓk := Nat.div_mul_cancel hk_dvd
      rcases Nat.eq_zero_or_pos ((n - 1) / k) with h0 | hpos
      · rw [h0, zero_mul] at hℓk; omega
      · exact hpos
    exact mul_ne_zero (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero (X_pow_sub_one_ne_zero hℓ_pos)
  apply mul_left_cancel₀ hne
  rw [h1, h2, hsub]; ring

theorem N3_symm {j k n : ℕ} (h : (N3 j k n).Admissible) :
    (N3 (k + 1 - j) k n).Admissible ∧
    (N3 (k + 1 - j) k n).pInt = (N3 j k n).pInt ∧
    (N3 (k + 1 - j) k n).qInt = (N3 j k n).qInt := by
  have h2 := N2_symm (j := j) (k := k) (n := n) h
  exact ⟨h2.1, h2.2.2, h2.2.1⟩

theorem N4_symm {j k n : ℕ} (h : (N4 j k n).Admissible) :
    (N4 (k + 1 - j) k n).Admissible ∧
    (N4 (k + 1 - j) k n).pInt = (N4 j k n).pInt ∧
    (N4 (k + 1 - j) k n).qInt = (N4 j k n).qInt := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  have h' : (N4 (k + 1 - j) k n).Admissible :=
    ⟨hn_odd, hn5, hk1, hk_dvd, by omega, by omega, N_symm_admissible_coprime hjk hcop⟩
  refine ⟨h', ?_⟩
  apply eq_pInt_qInt_of_fInt_gInt_eq h' h rfl
  · have h1 := N4_fInt_mul (k + 1 - j) k n
    have h2 := N4_fInt_mul j k n
    have hsub : k + 1 - (k + 1 - j) = j := by omega
    have hne : (X ^ ((n - 2) / k) - 1 : ℤ[X]) ≠ 0 := by
      have hℓ_pos : 1 ≤ (n - 2) / k := by
        have hℓk := Nat.div_mul_cancel hk_dvd
        rcases Nat.eq_zero_or_pos ((n - 2) / k) with h0 | hpos
        · rw [h0, zero_mul] at hℓk; omega
        · exact hpos
      exact X_pow_sub_one_ne_zero hℓ_pos
    apply mul_left_cancel₀ hne
    rw [h1, h2, hsub]; ring
  · rfl

/-- **Coincidence 4 (Table 1)**: `N1(1, 3, 9) = N1(3, 3, 9) = M1(3, 9)^∨`! -/
theorem N1_1_3_9_eq_M1_3_9_dual :
    (N1 1 3 9).pInt = (M1 3 9).qInt.comp (-X) ∧
    (N1 1 3 9).qInt = (M1 3 9).pInt.comp (-X) := by
  have h1 : (N1 1 3 9).pInt = altSum 9 := by
    simp [pInt, blockAltSum, altSum, Finset.sum_range_succ]
  have h2 : (M1 3 9).qInt.comp (-X) = altSum 9 := by
    simp only [qInt, geomSum, altSum, Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [neg_pow (X : ℤ[X]) i]; simp
  have h3 : (N1 1 3 9).qInt = geomSum 3 * (X ^ 6 + 1) := by
    simp only [qInt, blockGeomSum, geomSum, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have h4 : (M1 3 9).pInt.comp (-X) = geomSum 3 * (X ^ 6 + 1) := by
    simp only [pInt, altSum, geomSum, Finset.sum_range_succ, Finset.sum_range_zero,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.zero_comp, Polynomial.C_comp]
    norm_num
  exact ⟨h1.trans h2.symm, h3.trans h4.symm⟩

private theorem thin_congr {T₁ T₂ : HGM.Triple} (hT : T₁ = T₂)
    {p₁ q₁ p₂ q₂ : ℤ[X]} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hp₁ : p₁.map (Int.castRingHom ℝ) = T₁.p.poly) (hq₁ : q₁.map (Int.castRingHom ℝ) = T₁.q.poly)
    (hp₂ : p₂.map (Int.castRingHom ℝ) = T₂.p.poly) (hq₂ : q₂.map (Int.castRingHom ℝ) = T₂.q.poly) :
    HGM.CompanionCoordinates.Thin T₁ p₁ q₁ hp₁ hq₁ ↔
    HGM.CompanionCoordinates.Thin T₂ p₂ q₂ hp₂ hq₂ := by
  subst hT; subst hp; subst hq; rfl

/-- Spectral duality transfer: if `F` and `G` are dual (`F.pInt = G.qInt(-X)`, `F.qInt = G.pInt(-X)`,
same `dim`), then `Thin F ↔ Thin G` (directly from `HGM.Triple.dual_thin_iff`)! -/
theorem thin_iff_of_dual {F G : FMSParam} (hF : F.Admissible) (hG : G.Admissible)
    (hdim : F.dim = G.dim)
    (hp : F.pInt = G.qInt.comp (-X)) (hq : F.qInt = G.pInt.comp (-X)) :
    HGM.CompanionCoordinates.Thin (toTriple hF) F.pInt F.qInt (toTriple_p_map hF) (toTriple_q_map hF) ↔
    HGM.CompanionCoordinates.Thin (toTriple hG) G.pInt G.qInt (toTriple_p_map hG) (toTriple_q_map hG) := by
  have hTeq : toTriple hF = (toTriple hG).dual (toTriple_admissible hG) := by
    apply HGM.Triple.ext
    · apply HGM.CorePoly.ext
      change F.pInt.map (Int.castRingHom ℝ) = (G.qInt.map (Int.castRingHom ℝ)).comp (-X)
      rw [hp, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    · apply HGM.CorePoly.ext
      change F.qInt.map (Int.castRingHom ℝ) = (G.pInt.map (Int.castRingHom ℝ)).comp (-X)
      rw [hq, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    · exact hdim
  rw [(toTriple hG).dual_thin_iff (toTriple_admissible hG) G.pInt G.qInt
    (toTriple_p_map hG) (toTriple_q_map hG)]
  exact thin_congr hTeq hp hq (toTriple_p_map hF) (toTriple_q_map hF)
    ((toTriple hG).dual_p_map_int (toTriple_admissible hG) G.qInt (toTriple_q_map hG))
    ((toTriple hG).dual_q_map_int (toTriple_admissible hG) G.pInt (toTriple_p_map hG))

/-- Same-triple transfer: if `F` and `G` have equal `dim`, `pInt`, `qInt`, then `Thin F ↔ Thin G`. -/
theorem thin_iff_of_eq {F G : FMSParam} (hF : F.Admissible) (hG : G.Admissible)
    (hdim : F.dim = G.dim) (hp : F.pInt = G.pInt) (hq : F.qInt = G.qInt) :
    HGM.CompanionCoordinates.Thin (toTriple hF) F.pInt F.qInt (toTriple_p_map hF) (toTriple_q_map hF) ↔
    HGM.CompanionCoordinates.Thin (toTriple hG) G.pInt G.qInt (toTriple_p_map hG) (toTriple_q_map hG) := by
  have hTeq : toTriple hF = toTriple hG := by
    apply HGM.Triple.ext
    · apply HGM.CorePoly.ext; change F.pInt.map _ = G.pInt.map _; rw [hp]
    · apply HGM.CorePoly.ext; change F.qInt.map _ = G.qInt.map _; rw [hq]
    · exact hdim
  exact thin_congr hTeq hp hq (toTriple_p_map hF) (toTriple_q_map hF)
    (toTriple_p_map hG) (toTriple_q_map hG)

/-- Every admissible FMS family member has all complex roots of `p` and `q` on the unit circle! -/
theorem toTriple_unitCircle {F : FMSParam} (h : F.Admissible) : (toTriple h).UnitCircle := by
  have to_complex : ∀ (P : ℤ[X]) (z : ℂ),
      Polynomial.aeval z (P.map (Int.castRingHom ℝ)) = 0 → Polynomial.aeval z P = 0 := by
    intro P z hz
    have : Polynomial.aeval z P = Polynomial.aeval z (P.map (Int.castRingHom ℝ)) := by
      change Polynomial.eval₂ (algebraMap ℤ ℂ) z P =
        Polynomial.eval₂ (algebraMap ℝ ℂ) z (P.map (Int.castRingHom ℝ))
      rw [Polynomial.eval₂_map]; congr 1
    rw [this]; exact hz
  have hroot_f : ∀ z : ℂ, Polynomial.aeval z F.pInt = 0 → Polynomial.aeval z F.fInt = 0 := by
    intro z hz; simp [fInt, hz]
  have hroot_g : ∀ z : ℂ, Polynomial.aeval z F.qInt = 0 → Polynomial.aeval z F.gInt = 0 := by
    intro z hz; simp [gInt, hz]
  have hpm1 : ∀ (z : ℂ), z - 1 = 0 ∨ z + 1 = 0 → ‖z‖ = 1 := by
    rintro z (h1 | h2)
    · rw [sub_eq_zero.mp h1, norm_one]
    · rw [eq_neg_of_add_eq_zero_left h2, norm_neg, norm_one]
  have hpow : ∀ (m : ℕ) (z : ℂ), 1 ≤ m → (z ^ m - 1 = 0 ∨ z ^ m + 1 = 0) → ‖z‖ = 1 := by
    rintro m z hm (h1 | h2)
    · exact norm_eq_one_of_pow_eq_one hm (sub_eq_zero.mp h1)
    · exact norm_eq_one_of_pow_eq_neg_one hm (eq_neg_of_add_eq_zero_left h2)
  have hℓpos : ∀ {m k : ℕ}, 1 ≤ m → k ∣ m → 1 ≤ m / k := by
    intro m k hm hd
    have hmul := Nat.div_mul_cancel hd
    rcases Nat.eq_zero_or_pos (m / k) with h0 | hpos
    · rw [h0, zero_mul] at hmul; omega
    · exact hpos
  constructor
  · intro z hz
    have hfz := hroot_f z (to_complex F.pInt z hz)
    cases F with
    | M1 j n =>
      have ⟨_, hn5, hj1, hjn, _⟩ := h
      have hm := congrArg (Polynomial.aeval z) (M1_fInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hfz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hpm1 z (Or.inl h1)
        · exact hpow j z hj1 (Or.inr h2)
      · exact hpow (n - j) z (by omega) (Or.inr h3)
    | M2 j n =>
      have ⟨_, hn5, hj1, hjm, _⟩ := h
      have hm := congrArg (Polynomial.aeval z) (M2_fInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hfz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hpm1 z (Or.inl (eq_zero_of_pow_eq_zero h1))
        · exact hpow j z hj1 (Or.inl h2)
      · exact hpow (n - 1 - j) z (by omega) (Or.inr h3)
    | M3 j n =>
      have ⟨_, hn5, hj1, hjm, _⟩ := h
      by_cases hlt : j < n - 2
      · have hm := congrArg (Polynomial.aeval z) (M3_fInt_eq_proper hlt)
        simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hfz] at hm
        rcases mul_eq_zero.mp hm.symm with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact hpm1 z (Or.inl (eq_zero_of_pow_eq_zero h1))
          · exact hpow j z hj1 (Or.inl h2)
        · exact hpow (n - 2 - j) z (by omega) (Or.inr h3)
      · have hjeq : j = n - 2 := by omega
        subst hjeq
        have hm := congrArg (Polynomial.aeval z) (M3_fInt_eq_endpoint n)
        simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hfz] at hm
        rcases mul_eq_zero.mp hm.symm with h1 | h2
        · exact hpm1 z (Or.inl (eq_zero_of_pow_eq_zero h1))
        · exact hpow (n - 2) z (by omega) (Or.inl h2)
    | N1 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N1_fInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hfz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hpm1 z (Or.inl h1)
        · exact hpow ((n / k) * j) z (Nat.mul_pos hℓ hj1) (Or.inr h2)
      · exact hpow ((n / k) * (k + 1 - j)) z (Nat.mul_pos hℓ (by omega)) (Or.inr h3)
    | N2 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, _, _, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N2_fInt_mul j k n)
      simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hfz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inl h1)
      · exact hpow ((n - 1) / k * (k + 1)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h2)
    | N3 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N3_fInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hfz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hpm1 z (Or.inl (eq_zero_of_pow_eq_zero h1))
        · exact hpow ((n - 1) / k * j) z (Nat.mul_pos hℓ hj1) (Or.inl h2)
      · exact hpow ((n - 1) / k * (k + 1 - j)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h3)
    | N4 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N4_fInt_mul j k n)
      simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one, hfz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hpm1 z (Or.inl (eq_zero_of_pow_eq_zero h1))
        · exact hpow ((n - 2) / k * j) z (Nat.mul_pos hℓ hj1) (Or.inl h2)
      · exact hpow ((n - 2) / k * (k + 1 - j)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h3)
  · intro z hz
    have hgz := hroot_g z (to_complex F.qInt z hz)
    cases F with
    | M1 j n =>
      have ⟨_, hn5, _, _, _⟩ := h
      have hm := congrArg (Polynomial.aeval z) (M1_gInt_mul j n)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hgz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inr h1)
      · exact hpow n z (by omega) (Or.inl h2)
    | M2 j n =>
      have ⟨_, hn5, _, _, _⟩ := h
      have hm := congrArg (Polynomial.aeval z) (M2_gInt_eq j n)
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, hgz] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inr h1)
      · exact hpow (n - 1) z (by omega) (Or.inr h2)
    | M3 j n =>
      have ⟨hn_odd, hn5, _, _, _⟩ := h
      have hm := congrArg (Polynomial.aeval z) (M3_gInt_eq (j := j) hn_odd hn5)
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one, hgz] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inr (eq_zero_of_pow_eq_zero h1))
      · exact hpow (n - 2) z (by omega) (Or.inr h2)
    | N1 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, _, _, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N1_gInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hgz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inr h1)
      · exact hpow (n / k * (k + 1)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h2)
    | N2 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N2_gInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hgz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact hpm1 z (Or.inr (eq_zero_of_pow_eq_zero h1))
        · exact hpow ((n - 1) / k * j) z (Nat.mul_pos hℓ hj1) (Or.inl h2)
      · exact hpow ((n - 1) / k * (k + 1 - j)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h3)
    | N3 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, _, _, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N3_gInt_mul j k n)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hgz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inr h1)
      · exact hpow ((n - 1) / k * (k + 1)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h2)
    | N4 j k n =>
      have ⟨_, hn5, hk1, hk_dvd, _, _, _⟩ := h
      have hℓ := hℓpos (by omega) hk_dvd
      have hm := congrArg (Polynomial.aeval z) (N4_gInt_mul h)
      simp only [map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hgz, mul_zero] at hm
      rcases mul_eq_zero.mp hm.symm with h1 | h2
      · exact hpm1 z (Or.inr (eq_zero_of_pow_eq_zero h1))
      · exact hpow ((n - 2) / k * (k + 1)) z (Nat.mul_pos hℓ (by omega)) (Or.inl h2)

end FMSParam

end HGM.Lorentzian
