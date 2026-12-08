import HGM.Lorentzian.IntrinsicADE.DilatedLatticeDefs

/-! Dilation of the integral moment lattice. Orbit powers are grouped by
their residues modulo the dilation. The argument works in either companion order. -/

noncomputable section

namespace HGM.Lorentzian

open Polynomial McKeeSmyth.InterlacingData HGM.Core.RootLatticeADE

private lemma moment_pos_le (P Q : ℤ[X]) (m k : ℕ) (h0 : 0 < k) (hk : k ≤ m) :
    momentSeq P Q m k =
      P.coeff (m-k) - Q.coeff (m-k) -
        ∑ t ∈ Finset.Ico 1 k, Q.coeff (m-t) * momentSeq P Q m (k-t) := by
  cases k with
  | zero => omega
  | succ k => rw [momentSeq_succ_le _ _ _ _ hk, coeff_sub]

private lemma dilated_coeff_zero (P : ℤ[X]) (m ℓ k : ℕ)
    (hℓ : 0 < ℓ) (hk : k ≤ m * ℓ) (hnd : ¬ ℓ ∣ k) :
    (P.comp (X ^ ℓ)).coeff (m * ℓ - k) = 0 := by
  have h : ¬ ℓ ∣ m * ℓ - k := by
    intro hd
    exact hnd (by simpa [Nat.sub_sub_self hk] using Nat.dvd_sub (dvd_mul_left ℓ m) hd)
  rw [← expand_eq_comp_X_pow, coeff_expand hℓ, if_neg h]

private lemma dilated_coeff_mul (P : ℤ[X]) (m ℓ k : ℕ) (hℓ : 0 < ℓ) :
    (P.comp (X ^ ℓ)).coeff (m * ℓ - k * ℓ) = P.coeff (m - k) := by
  rw [← Nat.sub_mul, ← expand_eq_comp_X_pow, coeff_expand_mul hℓ]

private lemma dilated_zero (P Q : ℤ[X]) (m ℓ k : ℕ) (hℓ : 0 < ℓ)
    (hk : k ≤ m * ℓ) (hnd : ¬ ℓ ∣ k) :
    momentSeq (P.comp (X ^ ℓ)) (Q.comp (X ^ ℓ)) (m * ℓ) k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hpos : 0 < k := Nat.pos_of_ne_zero (fun he => hnd (by simp [he]))
    rw [moment_pos_le _ _ _ _ hpos hk,
      dilated_coeff_zero P _ _ _ hℓ hk hnd, dilated_coeff_zero Q _ _ _ hℓ hk hnd,
      sub_self, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
    by_cases htd : ℓ ∣ t
    · have hkt : ¬ ℓ ∣ k-t := by
        intro hd
        exact hnd (by simpa [Nat.sub_add_cancel ht2.le] using dvd_add hd htd)
      rw [ih _ (by omega) (by omega) hkt, mul_zero]
    · rw [dilated_coeff_zero _ _ _ _ hℓ (by omega) htd, zero_mul]

private lemma sum_multiples (f : ℕ → ℤ) (ℓ k : ℕ) (hℓ : 0 < ℓ)
    (h : ∀ t ∈ Finset.Ico 1 (k * ℓ), ¬ ℓ ∣ t → f t = 0) :
    ∑ t ∈ Finset.Ico 1 (k * ℓ), f t = ∑ t ∈ Finset.Ico 1 k, f (t * ℓ) := by
  let s := (Finset.Ico 1 k).image (fun t => t * ℓ)
  have hs : s ⊆ Finset.Ico 1 (k * ℓ) := by
    rintro _ hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp ht
    exact Finset.mem_Ico.mpr ⟨Nat.mul_pos h₁ hℓ, Nat.mul_lt_mul_of_pos_right h₂ hℓ⟩
  have hs' : ∀ t ∈ Finset.Ico 1 (k * ℓ), t ∉ s → f t = 0 := by
    intro t ht hn
    apply h t ht
    rintro ⟨j, rfl⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp ht
    apply hn
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Nat.mul_comm _ _⟩
    · by_contra! hh
      simp [show j = 0 by omega] at h₁
    · rw [mul_comm ℓ] at h₂
      exact (Nat.mul_lt_mul_right hℓ).mp h₂
  rw [← Finset.sum_subset hs hs']
  exact Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hℓ hab)

private lemma dilated_mul (P Q : ℤ[X]) (m ℓ k : ℕ) (hℓ : 0 < ℓ) (hk : k ≤ m) :
    momentSeq (P.comp (X ^ ℓ)) (Q.comp (X ^ ℓ)) (m * ℓ) (k * ℓ) =
      momentSeq P Q m k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · simp [h0, momentSeq]
    have hp : 0 < k := Nat.pos_of_ne_zero h0
    have hkm := Nat.mul_le_mul_right ℓ hk
    rw [moment_pos_le _ _ _ _ (Nat.mul_pos hp hℓ) hkm, moment_pos_le _ _ _ _ hp hk,
      dilated_coeff_mul _ _ _ _ hℓ, dilated_coeff_mul _ _ _ _ hℓ]
    congr 1
    rw [sum_multiples _ _ _ hℓ]
    · apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
      rw [dilated_coeff_mul _ _ _ _ hℓ, ← Nat.sub_mul, ih (k-t) (by omega) (by omega)]
    · intro t ht hd
      rw [dilated_coeff_zero _ _ _ _ hℓ ((Finset.mem_Ico.mp ht).2.le.trans hkm) hd,
        zero_mul]

private lemma mod_eq_of_abs_dvd (ℓ a b : ℕ) (h : ℓ ∣ Int.natAbs ((a : ℤ)-b)) :
    a % ℓ = b % ℓ := by
  rcases le_total a b with hab | hba
  · rw [show Int.natAbs ((a : ℤ)-b) = b-a by omega] at h
    exact (Nat.modEq_iff_dvd' hab).mpr h
  · rw [show Int.natAbs ((a : ℤ)-b) = a-b by omega] at h
    exact ((Nat.modEq_iff_dvd' hba).mpr h).symm

/-- Orbit indices of different residue classes are orthogonal. Within each
residue class the moment Gram is the original seed Gram. -/
theorem dilated_gram (P Q : ℤ[X]) (m ℓ : ℕ) (hℓ : 0 < ℓ)
    (i j : Fin m) (r s : Fin ℓ) :
    momentGram (P.comp (X ^ ℓ)) (Q.comp (X ^ ℓ)) (m * ℓ)
      (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) =
      if r = s then momentGram P Q m i j else 0 := by
  by_cases hrs : r = s
  · subst s
    rw [if_pos rfl]
    unfold momentGram
    have he : ((finProdFinEquiv (i,r)).val : ℤ) - (finProdFinEquiv (j,r)).val =
        ((i.val : ℤ) - j.val) * ℓ := by
      change ((r.val + ℓ * i.val : ℕ) : ℤ) - ((r.val + ℓ * j.val : ℕ) : ℤ) = _
      push_cast
      ring
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    exact dilated_mul _ _ _ _ _ hℓ (by omega)
  · rw [if_neg hrs]
    unfold momentGram
    apply dilated_zero _ _ _ _ _ hℓ (by omega)
    intro h
    have he := mod_eq_of_abs_dvd ℓ _ _ h
    change (r.val + ℓ * i.val) % ℓ = (s.val + ℓ * j.val) % ℓ at he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at he
    exact hrs (Fin.ext he)

/-- Integral coordinates in each residue class of the orbit exponents. -/
def residueBlocks (m ℓ : ℕ) : (Fin (m * ℓ) → ℤ) ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ) where
  toFun x r i := x (finProdFinEquiv (i, r))
  invFun x k := x (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  left_inv x := by ext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv x := by ext r i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sum_blocks (m ℓ : ℕ) (f : Fin (m * ℓ) → ℤ) :
    ∑ k, f k = ∑ r : Fin ℓ, ∑ i : Fin m, f (finProdFinEquiv (i, r)) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]

/-- Dilation gives an orthogonal sum of integral copies of the seed lattice. -/
theorem dilated_orbit_isometry (P Q : ℤ[X]) (m ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ e : (Fin (m * ℓ) → ℤ) ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ), ∀ x y,
      BZ (momentGram (P.comp (X ^ ℓ)) (Q.comp (X ^ ℓ)) (m * ℓ)) x y =
        ∑ r, BZ (momentGram P Q m) (e x r) (e y r) := by
  refine ⟨residueBlocks m ℓ, fun x y => ?_⟩
  simp only [BZ, Matrix.mulVec, dotProduct]
  rw [sum_blocks]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [sum_blocks, Finset.sum_comm]
  simp only [dilated_gram _ _ _ _ hℓ, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

end HGM.Lorentzian
