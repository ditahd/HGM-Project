import HGM.Lorentzian.Classification.Basic

/-! Degrees and leading coefficients of both core polynomials before endpoint surgery. -/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.Classification

open CyclotomicTable

private theorem geom_degree (k : ℕ) (hk : 1 ≤ k) :
    (geomSum k).Monic ∧ (geomSum k).natDegree = k - 1 := by
  rw [geomSum_eq_blockGeomSum]
  obtain ⟨hd, hm⟩ := blockGeomSum_natDegree_and_monic (ℓ := 1) (by omega) hk
  exact ⟨hm, by simpa using hd⟩

theorem GenericSeed.monic_natDegree (g : GenericSeed) (hg : g.Admissible) :
    g.rawPair.1.Monic ∧ g.rawPair.2.Monic ∧
      g.rawPair.1.natDegree = g.rank ∧ g.rawPair.2.natDegree = g.rank := by
  cases g with
  | A m j =>
    obtain ⟨hm, hj, h2j, _⟩ := hg
    obtain ⟨hp, hdp⟩ := geom_degree (m + 1) (by omega)
    obtain ⟨hr, hdr⟩ := geom_degree (m + 1 - j) (by omega)
    have hl : (X ^ j - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
    have hdl : (X ^ j - 1 : ℤ[X]).natDegree = j := natDegree_X_pow_sub_C
    dsimp only [GenericSeed.rawPair, GenericSeed.rank]
    exact ⟨hp, hl.mul hr, by omega, by rw [hl.natDegree_mul hr, hdl, hdr]; omega⟩
  | D m j =>
    obtain ⟨hm, hj, hjm, _⟩ := hg
    have hp : (X ^ m + 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (by omega)
    have hr : (X ^ (m - j) + 1 : ℤ[X]).Monic := monic_X_pow_add_C 1 (by omega)
    have hl : (X ^ j - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
    have hdl : (X ^ j - 1 : ℤ[X]).natDegree = j := natDegree_X_pow_sub_C
    have hdr : (X ^ (m - j) + 1 : ℤ[X]).natDegree = m - j := natDegree_X_pow_add_C
    dsimp only [GenericSeed.rawPair, GenericSeed.rank]
    exact ⟨hp, hl.mul hr, natDegree_X_pow_add_C, by rw [hl.natDegree_mul hr, hdl, hdr]; omega⟩

private theorem signed_monic_degree {m : ℕ} {P : ℤ[X]} (hp : P.Monic) (hd : P.natDegree = m) :
    let P' := C (if Even m then 1 else -1) * P.comp (-X)
    P'.Monic ∧ P'.natDegree = m := by
  have hs : (if Even m then (1 : ℤ) else -1) = (-1) ^ m := by
    rcases Nat.even_or_odd m with h | h
    · rw [if_pos h, h.neg_one_pow]
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]
  dsimp only
  rw [hs]
  constructor
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp),
      hp.leadingCoeff, leadingCoeff_neg, leadingCoeff_X, hd, one_mul, ← mul_pow]
    simp
  · rw [natDegree_C_mul (by simp), natDegree_comp, natDegree_neg, natDegree_X, mul_one, hd]

private theorem sporadicDegrees :
    allSporadicSeeds.all (fun s =>
      let checkOrders (os : List ℕ) : Bool :=
        let L := listProd (os.map cycList)
        (L.length == s.rank + 1) && (L.getD s.rank 0 == 1)
      let checkSign (b : Bool) := checkOrders (s.orders b).1 && checkOrders (s.orders b).2
      checkSign false && checkSign true) = true := by decide +kernel

private theorem list_coeff : ∀ (L : List ℤ) (k : ℕ), (polyOfList L).coeff k = L.getD k 0
  | [], _ => by simp [polyOfList]
  | _ :: _, 0 => by simp [polyOfList]
  | a :: as, k + 1 => by
    simp only [polyOfList, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, List.getD_cons_succ]
    exact list_coeff as k

private theorem list_monic_degree {L : List ℤ} {m : ℕ}
    (h : L.length = m + 1 ∧ L.getD m 0 = 1) :
    (polyOfList L).Monic ∧ (polyOfList L).natDegree = m := by
  have hc : (polyOfList L).coeff m = 1 := (list_coeff L m).trans h.2
  have hd : (polyOfList L).natDegree = m := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [list_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    · exact le_natDegree_of_ne_zero (by rw [hc]; norm_num)
  exact ⟨by rw [Monic, leadingCoeff, hd, hc], hd⟩

/-- The seed rank controls both polynomials for either choice of sign. -/
theorem seedPolyPair_monic_natDegree (s : GenericSeed ⊕ SporadicSeed) (b : Bool)
    (hs : match s with | .inl g => g.Admissible | .inr _ => True) :
    let r := Sum.elim GenericSeed.rank SporadicSeed.rank s
    (seedPolyPair s b).1.Monic ∧ (seedPolyPair s b).2.Monic ∧
      (seedPolyPair s b).1.natDegree = r ∧ (seedPolyPair s b).2.natDegree = r := by
  cases s with
  | inl g =>
    obtain ⟨hp, hq, hdp, hdq⟩ := g.monic_natDegree hs
    cases b
    · exact ⟨hp, hq, hdp, hdq⟩
    · obtain ⟨hp', hdp'⟩ := signed_monic_degree hp hdp
      obtain ⟨hq', hdq'⟩ := signed_monic_degree hq hdq
      dsimp only [seedPolyPair, preSignPair]
      set a : ℤ := if Even g.rank then 1 else -1
      split
      · exact ⟨hq', hp', hdq', hdp'⟩
      · exact ⟨hp', hq', hdp', hdq'⟩
  | inr sp =>
    have hmem : sp ∈ allSporadicSeeds := by cases sp <;> decide
    have hall := List.all_eq_true.mp sporadicDegrees sp hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    cases b
    · obtain ⟨hp, hdp⟩ := list_monic_degree hall.1.1
      obtain ⟨hq, hdq⟩ := list_monic_degree hall.1.2
      exact ⟨hp, hq, hdp, hdq⟩
    · obtain ⟨hp, hdp⟩ := list_monic_degree hall.2.1
      obtain ⟨hq, hdq⟩ := list_monic_degree hall.2.2
      exact ⟨hp, hq, hdp, hdq⟩

/-- The degree of the dilated core is independent of the endpoint surgery and its degree cutoff. -/
theorem FiniteCoreOrigin.dilatedPair_natDegree (o : FiniteCoreOrigin)
    (hs : match o.seed with | .inl g => g.Admissible | .inr _ => True) :
    o.dilatedPair.1.natDegree = o.coreRank ∧ o.dilatedPair.2.natDegree = o.coreRank := by
  obtain ⟨_, _, hp, hq⟩ := seedPolyPair_monic_natDegree o.seed o.negSign hs
  have hr : Sum.elim GenericSeed.rank SporadicSeed.rank o.seed * o.dilation = o.coreRank := by
    dsimp only [FiniteCoreOrigin.coreRank]
    cases o.seed with
    | inl g => cases g <;> rfl
    | inr sp => rfl
  simp only [FiniteCoreOrigin.dilatedPair, natDegree_comp, natDegree_X_pow, hp, hq, hr, and_self]

end HGM.Lorentzian.Classification
