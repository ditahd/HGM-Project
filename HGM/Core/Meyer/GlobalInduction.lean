import HGM.Core.Meyer.GlobalBasic

/-!
# The four- and five-variable common-value argument

The two arithmetic inputs below are propositions with explicit hypotheses:
the ternary rational local-to-global theorem and ternary completion at one
odd prime. They are not axioms. The theorems in this file prove the remaining
assembly from those inputs and actual locally represented values.
-/

namespace HGM.Core.Meyer

open scoped BigOperators

/-- Actual isotropy at the real place and at every finite prime. -/
def EverywhereIsotropic {ι : Type} [Fintype ι] (a : ι → ℚ) : Prop :=
  Isotropic (fun i => (a i : ℝ)) ∧
    ∀ (p : ℕ) [Fact p.Prime], Isotropic (fun i => (a i : ℚ_[p]))

/-- The rational local-to-global statement in one specified dimension.
This definition supplies no proof of that statement. -/
def RationalLocalGlobal (n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℚ), Fintype.card ι = n →
    (∀ i, a i ≠ 0) → EverywhereIsotropic a → Isotropic a

/-- The actual ternary all-but-one local conclusion supplied by Hilbert
reciprocity. Only an odd exceptional prime is needed by the induction. -/
def TernaryPrimeCompletion : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℚ), Fintype.card ι = 3 →
    (∀ i, a i ≠ 0) → ∀ (q : ℕ), q.Prime → q ≠ 2 →
    Isotropic (fun i => (a i : ℝ)) →
    (∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      Isotropic (fun i => (a i : ℚ_[p]))) → EverywhereIsotropic a

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Global binary representation from the two genuine ternary inputs.
No rational represented value is included in the hypotheses. -/
theorem represents_binary_of_local_except
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (a : ι → ℚ) (hcard : Fintype.card ι = 2) (ha : ∀ i, a i ≠ 0)
    (t : ℚ) (ht : t ≠ 0) (q : ℕ) (hq : q.Prime) (hodd : q ≠ 2)
    (hreal : Represents (fun i => (a i : ℝ)) (t : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      Represents (fun i => (a i : ℚ_[p])) (t : ℚ_[p])) : Represents a t := by
  apply represents_of_isotropic_augmented a t ha
  apply hthree (augmented a t)
  · simp only [Fintype.card_sum, Fintype.card_unit, hcard]
  · exact augmented_ne_zero a t ha ht
  · refine hcompletion (augmented a t) ?_ ?_ q hq hodd ?_ ?_
    · simp only [Fintype.card_sum, Fintype.card_unit, hcard]
    · exact augmented_ne_zero a t ha ht
    · change Isotropic (fun i => (Rat.castHom ℝ) (augmented a t i))
      rw [augmented_map (Rat.castHom ℝ) a t]
      exact isotropic_augmented_of_represents _ _ hreal
    · intro p hp hpq
      change Isotropic (fun i => (Rat.castHom ℚ_[p]) (augmented a t i))
      rw [augmented_map (Rat.castHom ℚ_[p]) a t]
      exact isotropic_augmented_of_represents _ _ (hlocal p hpq)

/-- Two binary forms with the selected local common value have an actual
nonzero rational common value. Their difference is therefore isotropic. -/
theorem isotropic_binary_difference_of_local_common_except
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (a : ι → ℚ) (b : κ → ℚ)
    (hcarda : Fintype.card ι = 2) (hcardb : Fintype.card κ = 2)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (t : ℚ) (ht : t ≠ 0) (q : ℕ) (hq : q.Prime) (hodd : q ≠ 2)
    (hreal : Represents (fun i => (a i : ℝ)) (t : ℝ) ∧
      Represents (fun j => (b j : ℝ)) (t : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      Represents (fun i => (a i : ℚ_[p])) (t : ℚ_[p]) ∧
      Represents (fun j => (b j : ℚ_[p])) (t : ℚ_[p])) :
    Isotropic (difference a b) := by
  apply isotropic_difference_of_common a b t ht
  · exact represents_binary_of_local_except hthree hcompletion a hcarda ha t ht q hq hodd
      hreal.1 (fun p _ hpq => (hlocal p hpq).1)
  · exact represents_binary_of_local_except hthree hcompletion b hcardb hb t ht q hq hodd
      hreal.2 (fun p _ hpq => (hlocal p hpq).2)

/-- The ternary side at the exceptional prime is a unit ternary form.
It is already isotropic there and hence represents the selected value.
The established four-variable theorem then handles its augmentation. -/
theorem represents_ternary_of_local_except
    (hfour : RationalLocalGlobal 4)
    (b : κ → ℚ) (hcard : Fintype.card κ = 3) (hb : ∀ j, b j ≠ 0)
    (t : ℚ) (ht : t ≠ 0) (q : ℕ) (hq : q.Prime) (hodd : q ≠ 2)
    (hunit : letI : Fact q.Prime := ⟨hq⟩; ∀ j, ‖(b j : ℚ_[q])‖ = 1)
    (hreal : Represents (fun j => (b j : ℝ)) (t : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      Represents (fun j => (b j : ℚ_[p])) (t : ℚ_[p])) : Represents b t := by
  apply represents_of_isotropic_augmented b t hb
  apply hfour (augmented b t)
  · simp only [Fintype.card_sum, Fintype.card_unit, hcard]
  · exact augmented_ne_zero b t hb ht
  · constructor
    · change Isotropic (fun i => (Rat.castHom ℝ) (augmented b t i))
      rw [augmented_map (Rat.castHom ℝ) b t]
      exact isotropic_augmented_of_represents _ _ hreal
    · intro p hp
      change Isotropic (fun i => (Rat.castHom ℚ_[p]) (augmented b t i))
      rw [augmented_map (Rat.castHom ℚ_[p]) b t]
      apply isotropic_augmented_of_represents
      by_cases hpq : p = q
      · subst p
        apply represents_of_isotropic _
          (fun j => (Rat.cast_ne_zero (α := ℚ_[q])).mpr (hb j))
        exact isotropic_padic_of_norm_eq_one hodd _ (by omega) hunit
      · exact hlocal p hpq

/-- The exact five-variable assembly: one binary and one ternary subform.
All local-to-global assumptions remain visible as named arguments. -/
theorem isotropic_binary_ternary_difference_of_local_common_except
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (hfour : RationalLocalGlobal 4)
    (a : ι → ℚ) (b : κ → ℚ)
    (hcarda : Fintype.card ι = 2) (hcardb : Fintype.card κ = 3)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (t : ℚ) (ht : t ≠ 0) (q : ℕ) (hq : q.Prime) (hodd : q ≠ 2)
    (hunit : letI : Fact q.Prime := ⟨hq⟩; ∀ j, ‖(b j : ℚ_[q])‖ = 1)
    (hreal : Represents (fun i => (a i : ℝ)) (t : ℝ) ∧
      Represents (fun j => (b j : ℝ)) (t : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      Represents (fun i => (a i : ℚ_[p])) (t : ℚ_[p]) ∧
      Represents (fun j => (b j : ℚ_[p])) (t : ℚ_[p])) :
    Isotropic (difference a b) := by
  apply isotropic_difference_of_common a b t ht
  · exact represents_binary_of_local_except hthree hcompletion a hcarda ha t ht q hq hodd
      hreal.1 (fun p _ hpq => (hlocal p hpq).1)
  · exact represents_ternary_of_local_except hfour b hcardb hb t ht q hq hodd hunit
      hreal.2 (fun p _ hpq => (hlocal p hpq).2)

/-- Derive local common representation from a finite squareclass
prescription and the unit conditions outside that finite set. -/
theorem local_common_of_prime_squareclasses
    (a : ι → ℚ) (b : κ → ℚ)
    (hcarda : 2 ≤ Fintype.card ι) (hcardb : 2 ≤ Fintype.card κ)
    (s : Finset ℕ) (htwo : 2 ∈ s) (t : ℚ) (q : ℕ)
    (hbad : ∀ (p : ℕ) [Fact p.Prime], p ∈ s →
      ∃ v r : ℚ_[p], Represents (fun i => (a i : ℚ_[p])) v ∧
        Represents (fun j => (b j : ℚ_[p])) v ∧ (t : ℚ_[p]) = v * r ^ 2)
    (hunit : ∀ (p : ℕ) [Fact p.Prime], p ∉ s →
      (∀ i, ‖(a i : ℚ_[p])‖ = 1) ∧ (∀ j, ‖(b j : ℚ_[p])‖ = 1))
    (htunit : ∀ (p : ℕ) [Fact p.Prime], p ∉ s → p ≠ q → ‖(t : ℚ_[p])‖ = 1) :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      Represents (fun i => (a i : ℚ_[p])) (t : ℚ_[p]) ∧
      Represents (fun j => (b j : ℚ_[p])) (t : ℚ_[p]) := by
  intro p hp hpq
  by_cases hps : p ∈ s
  · obtain ⟨v, r, ha, hb, ht⟩ := hbad p hps
    rw [ht]
    exact ⟨represents_mul_sq _ v r ha, represents_mul_sq _ v r hb⟩
  · have hodd : p ≠ 2 := by intro h; exact hps (h ▸ htwo)
    exact ⟨represents_padic_of_norm_eq_one hodd _ hcarda (hunit p hps).1 _ (htunit p hps hpq),
      represents_padic_of_norm_eq_one hodd _ hcardb (hunit p hps).2 _ (htunit p hps hpq)⟩

end HGM.Core.Meyer
