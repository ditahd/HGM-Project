import HGM.Monoid.Systems.Iterates
import HGM.Monoid.Products.CoupledPeriod

/-!
# The observations on the finite phases of a reversible linear system

These identities and sign equivalences hold for every rank-one realization,
without choosing a sequence model or a canonical polynomial presentation.
-/

namespace HGM.Reversible

open HGM.ConeSystems

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (S : System V)

/-- An antiperiod of the linear shift acts as minus the identity. -/
theorem antiperiod_apply {n : ℕ}
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (a : V) :
    (S.X ^ n) a = -a := by
  have h := congrArg (fun f : Module.End ℝ V => f a) ha
  rw [← HGM.Coupled.equiv_pow_toLinearMap] at h
  exact h

/-- Every bilateral observation inherits the shift's antiperiod. -/
theorem antiperiod_observation {n : ℕ}
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (a : V) (k : ℤ) :
    S.observation a (k + (n : ℤ)) = -S.observation a k := by
  simp only [RankOneSystem.observation_apply, zpow_add, zpow_natCast,
    LinearEquiv.mul_apply, antiperiod_apply S ha, map_neg]

/-- The previous observation shifts its index down by one. -/
theorem phase_h_term (a : V) (k : ℤ) :
    S.h ((S.X ^ k) a) = S.observation a (k - 1) := by
  rw [RankOneSystem.h_apply, RankOneSystem.observation_apply,
    show k - 1 = -1 + k by omega, zpow_add, LinearEquiv.mul_apply,
    zpow_neg_one]
  rfl

/-- Reversal, expressed within a single antiperiod. -/
theorem phase_cE_term {n : ℕ}
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (a : V) (k : ℤ) :
    S.c ((S.X ^ k) (S.E a)) = S.observation a ((n : ℤ) - 1 - k) := by
  change S.observation (S.E a) k = _
  rw [S.observation_E]
  have h := antiperiod_observation S ha a (-1 - k)
  rw [show -1 - k + (n : ℤ) = (n : ℤ) - 1 - k by omega] at h
  exact h.symm

/-- The previous observation after reversal, within a single antiperiod. -/
theorem phase_hE_term {n : ℕ}
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (a : V) (k : ℤ) :
    S.h ((S.X ^ k) (S.E a)) = S.observation a ((n : ℤ) - k) := by
  rw [phase_h_term]
  change S.c ((S.X ^ (k - 1)) (S.E a)) = _
  rw [phase_cE_term S ha]
  exact congrArg (fun j : ℤ => S.observation a j) (by omega)

/-- The four formulas of the finite-phase sign lemma. -/
theorem finite_phase_terms {n : ℕ}
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (a : V) (k : ℤ) :
    S.c ((S.X ^ k) a) = S.observation a k ∧
    S.h ((S.X ^ k) a) = S.observation a (k - 1) ∧
    S.c ((S.X ^ k) (S.E a)) = S.observation a ((n : ℤ) - 1 - k) ∧
    S.h ((S.X ^ k) (S.E a)) = S.observation a ((n : ℤ) - k) :=
  ⟨rfl, phase_h_term S a k, phase_cE_term S ha a k,
    phase_hE_term S ha a k⟩

/-- The signs on all proper phases are exactly one antiperiod of terms. -/
theorem finite_phase_signs_iff {n : ℕ} (hn : 0 < n)
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (a : V) :
    (0 ≤ S.c a ∧ ∀ k : ℤ, 0 < k → k < (n : ℤ) →
      0 ≤ S.c ((S.X ^ k) a) ∧ 0 ≤ S.h ((S.X ^ k) a) ∧
      0 ≤ S.c ((S.X ^ k) (S.E a)) ∧ 0 ≤ S.h ((S.X ^ k) (S.E a))) ↔
      ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 ≤ S.observation a j := by
  constructor
  · rintro ⟨h0, hphase⟩ j hj hjn
    by_cases hz : j = 0
    · simpa [hz] using h0
    · exact (hphase j (by omega) hjn).1
  · intro hs
    refine ⟨?_, ?_⟩
    · simpa using hs 0 (by omega) (by exact_mod_cast hn)
    · intro k hk hkn
      refine ⟨hs k (by omega) hkn, ?_, ?_, ?_⟩
      · rw [phase_h_term]
        exact hs _ (by omega) (by omega)
      · rw [phase_cE_term S ha]
        exact hs _ (by omega) (by omega)
      · rw [phase_hE_term S ha]
        exact hs _ (by omega) (by omega)

/-- Natural linear-map powers and bilateral observations agree. -/
theorem observation_nat_power (a : V) (j : ℕ) :
    S.observation a (j : ℤ) = S.c ((S.X.toLinearMap ^ j) a) := by
  rw [RankOneSystem.observation_apply, zpow_natCast,
    ← HGM.Coupled.equiv_pow_toLinearMap]
  rfl

private theorem observation_nonneg_of_nat {n : ℕ} {a : V}
    (hs : ∀ j : ℕ, j < n → 0 ≤ S.observation a (j : ℤ))
    (j : ℤ) (hj : 0 ≤ j) (hjn : j < (n : ℤ)) :
    0 ≤ S.observation a j := by
  simpa only [Int.toNat_of_nonneg hj] using hs j.toNat (by omega)

/-- The generated-state observations in the orbit criterion can be checked
on the finite list of indices `0,...,n-1`, together with `φ`. -/
theorem phased_generated_signs_iff_observations {n : ℕ} (hn : 0 < n)
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) :
    PhasedSigns S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ n ↔
    ∀ a, PhasedGenerated S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e n a →
      (∀ j : ℕ, j < n → 0 ≤ S.observation a (j : ℤ)) ∧ 0 ≤ S.φ a := by
  constructor
  · intro hs a ha'
    refine ⟨?_, hs.phi_C a ha'⟩
    intro j hj
    by_cases hz : j = 0
    · subst j
      simpa using hs.c_C a ha'
    · rw [observation_nat_power]
      exact (hs.c_phase j (by omega) hj a ha').1
  · intro hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha'
      simpa using (hs a ha').1 0 hn
    · intro a ha'
      exact (hs a ha').2
    · intro k hk hkn a ha'
      have hs' := observation_nonneg_of_nat S (hs a ha').1
      constructor
      · exact (observation_nat_power S a k) ▸ ((hs a ha').1 k hkn)
      · rw [← HGM.Coupled.equiv_pow_toLinearMap]
        change 0 ≤ S.c ((S.X ^ k) (S.E a))
        rw [← zpow_natCast, phase_cE_term S ha]
        exact hs' _ (by omega) (by omega)
    · intro k hk hkn a ha'
      have hs' := observation_nonneg_of_nat S (hs a ha').1
      constructor
      · rw [← HGM.Coupled.equiv_pow_toLinearMap]
        change 0 ≤ S.h ((S.X ^ k) a)
        rw [← zpow_natCast, phase_h_term]
        exact hs' _ (by omega) (by omega)
      · rw [← HGM.Coupled.equiv_pow_toLinearMap]
        change 0 ≤ S.h ((S.X ^ k) (S.E a))
        rw [← zpow_natCast, phase_hE_term S ha]
        exact hs' _ (by omega) (by omega)

/-- For an arbitrary proposed cone, the table's observation sign conditions
are equivalent to the finite list of terms and the correction functional. -/
theorem finite_cone_signs_iff {n : ℕ} (hn : 0 < n)
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) (C : Set V) :
    ((∀ a ∈ C, 0 ≤ S.c a ∧ 0 ≤ S.φ a) ∧
      ∀ k : ℕ, 0 < k → k < n →
        ∀ y ∈ evenPhase S.X.toLinearMap S.E.toLinearMap C k,
          0 ≤ S.c y ∧ 0 ≤ S.h y) ↔
      ∀ a ∈ C, (∀ j : ℕ, j < n → 0 ≤ S.observation a (j : ℤ)) ∧
        0 ≤ S.φ a := by
  constructor
  · rintro ⟨hC, hY⟩ a ha'
    refine ⟨?_, (hC a ha').2⟩
    intro j hj
    by_cases hz : j = 0
    · subst j
      simpa using (hC a ha').1
    · rw [observation_nat_power]
      exact (hY j (by omega) hj _ (Or.inl ⟨a, ha', rfl⟩)).1
  · intro hs
    constructor
    · intro a ha'
      exact ⟨by simpa using (hs a ha').1 0 hn, (hs a ha').2⟩
    · intro k hk hkn y hy
      rcases hy with ⟨a, ha', rfl⟩ | ⟨a, ha', rfl⟩
      · have hs' := observation_nonneg_of_nat S (hs a ha').1
        constructor
        · exact (observation_nat_power S a k) ▸ ((hs a ha').1 k hkn)
        · rw [← HGM.Coupled.equiv_pow_toLinearMap]
          change 0 ≤ S.h ((S.X ^ k) a)
          rw [← zpow_natCast, phase_h_term]
          exact hs' _ (by omega) (by omega)
      · have hs' := observation_nonneg_of_nat S (hs a ha').1
        constructor
        · rw [← HGM.Coupled.equiv_pow_toLinearMap]
          change 0 ≤ S.c ((S.X ^ k) (S.E a))
          rw [← zpow_natCast, phase_cE_term S ha]
          exact hs' _ (by omega) (by omega)
        · rw [← HGM.Coupled.equiv_pow_toLinearMap]
          change 0 ≤ S.h ((S.X ^ k) (S.E a))
          rw [← zpow_natCast, phase_hE_term S ha]
          exact hs' _ (by omega) (by omega)

section Tables

variable [TopologicalSpace V] {S : System V} {n : ℕ}

/-- Every point of the table has nonnegative terms throughout the first
antiperiod, as well as nonnegative correction functional. -/
theorem SymplecticPhasedTable.finite_observation_signs
    (L : SymplecticPhasedTable S n) {a : V} (ha : a ∈ L.C) :
    (∀ j : ℕ, j < n → 0 ≤ S.observation a (j : ℤ)) ∧ 0 ≤ S.φ a := by
  refine ⟨?_, L.phi_C a ha⟩
  intro j hj
  by_cases hz : j = 0
  · subst j
    simpa using L.c_C a ha
  · rw [observation_nat_power]
    exact L.c_Y j (by omega) hj _ (Or.inl ⟨a, ha, rfl⟩)

/-- The standing exclusion of the eigenvalue `-1` rules out antiperiod one. -/
theorem SymplecticPhasedTable.antiperiod_ge_two
    (L : SymplecticPhasedTable S n) (hS : Standing S) : 2 ≤ n := by
  by_contra hn
  have h1 : n = 1 := by have := L.antiperiod_pos; omega
  have hx : S.X S.e = -S.e := by
    simpa [h1] using antiperiod_apply S L.antiperiod S.e
  have he : S.e = 0 := hS.shift_add_bijective.1 (by simp [hx])
  exact S.e_ne_zero he

/-- A finite-order positive system has trace parameter at least one. -/
theorem SymplecticPhasedTable.trace_ge_one
    (L : SymplecticPhasedTable S n) (hS : Standing S) : 1 ≤ S.delta := by
  have hn := L.antiperiod_ge_two hS
  have hx := L.c_Y 1 (by omega) (by omega) _ (Or.inl ⟨S.e, L.seed, rfl⟩)
  have hx' : 0 ≤ S.c (S.X S.e) := by simpa using hx
  rw [S.c_X_e] at hx'
  linarith

/-- The distinguished sequence has value minus one at the antiperiod. -/
theorem SymplecticPhasedTable.response_antiperiod
    (L : SymplecticPhasedTable S n) : S.observation S.e (n : ℤ) = -1 := by
  rw [RankOneSystem.observation_apply, zpow_natCast,
    antiperiod_apply S L.antiperiod, map_neg, S.c_e]

/-- The trace consequence stated directly for finite-order positivity. -/
theorem PhasedPositive.trace_ge_one (h : PhasedPositive S) (hS : Standing S) :
    1 ≤ S.delta := by
  rcases h.2 with ⟨m, ⟨L⟩⟩
  exact L.trace_ge_one hS

/-- Finite-order positivity supplies its least antiperiod and the negative response
at that index. -/
theorem PhasedPositive.exists_least_antiperiod (h : PhasedPositive S)
    (hS : Standing S) :
    ∃ m : ℕ, 2 ≤ m ∧ S.X.toLinearMap ^ m = -LinearMap.id ∧
      (∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → m ≤ k) ∧
      S.observation S.e (m : ℤ) = -1 := by
  rcases h.2 with ⟨m, ⟨L⟩⟩
  exact ⟨m, L.antiperiod_ge_two hS, L.antiperiod,
    L.least_antiperiod, L.response_antiperiod⟩

end Tables

end HGM.Reversible
