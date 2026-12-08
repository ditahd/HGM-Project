import HGM.Core.Meyer.CRTBase
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Simultaneous integer approximation at finitely many finite primes

Actual finite CRT matches the residues of integral p-adic targets.  The
kernel of `toZModPow` gives the quantitative p-adic error.  The integer
can be chosen positive and greater than any prescribed integer bound.
No real target or rational local-to-global principle is asserted here.
-/

namespace HGM.Core.MeyerCRT

/-- Integral targets at a finite set of primes, with the primality
instances supplied by the specified membership proofs. -/
abbrev IntegralTargets (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p) :=
  ∀ p (h : p ∈ s), @PadicInt p ⟨hprime p h⟩

/-- Agreement modulo `p^k` controls the actual p-adic norm of the error. -/
theorem norm_sub_natCast_le_of_residue_eq {p : ℕ} [Fact p.Prime]
    (x : ℤ_[p]) (n k : ℕ)
    (h : PadicInt.toZModPow k (n : ℤ_[p]) = PadicInt.toZModPow k x) :
    ‖(n : ℤ_[p]) - x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, h, sub_self]

/-- Prescribed finite p-power residues of integral p-adic targets can
be matched by one arbitrarily large natural number. -/
theorem exists_nat_ge_toZModPow_eq
    (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (x : IntegralTargets s hprime) (k : ℕ → ℕ) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ∀ p (h : p ∈ s),
      letI : Fact p.Prime := ⟨hprime p h⟩;
      PadicInt.toZModPow (k p) (n : ℤ_[p]) =
        PadicInt.toZModPow (k p) (x p h) := by
  classical
  let r : ∀ p : ℕ, ZMod (p ^ k p) := fun p =>
    if h : p ∈ s then
      @PadicInt.toZModPow p ⟨hprime p h⟩ (k p) (x p h)
    else 0
  obtain ⟨n, hn, hr⟩ := exists_nat_ge_prime_power_residues s hprime k r B
  refine ⟨n, hn, ?_⟩
  intro p h
  letI : Fact p.Prime := ⟨hprime p h⟩
  simpa only [map_natCast, r, dif_pos h] using hr p h

/-- The finite CRT congruences give a quantitative approximation bound
inside each actual p-adic field. -/
theorem exists_nat_ge_padic_norm_le_pow
    (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (x : IntegralTargets s hprime) (k : ℕ → ℕ) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ∀ p (h : p ∈ s),
      letI : Fact p.Prime := ⟨hprime p h⟩;
      ‖(n : ℚ_[p]) - (x p h : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k p : ℤ)) := by
  obtain ⟨n, hn, hr⟩ := exists_nat_ge_toZModPow_eq s hprime x k B
  refine ⟨n, hn, ?_⟩
  intro p h
  letI : Fact p.Prime := ⟨hprime p h⟩
  have he := norm_sub_natCast_le_of_residue_eq (x p h) n (k p) (hr p h)
  simpa only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] using he

/-- Simultaneous integer approximation of arbitrary integral p-adic
targets at finitely many primes.  The witness is positive and can be
made greater than an arbitrary prescribed integer. -/
theorem simultaneous_integral_approximation
    (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (x : IntegralTargets s hprime) (ε : ℕ → ℝ)
    (hε : ∀ p ∈ s, 0 < ε p) (B : ℤ) :
    ∃ n : ℤ, 0 < n ∧ B < n ∧ ∀ p (h : p ∈ s),
      letI : Fact p.Prime := ⟨hprime p h⟩;
      ‖(n : ℚ_[p]) - (x p h : ℚ_[p])‖ < ε p := by
  classical
  have hlevels : ∀ p (h : p ∈ s),
      ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε p := by
    intro p h
    letI : Fact p.Prime := ⟨hprime p h⟩
    exact PadicInt.exists_pow_neg_lt p (hε p h)
  choose k hk using hlevels
  let K : ℕ → ℕ := fun p => if h : p ∈ s then k p h else 0
  have hK : ∀ p ∈ s, (p : ℝ) ^ (-(K p : ℤ)) < ε p := by
    intro p h
    simpa only [K, dif_pos h] using hk p h
  obtain ⟨n, hn, hd⟩ := exists_nat_ge_padic_norm_le_pow s hprime x K (B.toNat + 1)
  have hnpos : 0 < n := by omega
  refine ⟨(n : ℤ), by exact_mod_cast hnpos, ?_, ?_⟩
  · have hB : B ≤ (B.toNat : ℤ) := by omega
    have hn' : (B.toNat : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  · intro p h
    letI : Fact p.Prime := ⟨hprime p h⟩
    have he := (hd p h).trans_lt (hK p h)
    simpa only [Int.cast_natCast] using he

end HGM.Core.MeyerCRT
