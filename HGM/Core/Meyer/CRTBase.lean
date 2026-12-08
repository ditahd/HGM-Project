import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Finite Chinese remainder solutions above an arbitrary bound

Mathlib's explicit natural Chinese remainder construction gives a solution.
Adding the requested bound times the product of the nonzero moduli makes
the solution sufficiently large without changing any residue.
-/

namespace HGM.Core.MeyerCRT

open scoped BigOperators

/-- A finite system of pairwise coprime nonzero natural moduli has natural
solutions above every specified bound, for arbitrary residue classes. -/
theorem exists_nat_ge_zmod_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, m i ≠ 0)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ i, ZMod (m i)) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ∀ i ∈ s, (n : ZMod (m i)) = r i := by
  let c := Nat.chineseRemainderOfFinset (fun i => (r i).val) m s hm hcop
  let M := ∏ i ∈ s, m i
  have hM : 0 < M := Finset.prod_pos fun i hi => Nat.pos_of_ne_zero (hm i hi)
  refine ⟨(c : ℕ) + B * M, ?_, ?_⟩
  · calc
      B = B * 1 := by simp
      _ ≤ B * M := Nat.mul_le_mul_left B hM
      _ ≤ (c : ℕ) + B * M := Nat.le_add_left _ _
  · intro i hi
    have hzero : (M : ZMod (m i)) = 0 :=
      (ZMod.natCast_eq_zero_iff M (m i)).mpr (Finset.dvd_prod_of_mem m hi)
    rw [Nat.cast_add, Nat.cast_mul, hzero, mul_zero, add_zero]
    letI : NeZero (m i) := ⟨hm i hi⟩
    exact ((ZMod.natCast_eq_natCast_iff (c : ℕ) (r i).val (m i)).mpr
      (c.property i hi)).trans (ZMod.natCast_zmod_val (r i))

/-- Simultaneous residues modulo powers of finitely many distinct primes
have natural representatives above any prescribed bound. -/
theorem exists_nat_ge_prime_power_residues (s : Finset ℕ)
    (hprime : ∀ p ∈ s, Nat.Prime p) (k : ℕ → ℕ)
    (r : ∀ p, ZMod (p ^ k p)) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ ∀ p ∈ s, (n : ZMod (p ^ k p)) = r p := by
  apply exists_nat_ge_zmod_eq s (fun p => p ^ k p) _ _ r B
  · intro p hp
    exact pow_ne_zero _ (hprime p hp).ne_zero
  · intro p hp q hq hpq
    exact Nat.coprime_pow_primes (k p) (k q) (hprime p hp) (hprime q hq) hpq

end HGM.Core.MeyerCRT
