import HGM.Core.Meyer.CRTPadic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Prime approximation of finitely many integral p-adic unit targets

Finite CRT produces a residue class modulo a product of prime powers.
Unit target residues make that class coprime to the modulus. Dirichlet's
proved theorem then supplies an arbitrarily large prime in that class,
and the actual p-adic residue maps give the requested norm estimates.

This is finite-prime approximation of integral units. It is not a rational
local-to-global principle for quadratic forms.
-/

namespace HGM.Core.MeyerPrimeApproximation

open scoped BigOperators

/-- Finite unit residue classes modulo pairwise coprime natural moduli
contain primes above every specified bound. -/
theorem exists_prime_gt_unit_residues {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∈ s, m i ≠ 0)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ i, ZMod (m i)) (hrunit : ∀ i ∈ s, IsUnit (r i)) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∀ i ∈ s, (q : ZMod (m i)) = r i := by
  obtain ⟨n, _, hn⟩ := HGM.Core.MeyerCRT.exists_nat_ge_zmod_eq s m hm hcop r 0
  let M := ∏ i ∈ s, m i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr hm
  have hnM : n.Coprime M := Nat.coprime_prod_right_iff.mpr (by
    intro i hi
    apply (ZMod.isUnit_iff_coprime n (m i)).mp
    rw [hn i hi]
    exact hrunit i hi)
  obtain ⟨q, hqB, hqprime, hqn⟩ := Nat.forall_exists_prime_gt_and_modEq B hM hnM
  refine ⟨q, hqB, hqprime, ?_⟩
  intro i hi
  have hqi : q ≡ n [MOD m i] := hqn.of_dvd (Finset.dvd_prod_of_mem m hi)
  exact ((ZMod.natCast_eq_natCast_iff q n (m i)).mpr hqi).trans (hn i hi)

local instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩

/-- A family of integral unit targets at a finite set of intrinsic primes. -/
abbrev UnitTargets (s : Finset Nat.Primes) := ∀ p : Nat.Primes, p ∈ s → ℤ_[p]ˣ

/-- One prime can match arbitrary finite-power residues of integral unit
targets, and can be made greater than any specified natural bound. -/
theorem prime_unit_residue_approximation (s : Finset Nat.Primes)
    (x : UnitTargets s) (k : Nat.Primes → ℕ) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∀ p (h : p ∈ s),
      PadicInt.toZModPow (k p) (q : ℤ_[p]) =
        PadicInt.toZModPow (k p) (x p h : ℤ_[p]) := by
  classical
  let m : Nat.Primes → ℕ := fun p => (p : ℕ) ^ k p
  let r : ∀ p : Nat.Primes, ZMod (m p) := fun p =>
    if h : p ∈ s then PadicInt.toZModPow (k p) (x p h : ℤ_[p]) else 0
  have hm : ∀ p ∈ s, m p ≠ 0 := fun p _ => pow_ne_zero _ p.property.ne_zero
  have hcop : Set.Pairwise (s : Set Nat.Primes) (fun p q => Nat.Coprime (m p) (m q)) := by
    intro p hp q hq hpq
    exact Nat.coprime_pow_primes (k p) (k q) p.property q.property
      (fun h => hpq (Subtype.ext h))
  have hrunit : ∀ p ∈ s, IsUnit (r p) := by
    intro p hp
    dsimp only [r]
    rw [dif_pos hp]
    exact (x p hp).isUnit.map (PadicInt.toZModPow (k p))
  obtain ⟨q, hqB, hqprime, hres⟩ := exists_prime_gt_unit_residues s m hm hcop r hrunit B
  refine ⟨q, hqB, hqprime, ?_⟩
  intro p hp
  simpa only [map_natCast, r, dif_pos hp] using hres p hp

/-- Arbitrarily large primes approximate any finite family of integral
p-adic units to arbitrary positive error tolerances. -/
theorem prime_unit_approximation (s : Finset Nat.Primes)
    (x : UnitTargets s) (ε : ∀ p : Nat.Primes, p ∈ s → ℝ)
    (hε : ∀ p h, 0 < ε p h) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∀ p (h : p ∈ s),
      ‖(q : ℚ_[p]) - ((x p h : ℤ_[p]) : ℚ_[p])‖ < ε p h := by
  classical
  have hlevels : ∀ p (h : p ∈ s), ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε p h := by
    intro p hp
    exact PadicInt.exists_pow_neg_lt p (hε p hp)
  choose k hk using hlevels
  let K : Nat.Primes → ℕ := fun p => if h : p ∈ s then k p h else 0
  have hK : ∀ p (h : p ∈ s), (p : ℝ) ^ (-(K p : ℤ)) < ε p h := by
    intro p hp
    simpa only [K, dif_pos hp] using hk p hp
  obtain ⟨q, hqB, hqprime, hres⟩ := prime_unit_residue_approximation s x K B
  refine ⟨q, hqB, hqprime, ?_⟩
  intro p hp
  have hnorm := HGM.Core.MeyerCRT.norm_sub_natCast_le_of_residue_eq
    (x p hp : ℤ_[p]) q (K p) (hres p hp)
  have hnormQ : ‖(q : ℚ_[p]) - ((x p hp : ℤ_[p]) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(K p : ℤ)) := by
    simpa only [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] using hnorm
  exact hnormQ.trans_lt (hK p hp)

/-- The approximating prime can additionally be greater than every prime
in the prescribed finite set, so it introduces a fresh prime place. -/
theorem prime_unit_approximation_outside (s : Finset Nat.Primes)
    (x : UnitTargets s) (ε : ∀ p : Nat.Primes, p ∈ s → ℝ)
    (hε : ∀ p h, 0 < ε p h) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ (∀ p ∈ s, (p : ℕ) < q) ∧ ∀ p (h : p ∈ s),
      ‖(q : ℚ_[p]) - ((x p h : ℤ_[p]) : ℚ_[p])‖ < ε p h := by
  obtain ⟨q, hqB, hqprime, happrox⟩ := prime_unit_approximation s x ε hε
    (max B (s.sup fun p => (p : ℕ)))
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hqB, hqprime, ?_, happrox⟩
  intro p hp
  have hpsup : (p : ℕ) ≤ s.sup (fun r => (r : ℕ)) := Finset.le_sup hp
  exact lt_of_le_of_lt (hpsup.trans (le_max_right _ _)) hqB

end HGM.Core.MeyerPrimeApproximation
