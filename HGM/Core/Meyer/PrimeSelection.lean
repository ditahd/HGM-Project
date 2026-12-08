import HGM.Core.Meyer.Valuation
import Mathlib.Algebra.BigOperators.Field

/-!
# A finite product prescribing local valuation parities

The product of selected prime powers has the specified p-adic norm at each
selected prime and is a unit at every other prime.  This is arithmetic
preparation for prime selection; it does not assert a local-to-global result.
-/

noncomputable section

namespace HGM.Core.MeyerPrimeSelection

open scoped BigOperators

local instance primeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- Product with prescribed nonnegative exponents at a finite set of primes. -/
def primeProduct (s : Finset Nat.Primes) (e : Nat.Primes → ℕ) : ℕ :=
  ∏ p ∈ s, (p : ℕ) ^ e p

theorem primeProduct_pos (s : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    0 < primeProduct s e := by
  exact Finset.prod_pos fun p hp => pow_pos p.property.pos _

/-- At a selected prime, all other prime factors are units. -/
theorem norm_primeProduct (s : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (p : Nat.Primes) (hp : p ∈ s) :
    ‖(primeProduct s e : ℚ_[(p : ℕ)])‖ =
      ‖((p : ℕ) : ℚ_[(p : ℕ)])‖ ^ e p := by
  classical
  simp only [primeProduct, Nat.cast_prod, Nat.cast_pow, norm_prod, norm_pow]
  apply Finset.prod_eq_single p
  · intro q hq hqp
    have hcop : (p : ℕ).Coprime (q : ℕ) :=
      (Nat.coprime_primes p.property q.property).mpr (by
        intro heq
        exact hqp (Subtype.ext heq.symm))
    rw [Padic.norm_natCast_eq_one_iff.mpr hcop, one_pow]
  · intro hnot
    exact (hnot hp).elim

/-- Away from the selected primes, the entire product is a unit. -/
theorem norm_primeProduct_of_not_mem (s : Finset Nat.Primes)
    (e : Nat.Primes → ℕ) (p : Nat.Primes) (hp : p ∉ s) :
    ‖(primeProduct s e : ℚ_[(p : ℕ)])‖ = 1 := by
  classical
  simp only [primeProduct, Nat.cast_prod, Nat.cast_pow, norm_prod, norm_pow]
  apply Finset.prod_eq_one
  intro q hq
  have hcop : (p : ℕ).Coprime (q : ℕ) :=
    (Nat.coprime_primes p.property q.property).mpr (by
      intro heq
      apply hp
      exact (Subtype.ext heq : p = q) ▸ hq)
  rw [Padic.norm_natCast_eq_one_iff.mpr hcop, one_pow]

/-- Division by a matching prime product turns a square-rescaled local
coefficient into a unit. -/
theorem normalized_target_norm_one (s : Finset Nat.Primes)
    (e : Nat.Primes → ℕ) (p : Nat.Primes) (hp : p ∈ s)
    (a : ℚ_[(p : ℕ)]) (ha : a ≠ 0)
    (hparity : (a.valuation - (e p : ℤ)) % 2 = 0) :
    ‖(((p : ℕ) : ℚ_[(p : ℕ)]) ^ e p /
        (primeProduct s e : ℚ_[(p : ℕ)])) *
        HGM.Core.MeyerValuation.normalizedCoefficient a (e p)‖ = 1 := by
  have hunit :
      ‖HGM.Core.MeyerValuation.normalizedCoefficient a (e p)‖ = 1 := by
    exact PadicInt.isUnit_iff.mp
      (HGM.Core.MeyerValuation.isUnit_integralCoefficient a ha (e p) hparity)
  rw [norm_mul, norm_div, norm_pow, norm_primeProduct s e p hp, hunit]
  have hpne : (((p : ℕ) : ℚ_[(p : ℕ)])) ≠ 0 := by
    exact_mod_cast p.property.ne_zero
  rw [div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hpne)), one_mul]

end HGM.Core.MeyerPrimeSelection
