import HGM.Core.Meyer.HilbertDefs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The Hilbert product formula on rational square-class generators

The explicit real, two-adic and odd-place tables on `-1`, `2` and odd
primes satisfy the product formula. The distinct odd-prime case is exactly
quadratic reciprocity; the diagonal case uses its supplementary law at
`-1`. Finite list products then give the formula on formal products of
square-class generators, without assuming any product formula or local
solubility assertion.

Comparison with the valuation/unit formulas and decomposition of a
nonzero integer into these generators are separate interfaces.
-/

noncomputable section
open scoped BigOperators

namespace HGM.Core.MeyerHilbert

/-- A Legendre symbol with its primality instance installed from the
odd-prime subtype. -/
def oddLegendre (p : OddPrime) (a : ℤ) : ℤ :=
  @legendreSym p.val ⟨p.property.1⟩ a

/-- The odd-prime support of a single square-class generator. -/
def Generator.primeSupport : Generator → Finset OddPrime
  | .minusOne => ∅
  | .two => ∅
  | .oddPrime p => {p}

/-- The real Hilbert-sign table on generators. -/
def pairReal : Generator → Generator → ℤ
  | .minusOne, .minusOne => -1
  | _, _ => 1

/-- The two-adic Hilbert-sign table on generators. -/
def pairTwo : Generator → Generator → ℤ
  | .minusOne, .minusOne => -1
  | .minusOne, .two => 1
  | .two, .minusOne => 1
  | .two, .two => 1
  | .minusOne, .oddPrime p => oddLegendre p (-1)
  | .oddPrime p, .minusOne => oddLegendre p (-1)
  | .two, .oddPrime p => oddLegendre p 2
  | .oddPrime p, .two => oddLegendre p 2
  | .oddPrime p, .oddPrime q => (-1) ^ (p.val / 2 * (q.val / 2))

/-- The Hilbert-sign table at an odd prime. Repeated occurrences of a
prime in the two arguments use the diagonal `(-1/p)` entry. -/
def pairOdd (r : OddPrime) : Generator → Generator → ℤ
  | .minusOne, .minusOne => 1
  | .minusOne, .two => 1
  | .two, .minusOne => 1
  | .two, .two => 1
  | .minusOne, .oddPrime p => if r = p then oddLegendre r (-1) else 1
  | .oddPrime p, .minusOne => if r = p then oddLegendre r (-1) else 1
  | .two, .oddPrime p => if r = p then oddLegendre r 2 else 1
  | .oddPrime p, .two => if r = p then oddLegendre r 2 else 1
  | .oddPrime p, .oddPrime q =>
      if p = q then (if r = p then oddLegendre r (-1) else 1)
      else if r = p then oddLegendre r q.val
      else if r = q then oddLegendre r p.val else 1

theorem pairReal_symm (g h : Generator) : pairReal g h = pairReal h g := by
  cases g <;> cases h <;> rfl

theorem pairTwo_symm (g h : Generator) : pairTwo g h = pairTwo h g := by
  cases g <;> cases h <;> simp [pairTwo, Nat.mul_comm]

theorem pairOdd_symm (r : OddPrime) (g h : Generator) :
    pairOdd r g h = pairOdd r h g := by
  rcases g with _ | _ | p <;> rcases h with _ | _ | q <;> try rfl
  by_cases hpq : p = q
  · subst q
    rfl
  · have hqp : q ≠ p := Ne.symm hpq
    by_cases hrp : r = p
    · subst r
      simp [pairOdd, hpq, hqp]
    · by_cases hrq : r = q
      · subst r
        simp [pairOdd, hpq, hqp]
      · simp [pairOdd, hpq, hqp, hrp, hrq]

theorem pairOdd_eq_one_of_not_mem (r : OddPrime) (g h : Generator)
    (hg : r ∉ g.primeSupport) (hh : r ∉ h.primeSupport) :
    pairOdd r g h = 1 := by
  cases g <;> cases h <;> simp_all [pairOdd, Generator.primeSupport]

theorem neg_one_pow_mul_self (k : ℕ) :
    (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

theorem oddLegendre_neg_one (p : OddPrime) :
    oddLegendre p (-1) = (-1 : ℤ) ^ (p.val / 2) := by
  letI : Fact p.val.Prime := ⟨p.property.1⟩
  change legendreSym p.val (-1) = _
  rw [legendreSym.at_neg_one p.property.2,
    ZMod.χ₄_eq_neg_one_pow
      ((Nat.Prime.mod_two_eq_one_iff_ne_two p.property.1).mpr p.property.2)]

theorem oddLegendre_neg_one_mul_self (p : OddPrime) :
    oddLegendre p (-1) * oddLegendre p (-1) = 1 := by
  rw [oddLegendre_neg_one]
  exact neg_one_pow_mul_self _

theorem oddLegendre_two_mul_self (p : OddPrime) :
    oddLegendre p 2 * oddLegendre p 2 = 1 := by
  letI : Fact p.val.Prime := ⟨p.property.1⟩
  change legendreSym p.val 2 * legendreSym p.val 2 = 1
  rw [← pow_two]
  apply legendreSym.sq_one
  have hpdvd : ¬p.val ∣ 2 := by
    intro hd
    exact p.property.2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
      p.property.1.ne_one)
  have hz : (2 : ZMod p.val) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff 2 p.val).not.mpr hpdvd
  simpa using hz

/-- The exact form of quadratic reciprocity needed for two distinct odd
square-class generators. -/
theorem oddLegendre_reciprocity (p q : OddPrime) (hpq : p ≠ q) :
    oddLegendre p q.val * oddLegendre q p.val =
      (-1 : ℤ) ^ (p.val / 2 * (q.val / 2)) := by
  letI : Fact p.val.Prime := ⟨p.property.1⟩
  letI : Fact q.val.Prime := ⟨q.property.1⟩
  have hpq' : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  simpa only [oddLegendre, mul_comm] using
    (legendreSym.quadratic_reciprocity p.property.2 q.property.2 hpq')

theorem prod_oddLegendre_indicator (S : Finset OddPrime) (p : OddPrime)
    (a : ℤ) (hp : p ∈ S) :
    (∏ r ∈ S, if r = p then oddLegendre r a else 1) = oddLegendre p a := by
  classical
  rw [Finset.prod_eq_single_of_mem p hp]
  · simp
  · intro r hr hrp
    simp [hrp]

theorem prod_pairOdd_distinct (S : Finset OddPrime) (p q : OddPrime)
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    (∏ r ∈ S, pairOdd r (.oddPrime p) (.oddPrime q)) =
      oddLegendre p q.val * oddLegendre q p.val := by
  classical
  have he (r : OddPrime) : pairOdd r (.oddPrime p) (.oddPrime q) =
      (if r = p then oddLegendre r q.val else 1) *
        (if r = q then oddLegendre r p.val else 1) := by
    by_cases hrp : r = p
    · simp [pairOdd, hpq, hrp]
    · by_cases hrq : r = q <;> simp [pairOdd, hpq, Ne.symm hpq, hrp, hrq]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, prod_oddLegendre_indicator S p q.val hp,
    prod_oddLegendre_indicator S q p.val hq]

/-- The Hilbert product formula for each pair of square-class generators.
The finite set may contain any additional odd primes. -/
theorem generator_product_formula (S : Finset OddPrime) (g h : Generator)
    (hg : g.primeSupport ⊆ S) (hh : h.primeSupport ⊆ S) :
    pairReal g h * pairTwo g h * ∏ r ∈ S, pairOdd r g h = 1 := by
  classical
  rcases g with _ | _ | p <;> rcases h with _ | _ | q
  · simp [pairReal, pairTwo, pairOdd]
  · simp [pairReal, pairTwo, pairOdd]
  · have hq : q ∈ S := hh (by simp [Generator.primeSupport])
    simp only [pairReal, pairTwo, pairOdd, one_mul]
    rw [prod_oddLegendre_indicator S q (-1) hq, oddLegendre_neg_one_mul_self]
  · simp [pairReal, pairTwo, pairOdd]
  · simp [pairReal, pairTwo, pairOdd]
  · have hq : q ∈ S := hh (by simp [Generator.primeSupport])
    simp only [pairReal, pairTwo, pairOdd, one_mul]
    rw [prod_oddLegendre_indicator S q 2 hq, oddLegendre_two_mul_self]
  · have hp : p ∈ S := hg (by simp [Generator.primeSupport])
    simp only [pairReal, pairTwo, pairOdd, one_mul]
    rw [prod_oddLegendre_indicator S p (-1) hp, oddLegendre_neg_one_mul_self]
  · have hp : p ∈ S := hg (by simp [Generator.primeSupport])
    simp only [pairReal, pairTwo, pairOdd, one_mul]
    rw [prod_oddLegendre_indicator S p 2 hp, oddLegendre_two_mul_self]
  · have hp : p ∈ S := hg (by simp [Generator.primeSupport])
    have hq : q ∈ S := hh (by simp [Generator.primeSupport])
    by_cases hpq : p = q
    · subst q
      simp only [pairReal, pairTwo, pairOdd, ite_true, one_mul]
      rw [prod_oddLegendre_indicator S p (-1) hp, oddLegendre_neg_one]
      have he : (-1 : ℤ) ^ (p.val / 2 * (p.val / 2)) =
          (-1 : ℤ) ^ (p.val / 2) := neg_one_pow_congr (by simp [Nat.even_mul])
      rw [he]
      exact neg_one_pow_mul_self _
    · simp only [pairReal, pairTwo, one_mul]
      rw [prod_pairOdd_distinct S p q hp hq hpq, oddLegendre_reciprocity p q hpq]
      exact neg_one_pow_mul_self _

/-- Bimultiplicative extension of a generator table to two finite lists.
List multiplicities are retained. -/
def listPair (f : Generator → Generator → ℤ) (L M : List Generator) : ℤ :=
  (L.map fun g => (M.map fun h => f g h).prod).prod

@[simp] theorem listPair_nil_left (f : Generator → Generator → ℤ)
    (M : List Generator) : listPair f [] M = 1 := by
  simp [listPair]

@[simp] theorem listPair_nil_right (f : Generator → Generator → ℤ)
    (L : List Generator) : listPair f L [] = 1 := by
  simp [listPair]

theorem listPair_append_left (f : Generator → Generator → ℤ)
    (L₁ L₂ M : List Generator) :
    listPair f (L₁ ++ L₂) M = listPair f L₁ M * listPair f L₂ M := by
  simp [listPair, List.prod_append]

theorem listPair_append_right (f : Generator → Generator → ℤ)
    (L M₁ M₂ : List Generator) :
    listPair f L (M₁ ++ M₂) = listPair f L M₁ * listPair f L M₂ := by
  simp [listPair, List.prod_append, List.prod_map_mul]

theorem listPair_mul (f g : Generator → Generator → ℤ) (L M : List Generator) :
    listPair (fun a b => f a b * g a b) L M = listPair f L M * listPair g L M := by
  simp [listPair, List.prod_map_mul]

theorem listPair_one (L M : List Generator) :
    listPair (fun _ _ => 1) L M = 1 := by
  simp [listPair]

theorem listPair_prod (S : Finset OddPrime)
    (f : OddPrime → Generator → Generator → ℤ) (L M : List Generator) :
    listPair (fun g h => ∏ r ∈ S, f r g h) L M =
      ∏ r ∈ S, listPair (f r) L M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [listPair_one]
  | @insert r S hr ih =>
    simp only [Finset.prod_insert hr, listPair_mul, ih]

theorem listPair_eq_one_of_pairs (f : Generator → Generator → ℤ)
    (L M : List Generator) (hf : ∀ g ∈ L, ∀ h ∈ M, f g h = 1) :
    listPair f L M = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  apply List.prod_eq_one
  intro y hy
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hy
  exact hf g hg h hh

/-- The explicit finite Hilbert product formula on two lists of rational
square-class generators, deduced from reciprocity rather than assumed. -/
theorem list_product_formula (S : Finset OddPrime) (L M : List Generator)
    (hL : ∀ g ∈ L, g.primeSupport ⊆ S)
    (hM : ∀ h ∈ M, h.primeSupport ⊆ S) :
    listPair pairReal L M * listPair pairTwo L M *
      ∏ r ∈ S, listPair (pairOdd r) L M = 1 := by
  rw [← listPair_prod S pairOdd L M, ← listPair_mul, ← listPair_mul]
  apply listPair_eq_one_of_pairs
  intro g hg h hh
  exact generator_product_formula S g h (hL g hg) (hM h hh)

end HGM.Core.MeyerHilbert
