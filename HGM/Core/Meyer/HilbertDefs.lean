import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Int.ModEq

/-!
# Explicit rational Hilbert-sign formulas

The sign convention is `+1` for a nonzero solution of
`z² = a*x² + b*y²`. These definitions are arithmetic formulas, not a
solubility oracle. Separate local theorems identify their value with actual
ternary isotropy. The real, two-adic and odd-prime formulas are normalized
to square classes; their finite product is treated in companion modules.
-/

namespace HGM.Core.MeyerHilbert

/-- The parity of `(u-1)/2` for an odd integer, expressed by its residue. -/
def epsilon (u : ℤ) : ℕ := if u % 4 = 3 then 1 else 0

/-- The parity of `(u²-1)/8` for an odd integer, expressed by its residue. -/
def omega (u : ℤ) : ℕ := if u % 8 = 3 ∨ u % 8 = 5 then 1 else 0

/-- Explicit two-adic sign on coefficients `2^α*u` and `2^β*v`, with
odd unit representatives `u,v`. Only parity of the exponents matters. -/
def twoAdicSign (α β : ℕ) (u v : ℤ) : ℤ :=
  (-1) ^ (epsilon u * epsilon v + α * omega v + β * omega u)

/-- Explicit odd-prime sign on coefficients `p^α*u` and `p^β*v`, where
the reductions of `u,v` are nonzero modulo `p`. -/
def oddSign (p : ℕ) [Fact p.Prime] (α β : ℕ) (u v : ℤ) : ℤ :=
  (-1) ^ (α * β * (p / 2)) * legendreSym p u ^ β * legendreSym p v ^ α

/-- The real Hilbert sign of two nonzero integer coefficients. -/
def realSign (a b : ℤ) : ℤ := if a < 0 ∧ b < 0 then -1 else 1

/-- Valuation parity of a squarefree integer at a prime. -/
def parity (p : ℕ) (a : ℤ) : ℕ := if (p : ℤ) ∣ a then 1 else 0

/-- The unit part of a squarefree integer at a prime. -/
def unitPart (p : ℕ) (a : ℤ) : ℤ := a / (p : ℤ) ^ parity p a

def integerTwoAdicSign (a b : ℤ) : ℤ :=
  twoAdicSign (parity 2 a) (parity 2 b) (unitPart 2 a) (unitPart 2 b)

def integerOddSign (p : ℕ) [Fact p.Prime] (a b : ℤ) : ℤ :=
  oddSign p (parity p a) (parity p b) (unitPart p a) (unitPart p b)

/-- Odd rational primes, retaining the evidence needed by Legendre symbols. -/
abbrev OddPrime := {p : ℕ // p.Prime ∧ p ≠ 2}

/-- Multiplicative generators for rational square classes. -/
inductive Generator where
  | minusOne
  | two
  | oddPrime (p : OddPrime)

def Generator.value : Generator → ℤ
  | .minusOne => -1
  | .two => 2
  | .oddPrime p => p.val

end HGM.Core.MeyerHilbert
