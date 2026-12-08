import HGM.Core.Meyer.HilbertDefs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite residue classification for the two-adic ternary symbol

The modulus is 32. A primitive zero modulo eight alone does not suffice
when both of the last two coefficients have valuation one.
-/

namespace HGM.Core.MeyerTwoAdicSymbol

open HGM.Core.MeyerHilbert

/-- The four odd unit square classes, represented by positive integers. -/
def oddRepresentative (u : Fin 4) : ℕ := 2 * u.val + 1

/-- Representatives of every square modulo 32. -/
def squareRepresentative : Fin 7 → ℕ := ![0, 1, 2, 3, 4, 5, 7]

/-- A normalized coefficient, reduced modulo 32. -/
def residueCoefficient (α : Fin 2) (u : Fin 4) : ZMod 32 :=
  2 ^ α.val * (oddRepresentative u : ZMod 32)

/-- A primitive ternary zero, recording which coordinate equals one. -/
def ResidueSoluble (α β : Fin 2) (u v : Fin 4) : Prop :=
  (∃ i j : Fin 7, (1 : ZMod 32) =
    residueCoefficient α u * (squareRepresentative i : ZMod 32) ^ 2 +
    residueCoefficient β v * (squareRepresentative j : ZMod 32) ^ 2) ∨
  (∃ i j : Fin 7, (squareRepresentative i : ZMod 32) ^ 2 =
    residueCoefficient α u +
    residueCoefficient β v * (squareRepresentative j : ZMod 32) ^ 2) ∨
  (∃ i j : Fin 7, (squareRepresentative i : ZMod 32) ^ 2 =
    residueCoefficient α u * (squareRepresentative j : ZMod 32) ^ 2 +
    residueCoefficient β v)

instance (α β : Fin 2) (u v : Fin 4) : Decidable (ResidueSoluble α β u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Seven explicit squares cover the entire finite quotient. -/
theorem square_representatives_complete (x : ZMod 32) :
    ∃ i : Fin 7, x ^ 2 = (squareRepresentative i : ZMod 32) ^ 2 := by
  have h : ∀ x : ZMod 32, ∃ i : Fin 7,
      x ^ 2 = (squareRepresentative i : ZMod 32) ^ 2 := by decide
  exact h x

/-- The explicit Hilbert sign agrees with primitive solubility modulo 32.
This is a kernel computation on only 64 normalized coefficient pairs. -/
theorem residue_soluble_iff_sign (α β : Fin 2) (u v : Fin 4) :
    ResidueSoluble α β u v ↔
      twoAdicSign α.val β.val (oddRepresentative u) (oddRepresentative v) = 1 := by
  have h : ∀ α β : Fin 2, ∀ u v : Fin 4,
      ResidueSoluble α β u v ↔
        twoAdicSign α.val β.val (oddRepresentative u) (oddRepresentative v) = 1 := by
    decide
  exact h α β u v

/-- The residue criterion supplies actual bounded natural coordinates. -/
theorem exists_natural_zero_mod32 (α β : Fin 2) (u v : Fin 4)
    (h : ResidueSoluble α β u v) :
    ∃ x y z : ℕ, (x = 1 ∨ y = 1 ∨ z = 1) ∧
      (z : ZMod 32) ^ 2 = residueCoefficient α u * (x : ZMod 32) ^ 2 +
        residueCoefficient β v * (y : ZMod 32) ^ 2 := by
  rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩
  · exact ⟨squareRepresentative i, squareRepresentative j, 1,
      Or.inr (Or.inr rfl), by simpa using h⟩
  · exact ⟨1, squareRepresentative j, squareRepresentative i,
      Or.inl rfl, by simpa using h⟩
  · exact ⟨squareRepresentative j, 1, squareRepresentative i,
      Or.inr (Or.inl rfl), by simpa using h⟩

/-- Any primitive finite-quotient zero gives the finite criterion. -/
theorem residue_soluble_of_zero (α β : Fin 2) (u v : Fin 4)
    (x y z : ZMod 32) (hone : x = 1 ∨ y = 1 ∨ z = 1)
    (hzero : z ^ 2 = residueCoefficient α u * x ^ 2 +
      residueCoefficient β v * y ^ 2) : ResidueSoluble α β u v := by
  obtain ⟨i, hi⟩ := square_representatives_complete x
  obtain ⟨j, hj⟩ := square_representatives_complete y
  obtain ⟨k, hk⟩ := square_representatives_complete z
  rcases hone with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨k, j, by simpa [hk, hj] using hzero⟩)
  · exact Or.inr (Or.inr ⟨k, i, by simpa [hk, hi] using hzero⟩)
  · exact Or.inl ⟨i, j, by simpa [hi, hj] using hzero⟩

end HGM.Core.MeyerTwoAdicSymbol
