import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic descent for ternary diagonal forms

The binary norm composition identity changes one ternary coefficient from
`c` to `d` when `c * d = t² + a * b`.  This is an unconditional algebraic
ingredient for Legendre descent.  It does not assert the arithmetic existence
of a suitable `t` or a smaller `d`, or a local-to-global theorem.
-/

namespace HGM.Core.MeyerDescent

open scoped BigOperators

variable {K : Type*} [Field K]

/-- A ternary diagonal form has a nonzero zero. -/
def TernaryIsotropic (a b c : K) : Prop :=
  ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0

/-- Multiplication by `t + √(-ab)` on the binary norm form. -/
theorem binary_norm_composition (a b t x y : K) :
    a * (t * x - b * y) ^ 2 + b * (a * x + t * y) ^ 2 =
      (t ^ 2 + a * b) * (a * x ^ 2 + b * y ^ 2) := by
  ring

/-- The explicit coefficient-changing map carries actual zeros to zeros. -/
theorem ternary_zero_transport (a b c d t x y z : K)
    (ht : t ^ 2 + a * b = c * d)
    (hzero : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
    a * (t * x - b * y) ^ 2 + b * (a * x + t * y) ^ 2 +
      d * (c * z) ^ 2 = 0 := by
  rw [binary_norm_composition, ht]
  linear_combination c * d * hzero

/-- Nonzero determinant prevents the coefficient-changing map from killing
the original nonzero vector. -/
theorem ternary_transport_nonzero (a b c d t x y z : K)
    (hc : c ≠ 0) (hd : d ≠ 0) (ht : t ^ 2 + a * b = c * d)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    t * x - b * y ≠ 0 ∨ a * x + t * y ≠ 0 ∨ c * z ≠ 0 := by
  by_contra! h
  obtain ⟨hfirst, hsecond, hthird⟩ := h
  have hxmul : (c * d) * x = 0 := by
    rw [← ht]
    linear_combination t * hfirst + b * hsecond
  have hymul : (c * d) * y = 0 := by
    rw [← ht]
    linear_combination -a * hfirst + t * hsecond
  have hx : x = 0 := (mul_eq_zero.mp hxmul).resolve_left (mul_ne_zero hc hd)
  have hy : y = 0 := (mul_eq_zero.mp hymul).resolve_left (mul_ne_zero hc hd)
  have hz : z = 0 := (mul_eq_zero.mp hthird).resolve_left hc
  simp_all

/-- Exact ternary descent equivalence over any field.  Its arithmetic use
still requires a proved smaller coefficient and modular root. -/
theorem ternary_isotropic_iff (a b c d t : K)
    (hc : c ≠ 0) (hd : d ≠ 0) (ht : t ^ 2 + a * b = c * d) :
    TernaryIsotropic a b c ↔ TernaryIsotropic a b d := by
  constructor
  · rintro ⟨x, y, z, hne, hzero⟩
    exact ⟨t * x - b * y, a * x + t * y, c * z,
      ternary_transport_nonzero a b c d t x y z hc hd ht hne,
      ternary_zero_transport a b c d t x y z ht hzero⟩
  · rintro ⟨x, y, z, hne, hzero⟩
    have ht' : t ^ 2 + a * b = d * c := ht.trans (mul_comm c d)
    exact ⟨t * x - b * y, a * x + t * y, d * z,
      ternary_transport_nonzero a b d c t x y z hd hc ht' hne,
      ternary_zero_transport a b d c t x y z ht' hzero⟩

/-- The scalar-coordinate predicate agrees with the finite diagonal sum. -/
theorem ternary_isotropic_iff_fin (a b c : K) :
    TernaryIsotropic a b c ↔
      ∃ v : Fin 3 → K, v ≠ 0 ∧ ∑ i, (![a, b, c] : Fin 3 → K) i * v i ^ 2 = 0 := by
  constructor
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨![x, y, z], ?_, ?_⟩
    · intro h
      have hx := congrFun h 0
      have hy := congrFun h 1
      have hz := congrFun h 2
      change x = 0 at hx
      change y = 0 at hy
      change z = 0 at hz
      simp_all
    · simpa [Fin.sum_univ_succ, add_assoc] using hzero
  · rintro ⟨v, hne, hzero⟩
    refine ⟨v 0, v 1, v 2, ?_, ?_⟩
    · by_contra! h
      apply hne
      funext i
      fin_cases i <;> simp_all
    · simpa [Fin.sum_univ_succ, add_assoc] using hzero

end HGM.Core.MeyerDescent
