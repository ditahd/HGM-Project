import HGM.Core.Meyer.HilbertDefs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic

/-!
# Arithmetic of the explicit Hilbert signs

The two supplementary characters are multiplicative on odd integers.
Consequently the explicit local formulas are bimultiplicative in the
valuation and unit data. No local solubility assertion is used here.
-/

namespace HGM.Core.MeyerHilbert

theorem neg_one_pow_epsilon (u : ℤ) (hu : Odd u) :
    (-1 : ℤ) ^ epsilon u = ZMod.χ₄ u := by
  have hu2 := Int.odd_iff.mp hu
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rw [ZMod.χ₄_int_eq_if_mod_four]
  rcases hu4 with hu4 | hu4 <;>
    simp [epsilon, hu2, hu4]

theorem neg_one_pow_omega (u : ℤ) (hu : Odd u) :
    (-1 : ℤ) ^ omega u = ZMod.χ₈ u := by
  have hu2 := Int.odd_iff.mp hu
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rw [ZMod.χ₈_int_eq_if_mod_eight]
  rcases hu8 with hu8 | hu8 | hu8 | hu8 <;>
    simp [omega, hu2, hu8]

theorem epsilon_nat (n : ℕ) (hn : Odd n) :
    epsilon (n : ℤ) = n / 2 % 2 := by
  have hn2 := Nat.odd_iff.mp hn
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have he : epsilon (n : ℤ) = if n % 4 = 3 then 1 else 0 := by
    unfold epsilon
    norm_cast
  rcases hn4 with hn4 | hn4 <;>
    rw [he] <;> simp only [hn4] <;> norm_num <;> omega

theorem neg_one_pow_epsilon_nat_mul (m n : ℕ) (hm : Odd m) (hn : Odd n) :
    (-1 : ℤ) ^ (epsilon (m : ℤ) * epsilon (n : ℤ)) =
      (-1 : ℤ) ^ (m / 2 * (n / 2)) := by
  rw [epsilon_nat m hm, epsilon_nat n hn, pow_mul,
    ← neg_one_pow_eq_pow_mod_two, ← pow_mul, Nat.mul_comm (m / 2),
    pow_mul, ← neg_one_pow_eq_pow_mod_two, ← pow_mul, Nat.mul_comm]

theorem epsilon_mul (u v : ℤ) (hu : Odd u) (hv : Odd v) :
    epsilon (u * v) = (epsilon u + epsilon v) % 2 := by
  have hu2 := Int.odd_iff.mp hu
  have hv2 := Int.odd_iff.mp hv
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := by omega
  have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
  rcases hu4 with hu4 | hu4 <;> rcases hv4 with hv4 | hv4 <;>
    simp [epsilon, Int.mul_emod, hu4, hv4]

theorem omega_mul (u v : ℤ) (hu : Odd u) (hv : Odd v) :
    omega (u * v) = (omega u + omega v) % 2 := by
  have hu2 := Int.odd_iff.mp hu
  have hv2 := Int.odd_iff.mp hv
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hv8 : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
  rcases hu8 with hu8 | hu8 | hu8 | hu8 <;>
    rcases hv8 with hv8 | hv8 | hv8 | hv8 <;>
    simp [omega, Int.mul_emod, hu8, hv8]

theorem neg_one_pow_epsilon_mul (u v : ℤ) (hu : Odd u) (hv : Odd v) (n : ℕ) :
    (-1 : ℤ) ^ (epsilon (u * v) * n) =
      (-1) ^ (epsilon u * n) * (-1) ^ (epsilon v * n) := by
  rw [epsilon_mul u v hu hv, pow_mul, ← neg_one_pow_eq_pow_mod_two,
    ← pow_mul, Nat.add_mul, pow_add]

theorem neg_one_pow_omega_mul (u v : ℤ) (hu : Odd u) (hv : Odd v) (n : ℕ) :
    (-1 : ℤ) ^ (omega (u * v) * n) =
      (-1) ^ (omega u * n) * (-1) ^ (omega v * n) := by
  rw [omega_mul u v hu hv, pow_mul, ← neg_one_pow_eq_pow_mod_two,
    ← pow_mul, Nat.add_mul, pow_add]

theorem twoAdicSign_symm (α β : ℕ) (u v : ℤ) :
    twoAdicSign α β u v = twoAdicSign β α v u := by
  unfold twoAdicSign
  congr 1
  ring

theorem twoAdicSign_mul_left (α γ β : ℕ) (u w v : ℤ)
    (hu : Odd u) (hw : Odd w) :
    twoAdicSign (α + γ) β (u * w) v =
      twoAdicSign α β u v * twoAdicSign γ β w v := by
  unfold twoAdicSign
  simp only [pow_add, Nat.add_mul]
  rw [neg_one_pow_epsilon_mul u w hu hw,
    show β * omega (u * w) = omega (u * w) * β by ring,
    neg_one_pow_omega_mul u w hu hw]
  simp only [Nat.mul_comm]
  ring

theorem twoAdicSign_mul_right (α β γ : ℕ) (u v w : ℤ)
    (hv : Odd v) (hw : Odd w) :
    twoAdicSign α (β + γ) u (v * w) =
      twoAdicSign α β u v * twoAdicSign α γ u w := by
  rw [twoAdicSign_symm, twoAdicSign_mul_left β γ α v w u hv hw,
    twoAdicSign_symm β α, twoAdicSign_symm γ α]

theorem oddSign_mul_left (p : ℕ) [Fact p.Prime]
    (α γ β : ℕ) (u w v : ℤ) :
    oddSign p (α + γ) β (u * w) v =
      oddSign p α β u v * oddSign p γ β w v := by
  simp only [oddSign, Nat.add_mul, pow_add, legendreSym.mul, mul_pow]
  ring

theorem oddSign_symm (p : ℕ) [Fact p.Prime] (α β : ℕ) (u v : ℤ) :
    oddSign p α β u v = oddSign p β α v u := by
  simp only [oddSign, Nat.mul_comm]
  ring

theorem oddSign_mul_right (p : ℕ) [Fact p.Prime]
    (α β γ : ℕ) (u v w : ℤ) :
    oddSign p α (β + γ) u (v * w) =
      oddSign p α β u v * oddSign p α γ u w := by
  rw [oddSign_symm, oddSign_mul_left p β γ α v w u,
    oddSign_symm p β α, oddSign_symm p γ α]

end HGM.Core.MeyerHilbert
