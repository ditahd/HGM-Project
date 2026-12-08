import Mathlib.Data.Nat.Squarefree

/-!
# A nonsquare side in the Legendre box argument

Pairwise coprime squarefree coefficients have squarefree pair products.
If both relevant pair products are squares, all three coefficients are one.
Thus every other normalized ternary form supplies the strict cardinality
inequality required by the box-pigeonhole argument.
-/

namespace HGM.Core.MeyerDescent

theorem squarefree_isSquare_eq_one {n : ℕ} (hsf : Squarefree n) (hsq : IsSquare n) :
    n = 1 := by
  obtain ⟨r, rfl⟩ := hsq
  have hrunit : IsUnit r := hsf r dvd_rfl
  have hr : r = 1 := Nat.isUnit_iff.mp hrunit
  simp [hr]

theorem eq_one_of_squarefree_coprime_product_square {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hcop : a.Coprime b)
    (hsq : IsSquare (a * b)) : a = 1 ∧ b = 1 := by
  have hprod : Squarefree (a * b) := (Nat.squarefree_mul hcop).mpr ⟨ha, hb⟩
  have heq : a * b = 1 := squarefree_isSquare_eq_one hprod hsq
  exact ⟨Nat.eq_one_of_dvd_one ⟨b, heq.symm⟩, Nat.eq_one_of_dvd_one ⟨a, by simpa [mul_comm] using heq.symm⟩⟩

theorem exists_nonsquare_pair_product {a b c : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c)
    (hac : a.Coprime c) (hbc : b.Coprime c)
    (hne : ¬(a = 1 ∧ b = 1 ∧ c = 1)) :
    ¬IsSquare (b * c) ∨ ¬IsSquare (a * c) ∨ ¬IsSquare (a * b) := by
  by_contra! h
  obtain ⟨hb1, hc1⟩ := eq_one_of_squarefree_coprime_product_square hb hc hbc h.1
  obtain ⟨ha1, _⟩ := eq_one_of_squarefree_coprime_product_square ha hc hac h.2.1
  exact hne ⟨ha1, hb1, hc1⟩

end HGM.Core.MeyerDescent
