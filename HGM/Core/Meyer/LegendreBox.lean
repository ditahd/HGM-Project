import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# The finite-box step in Legendre's ternary argument

The box has side lengths equal to the least integers whose squares are
at least `bc`, `ac`, and `ab`. If one pair product is not a square, the
box has more than `abc` points. A collision in any `abc`-element codomain
therefore gives a nonzero difference with the required strict square bounds.
-/

noncomputable section
set_option autoImplicit false

namespace HGM.Core.MeyerLegendreBox

/-- The ceiling of the square root, in a form convenient for strict bounds
on differences of coordinates in a finite interval. -/
def ceilSqrt (n : ℕ) : ℕ := Nat.sqrt (n - 1) + 1

theorem ceilSqrt_pos (n : ℕ) : 0 < ceilSqrt n := by
  simp [ceilSqrt]

theorem le_ceilSqrt_sq {n : ℕ} (hn : 0 < n) : n ≤ ceilSqrt n ^ 2 := by
  have h := Nat.lt_succ_sqrt' (n - 1)
  change n - 1 < ceilSqrt n ^ 2 at h
  omega

theorem lt_ceilSqrt_sq_of_not_isSquare {n : ℕ} (hn : 0 < n)
    (hns : ¬ IsSquare n) : n < ceilSqrt n ^ 2 := by
  apply lt_of_le_of_ne (le_ceilSqrt_sq hn)
  intro h
  exact hns ⟨ceilSqrt n, by simpa only [pow_two] using h⟩

/-- Every difference of two coordinates in the box has square strictly
smaller than the corresponding pair product, even when it is a square. -/
theorem int_sub_sq_lt {n : ℕ} (hn : 0 < n) (u v : Fin (ceilSqrt n)) :
    ((u.val : ℤ) - v.val) ^ 2 < (n : ℤ) := by
  have huNat : u.val ≤ Nat.sqrt (n - 1) := by
    have h := u.isLt
    unfold ceilSqrt at h
    omega
  have hvNat : v.val ≤ Nat.sqrt (n - 1) := by
    have h := v.isLt
    unfold ceilSqrt at h
    omega
  have hu : (u.val : ℤ) ≤ Nat.sqrt (n - 1) := by exact_mod_cast huNat
  have hv : (v.val : ℤ) ≤ Nat.sqrt (n - 1) := by exact_mod_cast hvNat
  have hu0 : (0 : ℤ) ≤ u.val := Int.natCast_nonneg _
  have hv0 : (0 : ℤ) ≤ v.val := Int.natCast_nonneg _
  have hlo : -(Nat.sqrt (n - 1) : ℤ) ≤ (u.val : ℤ) - v.val := by omega
  have hhi : (u.val : ℤ) - v.val ≤ (Nat.sqrt (n - 1) : ℤ) := by omega
  have hrNat : Nat.sqrt (n - 1) ^ 2 < n :=
    lt_of_le_of_lt (Nat.sqrt_le' (n - 1)) (Nat.sub_lt hn (by decide))
  have hr : (Nat.sqrt (n - 1) : ℤ) ^ 2 < (n : ℤ) := by exact_mod_cast hrNat
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith

private theorem mul_three_lt_of_le {x y z X Y Z : ℕ}
    (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z)
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z)
    (hlt : x < X ∨ y < Y ∨ z < Z) : x * y * z < X * Y * Z := by
  rcases hlt with hx' | hy' | hz'
  · exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hx' hy0) hz0).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_left X hy) hz)
  · exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hy' hx0) hz0).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_right Y hx) hz)
  · exact (mul_lt_mul_of_pos_left hz' (mul_pos hx0 hy0)).trans_le
      (Nat.mul_le_mul_right Z (Nat.mul_le_mul hx hy))

/-- One nonsquare pair product makes the ceiling-root box strictly larger
than the residue codomain of cardinality `abc`. -/
theorem product_lt_boxcard (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hns : ¬ IsSquare (b * c) ∨ ¬ IsSquare (a * c) ∨ ¬ IsSquare (a * b)) :
    a * b * c < ceilSqrt (b * c) * ceilSqrt (a * c) * ceilSqrt (a * b) := by
  have hbc := mul_pos hb hc
  have hac := mul_pos ha hc
  have hab := mul_pos ha hb
  have hstrict : b * c < ceilSqrt (b * c) ^ 2 ∨
      a * c < ceilSqrt (a * c) ^ 2 ∨ a * b < ceilSqrt (a * b) ^ 2 := by
    rcases hns with h | h | h
    · exact Or.inl (lt_ceilSqrt_sq_of_not_isSquare hbc h)
    · exact Or.inr (Or.inl (lt_ceilSqrt_sq_of_not_isSquare hac h))
    · exact Or.inr (Or.inr (lt_ceilSqrt_sq_of_not_isSquare hab h))
  have hp := mul_three_lt_of_le hbc hac hab (le_ceilSqrt_sq hbc)
    (le_ceilSqrt_sq hac) (le_ceilSqrt_sq hab) hstrict
  have hsq : (a * b * c) ^ 2 <
      (ceilSqrt (b * c) * ceilSqrt (a * c) * ceilSqrt (a * b)) ^ 2 := by
    convert hp using 1 <;> ring
  exact lt_of_pow_lt_pow_left' 2 hsq

/-- The finite box used for the three congruences. -/
abbrev Box (a b c : ℕ) :=
  Fin (ceilSqrt (b * c)) × Fin (ceilSqrt (a * c)) × Fin (ceilSqrt (a * b))

/-- A box point as an actual integral coordinate vector. -/
def boxVector {a b c : ℕ} (u : Box a b c) : Fin 3 → ℤ :=
  ![(u.1.val : ℤ), (u.2.1.val : ℤ), (u.2.2.val : ℤ)]

theorem boxVector_injective {a b c : ℕ} :
    Function.Injective (boxVector (a := a) (b := b) (c := c)) := by
  intro u v h
  have h0 : u.1.val = v.1.val := by
    exact_mod_cast (show (u.1.val : ℤ) = v.1.val from congrFun h 0)
  have h1 : u.2.1.val = v.2.1.val := by
    exact_mod_cast (show (u.2.1.val : ℤ) = v.2.1.val from congrFun h 1)
  have h2 : u.2.2.val = v.2.2.val := by
    exact_mod_cast (show (u.2.2.val : ℤ) = v.2.2.val from congrFun h 2)
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- The generic finite-box pigeonhole theorem. The codomain need not have
any algebraic structure; only its genuine cardinality is used. -/
theorem exists_box_collision {C : Type*} [Fintype C]
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hns : ¬ IsSquare (b * c) ∨ ¬ IsSquare (a * c) ∨ ¬ IsSquare (a * b))
    (hcard : Fintype.card C = a * b * c) (f : (Fin 3 → ℤ) → C) :
    ∃ u v : Fin 3 → ℤ, u ≠ v ∧ f u = f v ∧
      (u 0 - v 0) ^ 2 < (b * c : ℕ) ∧
      (u 1 - v 1) ^ 2 < (a * c : ℕ) ∧
      (u 2 - v 2) ^ 2 < (a * b : ℕ) := by
  have hcardBox : Fintype.card C < Fintype.card (Box a b c) := by
    simpa only [hcard, Box, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using
      product_lt_boxcard a b c ha hb hc hns
  obtain ⟨u, v, huv, hmap⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : Box a b c => f (boxVector u)) hcardBox
  refine ⟨boxVector u, boxVector v, fun h => huv (boxVector_injective h), hmap, ?_, ?_, ?_⟩
  · simpa only [boxVector, Matrix.cons_val_zero] using int_sub_sq_lt (mul_pos hb hc) u.1 v.1
  · simpa [boxVector] using int_sub_sq_lt (mul_pos ha hc) u.2.1 v.2.1
  · simpa [boxVector] using int_sub_sq_lt (mul_pos ha hb) u.2.2 v.2.2

/-- For an additive residue map, a collision supplies an actual nonzero
bounded vector in its kernel. -/
theorem exists_nonzero_small_kernel {C : Type*} [AddCommGroup C] [Fintype C]
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hns : ¬ IsSquare (b * c) ∨ ¬ IsSquare (a * c) ∨ ¬ IsSquare (a * b))
    (hcard : Fintype.card C = a * b * c) (f : (Fin 3 → ℤ) →+ C) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ f v = 0 ∧
      (v 0) ^ 2 < (b * c : ℕ) ∧ (v 1) ^ 2 < (a * c : ℕ) ∧
      (v 2) ^ 2 < (a * b : ℕ) := by
  obtain ⟨u, v, huv, hmap, h0, h1, h2⟩ :=
    exists_box_collision a b c ha hb hc hns hcard f
  refine ⟨u - v, sub_ne_zero.mpr huv, ?_, h0, h1, h2⟩
  rw [map_sub, hmap, sub_self]

end HGM.Core.MeyerLegendreBox
