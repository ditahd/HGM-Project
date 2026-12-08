import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Primitive zeros of unit diagonal forms modulo eight

Among four odd residues there is a pair, or the full set of four, whose sum
is zero modulo four. A fifth odd coefficient then corrects the sum modulo
eight using the square of either zero or two.
-/

namespace HGM.Core.MeyerTwoAdicResidues

open scoped BigOperators

private theorem unit_cases {a : ZMod 8} (ha : IsUnit a) :
    a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by
  have hv : a.val.Coprime 8 :=
    (ZMod.isUnit_iff_coprime a.val 8).mp (by simpa using ha)
  have hbound := a.val_lt
  have hvodd : a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 := by
    interval_cases h : a.val
    all_goals norm_num [h]
    all_goals exact False.elim ((of_decide_eq_false rfl) hv)
  have hnormalize (n : ℕ) (h : a.val = n) : a = (n : ZMod 8) := by
    rw [← ZMod.natCast_zmod_val a, h]
  rcases hvodd with h | h | h | h
  · exact Or.inl (hnormalize 1 h)
  · exact Or.inr (Or.inl (hnormalize 3 h))
  · exact Or.inr (Or.inr (Or.inl (hnormalize 5 h)))
  · exact Or.inr (Or.inr (Or.inr (hnormalize 7 h)))

private theorem unit_mul_four (a : ZMod 8) (ha : IsUnit a) : a * 4 = 4 := by
  rcases unit_cases ha with rfl | rfl | rfl | rfl <;> decide

/-- Twice an odd residue is two or six modulo eight. -/
theorem twice_unit_eq_two_or_six (u : ZMod 8) (hu : IsUnit u) :
    2 * u = 2 ∨ 2 * u = 6 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl <;> decide

private theorem four_unit_subset (a b c d : ZMod 8)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (hd : IsUnit d) :
    ∃ x : Fin 4 → ℕ,
      (∀ i, x i ≤ 1) ∧ (∃ i, x i = 1) ∧
      (a * (x 0 : ZMod 8) ^ 2 + b * (x 1 : ZMod 8) ^ 2 +
        c * (x 2 : ZMod 8) ^ 2 + d * (x 3 : ZMod 8) ^ 2 = 0 ∨
       a * (x 0 : ZMod 8) ^ 2 + b * (x 1 : ZMod 8) ^ 2 +
        c * (x 2 : ZMod 8) ^ 2 + d * (x 3 : ZMod 8) ^ 2 = 4) := by
  rcases unit_cases ha with rfl | rfl | rfl | rfl <;>
    rcases unit_cases hb with rfl | rfl | rfl | rfl <;>
    rcases unit_cases hc with rfl | rfl | rfl | rfl <;>
    rcases unit_cases hd with rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨![1, 1, 0, 0], by decide, by decide, by decide⟩
    | exact ⟨![1, 0, 1, 0], by decide, by decide, by decide⟩
    | exact ⟨![1, 0, 0, 1], by decide, by decide, by decide⟩
    | exact ⟨![0, 1, 1, 0], by decide, by decide, by decide⟩
    | exact ⟨![0, 1, 0, 1], by decide, by decide, by decide⟩
    | exact ⟨![0, 0, 1, 1], by decide, by decide, by decide⟩
    | exact ⟨![1, 1, 1, 1], by decide, by decide, by decide⟩

/-- Five odd diagonal coefficients have a primitive zero modulo eight,
with natural coordinates bounded by two and one coordinate exactly one. -/
theorem exists_primitive_zero_mod8 (a : Fin 5 → ZMod 8) (ha : ∀ i, IsUnit (a i)) :
    ∃ x : Fin 5 → ℕ, (∀ i, x i ≤ 2) ∧ (∃ j, x j = 1) ∧
      (∑ i, a i * (x i : ZMod 8) ^ 2) = 0 := by
  obtain ⟨u, hu, hone, hsum⟩ := four_unit_subset (a 0) (a 1) (a 2) (a 3)
    (ha 0) (ha 1) (ha 2) (ha 3)
  have hsum' : (∑ i : Fin 4, a i.castSucc * (u i : ZMod 8) ^ 2) = 0 ∨
      (∑ i : Fin 4, a i.castSucc * (u i : ZMod 8) ^ 2) = 4 := by
    simpa only [Fin.sum_univ_four] using hsum
  rcases hsum' with hzero | hfour
  · refine ⟨Fin.lastCases 0 u, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.lastCases_last] using (show (0 : ℕ) ≤ 2 by decide)
      · simpa using (hu j).trans (by decide : 1 ≤ 2)
    · obtain ⟨j, hj⟩ := hone
      exact ⟨j.castSucc, by simpa using hj⟩
    · rw [Fin.sum_univ_castSucc]
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last, Nat.cast_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hzero
  · refine ⟨Fin.lastCases 2 u, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.lastCases_last] using (show (2 : ℕ) ≤ 2 from le_rfl)
      · simpa using (hu j).trans (by decide : 1 ≤ 2)
    · obtain ⟨j, hj⟩ := hone
      exact ⟨j.castSucc, by simpa using hj⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hfour]
      have h4 := unit_mul_four (a (Fin.last 4)) (ha _)
      norm_num only [show (2 : ZMod 8) ^ 2 = 4 by decide, h4]; decide

/-- Three odd coefficients and a coefficient twice a unit have a zero modulo
 eight whose first two coordinates are exactly one. -/
theorem exists_zero_three_units_even (a b c d : ZMod 8)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (hd : d = 2 ∨ d = 6) :
    ∃ x : Fin 4 → ℕ, (∀ i, x i ≤ 2) ∧ x 0 = 1 ∧ x 1 = 1 ∧
      a * (x 0 : ZMod 8) ^ 2 + b * (x 1 : ZMod 8) ^ 2 +
        c * (x 2 : ZMod 8) ^ 2 + d * (x 3 : ZMod 8) ^ 2 = 0 := by
  rcases unit_cases ha with rfl | rfl | rfl | rfl <;>
    rcases unit_cases hb with rfl | rfl | rfl | rfl <;>
    rcases unit_cases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl
  all_goals first
    | exact ⟨![1, 1, 0, 0], by decide, rfl, rfl, by decide⟩
    | exact ⟨![1, 1, 0, 1], by decide, rfl, rfl, by decide⟩
    | exact ⟨![1, 1, 2, 0], by decide, rfl, rfl, by decide⟩
    | exact ⟨![1, 1, 2, 1], by decide, rfl, rfl, by decide⟩

/-- Array form of the three-unit residue theorem, retaining a fixed unit
coefficient coordinate equal to one for Hensel lifting. -/
theorem exists_primitive_zero_three_units_even (a : Fin 4 → ZMod 8)
    (ha : ∀ i : Fin 3, IsUnit (a i.castSucc)) (heven : a 3 = 2 ∨ a 3 = 6) :
    ∃ x : Fin 4 → ℕ, (∀ i, x i ≤ 2) ∧ x 0 = 1 ∧ x 1 = 1 ∧
      (∑ i, a i * (x i : ZMod 8) ^ 2) = 0 := by
  obtain ⟨x, hx, hx0, hx1, hzero⟩ := exists_zero_three_units_even
    (a 0) (a 1) (a 2) (a 3) (ha 0) (ha 1) (ha 2) heven
  exact ⟨x, hx, hx0, hx1, by simpa only [Fin.sum_univ_four] using hzero⟩

end HGM.Core.MeyerTwoAdicResidues
