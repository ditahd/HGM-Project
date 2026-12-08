import HGM.Core.LinearAlgebra.LinearFeasibility
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators

/-! # Real and rational feasibility of rational weak inequalities

Projection preserves a real solution of a rational system under the exact
Fourier--Motzkin elimination. Rational reconstruction therefore shows that
every real solution of such a finite system has a rational counterpart.
-/

namespace HGM.Core.LinearFeasibility

open scoped BigOperators

/-- A rational affine constraint evaluated at a real vector. -/
def RealHolds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  ∑ i, (c.1 i : ℝ) * x i ≤ (c.2 : ℝ)

def RealSatisfies {n : ℕ} (l : List (Constraint n)) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ l, RealHolds c x

def RealSatisfiable {n : ℕ} (l : List (Constraint n)) : Prop :=
  ∃ x, RealSatisfies l x

def realTailValue {n : ℕ} (c : Constraint (n + 1)) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (c.1 i.succ : ℝ) * y i

theorem realHolds_iff_head_tail {n : ℕ} (c : Constraint (n + 1))
    (x : Fin (n + 1) → ℝ) :
    RealHolds c x ↔
      (c.1 0 : ℝ) * x 0 + realTailValue c (fun i => x i.succ) ≤ (c.2 : ℝ) := by
  unfold RealHolds realTailValue
  rw [Fin.sum_univ_succ]

theorem real_combine_sum {n : ℕ} (p q : Constraint (n + 1)) (y : Fin n → ℝ) :
    ∑ i, ((combine p q).1 i : ℝ) * y i =
      (-(q.1 0 : ℝ)) * realTailValue p y +
        (p.1 0 : ℝ) * realTailValue q y := by
  simp only [combine, realTailValue, Rat.cast_add, Rat.cast_mul, Rat.cast_neg,
    add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

/-- Real solutions project through the same rational elimination rows. -/
theorem real_eliminate_sound {n : ℕ} (l : List (Constraint (n + 1)))
    (x : Fin (n + 1) → ℝ) (h : RealSatisfies l x) :
    RealSatisfies (eliminate l) (fun i => x i.succ) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hal, ha0⟩ := (mem_zeroRows l a).mp ha
    have hh := (realHolds_iff_head_tail a x).mp (h a hal)
    simpa only [ha0, Rat.cast_zero, zero_mul, zero_add, realTailValue,
      RealHolds, drop] using hh
  · obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hpl, hp0⟩ := (mem_positiveRows l p).mp hp
    obtain ⟨hql, hq0⟩ := (mem_negativeRows l q).mp hqm
    have hpr : (0 : ℝ) < (p.1 0 : ℝ) := by exact_mod_cast hp0
    have hqr : (q.1 0 : ℝ) < (0 : ℝ) := by exact_mod_cast hq0
    have hpH := (realHolds_iff_head_tail p x).mp (h p hpl)
    have hqH := (realHolds_iff_head_tail q x).mp (h q hql)
    have hpM := mul_le_mul_of_nonneg_left hpH (le_of_lt (neg_pos.mpr hqr))
    have hqM := mul_le_mul_of_nonneg_left hqH (le_of_lt hpr)
    unfold RealHolds
    rw [real_combine_sum]
    change (-(q.1 0 : ℝ)) * realTailValue p (fun i => x i.succ) +
      (p.1 0 : ℝ) * realTailValue q (fun i => x i.succ) ≤
        (((-q.1 0) * p.2 + p.1 0 * q.2 : ℚ) : ℝ)
    push_cast
    nlinarith only [hpM, hqM]

/-- Casting a rational witness gives a real witness. -/
theorem realSatisfies_cast {n : ℕ} (l : List (Constraint n)) (x : Fin n → ℚ)
    (hx : Satisfies l x) : RealSatisfies l (fun i => (x i : ℝ)) := by
  intro c hc
  have hh := hx c hc
  unfold Holds at hh
  unfold RealHolds
  change ∑ i, (c.1 i : ℝ) * (x i : ℝ) ≤ (c.2 : ℝ)
  exact_mod_cast hh

/-- A finite system of rational affine weak inequalities is feasible over
the reals if and only if it has a rational solution. -/
theorem realSatisfiable_iff : ∀ {n : ℕ} (l : List (Constraint n)),
    RealSatisfiable l ↔ Satisfiable l := by
  intro n
  induction n with
  | zero =>
    intro l
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Fin.elim0, ?_⟩
      intro c hc
      have hh : (0 : ℝ) ≤ (c.2 : ℝ) := by simpa [RealHolds] using hx c hc
      have hq : (0 : ℚ) ≤ c.2 := by exact_mod_cast hh
      simpa [Holds] using hq
    · rintro ⟨x, hx⟩
      exact ⟨fun i => (x i : ℝ), realSatisfies_cast l x hx⟩
  | succ n ih =>
    intro l
    constructor
    · rintro ⟨x, hx⟩
      apply (satisfiable_eliminate_iff l).mp
      apply (ih (eliminate l)).mp
      exact ⟨fun i => x i.succ, real_eliminate_sound l x hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨fun i => (x i : ℝ), realSatisfies_cast l x hx⟩

/-- The executable rational solver finds a witness whenever the rational
system has a real solution. -/
theorem solve?_real_complete {n : ℕ} (l : List (Constraint n))
    (h : RealSatisfiable l) : ∃ x, solve? l = some x :=
  solve?_complete l ((realSatisfiable_iff l).mp h)

theorem solve?_eq_none_iff_real {n : ℕ} (l : List (Constraint n)) :
    solve? l = none ↔ ¬ RealSatisfiable l := by
  rw [solve?_eq_none_iff, realSatisfiable_iff]

/-- Real feasibility is decided by running the rational witness solver. -/
def decidableRealSatisfiable {n : ℕ} (l : List (Constraint n)) :
    Decidable (RealSatisfiable l) :=
  decidable_of_iff (Satisfiable l) (realSatisfiable_iff l).symm

instance {n : ℕ} (l : List (Constraint n)) : Decidable (RealSatisfiable l) :=
  decidableRealSatisfiable l

end HGM.Core.LinearFeasibility
