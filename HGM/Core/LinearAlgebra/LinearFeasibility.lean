import HGM.Core.LinearAlgebra.LinearFeasibilityBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Executable rational Fourier--Motzkin elimination

Constraints are finite affine weak inequalities.  The algorithm eliminates
the first coordinate, retaining zero rows and the nonnegative linear
combinations of each positive/negative row pair.  A rational point is
reconstructed from finite lower and upper bounds.

All computational definitions in this file are computable.  In particular,
the decision procedure does not use a classical decision oracle.
-/

namespace HGM.Core.LinearFeasibility

open scoped BigOperators

/-- `a ⋅ x ≤ b`, with rational coefficients and rational right hand side. -/
abbrev Constraint (n : ℕ) := (Fin n → ℚ) × ℚ

def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℚ) : Prop :=
  ∑ i, c.1 i * x i ≤ c.2

def Satisfies {n : ℕ} (l : List (Constraint n)) (x : Fin n → ℚ) : Prop :=
  ∀ c ∈ l, Holds c x

def Satisfiable {n : ℕ} (l : List (Constraint n)) : Prop := ∃ x, Satisfies l x

def tailValue {n : ℕ} (c : Constraint (n + 1)) (y : Fin n → ℚ) : ℚ :=
  ∑ i, c.1 i.succ * y i

def drop {n : ℕ} (c : Constraint (n + 1)) : Constraint n :=
  (fun i => c.1 i.succ, c.2)

def zeroRows {n : ℕ} (l : List (Constraint (n + 1))) :=
  l.filter fun c => decide (c.1 0 = 0)

def positiveRows {n : ℕ} (l : List (Constraint (n + 1))) :=
  l.filter fun c => decide (0 < c.1 0)

def negativeRows {n : ℕ} (l : List (Constraint (n + 1))) :=
  l.filter fun c => decide (c.1 0 < 0)

/-- Both multipliers are positive when the first row is positive and
the second is negative.  Their first-coordinate coefficients cancel. -/
def combine {n : ℕ} (p q : Constraint (n + 1)) : Constraint n :=
  (fun i => (-q.1 0) * p.1 i.succ + p.1 0 * q.1 i.succ,
    (-q.1 0) * p.2 + p.1 0 * q.2)

def eliminate {n : ℕ} (l : List (Constraint (n + 1))) : List (Constraint n) :=
  (zeroRows l).map drop ++
    (positiveRows l).flatMap fun p => (negativeRows l).map (combine p)

def lowerValue {n : ℕ} (c : Constraint (n + 1)) (y : Fin n → ℚ) : ℚ :=
  (tailValue c y - c.2) / (-c.1 0)

def upperValue {n : ℕ} (c : Constraint (n + 1)) (y : Fin n → ℚ) : ℚ :=
  (c.2 - tailValue c y) / c.1 0

def lowerValues {n : ℕ} (l : List (Constraint (n + 1))) (y : Fin n → ℚ) : List ℚ :=
  (negativeRows l).map fun c => lowerValue c y

def upperValues {n : ℕ} (l : List (Constraint (n + 1))) (y : Fin n → ℚ) : List ℚ :=
  (positiveRows l).map fun c => upperValue c y

/-- Rational witness reconstruction after a successful elimination. -/
def extend {n : ℕ} (l : List (Constraint (n + 1))) (y : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  Fin.cons (chooseBound (lowerValues l y) (upperValues l y)) y

@[simp] theorem mem_zeroRows {n : ℕ} (l : List (Constraint (n + 1))) (c) :
    c ∈ zeroRows l ↔ c ∈ l ∧ c.1 0 = 0 := by simp [zeroRows]

@[simp] theorem mem_positiveRows {n : ℕ} (l : List (Constraint (n + 1))) (c) :
    c ∈ positiveRows l ↔ c ∈ l ∧ 0 < c.1 0 := by simp [positiveRows]

@[simp] theorem mem_negativeRows {n : ℕ} (l : List (Constraint (n + 1))) (c) :
    c ∈ negativeRows l ↔ c ∈ l ∧ c.1 0 < 0 := by simp [negativeRows]

theorem cons_head_tail {n : ℕ} (x : Fin (n + 1) → ℚ) :
    Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
  funext i
  exact Fin.cases rfl (fun j => rfl) i

theorem holds_cons_iff {n : ℕ} (c : Constraint (n + 1)) (t : ℚ) (y : Fin n → ℚ) :
    Holds c (Fin.cons t y) ↔ c.1 0 * t + tailValue c y ≤ c.2 := by
  unfold Holds
  rw [Fin.sum_univ_succ]
  simp [tailValue]

theorem holds_cons_iff_upper {n : ℕ} (c : Constraint (n + 1))
    (hc : 0 < c.1 0) (t : ℚ) (y : Fin n → ℚ) :
    Holds c (Fin.cons t y) ↔ t ≤ upperValue c y := by
  rw [holds_cons_iff]
  unfold upperValue
  rw [le_div_iff₀ hc]
  constructor <;> intro h <;> nlinarith

theorem holds_cons_iff_lower {n : ℕ} (c : Constraint (n + 1))
    (hc : c.1 0 < 0) (t : ℚ) (y : Fin n → ℚ) :
    Holds c (Fin.cons t y) ↔ lowerValue c y ≤ t := by
  rw [holds_cons_iff]
  unfold lowerValue
  rw [div_le_iff₀ (neg_pos.mpr hc)]
  constructor <;> intro h <;> nlinarith

theorem combine_sum {n : ℕ} (p q : Constraint (n + 1)) (y : Fin n → ℚ) :
    ∑ i, (combine p q).1 i * y i =
      (-q.1 0) * tailValue p y + p.1 0 * tailValue q y := by
  simp only [combine, tailValue, add_mul, Finset.sum_add_distrib,
    mul_assoc, Finset.mul_sum]

theorem holds_combine_iff {n : ℕ} (p q : Constraint (n + 1))
    (hp : 0 < p.1 0) (hq : q.1 0 < 0) (y : Fin n → ℚ) :
    Holds (combine p q) y ↔ lowerValue q y ≤ upperValue p y := by
  unfold Holds
  rw [combine_sum]
  change (-q.1 0) * tailValue p y + p.1 0 * tailValue q y ≤
    (-q.1 0) * p.2 + p.1 0 * q.2 ↔ _
  unfold lowerValue upperValue
  rw [div_le_div_iff₀ (neg_pos.mpr hq) hp]
  constructor <;> intro h <;> nlinarith

theorem drop_mem_eliminate {n : ℕ} (l : List (Constraint (n + 1)))
    (c : Constraint (n + 1)) (hc : c ∈ l) (hz : c.1 0 = 0) : drop c ∈ eliminate l := by
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  exact ⟨c, (mem_zeroRows l c).mpr ⟨hc, hz⟩, rfl⟩

theorem combine_mem_eliminate {n : ℕ} (l : List (Constraint (n + 1)))
    (p q : Constraint (n + 1)) (hp : p ∈ l) (hq : q ∈ l)
    (hp0 : 0 < p.1 0) (hq0 : q.1 0 < 0) : combine p q ∈ eliminate l := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨p, (mem_positiveRows l p).mpr ⟨hp, hp0⟩, ?_⟩
  exact List.mem_map.mpr ⟨q, (mem_negativeRows l q).mpr ⟨hq, hq0⟩, rfl⟩

/-- Projection of an actual rational solution satisfies every eliminated row. -/
theorem eliminate_cons_sound {n : ℕ} (l : List (Constraint (n + 1)))
    (t : ℚ) (y : Fin n → ℚ) (h : Satisfies l (Fin.cons t y)) :
    Satisfies (eliminate l) y := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hal, ha0⟩ := (mem_zeroRows l a).mp ha
    have hh := (holds_cons_iff a t y).mp (h a hal)
    simpa only [ha0, zero_mul, zero_add, tailValue, Holds, drop] using hh
  · obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hpl, hp0⟩ := (mem_positiveRows l p).mp hp
    obtain ⟨hql, hq0⟩ := (mem_negativeRows l q).mp hqm
    apply (holds_combine_iff p q hp0 hq0 y).mpr
    exact ((holds_cons_iff_lower q hq0 t y).mp (h q hql)).trans
      ((holds_cons_iff_upper p hp0 t y).mp (h p hpl))

theorem eliminate_sound {n : ℕ} (l : List (Constraint (n + 1)))
    (x : Fin (n + 1) → ℚ) (h : Satisfies l x) :
    Satisfies (eliminate l) (fun i => x i.succ) := by
  apply eliminate_cons_sound l (x 0)
  simpa only [cons_head_tail] using h

/-- The pair rows imply that every rational lower endpoint is at most
every rational upper endpoint. -/
theorem eliminated_bounds_compatible {n : ℕ} (l : List (Constraint (n + 1)))
    (y : Fin n → ℚ) (hy : Satisfies (eliminate l) y) :
    ∀ a ∈ lowerValues l y, ∀ b ∈ upperValues l y, a ≤ b := by
  intro a ha b hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hql, hq0⟩ := (mem_negativeRows l q).mp hq
  obtain ⟨hpl, hp0⟩ := (mem_positiveRows l p).mp hp
  apply (holds_combine_iff p q hp0 hq0 y).mp
  exact hy _ (combine_mem_eliminate l p q hpl hql hp0 hq0)

/-- The executable endpoint selection reconstructs an actual rational
solution of the original finite system. -/
theorem extend_sound {n : ℕ} (l : List (Constraint (n + 1)))
    (y : Fin n → ℚ) (hy : Satisfies (eliminate l) y) : Satisfies l (extend l y) := by
  have hb := chooseBound_spec (lowerValues l y) (upperValues l y)
    (eliminated_bounds_compatible l y hy)
  intro c hc
  by_cases hz : c.1 0 = 0
  · rw [extend, holds_cons_iff, hz, zero_mul, zero_add]
    exact hy (drop c) (drop_mem_eliminate l c hc hz)
  · rcases lt_or_gt_of_ne hz with hn | hp
    · apply (holds_cons_iff_lower c hn _ y).mpr
      exact hb.1 _ (List.mem_map.mpr ⟨c, (mem_negativeRows l c).mpr ⟨hc, hn⟩, rfl⟩)
    · apply (holds_cons_iff_upper c hp _ y).mpr
      exact hb.2 _ (List.mem_map.mpr ⟨c, (mem_positiveRows l c).mpr ⟨hc, hp⟩, rfl⟩)

/-- Projection and reconstruction give exact elimination equivalence. -/
theorem satisfiable_eliminate_iff {n : ℕ} (l : List (Constraint (n + 1))) :
    Satisfiable (eliminate l) ↔ Satisfiable l := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨extend l y, extend_sound l y hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x i.succ, eliminate_sound l x hx⟩

/-- An executable rational witness solver, structurally recursive in the
number of variables.  A failure is an exact infeasibility result. -/
def solve? : {n : ℕ} → List (Constraint n) → Option (Fin n → ℚ)
  | 0, l => if l.all (fun c => decide (0 ≤ c.2)) then some Fin.elim0 else none
  | n + 1, l => (solve? (n := n) (eliminate l)).map (extend l)

theorem solve?_sound : ∀ {n : ℕ} (l : List (Constraint n)) (x : Fin n → ℚ),
    solve? l = some x → Satisfies l x := by
  intro n
  induction n with
  | zero =>
    intro l x hx
    simp only [solve?] at hx
    split at hx
    · rename_i h
      have hb := List.all_eq_true.mp h
      intro c hc
      have hh : 0 ≤ c.2 := of_decide_eq_true (hb c hc)
      simpa [Holds] using hh
    · contradiction
  | succ n ih =>
    intro l x hx
    cases hr : solve? (eliminate l) with
    | none => simp [solve?, hr] at hx
    | some y =>
      have heq : extend l y = x := by simpa only [solve?, hr, Option.map_some,
        Option.some.injEq] using hx
      rw [← heq]
      exact extend_sound l y (ih (eliminate l) y hr)

theorem solve?_complete : ∀ {n : ℕ} (l : List (Constraint n)),
    Satisfiable l → ∃ x, solve? l = some x := by
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain ⟨x, hx⟩ := hl
    have hb : l.all (fun c => decide (0 ≤ c.2)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      apply decide_eq_true
      simpa [Holds] using hx c hc
    exact ⟨Fin.elim0, by simp [solve?, hb]⟩
  | succ n ih =>
    intro l hl
    obtain ⟨y, hy⟩ := ih (eliminate l) ((satisfiable_eliminate_iff l).mpr hl)
    exact ⟨extend l y, by simp [solve?, hy]⟩

theorem solve?_eq_none_iff {n : ℕ} (l : List (Constraint n)) :
    solve? l = none ↔ ¬ Satisfiable l := by
  constructor
  · intro hnone hs
    obtain ⟨x, hx⟩ := solve?_complete l hs
    rw [hnone] at hx
    contradiction
  · intro hnot
    cases hs : solve? l with
    | none => rfl
    | some x => exact (hnot ⟨x, solve?_sound l x hs⟩).elim

/-- This decision instance actually runs Fourier--Motzkin elimination. -/
def decidableSatisfiable {n : ℕ} (l : List (Constraint n)) : Decidable (Satisfiable l) :=
  match h : solve? l with
  | none => isFalse ((solve?_eq_none_iff l).mp h)
  | some x => isTrue ⟨x, solve?_sound l x h⟩

instance {n : ℕ} (l : List (Constraint n)) : Decidable (Satisfiable l) :=
  decidableSatisfiable l

end HGM.Core.LinearFeasibility
