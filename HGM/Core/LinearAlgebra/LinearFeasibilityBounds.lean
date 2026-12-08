import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.MinMax

/-! # Computable reconstruction between rational bounds

The selector uses the largest lower bound when one is present, and otherwise
the smallest upper bound. With no constraints it returns zero.
-/

namespace HGM.Core.LinearFeasibility

/-- Select a rational number from a compatible finite interval of bounds.
The definition is executable and also handles either list being empty. -/
def chooseBound (lower upper : List ℚ) : ℚ :=
  match lower with
  | a :: rest => rest.foldr max a
  | [] => match upper with
    | b :: rest => rest.foldr min b
    | [] => 0

private theorem initial_le_foldr_max (xs : List ℚ) (a : ℚ) :
    a ≤ xs.foldr max a := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

private theorem foldr_min_le_initial (xs : List ℚ) (a : ℚ) :
    xs.foldr min a ≤ a := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (min_le_right _ _) ih

private theorem foldr_max_le (xs : List ℚ) {a b : ℚ} (ha : a ≤ b)
    (hxs : ∀ x ∈ xs, x ≤ b) : xs.foldr max a ≤ b := by
  induction xs with
  | nil => exact ha
  | cons x xs ih =>
    exact max_le (hxs x List.mem_cons_self)
      (ih fun y hy => hxs y (List.mem_cons_of_mem x hy))

/-- If every listed lower bound lies below every listed upper bound,
`chooseBound` satisfies all the bounds. -/
theorem chooseBound_spec (lower upper : List ℚ)
    (h : ∀ l ∈ lower, ∀ u ∈ upper, l ≤ u) :
    (∀ l ∈ lower, l ≤ chooseBound lower upper) ∧
      (∀ u ∈ upper, chooseBound lower upper ≤ u) := by
  cases lower with
  | nil =>
    constructor
    · simp
    · cases upper with
      | nil => simp
      | cons b rest =>
        intro u hu
        change rest.foldr min b ≤ u
        rcases List.mem_cons.mp hu with heq | hu
        · subst u
          exact foldr_min_le_initial rest b
        · exact List.min_le_of_le' b hu le_rfl
  | cons a rest =>
    constructor
    · intro l hl
      change l ≤ rest.foldr max a
      rcases List.mem_cons.mp hl with heq | hl
      · subst l
        exact initial_le_foldr_max rest a
      · exact List.le_max_of_le' a hl le_rfl
    · intro u hu
      exact foldr_max_le rest (h a List.mem_cons_self u hu)
        (fun l hl => h l (List.mem_cons_of_mem a hl) u hu)

end HGM.Core.LinearFeasibility
