import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! The unit-step walk and level-crossing partition used in
`prop:construction` of Part I.  Letters are kept as arbitrary objects,
so the partition preserves their angles and multiplicities. -/

namespace HGM.Height

variable {α : Type*}

/-- `true` denotes an `a` (upward) letter and `false` a `b` letter. -/
def increment (b : Bool) : ℤ := if b then 1 else -1

def next (direction : α → Bool) (h : ℤ) (a : α) : ℤ :=
  h + increment (direction a)

/-- The lower endpoint of the unique unit edge traversed by a letter. -/
def edge (direction : α → Bool) (h : ℤ) (a : α) : ℤ :=
  if direction a then h else h - 1

def low (direction : α → Bool) (h : ℤ) : List α → ℤ
  | [] => h
  | a :: w => min h (low direction (next direction h a) w)

def high (direction : α → Bool) (h : ℤ) : List α → ℤ
  | [] => h
  | a :: w => max h (high direction (next direction h a) w)

/-- The chain of letters crossing `[k,k+1]`, in their original order. -/
def crossings (direction : α → Bool) (k : ℤ) (h : ℤ) : List α → List α
  | [] => []
  | a :: w =>
    if edge direction h a = k then
      a :: crossings direction k (next direction h a) w
    else crossings direction k (next direction h a) w

/-- An alternating chain whose first direction, when nonempty, is `b`. -/
def AlternatesFrom (direction : α → Bool) : Bool → List α → Prop
  | _, [] => True
  | b, a :: w => direction a = b ∧ AlternatesFrom direction (!b) w

@[simp] theorem low_le_start (direction : α → Bool) (h : ℤ) (w : List α) :
    low direction h w ≤ h := by
  cases w <;> simp [low]

@[simp] theorem start_le_high (direction : α → Bool) (h : ℤ) (w : List α) :
    h ≤ high direction h w := by
  cases w <;> simp [high]

theorem low_le_high (direction : α → Bool) (h : ℤ) (w : List α) :
    low direction h w ≤ high direction h w :=
  (low_le_start direction h w).trans (start_le_high direction h w)

/-- Successive crossings of one edge have opposite directions. The first
crossing is upward precisely when the starting height is below that edge. -/
theorem crossings_alternatesFrom (direction : α → Bool) (k h : ℤ) (w : List α) :
    AlternatesFrom direction (decide (h ≤ k)) (crossings direction k h w) := by
  induction w generalizing h with
  | nil => trivial
  | cons a w ih =>
    have hi := ih (next direction h a)
    cases hd : direction a <;>
      simp only [crossings, edge, hd, Bool.false_eq_true, if_false, if_true,
        next, increment] at hi ⊢
    · split_ifs with he
      · simp only [AlternatesFrom]
        have hk : ¬ h ≤ k := by omega
        have hn : h + -1 ≤ k := by omega
        simpa [hk, hn, hd] using hi
      · have hs : (h + -1 ≤ k) ↔ (h ≤ k) := by omega
        simpa only [hs] using hi
    · split_ifs with he
      · simp only [AlternatesFrom]
        have hk : h ≤ k := by omega
        have hn : ¬ h + 1 ≤ k := by omega
        simpa [hk, hn, hd] using hi
      · have hs : (h + 1 ≤ k) ↔ (h ≤ k) := by omega
        simpa only [hs] using hi

/-- Each crossing chain is a subsequence of the original word. -/
theorem crossings_sublist (direction : α → Bool) (k h : ℤ) (w : List α) :
    List.Sublist (crossings direction k h w) w := by
  induction w generalizing h with
  | nil => exact .refl _
  | cons a w ih =>
    simp only [crossings]
    split_ifs
    · exact (ih _).cons_cons a
    · exact (ih _).cons a

/-- The nonempty chains are exactly the edges between the minimum and maximum
of the walk. This also proves that no edge in that interval is skipped. -/
theorem crossings_ne_nil_iff (direction : α → Bool) (k h : ℤ) (w : List α) :
    crossings direction k h w ≠ [] ↔
      low direction h w ≤ k ∧ k < high direction h w := by
  induction w generalizing h with
  | nil => simp [crossings, low, high]
  | cons a w ih =>
    have hl := low_le_start direction (next direction h a) w
    have hh := start_le_high direction (next direction h a) w
    simp only [crossings, low, high]
    split_ifs with he
    · simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_iff]
      cases hd : direction a <;>
        simp only [edge, next, increment, hd, Bool.false_eq_true, if_false, if_true] at * <;>
        simp only [min_le_iff, lt_max_iff]
      · constructor <;> omega
      · constructor <;> omega
    · rw [ih]
      cases hd : direction a <;>
        simp only [edge, next, increment, hd, Bool.false_eq_true, if_false, if_true] at * <;>
        simp only [min_le_iff, lt_max_iff]
      · constructor <;> intro hs <;> constructor <;> omega
      · constructor <;> intro hs <;> constructor <;> omega

/-- The finite set indexing the level-crossing chains. -/
def chainEdges (direction : α → Bool) (w : List α) : Finset ℤ :=
  Finset.Ico (low direction 0 w) (high direction 0 w)

@[simp] theorem mem_chainEdges (direction : α → Bool) (w : List α) (k : ℤ) :
    k ∈ chainEdges direction w ↔ crossings direction k 0 w ≠ [] := by
  simp [chainEdges, crossings_ne_nil_iff]

/-- The number of chains is the range `R=H⁺+H⁻`. -/
theorem chainEdges_card (direction : α → Bool) (w : List α) :
    ((chainEdges direction w).card : ℤ) =
      high direction 0 w - low direction 0 w := by
  exact Int.card_Ico_of_le _ _ (low_le_high direction 0 w)

/-- Every negative edge starts with a `b`; every nonnegative edge starts with
an `a`, as required for the endpoint multiplicities 3 and 1 in the construction. -/
theorem first_crossing_direction (direction : α → Bool) (w : List α)
    (k : ℤ) (a : α) (tail : List α)
    (hc : crossings direction k 0 w = a :: tail) :
    direction a = decide (0 ≤ k) := by
  have ha := crossings_alternatesFrom direction k 0 w
  rw [hc] at ha
  exact ha.1

/-- Alternation in the usual adjacent-letter formulation. -/
theorem AlternatesFrom.isChain {direction : α → Bool} {b : Bool} {w : List α}
    (hw : AlternatesFrom direction b w) :
    w.IsChain (fun a c => direction a ≠ direction c) := by
  induction w generalizing b with
  | nil => exact .nil
  | cons a w ih =>
    cases w with
    | nil => exact .singleton _
    | cons c w =>
      apply List.IsChain.cons_cons
      · have ha := hw.1
        have hc := hw.2.1
        rw [ha, hc]
        cases b <;> decide
      · exact ih hw.2

private theorem isChain_and {r s : α → α → Prop} {w : List α}
    (hr : w.IsChain r) (hs : w.IsChain s) :
    w.IsChain (fun a b => r a b ∧ s a b) := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    cases w with
    | nil => exact .singleton _
    | cons b w =>
      rw [List.isChain_cons_cons] at hr hs ⊢
      exact ⟨⟨hr.1, hs.1⟩, ih hr.2 hs.2⟩

/-- Sorting angles nondecreasingly, with a single direction at every repeated
angle, gives strictly increasing angles within each crossing chain. -/
theorem crossings_strict_angles {β : Type*} [LinearOrder β]
    (direction : α → Bool) (angle : α → β) (k h : ℤ) (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b))
    (he : ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b) :
    (crossings direction k h w).IsChain (fun a b => angle a < angle b) := by
  have hsub := crossings_sublist direction k h w
  have hsorted := (hs.sublist hsub).isChain
  have halt := (crossings_alternatesFrom direction k h w).isChain
  exact (isChain_and hsorted halt).imp_of_mem_imp (by
    intro a b ha hb hab
    apply lt_of_le_of_ne hab.1
    intro hab'
    exact hab.2 (he a (hsub.subset ha) b (hsub.subset hb) hab'))

/-- Every letter is assigned to one chain exactly once. The identity is
stated for arbitrary additive weights, hence also preserves multiplicities. -/
theorem sum_crossings {M : Type*} [AddCommMonoid M]
    (direction : α → Bool) (f : α → M) (h : ℤ) (w : List α) (s : Finset ℤ)
    (hs : ∀ k, crossings direction k h w ≠ [] → k ∈ s) :
    ∑ k ∈ s, ((crossings direction k h w).map f).sum = (w.map f).sum := by
  induction w generalizing h with
  | nil => simp [crossings]
  | cons a w ih =>
    have he : edge direction h a ∈ s := by
      apply hs
      simp [crossings]
    have ht : ∀ k, crossings direction k (next direction h a) w ≠ [] → k ∈ s := by
      intro k hk
      apply hs k
      simp only [crossings]
      split_ifs
      · exact List.cons_ne_nil _ _
      · exact hk
    have hsplit : ∀ k ∈ s,
        ((crossings direction k h (a :: w)).map f).sum =
          (if edge direction h a = k then f a else 0) +
          ((crossings direction k (next direction h a) w).map f).sum := by
      intro k _
      simp only [crossings]
      split_ifs <;> simp
    calc
      _ = ∑ k ∈ s, ((if edge direction h a = k then f a else 0) +
          ((crossings direction k (next direction h a) w).map f).sum) :=
        Finset.sum_congr rfl hsplit
      _ = (∑ k ∈ s, if edge direction h a = k then f a else 0) +
          ∑ k ∈ s, ((crossings direction k (next direction h a) w).map f).sum :=
        Finset.sum_add_distrib
      _ = f a + (w.map f).sum := by rw [ih _ ht]; simp [eq_comm, he]
      _ = _ := by simp

/-- The exact partition identity, over precisely the nonempty chains. -/
theorem sum_chainEdges {M : Type*} [AddCommMonoid M]
    (direction : α → Bool) (f : α → M) (w : List α) :
    ∑ k ∈ chainEdges direction w, ((crossings direction k 0 w).map f).sum =
      (w.map f).sum := by
  apply sum_crossings
  intro k hk
  exact (mem_chainEdges direction w k).2 hk

/-- The total first endpoint multiplicity of the completed chains is `H⁺+3H⁻`. -/
theorem chain_codefect_sum (direction : α → Bool) (w : List α) :
    ∑ k ∈ chainEdges direction w, (if k < 0 then (3 : ℤ) else 1) =
      high direction 0 w - 3 * low direction 0 w := by
  have hl := low_le_start direction 0 w
  have hh := start_le_high direction 0 w
  have hd : Disjoint (Finset.Ico (low direction 0 w) 0)
      (Finset.Ico 0 (high direction 0 w)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    simp only [Finset.mem_Ico] at hk hk'
    omega
  rw [chainEdges, ← Finset.Ico_union_Ico_eq_Ico hl hh, Finset.sum_union hd]
  have hn : ∑ k ∈ Finset.Ico (low direction 0 w) 0,
      (if k < 0 then (3 : ℤ) else 1) =
      ((Finset.Ico (low direction 0 w) 0).card : ℤ) * 3 := by
    calc
      _ = ∑ _k ∈ Finset.Ico (low direction 0 w) 0, (3 : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Ico] at hk
        simp [hk.2]
      _ = _ := by simp
  have hp : ∑ k ∈ Finset.Ico 0 (high direction 0 w),
      (if k < 0 then (3 : ℤ) else 1) =
      ((Finset.Ico 0 (high direction 0 w)).card : ℤ) := by
    calc
      _ = ∑ _k ∈ Finset.Ico 0 (high direction 0 w), (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_Ico] at hk
        simp [not_lt.mpr hk.1]
      _ = _ := by simp
  rw [hn, hp, Int.card_Ico_of_le _ _ hl, Int.card_Ico_of_le _ _ hh]
  omega

/-- The dimension count in `prop:construction`, before identifying letters
with the roots of the two core polynomials. -/
theorem level_crossing_dimension (direction : α → Bool) (w : List α) (degP : ℤ) :
    degP + (∑ k ∈ chainEdges direction w, (if k < 0 then (3 : ℤ) else 1)) =
      degP + high direction 0 w + 3 * (-low direction 0 w) := by
  rw [chain_codefect_sum]
  omega

/-- A walk confined to one unit edge puts its entire word in that chain. -/
theorem crossings_eq_self_of_bounds (direction : α → Bool) (k h : ℤ) (w : List α)
    (hl : k ≤ low direction h w) (hh : high direction h w ≤ k + 1) :
    crossings direction k h w = w := by
  induction w generalizing h with
  | nil => rfl
  | cons a w ih =>
    simp only [low, le_min_iff, high, max_le_iff] at hl hh
    have hnl := (low_le_start direction (next direction h a) w).trans' hl.2
    have hnh := (start_le_high direction (next direction h a) w).trans hh.2
    have he : edge direction h a = k := by
      cases hd : direction a <;>
        simp only [edge, next, increment, hd, Bool.false_eq_true, if_false, if_true] at * <;>
        omega
    simp only [crossings, he, if_true]
    rw [ih _ hl.2 hh.2]

/-- Bounds for an alternating walk: it oscillates on a single unit edge. -/
theorem alternating_bounds (direction : α → Bool) (h : ℤ) (b : Bool) (w : List α)
    (ha : AlternatesFrom direction b w) :
    (if b then h else h - 1) ≤ low direction h w ∧
      high direction h w ≤ (if b then h + 1 else h) := by
  induction w generalizing h b with
  | nil => cases b <;> simp [low, high]
  | cons a w ih =>
    have ht := ih (next direction h a) (!b) ha.2
    have hd := ha.1
    cases b <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true,
        low, high, next, increment, hd] at * <;>
      omega

/-- Range one is exactly nonempty alternation, as asserted after `def:height`. -/
theorem range_eq_one_iff (direction : α → Bool) (w : List α) :
    high direction 0 w - low direction 0 w = 1 ↔
      w ≠ [] ∧ ∃ b, AlternatesFrom direction b w := by
  constructor
  · intro hr
    have hw : w ≠ [] := by intro he; simp [he, low, high] at hr
    refine ⟨hw, decide (0 ≤ low direction 0 w), ?_⟩
    have hc := crossings_eq_self_of_bounds direction (low direction 0 w) 0 w le_rfl
      (by omega)
    simpa only [hc] using crossings_alternatesFrom direction (low direction 0 w) 0 w
  · rintro ⟨hw, b, hb⟩
    have bounds := alternating_bounds direction 0 b w hb
    have hl := low_le_start direction 0 w
    have hh := start_le_high direction 0 w
    have hstrict : low direction 0 w < high direction 0 w := by
      cases w with
      | nil => exact False.elim (hw rfl)
      | cons a w =>
        have hl' := low_le_start direction (next direction 0 a) w
        have hh' := start_le_high direction (next direction 0 a) w
        simp only [low, high]
        cases hd : direction a <;>
          simp only [next, increment, hd, Bool.false_eq_true, if_false, if_true] at * <;>
          omega
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at bounds <;> omega

/-- A nonempty alternating word has precisely the two expected extrema. -/
theorem alternating_extrema (direction : α → Bool) (h : ℤ) (b : Bool) (w : List α)
    (hne : w ≠ []) (ha : AlternatesFrom direction b w) :
    low direction h w = (if b then h else h - 1) ∧
      high direction h w = (if b then h + 1 else h) := by
  have hb := alternating_bounds direction h b w ha
  have hl := low_le_start direction h w
  have hh := start_le_high direction h w
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons a w =>
    have hl' := low_le_start direction (next direction h a) w
    have hh' := start_le_high direction (next direction h a) w
    have hd := ha.1
    cases b <;>
      simp only [low, high, next, increment, hd, Bool.false_eq_true, if_false, if_true] at * <;>
      constructor <;> omega

end HGM.Height
