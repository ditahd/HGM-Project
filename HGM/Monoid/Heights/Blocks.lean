import HGM.Monoid.Heights.Basic
import HGM.Core.Blocks.Basic
import Mathlib.Data.List.Pairwise

/-! Completion of a strictly increasing alternating angle chain to the exact
`AngleBlock` data of `eq:blocks-fg`. -/

noncomputable section

namespace HGM.Height

/-- Pair up a chain starting with an `a`; append `b=π` to an unmatched `a`. -/
def pairUp : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [a] => [(a, Real.pi)]
  | a :: b :: w => (a, b) :: pairUp w

/-- Add `a=0` when the chain starts with `b`, and pair the rest. -/
def complete (startsUp : Bool) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | a :: w => if startsUp then pairUp (a :: w) else (0, a) :: pairUp w

theorem pairUp_fst_mem {w : List ℝ} {p : ℝ × ℝ} (hp : p ∈ pairUp w) :
    p.1 ∈ w := by
  induction w using pairUp.induct with
  | case1 => simp [pairUp] at hp
  | case2 a =>
    simp only [pairUp, List.mem_singleton] at hp
    subst p
    simp
  | case3 a b w ih =>
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hp))

/-- Adjacent pairs in the completion are strictly separated. -/
theorem pairUp_pairwise {w : List ℝ} (hw : w.Pairwise (· < ·)) :
    (pairUp w).Pairwise (fun p q => p.2 < q.1) := by
  induction w using pairUp.induct with
  | case1 => simp [pairUp]
  | case2 a => simp [pairUp]
  | case3 a b w ih =>
    simp only [List.pairwise_cons] at hw
    simp only [pairUp, List.pairwise_cons]
    constructor
    · intro p hp
      exact hw.2.1 _ (pairUp_fst_mem hp)
    · exact ih hw.2.2

/-- Every completed pair satisfies `0 ≤ a < b ≤ π`. -/
theorem pairUp_bounds {w : List ℝ}
    (hw : w.Pairwise (· < ·))
    (hb : ∀ a ∈ w, 0 < a ∧ a < Real.pi) :
    ∀ p ∈ pairUp w, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi := by
  induction w using pairUp.induct with
  | case1 => simp [pairUp]
  | case2 a =>
    intro p hp
    have ha := hb a (by simp)
    simp only [pairUp, List.mem_singleton] at hp
    subst p
    exact ⟨ha.1.le, ha.2, le_rfl⟩
  | case3 a b w ih =>
    simp only [List.pairwise_cons] at hw
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    intro p hp
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨ha.1.le, hw.1 b (by simp), hb'.2.le⟩
    · exact ih hw.2.2 (fun x hx => hb x (by simp [hx])) p hp

@[simp] theorem pairUp_eq_nil_iff (w : List ℝ) : pairUp w = [] ↔ w = [] := by
  cases w with
  | nil => simp [pairUp]
  | cons a w => cases w <;> simp [pairUp]

@[simp] theorem complete_eq_nil_iff (b : Bool) (w : List ℝ) :
    complete b w = [] ↔ w = [] := by
  cases w with
  | nil => simp [complete]
  | cons a w => cases b <;> simp [complete]

theorem complete_pairwise (b : Bool) {w : List ℝ} (hw : w.Pairwise (· < ·)) :
    (complete b w).Pairwise (fun p q => p.2 < q.1) := by
  cases w with
  | nil => simp [complete]
  | cons a w =>
    have hw' := List.pairwise_cons.mp hw
    cases b with
    | true => simpa [complete] using pairUp_pairwise hw
    | false =>
      simp only [complete, Bool.false_eq_true, if_false, List.pairwise_cons]
      exact ⟨fun p hp => hw'.1 p.1 (pairUp_fst_mem hp), pairUp_pairwise hw'.2⟩

theorem complete_bounds (b : Bool) {w : List ℝ}
    (hw : w.Pairwise (· < ·))
    (hb : ∀ a ∈ w, 0 < a ∧ a < Real.pi) :
    ∀ p ∈ complete b w, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi := by
  cases w with
  | nil => simp [complete]
  | cons a w =>
    have hw' := List.pairwise_cons.mp hw
    cases b with
    | true => simpa [complete] using pairUp_bounds hw hb
    | false =>
      intro p hp
      simp only [complete, Bool.false_eq_true, if_false, List.mem_cons] at hp
      rcases hp with rfl | hp
      · have ha := hb a (by simp)
        exact ⟨le_rfl, ha.1, ha.2.le⟩
      · exact pairUp_bounds hw'.2 (fun x hx => hb x (by simp [hx])) p hp

/-- Finite strictly ordered pair data give the manuscript's `AngleBlock`. -/
def angleBlockOfPairs (ps : List (ℝ × ℝ)) (hne : ps ≠ [])
    (hp : ps.Pairwise (fun p q => p.2 < q.1))
    (hb : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi) :
    Blocks.AngleBlock ps.length where
  nonempty := by cases ps <;> simp_all
  a i := (ps.get i).1
  b i := (ps.get i).2
  a_nonneg i := (hb _ (List.get_mem _ _)).1
  a_lt_b i := (hb _ (List.get_mem _ _)).2.1
  b_le_pi i := (hb _ (List.get_mem _ _)).2.2
  alternating _i _j hij := hp.rel_get_of_lt hij

/-- Every nonempty strict angle chain in `(0,π)` can be completed, using
exactly the endpoints prescribed in `prop:construction`. -/
def completeAngleBlock (b : Bool) (w : List ℝ) (hne : w ≠ [])
    (hw : w.Pairwise (· < ·))
    (hb : ∀ a ∈ w, 0 < a ∧ a < Real.pi) :
    Blocks.AngleBlock (complete b w).length :=
  angleBlockOfPairs (complete b w) (by simpa using hne)
    (complete_pairwise b hw) (complete_bounds b hw hb)

/-- Delete exactly the endpoint letters introduced by completion. -/
def interiorWord (ps : List (ℝ × ℝ)) : List (Bool × ℝ) :=
  ps.flatMap fun p => (if p.1 = 0 then [] else [(true, p.1)]) ++
    (if p.2 = Real.pi then [] else [(false, p.2)])

/-- The alternating colored word with a specified first direction. -/
def colorize : Bool → List ℝ → List (Bool × ℝ)
  | _, [] => []
  | b, a :: w => (b, a) :: colorize (!b) w

theorem pairUp_interiorWord (w : List ℝ)
    (hb : ∀ a ∈ w, 0 < a ∧ a < Real.pi) :
    interiorWord (pairUp w) = colorize true w := by
  induction w using pairUp.induct with
  | case1 => simp [pairUp, interiorWord, colorize]
  | case2 a =>
    have ha := hb a (by simp)
    simp [pairUp, interiorWord, colorize, ne_of_gt ha.1]
  | case3 a b w ih =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have ht := ih (fun x hx => hb x (by simp [hx]))
    simp only [pairUp, interiorWord, List.flatMap_cons,
      if_neg (ne_of_gt ha.1), if_neg (ne_of_lt hb'.2), List.singleton_append, colorize, Bool.not_true, Bool.not_false]
    exact congrArg (fun z => (true, a) :: (false, b) :: z) ht

/-- Completion changes only endpoint endpoint multiplicities: its interior colored word is
exactly the original alternating chain. -/
theorem complete_interiorWord (b : Bool) (w : List ℝ)
    (hb : ∀ a ∈ w, 0 < a ∧ a < Real.pi) :
    interiorWord (complete b w) = colorize b w := by
  cases w with
  | nil => simp [complete, interiorWord, colorize]
  | cons a w =>
    cases b with
    | true => simpa [complete] using pairUp_interiorWord (a :: w) hb
    | false =>
      have ha := hb a (by simp)
      have ht := pairUp_interiorWord w (fun x hx => hb x (by simp [hx]))
      simpa [complete, interiorWord, colorize, ne_of_lt ha.2] using
        congrArg (fun z => (false, a) :: z) ht

/-- Relating arbitrary original letters to their canonical colored angle word. -/
theorem colorize_eq_map {α : Type*} (direction : α → Bool) (angle : α → ℝ)
    (b : Bool) (w : List α) (ha : AlternatesFrom direction b w) :
    colorize b (w.map angle) = w.map (fun a => (direction a, angle a)) := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, colorize]
    rw [ha.1, ih (!b) ha.2]

/-- For a crossing chain, completion preserves every original angle and its
color, with no added interior roots. -/
theorem crossing_completion_preserves_letters {α : Type*}
    (direction : α → Bool) (angle : α → ℝ) (k h : ℤ) (w : List α)
    (hb : ∀ a ∈ w, 0 < angle a ∧ angle a < Real.pi) :
    interiorWord (complete (decide (h ≤ k)) ((crossings direction k h w).map angle)) =
      (crossings direction k h w).map (fun a => (direction a, angle a)) := by
  rw [complete_interiorWord]
  · exact colorize_eq_map direction angle _ _ (crossings_alternatesFrom direction k h w)
  · intro θ hθ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hθ
    exact hb a ((crossings_sublist direction k h w).subset ha)

/-- The completed block attached to any nonempty level-crossing chain. -/
def crossingAngleBlock {α : Type*} (direction : α → Bool) (angle : α → ℝ)
    (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b))
    (he : ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b)
    (hb : ∀ a ∈ w, 0 < angle a ∧ angle a < Real.pi)
    (k : ℤ) (hk : k ∈ chainEdges direction w) :
    Blocks.AngleBlock
      (complete (decide (0 ≤ k)) ((crossings direction k 0 w).map angle)).length := by
  apply completeAngleBlock
  · intro hnil
    exact ((mem_chainEdges direction w k).1 hk) (List.map_eq_nil_iff.mp hnil)
  · exact List.IsChain.pairwise ((List.isChain_map angle).2
      (crossings_strict_angles direction angle k 0 w hs he))
  · intro θ hθ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hθ
    exact hb a ((crossings_sublist direction k 0 w).subset ha)

/-- All completed blocks together preserve precisely the original colored
root multiset. Arbitrary additive weights include multiplicity counts. -/
theorem sum_completed_letters {α M : Type*} [AddCommMonoid M]
    (direction : α → Bool) (angle : α → ℝ) (f : Bool × ℝ → M) (w : List α)
    (hb : ∀ a ∈ w, 0 < angle a ∧ angle a < Real.pi) :
    (∑ k ∈ chainEdges direction w,
      ((interiorWord (complete (decide (0 ≤ k))
        ((crossings direction k 0 w).map angle))).map f).sum) =
      (w.map (fun a => f (direction a, angle a))).sum := by
  simp only [crossing_completion_preserves_letters direction angle _ _ w hb, List.map_map]
  exact sum_chainEdges direction (fun a => f (direction a, angle a)) w

end HGM.Height
