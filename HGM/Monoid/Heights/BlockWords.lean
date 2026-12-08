import HGM.Monoid.Heights.Blocks
import HGM.Monoid.Heights.BlockCost
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Flatten

/-! The interior colored root word of an actual angle block. Endpoint roots
are deleted exactly as prescribed by the manuscript, preserving strict angle
order and alternating colors. -/

noncomputable section

namespace HGM.Height

/-- The complete colored word, before the optional endpoint deletions. -/
def fullPairWord (ps : List (ℝ × ℝ)) : List (Bool × ℝ) :=
  ps.flatMap fun p => [(true, p.1), (false, p.2)]

lemma mem_fullPairWord {ps : List (ℝ × ℝ)} {l : Bool × ℝ} :
    l ∈ fullPairWord ps ↔ ∃ p ∈ ps, l = (true, p.1) ∨ l = (false, p.2) := by
  simp [fullPairWord, List.mem_flatMap, and_or_left]

/-- Deleting endpoint letters gives a subsequence of the complete word. -/
theorem interiorWord_sublist_fullPairWord (ps : List (ℝ × ℝ)) :
    List.Sublist (interiorWord ps) (fullPairWord ps) := by
  unfold interiorWord fullPairWord
  apply List.Sublist.flatMap_right
  intro p _
  split_ifs <;> simp

lemma fullPairWord_pairwise {ps : List (ℝ × ℝ)}
    (hp : ps.Pairwise (fun p q => p.2 < q.1))
    (hab : ∀ p ∈ ps, p.1 < p.2) :
    (fullPairWord ps).Pairwise (fun l k => l.2 < k.2) := by
  induction ps with
  | nil => simp [fullPairWord]
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    have hi := ih htail (fun q hq => hab q (List.mem_cons_of_mem _ hq))
    have hcross (l : Bool × ℝ) (hl : l ∈ fullPairWord ps) : p.2 < l.2 := by
      obtain ⟨q, hq, rfl | rfl⟩ := mem_fullPairWord.mp hl
      · exact hhead q hq
      · exact (hhead q hq).trans (hab q (List.mem_cons_of_mem _ hq))
    change ((true, p.1) :: (false, p.2) :: fullPairWord ps).Pairwise _
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, hcross, hi⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hab p (by simp)
    · exact (hab p (by simp)).trans (hcross l hl)

/-- Strict angle order survives both endpoint deletions. -/
theorem interiorWord_pairwise {ps : List (ℝ × ℝ)}
    (hp : ps.Pairwise (fun p q => p.2 < q.1))
    (hab : ∀ p ∈ ps, p.1 < p.2) :
    (interiorWord ps).Pairwise (fun l k => l.2 < k.2) :=
  (fullPairWord_pairwise hp hab).sublist (interiorWord_sublist_fullPairWord ps)

lemma mem_interiorWord {ps : List (ℝ × ℝ)} {l : Bool × ℝ} :
    l ∈ interiorWord ps ↔ ∃ p ∈ ps,
      (p.1 ≠ 0 ∧ l = (true, p.1)) ∨ (p.2 ≠ Real.pi ∧ l = (false, p.2)) := by
  simp [interiorWord, List.mem_flatMap, and_or_left, eq_comm]

/-- Every undeleted letter lies in the open angle interval. -/
theorem interiorWord_bounds {ps : List (ℝ × ℝ)}
    (hb : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi)
    {l : Bool × ℝ} (hl : l ∈ interiorWord ps) : 0 < l.2 ∧ l.2 < Real.pi := by
  obtain ⟨p, hp, ⟨ha0, rfl⟩ | ⟨hbπ, rfl⟩⟩ := mem_interiorWord.mp hl
  · obtain ⟨h0, hab, hπ⟩ := hb p hp
    exact ⟨lt_of_le_of_ne h0 (Ne.symm ha0), hab.trans_le hπ⟩
  · obtain ⟨h0, hab, hπ⟩ := hb p hp
    exact ⟨h0.trans_lt hab, lt_of_le_of_ne hπ hbπ⟩

private lemma tail_eq_nil_of_b_eq_pi {p : ℝ × ℝ} {ps : List (ℝ × ℝ)}
    (hp : (p :: ps).Pairwise (fun p q => p.2 < q.1))
    (hb : ∀ q ∈ p :: ps, q.1 < q.2 ∧ q.2 ≤ Real.pi)
    (hπ : p.2 = Real.pi) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    have hs := (List.pairwise_cons.mp hp).1 q (by simp)
    have hq := hb q (by simp)
    exfalso
    linarith

/-- If no first endpoint is present, the interior word starts upward. The
possible final endpoint deletes only its last downward letter. -/
theorem interiorWord_alternates_true {ps : List (ℝ × ℝ)}
    (hp : ps.Pairwise (fun p q => p.2 < q.1))
    (hb : ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi) :
    AlternatesFrom Prod.fst true (interiorWord ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨h0, hab, hπ⟩ := hb p (by simp)
    by_cases he : p.2 = Real.pi
    · have ht := tail_eq_nil_of_b_eq_pi hp
        (fun q hq => ⟨(hb q hq).2.1, (hb q hq).2.2⟩) he
      simp [interiorWord, ht, he, ne_of_gt h0, AlternatesFrom]
    · have hi := ih (List.pairwise_cons.mp hp).2
        (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      simpa [interiorWord, he, ne_of_gt h0, AlternatesFrom] using hi

/-- The first endpoint deletion switches the initial color; the final
endpoint deletion does not affect any preceding color. -/
theorem interiorWord_cons_alternates (p : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (hp : (p :: ps).Pairwise (fun p q => p.2 < q.1))
    (hb : ∀ q ∈ p :: ps, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ Real.pi) :
    AlternatesFrom Prod.fst (decide (p.1 ≠ 0)) (interiorWord (p :: ps)) := by
  have htpos (q : ℝ × ℝ) (hq : q ∈ ps) : 0 < q.1 :=
    ((hb p (by simp)).1.trans_lt (hb p (by simp)).2.1).trans
      ((List.pairwise_cons.mp hp).1 q hq)
  by_cases h0 : p.1 = 0
  · by_cases hπ : p.2 = Real.pi
    · have ht := tail_eq_nil_of_b_eq_pi hp
        (fun q hq => ⟨(hb q hq).2.1, (hb q hq).2.2⟩) hπ
      simp [interiorWord, ht, h0, hπ, AlternatesFrom]
    · have hi := interiorWord_alternates_true (List.pairwise_cons.mp hp).2
        (fun q hq => ⟨htpos q hq, (hb q (List.mem_cons_of_mem _ hq)).2⟩)
      simpa [interiorWord, h0, hπ, AlternatesFrom] using hi
  · have hi := interiorWord_alternates_true hp (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨lt_of_le_of_ne (hb q (by simp)).1 (Ne.symm h0), (hb q (by simp)).2⟩
      · exact ⟨htpos q hq, (hb q (List.mem_cons_of_mem _ hq)).2⟩)
    simpa [h0] using hi

/-- The interior word is empty exactly when every pair consists of the two
endpoints. Separation will force such a list to have at most one pair. -/
theorem interiorWord_eq_nil_iff (ps : List (ℝ × ℝ)) :
    interiorWord ps = [] ↔ ∀ p ∈ ps, p.1 = 0 ∧ p.2 = Real.pi := by
  induction ps with
  | nil => simp [interiorWord]
  | cons p ps ih =>
    simp only [interiorWord, List.flatMap_cons, List.append_eq_nil_iff] at ih ⊢
    split_ifs <;> simp_all

/-- Deletion removes exactly an initial-color zero or a final-color π; the
angle-block inequalities below force these to be the two extreme letters. -/
theorem interiorWord_eq_filter_endpoints (ps : List (ℝ × ℝ)) :
    interiorWord ps = (fullPairWord ps).filter
      (fun l => decide (l ≠ (true, 0) ∧ l ≠ (false, Real.pi))) := by
  unfold interiorWord fullPairWord
  rw [List.filter_flatMap]
  apply congrArg (fun f : (ℝ × ℝ) → List (Bool × ℝ) => ps.flatMap f)
  funext p
  by_cases h0 : p.1 = 0 <;> by_cases hπ : p.2 = Real.pi <;> simp [h0, hπ]

end HGM.Height

namespace HGM.Blocks.AngleBlock

open HGM.Height

variable {s : ℕ} (B : HGM.Blocks.AngleBlock s)

/-- The ordered pair list underlying an angle block. -/
def pairs : List (ℝ × ℝ) := List.ofFn fun i : Fin s => (B.a i, B.b i)

/-- The literal colored interior-root word of the angle block. -/
def word : List (Bool × ℝ) := interiorWord B.pairs

@[simp] theorem pairs_length : B.pairs.length = s := by simp [pairs]

lemma pairs_pairwise : B.pairs.Pairwise (fun p q => p.2 < q.1) :=
  List.pairwise_ofFn.mpr (fun _ _ hij => B.alternating _ _ hij)

lemma pairs_bounds : ∀ p ∈ B.pairs, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ Real.pi := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨B.a_nonneg i, B.a_lt_b i, B.b_le_pi i⟩

/-- The actual block word is strictly increasing in angle. -/
theorem word_pairwise : B.word.Pairwise (fun l k => l.2 < k.2) :=
  interiorWord_pairwise B.pairs_pairwise (fun p hp => (B.pairs_bounds p hp).2.1)

/-- The non-strict sortedness hypothesis used by the angle-height bridge. -/
theorem word_pairwise_le : B.word.Pairwise (fun l k => l.2 ≤ k.2) :=
  B.word_pairwise.imp (fun h => h.le)

/-- Equal retained angles have the same color (indeed the strict word has no
repeated angle). This discharges the bridge's multiplicity-color condition. -/
theorem word_same_angle_direction {l k : Bool × ℝ} (hl : l ∈ B.word) (hk : k ∈ B.word)
    (he : l.2 = k.2) : l.1 = k.1 := by
  by_contra hc
  have hne : l ≠ k := fun h => hc (congrArg Prod.fst h)
  have hp : B.word.Pairwise (fun l k => l.2 ≠ k.2) :=
    B.word_pairwise.imp (fun h => ne_of_lt h)
  have hsymm : Symmetric (fun (l k : Bool × ℝ) => l.2 ≠ k.2) := by
    intro l k h
    exact h.symm
  exact (List.Pairwise.forall hsymm hp hl hk hne) he

/-- Every root retained in the block word has angle strictly between `0` and `π`. -/
theorem word_bounds {l : Bool × ℝ} (hl : l ∈ B.word) : 0 < l.2 ∧ l.2 < Real.pi :=
  interiorWord_bounds B.pairs_bounds hl

lemma pairs_ne_nil : B.pairs ≠ [] := by
  intro hnil
  have hh := congrArg List.length hnil
  simp only [B.pairs_length, List.length_nil] at hh
  have := B.nonempty
  omega

@[simp] theorem pairs_head : B.pairs.head B.pairs_ne_nil = (B.a B.first, B.b B.first) := by
  unfold pairs
  rw [List.head_ofFn]
  rfl

@[simp] theorem pairs_getLast : B.pairs.getLast B.pairs_ne_nil = (B.a B.last, B.b B.last) := by
  unfold pairs
  rw [List.getLast_ofFn]
  rfl

/-- The retained word starts upward exactly when the first `a` is not the
zero endpoint. The statement also holds for the empty exceptional block. -/
theorem word_alternates :
    AlternatesFrom Prod.fst (decide (B.a B.first ≠ 0)) B.word := by
  cases hps : B.pairs with
  | nil => exact False.elim (B.pairs_ne_nil hps)
  | cons p ps =>
    have hphead : p = (B.a B.first, B.b B.first) := by
      simpa only [hps, List.head_cons] using B.pairs_head
    have hp := B.pairs_pairwise
    have hb := B.pairs_bounds
    rw [hps] at hp hb
    have hh := interiorWord_cons_alternates p ps hp hb
    change AlternatesFrom Prod.fst (decide (B.a B.first ≠ 0)) (interiorWord B.pairs)
    rw [hps]
    simpa only [hphead] using hh

/-- The only empty interior word is the one-pair block with both endpoints,
namely the block representing `L³`. -/
theorem word_eq_nil_iff :
    B.word = [] ↔ s = 1 ∧ B.a B.first = 0 ∧ B.b B.last = Real.pi := by
  rw [word, interiorWord_eq_nil_iff]
  constructor
  · intro hh
    have hf := hh (B.a B.first, B.b B.first) (List.mem_ofFn.mpr ⟨B.first, rfl⟩)
    have hl := hh (B.a B.last, B.b B.last) (List.mem_ofFn.mpr ⟨B.last, rfl⟩)
    have hi := B.a_eq_zero_only_first hl.1
    have hs : s = 1 := by
      simp only [last_val] at hi
      have := B.nonempty
      omega
    exact ⟨hs, hf.1, hl.2⟩
  · rintro ⟨hs, h0, hπ⟩ p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    have hi : i = B.first := Fin.ext (by have := i.is_lt; simp only [first_val]; omega)
    have hi' : i = B.last := Fin.ext (by have := i.is_lt; simp only [last_val]; omega)
    exact ⟨by simpa only [hi] using h0, by simpa only [hi'] using hπ⟩

/-- The actual word is obtained by deleting exactly the optional two endpoint
letters from the strictly ordered full colored angle word. -/
theorem word_eq_filter_endpoints :
    B.word = (fullPairWord B.pairs).filter
      (fun l => decide (l ≠ (true, 0) ∧ l ≠ (false, Real.pi))) :=
  interiorWord_eq_filter_endpoints B.pairs

/-- Any deleted upward endpoint is the first pair. -/
theorem deleted_up_iff (i : Fin s) : B.a i = 0 ↔ i = B.first ∧ B.a B.first = 0 :=
  B.a_eq_zero_iff i

/-- Any deleted downward endpoint is the last pair. -/
theorem deleted_down_iff (i : Fin s) :
    B.b i = Real.pi ↔ i = B.last ∧ B.b B.last = Real.pi := B.b_eq_pi_iff i

/-- The literal alternating interior word has zero cost whenever nonempty. -/
theorem word_height_cost_of_nonempty (hne : B.word ≠ []) :
    (heightProfile Prod.fst 0 B.word).psi (if B.a B.first = 0 then 3 else 1) = 0 := by
  have hh := alternating_word_cost Prod.fst (decide (B.a B.first ≠ 0)) B.word hne
    B.word_alternates
  by_cases h0 : B.a B.first = 0 <;> simpa [h0] using hh

/-- The exact block-word cost of `lem:psi(b)`: the sole empty block has cost
`-3`, and every other block has cost zero. -/
theorem word_height_cost :
    (heightProfile Prod.fst 0 B.word).psi (if B.a B.first = 0 then 3 else 1) =
      if s = 1 ∧ B.a B.first = 0 ∧ B.b B.last = Real.pi then -3 else 0 := by
  by_cases hw : B.word = []
  · have he := B.word_eq_nil_iff.mp hw
    rw [if_pos he.2.1, if_pos he, hw]
    exact empty_block_cost (Prod.fst : Bool × ℝ → Bool)
  · have he : ¬ (s = 1 ∧ B.a B.first = 0 ∧ B.b B.last = Real.pi) :=
      fun h => hw (B.word_eq_nil_iff.mpr h)
    rw [if_neg he]
    exact B.word_height_cost_of_nonempty hw

end HGM.Blocks.AngleBlock
