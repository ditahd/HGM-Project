import HGM.Monoid.Heights.Profile

/-! Single-block cost calculations of `lem:psi(b)`, using the actual prefix
height profile of its alternating root word. -/

namespace HGM.Height

variable {α : Type*}

/-- The word of any nonempty alternating block has cost zero with its
prescribed first endpoint multiplicity 1 (starts `a`) or 3 (starts `b`). -/
theorem alternating_word_cost (direction : α → Bool) (b : Bool) (w : List α)
    (hne : w ≠ []) (ha : AlternatesFrom direction b w) :
    (heightProfile direction 0 w).psi (if b then 1 else 3) = 0 := by
  obtain ⟨hl, hh⟩ := alternating_extrema direction 0 b w hne ha
  rw [heightProfile_psi, hl, hh]
  cases b <;> decide

/-- The exceptional empty block `L³` has cost `-3`. -/
theorem empty_block_cost (direction : α → Bool) :
    (heightProfile direction 0 []).psi 3 = -3 := by
  simp [heightProfile_psi, low, high]

/-- Every chain in the construction has cost zero after completion. -/
theorem crossing_word_cost (direction : α → Bool) (w : List α)
    (k : ℤ) (hk : k ∈ chainEdges direction w) :
    (heightProfile direction 0 (crossings direction k 0 w)).psi
      (if k < 0 then 3 else 1) = 0 := by
  have hc := alternating_word_cost direction (decide (0 ≤ k))
    (crossings direction k 0 w) ((mem_chainEdges direction w k).1 hk)
    (crossings_alternatesFrom direction k 0 w)
  by_cases h : k < 0
  · simpa [h, show ¬ 0 ≤ k by omega] using hc
  · simpa [h, show 0 ≤ k by omega] using hc

end HGM.Height
