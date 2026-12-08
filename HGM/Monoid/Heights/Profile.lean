import HGM.Monoid.Heights.Basic
import HGM.Monoid.Heights.Cost

/-! # The finite height profile of a root word

This identifies the recursive walk extrema used for level crossings with
the finite-range extrema used to calculate block cost.
-/

noncomputable section

namespace HGM.Height

variable {α : Type*}

/-- All heights visited by the word, including the height before its first
letter. Equal-angle runs may be omitted later without changing their extrema. -/
def heightValues (direction : α → Bool) (h : ℤ) : List α → List ℤ
  | [] => [h]
  | a :: w => h :: heightValues direction (next direction h a) w

@[simp] theorem heightValues_length (direction : α → Bool) (h : ℤ) (w : List α) :
    (heightValues direction h w).length = w.length + 1 := by
  induction w generalizing h with
  | nil => rfl
  | cons a w ih => simp only [heightValues, List.length_cons, ih]

theorem heightValues_nonempty (direction : α → Bool) (h : ℤ) (w : List α) :
    heightValues direction h w ≠ [] := by
  cases w <;> simp [heightValues]

/-- Every listed height lies between the recursive walk extrema. -/
theorem heightValues_bounds (direction : α → Bool) (h : ℤ) (w : List α)
    {z : ℤ} (hz : z ∈ heightValues direction h w) :
    low direction h w ≤ z ∧ z ≤ high direction h w := by
  induction w generalizing h with
  | nil =>
    simp only [heightValues, List.mem_singleton] at hz
    subst z
    exact ⟨le_rfl, le_rfl⟩
  | cons a w ih =>
    simp only [heightValues, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · obtain ⟨hl, hu⟩ := ih (next direction h a) hz
      exact ⟨(min_le_right _ _).trans hl, hu.trans (le_max_right _ _)⟩

/-- The recursive lower bound is a height actually visited by the word. -/
theorem low_mem_heightValues (direction : α → Bool) (h : ℤ) (w : List α) :
    low direction h w ∈ heightValues direction h w := by
  induction w generalizing h with
  | nil => simp [heightValues, low]
  | cons a w ih =>
    simp only [heightValues, List.mem_cons, low]
    rcases le_total h (low direction (next direction h a) w) with hle | hle
    · exact Or.inl (min_eq_left hle)
    · exact Or.inr (by rw [min_eq_right hle]; exact ih _)

/-- The recursive upper bound is a height actually visited by the word. -/
theorem high_mem_heightValues (direction : α → Bool) (h : ℤ) (w : List α) :
    high direction h w ∈ heightValues direction h w := by
  induction w generalizing h with
  | nil => simp [heightValues, high]
  | cons a w ih =>
    simp only [heightValues, List.mem_cons, high]
    rcases le_total (high direction (next direction h a) w) h with hle | hle
    · exact Or.inl (max_eq_left hle)
    · exact Or.inr (by rw [max_eq_right hle]; exact ih _)

/-- The actual height profile, indexed by the `length + 1` word positions. -/
def heightProfile (direction : α → Bool) (h : ℤ) (w : List α) :
    HeightCost.Profile (Fin (w.length + 1)) :=
  HeightCost.Profile.ofFinite fun i =>
    (heightValues direction h w)[i.val]'(by
      rw [heightValues_length]
      exact i.isLt)

/-- The finite profile has exactly the values of the visited-height list. -/
theorem mem_range_heightProfile_iff (direction : α → Bool) (h : ℤ)
    (w : List α) (z : ℤ) :
    z ∈ Set.range (heightProfile direction h w).value ↔
      z ∈ heightValues direction h w := by
  constructor
  · rintro ⟨i, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i.val, by rw [heightValues_length]; exact i.isLt, rfl⟩
  · intro hz
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hz
    refine ⟨⟨i, by simpa using hi⟩, ?_⟩
    exact heq

/-- The finite-profile maximum is precisely the word maximum. -/
@[simp] theorem heightProfile_upper (direction : α → Bool) (h : ℤ) (w : List α) :
    (heightProfile direction h w).upper = high direction h w := by
  apply le_antisymm
  · apply HeightCost.Profile.upper_le
    intro i
    exact (heightValues_bounds direction h w
      ((mem_range_heightProfile_iff direction h w _).mp ⟨i, rfl⟩)).2
  · obtain ⟨i, hi⟩ := (mem_range_heightProfile_iff direction h w _).mpr
      (high_mem_heightValues direction h w)
    simpa [hi] using (heightProfile direction h w).value_le_upper i

/-- The finite-profile minimum is precisely the word minimum. -/
@[simp] theorem heightProfile_lower (direction : α → Bool) (h : ℤ) (w : List α) :
    (heightProfile direction h w).lower = low direction h w := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (mem_range_heightProfile_iff direction h w _).mpr
      (low_mem_heightValues direction h w)
    simpa [hi] using (heightProfile direction h w).lower_le_value i
  · apply HeightCost.Profile.le_lower
    intro i
    exact (heightValues_bounds direction h w
      ((mem_range_heightProfile_iff direction h w _).mp ⟨i, rfl⟩)).1

/-- The profile cost is the manuscript's word-extrema expression. -/
@[simp] theorem heightProfile_psi (direction : α → Bool) (h : ℤ) (w : List α)
    (kappa1 : ℤ) :
    (heightProfile direction h w).psi kappa1 =
      high direction h w - 3 * low direction h w - kappa1 := by
  simp only [HeightCost.Profile.psi, heightProfile_upper, heightProfile_lower]

/-- With `d = deg p + κ₁`, the word cost equals the threshold minus dimension. -/
theorem heightProfile_psi_eq_threshold_sub_dimension (direction : α → Bool)
    (w : List α) (degP kappa1 : ℤ) :
    (heightProfile direction 0 w).psi kappa1 =
      (degP + high direction 0 w + 3 * (-low direction 0 w)) -
        (degP + kappa1) := by
  rw [heightProfile_psi]
  omega

end HGM.Height
