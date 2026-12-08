import HGM.Monoid.Heights.Profile
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Pairwise

/-! # Cumulative angle heights and word extrema

The cumulative-angle profile takes whole equal-angle runs at once.  The
prefix walk may visit extra intermediate heights inside such a run, but
when equal angles carry the same letter these heights do not change its
extrema.
-/

noncomputable section

namespace HGM.Height

variable {α : Type*}

/-- The signed cumulative angle count of a root word. -/
def angleSum (angle : α → ℝ) (direction : α → Bool) (w : List α) (x : ℝ) : ℤ :=
  (w.map fun a => if angle a ≤ x then increment (direction a) else 0).sum

@[simp] theorem angleSum_nil (angle : α → ℝ) (direction : α → Bool) (x : ℝ) :
    angleSum angle direction [] x = 0 := rfl

@[simp] theorem angleSum_cons (angle : α → ℝ) (direction : α → Bool)
    (a : α) (w : List α) (x : ℝ) :
    angleSum angle direction (a :: w) x =
      (if angle a ≤ x then increment (direction a) else 0) +
        angleSum angle direction w x := rfl

private theorem angleSum_finite_range (angle : α → ℝ) (direction : α → Bool)
    (w : List α) : (Set.range (angleSum angle direction w)).Finite := by
  classical
  induction w with
  | nil => exact Set.finite_range_const
  | cons a w ih =>
    have hs : (Set.range fun x => if angle a ≤ x then increment (direction a) else 0).Finite :=
      Set.finite_range_ite Set.finite_range_const Set.finite_range_const
    apply (Set.Finite.image2 (· + ·) hs ih).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

/-- The cumulative angle profile with arbitrary initial height. -/
def angleProfile (angle : α → ℝ) (direction : α → Bool) (h : ℤ) (w : List α) :
    HeightCost.Profile ℝ where
  value x := h + angleSum angle direction w x
  finite_range := by
    apply ((angleSum_finite_range angle direction w).image (fun z => h + z)).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩

@[simp] theorem angleProfile_apply (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α) (x : ℝ) :
    angleProfile angle direction h w x = h + angleSum angle direction w x := rfl

/-- No letter contributes before every angle of the word. -/
theorem angleSum_eq_zero_of_all_gt (angle : α → ℝ) (direction : α → Bool)
    (w : List α) (x : ℝ) (hx : ∀ a ∈ w, x < angle a) :
    angleSum angle direction w x = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [angleSum_cons, if_neg (not_le.mpr (hx a (by simp))),
      ih (fun b hb => hx b (by simp [hb])), zero_add]

private theorem exists_below_angles (angle : α → ℝ) (w : List α) :
    ∃ x, ∀ a ∈ w, x < angle a := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨min (angle a - 1) x, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (min_le_left _ _).trans_lt (sub_lt_self _ zero_lt_one)
    · exact (min_le_right _ _).trans_lt (hx b hb)

/-- The initial height is attained by the cumulative-angle profile. -/
theorem angleProfile_start_mem_range (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α) : h ∈ Set.range (angleProfile angle direction h w).value := by
  obtain ⟨x, hx⟩ := exists_below_angles angle w
  refine ⟨x, ?_⟩
  simp only [angleProfile_apply, angleSum_eq_zero_of_all_gt angle direction w x hx, add_zero]

/-- Above its first angle, a word follows the tail walk at the next height. -/
theorem angleProfile_cons_ge (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (a : α) (w : List α) (x : ℝ) (hx : angle a ≤ x) :
    angleProfile angle direction h (a :: w) x =
      angleProfile angle direction (next direction h a) w x := by
  simp only [angleProfile_apply, angleSum_cons, if_pos hx, next]
  omega

/-- Below its first angle, a sorted word is still at its initial height. -/
theorem angleProfile_cons_lt (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (a : α) (w : List α) (x : ℝ) (hx : x < angle a)
    (hs : ∀ b ∈ w, angle a ≤ angle b) :
    angleProfile angle direction h (a :: w) x = h := by
  have hz := angleSum_eq_zero_of_all_gt angle direction w x
    (fun b hb => hx.trans_le (hs b hb))
  simp only [angleProfile_apply, angleSum_cons, if_neg (not_le.mpr hx), hz, add_zero]

/-- Every cumulative-angle height lies between the corresponding prefix-walk
extrema. This direction needs only nondecreasing angles. -/
theorem angleProfile_bounds (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b)) (x : ℝ) :
    low direction h w ≤ angleProfile angle direction h w x ∧
      angleProfile angle direction h w x ≤ high direction h w := by
  induction w generalizing h with
  | nil => simp [low, high]
  | cons a w ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    by_cases hx : angle a ≤ x
    · rw [angleProfile_cons_ge angle direction h a w x hx]
      obtain ⟨hl, hu⟩ := ih (next direction h a) htail
      exact ⟨(min_le_right _ _).trans hl, hu.trans (le_max_right _ _)⟩
    · rw [angleProfile_cons_lt angle direction h a w x (lt_of_not_ge hx) hhead]
      exact ⟨min_le_left _ _, le_max_left _ _⟩

private theorem angleSum_at_head_nonneg (angle : α → ℝ) (direction : α → Bool)
    (a : α) (w : List α) (hhead : ∀ b ∈ w, angle a ≤ angle b)
    (hcolor : ∀ b ∈ w, angle a = angle b → direction a = direction b)
    (ha : direction a = true) : 0 ≤ angleSum angle direction w (angle a) := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
  split_ifs with hba
  · have hdir := hcolor b hb (le_antisymm (hhead b hb) hba)
    rw [← hdir, ha]
    decide
  · exact le_rfl

private theorem angleSum_at_head_nonpos (angle : α → ℝ) (direction : α → Bool)
    (a : α) (w : List α) (hhead : ∀ b ∈ w, angle a ≤ angle b)
    (hcolor : ∀ b ∈ w, angle a = angle b → direction a = direction b)
    (ha : direction a = false) : angleSum angle direction w (angle a) ≤ 0 := by
  have hsum :
      (w.map fun b => if angle b ≤ angle a then increment (direction b) else 0).sum ≤
        (w.map fun _ => (0 : ℤ)).sum := by
    apply List.sum_le_sum
    intro b hb
    split_ifs with hba
    · have hdir := hcolor b hb (le_antisymm (hhead b hb) hba)
      rw [← hdir, ha]
      decide
    · exact le_rfl
  simpa only [List.map_const', List.sum_replicate, nsmul_zero] using hsum

/-- Whole equal-angle runs have the same extrema as all individual letter
prefixes, because each such run has a single direction. -/
theorem angleProfile_extrema (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b))
    (hc : ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b) :
    (angleProfile angle direction h w).lower = low direction h w ∧
      (angleProfile angle direction h w).upper = high direction h w := by
  induction w generalizing h with
  | nil =>
    constructor
    · apply le_antisymm
      · simpa only [angleProfile_apply, angleSum_nil, add_zero, low] using
          (angleProfile angle direction h []).lower_le_value 0
      · exact HeightCost.Profile.le_lower _ _ (by intro x; simp [low])
    · apply le_antisymm
      · exact HeightCost.Profile.upper_le _ _ (by intro x; simp [high])
      · simpa only [angleProfile_apply, angleSum_nil, add_zero, high] using
          (angleProfile angle direction h []).value_le_upper 0
  | cons a w ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hctail : ∀ b ∈ w, ∀ c ∈ w, angle b = angle c → direction b = direction c :=
      fun b hb c hc' => hc b (by simp [hb]) c (by simp [hc'])
    have hca : ∀ b ∈ w, angle a = angle b → direction a = direction b :=
      fun b hb => hc a (by simp) b (by simp [hb])
    obtain ⟨hl, hu⟩ := ih (next direction h a) htail hctail
    have hstart := angleProfile_start_mem_range angle direction h (a :: w)
    obtain ⟨x₀, hx₀⟩ := hstart
    have hstartlo : (angleProfile angle direction h (a :: w)).lower ≤ h := by
      exact ((angleProfile angle direction h (a :: w)).lower_le_value x₀).trans hx₀.le
    have hstarthi : h ≤ (angleProfile angle direction h (a :: w)).upper := by
      exact hx₀.ge.trans ((angleProfile angle direction h (a :: w)).value_le_upper x₀)
    constructor
    · apply le_antisymm
      · change (angleProfile angle direction h (a :: w)).lower ≤
          min h (low direction (next direction h a) w)
        apply le_min hstartlo
        obtain ⟨x, hx⟩ := (angleProfile angle direction (next direction h a) w).exists_lower
        by_cases hax : angle a ≤ x
        · have hv := (angleProfile angle direction h (a :: w)).lower_le_value x
          rw [angleProfile_cons_ge angle direction h a w x hax, hx, hl] at hv
          exact hv
        · have hz := angleSum_eq_zero_of_all_gt angle direction w x
            (fun b hb => (lt_of_not_ge hax).trans_le (hhead b hb))
          have hval : angleProfile angle direction (next direction h a) w x =
              next direction h a := by simp only [angleProfile_apply, hz, add_zero]
          have hlow : low direction (next direction h a) w = next direction h a := by
            rw [← hl, ← hx, hval]
          rw [hlow]
          cases ha : direction a
          · have hsum := angleSum_at_head_nonpos angle direction a w hhead hca ha
            have hv := (angleProfile angle direction h (a :: w)).lower_le_value (angle a)
            rw [angleProfile_cons_ge angle direction h a w (angle a) le_rfl,
              angleProfile_apply] at hv
            exact hv.trans (by omega)
          · have hn : next direction h a = h + 1 := by simp [next, increment, ha]
            rw [hn]
            omega
      · exact HeightCost.Profile.le_lower _ _
          (fun x => (angleProfile_bounds angle direction h (a :: w) hs x).1)
    · apply le_antisymm
      · exact HeightCost.Profile.upper_le _ _
          (fun x => (angleProfile_bounds angle direction h (a :: w) hs x).2)
      · change max h (high direction (next direction h a) w) ≤
          (angleProfile angle direction h (a :: w)).upper
        apply max_le hstarthi
        obtain ⟨x, hx⟩ := (angleProfile angle direction (next direction h a) w).exists_upper
        by_cases hax : angle a ≤ x
        · have hv := (angleProfile angle direction h (a :: w)).value_le_upper x
          rw [angleProfile_cons_ge angle direction h a w x hax, hx, hu] at hv
          exact hv
        · have hz := angleSum_eq_zero_of_all_gt angle direction w x
            (fun b hb => (lt_of_not_ge hax).trans_le (hhead b hb))
          have hval : angleProfile angle direction (next direction h a) w x =
              next direction h a := by simp only [angleProfile_apply, hz, add_zero]
          have hhigh : high direction (next direction h a) w = next direction h a := by
            rw [← hu, ← hx, hval]
          rw [hhigh]
          cases ha : direction a
          · have hn : next direction h a = h - 1 := by simp [next, increment, ha, sub_eq_add_neg]
            rw [hn]
            omega
          · have hsum := angleSum_at_head_nonneg angle direction a w hhead hca ha
            have hv := (angleProfile angle direction h (a :: w)).value_le_upper (angle a)
            rw [angleProfile_cons_ge angle direction h a w (angle a) le_rfl,
              angleProfile_apply] at hv
            exact (show next direction h a ≤
              next direction h a + angleSum angle direction w (angle a) by omega).trans hv

@[simp] theorem angleProfile_lower (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b))
    (hc : ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b) :
    (angleProfile angle direction h w).lower = low direction h w :=
  (angleProfile_extrema angle direction h w hs hc).1

@[simp] theorem angleProfile_upper (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b))
    (hc : ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b) :
    (angleProfile angle direction h w).upper = high direction h w :=
  (angleProfile_extrema angle direction h w hs hc).2

/-- The cumulative-angle cost equals the exact root-word cost. -/
theorem angleProfile_psi_eq_heightProfile_psi (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α)
    (hs : w.Pairwise (fun a b => angle a ≤ angle b))
    (hc : ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b)
    (kappa1 : ℤ) :
    (angleProfile angle direction h w).psi kappa1 =
      (heightProfile direction h w).psi kappa1 := by
  simp only [HeightCost.Profile.psi, angleProfile_upper angle direction h w hs hc,
    angleProfile_lower angle direction h w hs hc, heightProfile_upper, heightProfile_lower]


/-- Strictly ordered angles automatically satisfy the equal-angle color
condition, for an arbitrary assignment of directions. -/
theorem angle_color_of_pairwise_strict (angle : α → ℝ) (direction : α → Bool)
    (w : List α) (hs : w.Pairwise (fun a b => angle a < angle b)) :
    ∀ a ∈ w, ∀ b ∈ w, angle a = angle b → direction a = direction b := by
  have hp : w.Pairwise (fun a b => angle a = angle b → direction a = direction b) :=
    hs.imp (fun hab heq => ((ne_of_lt hab) heq).elim)
  have hall := List.Pairwise.forall_of_forall
    (R := fun a b => angle a = angle b → direction a = direction b)
    (fun a b h heq => (h heq.symm).symm) (fun a _ _ => rfl) hp
  intro a ha b hb
  exact hall ha hb

/-- Specialization useful for the strictly interlacing root word of a block. -/
theorem angleProfile_extrema_strict (angle : α → ℝ) (direction : α → Bool)
    (h : ℤ) (w : List α) (hs : w.Pairwise (fun a b => angle a < angle b)) :
    (angleProfile angle direction h w).lower = low direction h w ∧
      (angleProfile angle direction h w).upper = high direction h w :=
  angleProfile_extrema angle direction h w (hs.imp (fun hab => hab.le))
    (angle_color_of_pairwise_strict angle direction w hs)

end HGM.Height
