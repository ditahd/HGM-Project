import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
# An explicit contractible open cover of the thrice-punctured sphere

The upper and lower regions overlap in three components, separated by the
two deleted points. This file establishes the actual open cover and
contractibility of its two members (used by the Seifert–van Kampen presentation
in `HGM.Extras.PuncturedSphere`).
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere

open Complex

def clearance (x : ℝ) : ℝ := min |x| |x - 1|

theorem clearance_nonneg (x : ℝ) : 0 ≤ clearance x :=
  le_min (abs_nonneg _) (abs_nonneg _)

@[fun_prop] theorem continuous_clearance : Continuous clearance := by unfold clearance; fun_prop

theorem clearance_eq_zero_iff (x : ℝ) : clearance x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    by_cases hx' : x = 1
    · exact Or.inr hx'
    have hp : 0 < clearance x :=
      lt_min (abs_pos.mpr hx) (abs_pos.mpr (sub_ne_zero.mpr hx'))
    rw [h] at hp
    exact False.elim (lt_irrefl 0 hp)
  · rintro (rfl | rfl) <;> norm_num [clearance]

def upperRegion : Set ℂ := {z | -clearance z.re < z.im}
def lowerRegion : Set ℂ := {z | z.im < clearance z.re}

theorem upperRegion_isOpen : IsOpen upperRegion := by
  exact isOpen_lt (continuous_clearance.comp continuous_re).neg continuous_im

theorem lowerRegion_isOpen : IsOpen lowerRegion := by
  exact isOpen_lt continuous_im (continuous_clearance.comp continuous_re)

theorem upperRegion_avoids {z : ℂ} (hz : z ∈ upperRegion) : z ≠ 0 ∧ z ≠ 1 := by
  constructor <;> intro h <;> subst z <;> simp [upperRegion, clearance] at hz

theorem lowerRegion_avoids {z : ℂ} (hz : z ∈ lowerRegion) : z ≠ 0 ∧ z ≠ 1 := by
  constructor <;> intro h <;> subst z <;> simp [lowerRegion, clearance] at hz

theorem regions_cover : upperRegion ∪ lowerRegion = {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
  ext z
  constructor
  · rintro (hz | hz)
    · exact upperRegion_avoids hz
    · exact lowerRegion_avoids hz
  · intro hz
    by_cases hu : z ∈ upperRegion
    · exact Or.inl hu
    right
    by_contra hv
    have hu' : z.im ≤ -clearance z.re := le_of_not_gt hu
    have hv' : clearance z.re ≤ z.im := le_of_not_gt hv
    have hd := clearance_nonneg z.re
    have hd0 : clearance z.re = 0 := by linarith
    have hy : z.im = 0 := by linarith
    rcases (clearance_eq_zero_iff z.re).mp hd0 with hx | hx
    · exact hz.1 (Complex.ext hx hy)
    · exact hz.2 (Complex.ext hx hy)

/-- Flattening an arbitrary continuous lower graph gives an explicit
homeomorphism to the upper half-plane. -/
def graphUpperHomeomorph (f : ℝ → ℝ) (hf : Continuous f) :
    {z : ℂ // f z.re < z.im} ≃ₜ {z : ℂ // 0 < z.im} where
  toFun z := ⟨z.1.re + (z.1.im - f z.1.re) * I, by
    simpa using sub_pos.mpr z.2⟩
  invFun w := ⟨w.1.re + (w.1.im + f w.1.re) * I, by
    simpa using (lt_add_of_pos_left (f w.1.re) w.2)⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  right_inv w := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

/-- The corresponding flattening for a region below a continuous graph. -/
def graphLowerHomeomorph (f : ℝ → ℝ) (hf : Continuous f) :
    {z : ℂ // z.im < f z.re} ≃ₜ {z : ℂ // 0 < z.im} where
  toFun z := ⟨z.1.re + (f z.1.re - z.1.im) * I, by
    simpa using sub_pos.mpr z.2⟩
  invFun w := ⟨w.1.re + (f w.1.re - w.1.im) * I, by
    simpa using (sub_lt_self (f w.1.re) w.2)⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  right_inv w := by
    apply Subtype.ext
    apply Complex.ext <;> simp
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

private theorem upperHalfPlane_contractible : ContractibleSpace {z : ℂ // 0 < z.im} :=
  (convex_halfSpace_im_gt 0).contractibleSpace ⟨I, by simp⟩

theorem upperRegion_contractible : ContractibleSpace upperRegion := by
  letI := upperHalfPlane_contractible
  exact (graphUpperHomeomorph (fun x => -clearance x) continuous_clearance.neg).contractibleSpace

theorem lowerRegion_contractible : ContractibleSpace lowerRegion := by
  letI := upperHalfPlane_contractible
  exact (graphLowerHomeomorph clearance continuous_clearance).contractibleSpace

def leftOverlap : Set ℂ := {z | z.re + z.im < 0 ∧ z.re - z.im < 0}
def middleOverlap : Set ℂ :=
  {z | 0 < z.re + z.im ∧ z.re + z.im < 1 ∧ 0 < z.re - z.im ∧ z.re - z.im < 1}
def rightOverlap : Set ℂ := {z | 1 < z.re + z.im ∧ 1 < z.re - z.im}

theorem leftOverlap_isOpen : IsOpen leftOverlap :=
  (isOpen_lt (continuous_re.add continuous_im) continuous_const).inter
    (isOpen_lt (continuous_re.sub continuous_im) continuous_const)

theorem middleOverlap_isOpen : IsOpen middleOverlap :=
  (isOpen_lt continuous_const (continuous_re.add continuous_im)).inter
    ((isOpen_lt (continuous_re.add continuous_im) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_re.sub continuous_im)).inter
        (isOpen_lt (continuous_re.sub continuous_im) continuous_const)))

theorem rightOverlap_isOpen : IsOpen rightOverlap :=
  (isOpen_lt continuous_const (continuous_re.add continuous_im)).inter
    (isOpen_lt continuous_const (continuous_re.sub continuous_im))

private theorem clearance_of_nonpos {x : ℝ} (hx : x ≤ 0) : clearance x = -x := by
  unfold clearance
  rw [abs_of_nonpos hx, abs_of_nonpos (show x - 1 ≤ 0 by linarith)]
  exact min_eq_left (by linarith)

private theorem clearance_of_one_le {x : ℝ} (hx : 1 ≤ x) : clearance x = x - 1 := by
  unfold clearance
  rw [abs_of_nonneg (show 0 ≤ x by linarith), abs_of_nonneg (sub_nonneg.mpr hx)]
  exact min_eq_right (by linarith)

private theorem clearance_of_between {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    clearance x = min x (1 - x) := by
  unfold clearance
  rw [abs_of_nonneg h₀, abs_of_nonpos (sub_nonpos.mpr h₁)]
  congr 1
  ring

/-- The actual overlap is a disjoint union of three nonempty convex regions. -/
theorem regions_inter : upperRegion ∩ lowerRegion =
    leftOverlap ∪ middleOverlap ∪ rightOverlap := by
  ext z
  constructor
  · rintro ⟨hu, hv⟩
    change -clearance z.re < z.im at hu
    change z.im < clearance z.re at hv
    by_cases h₀ : z.re < 0
    · left; left
      rw [clearance_of_nonpos h₀.le] at hu hv
      constructor <;> linarith
    by_cases h₁ : z.re < 1
    · left; right
      rw [clearance_of_between (le_of_not_gt h₀) h₁.le] at hu hv
      have hx : z.im < z.re := lt_of_lt_of_le hv (min_le_left _ _)
      have hx' : z.im < 1 - z.re := lt_of_lt_of_le hv (min_le_right _ _)
      have hn : -z.im < min z.re (1 - z.re) := by linarith
      have hn₀ := lt_of_lt_of_le hn (min_le_left _ _)
      have hn₁ := lt_of_lt_of_le hn (min_le_right _ _)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · right
      rw [clearance_of_one_le (le_of_not_gt h₁)] at hu hv
      constructor <;> linarith
  · rintro ((hz | hz) | hz)
    · rcases hz with ⟨h₀, h₁⟩
      have hx : z.re ≤ 0 := by linarith
      change -clearance z.re < z.im ∧ z.im < clearance z.re
      rw [clearance_of_nonpos hx]
      constructor <;> linarith
    · rcases hz with ⟨h₀, h₁, h₂, h₃⟩
      have hx₀ : 0 ≤ z.re := by linarith
      have hx₁ : z.re ≤ 1 := by linarith
      change -clearance z.re < z.im ∧ z.im < clearance z.re
      rw [clearance_of_between hx₀ hx₁]
      have hn : -z.im < min z.re (1 - z.re) := lt_min (by linarith) (by linarith)
      exact ⟨by linarith, lt_min (by linarith) (by linarith)⟩
    · rcases hz with ⟨h₀, h₁⟩
      have hx : 1 ≤ z.re := by linarith
      change -clearance z.re < z.im ∧ z.im < clearance z.re
      rw [clearance_of_one_le hx]
      constructor <;> linarith

theorem leftOverlap_convex : Convex ℝ leftOverlap :=
  (convex_halfSpace_lt (Complex.reLm + Complex.imLm).isLinear 0).inter
    (convex_halfSpace_lt (Complex.reLm - Complex.imLm).isLinear 0)

theorem middleOverlap_convex : Convex ℝ middleOverlap := by
  simpa only [middleOverlap, Set.inter_def, Set.mem_setOf_eq, and_assoc] using
    (((convex_halfSpace_gt (Complex.reLm + Complex.imLm).isLinear 0).inter
      (convex_halfSpace_lt (Complex.reLm + Complex.imLm).isLinear 1)).inter
      ((convex_halfSpace_gt (Complex.reLm - Complex.imLm).isLinear 0).inter
        (convex_halfSpace_lt (Complex.reLm - Complex.imLm).isLinear 1)))

theorem rightOverlap_convex : Convex ℝ rightOverlap :=
  (convex_halfSpace_gt (Complex.reLm + Complex.imLm).isLinear 1).inter
    (convex_halfSpace_gt (Complex.reLm - Complex.imLm).isLinear 1)

theorem leftOverlap_nonempty : leftOverlap.Nonempty := ⟨-1, by norm_num [leftOverlap]⟩
theorem middleOverlap_nonempty : middleOverlap.Nonempty := ⟨1 / 2, by norm_num [middleOverlap]⟩
theorem rightOverlap_nonempty : rightOverlap.Nonempty := ⟨2, by norm_num [rightOverlap]⟩

theorem leftOverlap_contractible : ContractibleSpace leftOverlap :=
  leftOverlap_convex.contractibleSpace leftOverlap_nonempty
theorem middleOverlap_contractible : ContractibleSpace middleOverlap :=
  middleOverlap_convex.contractibleSpace middleOverlap_nonempty
theorem rightOverlap_contractible : ContractibleSpace rightOverlap :=
  rightOverlap_convex.contractibleSpace rightOverlap_nonempty

theorem overlap_pairwise_disjoint :
    Disjoint leftOverlap middleOverlap ∧ Disjoint leftOverlap rightOverlap ∧
      Disjoint middleOverlap rightOverlap := by
  refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · intro z h₀ h₁
    exact (not_lt_of_gt h₀.1) h₁.1
  · intro z h₀ h₁
    have := h₀.1
    have := h₁.1
    linarith
  · intro z h₀ h₁
    exact (not_lt_of_gt h₀.2.1) h₁.1

end HGM.Extras.PuncturedSphere
