import HGM.Core.Blocks.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Symmetry in the signature converse

Reflection pairs of nonzero red roots have equal signs. Together with the
alternating signs on the initial odd zero-root block, this gives the two
possible near-extremal sign patterns in `lem:signature` without counting
positions of mirrored sign changes.
-/

noncomputable section
open scoped BigOperators

namespace HGM.SignatureSymmetry

/-- Reflection of the complete blue root multiset changes the cumulative count
from `n` to `d-n`, provided the angle is not a blue root. Repeated roots are
allowed and are counted by their indices. -/
theorem countBelow_reflect_add {d : ℕ} (g : Fin d → ℝ)
    (σ : Equiv.Perm (Fin d)) (hσ : ∀ k, g (σ k) = 2 * Real.pi - g k)
    (θ : ℝ) (hne : ∀ k, g k ≠ θ) :
    HGM.Blocks.countBelow g (2 * Real.pi - θ) + HGM.Blocks.countBelow g θ = d := by
  classical
  have hc (t : ℝ) : HGM.Blocks.countBelow g t =
      ∑ k : Fin d, if g k < t then (1 : ℕ) else 0 := by
    symm
    exact Finset.sum_boole _ _
  have hp : HGM.Blocks.countBelow g (2 * Real.pi - θ) =
      ∑ k : Fin d, if θ < g k then (1 : ℕ) else 0 := by
    rw [hc, ← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro k _
    rw [hσ]
    have hiff : (2 * Real.pi - g k < 2 * Real.pi - θ) ↔ θ < g k := by
      constructor <;> intro h <;> linarith
    simp only [hiff]
  rw [hp, hc, ← Finset.sum_add_distrib]
  calc
    (∑ k : Fin d, ((if θ < g k then 1 else 0) + (if g k < θ then 1 else 0))) =
        ∑ _k : Fin d, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_or_gt_of_ne (hne k) with hk | hk
      · simp [hk, not_lt.mpr hk.le]
      · simp [hk, not_lt.mpr hk.le]
    _ = d := by simp

theorem countBelow_reflect {d : ℕ} (g : Fin d → ℝ)
    (σ : Equiv.Perm (Fin d)) (hσ : ∀ k, g (σ k) = 2 * Real.pi - g k)
    (θ : ℝ) (hne : ∀ k, g k ≠ θ) :
    HGM.Blocks.countBelow g (2 * Real.pi - θ) = d - HGM.Blocks.countBelow g θ := by
  have := countBelow_reflect_add g σ hσ θ hne
  omega

/-- The reflected red root at position `d-i+1` has the same root sign as the
positive root at position `κ+i`, when the zero-root multiplicity `κ` is odd. -/
theorem rootSign_mirror {d κ i n : ℕ} (hκ : Odd κ) (hi : i ≤ d) (hn : n ≤ d) :
    HGM.Blocks.rootSign (d - i + 1) (d - n) = HGM.Blocks.rootSign (κ + i) n := by
  unfold HGM.Blocks.rootSign
  apply neg_one_pow_congr
  simp only [Nat.even_iff]
  obtain ⟨k, hk⟩ := hκ
  omega

/-- With an odd alternating initial block and all remaining signs paired,
the absolute sum `d-2` permits exactly the two hyperbolic-block sign patterns.
No distinctness of roots is assumed. -/
theorem symmetric_sign_classification {κ r : ℕ} (hκ : Odd κ) (hd : 3 ≤ κ + 2 * r)
    (signs : Fin r → ℤ) (hsigns : ∀ i, signs i = 1 ∨ signs i = -1)
    (habs : |(∑ j : Fin κ, HGM.Blocks.rootSign (j.val + 1) 0) + 2 * ∑ i, signs i| =
      ((κ + 2 * r : ℕ) : ℤ) - 2) :
    (κ = 1 ∧ ∀ i, signs i = 1) ∨ (κ = 3 ∧ ∀ i, signs i = -1) := by
  classical
  have hκpos : 1 ≤ κ := by obtain ⟨k, hk⟩ := hκ; omega
  have hκpos' : (1 : ℤ) ≤ κ := by exact_mod_cast hκpos
  have hd' : (3 : ℤ) ≤ (κ : ℤ) + 2 * r := by exact_mod_cast hd
  have hc : HGM.Blocks.positiveCount signs ≤ r := by
    have h := Finset.card_le_card (Finset.filter_subset (fun i : Fin r => signs i = 1)
      (Finset.univ : Finset (Fin r)))
    simpa [HGM.Blocks.positiveCount] using h
  have hc' : (HGM.Blocks.positiveCount signs : ℤ) ≤ r := by exact_mod_cast hc
  have hc0 : (0 : ℤ) ≤ HGM.Blocks.positiveCount signs := by
    exact_mod_cast (Nat.zero_le (HGM.Blocks.positiveCount signs))
  rw [HGM.Blocks.sum_rootSign_no_crossings,
    if_neg (Nat.not_even_iff_odd.mpr hκ),
    HGM.Blocks.sum_signs_eq_twice_positiveCount_sub signs hsigns] at habs
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at habs
  rcases (abs_eq (show (0 : ℤ) ≤ (κ : ℤ) + 2 * r - 2 by omega)).mp habs with hpos | hneg
  · have hk : κ = 1 := by omega
    have hcount : HGM.Blocks.positiveCount signs = r := by omega
    refine Or.inl ⟨hk, fun i => ?_⟩
    have hcard : (Finset.univ.filter fun j => signs j = 1).card =
        (Finset.univ : Finset (Fin r)).card := by simpa [HGM.Blocks.positiveCount] using hcount
    exact (Finset.card_filter_eq_iff.mp hcard) i (Finset.mem_univ _)
  · have hk : κ = 3 := by omega
    have hcount : HGM.Blocks.positiveCount signs = 0 := by omega
    refine Or.inr ⟨hk, fun i => ?_⟩
    apply (hsigns i).resolve_left
    have hcard : (Finset.univ.filter fun j => signs j = 1).card = 0 := hcount
    exact (Finset.card_filter_eq_zero_iff.mp hcard) i (Finset.mem_univ _)

/-- Degree balance eliminates all nonminimal odd gap counts in the converse.
The `r` excess variables are `y₀,...,yᵣ₋₁` in the manuscript, and the final
blue gap is `ηᵣ`. -/
theorem gap_excess_zero {κ₁ κ₂ r : ℕ} (hr : 1 ≤ r)
    (hκ₁ : κ₁ = 1 ∨ κ₁ = 3) (hκ₂ : 1 ≤ κ₂)
    (y : Fin r → ℕ) (η : ℕ)
    (hdegree : κ₁ + 2 * r = κ₂ +
      2 * ((κ₁ - 1) / 2 + (r - 1) + 2 * ∑ i, y i + η)) :
    (κ₂ = 1 ∨ κ₂ = 3) ∧ (∀ i, y i = 0) ∧ η = (3 - κ₂) / 2 := by
  have hbalance : 3 = κ₂ + 4 * (∑ i, y i) + 2 * η := by
    rcases hκ₁ with rfl | rfl <;> norm_num at hdegree <;> omega
  have hy : (∑ i, y i) = 0 := by omega
  have hyall : ∀ i, y i = 0 := fun i =>
    (Finset.sum_eq_zero_iff.mp hy) i (Finset.mem_univ i)
  exact ⟨by omega, hyall, by omega⟩

end HGM.SignatureSymmetry
