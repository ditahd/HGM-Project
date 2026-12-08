import HGM.Core.Signature.ComplexPerturb
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! # Sorted full-turn spectral parameters

The complete complex root multiset is transported by the normalized principal
argument and then sorted.  No distinct-root or real-coefficient hypothesis is
used, and every occurrence of the root `1` has angle `0`.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignatureAngles

open Polynomial
open HGM.SignaturePhases HGM.Core.ComplexSignaturePerturb

/-- The principal complex argument, normalized to turns in `[0,1)`. -/
def normalizedAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z / (2 * Real.pi)
  else Complex.arg z / (2 * Real.pi) + 1

@[simp] theorem normalizedAngle_one : normalizedAngle 1 = 0 := by
  simp [normalizedAngle]

theorem normalizedAngle_mem_Ico (z : ℂ) :
    0 ≤ normalizedAngle z ∧ normalizedAngle z < 1 := by
  have hp : 0 < (2 * Real.pi : ℝ) := Real.two_pi_pos
  unfold normalizedAngle
  split_ifs with harg
  · constructor
    · exact div_nonneg harg hp.le
    · apply (div_lt_one hp).mpr
      linarith [Complex.arg_le_pi z, Real.pi_pos]
  · have hn : Complex.arg z < 0 := lt_of_not_ge harg
    have hdiv : Complex.arg z / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hn hp
    have hlo : -1 < Complex.arg z / (2 * Real.pi) := by
      apply (lt_div_iff₀ hp).mpr
      linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    constructor <;> linarith

private theorem phase_two_pi : phase (2 * Real.pi) = 1 := by
  simpa only [phase, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_two_pi_mul_I

/-- Normalization by a whole turn preserves the actual unit-circle root. -/
theorem rootExp_normalizedAngle (z : ℂ) (hz : ‖z‖ = 1) :
    rootExp (normalizedAngle z) = z := by
  have harg : phase (Complex.arg z) = z := by
    simpa only [phase, hz, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I z
  have hcancel : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z :=
    mul_div_cancel₀ _ Real.two_pi_pos.ne'
  unfold normalizedAngle
  split_ifs
  · change phase (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = z
    rw [hcancel]
    exact harg
  · change phase (2 * Real.pi * (Complex.arg z / (2 * Real.pi) + 1)) = z
    rw [mul_add, hcancel, mul_one, phase_add, phase_two_pi, mul_one]
    exact harg

/-- The endpoint convention singles out the root `1` exactly. -/
theorem normalizedAngle_eq_zero_iff (z : ℂ) (hz : ‖z‖ = 1) :
    normalizedAngle z = 0 ↔ z = 1 := by
  constructor
  · intro h
    have hr := rootExp_normalizedAngle z hz
    rw [h] at hr
    simpa [rootExp, circleRoot] using hr.symm
  · rintro rfl
    exact normalizedAngle_one

/-- Transporting the root multiset to angles and back preserves every
root with its multiplicity. -/
theorem map_rootExp_normalizedAngle_roots (P : ℂ[X])
    (hunit : ∀ z : ℂ, P.IsRoot z → ‖z‖ = 1) :
    (P.roots.map normalizedAngle).map rootExp = P.roots := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id P.roots]
  apply Multiset.map_congr rfl
  intro z hz
  exact rootExp_normalizedAngle z (hunit z (Polynomial.isRoot_of_mem_roots hz))

/-- A list of angles represents the product of its full root list. -/
private theorem rootPolynomial_get (L : List ℝ) :
    rootPolynomial L.get = (L.map fun t => X - C (rootExp t)).prod := by
  unfold rootPolynomial
  rw [← List.prod_ofFn, List.ofFn_comp' L.get (fun t => X - C (rootExp t)),
    List.ofFn_get]

/-- The construction retains the complete root multiset in addition to the
sorted spectral polynomial.  Degree zero is included. -/
theorem exists_sorted_angles_with_roots {d : ℕ} (P : ℂ[X]) (hP : P.Monic)
    (hd : P.natDegree = d) (hunit : ∀ z : ℂ, P.IsRoot z → ‖z‖ = 1) :
    ∃ α : Fin d → ℝ, Monotone α ∧ (∀ i, 0 ≤ α i ∧ α i < 1) ∧
      rootPolynomial α = P ∧
      (List.ofFn (fun i => rootExp (α i)) : Multiset ℂ) = P.roots := by
  classical
  let s : Multiset ℝ := P.roots.map normalizedAngle
  let L : List ℝ := s.sort (· ≤ ·)
  have hLcoe : (L : Multiset ℝ) = s := Multiset.sort_eq _ _
  have hlen : L.length = d := by
    dsimp only [L, s]
    rw [Multiset.length_sort, Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree, hd]
  have hmono : Monotone L.get :=
    (Multiset.pairwise_sort s (· ≤ ·)).sortedLE.monotone_get
  have hvalid : ∀ i : Fin L.length, 0 ≤ L.get i ∧ L.get i < 1 := by
    intro i
    have hi : L.get i ∈ s := by
      rw [← hLcoe]
      exact List.get_mem _ _
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hi
    rw [← hz]
    exact normalizedAngle_mem_Ico z
  have hroots : (List.ofFn (fun i : Fin L.length => rootExp (L.get i)) : Multiset ℂ) =
      P.roots := by
    rw [List.ofFn_comp', List.ofFn_get, ← Multiset.map_coe, hLcoe]
    exact map_rootExp_normalizedAngle_roots P hunit
  have hpoly : rootPolynomial L.get = P := by
    rw [rootPolynomial_get]
    have hmap : s.map (fun t => X - C (rootExp t)) =
        P.roots.map (fun z => X - C z) := by
      dsimp only [s]
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro z hz
      change X - C (rootExp (normalizedAngle z)) = X - C z
      rw [rootExp_normalizedAngle z (hunit z (Polynomial.isRoot_of_mem_roots hz))]
    calc
      (L.map fun t => X - C (rootExp t)).prod =
          ((L : Multiset ℝ).map (fun t => X - C (rootExp t))).prod := by
            simp only [Multiset.map_coe, Multiset.prod_coe]
      _ = (P.roots.map (fun z => X - C z)).prod := by rw [hLcoe, hmap]
      _ = P := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
        IsAlgClosed.card_roots_eq_natDegree
  have hex : ∃ α : Fin L.length → ℝ, Monotone α ∧ (∀ i, 0 ≤ α i ∧ α i < 1) ∧
      rootPolynomial α = P ∧
      (List.ofFn (fun i => rootExp (α i)) : Multiset ℂ) = P.roots :=
    ⟨L.get, hmono, hvalid, hpoly, hroots⟩
  cases hlen
  exact hex

/-- Every monic complex polynomial with unit-circle roots has the sorted
spectral parameters used by the unqualified signature theorem. -/
theorem exists_sorted_angles {d : ℕ} (P : ℂ[X]) (hP : P.Monic)
    (hd : P.natDegree = d) (hunit : ∀ z : ℂ, P.IsRoot z → ‖z‖ = 1) :
    ∃ α : Fin d → ℝ, Monotone α ∧ (∀ i, 0 ≤ α i ∧ α i < 1) ∧
      rootPolynomial α = P := by
  obtain ⟨α, hm, hv, hp, _⟩ := exists_sorted_angles_with_roots P hP hd hunit
  exact ⟨α, hm, hv, hp⟩

end HGM.Core.ComplexSignatureAngles
