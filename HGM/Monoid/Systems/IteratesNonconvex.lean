import HGM.Monoid.Systems.Iterates
import HGM.Monoid.Triples.Data
import HGM.Monoid.Triples.ProductExamples
import Mathlib.Analysis.Convex.Basic

/-!
# A genuine nonconvex symplectic phase

The base `(1, Phi5, 4)` has a checked simplicial phased table of least
antiperiod five.  Two explicit rays in its first phase have a midpoint outside
that phase.  This supplies the assertion after Definition `def:phased-table`
that a symplectic phase need not be convex, with all Standing hypotheses.
-/

noncomputable section
namespace HGM.Reversible.IteratesNonconvex

open HGM.ProductExamples

@[local simp] private theorem four_zero (a b c d : ℝ) :
    (![a,b,c,d] : Fin 4 → ℝ) 0 = a := rfl
@[local simp] private theorem four_one (a b c d : ℝ) :
    (![a,b,c,d] : Fin 4 → ℝ) 1 = b := rfl
@[local simp] private theorem four_two (a b c d : ℝ) :
    (![a,b,c,d] : Fin 4 → ℝ) 2 = c := rfl
@[local simp] private theorem four_three (a b c d : ℝ) :
    (![a,b,c,d] : Fin 4 → ℝ) 3 = d := rfl

private abbrev sigma : (Fin 4 → ℝ) ≃ₗ[ℝ] base5.ModelSpace :=
  CompanionCoordinates.sigma base5 rfl

/-- The rational ray coordinates of the checked `Phi5` certificate. -/
private def rays : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun t := ![t 1 + t 3, -2*t 0 -2*t 1 -t 2 -3*t 3,
    t 0 + 3*t 1 + 2*t 2 + 3*t 3, -2*t 0 -2*t 1 -t 2 -t 3]
  invFun v := ![-(v 0 + v 1 + v 2 + v 3)/3,
    v 0 + v 1/2 - v 3/2, -4*v 0/3 + v 1/6 + 2*v 2/3 + v 3/6,
    (v 3-v 1)/2]
  left_inv t := by ext i; fin_cases i <;> simp <;> ring
  right_inv t := by ext i; fin_cases i <;> simp <;> ring
  map_add' t u := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r t := by ext i; fin_cases i <;> simp <;> ring

private theorem mem_cone_iff (v : Fin 4 → ℝ) :
    sigma v ∈ base5System.C ↔ ∀ i, 0 ≤ rays.symm v i := by
  change (∃ y, (∃ t, (∀ i, 0 ≤ t i) ∧ rays t = y) ∧ sigma y = sigma v) ↔ _
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, heq⟩
    have he : rays t = v := sigma.injective heq
    rw [← he, rays.symm_apply_apply]
    exact ht
  · intro hv
    exact ⟨v, ⟨rays.symm v, hv, rays.apply_symm_apply v⟩, rfl⟩

private def reverseCoordinates (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-v 0, v 3 - v 0, v 2 - v 0, v 1 - v 0]

private theorem sigma_reverse (v : Fin 4 → ℝ) :
    sigma (reverseCoordinates v) = base5.system.E (sigma v) := by
  rw [← CompanionCoordinates.sigma_E base5 rfl]
  apply congrArg sigma
  change reverseCoordinates v =
    CompanionCoordinates.Elinear (CompanionCoordinates.coefficients base5.g 3) v
  rw [base5_g]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [CompanionCoordinates.Elinear_zero]
    norm_num [reverseCoordinates, CompanionCoordinates.coefficients, phi5,
      Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [CompanionCoordinates.Elinear_succ]
    fin_cases j <;>
      norm_num [reverseCoordinates, CompanionCoordinates.coefficients, phi5,
        Polynomial.coeff_one, Polynomial.coeff_X] <;> rfl

private def leftRay : Fin 4 → ℝ := ![1, -2, 3, -2]
private def rightSeed : Fin 4 → ℝ := ![1, -3, 3, -1]
private def rightRay : Fin 4 → ℝ := ![-1, -2, 2, -4]
private def middle : Fin 4 → ℝ := ![0, -2, 5/2, -3]

private theorem leftRay_mem : sigma leftRay ∈ base5System.C := by
  rw [mem_cone_iff]
  intro i
  fin_cases i <;> norm_num [leftRay, rays]

private theorem rightSeed_mem : sigma rightSeed ∈ base5System.C := by
  rw [mem_cone_iff]
  intro i
  fin_cases i <;> norm_num [rightSeed, rays]

private theorem reverse_rightSeed : reverseCoordinates rightSeed = rightRay := by
  ext i
  fin_cases i <;> norm_num [reverseCoordinates, rightSeed, rightRay]

private theorem midpoint_eq : (1/2 : ℝ) • leftRay + (1/2 : ℝ) • rightRay = middle := by
  ext i
  fin_cases i <;> norm_num [leftRay, rightRay, middle]

private theorem middle_not_mem : sigma middle ∉ base5System.C := by
  intro hm
  have h := (mem_cone_iff middle).mp hm 3
  norm_num [middle, rays] at h

private theorem reverse_middle_not_mem : base5.system.E (sigma middle) ∉ base5System.C := by
  rw [← sigma_reverse]
  intro hm
  have h := (mem_cone_iff (reverseCoordinates middle)).mp hm 1
  norm_num [middle, reverseCoordinates, rays] at h

/-- The first phase of the actual four-dimensional `Phi5` table is nonconvex. -/
theorem base5_phase_one_not_convex :
    ¬ Convex ℝ (ConeSystems.evenPhase base5.system.X.toLinearMap
      base5.system.E.toLinearMap base5System.C 1) := by
  intro hc
  have hx : base5.system.X (sigma leftRay) ∈
      ConeSystems.evenPhase base5.system.X.toLinearMap
        base5.system.E.toLinearMap base5System.C 1 :=
    Or.inl ⟨sigma leftRay, leftRay_mem, by simp⟩
  have hy : base5.system.X (sigma rightRay) ∈
      ConeSystems.evenPhase base5.system.X.toLinearMap
        base5.system.E.toLinearMap base5System.C 1 := by
    apply Or.inr
    refine ⟨sigma rightSeed, rightSeed_mem, ?_⟩
    simp only [pow_one, LinearEquiv.coe_coe]
    rw [← sigma_reverse, reverse_rightSeed]
  have hm := hc hx hy (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  have heq : (1/2 : ℝ) • base5.system.X (sigma leftRay) +
      (1/2 : ℝ) • base5.system.X (sigma rightRay) =
      base5.system.X (sigma middle) := by
    rw [← midpoint_eq]
    simp only [map_add, map_smul]
  rw [heq] at hm
  rcases hm with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · simp only [pow_one, LinearEquiv.coe_coe] at he
    have hv' : v = sigma middle := base5.system.X.injective he
    exact middle_not_mem (hv' ▸ hv)
  · simp only [pow_one, LinearEquiv.coe_coe] at he
    have hv' : base5.system.E v = sigma middle := base5.system.X.injective he
    have hev : v = base5.system.E (sigma middle) := by
      rw [← hv', base5.system.E_involutive]
    exact reverse_middle_not_mem (hev ▸ hv)

/-- A concrete Standing, reduced symplectic phased table with a nonconvex
proper phase; the witness lives on the canonical recurrence space. -/
theorem exists_standing_nonconvex_phase :
    ∃ P : SymplecticPhasedTable base5.system 5,
      Standing base5.system ∧ Reduced base5.system ∧ base5.system.ν = 1 ∧
        ¬ Convex ℝ (ConeSystems.evenPhase base5.system.X.toLinearMap
          base5.system.E.toLinearMap P.C 1) := by
  refine ⟨base5System, base5.system_levelt_standing, base5.system_reversible_reduced, ?_,
    base5_phase_one_not_convex⟩
  norm_num [Triple.system_sign, Triple.nu, base5, unitTriple]

end HGM.Reversible.IteratesNonconvex
