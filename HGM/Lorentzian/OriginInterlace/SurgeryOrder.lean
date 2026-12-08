import HGM.Lorentzian.RationalCore.Finite
import HGM.Lorentzian.Classification.Bridge
import HGM.Core.Model.Lattice

/-! # The core companion order and endpoint multiplicities in (7.10) -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth

/-- In the first two printed rows the first companion is that of P₀.
In the other two it is that of Q₀. -/
def firstCore : EndpointSurgery → Bool
  | .S2 | .Sminus => true
  | .S0 | .Splus => false

variable {P Q : ℤ[X]} (D : InterlacingData P Q)

private theorem core_separable (b : Bool) :
    ((poly D b).map (Int.castRingHom ℝ)).Separable := by
  have h := (S_finite_squarefree D b).2
  rw [S_charpoly] at h
  rw [← Triple.intPolynomial_map_rat_real]
  exact (PerfectField.separable_iff_squarefree.mpr h).map

private theorem multiplicity_bounds {A F B : ℝ[X]} {c : ℝ} {k : ℕ}
    (hA : ¬ A.IsRoot c) (hF : F ≠ 0) (hB : B.Separable)
    (h : A * F = (X - C c) ^ k * B) :
    k ≤ F.rootMultiplicity c ∧ F.rootMultiplicity c ≤ k + 1 := by
  have ha : A ≠ 0 := by rintro rfl; exact hA (by simp)
  have hm := congrArg (rootMultiplicity c) h
  rw [rootMultiplicity_mul (mul_ne_zero ha hF), rootMultiplicity_eq_zero hA, zero_add,
    mul_comm _ B, rootMultiplicity_mul_X_sub_C_pow hB.ne_zero] at hm
  have := rootMultiplicity_le_one_of_separable hB c
  omega

include D in
/-- The choice of companion and the vertical/hemisphere dichotomy agree
with the multiplicities in the original pair, in every surgery. -/
theorem surgery_multiplicities {T : HGM.Triple} {r : EndpointSurgery}
    (hs : SurgeryRel P Q r T) (ho : Odd T.d) :
    T.kappa1 = (if firstCore r then 3 else 1) ∧
      T.kappa2 = (if r = .S2 ∨ r = .Splus then 3 else 1) := by
  have hP : (P.map (Int.castRingHom ℝ)).Separable := core_separable D true
  have hQ : (Q.map (Int.castRingHom ℝ)).Separable := core_separable D false
  have bounds₁ {A B : ℝ[X]} {k : ℕ} (hA : ¬ A.IsRoot 1) (hB : B.Separable)
      (h : A * T.f = (X - 1) ^ k * B) : k ≤ T.kappa1 ∧ T.kappa1 ≤ k + 1 := by
    rw [← T.f_rootMultiplicity_one]
    exact multiplicity_bounds hA T.f_ne_zero hB (by simpa only [C_1] using h)
  have bounds₂ {A B : ℝ[X]} {k : ℕ} (hA : ¬ A.IsRoot (-1)) (hB : B.Separable)
      (h : A * T.g = (X + 1) ^ k * B) : k ≤ T.kappa2 ∧ T.kappa2 ≤ k + 1 := by
    rw [← T.g_rootMultiplicity_neg_one]
    exact multiplicity_bounds hA T.g_ne_zero hB (by simpa only [C_neg, C_1, sub_neg_eq_add] using h)
  have h₁ : ¬ (X + 1 : ℝ[X]).IsRoot 1 := by norm_num [IsRoot]
  have h₂ : ¬ (X - 1 : ℝ[X]).IsRoot (-1) := by norm_num [IsRoot]
  have h₃ : ¬ (1 : ℝ[X]).IsRoot 1 := by simp [IsRoot]
  have h₄ : ¬ (1 : ℝ[X]).IsRoot (-1) := by simp [IsRoot]
  have hd₁ := T.kappa1_add_degree
  have hd₂ := T.kappa2_add_degree
  obtain ⟨_, ho⟩ := ho
  obtain ⟨_, hp⟩ := T.p.even_degree
  obtain ⟨_, hq⟩ := T.q.even_degree
  cases r with
  | S0 =>
    have := bounds₁ (k := 1) h₁ hP (by simpa only [pow_one] using hs.1)
    have := bounds₂ (k := 1) h₂ hQ (by simpa only [pow_one] using hs.2)
    change T.kappa1 = 1 ∧ T.kappa2 = 1
    omega
  | S2 =>
    have := bounds₁ (k := 2) h₃ hQ (by simpa only [one_mul] using hs.1)
    have := bounds₂ (k := 2) h₄ hP (by simpa only [one_mul] using hs.2)
    change T.kappa1 = 3 ∧ T.kappa2 = 3
    omega
  | Splus =>
    have := bounds₁ (k := 1) h₃ hP (by simpa only [one_mul, pow_one] using hs.1)
    have := bounds₂ h₂ hQ hs.2
    change T.kappa1 = 1 ∧ T.kappa2 = 3
    omega
  | Sminus =>
    have := bounds₁ h₁ hQ hs.1
    have := bounds₂ (k := 1) h₄ hP (by simpa only [one_mul, pow_one] using hs.2)
    change T.kappa1 = 3 ∧ T.kappa2 = 1
    omega

end HGM.Lorentzian.RationalCore
