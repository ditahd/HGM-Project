import HGM.Lorentzian.Vertical.Rational
import HGM.Core.Companion.EichlerRank

/-!
# The vertical isometry in the paper's companion normalization

Multiplication by `-g(1)` converts the coefficient vector of `(g-f)/g(1)`
to the seed of the recurrence model and pulls the model form back to
`paperForm`. Both companion matrices commute with this change of scale.
-/

noncomputable section

open Polynomial HGM.Core.CompanionEichlerRank

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N) (T : HGM.Triple)
  (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
  (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)

/-- Rational isometry with the paper's seed and form in ascending coefficient
coordinates. `paperSeed_coordinates` identifies the seed with `(g-f)/g(1)`.
The final identity specifies the normalization on every coordinate vector. -/
def PaperCompanionRealization : Prop :=
  let hP' := (Triple.intPolynomial_map_rat_real P).trans hP
  let hQ' := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let C := CompanionCoordinates.rationalCoordinates T _ hQ'
  ∃ E : CompanionCoordinates.RationalCoordinates T ≃ₗ[ℚ] D.rationalOrbit,
    (E (C (paperSeed T P Q hP hQ))).val = D.e ∧
    (∀ u v, D.B (E u).val (E v).val =
      (paperForm T P Q hP hQ (C.symm u) (C.symm v) : ℝ)) ∧
    (∀ v, (E (CompanionCoordinates.rationalA T _ _ hP' hQ' v)).val = D.J (D.X (E v).val)) ∧
    (∀ v, (E (CompanionCoordinates.rationalB T _ _ hP' hQ' v)).val = -D.X (E v).val) ∧
    (∀ v, D.B D.e (E v).val = T.g.eval 1 * (v 0 : ℝ))

/-- Precomposing the rational isometry with multiplication by `-g(1)` gives
the exact companion normalization for either vertical surgery. -/
theorem paper_companion_realization (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) :
    D.PaperCompanionRealization T P Q hP hQ := by
  obtain ⟨F, he, hform, hA, hB⟩ :=
    D.rational_companion_realization T P Q hP hQ hodd hmom hdim
  let C := CompanionCoordinates.rationalCoordinates T _ ((Triple.intPolynomial_map_rat_real Q).trans hQ)
  let s := paperG1 T Q
  have hs : s ≠ 0 := paperG1_ne_zero T Q hQ
  let E := (LinearEquiv.smulOfNeZero ℚ (CompanionCoordinates.RationalCoordinates T)
    (-s) (neg_ne_zero.mpr hs)).trans F
  have hE (v) : E v = F (-s • v) := rfl
  have hseed : (E (C (paperSeed T P Q hP hQ))).val = D.e := by
    rw [hE, ← map_smul, paperSeed, smul_smul, neg_mul_neg, mul_inv_cancel₀ hs, one_smul]
    exact he
  have hpair (u v) : D.B (E u).val (E v).val =
      (paperForm T P Q hP hQ (C.symm u) (C.symm v) : ℝ) := by
    rw [hE, hE, hform]
    apply congrArg (fun x : ℚ => (x : ℝ))
    simp only [paperForm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [s, C]
    ring
  refine ⟨E, hseed, hpair, ?_, ?_, ?_⟩
  · intro v
    rw [hE, hE, ← map_smul, hA]
  · intro v
    rw [hE, hE, ← map_smul, hB]
  · intro v
    rw [← hseed, hpair, C.symm_apply_apply, paperForm_seed, Rat.cast_mul, paperG1_cast T Q hQ]

end HGM.Lorentzian.VerticalRealization.Data
