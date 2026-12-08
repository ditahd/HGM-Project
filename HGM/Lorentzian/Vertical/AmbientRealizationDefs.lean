import HGM.Lorentzian.Vertical.AmbientOrbit
import HGM.Core.Companion.EichlerRank

/-!
# The two companion isometries in Theorem 8.2(a)

On the real recurrence model the marked shift is X and the reflection is −J.
In the paper's rational coefficient coordinates the two literal companion
matrices act by JX and −X, respectively.
-/

noncomputable section

open Polynomial HGM.Core.CompanionEichlerRank

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N) (T : HGM.Triple)

/-- The marked realization in ascending coefficient coordinates.
`paperSeed_coordinates` identifies the marked vector with (g−f)/g(1). -/
def AmbientPaperRealization (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : Prop :=
  let hP' := (Triple.intPolynomial_map_rat_real P).trans hP
  let hQ' := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let C := CompanionCoordinates.rationalCoordinates T _ hQ'
  ∃ F : CompanionCoordinates.RationalCoordinates T ≃ₗ[ℚ] D.orbitSpanQ,
    (F (C (paperSeed T P Q hP hQ))).val = eHatR N ∧
    (∀ u v, Q2R N (F u).val (F v).val =
      (paperForm T P Q hP hQ (C.symm u) (C.symm v) : ℝ)) ∧
    (∀ v, (F (CompanionCoordinates.rationalA T _ _ hP' hQ' v)).val =
      JHatR N (XHatR D.R D.hR D.β (F v).val)) ∧
    (∀ v, (F (CompanionCoordinates.rationalB T _ _ hP' hQ' v)).val =
      -XHatR D.R D.hR D.β (F v).val) ∧
    (∀ v, Q2R N (eHatR N) (F v).val = T.g.eval 1 * (v 0 : ℝ))

/-- Consequences of matching moments on the actual two-sided orbit. -/
structure AmbientRealization : Prop where
  moments : D.Moments T
  traceFormula : T.traceDifference = 2 + inner ℝ D.β D.β / 2
  dimension : Module.finrank ℝ D.orbitSpan = T.d
  polynomial : minpoly ℝ D.orbitX.toLinearMap = charpolyX T
  isometry : ∃ F : T.ModelSpace ≃ₗ[ℝ] D.orbitSpan,
    (∀ u v, D.orbitB (F u) (F v) = T.orthogonalForm u v) ∧ F T.e = D.orbitE ∧
    (∀ v, F (T.system.X v) = D.orbitX (F v)) ∧
    (∀ v, F (T.system.U v) = -D.orbitJ (F v))
  rationalIsometry : ∀ (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly), D.AmbientPaperRealization T P Q hP hQ

end HGM.Lorentzian.VerticalRealization.Data
