import HGM.Lorentzian.Vertical.AmbientRational
import HGM.Lorentzian.Vertical.AmbientRealizationDefs

/-!
# The marked realization over the rational companion core

Pulling the Euclidean orbit isometry back along the ambient embedding gives
the signed companion actions in the rational coordinates of (8.2)–(8.4).
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore.Ambient

open McKeeSmyth HGM.Core.CompanionEichlerRank CompanionCoordinates
open scoped Polynomial

variable {P₀ Q₀ : ℤ[X]} (D : InterlacingData P₀ Q₀) (b : Bool) (a : E D)
  (G : LinearMap.BilinForm ℚ (E D)) (T : HGM.Triple) (P Q : ℤ[X])
  (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)

/-- The normalized rational isometry in ascending coefficient coordinates.
The two companion operators act on the orbit by `J X` and `-X`. -/
def PaperRealization : Prop :=
  let hP' := (Triple.intPolynomial_map_rat_real P).trans hP
  let hQ' := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let c := rationalCoordinates T _ hQ'
  Module.finrank ℚ (orbit D b a G) = T.d ∧
  ∃ F : RationalCoordinates T ≃ₗ[ℚ] orbit D b a G,
    (F (c (paperSeed T P Q hP hQ))).val = e D ∧
    (∀ u v, form D G (F u).val (F v).val = paperForm T P Q hP hQ (c.symm u) (c.symm v)) ∧
    (∀ v, (F (rationalA T _ _ hP' hQ' v)).val = J D (X D b a G (F v).val)) ∧
    (∀ v, (F (rationalB T _ _ hP' hQ' v)).val = -X D b a G (F v).val) ∧
    (∀ v, form D G (e D) (F v).val = paperG1 T Q * v 0)

variable {D b a G T P Q hP hQ}

private theorem lift (C : Euclidean D b a G) (A : VerticalRealization.Data D.m)
    (hX : XHatR A.R A.hR A.β = XHatR C.R C.hR (C.emb a + C.R (C.emb a)))
    (F : RationalCoordinates T ≃ₗ[ℚ] A.orbitSpanQ) :
    ∃ F' : RationalCoordinates T ≃ₗ[ℚ] orbit D b a G,
      ∀ v, emb C (F' v).val = (F v).val := by
  have hm : (orbit D b a G).map (emb C) = A.orbitSpanQ := by
    rw [map_orbit, VerticalRealization.Data.orbitSpanQ, hX]
  let L := (Submodule.equivMapOfInjective (emb C) (emb_injective C) (orbit D b a G)).trans
    (LinearEquiv.ofEq _ _ hm)
  refine ⟨F.trans L.symm, ?_⟩
  have hL (v : orbit D b a G) : (L v).val = emb C v.val := rfl
  intro v
  rw [LinearEquiv.trans_apply, ← hL, L.apply_symm_apply]

theorem paperRealization (C : Euclidean D b a G) (A : VerticalRealization.Data D.m)
    (hR : A.R = C.R) (hβ : A.β = C.emb a + C.R (C.emb a))
    (h : A.AmbientPaperRealization T P Q hP hQ) :
    PaperRealization D b a G T P Q hP hQ := by
  have hX : XHatR A.R A.hR A.β = XHatR C.R C.hR (C.emb a + C.R (C.emb a)) := by
    simp only [hR, hβ]
  obtain ⟨F, he, hform, hA, hB, hseed⟩ := h
  obtain ⟨F', hF⟩ := lift C A hX F
  refine ⟨?_, F', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← F'.finrank_eq]
    change Module.finrank ℚ (Fin (T.d - 1 + 1) → ℚ) = _
    rw [Module.finrank_pi, Fintype.card_fin]
    have := T.dimension_pos
    omega
  · apply emb_injective C
    rw [hF, he, map_e]
  · intro u v
    apply Rat.cast_injective (α := ℝ)
    rw [← pairing C, hF, hF, hform]
  · intro v
    apply emb_injective C
    rw [hF, hA, map_J, map_X, hF, hX]
  · intro v
    apply emb_injective C
    rw [hF, hB, map_neg, map_X, hF, hX]
  · intro v
    apply Rat.cast_injective (α := ℝ)
    rw [← pairing C, map_e, hF, hseed, Rat.cast_mul, paperG1_cast T Q hQ]

end HGM.Lorentzian.RationalCore.Ambient
