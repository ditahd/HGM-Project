import HGM.Lorentzian.IntrinsicADE.CompanionCore
import HGM.Lorentzian.IntrinsicADE.Vertical
import HGM.Lorentzian.Vertical.Selection
import HGM.Lorentzian.Normalization.IntegralCompanion

/-!
# Lemma 10.1 from polynomial data

There are two entry points. One starts with either vertical surgery of an
interlacing pair. The other starts with the original integral companion
polynomials and selects the vertical surgeries by multiplicity at −1.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth

variable {P Q : ℤ[X]} {T : HGM.Triple}

/-- Both vertical surgeries have a nonzero fixed vector for the rotation. -/
theorem Euclidean.fixed_of_vertical {D : InterlacingData P Q} {b : Bool} {a : E D}
    {G : LinearMap.BilinForm ℚ (E D)} (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (verticalRow b) T) (ho : Odd T.d) :
    ∃ v ≠ 0, C.R v = v := by
  have he : (-C.R.toLinearMap).charpoly.IsRoot (-1) := by
    rw [C.char₀]
    cases b
    · exact Splus_isRoot_neg_one hs ho
    · exact S2_isRoot_neg_one hs ho
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr he).exists_hasEigenvector
  exact ⟨v, hv.2, by simpa using congrArg Neg.neg hv.apply_eq_smul⟩

/-- Use any permitted exceptional vector in the actual companion space. -/
theorem vertical_of_companions (D : InterlacingData P Q) (b : Bool) (a : E D)
    (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    (hs : SurgeryRel P Q (verticalRow b) T) (ho : Odd T.d) :
    ∃ M : Model D b a, (∃ v ≠ 0, M.space.R v = v) ∧
      VerticalConclusion P Q b T M.space.vertical := by
  obtain ⟨M⟩ := exists_model D b a ha he
  exact ⟨M, M.space.fixed_of_vertical hs ho, M.space.vertical_conclusion hs ho⟩

/-- Theorem 8.2 (vertical case) and Lemma 10.1 for an interlacing pair
and the indicated odd-degree surgery. The canonical exceptional vector
is the difference of the two companion coefficient columns. -/
theorem vertical_of_polynomials (hi : InterlacingPair P Q) (b : Bool)
    (hs : SurgeryRel P Q (verticalRow b) T) (ho : Odd T.d) :
    ∃ (D : InterlacingData P Q) (M : Model D b (seed D b)),
      (∃ v ≠ 0, M.space.R v = v) ∧ VerticalConclusion P Q b T M.space.vertical := by
  obtain ⟨D⟩ := data_of_interlacing hi
  exact ⟨D, vertical_of_companions D b _ (seed_ne_zero D b) (seed_exceptional D b) hs ho⟩

/-- A vertical surgery with the constructed core and the two lattices of 10.1. -/
def HasVerticalModel (T : HGM.Triple) : Prop :=
  ∃ (P Q : ℤ[X]) (b : Bool), InterlacingPair P Q ∧ SurgeryRel P Q (verticalRow b) T ∧
    ∃ (D : InterlacingData P Q) (M : Model D b (seed D b)),
      (∃ v ≠ 0, M.space.R v = v) ∧ VerticalConclusion P Q b T M.space.vertical

theorem vertical_of_lorentzian (T : HGM.Triple) (p q : ℤ[X])
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 5 ≤ T.d) (ho : Odd T.d)
    (hp : p.map (Int.castRingHom ℝ) = T.p.poly) (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (hg : (X + 1) ^ 2 ∣ T.g) : HasVerticalModel T := by
  obtain ⟨P, Q, hi, hs | hs⟩ := exists_vertical_surgery T p q hLor huc hd hp hq hg
  · exact ⟨P, Q, true, hi, hs, vertical_of_polynomials hi true hs ho⟩
  · exact ⟨P, Q, false, hi, hs, vertical_of_polynomials hi false hs ho⟩

open HGM.CompanionCoordinates

/-- Start with the literal integral companions. A repeated −1 selects the
vertical case, even if the input pair must be interchanged. The only input
form is the invariant Lorentzian form of the original pair. -/
theorem vertical_of_raw_integral_companions
    {n : ℕ} (F G : ℤ[X]) (hFm : F.Monic) (hGm : G.Monic)
    (hFd : F.natDegree = n + 1) (hGd : G.natDegree = n + 1) (hd5 : 5 ≤ n + 1)
    (hcop : IsCoprime (F.map (Int.castRingHom ℝ)) (G.map (Int.castRingHom ℝ)))
    (hFuc : HGM.UnitCircle.UnitCircleRoots (F.map (Int.castRingHom ℝ)))
    (hGuc : HGM.UnitCircle.UnitCircleRoots (G.map (Int.castRingHom ℝ)))
    (hv : (X + 1) ^ 2 ∣ F ∨ (X + 1) ^ 2 ∣ G)
    (B : LinearMap.BilinForm ℝ (Coordinates n)) (hBs : B.IsSymm) (hBn : B.Nondegenerate)
    (hF : ∀ v w,
      B (companion (coefficients (F.map (Int.castRingHom ℝ)) n) v)
        (companion (coefficients (F.map (Int.castRingHom ℝ)) n) w) = B v w)
    (hG : ∀ v w,
      B (companion (coefficients (G.map (Int.castRingHom ℝ)) n) v)
        (companion (coefficients (G.map (Int.castRingHom ℝ)) n) w) = B v w)
    (C : Coordinates n ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n))) (s : ℝ) (hs : s ≠ 0)
    (hC : ∀ v w, B v w = s * HGM.Lorentz.pairing (C v) (C w)) :
    ∃ T : HGM.Triple, T.d = n + 1 ∧ Odd T.d ∧
      ((T.f = F.map (Int.castRingHom ℝ) ∧ T.g = G.map (Int.castRingHom ℝ)) ∨
       (T.f = G.map (Int.castRingHom ℝ) ∧ T.g = F.map (Int.castRingHom ℝ))) ∧
      HasVerticalModel T := by
  obtain ⟨hodd, T, p, q, hp, hq, hLor, huc, hd, hspec⟩ :=
    exists_integral_lorentzian_triple_of_literal_companions
      F G hFm hGm hFd hGd (by omega) hcop hFuc hGuc B hBs hBn hF hG C s hs hC
  have hc {U : ℤ[X]} (h : (X + 1) ^ 2 ∣ U) : (X + 1) ^ 2 ∣ U.map (Int.castRingHom ℝ) := by
    obtain ⟨r, rfl⟩ := h
    exact ⟨r.map (Int.castRingHom ℝ), by simp⟩
  have hf : ¬ (X + 1) ^ 2 ∣ T.f := by
    rintro ⟨r, hr⟩
    apply T.f_eval_neg_one_ne_zero
    simp [hr]
  have hg : (X + 1) ^ 2 ∣ T.g := by
    rcases hspec with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁] at hf <;> rw [h₂]
    · exact (hv.imp hc hc).resolve_left hf
    · exact (hv.imp hc hc).resolve_right hf
  have ho : Odd T.d := hd.symm ▸ hodd
  exact ⟨T, hd, ho, hspec, vertical_of_lorentzian T p q hLor huc (hd.symm ▸ hd5) ho hp hq hg⟩

end HGM.Lorentzian.RationalCore
