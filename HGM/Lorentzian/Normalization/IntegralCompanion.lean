import HGM.Lorentzian.Normalization.LiteralCompanion

/-!
# Integral raw companion normalization

All the preliminary reductions needed to apply the universal theorem are
proved here, without importing any classification, thinness certificate,
or external literature interface.  Integral defect witnesses are obtained
by monic division of the original integral polynomials.
-/

noncomputable section

open Polynomial
open HGM.CompanionCoordinates

namespace HGM.Lorentzian

/-- A raw integral companion pair preserving a Lorentz form, in either
signature convention, yields an actual normalized Lorentzian triple and
integral core polynomials.  Odd degree is a conclusion. -/
theorem exists_integral_lorentzian_triple_of_literal_companions
    {n : ℕ} (F G : ℤ[X]) (hFm : F.Monic) (hGm : G.Monic)
    (hFd : F.natDegree = n + 1) (hGd : G.natDegree = n + 1) (hd3 : 3 ≤ n + 1)
    (hcop : IsCoprime (F.map (Int.castRingHom ℝ)) (G.map (Int.castRingHom ℝ)))
    (hFuc : HGM.UnitCircle.UnitCircleRoots (F.map (Int.castRingHom ℝ)))
    (hGuc : HGM.UnitCircle.UnitCircleRoots (G.map (Int.castRingHom ℝ)))
    (R : LinearMap.BilinForm ℝ (Coordinates n))
    (hRs : R.IsSymm) (hRn : R.Nondegenerate)
    (hA : ∀ v w,
      R (companion (coefficients (F.map (Int.castRingHom ℝ)) n) v)
        (companion (coefficients (F.map (Int.castRingHom ℝ)) n) w) = R v w)
    (hB : ∀ v w,
      R (companion (coefficients (G.map (Int.castRingHom ℝ)) n) v)
        (companion (coefficients (G.map (Int.castRingHom ℝ)) n) w) = R v w)
    (C : Coordinates n ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (s : ℝ) (hs : s ≠ 0)
    (hC : ∀ v w, R v w = s * HGM.Lorentz.pairing (C v) (C w)) :
    Odd (n + 1) ∧
    ∃ (T : HGM.Triple) (P Q : ℤ[X])
      (_hP : P.map (Int.castRingHom ℝ) = T.p.poly)
      (_hQ : Q.map (Int.castRingHom ℝ) = T.q.poly),
      T.Lorentzian ∧ T.UnitCircle ∧ T.d = n + 1 ∧
      ((T.f = F.map (Int.castRingHom ℝ) ∧ T.g = G.map (Int.castRingHom ℝ)) ∨
        (T.f = G.map (Int.castRingHom ℝ) ∧ T.g = F.map (Int.castRingHom ℝ))) := by
  have hdf : (F.map (Int.castRingHom ℝ)).natDegree = n + 1 :=
    (hFm.natDegree_map (Int.castRingHom ℝ)).trans hFd
  have hdg : (G.map (Int.castRingHom ℝ)).natDegree = n + 1 :=
    (hGm.natDegree_map (Int.castRingHom ℝ)).trans hGd
  obtain ⟨T, hLor, huc, hd, hspec⟩ := exists_lorentzian_triple_of_signed_literal_companions
    (F.map (Int.castRingHom ℝ)) (G.map (Int.castRingHom ℝ))
    (hFm.map _) (hGm.map _) hdf hdg hd3 hcop hFuc hGuc R hRs hRn hA hB C s hs hC
  have hodd : Odd (n + 1) := hd ▸ hLor.2.1
  have hdefs : ∃ P Q : ℤ[X], P.map (Int.castRingHom ℝ) = T.p.poly ∧
      Q.map (Int.castRingHom ℝ) = T.q.poly := by
    rcases hspec with ⟨hTf, hTg⟩ | ⟨hTf, hTg⟩
    · exact integral_core_of_integral_spectra T F G hTf.symm hTg.symm
    · exact integral_core_of_integral_spectra T G F hTf.symm hTg.symm
  obtain ⟨P, Q, hP, hQ⟩ := hdefs
  exact ⟨hodd, T, P, Q, hP, hQ, hLor, huc, hd, hspec⟩

end HGM.Lorentzian
