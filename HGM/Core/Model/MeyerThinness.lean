import HGM.Core.Meyer.Basic
import HGM.Core.Model.NonLorentzianThinness

/-!
# Unconditional non-Lorentzian thinness

Meyer's proved rational isotropy theorem supplies the final arithmetic input
in Lemma T(iii). All form, dimension, lattice and orbit hypotheses are
derived from the original positive triple.
-/

noncomputable section

open Polynomial

namespace HGM.Triple

/-- Odd positive integral triples of dimension at least five have an actual
nonzero rational isotropic vector for their canonical orthogonal form. -/
theorem positive_odd_rational_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 4 ≤ T.d) :
    ∃ u : T.rationalStates, u ≠ 0 ∧ T.integralOrthogonalForm P Q hP hQ u u = 0 := by
  obtain ⟨hs, hn, hdim, hpos, hneg⟩ :=
    T.positive_odd_integral_form_data P Q hP hQ hT ho hd
  exact HGM.Core.Meyer.meyer_isotropic
    (T.integralOrthogonalForm P Q hP hQ) hs hn hdim hpos hneg

/-- Lemma T(iii) on the actual canonical integer lattice and complex closure,
with no additional rational-isotropy or index hypothesis. -/
theorem modelThin_of_odd_nonLorentzian (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 4 ≤ T.d)
    (hnot : ¬ T.Lorentzian) : T.ModelThin P Q hP hQ := by
  obtain ⟨u, hu, hiso⟩ := T.positive_odd_rational_isotropic P Q hP hQ hT ho hd
  exact T.modelThin_of_odd_nonLorentzian_isotropic P Q hP hQ hT ho hd hnot u hu hiso

/-- The full original companion-group thinness and orthogonal-density
conclusions of Lemma T(iii), including its introductory occurrence. -/
theorem key_odd_nonLorentzian (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 4 ≤ T.d)
    (hnot : ¬ T.Lorentzian) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega := by
  obtain ⟨u, hu, hiso⟩ := T.positive_odd_rational_isotropic P Q hP hQ hT ho hd
  exact T.key_odd_nonLorentzian_of_isotropic P Q hP hQ hT ho hd hnot u hu hiso

end HGM.Triple
