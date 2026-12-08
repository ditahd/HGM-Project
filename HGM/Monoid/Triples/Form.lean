import HGM.Monoid.Triples.Data
import HGM.Monoid.Systems.Forms
import HGM.Core.Model.FormArithmetic

/-! # The normalized invariant form of a triple

The new generic normalized form is literally the checked canonical form;
its cyclicity witnesses are proofs of the same proposition. This bridge
also transports the canonical rational structure, not just orbit values.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

def omegaForm (T : Triple) : LinearMap.BilinForm ℝ T.ModelSpace :=
  HGM.Reversible.normalizedForm T.system T.system_reduced

def orthogonalForm (T : Triple) : LinearMap.BilinForm ℝ T.ModelSpace :=
  HGM.Reversible.orthogonalForm T.system T.system_reduced

theorem omegaForm_eq_core (T : Triple) : T.omegaForm = T.toTriple.omegaForm := rfl
theorem orthogonalForm_eq_core (T : Triple) : T.orthogonalForm = T.toTriple.orthogonalForm := rfl

/-- Proposition `prop:form`, the common nondegeneracy and invariance data. -/
theorem form_properties (T : Triple) :
    T.omegaForm.Nondegenerate ∧
    (∀ u v, T.omegaForm (T.system.A u) (T.system.A v) = T.omegaForm u v) ∧
    (∀ u v, T.omegaForm (T.system.B u) (T.system.B v) = T.omegaForm u v) ∧
    (∀ u v, T.omegaForm (T.system.U u) (T.system.U v) = T.omegaForm u v) ∧
    (∀ v, T.omegaForm T.system.e v = T.system.φ v) ∧
    (Even T.d → T.omegaForm.IsAlt) ∧ (Odd T.d → T.omegaForm.IsSymm) :=
  ⟨T.toTriple.omegaForm_nondegenerate, T.toTriple.omegaForm_A,
    T.toTriple.omegaForm_B, T.toTriple.omegaForm_U, T.toTriple.omegaForm_e_left,
    T.toTriple.omegaForm_alternating, T.toTriple.omegaForm_symmetric⟩

theorem form_laurent_formula (T : Triple) (p q : ℤ →₀ ℝ) :
    T.omegaForm (T.system.laurentEval p T.system.e)
      (T.system.laurentEval q T.system.e) =
      T.system.φ (T.system.reversedLaurentEval p (T.system.laurentEval q T.system.e)) :=
  T.system.invariantForm_laurent_formula T.system_reduced.laurentCyclic p q

/-- Rationality holds on the whole rational sequence space. -/
theorem form_rational (T : Triple) (P Q : Polynomial ℚ)
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a b : T.ModelSpace)
    (ha : T.toTriple.RationalSequence a) (hb : T.toTriple.RationalSequence b) :
    ∃ r : ℚ, (r : ℝ) = T.omegaForm a b :=
  T.toTriple.omegaForm_rational P Q hP hQ a b ha hb

theorem even_form_normalization (T : Triple) (he : Even T.d) :
    T.omegaForm T.system.e (T.system.A T.system.e) = T.toTriple.traceDifference ∧
    ∀ v, T.system.U.symm v = v - (T.omegaForm T.system.e v) • T.system.e :=
  ⟨T.toTriple.omegaForm_e_Ae he,
    T.system.U_symm_transvection T.system_reduced.laurentCyclic
      (T.toTriple.system_sign_even he)⟩

theorem odd_form_normalization (T : Triple) (ho : Odd T.d) :
    T.orthogonalForm T.system.e T.system.e = 2 ∧
    (∀ v, T.orthogonalForm T.system.e v = T.system.μ v) ∧
    T.orthogonalForm T.system.e (T.system.A T.system.e) = T.toTriple.traceDifference ∧
    (∀ v, T.system.U v = v - (T.orthogonalForm v T.system.e) • T.system.e) ∧
    (∀ u v, T.orthogonalForm (T.system.E u) (T.system.E v) = T.orthogonalForm u v) :=
  ⟨T.toTriple.orthogonalForm_e_e ho, T.toTriple.orthogonalForm_e_left,
    T.toTriple.orthogonalForm_e_Ae ho,
    HGM.Reversible.U_orthogonal_reflection T.system T.system_reduced
      (T.toTriple.system_sign_odd ho),
    HGM.Reversible.orthogonalForm_E T.system T.system_reduced (T.toTriple.system_sign_odd ho)⟩

end HGM.Monoid.Triples.Triple
