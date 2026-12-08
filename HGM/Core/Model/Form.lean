import HGM.Core.Model.Topology
import HGM.Core.Model.Companion
import HGM.Core.Reversible.InvariantForm
import HGM.Core.Reversible.OddOrbitCone

/-! # The canonical invariant form and odd orbit cone

These declarations specialize the constructed rank-one form and orbit cone
to the genuine recurrence system of a triple. No cyclicity, irreducibility,
or coprimality of characteristic polynomials is added as a hypothesis.
-/

noncomputable section

namespace HGM.Triple

theorem system_sign_even (T : HGM.Triple) (h : Even T.d) : T.system.ν = 1 := by
  change (-1 : ℝ) ^ T.d = 1
  exact h.neg_one_pow

theorem system_sign_odd (T : HGM.Triple) (h : Odd T.d) : T.system.ν = -1 := by
  change (-1 : ℝ) ^ T.d = -1
  exact h.neg_one_pow

theorem modelLaurentCyclic (T : HGM.Triple) : T.system.LaurentCyclic :=
  T.system.laurentCyclic_of_cyclic T.model_cyclic_A_B.1

/-- The form Ω of `prop:form` on the actual sequence model. -/
def omegaForm (T : HGM.Triple) : LinearMap.BilinForm ℝ T.ModelSpace :=
  T.system.invariantForm T.modelLaurentCyclic

/-- The normalization Q=-Ω used in odd dimension. -/
def orthogonalForm (T : HGM.Triple) : LinearMap.BilinForm ℝ T.ModelSpace :=
  T.system.orthogonalForm T.modelLaurentCyclic

theorem omegaForm_nondegenerate (T : HGM.Triple) : T.omegaForm.Nondegenerate := by
  obtain ⟨_, hirred, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly
    T.model_charpoly_coprime
  exact T.system.invariantForm_nondegenerate T.modelLaurentCyclic hirred hAB

theorem omegaForm_A (T : HGM.Triple) (u v : T.ModelSpace) :
    T.omegaForm (T.system.A u) (T.system.A v) = T.omegaForm u v :=
  T.system.invariantForm_A T.modelLaurentCyclic u v

theorem omegaForm_B (T : HGM.Triple) (u v : T.ModelSpace) :
    T.omegaForm (T.system.B u) (T.system.B v) = T.omegaForm u v :=
  T.system.invariantForm_B T.modelLaurentCyclic u v

theorem omegaForm_U (T : HGM.Triple) (u v : T.ModelSpace) :
    T.omegaForm (T.system.U u) (T.system.U v) = T.omegaForm u v :=
  T.system.invariantForm_U T.modelLaurentCyclic u v

theorem omegaForm_e_left (T : HGM.Triple) (v : T.ModelSpace) :
    T.omegaForm T.e v = T.system.φ v :=
  T.system.invariantForm_e_left T.modelLaurentCyclic v

theorem omegaForm_alternating (T : HGM.Triple) (h : Even T.d) :
    T.omegaForm.IsAlt :=
  T.system.invariantForm_alternating T.modelLaurentCyclic (T.system_sign_even h)

theorem omegaForm_symmetric (T : HGM.Triple) (h : Odd T.d) :
    T.omegaForm.IsSymm :=
  T.system.invariantForm_symmetric T.modelLaurentCyclic (T.system_sign_odd h)

theorem omegaForm_E (T : HGM.Triple) (h : Odd T.d) (u v : T.ModelSpace) :
    T.omegaForm (T.system.E u) (T.system.E v) = T.omegaForm u v :=
  T.system.invariantForm_E_of_odd T.modelLaurentCyclic (T.system_sign_odd h) u v

theorem omegaForm_e_Ae (T : HGM.Triple) (h : Even T.d) :
    T.omegaForm T.e (T.system.A T.e) = T.traceDifference := by
  simpa only [T.system_e, T.system_delta] using
    T.system.invariantForm_e_Ae_of_even T.modelLaurentCyclic (T.system_sign_even h)

theorem orthogonalForm_e_e (T : HGM.Triple) (h : Odd T.d) :
    T.orthogonalForm T.e T.e = 2 :=
  T.system.orthogonalForm_e_e T.modelLaurentCyclic (T.system_sign_odd h)

theorem orthogonalForm_e_left (T : HGM.Triple) (v : T.ModelSpace) :
    T.orthogonalForm T.e v = T.system.μ v :=
  T.system.orthogonalForm_e_left T.modelLaurentCyclic v

theorem orthogonalForm_e_Ae (T : HGM.Triple) (h : Odd T.d) :
    T.orthogonalForm T.e (T.system.A T.e) = T.traceDifference := by
  simpa only [T.system_e, T.system_delta] using
    T.system.orthogonalForm_e_Ae_of_odd T.modelLaurentCyclic (T.system_sign_odd h)

/-- All of `lem:normal-odd`, now specialized to the literal spectral triple. -/
theorem normalOdd (T : HGM.Triple) (h : Odd T.d) (hp : T.system.PositiveOdd) :
    T.system.NormalOddFacts T.modelLaurentCyclic := by
  obtain ⟨_, hfacts⟩ := T.system.normal_odd_of_coprime_charpoly
    (T.system_sign_odd h) T.model_charpoly_coprime hp
  exact hfacts

end HGM.Triple

