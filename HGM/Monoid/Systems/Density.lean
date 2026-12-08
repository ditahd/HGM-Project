import HGM.Monoid.Systems.DensityPlanes
import HGM.Core.Model.OddDensity

/-!
# Density from the actual consecutive cyclic plane

Section 8 specializes to spectral triples before stating `prop:density`.
These interfaces use the literal restrictions of their real invariant
forms to `span{e,Ae}` and conclude density of the genuine complexified
group. The numerical trace conditions are derived from those restrictions.
-/

noncomputable section

namespace HGM.Triple

open HGM.Reversible.DensityPlanes

/-- The real consecutive cyclic plane appearing in `prop:density`. -/
def consecutivePlane (T : HGM.Triple) : Submodule ℝ T.ModelSpace :=
  spanPair T.e (T.system.A T.e)

/-- The symplectic plane hypothesis is exactly the nonzero trace pairing. -/
theorem consecutivePlane_omega_nondegenerate_iff (T : HGM.Triple)
    (heven : Even T.d) :
    (T.omegaForm.restrict T.consecutivePlane).Nondegenerate ↔
      T.traceDifference ≠ 0 := by
  have he : T.e ≠ 0 := by simpa only [T.system_e] using T.system.e_ne_zero
  simpa only [consecutivePlane, T.omegaForm_e_Ae heven] using
    alternating_restrict_nondegenerate_iff T.omegaForm
      (T.omegaForm_alternating heven) T.e (T.system.A T.e) he

private theorem density_Q_symmetric (T : HGM.Triple) (hodd : Odd T.d) :
    T.orthogonalForm.IsSymm :=
  T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd hodd)

private theorem density_Q_Ae_Ae (T : HGM.Triple) (hodd : Odd T.d) :
    T.orthogonalForm (T.system.A T.e) (T.system.A T.e) = 2 := by
  change T.system.orthogonalForm T.modelLaurentCyclic
    (T.system.A T.e) (T.system.A T.e) = 2
  rw [T.system.orthogonalForm_A]
  exact T.orthogonalForm_e_e hodd

/-- The orthogonal plane is indefinite exactly when its consecutive
pairing has absolute value greater than two. -/
theorem consecutivePlane_Q_indefinite_iff (T : HGM.Triple) (hodd : Odd T.d) :
    IndefiniteOn T.orthogonalForm T.consecutivePlane ↔
      2 < |T.traceDifference| := by
  simpa only [consecutivePlane, T.orthogonalForm_e_Ae hodd] using
    normTwo_indefinite_iff T.orthogonalForm (density_Q_symmetric T hodd)
      T.e (T.system.A T.e) (T.orthogonalForm_e_e hodd) (density_Q_Ae_Ae T hodd)

/-- Indefiniteness already makes the actual norm-two plane restriction
nondegenerate. -/
theorem consecutivePlane_Q_nondegenerate_of_indefinite
    (T : HGM.Triple) (hodd : Odd T.d)
    (hi : IndefiniteOn T.orthogonalForm T.consecutivePlane) :
    (T.orthogonalForm.restrict T.consecutivePlane).Nondegenerate :=
  normTwo_restrict_nondegenerate_of_indefinite T.orthogonalForm
    (density_Q_symmetric T hodd) T.e (T.system.A T.e)
    (T.orthogonalForm_e_e hodd) (density_Q_Ae_Ae T hodd) hi

/-- The full odd plane hypothesis in `prop:density`, with both its stated
nondegeneracy and indefiniteness, is equivalent to `|δ| > 2`. -/
theorem consecutivePlane_Q_hypothesis_iff (T : HGM.Triple) (hodd : Odd T.d) :
    ((T.orthogonalForm.restrict T.consecutivePlane).Nondegenerate ∧
      IndefiniteOn T.orthogonalForm T.consecutivePlane) ↔
      2 < |T.traceDifference| := by
  constructor
  · exact fun h => (T.consecutivePlane_Q_indefinite_iff hodd).mp h.2
  · intro h
    have hi := (T.consecutivePlane_Q_indefinite_iff hodd).mpr h
    exact ⟨T.consecutivePlane_Q_nondegenerate_of_indefinite hodd hi, hi⟩

/-- The literal symplectic assertion of `prop:density`. -/
theorem model_density_even_of_consecutivePlane (T : HGM.Triple)
    (heven : Even T.d)
    (hplane : (T.omegaForm.restrict T.consecutivePlane).Nondegenerate) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega :=
  T.model_density_even heven ((T.consecutivePlane_omega_nondegenerate_iff heven).mp hplane)

/-- The literal orthogonal assertion of `prop:density`, using `Q=-Ω`. -/
theorem model_density_odd_of_consecutivePlane (T : HGM.Triple)
    (hodd : Odd T.d)
    (hplane : (T.orthogonalForm.restrict T.consecutivePlane).Nondegenerate ∧
      IndefiniteOn T.orthogonalForm T.consecutivePlane) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ :=
  T.model_density_odd_Q hodd ((T.consecutivePlane_Q_hypothesis_iff hodd).mp hplane)

end HGM.Triple
