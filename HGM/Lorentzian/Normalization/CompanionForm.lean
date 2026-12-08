import HGM.Lorentzian.Normalization.CanonicalForm
import HGM.Core.Companion.Certificate

/-!
# From an invariant companion form to the universal theorem's hypothesis

The transport here uses the already constructed simultaneous companion
isomorphism.  The input invariance equations are for the literal companion
operators of `T.f` and `T.g`, not for a separately assumed conjugate model.
-/

noncomputable section

namespace HGM.Lorentzian

open HGM.CompanionCoordinates

/-- A Lorentz form invariant under the literal companion matrices induces
the exact normalized `T.Lorentzian` proposition.  Odd degree and the sign
of the canonical form are both conclusions of the proof. -/
theorem lorentzian_of_companion_invariant_form (T : HGM.Triple)
    (ha : T.Admissible) (huc : T.UnitCircle) {n : ℕ} (hd : T.d = n + 1) (hd3 : 3 ≤ T.d)
    (Q : LinearMap.BilinForm ℝ (Coordinates n)) (hQs : Q.IsSymm) (hQn : Q.Nondegenerate)
    (hA : ∀ v w, Q (companion (coefficients T.f n) v) (companion (coefficients T.f n) w) = Q v w)
    (hB : ∀ v w, Q (companion (coefficients T.g n) v) (companion (coefficients T.g n) w) = Q v w)
    (F : Coordinates n ≃ₗ[ℝ] (ℝ × T.LorentzSpatial))
    (hF : ∀ v w, Q v w = HGM.Lorentz.pairing (F v) (F w)) : T.Lorentzian := by
  let S := sigma T hd
  let R := LinearMap.BilinForm.congr S Q
  have hR (v w : T.ModelSpace) : R v w = Q (S.symm v) (S.symm w) := rfl
  have hRs : R.IsSymm := by
    constructor
    intro v w
    rw [hR, hR]
    exact hQs.eq _ _
  have hRn : R.Nondegenerate := LinearMap.BilinForm.Nondegenerate.congr S hQn
  have hSA (v : T.ModelSpace) : S.symm (T.system.A v) = companion (coefficients T.f n) (S.symm v) := by
    rw [← system_A T hd]
    have h := congrArg S.symm (sigma_A T hd (S.symm v))
    simpa only [S, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using h.symm
  have hSB (v : T.ModelSpace) : S.symm (T.system.B v) = companion (coefficients T.g n) (S.symm v) := by
    rw [← system_B T hd]
    have h := congrArg S.symm (sigma_B T hd (S.symm v))
    simpa only [S, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using h.symm
  apply lorentzian_of_invariant_lorentz_form T ha huc hd3 R hRs hRn
    (fun v w => by rw [hR, hR, hSA, hSA]; exact hA _ _)
    (fun v w => by rw [hR, hR, hSB, hSB]; exact hB _ _)
    (S.symm.trans F)
  intro v w
  exact hF _ _

end HGM.Lorentzian
