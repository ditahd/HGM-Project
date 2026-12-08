import HGM.Core.Reversible.DualityRecognition
import HGM.Core.Model.Topology
import HGM.Core.Perron.Main
import HGM.Core.Signature.UnitCircle

/-! # The spectral sign step in duality

Unit-circle roots of the denominator core polynomial imply unit-circle eigenvalues of
the actual shift. The general Perron lemma then makes the normalized invariant
observation nonnegative on every proper invariant cone containing `Xe`.
-/

noncomputable section

namespace HGM.UnitCircle

open Polynomial

/-- Negating the variable preserves the unit-circle root condition. -/
theorem roots_comp_neg {p : ℝ[X]} (hp : UnitCircleRoots p) :
    UnitCircleRoots (p.comp (-X)) := by
  intro z hz
  have h : aeval (-z) p = 0 := by
    simpa only [aeval_comp, map_neg, aeval_X] using hz
  simpa only [norm_neg] using hp (-z) h

/-- A nonzero constant factor does not add roots. -/
theorem roots_C_mul {p : ℝ[X]} (hp : UnitCircleRoots p) {c : ℝ} (hc : c ≠ 0) :
    UnitCircleRoots (C c * p) := by
  intro z hz
  rw [map_mul, aeval_C] at hz
  exact hp z ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc))

theorem roots_X_add_one : UnitCircleRoots (X + 1 : ℝ[X]) := by
  intro z hz
  simp only [map_add, aeval_X, map_one] at hz
  have hz' : z = -1 := eq_neg_of_add_eq_zero_left hz
  simp only [hz', norm_neg, norm_one]

end HGM.UnitCircle

namespace HGM.Triple

open Polynomial

/-- The actual shift has unit-circle complex eigenvalues as soon as `q` does.
This is the only spectral hypothesis used in one direction of duality. -/
theorem modelX_roots_unit (T : HGM.Triple) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    UnitCircle.UnitCircleRoots T.modelX.toLinearMap.charpoly := by
  have hlin : T.modelX.toLinearMap = -T.system.B.toLinearMap := by
    apply LinearMap.ext
    intro a
    change T.modelX a = -T.system.B a
    rw [RankOneSystem.B_apply, neg_neg]
    rfl
  rw [hlin, Duality.charpoly_neg, T.model_finrank, T.model_B_charpoly]
  change UnitCircle.UnitCircleRoots (C T.nu * T.g.comp (-X))
  have hν : T.nu ≠ 0 := by unfold nu; exact pow_ne_zero _ (by norm_num)
  apply UnitCircle.roots_C_mul _ hν
  apply UnitCircle.roots_comp_neg
  exact UnitCircle.roots_mul (UnitCircle.roots_pow UnitCircle.roots_X_add_one T.kappa2) hq

/-- The Perron sign argument of `thm:duality`, on the actual canonical model. -/
theorem dualObservation_nonnegative_on_invariant_cone (T : HGM.Triple)
    (ha : T.Admissible) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (K : PointedCone ℝ T.ModelSpace) (hK : ConeSystems.Proper K)
    (hXK : ∀ a ∈ K, T.modelX a ∈ K) (hXe : T.modelX T.e ∈ K) :
    ∀ a ∈ K, 0 ≤ T.dualObservation a := by
  letI : Nontrivial T.ModelSpace := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [T.model_finrank]; exact T.dimension_pos)
  let Kclosed : ProperCone ℝ T.ModelSpace :=
    { toSubmodule := K, isClosed' := hK.1 }
  have hspec : ∀ z : ℂ,
      (T.modelX.toLinearMap.charpoly.map Complex.ofRealHom).IsRoot z → ‖z‖ = 1 := by
    intro z hz
    apply T.modelX_roots_unit hq z
    change Polynomial.eval₂ Complex.ofRealHom z T.modelX.toLinearMap.charpoly = 0
    rw [Polynomial.eval₂_eq_eval_map]
    exact hz
  obtain ⟨l, hl0, hlK, hlX⟩ := Perron.exists_nonnegative_invariant_linear_form
    T.modelX.toLinearMap hspec Kclosed hK.2.1 hK.2.2 hXK
  exact Duality.normalized_invariant_nonnegative T.modelX.toLinearMap T.e T.modelX_cyclic
    T.dualObservation l T.dualObservation_e
    (by ext a; exact T.dualObservation_X ha a) hlX hl0 (K : Set T.ModelSpace) hXe hlK

end HGM.Triple
