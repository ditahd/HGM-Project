import HGM.Lorentzian.RationalCore.Defs
import HGM.Lorentzian.RationalCore.DetMoment
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Compatible rational and Euclidean bases -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Module

/-- Diagonalize the form over the rationals, then scale the Euclidean axes
by the square roots of the resulting positive diagonal entries. -/
theorem exists_basis_gram {P Q : ℤ[X]} (D : McKeeSmyth.InterlacingData P Q)
    (G : LinearMap.BilinForm ℚ (E D)) (hs : G.IsSymm) (hp : ∀ x ≠ 0, 0 < G x x) :
    ∃ (e : Basis (Fin D.m) ℚ (E D)) (f : Basis (Fin D.m) ℝ (EuclideanSpace ℝ (Fin D.m))),
      ∀ i j, inner ℝ (f i) (f j) = (G (e i) (e j) : ℝ) := by
  have hd : finrank ℚ (E D) = D.m := by
    change finrank ℚ (Fin (D.m - 1 + 1) → ℚ) = D.m
    rw [finrank_fin_fun, Nat.sub_add_cancel D.hm]
  have he := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hs)
  rw [hd] at he
  obtain ⟨e, he⟩ := he
  have hp' (i : Fin D.m) : (0 : ℝ) < (G (e i) (e i) : ℝ) :=
    Rat.cast_pos.mpr (hp _ (e.ne_zero i))
  have hu (i : Fin D.m) : IsUnit (Real.sqrt (G (e i) (e i) : ℝ)) :=
    isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr (hp' i)).ne'
  let b := EuclideanSpace.basisFun (Fin D.m) ℝ
  refine ⟨e, b.toBasis.isUnitSMul hu, fun i j => ?_⟩
  rw [Basis.isUnitSMul_apply, Basis.isUnitSMul_apply, real_inner_smul_left,
    real_inner_smul_right, b.coe_toBasis, b.inner_eq_ite]
  by_cases hij : i = j
  · subst j
    simp only [if_true, mul_one, Real.mul_self_sqrt (hp' i).le]
  · have hz : G (e i) (e j) = 0 := he hij
    simp only [if_neg hij, mul_zero, hz, Rat.cast_zero]

end HGM.Lorentzian.RationalCore
