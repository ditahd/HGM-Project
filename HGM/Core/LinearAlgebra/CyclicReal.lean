import HGM.Core.LinearAlgebra.CyclicFiniteOrder
import HGM.Core.LinearAlgebra.Jordan
import HGM.Core.LinearAlgebra.SpectralBaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The finite-order criterion for real operators uses all complex
eigenvalues, not merely the real eigenvalues. -/

noncomputable section

open scoped TensorProduct

namespace HGM.Core.CyclicTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem complexification_injective :
    Function.Injective (Module.End.baseChangeHom ℝ ℂ V) := by
  intro T U h
  ext v
  have hh := congrArg (fun f : Module.End ℂ (ℂ ⊗[ℝ] V) =>
    Reversible.tensorRealPart (f ((1 : ℂ) ⊗ₜ[ℝ] v))) h
  change Reversible.tensorRealPart (T.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] v)) =
    Reversible.tensorRealPart (U.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] v)) at hh
  simpa only [LinearMap.baseChange_tmul, Reversible.tensorRealPart_tmul, Complex.one_re,
    one_smul] using hh

omit [FiniteDimensional ℝ V] in
theorem finite_order_complexification_iff (T : Module.End ℝ V) :
    IsOfFinOrder (T.baseChange ℂ) ↔ IsOfFinOrder T :=
  Function.Injective.isOfFinOrder_iff
    (f := (Module.End.baseChangeHom ℝ ℂ V).toMonoidHom) complexification_injective

/-- The background finite-order criterion over the real ground field, with
its eigenvalue condition interpreted in the splitting field `ℂ`. -/
theorem real_finite_order_iff (T : Module.End ℝ V) :
    IsOfFinOrder T ↔ T.IsSemisimple ∧
      ∀ z : ℂ, (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → IsOfFinOrder z := by
  constructor
  · intro h
    refine ⟨(semisimple_and_eigenvalues_of_finite_order T h).1, ?_⟩
    have hc := (finite_order_complexification_iff T).mpr h
    intro z hz
    apply (semisimple_and_eigenvalues_of_finite_order (T.baseChange ℂ) hc).2 z
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    simpa only [LinearMap.charpoly_baseChange] using hz
  · rintro ⟨hs, he⟩
    apply (finite_order_complexification_iff T).mp
    apply (finite_order_iff (T.baseChange ℂ) (IsAlgClosed.splits _)).mpr
    refine ⟨HGM.Core.Jordan.isSemisimple_baseChange ℂ T hs, ?_⟩
    intro z hz
    apply he z
    simpa only [LinearMap.charpoly_baseChange] using
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hz

theorem real_cyclic_finite_order_iff (T : Module.End ℝ V) (v : V)
    (hcyc : Companion.Cyclic T v) :
    IsOfFinOrder T ↔ Squarefree T.charpoly ∧
      ∀ z : ℂ, (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → IsOfFinOrder z := by
  rw [real_finite_order_iff, semisimple_iff_squarefree T v hcyc]

theorem real_automorphism_finite_order_iff (T : V ≃ₗ[ℝ] V) :
    IsOfFinOrder T ↔ Module.End.IsSemisimple T.toLinearMap ∧
      ∀ z : ℂ, (T.toLinearMap.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → IsOfFinOrder z := by
  have hi : IsOfFinOrder T.toLinearMap ↔ IsOfFinOrder T :=
    Function.Injective.isOfFinOrder_iff
      (f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom)
      LinearEquiv.toLinearMap_injective
  rw [← hi]
  exact real_finite_order_iff T.toLinearMap

end HGM.Core.CyclicTheory
