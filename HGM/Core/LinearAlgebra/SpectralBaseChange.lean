import HGM.Core.Companion.Basic
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Cyclicity and observability after complexification

The complex state space is the actual tensor product `ℂ ⊗[ℝ] V`.
Real and imaginary projections show directly that extending the scalars
preserves observability; this argument does not require finite dimension.
-/

noncomputable section

open scoped TensorProduct

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The real component of a vector in the complexification. -/
def tensorRealPart : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp
    (TensorProduct.map Complex.reLm (LinearMap.id : V →ₗ[ℝ] V))

/-- The imaginary component of a vector in the complexification. -/
def tensorImagPart : ℂ ⊗[ℝ] V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp
    (TensorProduct.map Complex.imLm (LinearMap.id : V →ₗ[ℝ] V))

@[simp] theorem tensorRealPart_tmul (z : ℂ) (v : V) :
    tensorRealPart (z ⊗ₜ[ℝ] v) = z.re • v := rfl

@[simp] theorem tensorImagPart_tmul (z : ℂ) (v : V) :
    tensorImagPart (z ⊗ₜ[ℝ] v) = z.im • v := rfl

/-- These two real components recover every complexified state. -/
theorem tensor_parts_recover (z : ℂ ⊗[ℝ] V) :
    (1 : ℂ) ⊗ₜ[ℝ] tensorRealPart z + Complex.I ⊗ₜ[ℝ] tensorImagPart z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add]
      rw [add_add_add_comm, hx, hy]
  | tmul a v =>
      simp only [tensorRealPart_tmul, tensorImagPart_tmul]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul]
      congr 1
      simp [Algebra.smul_def, Complex.re_add_im]

theorem tensorRealPart_baseChange (B : V →ₗ[ℝ] V) (z : ℂ ⊗[ℝ] V) :
    tensorRealPart (B.baseChange ℂ z) = B (tensorRealPart z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a v => simp

theorem tensorImagPart_baseChange (B : V →ₗ[ℝ] V) (z : ℂ ⊗[ℝ] V) :
    tensorImagPart (B.baseChange ℂ z) = B (tensorImagPart z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a v => simp

theorem tensorRealPart_dual_baseChange (l : Module.Dual ℝ V) (z : ℂ ⊗[ℝ] V) :
    (Module.Dual.baseChange ℂ l z).re = l (tensorRealPart z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a v => simp [Algebra.smul_def, mul_comm]

theorem tensorImagPart_dual_baseChange (l : Module.Dual ℝ V) (z : ℂ ⊗[ℝ] V) :
    (Module.Dual.baseChange ℂ l z).im = l (tensorImagPart z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a v => simp [Algebra.smul_def, mul_comm]

/-- The exact rank-one difference formula survives scalar extension. -/
theorem rankOne_baseChange (A B : V →ₗ[ℝ] V) (e : V) (l : Module.Dual ℝ V)
    (hAB : ∀ v, A v - B v = l v • e) (z : ℂ ⊗[ℝ] V) :
    A.baseChange ℂ z - B.baseChange ℂ z =
      Module.Dual.baseChange ℂ l z • ((1 : ℂ) ⊗ₜ[ℝ] e) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, add_smul]
      rw [add_sub_add_comm, hx, hy]
  | tmul a v =>
      simp only [LinearMap.baseChange_tmul, Module.Dual.baseChange_apply_tmul]
      rw [← TensorProduct.tmul_sub, hAB, TensorProduct.tmul_smul]
      change ((l v) • a) ⊗ₜ[ℝ] e = ((l v • a) * 1) ⊗ₜ[ℝ] e
      rw [mul_one]

/-- Scalar extension preserves the full forward-observation separation property. -/
theorem observable_baseChange (B : V →ₗ[ℝ] V) (l : Module.Dual ℝ V)
    (hobs : ∀ v : V, (∀ n : ℕ, l ((B ^ n) v) = 0) → v = 0)
    (z : ℂ ⊗[ℝ] V)
    (hz : ∀ n : ℕ, Module.Dual.baseChange ℂ l (((B.baseChange ℂ) ^ n) z) = 0) :
    z = 0 := by
  have hr : tensorRealPart z = 0 := by
    apply hobs
    intro n
    have hn := congrArg Complex.re (hz n)
    rw [← LinearMap.baseChange_pow, tensorRealPart_dual_baseChange,
      tensorRealPart_baseChange] at hn
    exact hn
  have hi : tensorImagPart z = 0 := by
    apply hobs
    intro n
    have hn := congrArg Complex.im (hz n)
    rw [← LinearMap.baseChange_pow, tensorImagPart_dual_baseChange,
      tensorImagPart_baseChange] at hn
    exact hn
  have h := tensor_parts_recover z
  simpa [hr, hi] using h.symm

theorem cyclicSpan_baseChange (B : V →ₗ[ℝ] V) (e : V) :
    (Companion.cyclicSpan B e).baseChange ℂ =
      Companion.cyclicSpan (B.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] e) := by
  unfold Companion.cyclicSpan
  rw [Submodule.baseChange_span]
  congr 1
  ext z
  constructor
  · rintro ⟨v, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    simp [← LinearMap.baseChange_pow]
  · rintro ⟨n, rfl⟩
    refine ⟨(B ^ n) e, ⟨n, rfl⟩, ?_⟩
    simp [← LinearMap.baseChange_pow]

/-- A cyclic vector remains cyclic on the tensor-product complexification. -/
theorem cyclic_baseChange (B : V →ₗ[ℝ] V) (e : V) (h : Companion.Cyclic B e) :
    Companion.Cyclic (B.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] e) := by
  change Companion.cyclicSpan (B.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] e) = ⊤
  rw [← cyclicSpan_baseChange, h, Submodule.baseChange_top]

end HGM.Reversible
