import HGM.Core.LinearAlgebra.JordanNormal
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Jordan characterization after scalar extension

Cyclicity descends and ascends along field extensions.  In particular the
real-operator assertion uses the Jordan blocks of its actual tensor-product
complexification, including nonreal eigenvalues.
-/

noncomputable section

open scoped TensorProduct

namespace HGM.Core.JordanChains

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Extending the scalar field commutes with the entire forward orbit
span, not merely with its first few vectors. -/
theorem cyclicSpan_baseChange (L : Type*) [Field L] [Algebra K L]
    (T : Module.End K V) (v : V) :
    (Companion.cyclicSpan T v).baseChange L =
      Companion.cyclicSpan (T.baseChange L) ((1 : L) ⊗ₜ[K] v) := by
  unfold Companion.cyclicSpan
  rw [Submodule.baseChange_span]
  congr 1
  ext z
  constructor
  · rintro ⟨w, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simp [← LinearMap.baseChange_pow]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(T ^ n) v, ⟨n, rfl⟩, by simp [← LinearMap.baseChange_pow]⟩

/-- A cyclic vector itself remains cyclic over any extension field. -/
theorem cyclic_baseChange (L : Type*) [Field L] [Algebra K L]
    (T : Module.End K V) (v : V) (hv : Companion.Cyclic T v) :
    Companion.Cyclic (T.baseChange L) ((1 : L) ⊗ₜ[K] v) := by
  change Companion.cyclicSpan (T.baseChange L) ((1 : L) ⊗ₜ[K] v) = ⊤
  rw [← cyclicSpan_baseChange, hv, Submodule.baseChange_top]

variable [FiniteDimensional K V]

/-- The existence of some cyclic vector also descends.  The mapped minimal
polynomial annihilates the scalar extension, and cyclicity there forces its
degree to be at least the full dimension. -/
theorem exists_cyclic_baseChange_iff (L : Type*) [Field L] [Algebra K L]
    (T : Module.End K V) :
    (∃ w, Companion.Cyclic (T.baseChange L) w) ↔ ∃ v, Companion.Cyclic T v := by
  constructor
  · rintro ⟨w, hw⟩
    have hkill : aeval (T.baseChange L) ((minpoly K T).map (algebraMap K L)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      change Polynomial.aeval ((Module.End.baseChangeHom K L V) T) (minpoly K T) = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hdvd := minpoly.dvd L (T.baseChange L) hkill
    rw [Companion.minpoly_eq_charpoly_of_cyclic (T.baseChange L) w hw,
      LinearMap.charpoly_baseChange] at hdvd
    have hmonic : (minpoly K T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd
      (hmonic.map (algebraMap K L)).ne_zero
    rw [T.charpoly_monic.natDegree_map (algebraMap K L),
      hmonic.natDegree_map (algebraMap K L)] at hdeg
    apply HGM.Core.CyclicTheory.exists_cyclic_of_minpoly_eq_charpoly T
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic T.charpoly_monic
      (LinearMap.minpoly_dvd_charpoly T) hdeg).symm
  · rintro ⟨v, hv⟩
    exact ⟨(1 : L) ⊗ₜ[K] v, cyclic_baseChange L T v hv⟩

section Real

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- For a real operator, cyclicity is equivalent to one actual Jordan
chain per complex eigenvalue of its tensor-product complexification. -/
theorem real_cyclic_iff_complex_singleJordanBlocks (T : Module.End ℝ W) :
    (∃ v, Companion.Cyclic T v) ↔ HasSingleJordanBlocks (T.baseChange ℂ) := by
  rw [← exists_cyclic_baseChange_iff ℂ T]
  exact cyclic_iff_singleJordanBlocks (T.baseChange ℂ) (IsAlgClosed.splits _)

end Real

end HGM.Core.JordanChains
