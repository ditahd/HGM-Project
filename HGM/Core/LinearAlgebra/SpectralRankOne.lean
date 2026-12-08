import HGM.Core.Companion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Spectral separation for a minimal rank-one perturbation

A cyclic input and an observable output ensure that adding the associated
rank-one map moves every eigenvalue.  This is a field-independent linear
algebra argument and can be applied after complexifying a real system.
-/

namespace HGM.Reversible

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A minimal rank-one perturbation has no shared eigenvalue. -/
theorem no_common_eigenvalue_of_rankOne (A B : V →ₗ[K] V) (e : V)
    (l : Module.Dual K V) (hAB : ∀ v, A v - B v = l v • e)
    (hcyc : Companion.Cyclic B e)
    (hobs : ∀ v : V, (∀ n : ℕ, l ((B ^ n) v) = 0) → v = 0)
    (μ : K) (hA : Module.End.HasEigenvalue A μ) :
    ¬ Module.End.HasEigenvalue B μ := by
  intro hB
  obtain ⟨v, hv⟩ := hA.exists_hasEigenvector
  have hAv : A v = μ • v := hv.apply_eq_smul
  have hlv : l v ≠ 0 := by
    intro hl
    have hBv : B v = μ • v := by
      have hab := hAB v
      rw [hl, zero_smul, sub_eq_zero] at hab
      exact hab.symm.trans hAv
    have hvB : Module.End.HasEigenvector B μ v :=
      ⟨Module.End.mem_eigenspace_iff.mpr hBv, hv.2⟩
    have hz : v = 0 := hobs v (by
      intro n
      rw [hvB.pow_apply, map_smul, hl, smul_zero])
    exact hv.2 hz
  let f : V →ₗ[K] V := μ • LinearMap.id - B
  have hfv : f v = l v • e := by
    change μ • v - B v = l v • e
    rw [← hAv, hAB]
  have he : e ∈ LinearMap.range f := by
    refine ⟨(l v)⁻¹ • v, ?_⟩
    rw [map_smul, hfv, smul_smul, inv_mul_cancel₀ hlv, one_smul]
  have hinv : ∀ x ∈ LinearMap.range f, B x ∈ LinearMap.range f := by
    rintro _ ⟨w, rfl⟩
    refine ⟨B w, ?_⟩
    change μ • B w - B (B w) = B (μ • w - B w)
    rw [map_sub, map_smul]
  have htop : LinearMap.range f = ⊤ := Companion.eq_top_of_cyclic hcyc hinv he
  have hfinj : Function.Injective f :=
    LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop)
  obtain ⟨w, hw⟩ := hB.exists_hasEigenvector
  have hfw : f w = 0 := by
    change μ • w - B w = 0
    rw [hw.apply_eq_smul, sub_self]
  exact hw.2 (hfinj (hfw.trans (map_zero f).symm))

/-- The same separation stated using the spectra over the scalar field. -/
theorem spectra_disjoint_of_rankOne (A B : V →ₗ[K] V) (e : V)
    (l : Module.Dual K V) (hAB : ∀ v, A v - B v = l v • e)
    (hcyc : Companion.Cyclic B e)
    (hobs : ∀ v : V, (∀ n : ℕ, l ((B ^ n) v) = 0) → v = 0) :
    Disjoint (spectrum K A) (spectrum K B) := by
  rw [Set.disjoint_left]
  intro μ hA hB
  exact no_common_eigenvalue_of_rankOne A B e l hAB hcyc hobs μ
    (Module.End.HasEigenvalue.of_mem_spectrum hA)
    (Module.End.HasEigenvalue.of_mem_spectrum hB)

end HGM.Reversible
