import HGM.Monoid.Systems.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The complex spectra of the real Levelt generators

The manuscript's spectra are the spectra after scalar extension to `ℂ`.
Disjointness of these spectra is equivalent to coprimality of the original
real characteristic polynomials.
-/

namespace HGM.Reversible

open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The spectrum of a real endomorphism on its actual complexification. -/
def ComplexSpectrum (L : V →ₗ[ℝ] V) : Set ℂ := spectrum ℂ (L.baseChange ℂ)

/-- Disjointness is taken over `ℂ`, including nonreal eigenvalues. -/
def DisjointGeneratorSpectra (S : System V) : Prop :=
  Disjoint (ComplexSpectrum S.A.toLinearMap) (ComplexSpectrum S.B.toLinearMap)

theorem complexPolynomial_isCoprime_iff_no_common_root (p q : ℂ[X]) :
    IsCoprime p q ↔ ∀ z : ℂ, p.eval z = 0 → q.eval z ≠ 0 := by
  classical
  constructor
  · intro h z hp hq
    have he := h.map (Polynomial.evalRingHom z)
    change IsCoprime (p.eval z) (q.eval z) at he
    rw [hp, hq] at he
    exact not_isCoprime_zero_zero he
  · intro h
    rw [← EuclideanDomain.gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero]
    by_contra hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd p q) hd
    obtain ⟨hp, hq⟩ := Polynomial.isRoot_gcd_iff_isRoot_left_right.mp hz
    exact h z hp hq

theorem complexSpectrum_disjoint_iff_charpoly_isCoprime (L M : V →ₗ[ℝ] V) :
    Disjoint (ComplexSpectrum L) (ComplexSpectrum M) ↔ IsCoprime L.charpoly M.charpoly := by
  rw [← Polynomial.isCoprime_map (algebraMap ℝ ℂ),
    complexPolynomial_isCoprime_iff_no_common_root, Set.disjoint_left]
  simp only [ComplexSpectrum, Module.End.mem_spectrum_iff_isRoot_charpoly,
    LinearMap.charpoly_baseChange, Polynomial.IsRoot.def]

theorem disjointGeneratorSpectra_iff_charpoly_isCoprime (S : System V) :
    DisjointGeneratorSpectra S ↔ IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly :=
  complexSpectrum_disjoint_iff_charpoly_isCoprime _ _

theorem addIdentity_bijective_iff_not_mem_complexSpectrum (L : V →ₗ[ℝ] V) :
    Function.Bijective (fun v : V => v + L v) ↔ (-1 : ℂ) ∉ ComplexSpectrum L := by
  rw [addIdentity_bijective_iff_charpoly_eval_ne_zero]
  simp only [ComplexSpectrum, Module.End.mem_spectrum_iff_isRoot_charpoly,
    LinearMap.charpoly_baseChange, Polynomial.IsRoot.def]
  rw [show (-1 : ℂ) = algebraMap ℝ ℂ (-1) by simp, Polynomial.eval_map_apply]
  simp only [map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

theorem standing_iff_complexSpectrum (S : System V) :
    Standing S ↔ Reduced S ∧ (-1 : ℂ) ∉ ComplexSpectrum S.X.toLinearMap ∧
      (-1 : ℂ) ∉ ComplexSpectrum S.A.toLinearMap := by
  unfold Standing
  simp only [← addIdentity_bijective_iff_not_mem_complexSpectrum]
  rfl

end HGM.Reversible
