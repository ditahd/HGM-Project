import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite-order spectra

A monic real polynomial divides a positive power relation `X^N-1`
exactly when it is squarefree and all its complex roots are roots of unity.
The reverse direction constructs one common exponent by taking the product
of the orders of the finitely many roots.
-/

noncomputable section

namespace HGM.FiniteSpectrum

open Polynomial
open scoped BigOperators

/-- Finitely many roots of unity have a common positive exponent. -/
theorem exists_common_positive_exponent (s : Finset ℂ)
    (hs : ∀ z ∈ s, IsOfFinOrder z) :
    ∃ N : ℕ, 0 < N ∧ ∀ z ∈ s, z ^ N = 1 := by
  classical
  let N : ℕ := ∏ z ∈ s, orderOf z
  have hN : 0 < N := Finset.prod_pos (fun z hz => (hs z hz).orderOf_pos)
  refine ⟨N, hN, ?_⟩
  intro z hz
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Finset.dvd_prod_of_mem (fun w : ℂ => orderOf w) hz

/-- Over the complex numbers, squarefreeness and roots of unity give a
positive power relation. -/
theorem exists_positive_power_divisor_of_complex_spectrum
    (p : ℂ[X]) (hp : p.Monic) (hsq : Squarefree p)
    (hroots : ∀ z : ℂ, p.IsRoot z → IsOfFinOrder z) :
    ∃ N : ℕ, 0 < N ∧ p ∣ X ^ N - 1 := by
  classical
  have hsep : p.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  obtain ⟨N, hN, hpow⟩ := exists_common_positive_exponent p.roots.toFinset (by
    intro z hz
    exact hroots z ((mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hz)))
  have hpower0 : (X ^ N - 1 : ℂ[X]) ≠ 0 := by
    simpa only [C_1] using X_pow_sub_C_ne_zero hN (1 : ℂ)
  refine ⟨N, hN, ?_⟩
  apply (IsAlgClosed.dvd_iff_roots_le_roots hp.ne_zero hpower0).mpr
  apply (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).mpr
  intro z hz
  apply (mem_roots hpower0).mpr
  have hzpow := hpow z (Multiset.mem_toFinset.mpr hz)
  simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one] using sub_eq_zero.mpr hzpow

/-- The spectral finite-order criterion: a positive power relation is
equivalent to simple complex roots, each of finite multiplicative order. -/
theorem exists_positive_power_divisor_iff (p : ℝ[X]) (hp : p.Monic) :
    (∃ N : ℕ, 0 < N ∧ p ∣ X ^ N - 1) ↔
      Squarefree p ∧ ∀ z : ℂ, aeval z p = 0 → IsOfFinOrder z := by
  constructor
  · rintro ⟨N, hN, hdiv⟩
    have hsep : (X ^ N - 1 : ℝ[X]).Separable := by
      simpa only [C_1] using separable_X_pow_sub_C (1 : ℝ)
        (show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) one_ne_zero
    refine ⟨(hsep.of_dvd hdiv).squarefree, ?_⟩
    intro z hz
    obtain ⟨q, hq⟩ := hdiv
    have he := congrArg (aeval z : ℝ[X] →ₐ[ℝ] ℂ) hq
    have hzN : z ^ N = 1 := by
      apply sub_eq_zero.mp
      simpa only [map_sub, map_pow, aeval_X, map_one, map_mul, hz, zero_mul] using he
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hzN⟩
  · rintro ⟨hsq, hroots⟩
    let f : ℝ →+* ℂ := algebraMap ℝ ℂ
    have hpmap : (p.map f).Monic := hp.map f
    have hsep : (p.map f).Separable :=
      (PerfectField.separable_iff_squarefree.mpr hsq).map
    obtain ⟨N, hN, hdiv⟩ := exists_positive_power_divisor_of_complex_spectrum
      (p.map f) hpmap hsep.squarefree (by
        intro z hz
        apply hroots z
        simpa only [IsRoot.def, eval_map, aeval_def, f] using hz)
    refine ⟨N, hN, ?_⟩
    apply (Polynomial.map_dvd_map f f.injective hp).mp
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using hdiv

end HGM.FiniteSpectrum
