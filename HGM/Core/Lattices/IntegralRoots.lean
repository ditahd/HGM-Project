import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # Algebraic integrality supplied by root-of-unity spectra -/

noncomputable section

namespace HGM.Core.IntegralCompanion

open Polynomial

theorem isIntegral_of_finiteOrder {K : Type*} [Field K] {x : K}
    (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨m, hm, hpow⟩ := hx.exists_pow_eq_one
  apply IsIntegral.of_pow hm
  rw [hpow]
  exact isIntegral_one

theorem inverse_isIntegral_of_finiteOrder {K : Type*} [Field K] {x : K}
    (hx : IsOfFinOrder x) : IsIntegral ℤ x⁻¹ := by
  apply isIntegral_of_finiteOrder
  obtain ⟨m, hm, hpow⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [inv_pow, hpow, inv_one]⟩

theorem ne_zero_of_finiteOrder {K : Type*} [Field K] {x : K}
    (hx : IsOfFinOrder x) : x ≠ 0 := by
  intro h
  obtain ⟨m, hm, hpow⟩ := hx.exists_pow_eq_one
  rw [h, zero_pow (Nat.ne_of_gt hm)] at hpow
  exact zero_ne_one hpow

theorem multiset_prod_finiteOrder (s : Multiset ℂ)
    (hs : ∀ z ∈ s, IsOfFinOrder z) : IsOfFinOrder s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (by simp)).mul (ih (fun z hz => hs z (by simp [hz])))

/-- For a monic complex polynomial with root-of-unity roots, all coefficients
and the inverse of the constant coefficient are algebraic integers. -/
theorem complex_rootUnity_integral_data (P : ℂ[X]) (hP : P.Monic)
    (hroot : ∀ z : ℂ, P.IsRoot z → IsOfFinOrder z) :
    (∀ i, IsIntegral ℤ (P.coeff i)) ∧ P.coeff 0 ≠ 0 ∧
      IsIntegral ℤ (P.coeff 0)⁻¹ := by
  have hs : P.Splits := IsAlgClosed.splits P
  have hcoeff : ∀ i, IsIntegral ℤ (P.coeff i) :=
    Polynomial.isIntegral_coeff_of_factors P
      (by rw [hP.leadingCoeff]; exact isIntegral_one) hs
      (fun z hz => isIntegral_of_finiteOrder (hroot z hz))
  have hprod : IsOfFinOrder P.roots.prod := multiset_prod_finiteOrder _ (by
    intro z hz
    exact hroot z ((Polynomial.mem_roots hP.ne_zero).mp hz))
  have hminus : IsOfFinOrder (-1 : ℂ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩
  have hconstant : IsOfFinOrder (P.coeff 0) := by
    rw [hs.coeff_zero_eq_prod_roots_of_monic hP]
    exact (hminus.pow).mul hprod
  exact ⟨hcoeff, ne_zero_of_finiteOrder hconstant,
    inverse_isIntegral_of_finiteOrder hconstant⟩

/-- Integrality descends through one complex embedding.  Thus a number field
need not itself contain the roots of its polynomial. -/
theorem rootUnity_integral_data {K : Type*} [Field K]
    (φ : K →+* ℂ) (P : K[X]) (hP : P.Monic)
    (hroot : ∀ z : ℂ, (P.map φ).IsRoot z → IsOfFinOrder z) :
    (∀ i, IsIntegral ℤ (P.coeff i)) ∧ P.coeff 0 ≠ 0 ∧
      IsIntegral ℤ (P.coeff 0)⁻¹ := by
  obtain ⟨hc, h0, hi⟩ := complex_rootUnity_integral_data (P.map φ) (hP.map φ) hroot
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp
    simpa only [RingHom.toIntAlgHom_apply, Polynomial.coeff_map] using hc i
  · intro hz
    apply h0
    simp only [Polynomial.coeff_map, hz, map_zero]
  · apply (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp
    simpa only [RingHom.toIntAlgHom_apply, Polynomial.coeff_map, map_inv₀] using hi

end HGM.Core.IntegralCompanion
