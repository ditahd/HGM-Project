import HGM.Core.LinearAlgebra.CyclicBasic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement

/-! Finite order is semisimplicity together with roots of unity. The field
has characteristic zero, and the characteristic polynomial is assumed to split;
thus the assertion applies over a splitting field to every real operator. -/

noncomputable section

namespace HGM.Core.CyclicTheory

open Polynomial Finset

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_dvd_X_pow_sub_one (p : K[X]) (hp : Squarefree p) (hsplit : p.Splits)
    (hroots : ∀ a : K, p.IsRoot a → IsOfFinOrder a) :
    ∃ N : ℕ, 0 < N ∧ p ∣ X ^ N - 1 := by
  classical
  let N := ∏ a ∈ p.roots.toFinset, orderOf a
  have hN : 0 < N := by
    apply Finset.prod_pos
    intro a ha
    exact (hroots a ((mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp ha))).orderOf_pos
  refine ⟨N, hN, ?_⟩
  apply hsplit.dvd_of_roots_le_roots hp.ne_zero
  have hsep : p.Separable := PerfectField.separable_iff_squarefree.mpr hp
  apply (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).mpr
  intro a ha
  rw [mem_roots (by simpa only [map_one] using X_pow_sub_C_ne_zero hN (1 : K)),
    IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Finset.dvd_prod_of_mem (fun b => orderOf b) (Multiset.mem_toFinset.mpr ha))

omit [FiniteDimensional K V] in
/-- The forward implication does not require a splitting hypothesis. -/
theorem semisimple_and_eigenvalues_of_finite_order (T : Module.End K V)
    (h : IsOfFinOrder T) :
    T.IsSemisimple ∧ ∀ a : K, T.HasEigenvalue a → IsOfFinOrder a := by
  obtain ⟨N, hN, hpow⟩ := h.exists_pow_eq_one
  have hroot : aeval T (X ^ N - (1 : K[X])) = 0 := by simp [hpow]
  constructor
  · exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (by simpa using (separable_X_pow_sub_C (1 : K)
        (Nat.cast_ne_zero.mpr hN.ne') one_ne_zero).squarefree) hroot
  · intro a ha
    have hm := Module.End.isRoot_of_hasEigenvalue ha
    have hdiv := minpoly.dvd K T hroot
    have h := hm.dvd hdiv
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, ?_⟩
    simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] using h

/-- An arbitrary finite dimensional operator over a splitting field has
finite order exactly when it is semisimple and its eigenvalues are roots of
unity. Cyclicity is not needed for this stronger statement. -/
theorem finite_order_iff (T : Module.End K V) (hsplit : T.charpoly.Splits) :
    IsOfFinOrder T ↔
      T.IsSemisimple ∧ ∀ a : K, T.HasEigenvalue a → IsOfFinOrder a := by
  constructor
  · exact semisimple_and_eigenvalues_of_finite_order T
  · rintro ⟨hs, he⟩
    have hsplitm : (minpoly K T).Splits :=
      hsplit.of_dvd T.charpoly_monic.ne_zero (LinearMap.minpoly_dvd_charpoly T)
    obtain ⟨N, hN, hdiv⟩ := exists_dvd_X_pow_sub_one (minpoly K T)
      hs.minpoly_squarefree hsplitm (fun a ha => he a (Module.End.hasEigenvalue_of_isRoot ha))
    have hzero : aeval T (X ^ N - (1 : K[X])) = 0 := by
      obtain ⟨q, hq⟩ := hdiv
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨N, hN, by simpa only [map_sub, aeval_X_pow, map_one, sub_eq_zero] using hzero⟩

/-- The form stated for a cyclic operator in the background paragraph. -/
theorem cyclic_finite_order_iff (T : Module.End K V) (v : V)
    (hcyc : Companion.Cyclic T v) (hsplit : T.charpoly.Splits) :
    IsOfFinOrder T ↔
      Squarefree T.charpoly ∧ ∀ a : K, T.HasEigenvalue a → IsOfFinOrder a := by
  rw [finite_order_iff T hsplit, semisimple_iff_squarefree T v hcyc]

/-- Passing from an automorphism to its underlying endomorphism preserves
finite order exactly. -/
theorem finite_order_automorphism_iff (T : V ≃ₗ[K] V) (hsplit : T.toLinearMap.charpoly.Splits) :
    IsOfFinOrder T ↔ Module.End.IsSemisimple T.toLinearMap ∧
      ∀ a : K, Module.End.HasEigenvalue T.toLinearMap a → IsOfFinOrder a := by
  have hi : IsOfFinOrder T.toLinearMap ↔ IsOfFinOrder T :=
    Function.Injective.isOfFinOrder_iff
      (f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom)
      LinearEquiv.toLinearMap_injective
  rw [← hi]
  exact finite_order_iff T.toLinearMap hsplit

end HGM.Core.CyclicTheory
