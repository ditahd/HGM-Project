import HGM.Core.LinearAlgebra.JordanChain
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Primary decomposition over any splitting field

Coprime shifted powers give the Chinese-remainder decomposition of the
kernel of a split characteristic polynomial.  Consequently the maximal
generalized eigenspaces form an internal direct sum over any field in which
the characteristic polynomial splits.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Core.JordanChains

open Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The kernel of a product of pairwise coprime primary factors is the sum
of their kernels. -/
theorem sup_ker_aeval_primary_product (T : Module.End K V) (s : Finset K) (m : K → ℕ) :
    (s.sup fun μ => LinearMap.ker (aeval T ((X - C μ) ^ m μ))) =
      LinearMap.ker (aeval T (∏ μ ∈ s, (X - C μ) ^ m μ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.prod_empty, map_one]
    exact (LinearMap.ker_eq_bot.mpr Function.injective_id).symm
  | @insert μ s hμ ih =>
    rw [Finset.sup_insert, Finset.prod_insert hμ, ih]
    apply Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime
    apply IsCoprime.prod_right
    intro ν hν
    have hne : μ ≠ ν := by rintro rfl; exact hμ hν
    exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr hne).isUnit).pow_left).pow_right

variable [FiniteDimensional K V]

/-- Split characteristic polynomials are products of their distinct
primary factors, with the complete algebraic multiplicities. -/
theorem charpoly_eq_primary_product [DecidableEq K] (T : Module.End K V)
    (hsplit : T.charpoly.Splits) :
    T.charpoly = ∏ μ ∈ T.charpoly.roots.toFinset, (X - C μ) ^ T.charpoly.rootMultiplicity μ := by
  classical
  conv_lhs => rw [hsplit.eq_prod_roots_of_monic T.charpoly_monic]
  rw [Finset.prod_multiset_map_count]
  simp only [Polynomial.count_roots]

/-- The maximal generalized eigenspaces span the entire space over any
splitting field. -/
theorem iSup_maxGenEigenspace_eq_top_of_splits (T : Module.End K V)
    (hsplit : T.charpoly.Splits) : (⨆ μ, T.maxGenEigenspace μ) = ⊤ := by
  classical
  have hk := sup_ker_aeval_primary_product T T.charpoly.roots.toFinset
    (fun μ => T.charpoly.rootMultiplicity μ)
  rw [← charpoly_eq_primary_product T hsplit, T.aeval_self_charpoly,
    LinearMap.ker_zero] at hk
  apply top_unique
  rw [← hk]
  apply Finset.sup_le
  intro μ _
  apply le_trans _ (le_iSup T.maxGenEigenspace μ)
  simpa only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Module.End.genEigenspace_nat] using
    T.genEigenspace_le_maximal μ (T.charpoly.rootMultiplicity μ)

/-- The primary decomposition is a genuine internal direct sum, with no
algebraic-closedness assumption beyond splitting of this polynomial. -/
def primaryDecomposition [DecidableEq K] (T : Module.End K V) (hsplit : T.charpoly.Splits) :
    DirectSum.IsInternal T.maxGenEigenspace := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace (iSup_maxGenEigenspace_eq_top_of_splits T hsplit)

end HGM.Core.JordanChains
