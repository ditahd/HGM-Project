import HGM.Core.Meyer.HilbertFactors
import HGM.Core.Meyer.HilbertNormalization
import HGM.Core.Meyer.OddSymbolInteger
import HGM.Core.Meyer.TwoAdicSymbolIntegers

/-!
# Actual ternary solubility at the remaining odd prime

The explicit finite product formula and the proved local sign criteria
force solubility at one remaining odd prime. Rational square-class
normalization makes the result apply to arbitrary nonzero rational
diagonal coefficients.
-/

noncomputable section
open scoped BigOperators

namespace HGM.Core.MeyerHilbert

open HGM.Core.MeyerDescent

theorem integer_two_isotropic_iff (a b : ℤ) (ha : Squarefree a) (hb : Squarefree b) :
    TernaryIsotropic (1 : ℚ_[2]) (-(a : ℚ_[2])) (-(b : ℚ_[2])) ↔
      integerTwoAdicSign a b = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change HGM.Core.MeyerOddSymbol.HilbertPositive (a : ℚ_[2]) (b : ℚ_[2]) ↔ _
  rw [HGM.Core.MeyerOddSymbol.hilbertPositive_iff]
  exact HGM.Core.MeyerTwoAdicSymbol.integer_ternary_soluble_iff a b ha hb

/-- For squarefree integer Hilbert parameters, solubility at the real
place and every finite prime except one odd prime forces solubility at
that remaining prime. All hypotheses are actual nonzero zeros. -/
theorem integer_hilbert_all_but_one (a b : ℤ) (ha : Squarefree a) (hb : Squarefree b)
    (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2)
    (hreal : TernaryIsotropic (1 : ℝ) (-(a : ℝ)) (-(b : ℝ)))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      TernaryIsotropic (1 : ℚ_[p]) (-(a : ℚ_[p])) (-(b : ℚ_[p]))) :
    TernaryIsotropic (1 : ℚ_[q]) (-(a : ℚ_[q])) (-(b : ℚ_[q])) := by
  classical
  let r : OddPrime := ⟨q, hq.out, hq2⟩
  let S : Finset OddPrime := insert r (integerOddSupport a ∪ integerOddSupport b)
  have hSa : integerOddSupport a ⊆ S := by
    intro p hp
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
  have hSb : integerOddSupport b ⊆ S := by
    intro p hp
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
  have hprod := integer_product_formula a b ha hb S hSa hSb
  have hre : realSign a b = 1 := (integer_real_isotropic_iff a b).mp hreal
  have htwo : integerTwoAdicSign a b = 1 := by
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (integer_two_isotropic_iff a b ha hb).mp
      (hlocal 2 (Ne.symm hq2))
  rw [hre, htwo, one_mul, one_mul] at hprod
  have hrmem : r ∈ S := Finset.mem_insert_self _ _
  have hreduce : (∏ p ∈ S, @integerOddSign p.val ⟨p.property.1⟩ a b) =
      @integerOddSign r.val ⟨r.property.1⟩ a b := by
    apply Finset.prod_eq_single_of_mem r hrmem
    intro p hp hpr
    letI : Fact p.val.Prime := ⟨p.property.1⟩
    have hpq : p.val ≠ q := by
      intro heq
      exact hpr (Subtype.ext heq)
    exact (HGM.Core.MeyerOddSymbol.hilbertPositive_int_iff_integerOddSign
      p.property.2 a b ha hb).mp (hlocal p.val hpq)
  rw [hreduce] at hprod
  exact (HGM.Core.MeyerOddSymbol.hilbertPositive_int_iff_integerOddSign
    hq2 a b ha hb).mpr hprod

/-- The genuine all-but-one-place principle for an arbitrary nondegenerate
rational diagonal ternary form. The missing place is an odd rational prime. -/
theorem rational_ternary_all_but_one
    (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hreal : TernaryIsotropic (A : ℝ) (B : ℝ) (C : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p]) (C : ℚ_[p])) :
    TernaryIsotropic (A : ℚ_[q]) (B : ℚ_[q]) (C : ℚ_[q]) := by
  obtain ⟨a, b, ha, hb, hnorm⟩ := rational_ternary_hilbert_normalization A B C hA hB hC
  apply (hnorm ℚ_[q]).mpr
  apply integer_hilbert_all_but_one a b ha hb q hq2
  · exact (hnorm ℝ).mp hreal
  · intro p hp hpq
    exact (hnorm ℚ_[p]).mp (hlocal p hpq)

/-- A convenient version returning all finite places, including the one
whose solubility was forced by the product formula. -/
theorem rational_ternary_all_primes
    (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hreal : TernaryIsotropic (A : ℝ) (B : ℝ) (C : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p]) (C : ℚ_[p])) :
    ∀ (p : ℕ) [Fact p.Prime],
      TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p]) (C : ℚ_[p]) := by
  intro p hp
  by_cases hpq : p = q
  · subst p
    exact rational_ternary_all_but_one A B C hA hB hC q hq2 hreal hlocal
  · exact hlocal p hpq

end HGM.Core.MeyerHilbert
