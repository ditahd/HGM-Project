import HGM.Core.Meyer.GlobalInduction
import HGM.Core.Meyer.GlobalSplit
import HGM.Core.Meyer.Local
import HGM.Core.Meyer.Reduction

/-!
# Conditional completion of the rational four- and five-variable argument

The final statements expose exactly three outstanding arithmetic inputs:
ternary local-to-global, ternary all-but-one completion, and prime selection
of a locally common value. They do not assert those inputs. Every remaining
sign arrangement, coordinate permutation, local-five input and common-value
assembly is carried out here.
-/

namespace HGM.Core.Meyer

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem everywhereIsotropic_reindex_iff (e : ι ≃ κ) (a : κ → ℚ) :
    EverywhereIsotropic (fun i => a (e i)) ↔ EverywhereIsotropic a := by
  constructor
  · rintro ⟨hr, hp⟩
    exact ⟨(isotropic_reindex_iff e _).mp hr,
      fun p _ => (isotropic_reindex_iff e _).mp (hp p)⟩
  · rintro ⟨hr, hp⟩
    exact ⟨(isotropic_reindex_iff e _).mpr hr,
      fun p _ => (isotropic_reindex_iff e _).mpr (hp p)⟩

/-- The common-value consequence of the prime-squareclass construction.
This is an explicit input proposition, not a theorem of prime selection. -/
def PrimeCommonValueSelection : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ℚ) (b : κ → ℚ),
    Fintype.card ι = 2 → (Fintype.card κ = 2 ∨ Fintype.card κ = 3) →
    (∀ i, a i ≠ 0) → (∀ j, b j ≠ 0) →
    (∃ i, 0 < a i) → (∃ j, 0 < b j) →
    (∀ (p : ℕ) [Fact p.Prime],
      Isotropic (fun i => ((difference a b i : ℚ) : ℚ_[p]))) →
    ∃ (t : ℚ) (q : ℕ) (hq : q.Prime), 0 < t ∧ q ≠ 2 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ q →
        Represents (fun i => (a i : ℚ_[p])) (t : ℚ_[p]) ∧
        Represents (fun j => (b j : ℚ_[p])) (t : ℚ_[p])) ∧
      (letI : Fact q.Prime := ⟨hq⟩; ∀ j, ‖(b j : ℚ_[q])‖ = 1)

theorem real_common_of_positive_coefficients
    (a : ι → ℚ) (b : κ → ℚ)
    (ha : ∃ i, 0 < a i) (hb : ∃ j, 0 < b j) (t : ℚ) (ht : 0 < t) :
    Represents (fun i => (a i : ℝ)) (t : ℝ) ∧
      Represents (fun j => (b j : ℝ)) (t : ℝ) := by
  have htR : 0 ≤ (t : ℝ) := by exact_mod_cast ht.le
  constructor
  · apply represents_real_of_positive_coefficient _ _ _ htR
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, by exact_mod_cast hi⟩
  · apply represents_real_of_positive_coefficient _ _ _ htR
    obtain ⟨j, hj⟩ := hb
    exact ⟨j, by exact_mod_cast hj⟩

/-- The genuine four-variable induction step, conditional only on the
three named arithmetic inputs. It applies to every finite coordinate type
of cardinality four. -/
theorem rationalLocalGlobal_four
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (hselection : PrimeCommonValueSelection) : RationalLocalGlobal 4 := by
  intro ι _ a hcard ha hlocal
  let e : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let a' : Fin 4 → ℚ := fun i => a (e i)
  have ha' : ∀ i, a' i ≠ 0 := fun i => ha (e i)
  have hl' : EverywhereIsotropic a' := (everywhereIsotropic_reindex_iff e a).mpr hlocal
  obtain ⟨hp, hn⟩ := signs_of_real_isotropic a' ha' hl'.1
  obtain ⟨g, h, f, hf, hg, hh, hgp, hhp⟩ :=
    exists_reindexed_difference 2 (by decide) a' ha' hp hn
  have hdiff : EverywhereIsotropic (difference g h) := by
    rw [hf]
    exact (everywhereIsotropic_reindex_iff f a').mpr hl'
  obtain ⟨t, q, hq, ht, hodd, htlocal, _⟩ :=
    hselection g h (by simp) (Or.inl (by simp)) hg hh hgp hhp hdiff.2
  have hiso : Isotropic (difference g h) :=
    isotropic_binary_difference_of_local_common_except hthree hcompletion g h
      (by simp) (by simp) hg hh t ht.ne' q hq hodd
      (real_common_of_positive_coefficients g h hgp hhp t ht) htlocal
  apply (isotropic_reindex_iff e a).mp
  apply (isotropic_reindex_iff f a').mp
  simpa only [hf] using hiso

/-- The five-variable theorem reduced to the same three arithmetic
inputs. All p-adic five-variable statements used here are already proved. -/
theorem diagonal_five_of_ternary_inputs
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (hselection : PrimeCommonValueSelection)
    (a : Fin 5 → ℚ) (ha : ∀ i, a i ≠ 0)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) : Isotropic a := by
  obtain ⟨g, h, f, hf, hg, hh, hgp, hhp⟩ :=
    exists_reindexed_difference 3 (by decide) a ha hpos hneg
  have hdiff : ∀ (p : ℕ) [Fact p.Prime],
      Isotropic (fun i => ((difference g h i : ℚ) : ℚ_[p])) := by
    intro p hp
    rw [hf]
    apply (isotropic_reindex_iff f (fun i => (a i : ℚ_[p]))).mpr
    exact HGM.Core.MeyerLocal.padic_diagonal_five_isotropic _
  obtain ⟨t, q, hq, ht, hodd, htlocal, hunit⟩ :=
    hselection g h (by simp) (Or.inr (by simp)) hg hh hgp hhp hdiff
  apply (isotropic_reindex_iff f a).mp
  rw [← hf]
  exact isotropic_binary_ternary_difference_of_local_common_except hthree hcompletion
    (rationalLocalGlobal_four hthree hcompletion hselection) g h
    (by simp) (by simp) hg hh t ht.ne' q hq hodd hunit
    (real_common_of_positive_coefficients g h hgp hhp t ht) htlocal

/-- The final linear-algebra reduction, still transparently conditional
on the three unproved arithmetic propositions above. -/
theorem meyer_of_ternary_inputs
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (hselection : PrimeCommonValueSelection)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    [FiniteDimensional ℚ V] (hdim : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ x : V, Q x x < 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  apply HGM.Core.MeyerReduction.isotropic_of_diagonal_five _ Q hQ hnd hdim hpos hneg
  intro a ha hp hn
  exact diagonal_five_of_ternary_inputs hthree hcompletion hselection a ha hp hn

end HGM.Core.Meyer
