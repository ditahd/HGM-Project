import HGM.Core.Meyer.GlobalAssembly
import HGM.Core.Meyer.PrimeSquareclass
import HGM.Core.Meyer.BadPrimes

/-!
# From prime-squareclass selection to a locally common value

This file derives the exact prime-selection input used by the four- and
five-variable induction. It uses actual local common values, the finite set
of nonunit coefficient primes, and the proved arithmetic selector. No
rational local-to-global theorem is used in constructing the selected value.
-/

noncomputable section

namespace HGM.Core.Meyer

open HGM.Core.MeyerPrimeSelection

local instance primeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- The common-value prime-selection proposition is supplied by the actual
CRT, Dirichlet and local-squareclass construction. -/
theorem primeCommonValueSelection : PrimeCommonValueSelection := by
  classical
  intro ι κ _ _ a b hcarda hcardb ha hb _ _ hlocal
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty κ := Fintype.card_pos_iff.mp (by rcases hcardb with h | h <;> omega)
  let c := difference a b
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    cases i with
    | inl i => exact ha i
    | inr j => exact neg_ne_zero.mpr (hb j)
  let s := badPrimes c
  have hcommon (p : Nat.Primes) (_hp : p ∈ s) :
      ∃ v : ℚ_[p], v ≠ 0 ∧
        Represents (fun i => (a i : ℚ_[p])) v ∧
        Represents (fun j => (b j : ℚ_[p])) v := by
    apply exists_nonzero_common_of_isotropic_difference
      (fun i => (a i : ℚ_[p])) (fun j => (b j : ℚ_[p]))
      (fun i => (Rat.cast_ne_zero (α := ℚ_[p])).mpr (ha i))
      (fun j => (Rat.cast_ne_zero (α := ℚ_[p])).mpr (hb j))
    have heq : difference (fun i => (a i : ℚ_[p])) (fun j => (b j : ℚ_[p])) =
        (fun i => ((difference a b i : ℚ) : ℚ_[p])) := by
      funext i
      cases i <;> simp [difference]
    rw [heq]
    exact hlocal p
  choose v hv hva hvb using hcommon
  obtain ⟨t, q, ht, hqB, hq, hqs, hclass, htunit⟩ :=
    prime_squareclass_selection s v hv 2
  have hodd : q ≠ 2 := by omega
  let Q : Nat.Primes := ⟨q, hq⟩
  have hQ : Q ∉ s := by
    intro hmem
    exact (lt_irrefl q) (hqs Q hmem)
  have hunit (p : Nat.Primes) (hp : p ∉ s) :
      (∀ i, ‖(a i : ℚ_[p])‖ = 1) ∧ (∀ j, ‖(b j : ℚ_[p])‖ = 1) := by
    constructor
    · intro i
      exact norm_coefficient_eq_one_of_not_mem c hc p hp (.inl i)
    · intro j
      simpa only [c, difference, Sum.elim_inr, Rat.cast_neg, norm_neg] using
        norm_coefficient_eq_one_of_not_mem c hc p hp (.inr j)
  refine ⟨t, q, hq, ht, hodd, ?_, ?_⟩
  · intro p hp hpq
    let P : Nat.Primes := ⟨p, hp.out⟩
    by_cases hP : P ∈ s
    · obtain ⟨r, _, hr⟩ := hclass P hP
      rw [hr]
      exact ⟨represents_mul_sq _ _ r (hva P hP), represents_mul_sq _ _ r (hvb P hP)⟩
    · have hpodd : p ≠ 2 := by
        intro heq
        apply hP
        have hPtwo : P = ⟨2, Nat.prime_two⟩ := Subtype.ext heq
        rw [hPtwo]
        exact two_mem_badPrimes c
      have hca : 2 ≤ Fintype.card ι := by omega
      have hcb : 2 ≤ Fintype.card κ := by rcases hcardb with h | h <;> omega
      exact ⟨represents_padic_of_norm_eq_one hpodd _ hca (hunit P hP).1 _
          (htunit P hP hpq),
        represents_padic_of_norm_eq_one hpodd _ hcb (hunit P hP).2 _
          (htunit P hP hpq)⟩
  · exact (hunit Q hQ).2

/-- Once the two remaining ternary arithmetic inputs are supplied, prime
selection introduces no further assumption in the four-variable theorem. -/
theorem rationalLocalGlobal_four_of_ternary_inputs
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion) :
    RationalLocalGlobal 4 :=
  rationalLocalGlobal_four hthree hcompletion primeCommonValueSelection

/-- The remaining arithmetic boundary for the diagonal five-variable
theorem consists precisely of the two named ternary statements. -/
theorem diagonal_five_of_two_ternary_inputs
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    (a : Fin 5 → ℚ) (ha : ∀ i, a i ≠ 0)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) : Isotropic a :=
  diagonal_five_of_ternary_inputs hthree hcompletion primeCommonValueSelection a ha hpos hneg

theorem meyer_of_two_ternary_inputs
    (hthree : RationalLocalGlobal 3) (hcompletion : TernaryPrimeCompletion)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    [FiniteDimensional ℚ V] (hdim : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ x : V, Q x x < 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 :=
  meyer_of_ternary_inputs hthree hcompletion primeCommonValueSelection Q hQ hnd hdim hpos hneg

end HGM.Core.Meyer
