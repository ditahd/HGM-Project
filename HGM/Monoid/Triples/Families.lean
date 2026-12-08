import HGM.Monoid.Triples.Basic
import HGM.Monoid.Triples.FamiliesCyclotomic

/-! # Theorem C and thin families in Part I

Ordinary positivity below is admissibility plus uniform Levelt-path
positivity.  Finite-order positive bases are a separate hypothesis.  Every
arithmetic conclusion concerns the original integral companion group.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

open Polynomial

/-- The structural part of `thm:positivity-thinness` (i), without the
integrality or dimension restriction used for arithmetic thinness. -/
theorem theorem_C_even_structure (T : Triple) (hT : T.Positive) (he : Even T.d) :
    EvenCompanionStructure T.toTriple :=
  evenCompanionStructure_of_core
    (T.toTriple.key_even_structure (T.positive_iff_positiveAdmissible.mp hT) he)

/-- Theorem C(a)(i): the original companion group is thin and free on its
two companion generators, with full symplectic Zariski closure. -/
theorem theorem_C_even (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (he : Even T.d) (hd : 4 ≤ T.d) :
    CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
      EvenCompanionStructure T.toTriple := by
  have h := T.toTriple.key_even (T.positive_iff_positiveAdmissible.mp hT)
    P Q hP hQ he hd
  exact ⟨h.1, evenCompanionStructure_of_core h.2⟩

/-- The structural part of Theorem C(a)(ii), retaining real, potentially
nonintegral, positive factors in the no-cancellation product. -/
theorem theorem_C_odd_product_structure (T : Triple)
    (hprod : T.BinaryPositiveProduct) (ho : Odd T.d) :
    OddCompanionStructure T.toTriple := by
  obtain ⟨A, C, hA, hC, hpq, hqp, heq⟩ := hprod.toCore
  change Odd T.toTriple.d at ho
  rw [heq] at ho ⊢
  exact oddCompanionStructure_of_core (A.key_odd_product_structure C hA hC hpq hqp ho)

/-- Theorem C(a)(ii): only the product defects must be integral; no
integrality hypothesis is imposed on either positive factor. -/
theorem theorem_C_odd_product (T : Triple)
    (hprod : T.BinaryPositiveProduct) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 4 ≤ T.d) :
    CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
      OddCompanionStructure T.toTriple := by
  obtain ⟨A, C, hA, hC, hpq, hqp, rfl⟩ := hprod
  have h := A.toTriple.key_odd_product C.toTriple
    (A.positive_iff_positiveAdmissible.mp hA)
    (C.positive_iff_positiveAdmissible.mp hC) hpq hqp P Q hP hQ ho hd
  exact ⟨h.1, oddCompanionStructure_of_core h.2⟩

/-- Theorem C(a)(iii), including the original companion closure and the
proved Meyer input.  It does not assert an unproved free-product
presentation in the general non-Lorentzian case. -/
theorem theorem_C_odd_nonLorentzian (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.toTriple.Lorentzian) :
    CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.toTriple)
        (CompanionCoordinates.complexGeneratedGroup T.toTriple) =
          HGM.OrthogonalGeneration.orthogonalGroup T.toTriple.companionComplexOmega := by
  have h := T.toTriple.key_odd_nonLorentzian P Q hP hQ
    (T.positive_iff_positiveAdmissible.mp hT) ho hd hnot
  refine ⟨h.1, ?_⟩
  rw [CompanionCoordinates.complexClosure_eq_map, h.2,
    T.toTriple.companion_orthogonalGroup]

/-- All three alternatives of Theorem C(a), with the same original
integral companion group in each conclusion. -/
theorem theorem_C_a (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.d) :
    (Even T.d → CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
      EvenCompanionStructure T.toTriple) ∧
    (Odd T.d → T.BinaryPositiveProduct →
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        OddCompanionStructure T.toTriple) ∧
    (Odd T.d → ¬ T.toTriple.Lorentzian →
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.toTriple)
          (CompanionCoordinates.complexGeneratedGroup T.toTriple) =
            HGM.OrthogonalGeneration.orthogonalGroup T.toTriple.companionComplexOmega) :=
  ⟨fun he => T.theorem_C_even hT P Q hP hQ he hd,
    fun ho hprod => T.theorem_C_odd_product hprod P Q hP hQ ho hd,
    fun ho hnot => T.theorem_C_odd_nonLorentzian hT P Q hP hQ ho hd hnot⟩

/-- `cor:thin-families`, retaining its permitted initial even member and
stating the actual target dimension rather than only a lift count. -/
theorem thin_families (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : T.d + 1 ≤ d ∨ d = T.d ∧ Even T.d) (hd4 : 4 ≤ d) :
    (T.toTriple.raise (d - T.d)).d = d ∧
      CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ ∧
        CompanionFamilyStructure (T.toTriple.raise (d - T.d)) := by
  have h := T.toTriple.theorem_B_a (T.positive_iff_positiveAdmissible.mp hT)
    P Q hP hQ d hd hd4
  exact ⟨h.1, h.2.1, companionFamilyStructure_of_core h.2.2⟩

/-- Theorem C(b): every dimension at least `max {d₀+1, 4}`. -/
theorem theorem_C_b (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : max (T.d + 1) 4 ≤ d) :
    (T.toTriple.raise (d - T.d)).d = d ∧
      CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ ∧
        CompanionFamilyStructure (T.toTriple.raise (d - T.d)) :=
  T.thin_families hT P Q hP hQ d (Or.inl ((le_max_left _ _).trans hd))
    ((le_max_right _ _).trans hd)

/-- `cor:base-families`: the chosen least antiperiod controls both initial
presentations; all dimensions allowed by the corollary are thin, and
the higher members have the even/odd presentations of Theorem C. -/
theorem base_families (T : Triple) (hT : T.PhasedPositiveBase) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    ∃ n : ℕ, BaseCompanionStructure T.toTriple n ∧
      BaseLiftCompanionStructure T.toTriple n ∧
      ∀ k : ℕ, 4 ≤ T.d + k →
        CompanionCoordinates.Thin (T.toTriple.raise k) P Q hP hQ ∧
          (2 ≤ k → CompanionFamilyStructure (T.toTriple.raise k)) := by
  obtain ⟨hbase, n, ⟨C⟩⟩ := hT
  have h := T.toTriple.base_tower_full hbase C P Q hP hQ
  refine ⟨n, baseCompanionStructure_of_core h.1,
    baseLiftCompanionStructure_of_core h.2.1, ?_⟩
  intro k hd
  have hk := h.2.2 k hd
  exact ⟨hk.1, fun hk2 => companionFamilyStructure_of_core (hk.2 hk2)⟩

/-- The prescribed-antiperiod form of `cor:base-families`.  The phased
certificate states that `n` is the base's actual least antiperiod. -/
theorem base_families_with_antiperiod (T : Triple) (hT : T.PhasedPositiveBase)
    {n : ℕ} (C : T.toTriple.EvenPhasedSystem n) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    BaseCompanionStructure T.toTriple n ∧ BaseLiftCompanionStructure T.toTriple n ∧
      ∀ k : ℕ, 4 ≤ T.d + k →
        CompanionCoordinates.Thin (T.toTriple.raise k) P Q hP hQ ∧
          (2 ≤ k → CompanionFamilyStructure (T.toTriple.raise k)) := by
  have h := T.toTriple.base_tower_full hT.1 C P Q hP hQ
  refine ⟨baseCompanionStructure_of_core h.1,
    baseLiftCompanionStructure_of_core h.2.1, ?_⟩
  intro k hd
  have hk := h.2.2 k hd
  exact ⟨hk.1, fun hk2 => companionFamilyStructure_of_core (hk.2 hk2)⟩

/-- The universal target-dimension thinness clause of `cor:base-families`. -/
theorem base_families_at_dimension (T : Triple) (hT : T.PhasedPositiveBase) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : max T.d 4 ≤ d) :
    (T.toTriple.raise (d - T.d)).d = d ∧
      CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ :=
  T.toTriple.theorem_B_c hT P Q hP hQ d
    ((le_max_left _ _).trans hd) ((le_max_right _ _).trans hd)

/-- `cor:phased-groups` for the triple product with a finite-order positive
base.  The marked original companion generators have orders `2` and
`2n`, and generate their asserted free product. -/
theorem phased_product_groups (T U : Triple) (hT : T.Positive)
    (ho : Odd T.d) (hU : U.PhasedPositiveBase) {n : ℕ}
    (C : U.toTriple.EvenPhasedSystem n)
    (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime U.p.poly T.q.poly) :
    FiniteOddCompanionStructure (T.product U).toTriple (2 * n) := by
  have h := T.toTriple.product_odd_base_linear_group U.toTriple
    (T.positive_iff_positiveAdmissible.mp hT) ho hU.1 C hperiod hcop
  apply finiteOddCompanionStructure_of_core h.1 h.2.1 h.2.2.1
  obtain ⟨e⟩ := h.2.2.2.2
  exact ⟨e.trans (MulEquiv.subgroupCongr
    (T.product U).toTriple.modelGeneratedGroup_eq_zpowers_A_B.symm)⟩

/-- The first-lift clause of `cor:phased-groups`, without arithmetic
hypotheses or a dimension cutoff. -/
theorem phased_base_lift_groups (T : Triple) (hT : T.PhasedPositiveBase) :
    ∃ n : ℕ, FiniteOddCompanionStructure T.lift.toTriple (2 * n) := by
  obtain ⟨hbase, n, ⟨C⟩⟩ := hT
  exact ⟨n, (baseLiftCompanionStructure_of_core
    (T.toTriple.base_tower_first_structure hbase C)).finite⟩

/-- The first-lift presentation with the prescribed actual least
antiperiod of the finite-order positive base. -/
theorem phased_base_lift_groups_with_antiperiod (T : Triple)
    (hT : T.PhasedPositiveBase) {n : ℕ} (C : T.toTriple.EvenPhasedSystem n) :
    FiniteOddCompanionStructure T.lift.toTriple (2 * n) :=
  (baseLiftCompanionStructure_of_core
    (T.toTriple.base_tower_first_structure hT.1 C)).finite

end HGM.Monoid.Triples.Triple
