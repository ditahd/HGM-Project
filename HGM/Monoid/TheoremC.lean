import HGM.Monoid.Triples.Families
import HGM.Monoid.Triples.GeneralCore
import HGM.Monoid.Triples.PositiveCompanionInfinitude
import HGM.Monoid.Triples.CompanionInfinitude

/-! # The complete statements of Theorem C

These wrappers retain the existing interfaces and explicitly record
infinitude of the actual companion group along with infinite index and the
marked presentations and full Zariski closures.
-/

noncomputable section
open scoped TensorProduct
open Polynomial

namespace HGM.OrthogonalGeneration

theorem orthogonalGroup_neg {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : orthogonalGroup (-B) = orthogonalGroup B := by
  ext g
  change (∀ x y, -B (g x) (g y) = -B x y) ↔ ∀ x y, B (g x) (g y) = B x y
  simp only [neg_inj]

end HGM.OrthogonalGeneration

namespace HGM.CompanionCoordinates

theorem thin_iff_infinite_cosets (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Thin T P Q hP hQ ↔
      Infinite ((closureIntegralGroup T P Q hP hQ) ⧸
        (rationalGeneratedGroup T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
          ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
          ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)).subgroupOf
            (closureIntegralGroup T P Q hP hQ)) := by
  exact Subgroup.index_eq_zero_iff_infinite

/-- Thinness includes infinitude of the group as well as an infinite actual
coset space in the integral points of its complex polynomial closure. -/
theorem thin_iff_infinite_and_infinite_cosets (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Thin T P Q hP hQ ↔ Infinite T.companionRealGroup ∧
      Infinite ((closureIntegralGroup T P Q hP hQ) ⧸
        (rationalGeneratedGroup T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
          ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
          ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)).subgroupOf
            (closureIntegralGroup T P Q hP hQ)) := by
  constructor
  · intro h
    exact ⟨infinite_realGroup_of_thin T P Q hP hQ h,
      (thin_iff_infinite_cosets T P Q hP hQ).mp h⟩
  · intro h
    exact (thin_iff_infinite_cosets T P Q hP hQ).mpr h.2

/-- The rational-to-complex map acts by genuine scalar extension on every
rational vector and every rational automorphism. -/
theorem complexHom_apply_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : RationalCoordinates T ≃ₗ[ℚ] RationalCoordinates T) (v : RationalCoordinates T) :
    complexHom T P Q hP hQ g ((1 : ℂ) ⊗ₜ[ℝ] (fun i => (v i : ℝ))) =
      (1 : ℂ) ⊗ₜ[ℝ] (fun i => (g v i : ℝ)) := by
  let E := rationalCoordinates T Q hQ
  let s := sigma T (n := T.d - 1) (by have := T.dimension_pos; omega)
  apply (complexSigma T).injective
  change complexSigma T
    (HGM.linearAutConj (complexSigma T).symm
      (T.rationalComplexHom P Q hP hQ ((HGM.linearAutConj E).symm g))
        ((1 : ℂ) ⊗ₜ[ℝ] (fun i => (v i : ℝ)))) = _
  rw [HGM.linearAutConj_apply, LinearEquiv.apply_symm_apply]
  change T.complexEquiv (T.realExtension P Q hP hQ ((HGM.linearAutConj E).symm g))
      ((1 : ℂ) ⊗ₜ[ℝ] s (fun i => (v i : ℝ))) =
    (1 : ℂ) ⊗ₜ[ℝ] s (fun i => (g v i : ℝ))
  rw [← rationalCoordinates_symm_cast T Q hQ v,
    ← rationalCoordinates_symm_cast T Q hQ (g v),
    HGM.Triple.complexEquiv_tmul, HGM.Triple.realExtension_apply_rational]
  have hr : ((HGM.linearAutConj E).symm g) (E.symm v) = E.symm (g v) := by
    change E.symm (g (E (E.symm v))) = E.symm (g v)
    rw [E.apply_symm_apply]
  exact congrArg (fun a : T.rationalStates => (1 : ℂ) ⊗ₜ[ℝ] (a : T.ModelSpace)) hr

end HGM.CompanionCoordinates

namespace HGM.Triple

theorem lorentzian_iff_normalized_signature (T : HGM.Triple)
    (ha : T.Admissible) (ho : Odd T.d) (hd : 3 ≤ T.d) :
    T.Lorentzian ↔ ∃ F : T.ModelSpace ≃ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (T.d - 1))),
      ∀ v w, (-T.omegaForm) v w = HGM.Lorentz.pairing (F v) (F w) := by
  simp only [Lorentzian, HasLorentzSignature, LorentzSpatial,
    ha, ho, hd, true_and, and_true, one_mul]
  rfl

end HGM.Triple

namespace HGM.Monoid.Triples.OddCompanionStructure

theorem dense_normalizedQ {T : HGM.Triple} (h : OddCompanionStructure T) :
    HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
      (CompanionCoordinates.complexGeneratedGroup T) =
        HGM.OrthogonalGeneration.orthogonalGroup (-T.companionComplexOmega) := by
  rw [HGM.OrthogonalGeneration.orthogonalGroup_neg]
  exact h.dense

end HGM.Monoid.Triples.OddCompanionStructure

namespace HGM.Monoid.Triples.Triple

theorem binaryPositiveProduct_iff_cancellation_one (T : Triple) :
    T.BinaryPositiveProduct ↔ ∃ A C : Triple, A.Positive ∧ C.Positive ∧
      (A.toTriple.cancellation C.toTriple).poly = 1 ∧ T = A.product C := by
  constructor
  · rintro ⟨A, C, hA, hC, hpq, hqp, heq⟩
    exact ⟨A, C, hA, hC,
      (A.toTriple.cancellation_eq_one_iff C.toTriple).mpr ⟨hpq, hqp⟩, heq⟩
  · rintro ⟨A, C, hA, hC, hcancel, heq⟩
    have hc := (A.toTriple.cancellation_eq_one_iff C.toTriple).mp hcancel
    exact ⟨A, C, hA, hC, hc.1, hc.2, heq⟩

theorem companionGroup_infinite_of_positive (T : Triple) (hT : T.Positive)
    (hd : 2 ≤ T.d) : Infinite T.toTriple.companionRealGroup :=
  T.toTriple.companionRealGroup_infinite_of_positive
    (T.positive_iff_positiveAdmissible.mp hT) hd

theorem theorem_C_even_structure_complete (T : Triple) (hT : T.Positive)
    (he : Even T.d) : Infinite T.toTriple.companionRealGroup ∧
      EvenCompanionStructure T.toTriple := by
  have hd : 0 < T.d := T.toTriple.dimension_pos
  have hdim : 2 ≤ T.d := by obtain ⟨n, hn⟩ := he; omega
  exact ⟨T.companionGroup_infinite_of_positive hT hdim, T.theorem_C_even_structure hT he⟩

theorem theorem_C_odd_product_structure_complete (T : Triple)
    (hprod : T.BinaryPositiveProduct) (ho : Odd T.d) :
    Infinite T.toTriple.companionRealGroup ∧ OddCompanionStructure T.toTriple := by
  have hd : 3 ≤ T.d := by
    obtain ⟨A, C, _, _, hpq, hqp, heq⟩ := hprod.toCore
    change 3 ≤ T.toTriple.d
    rw [heq]
    apply A.positive_product_odd_dimension C hpq hqp
    simpa only [← heq] using ho
  exact ⟨T.toTriple.companionRealGroup_infinite_of_positive_odd
    (T.positive_iff_positiveAdmissible.mp hprod.positive) ho hd,
    T.theorem_C_odd_product_structure hprod ho⟩

theorem theorem_C_even_complete (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) (hd : 4 ≤ T.d) :
    Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        EvenCompanionStructure T.toTriple := by
  have h := T.theorem_C_even hT P Q hP hQ he hd
  exact ⟨T.companionGroup_infinite_of_positive hT (by omega), h.1, h.2⟩

theorem theorem_C_odd_product_complete (T : Triple) (hprod : T.BinaryPositiveProduct)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d) (hd : 4 ≤ T.d) :
    Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        OddCompanionStructure T.toTriple := by
  have h := T.theorem_C_odd_product hprod P Q hP hQ ho hd
  exact ⟨T.companionGroup_infinite_of_positive hprod.positive (by omega), h.1, h.2⟩

/-- C(a)(iii), with group infinitude proved directly from the source's odd
positivity and trace inequality, independently of the thinness predicate. -/
theorem theorem_C_odd_nonLorentzian_complete (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.toTriple.Lorentzian) :
    Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.toTriple)
          (CompanionCoordinates.complexGeneratedGroup T.toTriple) =
            HGM.OrthogonalGeneration.orthogonalGroup T.toTriple.companionComplexOmega := by
  have h := T.theorem_C_odd_nonLorentzian hT P Q hP hQ ho hd hnot
  exact ⟨T.toTriple.companionRealGroup_infinite_of_positive_odd
    (T.positive_iff_positiveAdmissible.mp hT) ho (by change 3 ≤ T.d; omega), h.1, h.2⟩

theorem theorem_C_odd_nonLorentzian_normalizedQ_complete (T : Triple)
    (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.toTriple.Lorentzian) :
    Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.toTriple)
          (CompanionCoordinates.complexGeneratedGroup T.toTriple) =
            HGM.OrthogonalGeneration.orthogonalGroup (-T.toTriple.companionComplexOmega) := by
  rw [HGM.OrthogonalGeneration.orthogonalGroup_neg]
  exact T.theorem_C_odd_nonLorentzian_complete hT P Q hP hQ ho hd hnot

theorem theorem_C_a_complete (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.d) :
    (Even T.d → Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧ EvenCompanionStructure T.toTriple) ∧
    (Odd T.d → T.BinaryPositiveProduct → Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧ OddCompanionStructure T.toTriple) ∧
    (Odd T.d → ¬ T.toTriple.Lorentzian → Infinite T.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.toTriple)
          (CompanionCoordinates.complexGeneratedGroup T.toTriple) =
            HGM.OrthogonalGeneration.orthogonalGroup T.toTriple.companionComplexOmega) :=
  ⟨fun he => T.theorem_C_even_complete hT P Q hP hQ he hd,
    fun ho hp => T.theorem_C_odd_product_complete hp P Q hP hQ ho hd,
    fun ho hn => T.theorem_C_odd_nonLorentzian_complete hT P Q hP hQ ho hd hn⟩

theorem theorem_C_b_complete (T : Triple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (d : ℕ)
    (hd : T.d + 1 ≤ d ∨ (d = T.d ∧ Even T.d)) (hd4 : 4 ≤ d) :
    (T.toTriple.raise (d - T.d)).d = d ∧
      Infinite (T.toTriple.raise (d - T.d)).companionRealGroup ∧
      CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ ∧
      CompanionFamilyStructure (T.toTriple.raise (d - T.d)) ∧
      (Even d → EvenCompanionStructure (T.toTriple.raise (d - T.d))) ∧
      (Odd d → OddCompanionStructure (T.toTriple.raise (d - T.d))) := by
  rcases hd with hgt | ⟨rfl, hev⟩
  · have h := T.theorem_C_b hT P Q hP hQ d (max_le hgt hd4)
    have hi := (T.toTriple.raise (d - T.d)).companionRealGroup_infinite_of_positive
      (T.toTriple.raise_positiveAdmissible (T.positive_iff_positiveAdmissible.mp hT) _)
      (by rw [h.1]; omega)
    exact ⟨h.1, hi, h.2.1, h.2.2,
      fun he => h.2.2.even (h.1.symm ▸ he), fun ho => h.2.2.odd (h.1.symm ▸ ho)⟩
  · have he := T.theorem_C_even_complete hT P Q hP hQ hev hd4
    have hdim : (T.toTriple.raise (T.d - T.d)).d = T.d := by simp [HGM.Triple.raise_zero]
    have hi := (T.toTriple.raise (T.d - T.d)).companionRealGroup_infinite_of_positive
      (T.toTriple.raise_positiveAdmissible (T.positive_iff_positiveAdmissible.mp hT) _)
      (by rw [hdim]; omega)
    refine ⟨hdim, hi,
      by simpa only [Nat.sub_self, HGM.Triple.raise_zero] using he.2.1,
      by simpa only [Nat.sub_self, HGM.Triple.raise_zero] using
        (Or.inl he.2.2 : CompanionFamilyStructure T.toTriple),
      fun _ => by simpa only [Nat.sub_self, HGM.Triple.raise_zero] using he.2.2,
      fun ho => (Nat.not_odd_iff_even.mpr hev ho).elim⟩

end HGM.Monoid.Triples.Triple

namespace HGM.Monoid.Triples

theorem generalPositiveBinaryProduct_iff_cancellation_one (T : GeneralTriple) :
    GeneralPositiveBinaryProduct T ↔ ∃ A C : GeneralTriple,
      GeneralPositive A ∧ GeneralPositive C ∧
      (A.cancellation C).poly = 1 ∧ T = A.product C := by
  constructor
  · rintro ⟨A, C, hA, hC, hpq, hqp, heq⟩
    exact ⟨A, C, hA, hC, (A.cancellation_eq_one_iff C).mpr ⟨hpq, hqp⟩, heq⟩
  · rintro ⟨A, C, hA, hC, hcancel, heq⟩
    have hc := (A.cancellation_eq_one_iff C).mp hcancel
    exact ⟨A, C, hA, hC, hc.1, hc.2, heq⟩

theorem general_theorem_C_even_complete (T : GeneralTriple) (hT : GeneralPositive T)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) (hd : 4 ≤ T.d) :
    Infinite T.companionRealGroup ∧ CompanionCoordinates.Thin T P Q hP hQ ∧
      EvenCompanionStructure T := by
  have h := general_theorem_C_even T hT P Q hP hQ he hd
  exact ⟨T.companionRealGroup_infinite_of_positive
    ((generalPositive_iff_positiveAdmissible T).mp hT) (by omega), h.1, h.2⟩

theorem general_theorem_C_odd_product_complete (T : GeneralTriple)
    (hprod : GeneralPositiveBinaryProduct T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d) (hd : 4 ≤ T.d) :
    Infinite T.companionRealGroup ∧ CompanionCoordinates.Thin T P Q hP hQ ∧
      OddCompanionStructure T := by
  have h := general_theorem_C_odd_product T hprod P Q hP hQ ho hd
  have hp := ((generalPositiveBinaryProduct_iff T).mp hprod).positiveAdmissible
  exact ⟨T.companionRealGroup_infinite_of_positive_odd hp ho (by omega), h.1, h.2⟩

theorem general_theorem_C_odd_nonLorentzian_complete (T : GeneralTriple)
    (hT : GeneralPositive T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.Lorentzian) :
    Infinite T.companionRealGroup ∧ CompanionCoordinates.Thin T P Q hP hQ ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
        (CompanionCoordinates.complexGeneratedGroup T) =
          HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega := by
  have h := general_theorem_C_odd_nonLorentzian T hT P Q hP hQ ho hd hnot
  exact ⟨T.companionRealGroup_infinite_of_positive_odd
    ((generalPositive_iff_positiveAdmissible T).mp hT) ho (by omega), h.1, h.2⟩

theorem general_theorem_C_odd_nonLorentzian_normalizedQ_complete (T : GeneralTriple)
    (hT : GeneralPositive T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.Lorentzian) :
    Infinite T.companionRealGroup ∧ CompanionCoordinates.Thin T P Q hP hQ ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
        (CompanionCoordinates.complexGeneratedGroup T) =
          HGM.OrthogonalGeneration.orthogonalGroup (-T.companionComplexOmega) := by
  rw [HGM.OrthogonalGeneration.orthogonalGroup_neg]
  exact general_theorem_C_odd_nonLorentzian_complete T hT P Q hP hQ ho hd hnot

theorem general_theorem_C_a_complete (T : GeneralTriple) (hT : GeneralPositive T)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.d) :
    (Even T.d → Infinite T.companionRealGroup ∧
      CompanionCoordinates.Thin T P Q hP hQ ∧ EvenCompanionStructure T) ∧
    (Odd T.d → GeneralPositiveBinaryProduct T → Infinite T.companionRealGroup ∧
      CompanionCoordinates.Thin T P Q hP hQ ∧ OddCompanionStructure T) ∧
    (Odd T.d → ¬ T.Lorentzian → Infinite T.companionRealGroup ∧
      CompanionCoordinates.Thin T P Q hP hQ ∧
        HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
          (CompanionCoordinates.complexGeneratedGroup T) =
            HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega) :=
  ⟨fun he => general_theorem_C_even_complete T hT P Q hP hQ he hd,
    fun ho hp => general_theorem_C_odd_product_complete T hp P Q hP hQ ho hd,
    fun ho hn => general_theorem_C_odd_nonLorentzian_complete T hT P Q hP hQ ho hd hn⟩

theorem general_theorem_C_b_complete (T : GeneralTriple) (hT : GeneralPositive T)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (d : ℕ)
    (hd : T.d + 1 ≤ d ∨ (d = T.d ∧ Even T.d)) (hd4 : 4 ≤ d) :
    (T.raise (d - T.d)).d = d ∧ Infinite (T.raise (d - T.d)).companionRealGroup ∧
      CompanionCoordinates.Thin (T.raise (d - T.d)) P Q hP hQ ∧
      CompanionFamilyStructure (T.raise (d - T.d)) ∧
      (Even d → EvenCompanionStructure (T.raise (d - T.d))) ∧
      (Odd d → OddCompanionStructure (T.raise (d - T.d))) := by
  rcases hd with hgt | ⟨rfl, hev⟩
  · have h := general_theorem_C_b T hT P Q hP hQ d (max_le hgt hd4)
    have hi := (T.raise (d - T.d)).companionRealGroup_infinite_of_positive
      (T.raise_positiveAdmissible ((generalPositive_iff_positiveAdmissible T).mp hT) _)
      (by rw [h.1]; omega)
    exact ⟨h.1, hi, h.2.1, h.2.2,
      fun he => h.2.2.even (h.1.symm ▸ he), fun ho => h.2.2.odd (h.1.symm ▸ ho)⟩
  · have he := general_theorem_C_even_complete T hT P Q hP hQ hev hd4
    have hdim : (T.raise (T.d - T.d)).d = T.d := by simp [HGM.Triple.raise_zero]
    have hi := (T.raise (T.d - T.d)).companionRealGroup_infinite_of_positive
      (T.raise_positiveAdmissible ((generalPositive_iff_positiveAdmissible T).mp hT) _)
      (by rw [hdim]; omega)
    refine ⟨hdim, hi,
      by simpa only [Nat.sub_self, HGM.Triple.raise_zero] using he.2.1,
      by simpa only [Nat.sub_self, HGM.Triple.raise_zero] using
        (Or.inl he.2.2 : CompanionFamilyStructure T),
      fun _ => by simpa only [Nat.sub_self, HGM.Triple.raise_zero] using he.2.2,
      fun ho => (Nat.not_odd_iff_even.mpr hev ho).elim⟩

end HGM.Monoid.Triples
