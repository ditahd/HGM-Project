import HGM.Monoid.Triples.System
import HGM.Monoid.Triples.FamiliesData

/-! # The extension to general defects

Remark `rem:off-circle` drops root location, while retaining monicity,
reciprocity, even degree and exclusion of the two endpoints. These are
exactly the older general defect data. Positivity here is still the new
literal uniform graph predicate, and includes admissibility.
-/

noncomputable section

namespace HGM.Monoid.Triples

abbrev GeneralCorePoly := HGM.CorePoly
abbrev GeneralTriple := HGM.Triple

def GeneralPositive (T : GeneralTriple) : Prop :=
  T.Admissible ∧ HGM.Reversible.PathPositive T.system

theorem generalPositive_iff_positiveAdmissible (T : GeneralTriple) :
    GeneralPositive T ↔ T.PositiveAdmissible := by
  constructor
  · rintro ⟨ha, hpath⟩
    rcases Nat.even_or_odd T.d with he | ho
    · exact (T.positiveAdmissible_even_iff ha he).mpr
        ((HGM.Reversible.pathPositive_iff_evenPaired T.system (T.system_sign_even he)).mp hpath)
    · exact (T.positiveAdmissible_iff_oddPaired ha ho).mpr
        ((HGM.Reversible.pathPositive_iff_oddPaired T.system (T.system_sign_odd ho)).mp hpath)
  · intro hp
    refine ⟨hp.1, ?_⟩
    rcases Nat.even_or_odd T.d with he | ho
    · exact (HGM.Reversible.pathPositive_iff_evenPaired T.system (T.system_sign_even he)).mpr
        ((T.positiveAdmissible_even_iff hp.1 he).mp hp)
    · exact (HGM.Reversible.pathPositive_iff_oddPaired T.system (T.system_sign_odd ho)).mpr
        ((T.positiveAdmissible_iff_oddPaired hp.1 ho).mp hp)

theorem paperPositive_iff_generalPositive (T : Triple) :
    T.Positive ↔ GeneralPositive T.toTriple := Iff.rfl

theorem generalPositive_product (T U : GeneralTriple)
    (hT : GeneralPositive T) (hU : GeneralPositive U) : GeneralPositive (T.product U) :=
  (generalPositive_iff_positiveAdmissible _).mpr
    (T.product_positiveAdmissible U ((generalPositive_iff_positiveAdmissible T).mp hT)
      ((generalPositive_iff_positiveAdmissible U).mp hU))

theorem generalPositive_lift (T : GeneralTriple) (hT : GeneralPositive T) :
    GeneralPositive T.lift :=
  (generalPositive_iff_positiveAdmissible _).mpr
    (T.lift_positiveAdmissible ((generalPositive_iff_positiveAdmissible T).mp hT))

theorem generalPositive_raise (T : GeneralTriple) (hT : GeneralPositive T) (k : ℕ) :
    GeneralPositive (T.raise k) :=
  (generalPositive_iff_positiveAdmissible _).mpr
    (T.raise_positiveAdmissible ((generalPositive_iff_positiveAdmissible T).mp hT) k)

/-- The whole separated-table clause of Theorem `thm:products` survives
without a root-location assumption. -/
theorem generalPositive_product_separated (T U : GeneralTriple)
    (hT : GeneralPositive T) (hU : GeneralPositive U)
    (ho : Odd T.d) (he : Even U.d) (hqp : IsCoprime U.p.poly T.q.poly) :
    Odd (T.product U).d ∧ ∃ P : (T.product U).OddPairedSystem, P.Separated :=
  T.product_odd_even_separated U ((generalPositive_iff_positiveAdmissible T).mp hT)
    ((generalPositive_iff_positiveAdmissible U).mp hU) ho he hqp

def GeneralPositiveBinaryProduct (T : GeneralTriple) : Prop :=
  ∃ A C : GeneralTriple, GeneralPositive A ∧ GeneralPositive C ∧
    IsCoprime A.p.poly C.q.poly ∧ IsCoprime C.p.poly A.q.poly ∧ T = A.product C

theorem generalPositiveBinaryProduct_iff (T : GeneralTriple) :
    GeneralPositiveBinaryProduct T ↔ T.PositiveBinaryProduct := by
  constructor
  · rintro ⟨A, C, hA, hC, hpq, hqp, heq⟩
    exact ⟨A, C, (generalPositive_iff_positiveAdmissible A).mp hA,
      (generalPositive_iff_positiveAdmissible C).mp hC, hpq, hqp, heq⟩
  · rintro ⟨A, C, hA, hC, hpq, hqp, heq⟩
    exact ⟨A, C, (generalPositive_iff_positiveAdmissible A).mpr hA,
      (generalPositive_iff_positiveAdmissible C).mpr hC, hpq, hqp, heq⟩

section TheoremC

open Polynomial

theorem general_theorem_C_even_structure (T : GeneralTriple)
    (hT : GeneralPositive T) (he : Even T.d) : EvenCompanionStructure T :=
  evenCompanionStructure_of_core
    (T.key_even_structure ((generalPositive_iff_positiveAdmissible T).mp hT) he)

theorem general_theorem_C_even (T : GeneralTriple) (hT : GeneralPositive T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) (hd : 4 ≤ T.d) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ EvenCompanionStructure T := by
  have h := T.key_even ((generalPositive_iff_positiveAdmissible T).mp hT)
    P Q hP hQ he hd
  exact ⟨h.1, evenCompanionStructure_of_core h.2⟩

theorem general_theorem_C_odd_product_structure (T : GeneralTriple)
    (hprod : GeneralPositiveBinaryProduct T) (ho : Odd T.d) : OddCompanionStructure T := by
  obtain ⟨A, C, hA, hC, hpq, hqp, rfl⟩ := hprod
  exact oddCompanionStructure_of_core (A.key_odd_product_structure C
    ((generalPositive_iff_positiveAdmissible A).mp hA)
    ((generalPositive_iff_positiveAdmissible C).mp hC) hpq hqp ho)

theorem general_theorem_C_odd_product (T : GeneralTriple)
    (hprod : GeneralPositiveBinaryProduct T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d) (hd : 4 ≤ T.d) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ OddCompanionStructure T := by
  obtain ⟨A, C, hA, hC, hpq, hqp, rfl⟩ := hprod
  have h := A.key_odd_product C ((generalPositive_iff_positiveAdmissible A).mp hA)
    ((generalPositive_iff_positiveAdmissible C).mp hC) hpq hqp P Q hP hQ ho hd
  exact ⟨h.1, oddCompanionStructure_of_core h.2⟩

theorem general_theorem_C_odd_nonLorentzian (T : GeneralTriple)
    (hT : GeneralPositive T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d) (hd : 4 ≤ T.d)
    (hnot : ¬ T.Lorentzian) :
    CompanionCoordinates.Thin T P Q hP hQ ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
        (CompanionCoordinates.complexGeneratedGroup T) =
          HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega := by
  have h := T.key_odd_nonLorentzian P Q hP hQ
    ((generalPositive_iff_positiveAdmissible T).mp hT) ho hd hnot
  refine ⟨h.1, ?_⟩
  rw [CompanionCoordinates.complexClosure_eq_map, h.2, T.companion_orthogonalGroup]

/-- Every alternative of Theorem C(a), with integral general defects. -/
theorem general_theorem_C_a (T : GeneralTriple) (hT : GeneralPositive T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.d) :
    (Even T.d → CompanionCoordinates.Thin T P Q hP hQ ∧ EvenCompanionStructure T) ∧
    (Odd T.d → GeneralPositiveBinaryProduct T →
      CompanionCoordinates.Thin T P Q hP hQ ∧ OddCompanionStructure T) ∧
    (Odd T.d → ¬ T.Lorentzian → CompanionCoordinates.Thin T P Q hP hQ ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
        (CompanionCoordinates.complexGeneratedGroup T) =
          HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega) :=
  ⟨fun he => general_theorem_C_even T hT P Q hP hQ he hd,
    fun ho hp => general_theorem_C_odd_product T hp P Q hP hQ ho hd,
    fun ho hn => general_theorem_C_odd_nonLorentzian T hT P Q hP hQ ho hd hn⟩

/-- Theorem C(b) also holds throughout the unrestricted fixed-defect family. -/
theorem general_theorem_C_b (T : GeneralTriple) (hT : GeneralPositive T) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (d : ℕ) (hd : max (T.d + 1) 4 ≤ d) :
    (T.raise (d - T.d)).d = d ∧
      CompanionCoordinates.Thin (T.raise (d - T.d)) P Q hP hQ ∧
        CompanionFamilyStructure (T.raise (d - T.d)) := by
  have h := T.theorem_B_a ((generalPositive_iff_positiveAdmissible T).mp hT)
    P Q hP hQ d (Or.inl ((le_max_left _ _).trans hd)) ((le_max_right _ _).trans hd)
  exact ⟨h.1, h.2.1, companionFamilyStructure_of_core h.2.2⟩

end TheoremC
end HGM.Monoid.Triples
