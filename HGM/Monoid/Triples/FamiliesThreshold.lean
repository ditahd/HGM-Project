import HGM.Monoid.Triples.FamiliesData

/-! # The exact height threshold in Theorem A

These positivity-independent support results retain the literal companion
group, full Zariski closure, the target dimension, and the degree bound.
The Part I triple interface is assembled in `HGM.Monoid.Triples.Families`.
-/

noncomputable section

namespace HGM.Monoid.Triples

open Polynomial

/-- Thinness and the full presentation from the exact height threshold.
This holds for all integral unit-circle defects, without restricting the
individual real block factors to be integral. -/
theorem thin_threshold_companion (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hd : T.thinThreshold hp hq ≤ (T.d : ℤ)) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ CompanionFamilyStructure T ∧
      (T.thinThreshold hp hq : ℚ) ≤
        max 4 ((3 : ℚ) / 2 * ((T.p.poly.natDegree : ℚ) + T.q.poly.natDegree)) := by
  have h := T.thin_of_thinThreshold hp hq P Q hP hQ hd
  exact ⟨h.1, companionFamilyStructure_of_core h.2, T.thinThreshold_degree_bound hp hq⟩

/-- Every target dimension at or above the stated threshold is realized,
with the same defects and the claimed original companion group. -/
theorem thin_threshold_at_dimension (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : T.thinThreshold hp hq ≤ (d : ℤ)) :
    (T.atThinDimension hp hq d hd).d = d ∧
      CompanionCoordinates.Thin (T.atThinDimension hp hq d hd) P Q hP hQ ∧
        CompanionFamilyStructure (T.atThinDimension hp hq d hd) := by
  have h := T.theorem_B_b_at_dimension hp hq P Q hP hQ d hd
  exact ⟨h.1, h.2.1, companionFamilyStructure_of_core h.2.2⟩

/-- The cyclotomic specialization in Theorem A, with repeated orders and
the empty product included. -/
theorem cyclotomic_thin_threshold (T : HGM.Triple)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hCp : CyclotomicCore.CyclotomicProduct T.p.poly)
    (hCq : CyclotomicCore.CyclotomicProduct T.q.poly)
    (hd : T.thinThreshold (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCp)
      (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCq) ≤ (T.d : ℤ)) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ CompanionFamilyStructure T ∧
      (T.thinThreshold (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCp)
        (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCq) : ℚ) ≤
          max 4 ((3 : ℚ) / 2 * ((T.p.poly.natDegree : ℚ) + T.q.poly.natDegree)) :=
  thin_threshold_companion T
    (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCp)
    (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCq) P Q hP hQ hd

end HGM.Monoid.Triples
