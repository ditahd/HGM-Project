import HGM.Monoid.Triples.Data
import HGM.Monoid.Triples.FamiliesThreshold

/-! # Theorem A of Part I

The exact height threshold, target-dimension quantifier, companion-group
presentations, full Zariski closures, and degree bound are retained.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

open Polynomial

/-- The paper's exact threshold `max {4, D + 1[R = 1]}`. -/
abbrev thinThreshold (T : Triple) : ℤ :=
  T.toTriple.thinThreshold T.unitCircle.1 T.unitCircle.2

/-- The actual triple at any dimension above the paper's threshold. -/
def atThinDimension (T : Triple) (d : ℕ) (hd : T.thinThreshold ≤ (d : ℤ)) : Triple :=
  ⟨T.toTriple.atThinDimension T.unitCircle.1 T.unitCircle.2 d hd, T.unitCircle⟩

@[simp] theorem atThinDimension_d (T : Triple) (d : ℕ) (hd) :
    (T.atThinDimension d hd).d = d := rfl

@[simp] theorem atThinDimension_p (T : Triple) (d : ℕ) (hd) :
    (T.atThinDimension d hd).p = T.p := rfl

@[simp] theorem atThinDimension_q (T : Triple) (d : ℕ) (hd) :
    (T.atThinDimension d hd).q = T.q := rfl

/-- Theorem A's degree-only upper bound, including the empty product. -/
theorem thinThreshold_degree_bound (T : Triple) :
    (T.thinThreshold : ℚ) ≤
      max 4 ((3 : ℚ) / 2 * ((T.p.poly.natDegree : ℚ) + T.q.poly.natDegree)) :=
  T.toTriple.thinThreshold_degree_bound T.unitCircle.1 T.unitCircle.2

/-- A strengthening of Theorem A for arbitrary integral unit-circle defects.
Thinness is the infinite relative index of the original companion group
in the integral points of its actual Zariski closure. -/
theorem thin_threshold (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hd : T.thinThreshold ≤ (T.d : ℤ)) :
    CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
      CompanionFamilyStructure T.toTriple ∧
      (T.thinThreshold : ℚ) ≤
        max 4 ((3 : ℚ) / 2 * ((T.p.poly.natDegree : ℚ) + T.q.poly.natDegree)) :=
  thin_threshold_companion T.toTriple T.unitCircle.1 T.unitCircle.2 P Q hP hQ hd

/-- `thm:main` (Theorem A): the coprime cyclotomic family is thin at its
exact threshold, with the free/free-product presentation and full closure. -/
theorem theorem_A (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hCp : CyclotomicCore.CyclotomicProduct T.p.poly)
    (hCq : CyclotomicCore.CyclotomicProduct T.q.poly)
    (hd : T.thinThreshold ≤ (T.d : ℤ)) :
    CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
      CompanionFamilyStructure T.toTriple ∧
      (T.thinThreshold : ℚ) ≤
        max 4 ((3 : ℚ) / 2 * ((T.p.poly.natDegree : ℚ) + T.q.poly.natDegree)) := by
  exact cyclotomic_thin_threshold T.toTriple P Q hP hQ hCp hCq hd

/-- The universal target-dimension form of Theorem A, with both defects
unchanged and with every allowed target dimension actually realized. -/
theorem theorem_A_at_dimension (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hCp : CyclotomicCore.CyclotomicProduct T.p.poly)
    (hCq : CyclotomicCore.CyclotomicProduct T.q.poly)
    (d : ℕ) (hd : T.thinThreshold ≤ (d : ℤ)) :
    (T.atThinDimension d hd).d = d ∧
      CompanionCoordinates.Thin (T.atThinDimension d hd).toTriple P Q hP hQ ∧
        CompanionFamilyStructure (T.atThinDimension d hd).toTriple ∧
          (T.thinThreshold : ℚ) ≤
            max 4 ((3 : ℚ) / 2 * ((T.p.poly.natDegree : ℚ) + T.q.poly.natDegree)) := by
  have h := (T.atThinDimension d hd).theorem_A P Q hP hQ hCp hCq hd
  exact ⟨rfl, h⟩

end HGM.Monoid.Triples.Triple
