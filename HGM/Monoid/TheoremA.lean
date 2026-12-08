import HGM.Monoid.Triples.FamiliesCyclotomic
import HGM.Monoid.Triples.CompanionInfinitude
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! # Theorem A from the original integer polynomials

The input constructors derive the unit-circle core polynomial representation from
literal integer cyclotomic products. The final theorem retains every target
dimension and explicitly includes infinitude of the original companion group.
-/

noncomputable section

namespace HGM.Monoid.Triples

open Polynomial

/-- A literal integer cyclotomic product, allowing repetitions and the empty list. -/
def IntegerCyclotomicProduct (P : ℤ[X]) : Prop :=
  ∃ ms : List ℕ, (∀ m ∈ ms, 3 ≤ m) ∧
    P = (ms.map fun m => cyclotomic m ℤ).prod

/-- Integer cyclotomic products give the real cyclotomic products used by the model. -/
theorem IntegerCyclotomicProduct.real {P : ℤ[X]} (hP : IntegerCyclotomicProduct P) :
    CyclotomicCore.CyclotomicProduct (P.map (Int.castRingHom ℝ)) := by
  obtain ⟨ms, hms, rfl⟩ := hP
  exact ⟨ms, hms, CyclotomicCore.map_cyclotomic_product ms⟩

/-- The structural fields of a defect follow from a cyclotomic-product input. -/
theorem cyclotomicProduct_monic_endpoints {p : ℝ[X]}
    (hc : CyclotomicCore.CyclotomicProduct p) :
    p.Monic ∧ p.eval 1 ≠ 0 ∧ p.eval (-1) ≠ 0 := by
  obtain ⟨ms, hms, rfl⟩ := hc
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have hm : 2 < m := by have := hms m (by simp); omega
    have htail := ih (fun k hk => hms k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(cyclotomic.monic m ℝ).mul htail.1, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero (cyclotomic_pos hm (1 : ℝ)).ne' htail.2.1
    · rw [eval_mul]
      exact mul_ne_zero (cyclotomic_pos hm (-1 : ℝ)).ne' htail.2.2

/-- Coprimality over the rationals remains coprimality of the actual real polynomials. -/
theorem real_coprime_of_rational (P Q : ℤ[X])
    (hc : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))) :
    IsCoprime (P.map (Int.castRingHom ℝ)) (Q.map (Int.castRingHom ℝ)) := by
  have h := (Polynomial.isCoprime_map (Rat.castHom ℝ)).2 hc
  rw [HGM.Triple.intPolynomial_map_rat_real P,
    HGM.Triple.intPolynomial_map_rat_real Q] at h
  exact h

/-- The canonical unit-circle core polynomial of an integer cyclotomic product. -/
def CorePoly.ofIntegerCyclotomic (P : ℤ[X]) (hP : IntegerCyclotomicProduct P) : CorePoly :=
  CorePoly.ofPolynomial (P.map (Int.castRingHom ℝ))
    (cyclotomicProduct_monic_endpoints hP.real).1
    (CyclotomicCore.cyclotomicProduct_unitCircleRoots hP.real)
    (cyclotomicProduct_monic_endpoints hP.real).2.1
    (cyclotomicProduct_monic_endpoints hP.real).2.2

@[simp] theorem CorePoly.ofIntegerCyclotomic_poly (P : ℤ[X])
    (hP : IntegerCyclotomicProduct P) :
    (CorePoly.ofIntegerCyclotomic P hP).poly = P.map (Int.castRingHom ℝ) :=
  CorePoly.ofPolynomial_poly _ _ _ _ _

/-- Every coprime integer cyclotomic pair supplies a seed for its entire family. -/
def Triple.ofIntegerCyclotomic (P Q : ℤ[X])
    (hP : IntegerCyclotomicProduct P) (hQ : IntegerCyclotomicProduct Q)
    (hc : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))) : Triple := by
  let p := CorePoly.ofIntegerCyclotomic P hP
  let q := CorePoly.ofIntegerCyclotomic Q hQ
  have hcop : IsCoprime p.poly q.poly := by
    simpa only [p, q, CorePoly.ofIntegerCyclotomic_poly] using real_coprime_of_rational P Q hc
  exact Triple.ofCorePolys p q (p.poly.natDegree + q.poly.natDegree + 1) hcop
    (by omega) (by omega)

@[simp] theorem Triple.ofIntegerCyclotomic_p_poly (P Q : ℤ[X]) (hP hQ hc) :
    (Triple.ofIntegerCyclotomic P Q hP hQ hc).p.poly = P.map (Int.castRingHom ℝ) :=
  CorePoly.ofIntegerCyclotomic_poly P hP

@[simp] theorem Triple.ofIntegerCyclotomic_q_poly (P Q : ℤ[X]) (hP hQ hc) :
    (Triple.ofIntegerCyclotomic P Q hP hQ hc).q.poly = Q.map (Int.castRingHom ℝ) :=
  CorePoly.ofIntegerCyclotomic_poly Q hQ

/-- The completed Theorem A interface: literal input polynomials, every target
dimension, infinitude, actual thinness, and the selected parity conclusions. -/
theorem theorem_A_from_integer_polynomials (P Q : ℤ[X])
    (hP : IntegerCyclotomicProduct P) (hQ : IntegerCyclotomicProduct Q)
    (hc : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
    (d : ℕ)
    (hd : (Triple.ofIntegerCyclotomic P Q hP hQ hc).thinThreshold ≤ (d : ℤ)) :
    let T := Triple.ofIntegerCyclotomic P Q hP hQ hc
    let S := T.atThinDimension d hd
    S.d = d ∧
      S.p.poly = P.map (Int.castRingHom ℝ) ∧
      S.q.poly = Q.map (Int.castRingHom ℝ) ∧
      Infinite S.toTriple.companionRealGroup ∧
      CompanionCoordinates.Thin S.toTriple P Q
        (Triple.ofIntegerCyclotomic_p_poly P Q hP hQ hc).symm
        (Triple.ofIntegerCyclotomic_q_poly P Q hP hQ hc).symm ∧
      (Even d → EvenCompanionStructure S.toTriple) ∧
      (Odd d → OddCompanionStructure S.toTriple) ∧
      (T.thinThreshold : ℚ) ≤ max 4 ((3 : ℚ) / 2 *
        ((P.natDegree : ℚ) + Q.natDegree)) := by
  let T := Triple.ofIntegerCyclotomic P Q hP hQ hc
  let S := T.atThinDimension d hd
  have hp : P.map (Int.castRingHom ℝ) = T.p.poly :=
    (Triple.ofIntegerCyclotomic_p_poly P Q hP hQ hc).symm
  have hq : Q.map (Int.castRingHom ℝ) = T.q.poly :=
    (Triple.ofIntegerCyclotomic_q_poly P Q hP hQ hc).symm
  have hCp : CyclotomicCore.CyclotomicProduct T.p.poly := by rw [← hp]; exact hP.real
  have hCq : CyclotomicCore.CyclotomicProduct T.q.poly := by rw [← hq]; exact hQ.real
  have h := T.theorem_A_at_dimension P Q hp hq hCp hCq d hd
  refine ⟨h.1, hp.symm, hq.symm, ?_, h.2.1, ?_, ?_, ?_⟩
  · exact CompanionCoordinates.infinite_realGroup_of_thin S.toTriple P Q hp hq h.2.1
  · intro he
    exact h.2.2.1.even he
  · intro ho
    exact h.2.2.1.odd ho
  · simpa only [← hp, ← hq,
      Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int]
      using h.2.2.2

end HGM.Monoid.Triples
