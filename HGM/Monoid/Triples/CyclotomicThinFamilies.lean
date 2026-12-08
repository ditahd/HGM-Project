import HGM.Monoid.Triples.ThinFamilies
import HGM.Monoid.Heights.CyclotomicThreshold
import HGM.Monoid.Triples.PositiveFamilyProducts
import HGM.Monoid.Heights.ActualThreshold
import HGM.Core.Signature.CyclotomicCore

/-! # Cyclotomic thin families

The exact `thm:B` (b): thinness of the literal companion group from
`τ=max(4,D+1[R=1])`, its group structure and Zariski closure, and the
degree-only bound.  The block factors themselves need not be integral.
-/

noncomputable section
open Polynomial
open scoped BigOperators

namespace HGM.Triple

/-- The structural provenance used in Lemma T(ii), retaining both
opposite-color coprimality conditions. -/
def PositiveBinaryProduct (T : HGM.Triple) : Prop :=
  ∃ A C : HGM.Triple, A.PositiveAdmissible ∧ C.PositiveAdmissible ∧
    IsCoprime A.p.poly C.q.poly ∧ IsCoprime C.p.poly A.q.poly ∧ T = A.product C

theorem PositiveBinaryProduct.positiveAdmissible {T : HGM.Triple}
    (h : T.PositiveBinaryProduct) : T.PositiveAdmissible := by
  obtain ⟨A,C,hA,hC,_,_,rfl⟩ := h
  exact A.product_positiveAdmissible C hA hC

/-- A strictly higher member of a positive family is the no-cancellation
product of the starting member and a positive unit-defect factor. -/
theorem positiveBinaryProduct_of_same_defects_lt (T U : HGM.Triple)
    (hU : U.PositiveAdmissible) (hUp : U.p = T.p) (hUq : U.q = T.q) (hd : U.d < T.d) :
    T.PositiveBinaryProduct := by
  let k := T.d-U.d
  have hk : 0 < k := by dsimp only [k]; omega
  have heq : T = U.raise k := by
    apply HGM.Triple.ext
    · exact hUp.symm
    · exact hUq.symm
    · change T.d = U.d+(T.d-U.d)
      omega
  exact ⟨U,raisingFactor k,hU,raisingFactor_positive k,
    (raisingFactor_cross_coprime U k).1,(raisingFactor_cross_coprime U k).2,
    heq.trans (U.raise_factorization k hk)⟩

theorem heightDimension_le_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    T.heightDimension hp hq ≤ T.thinThreshold hp hq := by
  apply le_trans _ (le_max_right _ _)
  split_ifs <;> omega

/-- At and above the explicit thinness threshold, the actual triple has
the no-cancellation positive binary product required by Lemma T(ii).
The range-one case starts one dimension above its single block; all
other nonempty cases group the first block and the remaining family. -/
theorem positiveBinaryProduct_of_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hd : T.thinThreshold hp hq ≤ (T.d : ℤ)) : T.PositiveBinaryProduct := by
  classical
  have hd4 : 4 ≤ T.d := by
    have h := (T.four_le_thinThreshold hp hq).trans hd
    exact_mod_cast h
  by_cases hunit : T.p.poly = 1 ∧ T.q.poly = 1
  · apply T.positiveBinaryProduct_of_same_defects_lt elementary elementary_positiveAdmissible
    · apply CorePoly.ext
      exact hunit.1.symm
    · apply CorePoly.ext
      exact hunit.2.symm
    · change 1 < T.d
      omega
  have hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1 := not_and_or.mp hunit
  let S := Height.factorIndices T hp hq
  let B := Height.factorTriple T hp hq
  obtain ⟨U,hU,hB,hUp,hUq,hUd,hS,_hblocks,_hMon,hpp,hqq,hsum,hcross,hcard⟩ :=
    Height.level_crossing_positive_factorization T hp hq hne
  change (U.d : ℤ) = T.heightDimension hp hq at hUd
  have hDle := (T.heightDimension_le_thinThreshold hp hq).trans hd
  have hUle : U.d ≤ T.d := by omega
  by_cases hlt : U.d < T.d
  · exact T.positiveBinaryProduct_of_same_defects_lt U hU hUp hUq hlt
  have heqdim : U.d = T.d := by omega
  have hr : T.heightRange hp hq ≠ 1 := by
    intro hr
    have hτ : T.heightDimension hp hq+1 ≤ T.thinThreshold hp hq := by
      simpa only [thinThreshold,hr,if_true] using
        (le_max_right (4 : ℤ) (T.heightDimension hp hq+1))
    omega
  change (Fintype.card S : ℤ) = T.heightRange hp hq at hcard
  have hcpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hS
  have hc : 2 ≤ Fintype.card S := by omega
  obtain ⟨A,C,hA,hC,hpq,hqp,hProdP,hProdQ,hProdD⟩ :=
    positive_fintype_product_split B hB hcross hc
  have hsumNat : ((∑ k : S, (B k).d : ℕ) : ℤ) = T.heightDimension hp hq := by
    simpa only [Nat.cast_sum] using hsum
  have hsumD : (∑ k : S, (B k).d : ℕ) = U.d := by
    exact_mod_cast hsumNat.trans hUd.symm
  have hdim : (A.product C).d = T.d := hProdD.trans (hsumD.trans heqdim)
  refine ⟨A,C,hA,hC,hpq,hqp,?_⟩
  apply HGM.Triple.ext
  · exact CorePoly.ext (hProdP.trans hpp).symm
  · exact CorePoly.ext (hProdQ.trans hqq).symm
  · exact hdim.symm

/-- The group structure and full Zariski density at the explicit threshold
hold for all unit-circle defects, without integrality assumptions. -/
theorem family_structure_of_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hd : T.thinThreshold hp hq ≤ (T.d : ℤ)) : T.FamilyStructure := by
  have hbin := T.positiveBinaryProduct_of_thinThreshold hp hq hd
  rcases Nat.even_or_odd T.d with he | ho
  · exact Or.inl (T.key_even_structure hbin.positiveAdmissible he)
  · obtain ⟨A,C,hA,hC,hpq,hqp,rfl⟩ := hbin
    exact Or.inr (A.key_odd_product_structure C hA hC hpq hqp ho)

/-- Literal companion thinness from the exact height threshold.  The
stronger structural conclusion above remains independent of integrality. -/
theorem thin_of_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hd : T.thinThreshold hp hq ≤ (T.d : ℤ)) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ T.FamilyStructure := by
  have hd4 : 4 ≤ T.d := by
    have h := (T.four_le_thinThreshold hp hq).trans hd
    exact_mod_cast h
  have hbin := T.positiveBinaryProduct_of_thinThreshold hp hq hd
  rcases Nat.even_or_odd T.d with he | ho
  · have h := T.key_even hbin.positiveAdmissible P Q hP hQ he hd4
    exact ⟨h.1,Or.inl h.2⟩
  · obtain ⟨A,C,hA,hC,hpq,hqp,rfl⟩ := hbin
    have h := A.key_odd_product C hA hC hpq hqp P Q hP hQ ho hd4
    exact ⟨h.1,Or.inr h.2⟩

/-- The empty cyclotomic pair `p=q=1` gives every dimension at least four. -/
theorem theorem_B_b_unit (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hup : T.p.poly = 1) (huq : T.q.poly = 1) (hd : 4 ≤ T.d) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ T.FamilyStructure := by
  have hp : UnitCircle.UnitCircleRoots T.p.poly := by rw [hup]; intro z hz; simp at hz
  have hq : UnitCircle.UnitCircleRoots T.q.poly := by rw [huq]; intro z hz; simp at hz
  apply T.thin_of_thinThreshold hp hq P Q hP hQ
  rw [T.thinThreshold_unit hp hq hup huq]
  exact_mod_cast hd

/-- `thm:B` (b), for the actual companion group of coprime products of
cyclotomic polynomials of orders at least three, including repeated orders
and the empty pair.  The final conjunct is the exact degree-only bound. -/
theorem theorem_B_b (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hCp : CyclotomicCore.CyclotomicProduct T.p.poly)
    (hCq : CyclotomicCore.CyclotomicProduct T.q.poly)
    (hd : T.thinThreshold (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCp)
      (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCq) ≤ (T.d : ℤ)) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ T.FamilyStructure ∧
      (T.thinThreshold (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCp)
        (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCq) : ℚ) ≤
          max 4 ((3 : ℚ)/2*((T.p.poly.natDegree : ℚ)+T.q.poly.natDegree)) := by
  have h := T.thin_of_thinThreshold
    (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCp)
    (CyclotomicCore.cyclotomicProduct_unitCircleRoots hCq) P Q hP hQ hd
  exact ⟨h.1,h.2,T.thinThreshold_degree_bound _ _⟩

/-- The thin threshold lies above both defect degrees.  Hence every
integer dimension in `thm:B` (b) defines an actual admissible triple. -/
theorem defects_lt_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    (T.p.poly.natDegree : ℤ) < T.thinThreshold hp hq ∧
      (T.q.poly.natDegree : ℤ) < T.thinThreshold hp hq := by
  by_cases hu : T.p.poly = 1 ∧ T.q.poly = 1
  · have h4 := T.four_le_thinThreshold hp hq
    rw [hu.1,hu.2]
    norm_num
    omega
  · have hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1 := not_and_or.mp hu
    obtain ⟨U,hU,hUp,hUq,hUd⟩ := Height.level_crossing_target_positive T hp hq hne
    have hpdeg := U.p_degree_lt
    have hqdeg := U.admissible_iff.mp hU.1
    rw [hUp] at hpdeg
    rw [hUq] at hqdeg
    have hle := T.heightDimension_le_thinThreshold hp hq
    change (U.d : ℤ) = T.heightDimension hp hq at hUd
    constructor <;> omega

/-- The actual family member in an arbitrary dimension above `τ`. -/
def atThinDimension (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (d : ℕ) (hd : T.thinThreshold hp hq ≤ (d : ℤ)) : HGM.Triple where
  p := T.p
  q := T.q
  d := d
  coprime := T.coprime
  p_degree_lt := by have h := (T.defects_lt_thinThreshold hp hq).1; omega
  q_degree_le := by have h := (T.defects_lt_thinThreshold hp hq).2; omega

@[simp] theorem atThinDimension_p (T : HGM.Triple) (hp hq d hd) :
    (T.atThinDimension hp hq d hd).p = T.p := rfl
@[simp] theorem atThinDimension_q (T : HGM.Triple) (hp hq d hd) :
    (T.atThinDimension hp hq d hd).q = T.q := rfl
@[simp] theorem atThinDimension_d (T : HGM.Triple) (hp hq d hd) :
    (T.atThinDimension hp hq d hd).d = d := rfl
@[simp] theorem thinThreshold_atThinDimension (T : HGM.Triple) (hp hq d hd) :
    (T.atThinDimension hp hq d hd).thinThreshold hp hq = T.thinThreshold hp hq := rfl

/-- The universal target-dimension form of `thm:B` (b).  All qualifying
dimensions are realized, with unchanged defects and literal companion
thinness, group structure, and Zariski closure. -/
theorem theorem_B_b_at_dimension (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : T.thinThreshold hp hq ≤ (d : ℤ)) :
    (T.atThinDimension hp hq d hd).d = d ∧
      CompanionCoordinates.Thin (T.atThinDimension hp hq d hd) P Q hP hQ ∧
        (T.atThinDimension hp hq d hd).FamilyStructure := by
  let S := T.atThinDimension hp hq d hd
  have hτ : S.thinThreshold hp hq ≤ (S.d : ℤ) := hd
  have h := S.thin_of_thinThreshold hp hq P Q hP hQ hτ
  exact ⟨rfl,h⟩

end HGM.Triple
