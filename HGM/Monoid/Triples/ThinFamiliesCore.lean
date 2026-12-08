import HGM.Core.Model.Thinness
import HGM.Core.Model.OddDensity
import HGM.Core.Model.NoZTwo
import HGM.Core.Model.RepeatedRoots
import HGM.Monoid.Triples.ThinTowerStructure
import HGM.Monoid.Products.TripleProductsGroups

/-!
# Thin families from positive triples and positive bases

The structural and density assertions of `lem:key` (i),(ii) do not
require integrality or a dimension cutoff.  Their arithmetic assertions
use the actual canonical integer sequence lattice and complex Zariski
closure.  The lifting statements are `cor:thin-tower`,
`cor:base-tower`, and `thm:B` (a),(c).
-/

noncomputable section

namespace HGM.Triple

open PingPong Polynomial

/-- The even structural and density conclusion in Lemma T. -/
structure EvenFamilyStructure (T : HGM.Triple) : Prop where
  dimension_even : Even T.d
  free : IsFreePair T.system.A T.system.B
  infinite_A : ¬ IsOfFinOrder T.system.A
  infinite_B : ¬ IsOfFinOrder T.system.B
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃* T.modelGeneratedGroup)
  dense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
    HGM.SymplecticGeneration.symplecticGroup T.complexOmega

/-- The separated odd structural and density conclusion in Lemma T. -/
structure OddFamilyStructure (T : HGM.Triple) : Prop where
  dimension_odd : Odd T.d
  free : IsFreePair T.system.U T.system.B
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃* T.modelGeneratedGroup)
  dense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
    HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega

/-- The alternatives in the thin-tower corollary retain their parity. -/
def FamilyStructure (T : HGM.Triple) : Prop :=
  T.EvenFamilyStructure ∨ T.OddFamilyStructure

/-- `lem:key` (i), structure and density, without integrality or a
dimension restriction. -/
theorem key_even_structure (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (he : Even T.d) : T.EvenFamilyStructure := by
  obtain ⟨C⟩ := T.positive_evenPaired hT he
  have hfree := T.evenPaired_A_B_free C
  exact ⟨he, hfree.1, hfree.2.1, hfree.2.2,
    ⟨(T.evenPaired_linear_Z_Z C).trans
      (MulEquiv.subgroupCongr T.modelGeneratedGroup_eq_zpowers_A_B.symm)⟩,
    T.model_positive_density_even (Or.inl hT) he⟩

/-- A no-cancellation odd product admits the actual separated certificate,
regardless of which factor has odd dimension. -/
theorem positive_product_odd_separated (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (ho : Odd (T.product U).d) :
    ∃ C : (T.product U).OddPairedSystem, C.Separated := by
  have hd : (T.product U).d = T.d + U.d := by
    rw [product_eq_productNoCancellation T U hpq hqp]
    rfl
  have hsum : Odd (T.d + U.d) := hd ▸ ho
  rcases Nat.even_or_odd T.d with hTe | hTo
  · have hUo : Odd U.d := by
      rcases Nat.even_or_odd U.d with hUe | hUo
      · exact False.elim ((Nat.not_even_iff_odd.mpr hsum) (hTe.add hUe))
      · exact hUo
    have hs := (U.product_odd_even_separated T hU hT hUo hTe hpq).2
    rwa [product_comm U T] at hs
  · have hUe : Even U.d := by
      rcases Nat.even_or_odd U.d with hUe | hUo
      · exact hUe
      · exact False.elim ((Nat.not_even_iff_odd.mpr hsum) (hTo.add_odd hUo))
    exact (T.product_odd_even_separated U hT hU hTo hUe hqp).2

/-- Odd no-cancellation products have dimension at least three. -/
theorem positive_product_odd_dimension (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (ho : Odd (T.product U).d) : 3 ≤ (T.product U).d := by
  have hd : (T.product U).d = T.d + U.d := by
    rw [product_eq_productNoCancellation T U hpq hqp]
    rfl
  have hT := T.p_degree_lt
  have hU := U.p_degree_lt
  obtain ⟨k,hk⟩ := ho
  omega

/-- `lem:key` (ii), structure and density, without integrality or a
dimension restriction on the product or on its factors. -/
theorem key_odd_product_structure (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (ho : Odd (T.product U).d) : (T.product U).OddFamilyStructure := by
  obtain ⟨C,hC⟩ := T.positive_product_odd_separated U hT hU hpq hqp ho
  exact ⟨ho, ((T.product U).oddPaired_linear_projective_faithful ho C hC).1,
    ⟨((T.product U).oddPaired_linear_Z2_Z ho C hC).trans
      (MulEquiv.subgroupCongr (T.product U).modelGeneratedGroup_eq_zpowers_A_B.symm)⟩,
    (T.product U).model_positive_density_odd
      (Or.inl (T.product_positiveAdmissible U hT hU)) ho
      (T.positive_product_odd_dimension U hpq hqp ho)⟩

/-- `lem:key` (i), thinness in the actual canonical closure and lattice. -/
theorem key_even_modelThin (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (he : Even T.d) (hd : 4 ≤ T.d) : T.ModelThin P Q hP hQ := by
  obtain ⟨C⟩ := T.positive_evenPaired hT he
  exact T.modelThin_of_even_no_zTwo P Q hP hQ he hd (T.evenPaired_no_zTwo C)
    (T.key_even_structure hT he).dense

/-- `lem:key` (ii), including the actual nonsemisimple `B` forced by the
two admissible factors.  Only the product defects need be integral. -/
theorem key_odd_product_modelThin (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = (T.product U).p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = (T.product U).q.poly)
    (ho : Odd (T.product U).d) (hd : 4 ≤ (T.product U).d) :
    (T.product U).ModelThin P Q hP hQ := by
  obtain ⟨C,hC⟩ := T.positive_product_odd_separated U hT hU hpq hqp ho
  have hd5 : 5 ≤ (T.product U).d := by obtain ⟨k,hk⟩ := ho; omega
  exact (T.product U).modelThin_of_odd_generator_nonsemisimple_no_zTwo P Q hP hQ ho hd5
    (Or.inr (T.product_B_not_semisimple U hT.1 hU.1))
    ((T.product U).oddPaired_no_zTwo ho C hC)
    (T.key_odd_product_structure U hT hU hpq hqp ho).dense

/-- A strictly higher positive admissible tower member has the even or
odd structure asserted in `cor:thin-tower`, with no arithmetic premises. -/
theorem thin_tower_structure (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (k : ℕ) (hk : 0 < k) : (T.raise k).FamilyStructure := by
  rcases Nat.even_or_odd (T.raise k).d with he | ho
  · exact Or.inl ((T.raise k).key_even_structure (T.raise_positiveAdmissible hT k) he)
  · rw [T.raise_factorization k hk] at ho ⊢
    exact Or.inr (T.key_odd_product_structure (raisingFactor k) hT
      (raisingFactor_positive k) (raisingFactor_cross_coprime T k).1
      (raisingFactor_cross_coprime T k).2 ho)

/-- `cor:thin-tower`, hence `thm:B` (a), in the actual canonical lattice.
The nonnegative height `k` represents dimension `d₀+k`. -/
theorem thin_tower_model (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (k : ℕ) (hk : 0 < k) (hd : 4 ≤ T.d+k) :
    (T.raise k).ModelThin P Q hP hQ ∧ (T.raise k).FamilyStructure := by
  refine ⟨?_, T.thin_tower_structure hT k hk⟩
  rcases Nat.even_or_odd (T.raise k).d with he | ho
  · exact (T.raise k).key_even_modelThin (T.raise_positiveAdmissible hT k) P Q hP hQ he hd
  · have hf := T.raise_factorization k hk
    rw [hf] at ho
    have hP' : P.map (Int.castRingHom ℝ) = (T.product (raisingFactor k)).p.poly := by
      rw [← hf]; exact hP
    have hQ' : Q.map (Int.castRingHom ℝ) = (T.product (raisingFactor k)).q.poly := by
      rw [← hf]; exact hQ
    have hd' : 4 ≤ (T.product (raisingFactor k)).d := by rw [← hf]; exact hd
    have ht := T.key_odd_product_modelThin (raisingFactor k) hT (raisingFactor_positive k)
      (raisingFactor_cross_coprime T k).1 (raisingFactor_cross_coprime T k).2
      P Q hP' hQ' ho hd'
    simpa only [← hf] using ht

/-- The initial even dimension included in `cor:thin-tower`. -/
theorem thin_tower_initial_even_model (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) (hd : 4 ≤ T.d) :
    T.ModelThin P Q hP hQ ∧ T.EvenFamilyStructure :=
  ⟨T.key_even_modelThin hT P Q hP hQ he hd, T.key_even_structure hT he⟩

/-- Thinness at the base in `cor:base-tower`.  The proof uses the genuine
projective quotient and its scalar kernel to exclude an embedded `ℤ²`. -/
theorem base_modelThin (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (C : T.EvenPhasedSystem n) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.d) :
    T.ModelThin P Q hP hQ :=
  T.modelThin_of_even_no_zTwo P Q hP hQ (T.base_even hbase) hd
    (T.evenFiniteOrder_no_zTwo hbase C)
    (T.model_positive_density_even (Or.inr ⟨hbase,n,⟨C⟩⟩) (T.base_even hbase))

/-- The first lift of a positive base has odd orthogonal density,
without any integrality or arithmetic dimension bound. -/
theorem lift_base_density (T : HGM.Triple) (hT : T.PositiveBase) :
    HGM.Zariski.linearClosure T.lift.modelComplexBasis T.lift.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.lift.complexOmega := by
  have ho : Odd T.lift.d := by
    change Odd (T.d+1)
    exact (T.base_even hT.1).add_odd odd_one
  have hd : 3 ≤ T.lift.d := by
    have hb := T.base_dimension_gt_one hT.1
    change 3 ≤ T.d+1
    omega
  exact T.lift.model_positive_density_odd (Or.inl (T.lift_positiveBase hT)) ho hd

/-- Thinness of the first lift in `cor:base-tower`, using the repeated
root of the actual cyclic canonical `A`. -/
theorem lift_base_modelThin (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (C : T.EvenPhasedSystem n) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.lift.d) :
    T.lift.ModelThin P Q hP hQ := by
  obtain ⟨L,hL⟩ := T.lift_base_phased hbase C
  have ho : Odd T.lift.d := L.dimension_odd
  have hd5 : 5 ≤ T.lift.d := by obtain ⟨k,hk⟩ := ho; omega
  exact T.lift.modelThin_of_odd_generator_nonsemisimple_no_zTwo P Q hP hQ ho hd5
    (Or.inl (T.lift_base_A_not_semisimple hbase))
    (T.lift.oddFiniteOrder_no_zTwo L hL ⟨n,by omega⟩)
    (T.lift_base_density ⟨hbase,n,⟨C⟩⟩)

/-- `cor:base-tower`, hence `thm:B` (c), for every permitted dimension.
Height zero is the base, height one its first lift, and the rest use the
positive admissible tower starting at that lift. -/
theorem base_tower_model (T : HGM.Triple) (hT : T.PositiveBase)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (k : ℕ) (hd : 4 ≤ T.d+k) : (T.raise k).ModelThin P Q hP hQ := by
  obtain ⟨hbase,n,⟨C⟩⟩ := hT
  rcases k with _ | k
  · exact T.base_modelThin hbase C P Q hP hQ hd
  · rcases k with _ | k
    · exact T.lift_base_modelThin hbase C P Q hP hQ hd
    · have heq := T.raise_from_lift (k+1+1) (by omega)
      have hd' : 4 ≤ T.lift.d + (k+1+1-1) := by change 4 ≤ (T.d+1)+(k+1+1-1); omega
      have ht := T.lift.thin_tower_model (T.lift_positiveBase ⟨hbase,n,⟨C⟩⟩)
        P Q hP hQ (k+1+1-1) (by omega) hd'
      simpa only [← heq] using ht.1

/-- The later dimensions of `cor:base-tower` have the Lemma T structure. -/
theorem base_tower_later_structure (T : HGM.Triple) (hT : T.PositiveBase)
    (k : ℕ) (hk : 2 ≤ k) : (T.raise k).FamilyStructure := by
  rw [T.raise_from_lift k (by omega)]
  exact T.lift.thin_tower_structure (T.lift_positiveBase hT) (k-1) (by omega)

/-- The complete structural and density assertion at a positive base.
The two linear descriptions retain the parity of its least antiperiod. -/
structure BaseFamilyStructure (T : HGM.Triple) (n : ℕ) : Prop where
  dimension_even : Even T.d
  antiperiod_at_least_two : 2 ≤ n
  projective_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃*
      (projectiveAction.comp T.modelGeneratedGroup.subtype).range)
  odd_linear_iso : Odd n → Nonempty (Monoid.CoprodI
    (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃* T.modelGeneratedGroup)
  even_linear_iso : Even n → Nonempty (EvenAmalgam n ≃* T.modelGeneratedGroup)
  dense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
    HGM.SymplecticGeneration.symplecticGroup T.complexOmega

/-- The base group assertion in `cor:base-tower` is independent of
integrality and of the arithmetic dimension restriction. -/
theorem base_tower_initial_structure (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (C : T.EvenPhasedSystem n) : T.BaseFamilyStructure n := by
  refine ⟨T.base_even hbase, ?_, ?_, ?_, ?_, ?_⟩
  · have hn := T.model_antiperiod_gt_one (T.base_dimension_gt_one hbase)
      n C.antiperiod_pos C.antiperiod
    omega
  · exact ⟨(T.evenPhased_projective_Z_ZMod hbase C).trans
      (MulEquiv.subgroupCongr T.modelProjectiveRange_eq_zpowers.symm)⟩
  · intro hn
    exact ⟨(T.base_odd_antiperiod_linear_group hbase C hn).trans
      (MulEquiv.subgroupCongr T.modelGeneratedGroup_eq_zpowers_A_B.symm)⟩
  · intro hn
    exact ⟨(T.base_even_antiperiod_linear_group hbase C hn).trans
      (MulEquiv.subgroupCongr T.modelGeneratedGroup_eq_zpowers_A_B.symm)⟩
  · exact T.model_positive_density_even (Or.inr ⟨hbase,n,⟨C⟩⟩) (T.base_even hbase)

/-- The finite-factor free product at the first lift of a base. -/
structure BaseLiftFamilyStructure (T : HGM.Triple) (n : ℕ) : Prop where
  dimension_odd : Odd T.lift.d
  free : IsFreePair T.lift.system.U T.lift.system.B
  order_U : orderOf T.lift.system.U = 2
  order_B : orderOf T.lift.system.B = 2*n
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2*n)))) ≃*
      T.lift.modelGeneratedGroup)
  dense : HGM.Zariski.linearClosure T.lift.modelComplexBasis T.lift.complexGeneratedGroup =
    HGM.OrthogonalGeneration.orthogonalGroup T.lift.complexOmega

/-- The first-lift structure and density assertion in `cor:base-tower`,
without integrality or a dimension cutoff. -/
theorem base_tower_first_structure (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (C : T.EvenPhasedSystem n) : T.BaseLiftFamilyStructure n := by
  have h := T.lift_base_linear_group hbase C
  obtain ⟨e⟩ := h.2.2.2.2
  exact ⟨(T.base_even hbase).add_odd odd_one, h.1, h.2.1, h.2.2.1,
    ⟨e.trans (MulEquiv.subgroupCongr T.lift.modelGeneratedGroup_eq_zpowers_A_B.symm)⟩,
    T.lift_base_density ⟨hbase,n,⟨C⟩⟩⟩

end HGM.Triple
