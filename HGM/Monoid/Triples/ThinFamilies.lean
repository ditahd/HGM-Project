import HGM.Monoid.Triples.ThinFamiliesCore
import HGM.Core.Model.CompanionThinness

/-! # Thin families in the actual companion representation

This module assembles `lem:key` (i),(ii), `cor:thin-tower`,
`cor:base-tower`, and `thm:B` (a),(c).  The lattice comparison transports
the intrinsic canonical thinness proved in `ThinFamiliesCore` to the
standard integer companion coordinates.
-/

noncomputable section
namespace HGM.Triple
open PingPong Polynomial

/-- The original real group on the two standard companion generators. -/
def companionRealGroup (T : HGM.Triple) :
    Subgroup (CompanionCoordinates.Coordinates (T.d-1) ≃ₗ[ℝ]
      CompanionCoordinates.Coordinates (T.d-1)) :=
  let C := CompanionCoordinates.system T (n := T.d-1) (by have := T.dimension_pos; omega)
  Subgroup.closure {C.A,C.B}

/-- The proved simultaneous companion basis gives an actual conjugacy
of automorphism groups. -/
def companionRealConjugacy (T : HGM.Triple) :
    (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) ≃*
      (CompanionCoordinates.Coordinates (T.d-1) ≃ₗ[ℝ]
        CompanionCoordinates.Coordinates (T.d-1)) :=
  HGM.linearAutConj (CompanionCoordinates.sigma T
    (by have := T.dimension_pos; omega)).symm

@[simp] theorem companionRealConjugacy_A (T : HGM.Triple) :
    T.companionRealConjugacy T.system.A =
      (CompanionCoordinates.system T (n := T.d-1) (by have := T.dimension_pos; omega)).A := by
  apply LinearEquiv.ext
  intro v
  change (CompanionCoordinates.sigma T _).symm
    (T.system.A (CompanionCoordinates.sigma T _ v)) = _
  rw [← CompanionCoordinates.sigma_A, LinearEquiv.symm_apply_apply]

@[simp] theorem companionRealConjugacy_B (T : HGM.Triple) :
    T.companionRealConjugacy T.system.B =
      (CompanionCoordinates.system T (n := T.d-1) (by have := T.dimension_pos; omega)).B := by
  apply LinearEquiv.ext
  intro v
  change (CompanionCoordinates.sigma T _).symm
    (T.system.B (CompanionCoordinates.sigma T _ v)) = _
  rw [← CompanionCoordinates.sigma_B, LinearEquiv.symm_apply_apply]

theorem companionRealGroup_eq_map (T : HGM.Triple) :
    T.companionRealGroup = T.modelGeneratedGroup.map T.companionRealConjugacy.toMonoidHom := by
  rw [companionRealGroup, modelGeneratedGroup, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
    companionRealConjugacy_A, companionRealConjugacy_B]

/-- An actual group isomorphism, with both canonical generators sent to
the corresponding standard companion generators. -/
def companionRealGroupEquiv (T : HGM.Triple) : T.modelGeneratedGroup ≃* T.companionRealGroup :=
  (T.companionRealConjugacy.subgroupMap T.modelGeneratedGroup).trans
    (MulEquiv.subgroupCongr T.companionRealGroup_eq_map.symm)

/-- The free group structure in Lemma T is also an explicit isomorphism
onto the original companion group. -/
theorem EvenFamilyStructure.companion_group_iso {T : HGM.Triple}
    (h : T.EvenFamilyStructure) : Nonempty (Monoid.CoprodI
      (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃* T.companionRealGroup) := by
  obtain ⟨e⟩ := h.group_iso
  exact ⟨e.trans T.companionRealGroupEquiv⟩

/-- The odd free product structure is realized by the actual companion
group as well. -/
theorem OddFamilyStructure.companion_group_iso {T : HGM.Triple}
    (h : T.OddFamilyStructure) : Nonempty (Monoid.CoprodI
      (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃* T.companionRealGroup) := by
  obtain ⟨e⟩ := h.group_iso
  exact ⟨e.trans T.companionRealGroupEquiv⟩

/-- The odd-antiperiod base presentation in the actual companion group. -/
theorem BaseFamilyStructure.companion_odd_group_iso {T : HGM.Triple} {n : ℕ}
    (h : T.BaseFamilyStructure n) (hn : Odd n) : Nonempty (Monoid.CoprodI
      (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃* T.companionRealGroup) := by
  obtain ⟨e⟩ := h.odd_linear_iso hn
  exact ⟨e.trans T.companionRealGroupEquiv⟩

/-- The genuine even-antiperiod central amalgam in companion coordinates. -/
theorem BaseFamilyStructure.companion_even_group_iso {T : HGM.Triple} {n : ℕ}
    (h : T.BaseFamilyStructure n) (hn : Even n) :
    Nonempty (EvenAmalgam n ≃* T.companionRealGroup) := by
  obtain ⟨e⟩ := h.even_linear_iso hn
  exact ⟨e.trans T.companionRealGroupEquiv⟩

/-- The first-lift finite free product in the actual companion group. -/
theorem BaseLiftFamilyStructure.companion_group_iso {T : HGM.Triple} {n : ℕ}
    (h : T.BaseLiftFamilyStructure n) : Nonempty (Monoid.CoprodI
      (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2*n)))) ≃*
        T.lift.companionRealGroup) := by
  obtain ⟨e⟩ := h.group_iso
  exact ⟨e.trans T.lift.companionRealGroupEquiv⟩

/-- The original two companion generators form a free basis in the even case. -/
theorem EvenFamilyStructure.companion_free {T : HGM.Triple} (h : T.EvenFamilyStructure) :
    IsFreePair (CompanionCoordinates.system T (n := T.d-1) (by have := T.dimension_pos; omega)).A
      (CompanionCoordinates.system T (n := T.d-1) (by have := T.dimension_pos; omega)).B := by
  let E := T.companionRealConjugacy
  apply linear_isFreePair_of_orders_eq E.symm.toMonoidHom
  · have hA : E.symm (CompanionCoordinates.system T (n := T.d-1)
        (by have := T.dimension_pos; omega)).A = T.system.A := by
      rw [← T.companionRealConjugacy_A]
      exact E.symm_apply_apply _
    have hB : E.symm (CompanionCoordinates.system T (n := T.d-1)
        (by have := T.dimension_pos; omega)).B = T.system.B := by
      rw [← T.companionRealConjugacy_B]
      exact E.symm_apply_apply _
    simpa only [MulEquiv.coe_toMonoidHom, hA, hB] using h.free
  · exact (E.symm.orderOf_eq _).symm
  · exact (E.symm.orderOf_eq _).symm

theorem EvenFamilyStructure.companion_infinite {T : HGM.Triple} (h : T.EvenFamilyStructure) :
    ¬ IsOfFinOrder (CompanionCoordinates.system T (n := T.d-1)
      (by have := T.dimension_pos; omega)).A ∧
    ¬ IsOfFinOrder (CompanionCoordinates.system T (n := T.d-1)
      (by have := T.dimension_pos; omega)).B := by
  let E := T.companionRealConjugacy
  constructor
  · intro hf
    apply h.infinite_A
    have hx := E.symm.toMonoidHom.isOfFinOrder hf
    rw [← T.companionRealConjugacy_A] at hx
    change IsOfFinOrder (E.symm (E T.system.A)) at hx
    simpa only [MulEquiv.symm_apply_apply] using hx
  · intro hf
    apply h.infinite_B
    have hx := E.symm.toMonoidHom.isOfFinOrder hf
    rw [← T.companionRealConjugacy_B] at hx
    change IsOfFinOrder (E.symm (E T.system.B)) at hx
    simpa only [MulEquiv.symm_apply_apply] using hx

/-- The actual invariant form in the complex companion coordinates. -/
def companionComplexOmega (T : HGM.Triple) :
    LinearMap.BilinForm ℂ (CompanionCoordinates.ComplexCoordinates T) :=
  LinearMap.BilinForm.comp T.complexOmega (CompanionCoordinates.complexSigma T).toLinearMap
    (CompanionCoordinates.complexSigma T).toLinearMap

/-- Transported symplectic isometries are exactly the isometries of the
companion invariant form. -/
theorem companion_symplecticGroup (T : HGM.Triple) :
    (HGM.SymplecticGeneration.symplecticGroup T.complexOmega).map
        (HGM.linearAutConj (CompanionCoordinates.complexSigma T).symm).toMonoidHom =
      HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega := by
  let E := CompanionCoordinates.complexSigma T
  ext g
  change (∃ f : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace,
    (∀ x y, T.complexOmega (f x) (f y) = T.complexOmega x y) ∧
    HGM.linearAutConj E.symm f = g) ↔
      ∀ x y, T.complexOmega (E (g x)) (E (g y)) = T.complexOmega (E x) (E y)
  constructor
  · rintro ⟨f,hf,rfl⟩ x y
    simpa only [HGM.linearAutConj_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply] using hf (E x) (E y)
  · intro hg
    refine ⟨HGM.linearAutConj E g, ?_, ?_⟩
    · intro x y
      simpa only [HGM.linearAutConj_apply, LinearEquiv.apply_symm_apply]
        using hg (E.symm x) (E.symm y)
    · ext x
      simp only [HGM.linearAutConj_apply, LinearEquiv.symm_symm,
        LinearEquiv.symm_apply_apply]

/-- The same coordinate transport for the full orthogonal group. -/
theorem companion_orthogonalGroup (T : HGM.Triple) :
    (HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega).map
        (HGM.linearAutConj (CompanionCoordinates.complexSigma T).symm).toMonoidHom =
      HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega :=
  T.companion_symplecticGroup

/-- The density equality transported to the actual complex companion
coordinates and its invariant symplectic group. -/
theorem EvenFamilyStructure.companion_dense {T : HGM.Triple} (h : T.EvenFamilyStructure) :
    HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
      (CompanionCoordinates.complexGeneratedGroup T) =
      HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega := by
  rw [CompanionCoordinates.complexClosure_eq_map, h.dense, companion_symplecticGroup]

/-- The actual complex companion closure in the odd product case. -/
theorem OddFamilyStructure.companion_dense {T : HGM.Triple} (h : T.OddFamilyStructure) :
    HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
      (CompanionCoordinates.complexGeneratedGroup T) =
      HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega := by
  rw [CompanionCoordinates.complexClosure_eq_map, h.dense, companion_orthogonalGroup]

theorem BaseFamilyStructure.companion_dense {T : HGM.Triple} {n : ℕ}
    (h : T.BaseFamilyStructure n) :
    HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
      (CompanionCoordinates.complexGeneratedGroup T) =
      HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega := by
  rw [CompanionCoordinates.complexClosure_eq_map, h.dense, companion_symplecticGroup]

theorem BaseLiftFamilyStructure.companion_dense {T : HGM.Triple} {n : ℕ}
    (h : T.BaseLiftFamilyStructure n) :
    HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.lift)
      (CompanionCoordinates.complexGeneratedGroup T.lift) =
      HGM.OrthogonalGeneration.orthogonalGroup T.lift.companionComplexOmega := by
  rw [CompanionCoordinates.complexClosure_eq_map, h.dense, companion_orthogonalGroup]

/-- `lem:key` (i) for the actual companion group and its standard
integer coordinate lattice, together with its full structure and density. -/
theorem key_even (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) (hd : 4 ≤ T.d) :
    CompanionCoordinates.Thin T P Q hP hQ ∧ T.EvenFamilyStructure :=
  ⟨(CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).mpr
    (T.key_even_modelThin hT P Q hP hQ he hd), T.key_even_structure hT he⟩

/-- `lem:key` (ii) for the actual companion group, without assuming
integrality of either positive admissible factor. -/
theorem key_odd_product (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = (T.product U).p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = (T.product U).q.poly)
    (ho : Odd (T.product U).d) (hd : 4 ≤ (T.product U).d) :
    CompanionCoordinates.Thin (T.product U) P Q hP hQ ∧
      (T.product U).OddFamilyStructure :=
  ⟨(CompanionCoordinates.thin_iff_modelThin (T.product U) P Q hP hQ).mpr
    (T.key_odd_product_modelThin U hT hU hpq hqp P Q hP hQ ho hd),
    T.key_odd_product_structure U hT hU hpq hqp ho⟩

/-- `cor:thin-tower`, including its allowed initial even member, for the
actual companion representation. -/
theorem thin_tower (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (k : ℕ) (hk : 0 < k ∨ k = 0 ∧ Even T.d) (hd : 4 ≤ T.d+k) :
    CompanionCoordinates.Thin (T.raise k) P Q hP hQ ∧ (T.raise k).FamilyStructure := by
  apply And.intro
  · apply (CompanionCoordinates.thin_iff_modelThin (T.raise k) P Q hP hQ).mpr
    rcases hk with hk | ⟨rfl,he⟩
    · exact (T.thin_tower_model hT P Q hP hQ k hk hd).1
    · simpa only [raise_zero] using T.key_even_modelThin hT P Q hP hQ he hd
  · rcases hk with hk | ⟨rfl,he⟩
    · exact T.thin_tower_structure hT k hk
    · simpa only [raise_zero] using (Or.inl (T.key_even_structure hT he) : T.FamilyStructure)

/-- `thm:B` (a), stated with the manuscript's actual target dimension
rather than a lift height. -/
theorem theorem_B_a (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : T.d+1 ≤ d ∨ d = T.d ∧ Even T.d) (hd4 : 4 ≤ d) :
    (T.raise (d-T.d)).d = d ∧
      CompanionCoordinates.Thin (T.raise (d-T.d)) P Q hP hQ ∧
        (T.raise (d-T.d)).FamilyStructure := by
  have hle : T.d ≤ d := by rcases hd with hd | ⟨rfl,_⟩ <;> omega
  have hk : 0 < d-T.d ∨ d-T.d = 0 ∧ Even T.d := by
    rcases hd with hd | ⟨rfl,he⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,he⟩
  exact ⟨by rw [raise_d]; omega,
    T.thin_tower hT P Q hP hQ (d-T.d) hk (by omega)⟩

/-- `cor:base-tower` for the actual companion representation.  Its base,
first-lift, and higher-lift structures are given by the three preceding
structure theorems, without arithmetic hypotheses. -/
theorem base_tower (T : HGM.Triple) (hT : T.PositiveBase)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (k : ℕ) (hd : 4 ≤ T.d+k) : CompanionCoordinates.Thin (T.raise k) P Q hP hQ :=
  (CompanionCoordinates.thin_iff_modelThin (T.raise k) P Q hP hQ).mpr
    (T.base_tower_model hT P Q hP hQ k hd)

/-- All assertions of `cor:base-tower`, with one chosen least antiperiod:
the base and first-lift structures, and thinness with the Lemma T
structures in every higher permitted dimension. -/
theorem base_tower_full (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (C : T.EvenPhasedSystem n) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.BaseFamilyStructure n ∧ T.BaseLiftFamilyStructure n ∧
      ∀ k : ℕ, 4 ≤ T.d+k →
        CompanionCoordinates.Thin (T.raise k) P Q hP hQ ∧
          (2 ≤ k → (T.raise k).FamilyStructure) := by
  refine ⟨T.base_tower_initial_structure hbase C, T.base_tower_first_structure hbase C, ?_⟩
  intro k hd
  exact ⟨T.base_tower ⟨hbase,n,⟨C⟩⟩ P Q hP hQ k hd,
    T.base_tower_later_structure ⟨hbase,n,⟨C⟩⟩ k⟩

/-- `thm:B` (c), in every target dimension at least the base dimension
and four. -/
theorem theorem_B_c (T : HGM.Triple) (hT : T.PositiveBase)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd0 : T.d ≤ d) (hd4 : 4 ≤ d) :
    (T.raise (d-T.d)).d = d ∧
      CompanionCoordinates.Thin (T.raise (d-T.d)) P Q hP hQ :=
  ⟨by rw [raise_d]; omega, T.base_tower hT P Q hP hQ (d-T.d) (by omega)⟩

end HGM.Triple
