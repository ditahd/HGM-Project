import HGM.Monoid.Triples.Monoid
import HGM.Monoid.Heights.ActualThreshold

/-! # Lorentzian blocks and the positive-monoid theorem

All positive conclusions use the ordinary uniform-path predicate. The
level-crossing factorization includes the exact number of factors, their
literal product in the new unit-circle triple monoid, and both the
no-cancellation and optimality assertions.
-/

noncomputable section
open scoped BigOperators

namespace HGM.Monoid.Triples.Triple

def LorentzianBlock (T : Triple) : Prop := HGM.Blocks.IsHyperbolicBlock T.toTriple

abbrev heightDimension (T : Triple) : ℤ :=
  (HGM.UnitCircle.tripleData T.toTriple T.unitCircle.1 T.unitCircle.2).threshold

abbrev heightRange (T : Triple) : ℤ :=
  (HGM.UnitCircle.tripleData T.toTriple T.unitCircle.1 T.unitCircle.2).height.upper -
    (HGM.UnitCircle.tripleData T.toTriple T.unitCircle.1 T.unitCircle.2).height.lower

theorem theorem_B_a (T U : Triple) (hT : T.Positive) (hU : U.Positive) :
    (T.product U).Positive ∧ T.lift.Positive :=
  ⟨T.product_positive U hT hU, T.lift_positive hT⟩

theorem theorem_B_b (T : Triple) (ha : T.Admissible) :
    T.Positive ↔ (T.dual ha).Positive := T.dual_positive_iff ha

theorem theorem_B_b_thin (T : Triple) (ha : T.Admissible) (P Q : Polynomial ℤ)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ ↔
      HGM.CompanionCoordinates.Thin (T.dual ha).toTriple
        (Q.comp (-Polynomial.X)) (P.comp (-Polynomial.X))
        (T.toTriple.dual_p_map_int ha Q hQ) (T.toTriple.dual_q_map_int ha P hP) :=
  T.dual_thin_iff ha P Q hP hQ

/-- Theorem B(c), including both endpoint block cases. -/
theorem theorem_B_c (T : Triple) (hT : T.LorentzianBlock) : T.Positive :=
  T.positive_iff_positiveAdmissible.mpr (HGM.Blocks.IsHyperbolicBlock.positiveAdmissible hT)

theorem block_lorentzian (T : Triple) (hT : T.LorentzianBlock) : T.toTriple.Lorentzian :=
  HGM.Blocks.IsHyperbolicBlock.lorentzian hT

/-- Theorem B(d): the literal product of exactly `R` positive Lorentzian
blocks is the triple at dimension `D`, without cancellation. -/
theorem theorem_B_d (T : Triple) (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    let S := HGM.Height.factorIndices T.toTriple T.unitCircle.1 T.unitCircle.2
    ∃ U : Triple, ∃ hU : U.Positive, ∃ B : S → Triple, ∃ hB : ∀ k, (B k).Positive,
      U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = T.heightDimension ∧
      Nonempty S ∧ (∀ k, (B k).LorentzianBlock) ∧
      ((⟨U, hU.admissible⟩ : AdmissibleTriple) : TripleMonoid) =
        ∏ k, ((⟨B k, (hB k).admissible⟩ : AdmissibleTriple) : TripleMonoid) ∧
      (∏ k, (B k).p.poly) = T.p.poly ∧
      (∏ k, (B k).q.poly) = T.q.poly ∧
      (∑ k, ((B k).d : ℤ)) = T.heightDimension ∧
      (∀ i j, IsCoprime (B i).p.poly (B j).q.poly) ∧
      (Fintype.card S : ℤ) = T.heightRange := by
  classical
  dsimp only
  obtain ⟨U, hU, hB, hp, hq, hd, hs, hb, hmon, hpp, hqq, hdim, hcross, hcard⟩ :=
    HGM.Height.level_crossing_positive_factorization
      T.toTriple T.unitCircle.1 T.unitCircle.2 hne
  obtain ⟨hBp, hBq, _, _⟩ := HGM.Height.level_crossing_data_product
    T.toTriple T.unitCircle.1 T.unitCircle.2 hne
  let U' : Triple := ⟨U, by
    constructor
    · rw [hp]; exact T.unitCircle.1
    · rw [hq]; exact T.unitCircle.2⟩
  let B' : HGM.Height.factorIndices T.toTriple T.unitCircle.1 T.unitCircle.2 → Triple :=
    fun k => ⟨HGM.Height.factorTriple T.toTriple T.unitCircle.1 T.unitCircle.2 k,
      hBp k, hBq k⟩
  have hU' : U'.Positive := U'.positive_iff_positiveAdmissible.mpr hU
  have hB' : ∀ k, (B' k).Positive := fun k =>
    (B' k).positive_iff_positiveAdmissible.mpr (hB k)
  refine ⟨U', hU', B', hB', congrArg HGM.CorePoly.poly hp,
    congrArg HGM.CorePoly.poly hq, hd, hs, hb, ?_, hpp, hqq, hdim, hcross, hcard⟩
  apply TripleMonoid.W_injective
  rw [map_prod]
  simp only [TripleMonoid.W_coe]
  have hw := congrArg HGM.TripleMonoid.W hmon
  rw [map_prod] at hw
  simpa only [HGM.TripleMonoid.W_coe] using hw

/-- Every later dimension is ordinary positive, including a dimension with
the opposite parity from the block-product target. -/
theorem theorem_B_d_positive (T : Triple) (hd : T.heightDimension ≤ (T.d : ℤ)) :
    T.Positive :=
  T.positive_iff_positiveAdmissible.mpr
    (T.toTriple.positiveAdmissible_of_height_threshold_le_dimension
      T.unitCircle.1 T.unitCircle.2 hd)

/-- The optimality clause permits arbitrary cancellation among the blocks. -/
theorem theorem_B_d_optimal (T V : Triple) (ts : List Triple)
    (hblock : ∀ U ∈ ts, U.LorentzianBlock) (k : ℤ) (hk : 0 ≤ k)
    (hVp : V.p.poly = T.p.poly) (hVq : V.q.poly = T.q.poly)
    (hW : V.toTriple.W = (ts.map (fun U => U.toTriple.W)).prod * HGM.Triple.L ^ k) :
    T.heightDimension ≤ (V.d : ℤ) := by
  have hblocks : ∀ U ∈ ts.map Triple.toTriple, HGM.Blocks.IsHyperbolicBlock U := by
    intro U hU
    obtain ⟨U', hU', rfl⟩ := List.mem_map.mp hU
    exact hblock U' hU'
  apply HGM.Height.block_products_dimension_lower_bound
    T.toTriple T.unitCircle.1 T.unitCircle.2 V.toTriple (ts.map Triple.toTriple)
    hblocks k hk hVp hVq
  simpa only [List.map_map, Function.comp_def] using hW

end HGM.Monoid.Triples.Triple
