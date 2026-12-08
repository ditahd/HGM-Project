import HGM.Monoid.Triples.MonoidBlocks

/-! # Saturation and actual positivity thresholds

The carrier is the literal rational-function monoid characterized by new
ordinary positive triples in `mem_rationalPositiveMonoid_iff`. Its threshold
is therefore the minimum for that predicate, including the family version
below, rather than a threshold for the older base-inclusive convention.
-/

noncomputable section

namespace HGM.Monoid.Triples

abbrev Npos := HGM.FunctionGroup.Npos
abbrev liftingElement := HGM.FunctionGroup.liftingElement

theorem liftingElement_mem_positive : liftingElement ∈ rationalPositiveMonoid :=
  HGM.FunctionGroup.liftingElement_mem

theorem rationalPositive_dual_iff (w : HGM.FunctionGroup.rationalGroup) :
    HGM.FunctionGroup.dualEquiv w ∈ rationalPositiveMonoid ↔
      w ∈ rationalPositiveMonoid := HGM.FunctionGroup.dual_mem_positiveMonoid_iff w

theorem threshold_isLeast (w : HGM.FunctionGroup.rationalGroup) :
    IsLeast {N : ℤ | liftingElement ^ N * w ∈ rationalPositiveMonoid} (Npos w) :=
  HGM.FunctionGroup.isLeast_Npos w

theorem positive_lift_iff_threshold (w : HGM.FunctionGroup.rationalGroup) (N : ℤ) :
    liftingElement ^ N * w ∈ rationalPositiveMonoid ↔ Npos w ≤ N :=
  HGM.FunctionGroup.mem_iff_Npos_le w N

theorem threshold_zpow_mul (w : HGM.FunctionGroup.rationalGroup) (k : ℤ) :
    Npos (liftingElement ^ k * w) = Npos w - k :=
  HGM.FunctionGroup.Npos_zpow_mul w k

theorem threshold_lift_mul (w : HGM.FunctionGroup.rationalGroup) :
    Npos (liftingElement * w) = Npos w - 1 := HGM.FunctionGroup.Npos_lift_mul w

theorem threshold_mul_le (v w : HGM.FunctionGroup.rationalGroup) :
    Npos (v * w) ≤ Npos v + Npos w := HGM.FunctionGroup.Npos_mul_le v w

theorem threshold_dual (w : HGM.FunctionGroup.rationalGroup) :
    Npos (HGM.FunctionGroup.dualEquiv w) = Npos w := HGM.FunctionGroup.Npos_dual w

theorem threshold_upper_bound (w : HGM.FunctionGroup.rationalGroup) :
    Npos w ≤ HGM.FunctionGroup.blockCost w := HGM.FunctionGroup.Npos_le_blockCost w

theorem threshold_lift_zpow (k : ℤ) :
    Npos (liftingElement ^ k) = -k ∧
      Npos (liftingElement ^ k) = HGM.FunctionGroup.blockCost (liftingElement ^ k) :=
  ⟨HGM.FunctionGroup.Npos_lift_zpow k, HGM.FunctionGroup.Npos_lift_zpow_eq_blockCost k⟩

theorem positive_lift_of_cost_le (w : HGM.FunctionGroup.rationalGroup) (N : ℤ)
    (hN : HGM.FunctionGroup.blockCost w ≤ N) :
    liftingElement ^ N * w ∈ rationalPositiveMonoid :=
  HGM.FunctionGroup.positive_lift_of_blockCost_le w N hN

theorem threshold_codefect_lower_bound {w : HGM.FunctionGroup.rationalGroup}
    (hw : ¬ ∃ k : ℤ, w = liftingElement ^ k) :
    1 - min (Multiplicative.toAdd (HGM.FunctionGroup.kappa w)).1
      (Multiplicative.toAdd (HGM.FunctionGroup.kappa w)).2 ≤ Npos w :=
  HGM.FunctionGroup.Npos_codefect_lower_bound hw

/-- Proposition `prop:saturation`, on actual rational functions. -/
theorem positive_localization : (Set.univ : Set HGM.FunctionGroup.rationalGroup) =
    ⋃ N : ℕ, (fun v : HGM.FunctionGroup.rationalGroup =>
      liftingElement ^ (-(N : ℤ)) * v) ''
        (rationalPositiveMonoid : Set HGM.FunctionGroup.rationalGroup) :=
  HGM.FunctionGroup.positive_localization

namespace Triple

def PositiveAt (T : Triple) (d : ℤ) : Prop :=
  ∃ U : Triple, U.Positive ∧ U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = d

theorem positiveAt_iff_core (T : Triple) (d : ℤ) :
    T.PositiveAt d ↔ ∃ U : HGM.Triple, U.PositiveAdmissible ∧
      U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = d := by
  constructor
  · rintro ⟨U, hU, hp, hq, hd⟩
    exact ⟨U.toTriple, U.positive_iff_positiveAdmissible.mp hU, hp, hq, hd⟩
  · rintro ⟨U, hU, hp, hq, hd⟩
    let U' : Triple := ⟨U, by
      constructor
      · rw [hp]; exact T.unitCircle.1
      · rw [hq]; exact T.unitCircle.2⟩
    exact ⟨U', U'.positive_iff_positiveAdmissible.mpr hU, hp, hq, hd⟩

/-- Proposition `prop:threshold`'s fixed-defect family uses the new ordinary
predicate in its literal set of dimensions. -/
theorem least_positive_dimension (T : Triple) (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    IsLeast {d : ℤ | T.PositiveAt d}
      ((T.d : ℤ) + Npos (HGM.FunctionGroup.modelEquiv
        (HGM.UnitCircle.tripleData T.toTriple T.unitCircle.1 T.unitCircle.2))) := by
  have heq : {d : ℤ | T.PositiveAt d} =
      {d : ℤ | ∃ U : HGM.Triple, U.PositiveAdmissible ∧
        U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = d} := by
    ext d
    exact T.positiveAt_iff_core d
  rw [heq]
  exact HGM.FunctionGroup.least_positive_dimension_for_triple
    T.toTriple T.unitCircle.1 T.unitCircle.2 hne

end Triple
end HGM.Monoid.Triples
