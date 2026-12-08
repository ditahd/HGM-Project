import HGM.Monoid.Products.TripleProductsSeparated
import HGM.Monoid.Products.ProductsFiniteReachable
import HGM.Core.Reversible.ObservationFiniteOrder
import HGM.Monoid.Products.SeparatorDimension
import HGM.Core.Reversible.BaseAntiperiod

/-!
# Separated finite products on canonical triple models

The separated-cone and least-period assertions of `thm:products` (b).
The cone is first constructed on the reachable coupled realization and
then transported by the injective observation map.
-/

noncomputable section

namespace HGM.Triple

open HGM.Coupled HGM.ConeSystems HGM.ObservationCones

private theorem finite_sign_even (T : HGM.Triple) (h : Even T.d) : T.system.ν = 1 :=
  h.neg_one_pow

private theorem finite_sign_odd (T : HGM.Triple) (h : Odd T.d) : T.system.ν = -1 :=
  h.neg_one_pow

/-- The canonical product admits the separated odd finite-order cone certificate
claimed in `thm:products` (b), with the actual least period `2*n`. -/
theorem product_odd_base_finiteOrder (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hbase : U.Base) {n : ℕ}
    (L : U.EvenPhasedSystem n) (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime U.p.poly T.q.poly) :
    ∃ P : (T.product U).OddPhasedSystem (2*n), P.Separated := by
  have hS := finite_sign_odd T ho
  have hR := finite_sign_even U (U.base_even hbase)
  have hpos : T.system.PositiveOdd := by
    rcases hT.2 with h | h
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) h.1)
    · exact h.2
  have hn := U.evenPhased_antiperiod_ge_two L
  have hν : (coupled T.system U.system).ν = (T.product U).system.ν := by
    simp only [coupled_ν]
    exact (T.product_nu U).symm
  let F := Realization.mapHom (coupled T.system U.system) (T.product U).system
    (T.product U).system_reachable (T.product U).system_observable hν
    (T.paired_system_response U)
  have hbij : Function.Bijective F.toLinearMap := by
    change Function.Bijective (T.pairedToProduct U)
    exact ⟨T.pairedToProduct_injective_of_coprime U hcop, T.pairedToProduct_surjective U⟩
  let f := LinearEquiv.ofBijective F.toLinearMap hbij
  let R := reachableSystem (coupled T.system U.system)
  have hdim : Module.finrank ℝ (coupled T.system U.system).reachable = (T.product U).d :=
    f.finrank_eq.trans (T.product U).model_finrank
  have hodd : Odd (T.product U).d := by
    apply (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).mp
    change (T.product U).nu = -1
    rw [product_nu]
    change T.system.ν * U.system.ν = -1
    rw [hS,hR]
    norm_num
  have hsepX : ProductsFiniteReachable.separator T.system U.system (R.X R.e) ≠ 0 := by
    have hneg := ProductsFiniteReachable.separator_shifted_seed
      T.system U.system hR L hn
    intro hz
    change ProductsFiniteReachable.separator T.system U.system (R.X R.e) ≤ -1 at hneg
    rw [hz] at hneg
    linarith
  have htwo : 2 ≤ Module.finrank ℝ (coupled T.system U.system).reachable :=
    SeparatorDimension.finrank_two_le_of_observed_separator R.c
      (ProductsFiniteReachable.separator T.system U.system) R.c_e
      (ProductsFiniteReachable.separator_seed T.system U.system) hsepX
  have hd : 3 ≤ (T.product U).d := by
    obtain ⟨k,hk⟩ := hodd
    omega
  let P := ProductsFiniteReachable.phased T.system U.system hS hR hpos L hperiod
    hn (T.product U).d hd hodd
  have hP := ProductsFiniteReachable.phased_separated T.system U.system hS hR hpos L hperiod
    hn (T.product U).d hd hodd
  have hc : Continuous F.toLinearMap := F.toLinearMap.continuous_of_finiteDimensional
  have hi : Continuous f.symm := f.symm.toLinearMap.continuous_of_finiteDimensional
  exact ⟨F.oddPhasedMap hbij hc hi P, F.oddPhasedMap_separated hbij hc hi P hP⟩

/-- The doubled base antiperiod is the least positive identity power on
the actual canonical product model. -/
theorem product_odd_base_least_period (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hbase : U.Base) {n : ℕ}
    (L : U.EvenPhasedSystem n) (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime U.p.poly T.q.poly) :
    (T.product U).system.X.toLinearMap ^ (2*n) = LinearMap.id ∧
      ∀ k, 0 < k → (T.product U).system.X.toLinearMap ^ k = LinearMap.id → 2*n ≤ k := by
  obtain ⟨P,hP⟩ := T.product_odd_base_finiteOrder U hT ho hbase L hperiod hcop
  exact ⟨P.period, P.least_period⟩

/-- The first-lift phased assertion in `cor:lifts` (b). -/
theorem lift_base_phased (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (L : T.EvenPhasedSystem n) : ∃ P : T.lift.OddPhasedSystem (2*n), P.Separated := by
  have hperiod : elementary.system.X.toLinearMap ^ n = 1 := by
    rw [Examples.lifting_X]
    change (1 : Module.End ℝ elementary.ModelSpace) ^ n = 1
    exact one_pow n
  have hcop : IsCoprime T.p.poly elementary.q.poly := by
    change IsCoprime T.p.poly 1
    exact isCoprime_one_right
  have hp := elementary.product_odd_base_finiteOrder T elementary_positiveAdmissible odd_one
    hbase L hperiod hcop
  rw [product_comm elementary T, product_elementary] at hp
  exact hp

end HGM.Triple
