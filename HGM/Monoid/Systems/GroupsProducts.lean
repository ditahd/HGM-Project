import HGM.Monoid.Systems.GroupsFiniteOrderPeriod
import HGM.Monoid.Systems.FiniteOrderProductsLift

/-!
# Groups of products with a finite-order positive factor

These are the abstract product and first-lift cases of `cor:phased-groups`.
The constructors of the disjoint tables are applied here, so a caller does
not need to supply a phase certificate for the resulting system.
-/

noncomputable section

namespace HGM.Reversible

open PingPong

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/- The observed state space has its subspace topology from bilateral
sequences, rather than a supplied norm. The zero-intersection hypothesis
identifies it with the normed reachable subspace. Pull back that norm while
retaining the existing topology, so that the already constructed phase
table can be used without changing its interiors. -/
private def productNormedGroup (S : System V) (T : System W)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    NormedAddCommGroup (ProductSpace S T) :=
  let f := (reachableReductionEquiv (coupled S T) hkernel).symm.toContinuousLinearEquiv
  { norm := fun v => ‖f v‖
    toAddCommGroup := inferInstance
    toMetricSpace := Topology.IsEmbedding.comapMetricSpace f f.toHomeomorph.isEmbedding
    dist_eq := fun v w => by
      change dist (f v) (f w) = ‖f (v - w)‖
      rw [map_sub, dist_eq_norm] }

private def productNormedSpace (S : System V) (T : System W)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    @NormedSpace ℝ (ProductSpace S T) _
      (productNormedGroup S T hkernel).toSeminormedAddCommGroup := by
  letI := productNormedGroup S T hkernel
  refine { norm_smul_le := ?_ }
  intro a v
  change ‖(reachableReductionEquiv (coupled S T) hkernel).symm (a • v)‖ ≤
    ‖a‖ * ‖(reachableReductionEquiv (coupled S T) hkernel).symm v‖
  rw [map_smul, norm_smul]

/-- The generators of the reduced product are the marked free factors,
with exact orders, and projective projection is faithful. -/
theorem phasedReducedProduct_faithful (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n) (hStandingT : Standing T)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    IsFreePair (reducedProduct S T).U (reducedProduct S T).B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers (reducedProduct S T).A ⊔
          Subgroup.zpowers (reducedProduct S T).B).subtype) ∧
      orderOf (reducedProduct S T).U = 2 ∧
      orderOf (reducedProduct S T).B = 2*n := by
  letI := productNormedGroup S T hkernel
  letI := productNormedSpace S T hkernel
  let R : System (ProductSpace S T) := reducedProduct S T
  let C : OrthogonalFiniteOrderTable R (2*n) :=
    phasedProductTable S T hS hT hpos L hStandingT hperiod hkernel
  have hC : C.Disjoint :=
    phasedProductTable_disjoint S T hS hT hpos L hStandingT hperiod hkernel
  have hνR : R.ν = -1 := (phasedProduct_positive S T hS hT hpos L hperiod).2
  have hn := L.antiperiod_ge_two hStandingT
  exact orthogonalPhased_linear_projective_faithful_of_period_ge_three
    R hνR C hC (by omega) (even_two_mul n)

/-- The reduced phased product has linear group `C₂ * C₂ₙ` when the
reachable subspace meets the invisible subspace trivially. -/
def phasedReducedProduct_group (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n) (hStandingT : Standing T)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2))
      (Multiplicative (ZMod (2*n)))) ≃*
        ↥(Subgroup.zpowers (reducedProduct S T).A ⊔
          Subgroup.zpowers (reducedProduct S T).B) := by
  letI := productNormedGroup S T hkernel
  letI := productNormedSpace S T hkernel
  let R : System (ProductSpace S T) := reducedProduct S T
  let C : OrthogonalFiniteOrderTable R (2*n) :=
    phasedProductTable S T hS hT hpos L hStandingT hperiod hkernel
  have hC : C.Disjoint :=
    phasedProductTable_disjoint S T hS hT hpos L hStandingT hperiod hkernel
  have hνR : R.ν = -1 := (phasedProduct_positive S T hS hT hpos L hperiod).2
  exact phasedProduct_linear_group_of_antiperiod_gt_one R hνR C hC
    (by have hn := L.antiperiod_ge_two hStandingT; omega)

/-- The first lift has the marked free factors of orders `2,2n`, with
faithful projective projection. -/
theorem phasedLeftLift_faithful (S : System V) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (hStanding : Standing S) :
    IsFreePair (leftLift S).U (leftLift S).B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers (leftLift S).A ⊔ Subgroup.zpowers (leftLift S).B).subtype) ∧
      orderOf (leftLift S).U = 2 ∧ orderOf (leftLift S).B = 2*n := by
  have hn := L.antiperiod_ge_two hStanding
  exact orthogonalPhased_linear_projective_faithful_of_period_ge_three
    (leftLift S) (phasedLeftLift_positive S hν L).2
    (phasedLeftLiftTable S hν L hStanding)
    (phasedLeftLiftTable_disjoint S hν L hStanding)
    (by omega) (even_two_mul n)

/-- The actual first lift of any finite-order positive Standing system has
linear group `C₂ * C₂ₙ`. -/
def phasedLeftLift_group (S : System V) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (hStanding : Standing S) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2))
      (Multiplicative (ZMod (2*n)))) ≃*
        ↥(Subgroup.zpowers (leftLift S).A ⊔ Subgroup.zpowers (leftLift S).B) :=
  phasedProduct_linear_group_of_antiperiod_gt_one (leftLift S)
    (phasedLeftLift_positive S hν L).2
    (phasedLeftLiftTable S hν L hStanding)
    (phasedLeftLiftTable_disjoint S hν L hStanding)
    (by have hn := L.antiperiod_ge_two hStanding; omega)

end HGM.Reversible
