import HGM.Monoid.Systems.IteratesOrthogonal
import HGM.Monoid.Systems.IteratesSigns
import HGM.Monoid.Systems.Operations
import HGM.Monoid.Products.ProductsFiniteReachable
import HGM.Core.Reversible.ObservationFiniteOrder

/-!
# Products with an arbitrary finite-order positive factor

The positivity statement descends through observation without assuming that
observation is injective. The zero-intersection hypothesis is used only for
the disjoint table and its least period, exactly as in `thm:phased-products`.
-/

noncomputable section

namespace HGM.Reversible

open HGM.ConeSystems HGM.ObservationCones

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The matching orders give a doubled period even if observation has a
kernel. Injectivity is needed only for minimality of this period. -/
theorem phasedProduct_period (S : System V) (T : System W) {n : ℕ}
    (L : SymplecticPhasedTable T n)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id) :
    (reducedProduct S T).X.toLinearMap ^ (2*n) = LinearMap.id := by
  let F := observationHom (coupled S T)
  have hsurj : Function.Surjective F.toLinearMap := by
    intro a
    obtain ⟨v, hv⟩ := a.property
    exact ⟨v, Subtype.ext hv⟩
  have hp : (reachableSystem (coupled S T)).X.toLinearMap ^ (2*n) = LinearMap.id := by
    rw [← HGM.Coupled.equiv_pow_toLinearMap,
      HGM.ProductsFiniteReachable.period S T L hperiod]
    rfl
  apply LinearMap.ext
  intro a
  obtain ⟨v, rfl⟩ := hsurj a
  change ((coupled S T).reduced.X.toLinearMap ^ (2*n)) (F.toLinearMap v) = F.toLinearMap v
  simpa only [hp, LinearMap.id_apply] using (F.map_X_pow (2*n) v).symm

/-- Ordinary positivity of the reduced product, before imposing any
injectivity hypothesis on the observation map. -/
theorem phasedProduct_positive (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id) :
    PathPositive (reducedProduct S T) ∧ (reducedProduct S T).ν = -1 := by
  have hν : (coupled S T).ν = -1 := by simp [hS, hT]
  have hp : (coupled S T).PositiveOdd := HGM.ProductsFinite.positive S T hS hT
    ((pathPositive_iff_positiveOdd S hS).mp hpos) L hperiod
  have hr : (reducedProduct S T).PositiveOdd :=
    (reducedProduct S T).positiveOdd_of_oddPaired hν
      (oddDescent (coupled S T) ((coupled S T).oddPairedOrbitCone hν hp))
  exact ⟨(pathPositive_iff_positiveOdd (reducedProduct S T) hν).mpr hr, hν⟩

/-- The actual observed image of the reachable product cone. Closedness,
interiors and least period are transported by the injective observation map. -/
def phasedProductTable (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n) (hStandingT : Standing T)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    OrthogonalFiniteOrderTable (reducedProduct S T) (2*n) := by
  let F := observationHom (coupled S T)
  have hbij : Function.Bijective F.toLinearMap :=
    (reachableReductionEquiv (coupled S T) hkernel).bijective
  let P := HGM.ProductsFiniteReachable.phased S T hS hT
    ((pathPositive_iff_positiveOdd S hS).mp hpos) L hperiod
    (L.antiperiod_ge_two hStandingT) 3 le_rfl (by decide)
  exact OrthogonalFiniteOrderTable.ofLegacy (F.oddPhasedMap hbij
    F.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective F.toLinearMap hbij).symm.toLinearMap.continuous_of_finiteDimensional
    P)

/-- Every proper phase of the reduced cone has disjoint interior. -/
theorem phasedProductTable_disjoint (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n) (hStandingT : Standing T)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    (phasedProductTable S T hS hT hpos L hStandingT hperiod hkernel).Disjoint := by
  let F := observationHom (coupled S T)
  have hbij : Function.Bijective F.toLinearMap :=
    (reachableReductionEquiv (coupled S T) hkernel).bijective
  exact F.oddPhasedMap_separated hbij
    F.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective F.toLinearMap hbij).symm.toLinearMap.continuous_of_finiteDimensional
    _ (HGM.ProductsFiniteReachable.phased_separated S T hS hT
      ((pathPositive_iff_positiveOdd S hS).mp hpos) L hperiod
      (L.antiperiod_ge_two hStandingT) 3 le_rfl (by decide))

/-- The doubled period is least on the reduced product under `R ∩ N = 0`. -/
theorem phasedProduct_least_period (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n) (hStandingT : Standing T)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible)
    (k : ℕ) (hk : 0 < k)
    (hp : (reducedProduct S T).X.toLinearMap ^ k = LinearMap.id) : 2*n ≤ k :=
  (phasedProductTable S T hS hT hpos L hStandingT hperiod hkernel).least_period k hk hp

/-- The nonzero product separator forces the reduced state space to have
dimension greater than one under injective observation. -/
theorem phasedProduct_finrank_two_le (S : System V) (T : System W)
    (hT : T.ν = 1) {n : ℕ} (L : SymplecticPhasedTable T n)
    (hStandingT : Standing T)
    (hkernel : Disjoint (coupled S T).reachable (coupled S T).invisible) :
    2 ≤ Module.finrank ℝ (ProductSpace S T) := by
  rw [← (reachableReductionEquiv (coupled S T) hkernel).finrank_eq]
  exact HGM.ProductsFiniteReachable.finrank_two_le S T hT L
    (L.antiperiod_ge_two hStandingT)

/-- Theorem `thm:phased-products`, with both regularity hypotheses explicit. -/
theorem phasedProducts (S : System V) (T : System W)
    (_hStandingS : Standing S) (hStandingT : Standing T)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : PathPositive S) {n : ℕ}
    (L : SymplecticPhasedTable T n)
    (hperiod : S.X.toLinearMap ^ n = LinearMap.id) :
    PathPositive (reducedProduct S T) ∧ (reducedProduct S T).ν = -1 ∧
      (Disjoint (coupled S T).reachable (coupled S T).invisible →
        ∃ P : OrthogonalFiniteOrderTable (reducedProduct S T) (2*n), P.Disjoint) := by
  obtain ⟨hp, hν⟩ := phasedProduct_positive S T hS hT hpos L hperiod
  refine ⟨hp, hν, ?_⟩
  intro hkernel
  exact ⟨phasedProductTable S T hS hT hpos L hStandingT hperiod hkernel,
    phasedProductTable_disjoint S T hS hT hpos L hStandingT hperiod hkernel⟩

end HGM.Reversible
