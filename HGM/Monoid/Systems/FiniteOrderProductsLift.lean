import HGM.Monoid.Systems.FiniteOrderProducts
import HGM.Monoid.Systems.Lifting
import HGM.Monoid.Products.Products

/-! # The first lift of an arbitrary finite-order positive system

The full coupled lift is already reduced. Its table is obtained from the
reachable phased product table by the inclusion, whose surjectivity follows
from the regularity hypotheses. No canonical polynomial model is used.
-/

noncomputable section

namespace HGM.Reversible

open HGM.ConeSystems HGM.ObservationCones

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Ordinary positivity is preserved by a lift in either type. -/
theorem leftLift_pathPositive (S : System V) (hpos : PathPositive S) :
    PathPositive (leftLift S) := by
  rcases S.ν_eq_one_or_neg_one with hν | hν
  · have hν' : (leftLift S).ν = -1 := by simp [hν]
    apply (pathPositive_iff_positiveOdd (leftLift S) hν').mpr
    exact HGM.Products.firstLift_even_positive S hν
      (Classical.choice ((pathPositive_iff_evenPaired S hν).mp hpos))
  · have hν' : (leftLift S).ν = 1 := by simp [hν]
    apply (pathPositive_iff_evenPaired (leftLift S) hν').mpr
    exact ⟨HGM.Products.firstLift_odd S hν
      ((pathPositive_iff_positiveOdd S hν).mp hpos)⟩

omit [FiniteDimensional ℝ V] in
/-- The first lift of a finite-order positive system is ordinarily positive. -/
theorem phasedLeftLift_positive (S : System V) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) :
    PathPositive (leftLift S) ∧ (leftLift S).ν = -1 := by
  have hν' : (leftLift S).ν = -1 := by simp [hν]
  exact ⟨(pathPositive_iff_positiveOdd (leftLift S) hν').mpr
    (HGM.ProductsFinite.firstLift_positive S hν L), hν'⟩

private theorem constantFactor_positive : HGM.Coupled.constantFactor.PositiveOdd :=
  HGM.Coupled.constantFactor.positiveOdd_of_oddInvariant rfl HGM.Composition.constantInvariant

private theorem constantFactor_period (n : ℕ) :
    HGM.Coupled.constantFactor.X.toLinearMap ^ n = LinearMap.id := by
  change (1 : Module.End ℝ ℝ) ^ n = 1
  exact one_pow n

private theorem leftLift_inclusion_bijective (S : System V) (hStanding : Standing S) :
    Function.Bijective (reachableInclusion (leftLift S)).toLinearMap := by
  constructor
  · exact Subtype.val_injective
  · intro v
    exact ⟨⟨v, by rw [leftLift_reachable S hStanding]; trivial⟩, rfl⟩

/-- A disjoint table on the actual first-lift state space, of least period
twice the original least antiperiod. -/
def phasedLeftLiftTable (S : System V) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (hStanding : Standing S) :
    OrthogonalFiniteOrderTable (leftLift S) (2*n) := by
  let F := reachableInclusion (leftLift S)
  have hbij : Function.Bijective F.toLinearMap := leftLift_inclusion_bijective S hStanding
  let P := HGM.ProductsFiniteReachable.phased HGM.Coupled.constantFactor S rfl hν
    constantFactor_positive L (constantFactor_period n)
    (L.antiperiod_ge_two hStanding) 3 le_rfl (by decide)
  exact OrthogonalFiniteOrderTable.ofLegacy (F.oddPhasedMap hbij
    F.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective F.toLinearMap hbij).symm.toLinearMap.continuous_of_finiteDimensional P)

theorem phasedLeftLiftTable_disjoint (S : System V) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (hStanding : Standing S) :
    (phasedLeftLiftTable S hν L hStanding).Disjoint := by
  let F := reachableInclusion (leftLift S)
  have hbij : Function.Bijective F.toLinearMap := leftLift_inclusion_bijective S hStanding
  exact F.oddPhasedMap_separated hbij
    F.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective F.toLinearMap hbij).symm.toLinearMap.continuous_of_finiteDimensional
    _ (HGM.ProductsFiniteReachable.phased_separated HGM.Coupled.constantFactor S rfl hν
      constantFactor_positive L (constantFactor_period n)
      (L.antiperiod_ge_two hStanding) 3 le_rfl (by decide))

/-- The explicit least-period assertion for the full first lift. -/
theorem phasedLeftLift_least_period (S : System V) (hν : S.ν = 1) {n : ℕ}
    (L : SymplecticPhasedTable S n) (hStanding : Standing S)
    (k : ℕ) (hk : 0 < k)
    (hp : (leftLift S).X.toLinearMap ^ k = LinearMap.id) : 2*n ≤ k :=
  (phasedLeftLiftTable S hν L hStanding).least_period k hk hp

/-- Corollary `cor:phased-lifts`, for the first lift. The least-period
assertion is part of the produced table. -/
theorem phasedLeftLift (S : System V) (hStanding : Standing S) (hν : S.ν = 1)
    {n : ℕ} (L : SymplecticPhasedTable S n) :
    PathPositive (leftLift S) ∧ (leftLift S).ν = -1 ∧
      ∃ P : OrthogonalFiniteOrderTable (leftLift S) (2*n), P.Disjoint := by
  obtain ⟨hp, ht⟩ := phasedLeftLift_positive S hν L
  exact ⟨hp, ht, phasedLeftLiftTable S hν L hStanding,
    phasedLeftLiftTable_disjoint S hν L hStanding⟩

end HGM.Reversible
