import HGM.Monoid.Products.Composition
import HGM.Monoid.Products.CompositionEvenEven
import HGM.Monoid.Products.CompositionOddOdd
import HGM.Core.Reversible.RankOnePositivity

/-!
# Positivity of ordered product realizations

The three admissible parity cases of `thm:products` are assembled here
for the explicit ordered realization.  The connection to polynomial
triples additionally requires the product-realization identification.
-/

namespace HGM.Products

open HGM.ConeSystems HGM.Coupled

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The even--even product carries the manuscript's sheared even paired
certificate. -/
def even_even (S : RankOneSystem V) (T : RankOneSystem W) (hT : T.ν = 1)
    (CS : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (CT : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    EvenPaired (coupled S T).X.toLinearMap (coupled S T).U.toLinearMap
      (coupled S T).E.toLinearMap (coupled S T).e (coupled S T).c
      (coupled S T).h (coupled S T).φ :=
  CompositionEvenEven.product S T hT CS CT

/-- An odd positive factor and an even paired factor yield an odd paired
certificate on the actual pair space. -/
def odd_even (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : S.PositiveOdd)
    (CT : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    OddPaired (coupled S T).X.toLinearMap (coupled S T).U.toLinearMap
      (coupled S T).E.toLinearMap (coupled S T).e (coupled S T).c (coupled S T).h :=
  Composition.oddEven S T hS hT (S.oddInvariantOrbitCone hS hpos) CT

omit [FiniteDimensional ℝ W] in
/-- The odd--even certificate proves positivity on the full signed
subgroup orbit, not only the forward semigroup orbit. -/
theorem odd_even_positive (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : S.PositiveOdd)
    (CT : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    (coupled S T).PositiveOdd :=
  (coupled S T).positiveOdd_of_oddPaired (by simp [hS,hT])
    (odd_even S T hS hT hpos CT)

/-- Two odd positive factors yield the exact even paired certificate of
the odd--odd product construction. -/
def odd_odd (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = -1) (hposS : S.PositiveOdd) (hposT : T.PositiveOdd) :
    EvenPaired (coupled S T).X.toLinearMap (coupled S T).U.toLinearMap
      (coupled S T).E.toLinearMap (coupled S T).e (coupled S T).c
      (coupled S T).h (coupled S T).φ :=
  CompositionOddOdd.paired (S.oddInvariantOrbitCone hS hposS)
    (T.oddInvariantOrbitCone hT hposT) hS hT

omit [FiniteDimensional ℝ W] in
/-- The first lift of an even paired positive realization is odd
positive, with the explicit cone of `cor:lifts`. -/
theorem firstLift_even_positive (T : RankOneSystem W) (hT : T.ν = 1)
    (CT : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    (coupled constantFactor T).PositiveOdd :=
  (coupled constantFactor T).positiveOdd_of_oddPaired (by simp [constantFactor,hT])
    (Composition.firstLiftPaired T hT CT)

/-- The first lift of an odd positive realization has an even paired
certificate. -/
def firstLift_odd (T : RankOneSystem W) (hT : T.ν = -1) (hpos : T.PositiveOdd) :
    EvenPaired (coupled constantFactor T).X.toLinearMap
      (coupled constantFactor T).U.toLinearMap (coupled constantFactor T).E.toLinearMap
      (coupled constantFactor T).e (coupled constantFactor T).c
      (coupled constantFactor T).h (coupled constantFactor T).φ :=
  CompositionOddOdd.paired Composition.constantInvariant (T.oddInvariantOrbitCone hT hpos)
    rfl hT

/-- When the pair realization is cyclic for A, the separating form and
the cyclic seed make the odd--even construction separated.  The same
argument is used after restriction and observation in the manuscript. -/
theorem oddEven_separated (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1)
    (K : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (L : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ)
    (hcyclic : Submodule.span ℝ (Set.range (fun n : ℕ =>
      ((coupled S T).A.toLinearMap ^ n) (coupled S T).e)) = ⊤) :
    (Composition.oddEven S T hS hT K L).Separated := by
  let P := Composition.oddEven S T hS hT K L
  constructor
  · apply HGM.Separation.interior_nonempty_of_cyclic P.C
      (coupled S T).A.toLinearMap (coupled S T).e P.seed
    · intro v hv
      exact P.negU_Y _ (P.X_C _ hv)
    · exact hcyclic
  · exact Composition.oddEven_disjoint_interiors S T hT K L

end HGM.Products
