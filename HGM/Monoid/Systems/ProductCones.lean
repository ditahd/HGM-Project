import HGM.Monoid.Systems.ProductConesEvenEven
import HGM.Monoid.Systems.ProductConesOddEven
import HGM.Monoid.Systems.ProductConesOddOdd
import HGM.Monoid.Systems.ShearTransport
import HGM.Monoid.Systems.OperationsIso
import HGM.Monoid.Systems.PathsReduction
import HGM.Monoid.Systems.Positivity
import HGM.Core.Reversible.OddOrbitCone

/-!
# Positivity of the actual reduced product

The three constructors below use precisely the sheared cones of section 05.
Their linear inverse images give tables on the ordered coupled realization;
restriction and observation give the table on its actual reduced product.
-/
noncomputable section
namespace HGM.ReversibleProductCones

open HGM.ConeSystems HGM.ReversibleShear HGM.ObservationCones

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The even cone is the largest subcone of the factor product on which
its correction functional is nonnegative. -/
theorem evenCone_maximal (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) (D : PointedCone ℝ (V × W))
    (hprod : D ≤ C₁.prod C₂) (hphi : ∀ v ∈ D, 0 ≤ (system S T).φ v) :
    D ≤ evenCone S T C₁ C₂ := by
  intro v hv
  exact ⟨(hprod hv).1,(hprod hv).2,hphi v hv⟩

/-- The odd cone is the largest subcone of the factor product preserved
by signed reversal. -/
theorem oddCone_maximal (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) (D : PointedCone ℝ (V × W))
    (hprod : D ≤ C₁.prod C₂) (hE : ∀ v ∈ D, -(system S T).E v ∈ D) :
    D ≤ oddCone S T C₁ C₂ := by
  intro v hv
  exact ⟨(hprod hv).1,(hprod hv).2,(hprod (hE v hv)).1,(hprod (hE v hv)).2⟩

/-- The literal even–even table returned to the original coupled coordinates. -/
def coupledEvenEven (S : RankOneSystem V) (T : RankOneSystem W) (hT : T.ν = 1)
    (A : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :=
  (fromSheared S T).evenMap (EvenEven.product S T hT A B)

/-- The literal odd–even endpoint table in the original coupled coordinates. -/
def coupledOddEven (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1)
    (A : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :=
  (fromSheared S T).oddMap (OddEven.product S T hS hT A B)

/-- The exact odd–odd cone table in the original coupled coordinates. -/
def coupledOddOdd (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = -1)
    (A : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (B : OddInvariant T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h) :=
  (fromSheared S T).evenMap (HGM.ReversibleProductConesOddOdd.paired A B hS hT)

/-- The original-coordinate form of the common separator. -/
def coupledSeparator (S : RankOneSystem V) (T : RankOneSystem W) :
    Module.Dual ℝ (V × W) := (separator S T).comp (coordinates S T).toLinearMap

private theorem coupledSeparator_C (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1)
    (A : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ)
    {v : V × W} (hv : v ∈ (coupledOddEven S T hS hT A B).C) :
    0 ≤ coupledSeparator S T v := by
  rcases hv with ⟨w,hw,rfl⟩
  change 0 ≤ separator S T (coordinates S T ((coordinates S T).symm w))
  rw [LinearEquiv.apply_symm_apply]
  exact OddEven.separator_C S T A B hw

private theorem coupledSeparator_Y (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1)
    (A : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ)
    {v : V × W} (hv : v ∈ (coupledOddEven S T hS hT A B).Y) :
    coupledSeparator S T v ≤ 0 := by
  rcases hv with ⟨w,hw,rfl⟩
  change separator S T (coordinates S T ((coordinates S T).symm w)) ≤ 0
  rw [LinearEquiv.apply_symm_apply]
  exact OddEven.separator_Y S T hT A B hw

private theorem coupledSeparator_reachable_ne_zero (S : RankOneSystem V)
    (T : RankOneSystem W) (hT : T.ν = 1)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ) :
    (coupledSeparator S T).comp (Coupled.coupled S T).reachable.subtype ≠ 0 := by
  intro hz
  have hxe := (toSheared S T).map_X (Coupled.coupled S T).e
  rw [(toSheared S T).map_e] at hxe
  have he := LinearMap.congr_fun hz
    ⟨(Coupled.coupled S T).X (Coupled.coupled S T).e,
      (Coupled.coupled S T).X_mem_reachable (Coupled.coupled S T).e_mem_reachable⟩
  change separator S T (coordinates S T ((Coupled.coupled S T).X
    (Coupled.coupled S T).e)) = 0 at he
  change coordinates S T ((Coupled.coupled S T).X (Coupled.coupled S T).e) =
    (system S T).X (system S T).e at hxe
  rw [hxe] at he
  have hi := OddEven.separator_X_seed S T hT B
  linarith

section Analytic
variable {Vn Wn : Type*} [NormedAddCommGroup Vn] [NormedSpace ℝ Vn]
  [FiniteDimensional ℝ Vn] [NormedAddCommGroup Wn] [NormedSpace ℝ Wn]
  [FiniteDimensional ℝ Wn]

/-- The source separator descends under precisely the zero-intersection condition. -/
theorem reducedOddEven_separated (S : RankOneSystem Vn) (T : RankOneSystem Wn)
    (hS : S.ν = -1) (hT : T.ν = 1)
    (A : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ)
    (hkernel : Disjoint (Coupled.coupled S T).reachable (Coupled.coupled S T).invisible) :
    (oddDescent (Coupled.coupled S T) (coupledOddEven S T hS hT A B)).Separated := by
  constructor
  · exact (oddDescent_interior_nonempty (Coupled.coupled S T)
      (coupledOddEven S T hS hT A B)).1
  · exact observation_images_disjoint_interiors_of_injective (Coupled.coupled S T)
      (HGM.Reversible.toReduced_injective_of_disjoint _ hkernel)
      (oddRestrict _ (coupledOddEven S T hS hT A B)).C
      (oddRestrict _ (coupledOddEven S T hS hT A B)).Y
      ((coupledSeparator S T).comp (Coupled.coupled S T).reachable.subtype)
      (coupledSeparator_reachable_ne_zero S T hT B)
      (fun _ hv => coupledSeparator_C S T hS hT A B hv)
      (fun _ hv => coupledSeparator_Y S T hS hT A B hv)
end Analytic
end HGM.ReversibleProductCones

namespace HGM.Reversible
open HGM.ConeSystems HGM.ReversibleProductCones HGM.ObservationCones

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The invariant cone required by the source construction is built from
all signed group translates of the actual distinguished vector. -/
def positiveInvariant (S : System V) (hS : S.ν = -1) (hp : PathPositive S) :
    OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h :=
  S.oddInvariantOrbitCone hS (S.positiveOdd_iff_groupOrbit.mpr
    ((pathPositive_iff_groupOrbit_of_odd S hS).mp hp))

private theorem productPositive_even_even (S : System V) (T : System W)
    (hS : S.ν = 1) (hT : T.ν = 1) (hpS : PathPositive S) (hpT : PathPositive T) :
    PathPositive (reducedProduct S T) := by
  obtain ⟨A⟩ := (pathPositive_iff_evenPaired S hS).mp hpS
  obtain ⟨B⟩ := (pathPositive_iff_evenPaired T hT).mp hpT
  have hν : (coupled S T).ν = 1 := by simp [hS,hT]
  exact (pathPositive_iff_reduced (coupled S T)).mp
    ((pathPositive_iff_evenPaired (coupled S T) hν).mpr
      ⟨coupledEvenEven S T hT A B⟩)

private theorem productPositive_odd_even (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpS : PathPositive S) (hpT : PathPositive T) :
    PathPositive (reducedProduct S T) := by
  obtain ⟨B⟩ := (pathPositive_iff_evenPaired T hT).mp hpT
  have hν : (coupled S T).ν = -1 := by simp [hS,hT]
  exact (pathPositive_iff_reduced (coupled S T)).mp
    ((pathPositive_iff_oddPaired (coupled S T) hν).mpr
      ⟨coupledOddEven S T hS hT (positiveInvariant S hS hpS) B⟩)

private theorem productPositive_odd_odd (S : System V) (T : System W)
    (hS : S.ν = -1) (hT : T.ν = -1) (hpS : PathPositive S) (hpT : PathPositive T) :
    PathPositive (reducedProduct S T) := by
  have hν : (coupled S T).ν = 1 := by simp [hS,hT]
  exact (pathPositive_iff_reduced (coupled S T)).mp
    ((pathPositive_iff_evenPaired (coupled S T) hν).mpr
      ⟨coupledOddOdd S T hS hT (positiveInvariant S hS hpS) (positiveInvariant T hT hpT)⟩)

/-- Positivity of the actual reduced product, for all four ordered parity
cases. This implication needs no spectral assumptions. -/
theorem reducedProduct_positive (S : System V) (T : System W)
    (hpS : PathPositive S) (hpT : PathPositive T) : PathPositive (reducedProduct S T) := by
  rcases S.ν_eq_one_or_neg_one with hS | hS <;>
    rcases T.ν_eq_one_or_neg_one with hT | hT
  · exact productPositive_even_even S T hS hT hpS hpT
  · exact (reducedProductComm S T).pathPositive_iff.mpr
      (productPositive_odd_even T S hT hS hpT hpS)
  · exact productPositive_odd_even S T hS hT hpS hpT
  · exact productPositive_odd_odd S T hS hT hpS hpT

/-- Theorem `thm:levelt-products`, including the disjoint table under the
paper's one-sided injectivity hypothesis. -/
theorem positiveProducts (S : System V) (T : System W)
    (_hStandingS : Standing S) (_hStandingT : Standing T)
    (hpS : PathPositive S) (hpT : PathPositive T) :
    PathPositive (reducedProduct S T) ∧
      (S.ν = -1 → T.ν = 1 → Disjoint (coupled S T).reachable (coupled S T).invisible →
        ∃ P : OddPaired (reducedProduct S T).X.toLinearMap (reducedProduct S T).U.toLinearMap
          (reducedProduct S T).E.toLinearMap (reducedProduct S T).e
          (reducedProduct S T).c (reducedProduct S T).h, P.Separated) := by
  refine ⟨reducedProduct_positive S T hpS hpT,?_⟩
  intro hS hT hkernel
  obtain ⟨B⟩ := (pathPositive_iff_evenPaired T hT).mp hpT
  exact ⟨oddDescent (coupled S T)
      (coupledOddEven S T hS hT (positiveInvariant S hS hpS) B),
    reducedOddEven_separated S T hS hT (positiveInvariant S hS hpS) B hkernel⟩

end HGM.Reversible
