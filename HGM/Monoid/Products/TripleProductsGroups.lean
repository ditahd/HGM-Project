import HGM.Monoid.Products.TripleProductsFinite
import HGM.Core.FreeGroups.PingPongLinear

/-!
# Groups of finite-base products and first lifts

The group conclusions of `thm:products` (b) and `cor:lifts` (b), obtained
from their constructed canonical separated phased certificates.
-/

noncomputable section

namespace HGM.Triple

open HGM.PingPong

/-- The actual product group is the asserted cyclic free product. -/
theorem product_odd_base_linear_group (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hbase : U.Base) {n : ℕ}
    (L : U.EvenPhasedSystem n) (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime U.p.poly T.q.poly) :
    IsFreePair (T.product U).system.U (T.product U).system.B ∧
      orderOf (T.product U).system.U = 2 ∧ orderOf (T.product U).system.B = 2*n ∧
      (Subgroup.zpowers (T.product U).system.A ⊔ Subgroup.zpowers (T.product U).system.B =
        Subgroup.zpowers (T.product U).system.U ⊔ Subgroup.zpowers (T.product U).system.B) ∧
      Nonempty (Monoid.CoprodI
        (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2*n)))) ≃*
        ↥(Subgroup.zpowers (T.product U).system.A ⊔
          Subgroup.zpowers (T.product U).system.B)) := by
  obtain ⟨P,hP⟩ := T.product_odd_base_finiteOrder U hT ho hbase L hperiod hcop
  have heven : Even (2*n) := ⟨n,by omega⟩
  have h := (T.product U).oddFiniteOrder_linear_projective_faithful P hP heven
  exact ⟨h.1, h.2.2.1, h.2.2.2, generated_A_B_eq_generated_U_B (T.product U).system,
    ⟨(T.product U).oddFiniteOrder_linear_Z2_ZMod P hP heven⟩⟩

/-- The first-lift group in `cor:lifts` (b), for the actual canonical
triple and the base's least antiperiod. -/
theorem lift_base_linear_group (T : HGM.Triple) (hbase : T.Base) {n : ℕ}
    (L : T.EvenPhasedSystem n) :
    IsFreePair T.lift.system.U T.lift.system.B ∧
      orderOf T.lift.system.U = 2 ∧ orderOf T.lift.system.B = 2*n ∧
      (Subgroup.zpowers T.lift.system.A ⊔ Subgroup.zpowers T.lift.system.B =
        Subgroup.zpowers T.lift.system.U ⊔ Subgroup.zpowers T.lift.system.B) ∧
      Nonempty (Monoid.CoprodI
        (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2*n)))) ≃*
        ↥(Subgroup.zpowers T.lift.system.A ⊔ Subgroup.zpowers T.lift.system.B)) := by
  obtain ⟨P,hP⟩ := T.lift_base_phased hbase L
  have heven : Even (2*n) := ⟨n,by omega⟩
  have h := T.lift.oddFiniteOrder_linear_projective_faithful P hP heven
  exact ⟨h.1, h.2.2.1, h.2.2.2, generated_A_B_eq_generated_U_B T.lift.system,
    ⟨T.lift.oddFiniteOrder_linear_Z2_ZMod P hP heven⟩⟩

end HGM.Triple
