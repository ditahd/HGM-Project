import HGM.Monoid.Products.ModelCancellationKernel
import HGM.Core.Model.Minimal
import HGM.Core.Reversible.TripleProduct
import HGM.Core.Reversible.Realization

/-! # The paired realization of the actual product triple -/

noncomputable section
open Polynomial

namespace HGM.Triple

/-- Substitution of `-t` in the cancelling factor multiplies the product
response numerator to the unreduced series-connection numerator. -/
theorem cancellation_mul_responseNumerator (T U : HGM.Triple) :
    (T.cancellation U).poly.comp (-X) * (T.product U).responseNumerator =
      (1 + X) * T.responseNumerator * U.responseNumerator := by
  have hx : (1 + X : ℝ[X]) ≠ 0 := by
    simpa [add_comm] using (monic_X_add_C (1 : ℝ)).ne_zero
  have hf : (T.cancellation U).poly.comp (-X) * (T.product U).f.comp (-X) =
      T.f.comp (-X) * U.f.comp (-X) := by
    simpa only [mul_comp] using congrArg (fun p : ℝ[X] => p.comp (-X))
      (T.cancellation_mul_product_f U)
  apply mul_left_cancel₀ hx
  calc
    _ = (T.cancellation U).poly.comp (-X) *
        ((1 + X) * (T.product U).responseNumerator) := by ring
    _ = C (T.nu * U.nu) *
        ((T.cancellation U).poly.comp (-X) * (T.product U).f.comp (-X)) := by
      rw [responseNumerator_mul, product_nu]
      ring
    _ = (C T.nu * T.f.comp (-X)) * (C U.nu * U.f.comp (-X)) := by
      rw [hf, C_mul]
      ring
    _ = ((1 + X) * T.responseNumerator) * ((1 + X) * U.responseNumerator) := by
      rw [T.responseNumerator_mul, U.responseNumerator_mul]
    _ = _ := by ring

/-- The denominator cancellation identity at `-t`. -/
theorem cancellation_mul_product_delta (T U : HGM.Triple) :
    (T.cancellation U).poly.comp (-X) * (T.product U).delta = T.delta * U.delta := by
  simpa only [delta, mul_comp] using congrArg (fun p : ℝ[X] => p.comp (-X))
    (T.cancellation_mul_product_g U)

/-- The actual response of the paired canonical states is the actual response
of the product triple, including cancellation. -/
theorem paired_system_response (T U : HGM.Triple) :
    (Coupled.coupled T.system U.system).response = (T.product U).system.response := by
  have hD : ((T.delta * U.delta : ℝ[X]) : PowerSeries ℝ) ≠ 0 := by
    apply fun h => (mul_ne_zero T.rationalCoordinates.denominator_ne_zero
      U.rationalCoordinates.denominator_ne_zero) (Polynomial.coe_eq_zero_iff.mp h)
  apply mul_left_cancel₀ hD
  have hp := CoupledCancellation.paired_numerator_identity
    T.rationalCoordinates U.rationalCoordinates T.system.e 0
  have he : (T.rationalCoordinates.numerator T.system.e : ℝ[X]) = T.responseNumerator := by
    rw [rationalCoordinates_numerator, system_e, modelNumeratorEquiv_apply, numerator_e]
    rfl
  have hnum : U.rationalCoordinates.transferNumerator * T.responseNumerator =
      (T.cancellation U).poly.comp (-X) * (T.product U).responseNumerator := by
    rw [CoupledCancellation.RationalCoordinates.transferNumerator,
      rationalCoordinates_numerator, U.system_e, U.modelNumeratorEquiv_apply, U.numerator_e]
    change ((1 + X) * U.responseNumerator) * T.responseNumerator = _
    rw [cancellation_mul_responseNumerator]
    ring
  have hprod : ((T.delta * U.delta : ℝ[X]) : PowerSeries ℝ) *
      (T.product U).system.response =
      (((T.cancellation U).poly.comp (-X) * (T.product U).responseNumerator : ℝ[X]) :
        PowerSeries ℝ) := by
    rw [← T.cancellation_mul_product_delta U, Polynomial.coe_mul, system_response,
      mul_assoc, (T.product U).delta_mul_responseSeries, ← Polynomial.coe_mul]
  rw [hprod]
  simpa only [RankOneSystem.response, Coupled.coupled_e,
    rationalCoordinates_denominator, he, map_zero, Submodule.coe_zero,
    mul_zero, add_zero, hnum] using hp

/-- The observation map of Proposition `prop:composite` (b), with the actual
canonical product model as its codomain. -/
def pairedToProduct (T U : HGM.Triple) :
    (Coupled.coupled T.system U.system).reachable →ₗ[ℝ] (T.product U).ModelSpace :=
  Realization.map _ _ (T.product U).system_reachable (T.product U).system_observable
    (by simp [Coupled.coupled_ν]) (T.paired_system_response U)

/-- The paired observation map is onto the product sequence space. -/
theorem pairedToProduct_surjective (T U : HGM.Triple) :
    Function.Surjective (T.pairedToProduct U) :=
  Realization.map_surjective _ _ _ _ _ _

/-- On every reachable paired state, the resulting canonical state is exactly
its bilateral observed sequence. -/
theorem pairedToProduct_observation (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    (T.pairedToProduct U v : ℤ → ℝ) = (Coupled.coupled T.system U.system).observation v := by
  rw [← (T.product U).system_observation]
  exact Realization.map_observation _ _ _ _ _ _ v

/-- The exact reachable/invisible quotient of the actual paired system. -/
def pairedQuotientEquiv (T U : HGM.Triple) :=
  Realization.quotientEquiv (Coupled.coupled T.system U.system) (T.product U).system
    (T.product U).system_reachable (T.product U).system_observable
    (by simp [Coupled.coupled_ν]) (T.paired_system_response U)

/-- Without cancellation the whole pair space is the canonical product model. -/
def pairedEquivOfNoCancellation (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly) :
    (T.ModelSpace × U.ModelSpace) ≃ₗ[ℝ] (T.product U).ModelSpace :=
  Realization.equivOfFinrankEq _ _ (T.product U).system_reachable
    (T.product U).system_observable (by simp [Coupled.coupled_ν])
    (T.paired_system_response U) (by
      rw [Module.finrank_prod, T.model_finrank, U.model_finrank,
        product_eq_productNoCancellation T U hpq hqp]
      exact (T.productNoCancellation U hpq hqp).model_finrank.symm)

/-- The source reachability assertion in the no-cancellation case. -/
theorem paired_reachable_of_noCancellation (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly) :
    (Coupled.coupled T.system U.system).reachable = ⊤ := by
  apply Realization.reachable_eq_top_of_finrank_eq _ _
    (T.product U).system_reachable (T.product U).system_observable
    (by simp [Coupled.coupled_ν]) (T.paired_system_response U)
  rw [Module.finrank_prod, T.model_finrank, U.model_finrank,
    product_eq_productNoCancellation T U hpq hqp]
  exact (T.productNoCancellation U hpq hqp).model_finrank.symm

/-- The current observation is preserved by passage to the canonical product. -/
theorem pairedToProduct_c (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    (T.product U).system.c (T.pairedToProduct U v) =
      (Coupled.coupled T.system U.system).c v :=
  Realization.map_c _ _ _ _ _ _ v

/-- The previous observation is preserved by passage to the canonical product. -/
theorem pairedToProduct_h (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    (T.product U).system.h (T.pairedToProduct U v) =
      (Coupled.coupled T.system U.system).h v :=
  Realization.map_h _ _ _ _ _ _ v

/-- The correction is preserved by passage to the canonical product. -/
theorem pairedToProduct_φ (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    (T.product U).system.φ (T.pairedToProduct U v) =
      (Coupled.coupled T.system U.system).φ v :=
  Realization.map_φ _ _ _ _ _ _ v

/-- The distinguished state maps to the canonical distinguished state. -/
theorem pairedToProduct_e (T U : HGM.Triple) :
    T.pairedToProduct U ⟨(Coupled.coupled T.system U.system).e,
      (Coupled.coupled T.system U.system).e_mem_reachable⟩ = (T.product U).e :=
  Realization.map_e _ _ _ _ _ _

/-- The shift intertwines under the canonical paired observation map. -/
theorem pairedToProduct_X (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    T.pairedToProduct U ⟨(Coupled.coupled T.system U.system).X v,
      (Coupled.coupled T.system U.system).X_mem_reachable v.property⟩ =
      (T.product U).system.X (T.pairedToProduct U v) :=
  Realization.map_X _ _ _ _ _ _ v

/-- Reversal intertwines under the canonical paired observation map. -/
theorem pairedToProduct_E (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    T.pairedToProduct U ⟨(Coupled.coupled T.system U.system).E v,
      (Coupled.coupled T.system U.system).E_mem_reachable v.property⟩ =
      (T.product U).system.E (T.pairedToProduct U v) :=
  Realization.map_E _ _ _ _ _ _ v

/-- The rank-one map intertwines under the canonical paired observation map. -/
theorem pairedToProduct_U (T U : HGM.Triple)
    (v : (Coupled.coupled T.system U.system).reachable) :
    T.pairedToProduct U ⟨(Coupled.coupled T.system U.system).U v,
      (Coupled.coupled T.system U.system).U_mem_reachable v.property⟩ =
      (T.product U).system.U (T.pairedToProduct U v) :=
  Realization.map_U _ _ _ _ _ _ v

/-- Under the one-sided cross-coprimality condition, restriction to the
reachable subspace is an isomorphism onto the canonical product. -/
def pairedEquivOfObservable (T U : HGM.Triple)
    (hqp : IsCoprime U.p.poly T.q.poly) :
    (Coupled.coupled T.system U.system).reachable ≃ₗ[ℝ] (T.product U).ModelSpace :=
  LinearEquiv.ofBijective (T.pairedToProduct U) ⟨by
    intro v w h
    apply Subtype.ext
    apply T.paired_observation_injective_of_coprime U hqp
    rw [← T.pairedToProduct_observation U v, ← T.pairedToProduct_observation U w, h],
    T.pairedToProduct_surjective U⟩

/-- In the no-cancellation case the full isomorphism is the actual observation
map on every paired state. -/
theorem pairedEquivOfNoCancellation_observation (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (v : T.ModelSpace × U.ModelSpace) :
    (T.pairedEquivOfNoCancellation U hpq hqp v : ℤ → ℝ) =
      (Coupled.coupled T.system U.system).observation v := by
  rw [← (T.product U).system_observation]
  exact Realization.equivOfFinrankEq_observation _ _ _ _ _ _ _ v

/-- The no-cancellation isomorphism carries `e` to the canonical state. -/
theorem pairedEquivOfNoCancellation_e (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly) :
    T.pairedEquivOfNoCancellation U hpq hqp (T.e,0) = (T.product U).e :=
  Realization.equivOfFinrankEq_e _ _ _ _ _ _ _

/-- The no-cancellation isomorphism intertwines the shift. -/
theorem pairedEquivOfNoCancellation_X (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (v : T.ModelSpace × U.ModelSpace) :
    T.pairedEquivOfNoCancellation U hpq hqp ((Coupled.coupled T.system U.system).X v) =
      (T.product U).system.X (T.pairedEquivOfNoCancellation U hpq hqp v) :=
  Realization.equivOfFinrankEq_X _ _ _ _ _ _ _ v

/-- The no-cancellation isomorphism intertwines reversal. -/
theorem pairedEquivOfNoCancellation_E (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (v : T.ModelSpace × U.ModelSpace) :
    T.pairedEquivOfNoCancellation U hpq hqp ((Coupled.coupled T.system U.system).E v) =
      (T.product U).system.E (T.pairedEquivOfNoCancellation U hpq hqp v) :=
  Realization.equivOfFinrankEq_E _ _ _ _ _ _ _ v

/-- The no-cancellation isomorphism intertwines the rank-one map. -/
theorem pairedEquivOfNoCancellation_U (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (v : T.ModelSpace × U.ModelSpace) :
    T.pairedEquivOfNoCancellation U hpq hqp ((Coupled.coupled T.system U.system).U v) =
      (T.product U).system.U (T.pairedEquivOfNoCancellation U hpq hqp v) :=
  Realization.equivOfFinrankEq_U _ _ _ _ _ _ _ v

/-- The current observation is unchanged by the no-cancellation isomorphism. -/
theorem pairedEquivOfNoCancellation_c (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (v : T.ModelSpace × U.ModelSpace) :
    (T.product U).system.c (T.pairedEquivOfNoCancellation U hpq hqp v) =
      (Coupled.coupled T.system U.system).c v :=
  Realization.equivOfFinrankEq_c _ _ _ _ _ _ _ v

/-- The previous observation is unchanged by the no-cancellation isomorphism. -/
theorem pairedEquivOfNoCancellation_h (T U : HGM.Triple)
    (hpq : IsCoprime T.p.poly U.q.poly) (hqp : IsCoprime U.p.poly T.q.poly)
    (v : T.ModelSpace × U.ModelSpace) :
    (T.product U).system.h (T.pairedEquivOfNoCancellation U hpq hqp v) =
      (Coupled.coupled T.system U.system).h v :=
  Realization.equivOfFinrankEq_h _ _ _ _ _ _ _ v

end HGM.Triple
