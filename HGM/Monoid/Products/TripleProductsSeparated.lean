import HGM.Monoid.Products.TripleProductsPositive
import HGM.Monoid.Products.ModelCancellationKernel
import HGM.Core.Reversible.RealizationCones

/-!
# Separated odd--even products of actual triples

The one-sided coprimality clause in `thm:products` (a).  The separating
form is restricted to reachable states before being transported to the
canonical product model, so cancellation in the other order is allowed.
-/

noncomputable section

namespace HGM.Triple

open HGM.Coupled HGM.Composition HGM.ConeSystems HGM.ObservationCones

private theorem separated_sign_even (T : HGM.Triple) (h : Even T.d) : T.system.ν = 1 :=
  h.neg_one_pow

private theorem separated_sign_odd (T : HGM.Triple) (h : Odd T.d) : T.system.ν = -1 :=
  h.neg_one_pow

/-- Under the manuscript's one-sided coprimality hypothesis, the actual
response map is injective on the reachable pair subspace. -/
theorem pairedToProduct_injective_of_coprime (T U : HGM.Triple)
    (hcop : IsCoprime U.p.poly T.q.poly) :
    Function.Injective (T.pairedToProduct U) := by
  intro v w hvw
  apply Subtype.ext
  apply T.paired_observation_injective_of_coprime U hcop
  rw [← T.pairedToProduct_observation U v, ← T.pairedToProduct_observation U w, hvw]

/-- The separated clause of `thm:products` (a), including products with
cancellation in the opposite order. -/
theorem product_odd_even_separated (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible)
    (ho : Odd T.d) (he : Even U.d) (hcop : IsCoprime U.p.poly T.q.poly) :
    Odd (T.product U).d ∧ ∃ P : (T.product U).OddPairedSystem, P.Separated := by
  have hS := separated_sign_odd T ho
  have hR := separated_sign_even U he
  have hp : T.system.PositiveOdd := by
    rcases hT.2 with h | h
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) h.1)
    · exact h.2
  have hL : Nonempty U.EvenPairedSystem := by
    rcases hU.2 with h | h
    · exact h.2
    · exact False.elim ((Nat.not_even_iff_odd.mpr h.1) he)
  obtain ⟨L⟩ := hL
  let K := T.system.oddInvariantOrbitCone hS hp
  let P := Composition.oddEven T.system U.system hS hR K L
  have hν : (coupled T.system U.system).ν = (T.product U).system.ν := by
    simp only [coupled_ν]
    exact (T.product_nu U).symm
  let Q : (T.product U).OddPairedSystem := Realization.oddTo
    (coupled T.system U.system) (T.product U).system
    (T.product U).system_reachable (T.product U).system_observable hν
    (T.paired_system_response U) P
  constructor
  · apply (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).mp
    change (T.product U).nu = -1
    rw [product_nu]
    change T.system.ν * U.system.ν = -1
    rw [hS,hR]
    norm_num
  · refine ⟨Q, ?_⟩
    apply Realization.oddTo_separated (coupled T.system U.system) (T.product U).system
      (T.product U).system_reachable (T.product U).system_observable hν
      (T.paired_system_response U) P (T.pairedToProduct_injective_of_coprime U hcop)
      ((secondCorrection U.system).comp (coupled T.system U.system).reachable.subtype)
    · apply Composition.secondCorrection_restrict_ne_zero T.system U.system hR L
      exact (coupled T.system U.system).X_mem_reachable
        (coupled T.system U.system).e_mem_reachable
    · intro v hv
      exact Composition.secondCorrection_C T.system U.system hR K L hv
    · intro v hv
      exact Composition.secondCorrection_Y T.system U.system hR K L hv

end HGM.Triple
