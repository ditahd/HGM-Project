import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.CoupledResponse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!+# Coupling and reduction of arbitrary reversible linear systems

The ordered block system is defined before imposing reducedness or spectral
conditions. Its observed reachable quotient is the product of the revised
paper. All response identities below concern the actual distinguished vector.
-/

noncomputable section

namespace HGM.Reversible

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The ordered coupled system, with both original state spaces retained. -/
abbrev coupled (S : System V) (T : System W) : System (V × W) :=
  HGM.Coupled.coupled S T

/-- The actual observed reachable state space of the product. -/
abbrev ProductSpace (S : System V) (T : System W) :=
  (coupled S T).observedReachable

/-- Product means reduction of the ordered block realization. -/
def reducedProduct (S : System V) (T : System W) : System (ProductSpace S T) :=
  (coupled S T).reduced

theorem reduction_reduced (S : System V) : Reduced S.reduced :=
  ⟨S.reduced_reachable, S.reduced_observable⟩

theorem reducedProduct_reduced (S : System V) (T : System W) :
    Reduced (reducedProduct S T) :=
  reduction_reduced (coupled S T)

/-- Reduction is finite dimensional whenever the initial state space is. -/
instance observedReachableFiniteDimensional [FiniteDimensional ℝ V] (S : System V) :
    FiniteDimensional ℝ S.observedReachable := by
  apply FiniteDimensional.of_surjective S.toReduced
  intro a
  obtain ⟨v, hv⟩ := a.property
  exact ⟨v, Subtype.ext hv⟩

@[simp] theorem reducedProduct_type (S : System V) (T : System W) :
    (reducedProduct S T).ν = S.ν * T.ν := rfl

/-- The quotient kernel is precisely the invisible vectors among the
reachable vectors of the coupled system. -/
theorem reducedProduct_kernel (S : System V) (T : System W) :
    LinearMap.ker (Observation.reachableObservation
      (coupled S T).X (coupled S T).e (coupled S T).c) =
      (coupled S T).invisible.comap (coupled S T).reachable.subtype := rfl

/-- The first isomorphism theorem identifies the product state space with
the reachable states modulo their invisible kernel. -/
def reducedProductQuotientEquiv (S : System V) (T : System W) :
    ((coupled S T).reachable ⧸ LinearMap.ker
      (Observation.reachableObservation
        (coupled S T).X (coupled S T).e (coupled S T).c)) ≃ₗ[ℝ]
      ProductSpace S T :=
  (coupled S T).reductionEquiv

/-- Reduction preserves every coefficient of the distinguished response. -/
theorem reduced_response_series (S : System V) : S.reduced.response = S.response := by
  ext n
  simp only [RankOneSystem.coeff_response]
  have h := congrFun S.reduced_response (n : ℤ)
  simpa only [RankOneSystem.observation_apply, zpow_natCast] using h

/-- Reduction preserves the normalized transfer function. -/
theorem reduced_transfer (S : System V) : S.reduced.transfer = S.transfer := by
  simp only [RankOneSystem.transfer, reduced_response_series]

/-- The unreduced block system has the product transfer function. -/
theorem coupled_transfer (S : System V) (T : System W) :
    (coupled S T).transfer = S.transfer * T.transfer :=
  HGM.Coupled.coupled_transfer S T

/-- Consequently the actual reduced product has the product transfer
function, regardless of cancellations or redundant states. -/
theorem reducedProduct_transfer (S : System V) (T : System W) :
    (reducedProduct S T).transfer = S.transfer * T.transfer := by
  exact (reduced_transfer (coupled S T)).trans (coupled_transfer S T)

/-- The complete state response in the ordered coupling, not just the
response at the distinguished vector. -/
theorem coupled_observation_series (S : System V) (T : System W) (z : V) (w : W) :
    (coupled S T).observationSeries (z, w) =
      S.observationSeries z * T.transfer + T.observationSeries w :=
  HGM.Coupled.paired_observation_series S T z w

/-- No invisible reachable states means that the canonical observation map
is injective on the whole reachable space. -/
theorem toReduced_injective_of_disjoint (S : System V)
    (h : Disjoint S.reachable S.invisible) : Function.Injective S.toReduced := by
  intro a b hab
  apply Subtype.ext
  have hz : S.observation ((a : V) - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hab)
  have hr : (a : V) - b ∈ S.reachable := S.reachable.sub_mem a.property b.property
  have hn : (a : V) - b ∈ S.invisible := hz
  have hz' : (a : V) - b = 0 :=
    (Submodule.disjoint_def.mp h) _ hr hn
  exact sub_eq_zero.mp hz'

/-- Under the paper's zero-intersection hypothesis, restriction of
observation itself is a linear equivalence onto the reduced space. -/
def reachableReductionEquiv (S : System V)
    (h : Disjoint S.reachable S.invisible) : S.reachable ≃ₗ[ℝ] S.observedReachable :=
  LinearEquiv.ofBijective S.toReduced ⟨toReduced_injective_of_disjoint S h, by
    intro a
    obtain ⟨v, hv⟩ := a.property
    exact ⟨v, Subtype.ext hv⟩⟩

@[simp] theorem reachableReductionEquiv_apply (S : System V)
    (h : Disjoint S.reachable S.invisible) (v : S.reachable) :
    (reachableReductionEquiv S h v : ℤ → ℝ) = S.observation v := rfl

end HGM.Reversible
