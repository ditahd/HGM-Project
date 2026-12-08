import HGM.Core.Reversible.CoupledPolynomial
import HGM.Core.Model.Minimal
import HGM.Core.Reversible.Observation

/-! # Minimality of the normalized factor transfer realizations

This supplies the assertions about `(X,(I+X)e,c,1)` in the prose following
`lem:two-cancellations`, including equality of the paired reachable spaces.
-/

noncomputable section
open Polynomial

namespace HGM.TransferMinimality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coprime operator polynomials give injectivity of an evaluated factor when
the other polynomial annihilates the operator. -/
theorem aeval_injective {χ f : ℝ[X]} (X : V →ₗ[ℝ] V)
    (hχ : aeval X χ = 0) (hcop : IsCoprime χ f) :
    Function.Injective (aeval X f) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨a,b,hab⟩ := hcop
  have h := congrArg (fun p : ℝ[X] => aeval X p v) hab
  simp only [aeval_add, aeval_mul, LinearMap.add_apply, Module.End.mul_apply,
    hχ, LinearMap.zero_apply, map_zero, show aeval X f v = 0 from hv,
    add_zero, aeval_one, Module.End.one_apply] at h
  exact h.symm

/-- Finite-dimensional invariant subspaces are stable under taking the unique
preimage under an injective endomorphism. -/
theorem mem_of_image_mem [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V)
    (hinj : Function.Injective f) (P : Submodule ℝ V)
    (hP : ∀ v ∈ P, f v ∈ P) {v : V} (hv : f v ∈ P) : v ∈ P := by
  let fp : P →ₗ[ℝ] P := f.restrict hP
  have hi : Function.Injective fp := by
    intro a b h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hi ⟨f v,hv⟩
  have he : f w = f v := congrArg Subtype.val hw
  exact (hinj he) ▸ w.property

/-- Replacing `e` by `(I+X)e` leaves its forward reachable span unchanged
provided `I+X` is injective. -/
theorem cyclicSpan_add_input [FiniteDimensional ℝ V] (X : V →ₗ[ℝ] V) (e : V)
    (hinj : Function.Injective ((LinearMap.id : V →ₗ[ℝ] V) + X)) :
    Companion.cyclicSpan X (e + X e) = Companion.cyclicSpan X e := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    apply Companion.pow_mem_of_invariant (Companion.cyclicSpan_invariant X e)
    exact (Companion.cyclicSpan X e).add_mem (Companion.self_mem_cyclicSpan _ _)
      (Companion.cyclicSpan_invariant X e _ (Companion.self_mem_cyclicSpan _ _))
  · have he' : ((LinearMap.id : V →ₗ[ℝ] V) + X) e ∈ Companion.cyclicSpan X (e + X e) :=
      Companion.self_mem_cyclicSpan _ _
    have he : e ∈ Companion.cyclicSpan X (e + X e) := by
      apply mem_of_image_mem ((LinearMap.id : V →ₗ[ℝ] V) + X) hinj _ _ he'
      intro v hv
      exact (Companion.cyclicSpan X (e + X e)).add_mem hv
        (Companion.cyclicSpan_invariant X (e + X e) v hv)
    exact Submodule.span_le.mpr (by
      rintro _ ⟨n,rfl⟩
      exact Companion.pow_mem_of_invariant
        (Companion.cyclicSpan_invariant X (e + X e)) he n)

/-- In finite dimension forward and bilateral reachable spans coincide for any
input state, independently of rank-one-system normalization. -/
theorem reachable_eq_forward [FiniteDimensional ℝ V] (X : V ≃ₗ[ℝ] V) (e : V) :
    Observation.reachable X e = Companion.cyclicSpan X.toLinearMap e := by
  apply le_antisymm
  · exact Observation.reachable_le_of_shift_mem X e _
      (Companion.self_mem_cyclicSpan _ _) (Companion.cyclicSpan_invariant _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (X.toLinearMap ^ n) e ∈ Observation.reachable X e
    rw [Coupled.end_pow_apply]
    simpa only [zpow_natCast] using Observation.zpow_e_mem_reachable X e (n : ℤ)

/-- `(I+X)e` and `e` have exactly the same bilateral reachable states. -/
theorem reachable_add_input [FiniteDimensional ℝ V] (X : V ≃ₗ[ℝ] V) (e : V)
    (hinj : Function.Injective ((LinearMap.id : V →ₗ[ℝ] V) + X.toLinearMap)) :
    Observation.reachable X (e + X e) = Observation.reachable X e := by
  rw [reachable_eq_forward, reachable_eq_forward]
  exact cyclicSpan_add_input X.toLinearMap e hinj

end HGM.TransferMinimality

namespace HGM.Triple

/-- The normalized response of the canonical system is the fixed-denominator
function series `W`. -/
theorem system_transfer (T : HGM.Triple) : T.system.transfer = T.functionSeries := by
  rw [RankOneSystem.transfer, T.system_response, T.one_add_X_mul_responseSeries]

/-- The actual factor transfer normalization `eq:transfer-normalization`. -/
theorem functionSeries_transfer_normalization (T : HGM.Triple) :
    T.functionSeries = 1 + PowerSeries.X *
      T.system.observationSeries (T.system.e + T.system.X T.system.e) := by
  rw [← T.system_transfer]
  exact T.system.transfer_normalization

/-- The shift characteristic polynomial does not vanish at `-1`. -/
theorem shiftPolynomial_eval_neg_one_ne_zero (T : HGM.Triple) :
    T.shiftPolynomial.eval (-1) ≠ 0 := by
  have hn : T.nu ≠ 0 := by unfold nu; exact pow_ne_zero _ (by norm_num)
  simpa only [shiftPolynomial, delta, eval_mul, eval_C, eval_comp, eval_neg,
    eval_X, neg_neg] using mul_ne_zero hn T.g_eval_one_ne_zero

/-- `I+X` is injective in the actual canonical model. -/
theorem model_one_add_X_injective (T : HGM.Triple) :
    Function.Injective ((LinearMap.id : T.ModelSpace →ₗ[ℝ] T.ModelSpace) + T.system.X.toLinearMap) := by
  have hc : IsCoprime T.shiftPolynomial (X + 1) := by
    rcases (irreducible_X_sub_C (-1 : ℝ)).isCoprime_or_dvd T.shiftPolynomial with h | h
    · simpa using h.symm
    · exact False.elim (T.shiftPolynomial_eval_neg_one_ne_zero
        ((dvd_iff_isRoot).mp (by simpa using h)))
  have h := TransferMinimality.aeval_injective T.system.X.toLinearMap T.shiftPolynomial_aeval hc
  simpa only [aeval_add, aeval_X, aeval_one, add_comm] using h

/-- The normalized transfer input is cyclic, so the factor realization of `W`
is reachable. -/
theorem model_normalized_input_cyclic (T : HGM.Triple) :
    Companion.Cyclic T.system.X.toLinearMap (T.system.e + T.system.X T.system.e) := by
  change Companion.cyclicSpan T.system.X.toLinearMap
    (T.system.e + T.system.X.toLinearMap T.system.e) = ⊤
  rw [TransferMinimality.cyclicSpan_add_input T.system.X.toLinearMap T.system.e
    T.model_one_add_X_injective]
  exact T.model_cyclic_X

/-- The normalized transfer input reaches every state of a canonical factor. -/
theorem model_normalized_input_reachable (T : HGM.Triple) :
    Observation.reachable T.system.X (T.system.e + T.system.X T.system.e) = ⊤ := by
  rw [TransferMinimality.reachable_add_input _ _ T.model_one_add_X_injective]
  exact T.system_reachable

/-- The normalized factor remains observable, since observation and shift
have not changed. -/
theorem model_normalized_input_observable (T : HGM.Triple) :
    Observation.invisible T.system.X T.system.c = ⊥ := T.system_observable

/-- The actual inverse-bearing linear equivalence `I+X` for a factor. -/
def model_one_add_X_equiv (T : HGM.Triple) : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace :=
  LinearEquiv.ofInjectiveEndo ((LinearMap.id : T.ModelSpace →ₗ[ℝ] T.ModelSpace) + T.system.X.toLinearMap) T.model_one_add_X_injective

@[simp] theorem model_one_add_X_equiv_apply (T : HGM.Triple) (v : T.ModelSpace) :
    T.model_one_add_X_equiv v = v + T.system.X v := rfl

/-- The block triangular shift also has `I+X` injective. -/
theorem paired_one_add_X_injective (T U : HGM.Triple) :
    Function.Injective ((LinearMap.id : (T.ModelSpace × U.ModelSpace) →ₗ[ℝ] (T.ModelSpace × U.ModelSpace)) + (Coupled.coupled T.system U.system).X.toLinearMap) := by
  intro v w h
  have hz : v.1 = w.1 := T.model_one_add_X_injective (congrArg Prod.fst h)
  apply Prod.ext hz
  apply U.model_one_add_X_injective
  change v.2 + U.system.X v.2 = w.2 + U.system.X w.2
  have hw := congrArg Prod.snd h
  change v.2 + (U.system.X v.2 + T.system.c v.1 • (U.system.e + U.system.X U.system.e)) =
    w.2 + (U.system.X w.2 + T.system.c w.1 • (U.system.e + U.system.X U.system.e)) at hw
  rw [hz] at hw
  exact add_right_cancel (by simpa only [add_assoc] using hw)

/-- The actual inverse-bearing equivalence `I+X` on the pair space. -/
def paired_one_add_X_equiv (T U : HGM.Triple) :
    (T.ModelSpace × U.ModelSpace) ≃ₗ[ℝ] (T.ModelSpace × U.ModelSpace) :=
  LinearEquiv.ofInjectiveEndo
    ((LinearMap.id : (T.ModelSpace × U.ModelSpace) →ₗ[ℝ] (T.ModelSpace × U.ModelSpace)) + (Coupled.coupled T.system U.system).X.toLinearMap)
    (T.paired_one_add_X_injective U)

/-- The series-connection input `(I+X)e` has exactly the same reachable
subspace as the distinguished pair `e`, including in cancellation cases. -/
theorem paired_normalized_input_reachable (T U : HGM.Triple) :
    Observation.reachable (Coupled.coupled T.system U.system).X
      ((Coupled.coupled T.system U.system).e +
        (Coupled.coupled T.system U.system).X (Coupled.coupled T.system U.system).e) =
      (Coupled.coupled T.system U.system).reachable :=
  TransferMinimality.reachable_add_input _ _ (T.paired_one_add_X_injective U)

end HGM.Triple
