import HGM.Monoid.Systems.MorphismsSubquotient
import HGM.Monoid.Systems.MorphismsTransport
import HGM.Monoid.Systems.MorphismsObservation
import HGM.Monoid.Systems.OperationsObservation

/-! # The actual reachable/invisible quotient system -/

noncomputable section
namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (S : System V)

def reductionKernel : Submodule ℝ S.reachable := S.invisible.comap S.reachable.subtype

omit [FiniteDimensional ℝ V] in
theorem reductionKernel_X : ∀ v ∈ reductionKernel S,
    (reachableSystem S).X v ∈ reductionKernel S := by
  intro v hv
  exact S.X_mem_invisible hv

omit [FiniteDimensional ℝ V] in
theorem reductionKernel_E : ∀ v ∈ reductionKernel S,
    (reachableSystem S).E v ∈ reductionKernel S := by
  intro v hv
  exact S.E_mem_invisible hv

omit [FiniteDimensional ℝ V] in
theorem reductionKernel_c : reductionKernel S ≤ (reachableSystem S).c.ker := by
  intro v hv
  exact S.c_eq_zero_of_invisible hv

/-- This has literally the source's carrier `V_e / (V_e ∩ N)`, with the
intersection represented as a submodule of `V_e`. -/
def reductionQuotient : System (S.reachable ⧸ S.invisible.comap S.reachable.subtype) :=
  quotient (reachableSystem S) (reductionKernel S)
    (reductionKernel_X S) (reductionKernel_E S) (reductionKernel_c S)

def reductionQuotientProjection : Hom (reachableSystem S) (reductionQuotient S) :=
  quotientProjection (reachableSystem S) (reductionKernel S)
    (reductionKernel_X S) (reductionKernel_E S) (reductionKernel_c S)

omit [FiniteDimensional ℝ V] in
theorem observationHom_kernel : (observationHom S).toLinearMap.ker = reductionKernel S :=
  ObservationCones.toReduced_ker S

/-- The first isomorphism theorem respects all primitive Levelt data. -/
def reductionQuotientIso : Iso (reductionQuotient S) S.reduced :=
  (observationHom S).quotientIso (reductionKernel S)
    (reductionKernel_X S) (reductionKernel_E S) (reductionKernel_c S)
    (observationHom_kernel S).symm (by
      intro a
      obtain ⟨v, hv⟩ := a.property
      exact ⟨v, Subtype.ext hv⟩)

@[simp] theorem reductionQuotientIso_mk (v : S.reachable) :
    (reductionQuotientIso S ((reductionKernel S).mkQ v) : ℤ → ℝ) = S.observation v := rfl

theorem reductionQuotient_reduced : Reduced (reductionQuotient S) := by
  exact (reductionQuotientIso S).symm.reduced (reduced_reduced S)

@[simp] theorem reductionQuotient_type : (reductionQuotient S).ν = S.ν := rfl

/-- Quotienting the generated states changes no distinguished coefficient,
including coefficients at negative indices. -/
theorem reductionQuotient_coeff (n : ℤ) :
    (reductionQuotient S).c
      (((reductionQuotient S).X ^ n) (reductionQuotient S).e) =
        S.c ((S.X ^ n) S.e) := by
  change (reductionQuotient S).observation (reductionQuotient S).e n =
    S.observation S.e n
  have h := (reductionQuotientIso S).toHom.map_distinguished_observation
  rw [S.reduced_response] at h
  exact congrFun h n

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {T : System W} {S}

omit [FiniteDimensional ℝ V] in
/-- The induced reduction isomorphism is the map coming from the original
morphism on generated states. -/
theorem Hom.reductionIso_toReduced (f : Hom S T) (v : S.reachable) :
    f.reductionIso (S.toReduced v) =
      T.toReduced ⟨f v, f.map_reachable v.property⟩ := by
  apply Subtype.ext
  exact (f.map_observation v).symm

end HGM.Reversible
