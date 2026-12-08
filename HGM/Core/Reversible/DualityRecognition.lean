import HGM.Core.Reversible.DualityModel
import HGM.Core.Model.Minimal
import HGM.Core.Reversible.Rigidity

/-! # Recognition of the actual dual data

The canonical observation formula and the abstract starred operator identities
are combined with characteristic-polynomial recognition. This provides the
isomorphism asserted in `lem:dual-data` (b).
-/

noncomputable section

namespace HGM.Duality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The rank-one formula for `A`, in the form used by the recognition lemma. -/
theorem rankOne_A_as_update (S : RankOneSystem V) :
    -S.X.toLinearMap + (S.φ.smulRight S.e).comp (-S.X.toLinearMap) =
      S.A.toLinearMap := by
  ext v
  change -S.X v + S.φ (-S.X v) • S.e = -S.U (S.X v)
  rw [S.U_apply, map_neg, neg_smul, neg_add]

/-- A rank-one system with the prescribed characteristic polynomials supplies
exactly the data required by `lem:rigidity`. -/
def recognitionData [FiniteDimensional ℝ V] (T : HGM.Triple) (S : RankOneSystem V)
    (hA : S.A.toLinearMap.charpoly = T.f) (hB : S.B.toLinearMap.charpoly = T.g) :
    Rigidity.Data T V where
  X := S.X
  E := S.E
  e := S.e
  c := S.c
  φ := S.φ
  c_e := S.c_e
  c_A := by
    rw [rankOne_A_as_update]
    ext v
    exact S.c_A v
  E_involutive := S.E_involutive
  reverse := S.reverse
  c_E := by
    intro v
    rw [S.c_E, S.φ_apply, S.h_apply]
    ring
  charpoly_A := by rw [rankOne_A_as_update]; exact hA
  charpoly_B := hB

end HGM.Duality

namespace HGM.Triple

/-- Forward cyclicity of the actual shift, as used in `lem:dual-data` (a). -/
theorem modelX_cyclic (T : HGM.Triple) :
    Submodule.span ℝ (Set.range fun n : ℕ => (T.modelX.toLinearMap ^ n) T.e) = ⊤ := by
  let W := Companion.cyclicSpan T.modelX.toLinearMap T.e
  apply Companion.eq_top_of_cyclic T.model_cyclic_A_B.2
  · intro a ha
    change -(T.modelX a) ∈ W
    exact W.neg_mem (Companion.cyclicSpan_invariant T.modelX.toLinearMap T.e a ha)
  · exact Companion.self_mem_cyclicSpan T.modelX.toLinearMap T.e

/-- Full uniqueness of the normalized invariant observation in
`lem:dual-data` (a), on the actual canonical sequence space. -/
theorem invariant_eq_dualObservation (T : HGM.Triple) (ha : T.Admissible)
    (l : Module.Dual ℝ T.ModelSpace) (hl : ∀ a, l (T.modelX a) = l a) :
    l = (l T.e) • T.dualObservation := by
  apply Duality.invariant_observation_unique T.modelX.toLinearMap T.e T.modelX_cyclic
    T.dualObservation l T.dualObservation_e
  · ext a
    exact T.dualObservation_X ha a
  · ext a
    exact hl a

/-- The characteristic polynomial of the first starred generator is precisely
`f*` of the dual triple. -/
theorem starredSystem_A_charpoly (T : HGM.Triple) (ha : T.Admissible) :
    (T.starredSystem ha).A.toLinearMap.charpoly = (T.dual ha).f := by
  change (Duality.dualSystem T.system T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E).A.toLinearMap.charpoly = _
  rw [Duality.dualSystem_A_charpoly, T.model_finrank, T.model_B_charpoly, T.dual_f]
  rfl

/-- The characteristic polynomial of the second starred generator is precisely
`g*` of the dual triple. -/
theorem starredSystem_B_charpoly (T : HGM.Triple) (ha : T.Admissible) :
    (T.starredSystem ha).B.toLinearMap.charpoly = (T.dual ha).g := by
  change (Duality.dualSystem T.system T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E).B.toLinearMap.charpoly = _
  rw [Duality.dualSystem_B_charpoly, T.model_finrank, T.model_A_charpoly, T.dual_g]
  rfl

/-- The actual starred operators satisfy every hypothesis of `lem:rigidity`
for the dual triple. -/
def starredRecognitionData (T : HGM.Triple) (ha : T.Admissible) :
    Rigidity.Data (T.dual ha) T.ModelSpace :=
  Duality.recognitionData (T.dual ha) (T.starredSystem ha)
    (T.starredSystem_A_charpoly ha) (T.starredSystem_B_charpoly ha)

/-- The canonical isomorphism of `lem:dual-data` (b). -/
def starredEquiv (T : HGM.Triple) (ha : T.Admissible) :
    T.ModelSpace ≃ₗ[ℝ] (T.dual ha).ModelSpace :=
  (T.starredRecognitionData ha).recognize

@[simp] theorem starredEquiv_e (T : HGM.Triple) (ha : T.Admissible) :
    T.starredEquiv ha T.e = (T.dual ha).e :=
  (T.starredRecognitionData ha).recognize_e

theorem starredEquiv_X (T : HGM.Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.starredEquiv ha ((T.starredSystem ha).X a) =
      (T.dual ha).system.X (T.starredEquiv ha a) :=
  (T.starredRecognitionData ha).recognize_X a

theorem starredEquiv_E (T : HGM.Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.starredEquiv ha ((T.starredSystem ha).E a) =
      (T.dual ha).system.E (T.starredEquiv ha a) :=
  (T.starredRecognitionData ha).recognize_E a

theorem starredEquiv_c (T : HGM.Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.dual ha).system.c (T.starredEquiv ha a) = T.dualObservation a :=
  (T.starredRecognitionData ha).recognize_c a

theorem starredEquiv_h (T : HGM.Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.dual ha).system.h (T.starredEquiv ha a) = (T.starredSystem ha).h a :=
  (T.starredRecognitionData ha).recognize_h a

theorem starredEquiv_φ (T : HGM.Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.dual ha).system.φ (T.starredEquiv ha a) = (T.starredSystem ha).φ a :=
  (T.starredRecognitionData ha).recognize_φ a

theorem starredEquiv_U (T : HGM.Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.starredEquiv ha ((T.starredSystem ha).U a) =
      (T.dual ha).system.U (T.starredEquiv ha a) :=
  (T.starredRecognitionData ha).recognize_U a

end HGM.Triple
