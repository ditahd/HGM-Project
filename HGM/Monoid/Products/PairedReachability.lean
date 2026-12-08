import HGM.Core.Reversible.CoupledPolynomial
import HGM.Core.LinearAlgebra.CyclicModule
import HGM.Monoid.Products.ModelCoupled
import HGM.Monoid.Products.ModelCancellationKernel
import Mathlib.Algebra.Module.LinearMap.Prod

/-! # The reachable half of the two cancellations

The projection of the reachable paired space onto the first factor is onto.
Its kernel is the orbit of the exact block generator from
`eq:reachable-generator`, so the cyclic-ideal dimension theorem gives the
unreached codimension.
-/

noncomputable section
open Polynomial

namespace HGM.RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Bilateral reachability is the forward cyclic span in finite dimension. -/
theorem reachable_eq_cyclicSpan (S : RankOneSystem V) :
    S.reachable = Companion.cyclicSpan S.X.toLinearMap S.e := by
  apply le_antisymm
  · exact Observation.reachable_le_of_shift_mem S.X S.e _
      (Companion.self_mem_cyclicSpan _ _) (Companion.cyclicSpan_invariant _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (S.X.toLinearMap ^ n) S.e ∈ S.reachable
    rw [Coupled.end_pow_apply]
    simpa only [zpow_natCast] using Observation.zpow_e_mem_reachable S.X S.e (n : ℤ)

/-- Every reachable state is a polynomial in the shift applied to `e`. -/
theorem mem_reachable_iff_polynomial (S : RankOneSystem V) (v : V) :
    v ∈ S.reachable ↔ ∃ p : ℝ[X], aeval S.X.toLinearMap p S.e = v := by
  rw [reachable_eq_cyclicSpan, ← CyclicModule.range_evalVector]
  rfl

end HGM.RankOneSystem

namespace HGM.Triple

/-- The two ordered cross-cancellation factors are coprime. -/
theorem cross_cancellations_coprime (T U : HGM.Triple) :
    IsCoprime (T.p.gcd U.q).poly (U.p.gcd T.q).poly := by
  exact (T.coprime.of_isCoprime_of_dvd_left (gcd_dvd_left T.p.poly U.q.poly)).of_isCoprime_of_dvd_right
    (gcd_dvd_right U.p.poly T.q.poly)

/-- The first-coordinate map on the reachable paired subspace. -/
def pairedReachableProjection (T U : HGM.Triple) :
    (Coupled.coupled T.system U.system).reachable →ₗ[ℝ] T.ModelSpace :=
  (LinearMap.fst ℝ T.ModelSpace U.ModelSpace).comp
    (Coupled.coupled T.system U.system).reachable.subtype

/-- The first factor is fully reached by projection of the paired orbit. -/
theorem pairedReachableProjection_surjective (T U : HGM.Triple) :
    Function.Surjective (T.pairedReachableProjection U) := by
  intro z
  have hcyc : Companion.Cyclic T.system.X.toLinearMap T.system.e := T.model_cyclic_X
  obtain ⟨p,hp⟩ := LinearMap.range_eq_top.mp
    ((CyclicModule.range_evalVector T.system.X.toLinearMap T.system.e).trans hcyc) z
  let v := aeval (Coupled.coupled T.system U.system).X.toLinearMap p
    (Coupled.coupled T.system U.system).e
  have hv : v ∈ (Coupled.coupled T.system U.system).reachable :=
    ((Coupled.coupled T.system U.system).mem_reachable_iff_polynomial v).mpr ⟨p,rfl⟩
  refine ⟨⟨v,hv⟩, ?_⟩
  change (aeval (Coupled.coupled T.system U.system).X.toLinearMap p (T.system.e,0)).1 = z
  rw [Coupled.coupled_aeval_fst]
  exact hp

/-- The second-coordinate state generated after killing the first coordinate. -/
def pairedReachableGenerator (T U : HGM.Triple) : U.ModelSpace :=
  aeval U.system.X.toLinearMap (C T.nu * T.f.comp (-X)) U.system.e

/-- The zero-first-coordinate part of the reachable paired space is exactly
the orbit span of the block generator. -/
theorem zero_pair_mem_reachable_iff (T U : HGM.Triple) (w : U.ModelSpace) :
    (0,w) ∈ (Coupled.coupled T.system U.system).reachable ↔
      w ∈ Companion.cyclicSpan U.system.X.toLinearMap (T.pairedReachableGenerator U) := by
  constructor
  · intro hv
    obtain ⟨p,hp⟩ := ((Coupled.coupled T.system U.system).mem_reachable_iff_polynomial (0,w)).mp hv
    have hz : aeval T.system.X.toLinearMap p T.system.e = 0 := by
      have h := congrArg Prod.fst hp
      simpa only [Coupled.coupled_e, Coupled.coupled_aeval_fst] using h
    have hd : T.shiftPolynomial ∣ p :=
      (CyclicModule.evalVector_eq_zero_iff_dvd T.system.X.toLinearMap T.system.e
        T.shiftPolynomial p T.shiftPolynomial_aeval T.shiftPolynomial_monic
        (by rw [T.shiftPolynomial_natDegree, T.model_finrank]) T.model_cyclic_X).mp hz
    obtain ⟨q,hq⟩ := hd
    have hp' : aeval (Coupled.coupled T.system U.system).X.toLinearMap p
        (Coupled.coupled T.system U.system).e =
        (0, aeval U.system.X.toLinearMap q (T.pairedReachableGenerator U)) := by
      rw [hq, mul_comm T.shiftPolynomial q, aeval_mul, Module.End.mul_apply,
        T.coupled_reachable_generator U, Coupled.coupled_aeval_zero]
      rfl
    have hw := Companion.aeval_mem_of_invariant
      (Companion.cyclicSpan_invariant U.system.X.toLinearMap (T.pairedReachableGenerator U))
      (Companion.self_mem_cyclicSpan U.system.X.toLinearMap (T.pairedReachableGenerator U)) q
    have he : aeval U.system.X.toLinearMap q (T.pairedReachableGenerator U) = w :=
      congrArg Prod.snd (hp'.symm.trans hp)
    exact he ▸ hw
  · intro hw
    obtain ⟨q,hq⟩ := (CyclicModule.range_evalVector U.system.X.toLinearMap
      (T.pairedReachableGenerator U)).symm ▸ hw
    apply ((Coupled.coupled T.system U.system).mem_reachable_iff_polynomial (0,w)).mpr
    refine ⟨q * T.shiftPolynomial, ?_⟩
    rw [aeval_mul, Module.End.mul_apply, T.coupled_reachable_generator U,
      Coupled.coupled_aeval_zero]
    exact Prod.ext rfl hq

/-- The kernel of first projection is exactly the second-factor orbit space. -/
def pairedProjectionKernelMap (T U : HGM.Triple) :
    (T.pairedReachableProjection U).ker →ₗ[ℝ]
      Companion.cyclicSpan U.system.X.toLinearMap (T.pairedReachableGenerator U) where
  toFun v := ⟨((v : (Coupled.coupled T.system U.system).reachable) :
    T.ModelSpace × U.ModelSpace).2, by
    apply (T.zero_pair_mem_reachable_iff U _).mp
    have he : (((v : (Coupled.coupled T.system U.system).reachable) :
        T.ModelSpace × U.ModelSpace)) =
        (0, ((v : (Coupled.coupled T.system U.system).reachable) :
          T.ModelSpace × U.ModelSpace).2) := Prod.ext v.property rfl
    exact he ▸ (v : (Coupled.coupled T.system U.system).reachable).property⟩
  map_add' v w := by apply Subtype.ext; rfl
  map_smul' r v := by apply Subtype.ext; rfl

/-- Both projections in the kernel identification are inverse linear maps. -/
theorem pairedProjectionKernelMap_bijective (T U : HGM.Triple) :
    Function.Bijective (T.pairedProjectionKernelMap U) := by
  constructor
  · intro v w h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact v.property.trans w.property.symm
    · exact congrArg Subtype.val h
  · intro w
    refine ⟨⟨⟨(0,w), (T.zero_pair_mem_reachable_iff U _).mpr w.property⟩, rfl⟩, ?_⟩
    rfl

/-- The exact kernel equivalence used for the reachable dimension. -/
def pairedProjectionKernelEquiv (T U : HGM.Triple) :
    (T.pairedReachableProjection U).ker ≃ₗ[ℝ]
      Companion.cyclicSpan U.system.X.toLinearMap (T.pairedReachableGenerator U) :=
  LinearEquiv.ofBijective _ (T.pairedProjectionKernelMap_bijective U)

/-- The second-factor orbit generated by the block vector loses exactly the
`r₁₂` degree. -/
theorem pairedReachableGenerator_finrank (T U : HGM.Triple) :
    Module.finrank ℝ (Companion.cyclicSpan U.system.X.toLinearMap
      (T.pairedReachableGenerator U)) = U.d - (T.p.gcd U.q).poly.natDegree := by
  change Module.finrank ℝ (Companion.cyclicSpan U.system.X.toLinearMap
    (aeval U.system.X.toLinearMap (C T.nu * T.f.comp (-X)) U.system.e)) = _
  rw [CyclicModule.finrank_cyclicSpan_aeval U.system.X.toLinearMap U.system.e
    U.shiftPolynomial (C T.nu * T.f.comp (-X)) U.shiftPolynomial_aeval
    U.shiftPolynomial_monic (by rw [U.shiftPolynomial_natDegree, U.model_finrank])
    U.model_cyclic_X, U.shiftPolynomial_natDegree]
  exact congrArg (fun m : ℕ => U.d - m) (T.characteristic_cross_gcd_scaled_natDegree U)

/-- The actual dimension of the reachable paired space. -/
theorem paired_reachable_finrank (T U : HGM.Triple) :
    Module.finrank ℝ (Coupled.coupled T.system U.system).reachable =
      T.d + U.d - (T.p.gcd U.q).poly.natDegree := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := (Coupled.coupled T.system U.system).reachable) (V₂ := T.ModelSpace)
    (T.pairedReachableProjection U)
  rw [LinearMap.range_eq_top.mpr (T.pairedReachableProjection_surjective U),
    finrank_top, T.model_finrank,
    (T.pairedProjectionKernelEquiv U).finrank_eq, T.pairedReachableGenerator_finrank] at h
  have hle : (T.p.gcd U.q).poly.natDegree ≤ U.d := by
    have hd := natDegree_le_of_dvd (gcd_dvd_right T.p.poly U.q.poly) U.q.ne_zero
    exact hd.trans U.q_degree_le
  omega

/-- The dimension of the discarded, unreachable states is `deg r₁₂`, the first
assertion of `eq:cancellation-dimensions`. -/
theorem paired_unreachable_finrank (T U : HGM.Triple) :
    Module.finrank ℝ ((T.ModelSpace × U.ModelSpace) ⧸
      (Coupled.coupled T.system U.system).reachable) = (T.p.gcd U.q).poly.natDegree := by
  have h := (Coupled.coupled T.system U.system).reachable.finrank_quotient_add_finrank
  rw [T.paired_reachable_finrank U, Module.finrank_prod, T.model_finrank, U.model_finrank] at h
  have hle : (T.p.gcd U.q).poly.natDegree ≤ T.d + U.d := by
    have hd : (T.p.gcd U.q).poly.natDegree ≤ T.p.poly.natDegree :=
      natDegree_le_of_dvd (gcd_dvd_left T.p.poly U.q.poly) T.p.ne_zero
    have hp := T.p_degree_lt
    omega
  omega

/-- The two cross degrees account exactly for the reduced product dimension. -/
theorem product_dimension_cross (T U : HGM.Triple) :
    (T.product U).d = T.d + U.d - (T.p.gcd U.q).poly.natDegree -
      (U.p.gcd T.q).poly.natDegree := by
  rw [product_d, cancellation_cross,
    natDegree_mul (T.p.gcd U.q).ne_zero (U.p.gcd T.q).ne_zero]
  omega

/-- The invisible pair states are all reached.  Thus the observation quotient
removes the whole `N`, as stated in `lem:two-cancellations`. -/
theorem paired_invisible_le_reachable (T U : HGM.Triple) :
    (Coupled.coupled T.system U.system).invisible ≤
      (Coupled.coupled T.system U.system).reachable := by
  let R : Submodule ℝ (T.ModelSpace × U.ModelSpace) := (Coupled.coupled T.system U.system).reachable
  let N : Submodule ℝ (T.ModelSpace × U.ModelSpace) := (Coupled.coupled T.system U.system).invisible
  have hker : (T.pairedToProduct U).ker = N.comap R.subtype :=
    Realization.map_ker _ _ _ _ _ _
  have hrank := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := (Coupled.coupled T.system U.system).reachable) (V₂ := (T.product U).ModelSpace)
    (T.pairedToProduct U)
  rw [LinearMap.range_eq_top.mpr (T.pairedToProduct_surjective U), finrank_top,
    (T.product U).model_finrank, T.product_dimension_cross U, hker,
    T.paired_reachable_finrank U] at hrank
  have hdeg : (T.p.gcd U.q).poly.natDegree + (U.p.gcd T.q).poly.natDegree ≤ T.d + U.d := by
    have h := T.cancellation_degree_le_p U
    rw [cancellation_cross, natDegree_mul (T.p.gcd U.q).ne_zero (U.p.gcd T.q).ne_zero] at h
    have hp := T.p_degree_lt
    have hu := U.p_degree_lt
    omega
  change (T.d + U.d - (T.p.gcd U.q).poly.natDegree - (U.p.gcd T.q).poly.natDegree) +
    Module.finrank ℝ (N.comap R.subtype) = T.d + U.d - (T.p.gcd U.q).poly.natDegree at hrank
  have hcomap : Module.finrank ℝ (N.comap R.subtype) = (U.p.gcd T.q).poly.natDegree := by
    omega
  have hinf : Module.finrank ℝ ↥(R ⊓ N) = Module.finrank ℝ N := by
    have he := (Submodule.equivSubtypeMap R (N.comap R.subtype)).finrank_eq
    rw [Submodule.map_comap_subtype] at he
    have hn := T.paired_invisible_finrank U
    change Module.finrank ℝ N = _ at hn
    omega
  have heq : R ⊓ N = N := Submodule.eq_of_le_of_finrank_eq inf_le_right hinf
  change N ≤ R
  rw [← heq]
  exact inf_le_left

end HGM.Triple
