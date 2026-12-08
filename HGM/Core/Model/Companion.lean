import HGM.Core.Model.Response
import HGM.Core.Companion.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Trace

/-! # Characteristic polynomials of the actual sequence model

The operators here are the canonical operators supplied by the triple,
not abstract operators with their characteristic polynomials assumed.
-/

noncomputable section
open Polynomial Finset

namespace HGM.Triple

@[simp] theorem model_B_apply (T : Triple) (a : T.ModelSpace) (n : ℤ) :
    T.system.B a n = -a (n + 1) := rfl

/-- Powers of the actual operator `B=-X` are signed translations. -/
theorem model_B_pow_apply (T : Triple) (k : ℕ) (a : T.ModelSpace) (n : ℤ) :
    (T.system.B.toLinearMap ^ k) a n = (-1 : ℝ) ^ k * a (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change -((T.system.B.toLinearMap ^ k) a (n + 1)) = _
    rw [ih]
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    have he : n + 1 + (k : ℤ) = n + (k + 1) := by omega
    rw [he]
    ring

/-- The spectral polynomial `g` annihilates the actual signed shift. -/
theorem model_B_aeval_g (T : Triple) : aeval T.system.B.toLinearMap T.g = 0 := by
  ext a n
  rw [aeval_eq_sum_range, T.g_natDegree]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    model_B_pow_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  have hc (i : ℕ) (hi : i ∈ range (T.d + 1)) :
      T.g.coeff i * (-1 : ℝ) ^ i = T.nu * T.delta.coeff (T.d - i) := by
    have hi' : i ≤ T.d := by have := mem_range.mp hi; omega
    rw [T.delta_coeff_reciprocity hi', delta, coeff_comp_neg_X_real]
    have hn : T.nu * T.nu = 1 := by nlinarith [T.nu_sq]
    rw [← mul_assoc, hn, one_mul]
  simp_rw [← mul_assoc]
  rw [Finset.sum_congr rfl (fun i hi => by rw [hc i hi])]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  have hr : (∑ i ∈ range (T.d + 1), T.delta.coeff (T.d - i) * a (n + i)) = 0 := by
    rw [sum_range_succ, Nat.sub_self, T.delta_coeff_zero, one_mul]
    rw [(Sequence.mem_space_iff_forward T.delta_coeff_zero a).mp a.property n]
    simp only [neg_mul, sum_neg_distrib, add_neg_cancel]
  rw [hr, mul_zero]

/-- Arbitrary first `d` signed observations are attainable by a recurrence sequence. -/
theorem model_B_observations_surjective (T : Triple) :
    Function.Surjective (fun a : T.ModelSpace => fun i : Fin T.d =>
      Sequence.c ((T.system.B.toLinearMap ^ (i : ℕ)) a)) := by
  intro v
  let w : Fin T.d → ℝ := fun i => (-1 : ℝ) ^ (i : ℕ) * v i
  let a := T.modelInitialEquiv.symm w
  refine ⟨a, ?_⟩
  funext i
  change (T.system.B.toLinearMap ^ (i : ℕ)) a 0 = v i
  rw [model_B_pow_apply]
  have hai : a (i : ℤ) = w i := by
    have hh := congrFun (T.modelInitialEquiv.apply_symm_apply w) i
    simpa only [modelInitialEquiv, Sequence.initialEquiv_apply] using hh
  simp only [zero_add, hai, w]
  rw [← mul_assoc, ← pow_add]
  have he : (-1 : ℝ) ^ ((i : ℕ) + i) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [he, one_mul]

/-- Proposition `prop:pair`(a), the characteristic polynomial of `B`. -/
theorem model_B_charpoly (T : Triple) : T.system.B.toLinearMap.charpoly = T.g := by
  exact Companion.charpoly_eq_of_observations T.dimension_pos T.model_finrank
    T.system.B.toLinearMap Sequence.c T.model_B_observations_surjective T.g
    T.g_monic T.g_natDegree T.model_B_aeval_g


/-- The finite initial values furnish a basis of the actual recurrence space. -/
def modelBasis (T : Triple) : Module.Basis (Fin T.d) ℝ T.ModelSpace :=
  Module.Basis.ofEquivFun T.modelInitialEquiv

/-- The actual sequence operators have precisely the rank-one relation used
in `lem:model-SM`. -/
theorem model_A_as_rank_one (T : Triple) :
    T.system.A.toLinearMap = T.system.B.toLinearMap +
      (T.system.φ.smulRight T.e).comp T.system.B.toLinearMap := by
  ext a
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, RankOneSystem.A_apply, RankOneSystem.B_apply,
    RankOneSystem.U_apply, map_neg, neg_add, T.system_e]

/-- The observed positive orbit of `-B=X` is the original bilateral sequence. -/
theorem model_neg_B_pow_apply (T : Triple) (k : ℕ) (a : T.ModelSpace) (n : ℤ) :
    ((-T.system.B.toLinearMap) ^ k) a n = a (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change -(-(((-T.system.B.toLinearMap) ^ k) a (n + 1))) = _
    rw [neg_neg, ih]
    apply congrArg (fun j : ℤ => a j)
    push_cast
    omega

/-- The full rank-one determinant identity applied to the canonical sequence
system, with its response derived from the spectral numerator. -/
theorem model_A_determinant_series (T : Triple) :
    ((T.system.A.toLinearMap.charpoly.reverse.comp (-X) : ℝ[X]) : PowerSeries ℝ) =
      ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
  have hc : T.system.c.comp (T.system.B.toLinearMap +
      (T.system.φ.smulRight T.e).comp T.system.B.toLinearMap) = T.system.c := by
    rw [← T.model_A_as_rank_one]
    ext a
    exact T.system.c_A a
  have hs := Companion.model_SM_endomorphism T.modelBasis T.system.B.toLinearMap T.e
    T.system.c T.system.φ T.model_c_e hc
  rw [← T.model_A_as_rank_one, Companion.det_series_eq_reverse_charpoly,
    Companion.det_series_eq_reverse_charpoly, T.model_B_charpoly, T.g_reverse] at hs
  have hresp : PowerSeries.mk (fun k => T.system.c (((-T.system.B.toLinearMap) ^ k) T.e)) =
      T.responseSeries := by
    rw [← T.positivePart_e]
    ext k
    simp only [PowerSeries.coeff_mk, Sequence.positivePart_coeff, T.system_c,
      Sequence.c, LinearMap.coe_mk, AddHom.coe_mk, model_neg_B_pow_apply, zero_add]
  rw [hresp] at hs
  calc
    _ = (1 + PowerSeries.X) * (T.delta : PowerSeries ℝ) * T.responseSeries := hs
    _ = (1 + PowerSeries.X) * (T.responseNumerator : PowerSeries ℝ) := by
      rw [mul_assoc, T.delta_mul_responseSeries]
    _ = _ := by
      have hh := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) T.responseNumerator_mul
      simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
        Polynomial.coe_X] using hh

/-- Proposition `prop:pair`(a), the characteristic polynomial of `A`. -/
theorem model_A_charpoly (T : Triple) : T.system.A.toLinearMap.charpoly = T.f := by
  have hp := (Polynomial.coe_injective ℝ) T.model_A_determinant_series
  have hr : T.system.A.toLinearMap.charpoly.reverse = T.f.reverse := by
    rw [T.f_reverse]
    have hh := congrArg (fun p : ℝ[X] => p.comp (-X)) hp
    simpa only [mul_comp, C_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X] using hh
  have hd : T.system.A.toLinearMap.charpoly.natDegree = T.d :=
    T.system.A.toLinearMap.charpoly_natDegree.trans T.model_finrank
  unfold Polynomial.reverse at hr
  rw [hd, T.f_natDegree] at hr
  have hh := congrArg (fun p : ℝ[X] => p.reflect T.d) hr
  simpa only [Polynomial.reflect_reflect] using hh

/-- Coprimality for the actual operators, with no spectral hypotheses added. -/
theorem model_charpoly_coprime (T : Triple) :
    IsCoprime T.system.A.toLinearMap.charpoly T.system.B.toLinearMap.charpoly := by
  rw [T.model_A_charpoly, T.model_B_charpoly]
  exact T.f_g_coprime

/-- The rank-one difference formula for the actual pair. -/
theorem model_A_sub_B (T : Triple) (a : T.ModelSpace) :
    T.system.A a - T.system.B a = T.system.φ (T.system.B a) • T.e := by
  have hh := congrArg (fun F : T.ModelSpace →ₗ[ℝ] T.ModelSpace => F a) T.model_A_as_rank_one
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    LinearEquiv.coe_coe, add_sub_cancel_left] using congrArg (fun v => v - T.system.B a) hh

/-- Proposition `prop:pair`(b), cyclicity of the distinguished vector for `A,B`. -/
theorem model_cyclic_A_B (T : Triple) :
    Companion.Cyclic T.system.A.toLinearMap T.e ∧ Companion.Cyclic T.system.B.toLinearMap T.e := by
  obtain ⟨ha, hb, _⟩ := Companion.cyclic_and_irreducible_of_coprime_charpoly
    T.system.A.toLinearMap T.system.B.toLinearMap T.e
    (T.system.φ.comp T.system.B.toLinearMap) T.model_A_sub_B T.model_charpoly_coprime
  exact ⟨ha, hb⟩

/-- The real invariant-subspace assertion of Proposition `prop:pair`(b). -/
theorem model_irreducible_real (T : Triple) (W : Submodule ℝ T.ModelSpace)
    (hA : ∀ a ∈ W, T.system.A a ∈ W) (hB : ∀ a ∈ W, T.system.B a ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  exact (Companion.cyclic_and_irreducible_of_coprime_charpoly
    T.system.A.toLinearMap T.system.B.toLinearMap T.e
    (T.system.φ.comp T.system.B.toLinearMap) T.model_A_sub_B T.model_charpoly_coprime).2.2 W hA hB


/-- The exact polynomial determinant identity for `B` in `prop:pair`(a). -/
theorem model_B_determinant (T : Triple) :
    (1 + (X : ℝ[X]) • (LinearMap.toMatrix T.modelBasis T.modelBasis
      T.system.B.toLinearMap).map C).det = T.g.comp (-X) := by
  rw [Companion.det_one_add_X_eq_reverse_charpoly_neg,
    LinearMap.charpoly_toMatrix, T.model_B_charpoly, T.g_reverse]

/-- The exact polynomial determinant identity for `A` in `prop:pair`(a). -/
theorem model_A_determinant (T : Triple) :
    (1 + (X : ℝ[X]) • (LinearMap.toMatrix T.modelBasis T.modelBasis
      T.system.A.toLinearMap).map C).det = C T.nu * T.f.comp (-X) := by
  rw [Companion.det_one_add_X_eq_reverse_charpoly_neg,
    LinearMap.charpoly_toMatrix, T.model_A_charpoly, T.f_reverse, mul_comp, C_comp]

/-- The trace difference in `prop:pair`(a) agrees with the manuscript's `δ`. -/
theorem model_trace_difference (T : Triple) :
    LinearMap.trace ℝ T.ModelSpace T.system.A.toLinearMap -
      LinearMap.trace ℝ T.ModelSpace T.system.B.toLinearMap = T.traceDifference := by
  haveI : Nonempty (Fin T.d) := Fin.pos_iff_nonempty.mp T.dimension_pos
  rw [LinearMap.trace_eq_matrix_trace ℝ T.modelBasis,
    LinearMap.trace_eq_matrix_trace ℝ T.modelBasis,
    Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix,
    T.model_A_charpoly, T.model_B_charpoly, Fintype.card_fin]
  unfold traceDifference
  ring

open scoped TensorProduct

/-- The scalar extension appearing literally in `prop:pair`(b). -/
abbrev ComplexModelSpace (T : Triple) := ℂ ⊗[ℝ] T.ModelSpace

/-- The rank-one difference retains its exact form upon complexification. -/
theorem model_complex_rank_one (T : Triple) (v : T.ComplexModelSpace) :
    (T.system.A.toLinearMap.baseChange ℂ) v - (T.system.B.toLinearMap.baseChange ℂ) v =
      (Module.Dual.baseChange ℂ (T.system.φ.comp T.system.B.toLinearMap) v) • ((1 : ℂ) ⊗ₜ[ℝ] T.e) := by
  have hr : T.system.A.toLinearMap - T.system.B.toLinearMap =
      (T.system.φ.comp T.system.B.toLinearMap).smulRight T.e := by
    apply LinearMap.ext
    intro a
    exact T.model_A_sub_B a
  have hb : T.system.A.toLinearMap.baseChange ℂ - T.system.B.toLinearMap.baseChange ℂ =
      (Module.Dual.baseChange ℂ (T.system.φ.comp T.system.B.toLinearMap)).smulRight ((1 : ℂ) ⊗ₜ[ℝ] T.e) := by
    rw [← LinearMap.baseChange_sub, hr]
    ext a
    simp [Algebra.smul_def]
    rw [← Complex.ofReal_add]
    simpa only [TensorProduct.smul_tmul'] using
      (algebraMap_smul ℂ (Sequence.c a + Sequence.c (T.modelX a))
        ((1 : ℂ) ⊗ₜ[ℝ] T.e)).symm
  exact congrArg (fun f : T.ComplexModelSpace →ₗ[ℂ] T.ComplexModelSpace => f v) hb

/-- The full complex irreducibility assertion for the pair in `prop:pair`(b).
The space is the tensor-product complexification used in the manuscript. -/
theorem model_irreducible_complex (T : Triple) (W : Submodule ℂ T.ComplexModelSpace)
    (hA : ∀ v ∈ W, (T.system.A.toLinearMap.baseChange ℂ) v ∈ W)
    (hB : ∀ v ∈ W, (T.system.B.toLinearMap.baseChange ℂ) v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  apply Companion.invariant_eq_bot_or_top_of_rank_one
    (T.system.A.toLinearMap.baseChange ℂ) (T.system.B.toLinearMap.baseChange ℂ)
    ((1 : ℂ) ⊗ₜ[ℝ] T.e) (Module.Dual.baseChange ℂ (T.system.φ.comp T.system.B.toLinearMap))
    T.model_complex_rank_one ?_
    (T.system.A.toLinearMap.baseChange ℂ).aeval_self_charpoly
    (T.system.B.toLinearMap.baseChange ℂ).aeval_self_charpoly W hA hB
  simpa only [LinearMap.charpoly_baseChange] using
    T.model_charpoly_coprime.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))


/-- The distinguished sequence is cyclic for the unsigned shift as stated
in Proposition `prop:pair`(b). -/
theorem model_cyclic_X (T : Triple) : Companion.Cyclic T.system.X.toLinearMap T.e := by
  apply Companion.eq_top_of_cyclic (T.model_cyclic_A_B).2
  · intro a ha
    change -T.system.X a ∈ Companion.cyclicSpan T.system.X.toLinearMap T.e
    exact (Companion.cyclicSpan T.system.X.toLinearMap T.e).neg_mem
      (Companion.cyclicSpan_invariant T.system.X.toLinearMap T.e a ha)
  · exact Companion.self_mem_cyclicSpan T.system.X.toLinearMap T.e

/-- The formulation of complex irreducibility using the original generators
`X,U`, on the exact complexification in Proposition `prop:pair`(b). -/
theorem model_irreducible_complex_X_U (T : Triple) (W : Submodule ℂ T.ComplexModelSpace)
    (hX : ∀ v ∈ W, (T.system.X.toLinearMap.baseChange ℂ) v ∈ W)
    (hU : ∀ v ∈ W, (T.system.U.toLinearMap.baseChange ℂ) v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hb : T.system.B.toLinearMap.baseChange ℂ = -T.system.X.toLinearMap.baseChange ℂ := by
    ext a
    simp [RankOneSystem.B_apply, TensorProduct.tmul_neg]
  have ha : T.system.A.toLinearMap.baseChange ℂ =
      -(T.system.U.toLinearMap.baseChange ℂ).comp (T.system.X.toLinearMap.baseChange ℂ) := by
    ext a
    change ((1 : ℂ) ⊗ₜ[ℝ] T.system.A a) =
      -((1 : ℂ) ⊗ₜ[ℝ] T.system.U (T.system.X a))
    rw [RankOneSystem.A_apply, TensorProduct.tmul_neg]
  apply T.model_irreducible_complex W
  · intro v hv
    rw [ha, LinearMap.neg_apply, LinearMap.comp_apply]
    exact W.neg_mem (hU _ (hX v hv))
  · intro v hv
    rw [hb, LinearMap.neg_apply]
    exact W.neg_mem (hX v hv)


/-- The equality `δ=tr A−tr B` with the actual system's derived `δ`. -/
theorem model_delta_eq_trace (T : Triple) :
    T.system.delta = LinearMap.trace ℝ T.ModelSpace T.system.A.toLinearMap -
      LinearMap.trace ℝ T.ModelSpace T.system.B.toLinearMap := by
  rw [T.system_delta, T.model_trace_difference]

end HGM.Triple
