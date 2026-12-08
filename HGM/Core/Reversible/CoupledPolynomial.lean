import HGM.Core.Model.Companion
import HGM.Core.Reversible.CoupledResponse
import Mathlib.Algebra.BigOperators.Pi

/-! # Polynomial evaluation in the ordered connection

This proves the reachable-generator identity `eq:reachable-generator` using
the actual canonical systems. The lower block is obtained by regrouping the
finite triangular expansion of a polynomial in the coupled shift.
-/

noncomputable section

open Polynomial Finset

namespace HGM.Coupled

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂]

lemma end_pow_apply (E : V₁ ≃ₗ[ℝ] V₁) (n : ℕ) (v : V₁) :
    (E.toLinearMap ^ n) v = (E ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', LinearEquiv.mul_apply, ih]
    rfl

/-- Regroup a finite triangular sum by its second coordinate. -/
lemma sum_range_antidiagonal {A : Type*} [AddCommMonoid A]
    (d : ℕ) (F : ℕ → ℕ → A) :
    (∑ k ∈ range d, ∑ p ∈ antidiagonal k, F p.1 p.2) =
      ∑ n ∈ range d, ∑ i ∈ range (d - n), F i n := by
  calc
    _ = ∑ k ∈ range d, ∑ i ∈ range (k + 1), F (k - i) i := by
      apply sum_congr rfl
      intro k hk
      calc
        _ = ∑ q ∈ antidiagonal k, F q.2 q.1 := by
          simpa using (Finset.Nat.sum_antidiagonal_swap (n := k)
            (f := fun q => F q.2 q.1))
        _ = _ := Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ k
    _ = _ := sum_range_diag_flip d (fun n i => F i n)

/-- The first block of a polynomial in the coupled shift is the polynomial
in the first shift. -/
theorem coupled_aeval_fst (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (p : ℝ[X]) (z : V₁) (w : V₂) :
    ((aeval (coupled S T).X.toLinearMap p) (z,w)).1 =
      (aeval S.X.toLinearMap p) z := by
  have hp (n : ℕ) : (((coupled S T).X ^ n) (z,w)).1 = (S.X ^ n) z := by
    cases n with
    | zero => rfl
    | succ n => simpa using congrArg Prod.fst (coupled_pow_succ S T z w n)
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply,
    end_pow_apply, Prod.fst_sum, Prod.smul_fst, hp]

/-- A state in the second block evolves entirely under the second shift. -/
theorem coupled_aeval_zero (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (p : ℝ[X]) (w : V₂) :
    (aeval (coupled S T).X.toLinearMap p) (0,w) =
      (0, (aeval T.X.toLinearMap p) w) := by
  have hp (n : ℕ) : ((coupled S T).X ^ n) (0,w) = (0,(T.X ^ n) w) := by
    cases n with
    | zero => rfl
    | succ n => simpa using coupled_pow_succ S T 0 w n
  apply Prod.ext
  · rw [coupled_aeval_fst, map_zero]
  · simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply,
      end_pow_apply, Prod.snd_sum, Prod.smul_snd, hp]

/-- The coefficient of the lower-block divided response. -/
def blockCoefficient (d : ℕ) (p : ℝ[X]) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (d - n), p.coeff (n + i + 1) * a i

/-- The complete finite polynomial expansion of the driven block. -/
theorem coupled_aeval_snd (S : RankOneSystem V₁) (T : RankOneSystem V₂)
    (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (z : V₁) :
    ((aeval (coupled S T).X.toLinearMap p) (z,0)).2 =
      ∑ n ∈ range d,
        blockCoefficient d p (fun i => S.c ((S.X ^ i) z)) n •
          ((T.X ^ n) (T.e + T.X T.e)) := by
  rw [aeval_eq_sum_range' (by omega : p.natDegree < d + 1)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, end_pow_apply,
    Prod.snd_sum, Prod.smul_snd]
  rw [sum_range_succ']
  simp only [pow_zero, LinearEquiv.coe_one, id_eq, smul_zero, add_zero,
    coupled_pow_succ, map_zero, zero_add, smul_sum, smul_smul]
  have hs : (∑ k ∈ range d, ∑ q ∈ antidiagonal k,
      (p.coeff (k + 1) * S.c ((S.X ^ q.1) z)) •
        ((T.X ^ q.2) (T.e + T.X T.e))) =
      ∑ k ∈ range d, ∑ q ∈ antidiagonal k,
        (p.coeff (q.2 + q.1 + 1) * S.c ((S.X ^ q.1) z)) •
          ((T.X ^ q.2) (T.e + T.X T.e)) := by
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro q hq
    have h := mem_antidiagonal.mp hq
    rw [show q.2 + q.1 + 1 = k + 1 by omega]
  rw [hs, sum_range_antidiagonal d (fun i n =>
    (p.coeff (n + i + 1) * S.c ((S.X ^ i) z)) •
      ((T.X ^ n) (T.e + T.X T.e)))]
  simp only [blockCoefficient, sum_smul]

end HGM.Coupled

namespace HGM.Triple

/-- The monic characteristic polynomial of the unsigned shift, in the
normalization used in the reachable-generator calculation. -/
def shiftPolynomial (T : Triple) : ℝ[X] := C T.nu * T.delta

@[simp] theorem shiftPolynomial_natDegree (T : Triple) :
    T.shiftPolynomial.natDegree = T.d := by
  rw [shiftPolynomial, natDegree_C_mul (by nlinarith [T.nu_sq]), T.delta_natDegree]

theorem shiftPolynomial_aeval (T : Triple) :
    aeval T.system.X.toLinearMap T.shiftPolynomial = 0 := by
  have hB : -T.system.X.toLinearMap = T.system.B.toLinearMap := by
    ext v
    rfl
  rw [shiftPolynomial, delta, aeval_mul, aeval_comp]
  simp only [map_neg, aeval_X, hB, T.model_B_aeval_g, mul_zero]

theorem shiftPolynomial_monic (T : Triple) : T.shiftPolynomial.Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [← coeff_natDegree, T.delta_natDegree, T.delta_coeff_top]
  simpa only [pow_two] using T.nu_sq

/-- The polynomial used in the generator identity is the actual
characteristic polynomial of the first shift. -/
theorem model_X_charpoly (T : Triple) :
    T.system.X.toLinearMap.charpoly = T.shiftPolynomial := by
  apply Companion.charpoly_eq_of_observations T.dimension_pos T.model_finrank
    T.system.X.toLinearMap T.system.c ?_ T.shiftPolynomial T.shiftPolynomial_monic
    T.shiftPolynomial_natDegree T.shiftPolynomial_aeval
  intro v
  refine ⟨T.modelInitialEquiv.symm v, ?_⟩
  funext i
  change T.system.c ((T.system.X.toLinearMap ^ (i : ℕ))
    (T.modelInitialEquiv.symm v)) = v i
  rw [Coupled.end_pow_apply, T.system_c_pow]
  have h := congrFun (T.modelInitialEquiv.apply_symm_apply v) i
  simpa only [modelInitialEquiv, Sequence.initialEquiv_apply] using h

/-- The finite divided-response coefficients are exactly the coefficients
of the distinguished response numerator. Reciprocity is what makes the
polynomial in the forward shift equal to this numerator. -/
theorem shiftPolynomial_blockCoefficient (T : Triple) (n : ℕ) (hn : n < T.d) :
    Coupled.blockCoefficient T.d T.shiftPolynomial
      (fun i => T.system.c ((T.system.X ^ i) T.system.e)) n =
        T.responseNumerator.coeff n := by
  have hr : T.responseNumerator.coeff (T.d - 1 - n) =
      T.responseNumerator.coeff n := by
    have h := congrArg (fun p : ℝ[X] => p.coeff n) T.responseNumerator_reverse
    dsimp only at h
    rw [coeff_reverse, T.responseNumerator_natDegree, revAt_le (by omega)] at h
    exact h
  rw [← hr]
  have hnum := Sequence.numerator_coeff T.d T.delta.coeff T.e
    (T.d - 1 - n) (by omega)
  rw [T.numerator_e] at hnum
  change T.responseNumerator.coeff (T.d - 1 - n) = _ at hnum
  rw [hnum]
  unfold Coupled.blockCoefficient Sequence.convolution
  rw [show T.d - 1 - n + 1 = T.d - n by omega]
  apply sum_congr rfl
  intro i hi
  have hin : n + i + 1 ≤ T.d := by have := mem_range.mp hi; omega
  have hδ := T.delta_coeff_reciprocity hin
  rw [show T.d - (n + i + 1) = T.d - 1 - n - i by omega] at hδ
  rw [shiftPolynomial, coeff_C_mul, ← hδ, T.system_e]
  dsimp only
  rw [T.system_c_pow]

/-- Equation `eq:reachable-generator`: applying the first characteristic
polynomial to the distinguished paired vector produces precisely the
second-factor vector generated by `ν₁ f₁(-X₂)`. -/
theorem coupled_reachable_generator (T U : Triple) :
    (aeval (Coupled.coupled T.system U.system).X.toLinearMap T.shiftPolynomial)
        (Coupled.coupled T.system U.system).e =
      (0, (aeval U.system.X.toLinearMap (C T.nu * T.f.comp (-X))) U.system.e) := by
  rw [Coupled.coupled_e]
  apply Prod.ext
  · rw [Coupled.coupled_aeval_fst, T.shiftPolynomial_aeval, LinearMap.zero_apply]
  · rw [Coupled.coupled_aeval_snd _ _ _ T.d (by rw [T.shiftPolynomial_natDegree])]
    have hs : (∑ n ∈ range T.d,
        Coupled.blockCoefficient T.d T.shiftPolynomial
          (fun i => T.system.c ((T.system.X ^ i) T.system.e)) n •
            ((U.system.X ^ n) (U.system.e + U.system.X U.system.e))) =
        ∑ n ∈ range T.d, T.responseNumerator.coeff n •
          ((U.system.X ^ n) (U.system.e + U.system.X U.system.e)) := by
      apply sum_congr rfl
      intro n hn
      rw [T.shiftPolynomial_blockCoefficient n (mem_range.mp hn)]
    rw [hs, ← T.responseNumerator_mul, mul_comm (1 + X) T.responseNumerator,
      aeval_mul, Module.End.mul_apply]
    have he : (aeval U.system.X.toLinearMap (1 + (X : ℝ[X]))) U.system.e =
        U.system.e + U.system.X U.system.e := by simp
    have hdeg : T.responseNumerator.natDegree < T.d := by
      rw [T.responseNumerator_natDegree]
      exact Nat.sub_lt T.dimension_pos (by omega)
    rw [he, aeval_eq_sum_range' hdeg]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Coupled.end_pow_apply]

/-- The same reachable-generator identity with the first shift's actual
characteristic polynomial on the left. -/
theorem coupled_reachable_generator_charpoly (T U : Triple) :
    (aeval (Coupled.coupled T.system U.system).X.toLinearMap
        T.system.X.toLinearMap.charpoly) (Coupled.coupled T.system U.system).e =
      (0, (aeval U.system.X.toLinearMap (C T.nu * T.f.comp (-X))) U.system.e) := by
  rw [T.model_X_charpoly]
  exact T.coupled_reachable_generator U

end HGM.Triple
