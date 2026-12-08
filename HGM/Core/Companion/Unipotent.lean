import HGM.Core.LinearAlgebra.CyclicBasis
import HGM.Core.Companion.LeveltCompanion
import HGM.Core.Model.RepeatedRoots

/-!
# The actual single unipotent block in the background examples

A cyclic operator with characteristic polynomial `(x-1)^d` has a basis
consisting of the consecutive powers of `T-I` on a cyclic vector.  Thus the
single-block assertion includes an actual full Jordan chain, not merely an
eigenspace dimension calculation.
-/

noncomputable section
namespace HGM.Extras.Examples

open Polynomial Module

section Generic
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem cyclic_sub_one (T : Module.End K V) (v : V) (h : Companion.Cyclic T v) :
    Companion.Cyclic (T - 1) v := by
  apply Companion.eq_top_of_cyclic h
  · intro w hw
    have hn := Companion.cyclicSpan_invariant (T - 1) v w hw
    have hsum := (Companion.cyclicSpan (T - 1) v).add_mem hn hw
    simpa only [LinearMap.sub_apply, Module.End.one_apply, sub_add_cancel] using hsum
  · exact Companion.self_mem_cyclicSpan (T - 1) v

omit [FiniteDimensional K V] in
theorem cyclic_neg (T : Module.End K V) (v : V) (h : Companion.Cyclic T v) :
    Companion.Cyclic (-T) v := by
  apply Companion.eq_top_of_cyclic h
  · intro w hw
    have hn := Companion.cyclicSpan_invariant (-T) v w hw
    simpa only [LinearMap.neg_apply, neg_neg] using
      (Companion.cyclicSpan (-T) v).neg_mem hn
  · exact Companion.self_mem_cyclicSpan (-T) v

/-- The full shifted-power basis of a cyclic operator. -/
def unipotentChainBasis (T : Module.End K V) (v : V) (h : Companion.Cyclic T v)
    (d : ℕ) (hd : Module.finrank K V = d) : Basis (Fin d) K V :=
  (Companion.cyclicBasis (T - 1) v (cyclic_sub_one T v h)).reindex (finCongr hd)

@[simp] theorem unipotentChainBasis_apply (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (d : ℕ) (hd : Module.finrank K V = d) (i : Fin d) :
    unipotentChainBasis T v h d hd i = ((T - 1) ^ (i : ℕ)) v := by
  simp [unipotentChainBasis, Companion.cyclicBasis_apply]

theorem unipotent_nilpotent_of_charpoly (T : Module.End K V) (d : ℕ)
    (hp : T.charpoly = (X - C 1) ^ d) : (T - 1) ^ d = 0 := by
  have h := T.aeval_self_charpoly
  rw [hp, map_pow, map_sub, aeval_X, aeval_C] at h
  simpa using h

/-- In this basis the operator is exactly one Jordan block at `1`. -/
theorem unipotentChainBasis_shift (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (d : ℕ) (hd : Module.finrank K V = d)
    (hn : (T - 1) ^ d = 0) (i : Fin d) :
    T (unipotentChainBasis T v h d hd i) =
      unipotentChainBasis T v h d hd i +
        if hi : i.val + 1 < d then
          unipotentChainBasis T v h d hd ⟨i.val + 1, hi⟩ else 0 := by
  have hs : (T - 1) (unipotentChainBasis T v h d hd i) =
      if hi : i.val + 1 < d then
        unipotentChainBasis T v h d hd ⟨i.val + 1, hi⟩ else 0 := by
    rw [unipotentChainBasis_apply, ← Module.End.mul_apply, ← pow_succ']
    split_ifs with hi
    · rw [unipotentChainBasis_apply]
    · have he : i.val + 1 = d := by omega
      rw [he, hn, LinearMap.zero_apply]
  simpa only [LinearMap.sub_apply, Module.End.one_apply] using
    (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)

theorem exists_single_unipotent_block (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (d : ℕ) (hp : T.charpoly = (X - C 1) ^ d) :
    (T - 1) ^ d = 0 ∧ ∃ b : Basis (Fin d) K V,
      (∀ i, b i = ((T - 1) ^ (i : ℕ)) v) ∧
      ∀ i, T (b i) = b i + if hi : i.val + 1 < d then b ⟨i.val + 1, hi⟩ else 0 := by
  have hd : Module.finrank K V = d := by
    rw [← T.charpoly_natDegree, hp, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hn := unipotent_nilpotent_of_charpoly T d hp
  exact ⟨hn, unipotentChainBasis T v h d hd,
    unipotentChainBasis_apply T v h d hd, unipotentChainBasis_shift T v h d hd hn⟩

private theorem companion_cyclic {n : ℕ} (a : LeveltTheorem.Coordinates K n) :
    Companion.Cyclic (LeveltTheorem.companion a) (LeveltTheorem.epsilon 0) := by
  apply top_unique
  rw [← (Pi.basisFun K (Fin (n + 1))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := Companion.mem_cyclicSpan (LeveltTheorem.companion a)
    (LeveltTheorem.epsilon 0) (i : ℕ)
  rw [LeveltTheorem.companion_pow_epsilon_zero a _ i.isLt] at h
  convert h using 1
  ext j
  simp [LeveltTheorem.epsilon, Pi.basisFun_apply, Pi.single_apply]

/-- The literal companion of `(x-1)^(n+1)` is maximally unipotent in every
positive dimension. -/
theorem companion_single_unipotent_block (n : ℕ) :
    let T := LeveltTheorem.companion
      (LeveltTheorem.coefficients ((X - C (1 : K)) ^ (n + 1)) n)
    (T - 1) ^ (n + 1) = 0 ∧
      ∃ b : Basis (Fin (n + 1)) K (LeveltTheorem.Coordinates K n),
        (∀ i, b i = ((T - 1) ^ (i : ℕ)) (LeveltTheorem.epsilon 0)) ∧
        ∀ i, T (b i) = b i +
          if hi : i.val + 1 < n + 1 then b ⟨i.val + 1, hi⟩ else 0 := by
  dsimp only
  apply exists_single_unipotent_block _ _ (companion_cyclic _) (n + 1)
  apply LeveltTheorem.companion_charpoly _ ((monic_X_sub_C 1).pow _)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

end Generic

/-- The actual canonical `A` has the same full unipotent chain whenever the
numerator is `(x-1)^d`. -/
theorem canonical_A_single_unipotent_block (T : HGM.Triple)
    (hf : T.f = (X - C 1) ^ T.d) :
    (T.system.A.toLinearMap - 1) ^ T.d = 0 ∧
      ∃ b : Basis (Fin T.d) ℝ T.ModelSpace,
        (∀ i, b i = ((T.system.A.toLinearMap - 1) ^ (i : ℕ)) T.e) ∧
        ∀ i, T.system.A (b i) = b i +
          if hi : i.val + 1 < T.d then b ⟨i.val + 1, hi⟩ else 0 :=
  exists_single_unipotent_block T.system.A.toLinearMap T.e T.model_cyclic_A_B.1 T.d
    (T.model_A_charpoly.trans hf)

end HGM.Extras.Examples
