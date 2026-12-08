import HGM.Core.LinearAlgebra.CyclicBasis
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Standard companion maps over an arbitrary field, in the convention used
in the background Levelt theorem. -/

noncomputable section

namespace HGM.LeveltTheorem

open Polynomial Finset

variable {K : Type*} [Field K]

abbrev Coordinates (K : Type*) (n : ℕ) := Fin (n + 1) → K

def coefficients (P : K[X]) (n : ℕ) : Coordinates K n := fun i => P.coeff i

def companion {n : ℕ} (a : Coordinates K n) : Coordinates K n →ₗ[K] Coordinates K n where
  toFun v := Fin.cons (-a 0 * v (Fin.last n))
    (fun i => v i.castSucc - a i.succ * v (Fin.last n))
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring
  map_smul' r v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring

@[simp] theorem companion_zero {n : ℕ} (a v : Coordinates K n) :
    companion a v 0 = -a 0 * v (Fin.last n) := rfl

@[simp] theorem companion_succ {n : ℕ} (a v : Coordinates K n) (i : Fin n) :
    companion a v i.succ = v i.castSucc - a i.succ * v (Fin.last n) := by
  simp [companion]

def epsilon {n : ℕ} (i : Fin (n + 1)) : Coordinates K n := Pi.single i 1

@[simp] lemma epsilon_apply {n : ℕ} (i j : Fin (n + 1)) :
    epsilon (K := K) i j = if j = i then 1 else 0 := by
  simp [epsilon, Pi.single_apply, eq_comm]

lemma companion_epsilon_castSucc {n : ℕ} (a : Coordinates K n) (i : Fin n) :
    companion a (epsilon i.castSucc) = epsilon i.succ := by
  have hiLast : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have hiZero : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [epsilon_apply, hiLast, hiZero]
  · simp [epsilon_apply, hiLast]

lemma companion_epsilon_last {n : ℕ} (a : Coordinates K n) :
    companion a (epsilon (Fin.last n)) = -a := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [epsilon_apply, Fin.castSucc_ne_last]

lemma companion_pow_epsilon_zero {n : ℕ} (a : Coordinates K n) (k : ℕ) (hk : k < n + 1) :
    (companion a ^ k) (epsilon 0) = epsilon ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := by omega
    rw [pow_succ', Module.End.mul_apply, ih (by omega)]
    exact companion_epsilon_castSucc a ⟨k, hk'⟩

lemma companion_pow_dimension_epsilon_zero {n : ℕ} (a : Coordinates K n) :
    (companion a ^ (n + 1)) (epsilon 0) = -a := by
  rw [pow_succ', Module.End.mul_apply, companion_pow_epsilon_zero a n (by omega)]
  exact companion_epsilon_last a

lemma aeval_companion_epsilon_zero {n : ℕ} (a : Coordinates K n) (P : K[X])
    (hP : P.natDegree ≤ n + 1) (i : Fin (n + 1)) :
    (aeval (companion a) P) (epsilon 0) i = P.coeff i - P.coeff (n + 1) * a i := by
  rw [aeval_eq_sum_range' (by omega : P.natDegree < (n + 1) + 1), sum_range_succ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, companion_pow_dimension_epsilon_zero,
    Pi.neg_apply]
  have hsum : (∑ k ∈ range (n + 1), P.coeff k * (companion a ^ k) (epsilon 0) i) = P.coeff i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [companion_pow_epsilon_zero a _ (Fin.is_lt _), epsilon_apply]
    simp
  rw [hsum]
  ring

theorem companion_charpoly {n : ℕ} (P : K[X]) (hP : P.Monic)
    (hdeg : P.natDegree = n + 1) :
    (companion (coefficients P n)).charpoly = P := by
  let B := companion (coefficients P n)
  have hBdeg : B.charpoly.natDegree = n + 1 := by simp [LinearMap.charpoly_natDegree, Coordinates]
  have hBcoeff (i : Fin (n + 1)) : B.charpoly.coeff i = P.coeff i := by
    have hh := congrArg (fun T : Module.End K (Coordinates K n) => T (epsilon 0) i)
      B.aeval_self_charpoly
    change (aeval (companion (coefficients P n)) B.charpoly) (epsilon 0) i = 0 at hh
    rw [aeval_companion_epsilon_zero _ _ hBdeg.le i] at hh
    have hlead : B.charpoly.coeff (n + 1) = 1 := by
      simpa only [hBdeg] using B.charpoly_monic.coeff_natDegree
    rw [hlead, one_mul] at hh
    simpa [coefficients] using sub_eq_zero.mp hh
  ext k
  by_cases hk : k < n + 1
  · exact hBcoeff ⟨k, hk⟩
  · by_cases heq : k = n + 1
    · subst k
      change B.charpoly.coeff (n + 1) = P.coeff (n + 1)
      have hleadB : B.charpoly.coeff (n + 1) = 1 := by
        simpa only [hBdeg] using B.charpoly_monic.coeff_natDegree
      have hleadP : P.coeff (n + 1) = 1 := by
        simpa only [hdeg] using hP.coeff_natDegree
      exact hleadB.trans hleadP.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : B.charpoly.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]

theorem companion_injective {n : ℕ} (a : Coordinates K n) (ha : a 0 ≠ 0) :
    Function.Injective (companion a) := by
  apply (companion a).ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro v hv
  change v = 0
  have hz : companion a v = 0 := hv
  have hl : v (Fin.last n) = 0 := by
    have h := congrFun hz 0
    have h' : a 0 * v (Fin.last n) = 0 := by
      simpa only [companion_zero, Pi.zero_apply, neg_mul, neg_eq_zero] using h
    exact (mul_eq_zero.mp h').resolve_left ha
  ext i
  by_cases hi : i = Fin.last n
  · simpa [hi] using hl
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have h := congrFun hz j.succ
    simpa [hl] using h

theorem companion_bijective {n : ℕ} (a : Coordinates K n) (ha : a 0 ≠ 0) :
    Function.Bijective (companion a) :=
  ⟨companion_injective a ha, LinearMap.injective_iff_surjective.mp (companion_injective a ha)⟩

def companionEquiv {n : ℕ} (a : Coordinates K n) (ha : a 0 ≠ 0) :
    Coordinates K n ≃ₗ[K] Coordinates K n :=
  LinearEquiv.ofBijective (companion a) (companion_bijective a ha)

@[simp] theorem companionEquiv_toLinearMap {n : ℕ} (a : Coordinates K n) (ha : a 0 ≠ 0) :
    (companionEquiv a ha).toLinearMap = companion a := rfl

theorem companion_sub_apply {n : ℕ} (a b v : Coordinates K n) :
    companion a v - companion b v = v (Fin.last n) • (b - a) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring

theorem companion_sub_range {n : ℕ} (a b : Coordinates K n) :
    LinearMap.range (companion a - companion b) = Submodule.span K {b - a} := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    change companion a v - companion b v ∈ _
    rw [companion_sub_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst v
    refine ⟨epsilon (Fin.last n), ?_⟩
    change companion a (epsilon _) - companion b (epsilon _) = _
    simp [companion_sub_apply]

theorem companion_sub_finrank {n : ℕ} (a b : Coordinates K n) (hab : a ≠ b) :
    Module.finrank K (LinearMap.range (companion a - companion b)) = 1 := by
  rw [companion_sub_range]
  apply finrank_span_singleton
  exact sub_ne_zero.mpr (Ne.symm hab)

theorem companion_relative_finrank {n : ℕ} (a b : Coordinates K n)
    (ha : a 0 ≠ 0) (hab : a ≠ b) :
    Module.finrank K (LinearMap.range
      ((companionEquiv a ha).symm.toLinearMap.comp (companion b) - LinearMap.id)) = 1 := by
  let A := companionEquiv a ha
  have heq : A.symm.toLinearMap.comp (companion b) - LinearMap.id =
      A.symm.toLinearMap.comp (companion b - companion a) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_sub]
    have h : A.symm (companion a v) = v := A.symm_apply_apply v
    exact congrArg (fun w : Coordinates K n => A.symm (companion b v) - w) h.symm
  change Module.finrank K (LinearMap.range
    (A.symm.toLinearMap.comp (companion b) - LinearMap.id)) = 1
  rw [heq, LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  exact companion_sub_finrank b a (Ne.symm hab)

theorem coefficients_ne_of_polynomial_ne {n : ℕ} (f g : K[X])
    (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree = n + 1)
    (hgd : g.natDegree = n + 1) (hfg : f ≠ g) :
    coefficients f n ≠ coefficients g n := by
  intro h
  apply hfg
  ext k
  by_cases hk : k < n + 1
  · exact congrFun h ⟨k, hk⟩
  · by_cases he : k = n + 1
    · subst k
      rw [← hfd, hf.coeff_natDegree, hfd, ← hgd, hg.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k)]

/-- The characteristic polynomial determines the last column once the first
columns are the standard shift. -/
theorem companion_determined_by_shift {n : ℕ}
    (T : Coordinates K n →ₗ[K] Coordinates K n)
    (hshift : ∀ i : Fin n, T (epsilon i.castSucc) = epsilon i.succ) :
    T = companion (coefficients T.charpoly n) := by
  have hpow (k : ℕ) (hk : k < n + 1) : (T ^ k) (epsilon 0) = epsilon ⟨k, hk⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih (by omega)]
      exact hshift ⟨k, by omega⟩
  have hdeg : T.charpoly.natDegree = n + 1 := by
    simp [LinearMap.charpoly_natDegree, Coordinates]
  have hlead : T.charpoly.coeff (n + 1) = 1 := by
    simpa only [hdeg] using T.charpoly_monic.coeff_natDegree
  have hsum : (∑ k ∈ range (n + 1), T.charpoly.coeff k • (T ^ k) (epsilon 0)) =
      coefficients T.charpoly n := by
    ext i
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hpow _ (Fin.is_lt _)]
    simp [epsilon_apply, coefficients]
  have hlast : T (epsilon (Fin.last n)) = -coefficients T.charpoly n := by
    have hh := congrArg (fun U : Module.End K (Coordinates K n) => U (epsilon 0))
      T.aeval_self_charpoly
    change (aeval T T.charpoly) (epsilon 0) = 0 at hh
    rw [aeval_eq_sum_range' (by omega : T.charpoly.natDegree < n + 1 + 1),
      sum_range_succ] at hh
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply] at hh
    rw [hsum, hlead, one_smul, pow_succ', Module.End.mul_apply, hpow n (by omega)] at hh
    exact eq_neg_of_add_eq_zero_right hh
  apply (Pi.basisFun K (Fin (n + 1))).ext
  intro i
  simp only [Pi.basisFun_apply]
  change T (epsilon i) = companion _ (epsilon i)
  by_cases hi : i = Fin.last n
  · subst i
    rw [hlast, companion_epsilon_last]
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [hshift, companion_epsilon_castSucc]

end HGM.LeveltTheorem
