import HGM.Core.LinearAlgebra.CyclicBasis
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A common companion basis for a coprime rank-one pair

The choice of the first vector uses the dual Krylov basis.  Its first `d-1`
observations vanish, so the two operators have the same first `d-1` columns.
-/

noncomputable section

namespace HGM.LeveltTheorem

open Polynomial Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
lemma dual_pow_apply (B : V →ₗ[K] V) (m : ℕ) (φ : Module.Dual K V) (x : V) :
    (B.dualMap ^ m) φ x = φ ((B ^ m) x) := by
  induction m generalizing φ x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.dualMap_apply, ih,
      pow_succ, Module.End.mul_apply]

omit [FiniteDimensional K V] in
lemma aeval_dual_apply (B : V →ₗ[K] V) (P : K[X])
    (φ : Module.Dual K V) (x : V) :
    (aeval B.dualMap P) φ x = φ ((aeval B P) x) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    dual_pow_apply]

lemma dual_cyclic_of_coprime_rank_one
    (A B : V →ₗ[K] V) (e : V) (ℓ : Module.Dual K V)
    (hAB : ∀ x, A x - B x = ℓ x • e)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    HGM.Companion.Cyclic B.dualMap ℓ := by
  refine HGM.Companion.cyclic_of_coprime_annihilators A.dualMap B.dualMap ℓ
    (f := A.charpoly) (g := B.charpoly) ?_ hcop ?_ ?_
  · intro φ
    have hd : A.dualMap φ - B.dualMap φ = φ e • ℓ := by
      ext x
      change φ (A x) - φ (B x) = φ e * ℓ x
      rw [← map_sub, hAB, map_smul, smul_eq_mul, mul_comm]
    rw [hd]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ℓ)
  · ext φ x
    rw [aeval_dual_apply]
    simp [A.aeval_self_charpoly]
  · ext φ x
    rw [aeval_dual_apply]
    simp [B.aeval_self_charpoly]

/-- A vector with precisely the last nonzero initial observation. -/
theorem exists_last_observation_vector
    (A B : V →ₗ[K] V) (e : V) (ℓ : Module.Dual K V)
    (hAB : ∀ x, A x - B x = ℓ x • e)
    (hcop : IsCoprime A.charpoly B.charpoly) {n : ℕ}
    (hd : Module.finrank K V = n + 1) :
    ∃ v : V, ∀ i : Fin (n + 1),
      ℓ ((B ^ (i : ℕ)) v) = if i = Fin.last n then 1 else 0 := by
  let c₀ := HGM.Companion.cyclicBasis B.dualMap ℓ
    (dual_cyclic_of_coprime_rank_one A B e ℓ hAB hcop)
  have hdual : Module.finrank K (Module.Dual K V) = n + 1 := by
    rw [Subspace.dual_finrank_eq, hd]
  let c : Module.Basis (Fin (n + 1)) K (Module.Dual K V) :=
    c₀.reindex (finCongr hdual)
  refine ⟨(Module.evalEquiv K V).symm (c.dualBasis (Fin.last n)), ?_⟩
  intro i
  have hc : c i = (B.dualMap ^ (i : ℕ)) ℓ := by
    simp [c, c₀, HGM.Companion.cyclicBasis_apply]
  rw [← dual_pow_apply, ← hc, Module.apply_evalEquiv_symm_apply]
  simpa [eq_comm] using c.dualBasis_apply_self (Fin.last n) i

omit [FiniteDimensional K V] in
/-- The vanishing initial observations give an antitriangular independence
test.  No condition on the later observations is required. -/
lemma linearIndependent_of_last_observation (B : V →ₗ[K] V)
    (ℓ : Module.Dual K V) {n : ℕ} (v : V)
    (hv : ∀ i : Fin (n + 1),
      ℓ ((B ^ (i : ℕ)) v) = if i = Fin.last n then 1 else 0) :
    LinearIndependent K (fun i : Fin (n + 1) => (B ^ (i : ℕ)) v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hi
  let s := univ.filter fun j : Fin (n + 1) => a j ≠ 0
  have hs : s.Nonempty := ⟨i, by simp [s, hi]⟩
  let m := s.max' hs
  have hm : a m ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have hmax (j : Fin (n + 1)) (hj : a j ≠ 0) : j ≤ m :=
    s.le_max' j (by simp [s, hj])
  have hone : ℓ ((B ^ (n - (m : ℕ))) ((B ^ (m : ℕ)) v)) = 1 := by
    rw [← Module.End.mul_apply, ← pow_add]
    have he : n - (m : ℕ) + (m : ℕ) = n := by omega
    rw [he]
    simpa using hv (Fin.last n)
  have hterm (j : Fin (n + 1)) (hj : j ≠ m) :
      a j * ℓ ((B ^ (n - (m : ℕ))) ((B ^ (j : ℕ)) v)) = 0 := by
    by_cases hz : a j = 0
    · simp [hz]
    · have hjm := hmax j hz
      have hlt : n - (m : ℕ) + (j : ℕ) < n := by
        have : (j : ℕ) < (m : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne hjm hj)
        omega
      rw [← Module.End.mul_apply, ← pow_add,
        hv ⟨n - (m : ℕ) + (j : ℕ), by omega⟩]
      have hne : (⟨n - (m : ℕ) + (j : ℕ), by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro he
        have := congrArg Fin.val he
        simp only [Fin.val_last] at this
        omega
      simp [hne]
  have hh := congrArg (fun x : V => ℓ ((B ^ (n - (m : ℕ))) x)) ha
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hh
  rw [Finset.sum_eq_single m (fun j _ hj => hterm j hj) (by simp), hone, mul_one] at hh
  exact hm hh

/-- An actual common Krylov basis: both maps send the first `d-1` basis
vectors to their successor. -/
theorem exists_common_shift_basis
    (A B : V →ₗ[K] V) (e : V) (ℓ : Module.Dual K V)
    (hAB : ∀ x, A x - B x = ℓ x • e)
    (hcop : IsCoprime A.charpoly B.charpoly) {n : ℕ}
    (hd : Module.finrank K V = n + 1) :
    ∃ b : Module.Basis (Fin (n + 1)) K V,
      (∀ i : Fin n, A (b i.castSucc) = b i.succ) ∧
      (∀ i : Fin n, B (b i.castSucc) = b i.succ) := by
  obtain ⟨v, hv⟩ := exists_last_observation_vector A B e ℓ hAB hcop hd
  let b := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_last_observation B ℓ v hv)
    (by simp [hd] : Fintype.card (Fin (n + 1)) = Module.finrank K V)
  have hb (i : Fin (n + 1)) : b i = (B ^ (i : ℕ)) v := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨b, ?_, ?_⟩
  · intro i
    have hzero : ℓ (b i.castSucc) = 0 := by
      rw [hb, hv]
      simp [Fin.castSucc_ne_last]
    have hsame : A (b i.castSucc) = B (b i.castSucc) := by
      apply sub_eq_zero.mp
      rw [hAB, hzero, zero_smul]
    rw [hsame, hb, hb]
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ', Module.End.mul_apply]
  · intro i
    rw [hb, hb]
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ', Module.End.mul_apply]

end HGM.LeveltTheorem
