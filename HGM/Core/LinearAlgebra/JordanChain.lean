import HGM.Core.LinearAlgebra.VandergraftJordan
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-!
# Bases formed by single generalized-eigenvector chains

An exact-order nilpotent vector gives a linearly independent sequence of
successive images.  If its length is the dimension of the primary space,
that sequence is an actual basis of that primary space.
-/

noncomputable section

namespace HGM.Core.JordanChains

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nilpotent chain of exact length `m` is linearly independent. -/
theorem linearIndependent_chain (N : Module.End K V) (m : ℕ) (v : V)
    (hzero : (N ^ m) v = 0)
    (hmin : ∀ k, k < m → (N ^ k) v ≠ 0) :
    LinearIndependent K (fun i : Fin m => (N ^ (i : ℕ)) v) := by
  induction m generalizing v with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    apply linearIndependent_fin_succ.mpr
    constructor
    · have hz : (N ^ m) (N v) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hzero
      have hn : ∀ k, k < m → (N ^ k) (N v) ≠ 0 := by
        intro k hk
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hmin (k + 1) (by omega)
      simpa only [Fin.tail, Fin.val_succ, pow_succ, Module.End.mul_apply] using ih (N v) hz hn
    · intro hv
      have hspan : Submodule.span K
          (Set.range (Fin.tail (fun i : Fin (m + 1) => (N ^ (i : ℕ)) v))) ≤
            LinearMap.ker (N ^ m) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply LinearMap.mem_ker.mpr
        change (N ^ m) ((N ^ (i.val + 1)) v) = 0
        rw [← Module.End.mul_apply, ← pow_add]
        exact Module.End.pow_map_zero_of_le (by omega) hzero
      exact hmin m (by omega) (LinearMap.mem_ker.mp (hspan hv))

/-- Nonvanishing of the last vector forces nonvanishing at every preceding
position of the chain. -/
theorem chain_lower_ne_zero (N : Module.End K V) (m : ℕ) (v : V)
    (hlast : (N ^ (m - 1)) v ≠ 0) :
    ∀ k, k < m → (N ^ k) v ≠ 0 := by
  intro k hk hkzero
  exact hlast (Module.End.pow_map_zero_of_le (by omega) hkzero)

/-- Every vector in a nilpotent shifted-power chain belongs to the maximal
generalized eigenspace. -/
def chainVector (T : Module.End K V) (μ : K) (m : ℕ) (v : V)
    (hzero : ((T - μ • 1) ^ m) v = 0) (i : Fin m) : T.maxGenEigenspace μ :=
  ⟨((T - μ • 1) ^ (i : ℕ)) v, by
    apply Module.End.mem_genEigenspace_top.mpr
    refine ⟨m, ?_⟩
    change ((T - μ • 1) ^ m) (((T - μ • 1) ^ (i : ℕ)) v) = 0
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_comm, pow_add,
      Module.End.mul_apply, hzero, map_zero]⟩

@[simp] theorem chainVector_coe (T : Module.End K V) (μ : K) (m : ℕ) (v : V)
    (hzero : ((T - μ • 1) ^ m) v = 0) (i : Fin m) :
    (chainVector T μ m v hzero i : V) = ((T - μ • 1) ^ (i : ℕ)) v := rfl

/-- An exact-order chain whose length is the primary-space dimension is a
single-block basis of that entire primary space. -/
theorem exists_chain_basis [FiniteDimensional K V]
    (T : Module.End K V) (μ : K) (m : ℕ)
    (hdim : Module.finrank K (T.maxGenEigenspace μ) = m)
    (v : V) (hzero : ((T - μ • 1) ^ m) v = 0)
    (hmin : ∀ k, k < m → ((T - μ • 1) ^ k) v ≠ 0) :
    ∃ b : Basis (Fin m) K (T.maxGenEigenspace μ),
      ∀ i, (b i : V) = ((T - μ • 1) ^ (i : ℕ)) v := by
  have hli : LinearIndependent K (chainVector T μ m v hzero) :=
    LinearIndependent.of_comp (T.maxGenEigenspace μ).subtype
      (linearIndependent_chain (T - μ • 1) m v hzero hmin)
  let b : Basis (Fin m) K (T.maxGenEigenspace μ) := Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank' (by simpa only [Fintype.card_fin] using hdim.symm)).ge
  refine ⟨b, fun i => ?_⟩
  simp only [b, Basis.mk_apply, chainVector_coe]

end HGM.Core.JordanChains
