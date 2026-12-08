import HGM.Core.LinearAlgebra.CyclicModuleTheory
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Every eigenspace of a cyclic endomorphism and of its dual is a line.
The field need not be algebraically closed: each assertion applies to every
eigenvalue in the chosen field, and hence to a splitting field as well. -/

noncomputable section

namespace HGM.Core.CyclicTheory

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem dual_eigenspace_finrank_le_one (T : Module.End K V) (v : V)
    (hcyc : Companion.Cyclic T v) (a : K) :
    Module.finrank K (Module.End.eigenspace T.dualMap a) ≤ 1 := by
  let F : Module.End.eigenspace T.dualMap a →ₗ[K] K :=
    { toFun := fun l => l.val v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz (l : Module.End.eigenspace T.dualMap a)
      (hl0 : (l : Module.Dual K V) v = 0) : l = 0 := by
    have heig : T.dualMap l.val = a • l.val := Module.End.mem_eigenspace_iff.mp l.property
    have hp (n : ℕ) : l.val ((T ^ n) v) = 0 := by
      induction n with
      | zero => exact hl0
      | succ n ih =>
          rw [pow_succ', Module.End.mul_apply]
          change T.dualMap l.val ((T ^ n) v) = 0
          rw [heig, LinearMap.smul_apply, ih, smul_zero]
    have hspan : Companion.cyclicSpan T v ≤ LinearMap.ker l.val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact hp n
    apply Subtype.ext
    ext w
    exact hspan (by rw [hcyc]; trivial)
  have hF : Function.Injective F := by
    intro l m hlm
    apply sub_eq_zero.mp
    apply hz
    change l.val v - m.val v = 0
    exact sub_eq_zero.mpr hlm
  have hd := LinearMap.finrank_le_finrank_of_injective (f := F) hF
  simpa using hd

theorem eigenspace_finrank_eq_dual (T : Module.End K V) (a : K) :
    Module.finrank K (T.eigenspace a) = Module.finrank K (Module.End.eigenspace T.dualMap a) := by
  have hdual : (T - a • 1).dualMap = T.dualMap - a • 1 := by
    ext l w
    change l (T w - a • w) = l (T w) - a • l w
    simp
  have h1 := (T - a • 1).finrank_range_add_finrank_ker
  have h2 := (T - a • 1).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    hdual] at h2
  rw [Module.End.eigenspace_def, Module.End.eigenspace_def]
  omega

theorem eigenspace_finrank_le_one (T : Module.End K V) (v : V)
    (hcyc : Companion.Cyclic T v) (a : K) :
    Module.finrank K (T.eigenspace a) ≤ 1 := by
  rw [eigenspace_finrank_eq_dual]
  exact dual_eigenspace_finrank_le_one T v hcyc a

theorem eigenspace_is_line (T : Module.End K V) (v : V)
    (hcyc : Companion.Cyclic T v) (a : K) (ha : T.HasEigenvalue a) :
    Module.finrank K (T.eigenspace a) = 1 := by
  have hp : 0 < Module.finrank K (T.eigenspace a) := by
    simpa using Module.End.pos_finrank_genEigenspace_of_hasEigenvalue ha (by decide : 0 < (1 : ℕ))
  have hu := eigenspace_finrank_le_one T v hcyc a
  omega

theorem dual_eigenspace_is_line (T : Module.End K V) (v : V)
    (hcyc : Companion.Cyclic T v) (a : K) (ha : Module.End.HasEigenvalue T.dualMap a) :
    Module.finrank K (Module.End.eigenspace T.dualMap a) = 1 := by
  have hp : 0 < Module.finrank K (Module.End.eigenspace T.dualMap a) := by
    simpa using Module.End.pos_finrank_genEigenspace_of_hasEigenvalue ha (by decide : 0 < (1 : ℕ))
  have hu := dual_eigenspace_finrank_le_one T v hcyc a
  omega

end HGM.Core.CyclicTheory
