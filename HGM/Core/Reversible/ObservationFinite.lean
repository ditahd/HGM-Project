import HGM.Core.Reversible.Observation
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Finite observation tests

The two finite-dimensional tests immediately preceding
`lem:observation-reduction` in Part I: the first `D` forward
iterates span the reachable space, and the first `D` observations cut out
the invisible space.  Both are consequences of Cayley--Hamilton and
invertibility; no special position of the distinguished vector is assumed.
-/

namespace HGM.Observation

open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The finite Krylov span with exactly `dim V` forward iterates. -/
def firstPowers (X : V ≃ₗ[ℝ] V) (v : V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i : Fin (Module.finrank ℝ V) => (X ^ i.val) v)

omit [FiniteDimensional ℝ V] in
/-- Natural powers of a linear equivalence agree with powers of its
underlying endomorphism. -/
theorem toLinearMap_pow_apply (X : V ≃ₗ[ℝ] V) (n : ℕ) (v : V) :
    (X.toLinearMap ^ n) v = (X ^ n) v := by
  have h := (LinearEquiv.automorphismGroup.toLinearMapMonoidHom
    (R := ℝ) (M := V)).map_pow X n
  exact congrArg (fun f : V →ₗ[ℝ] V => f v) h.symm

/-- The next iterate is a linear combination of the preceding `D` iterates,
with coefficients supplied by the characteristic polynomial. -/
theorem next_power_mem_firstPowers (X : V ≃ₗ[ℝ] V) (v : V) :
    (X ^ Module.finrank ℝ V) v ∈ firstPowers X v := by
  let M : V →ₗ[ℝ] V := X.toLinearMap
  have h := congrArg (fun f : V →ₗ[ℝ] V => f v) M.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, M.charpoly_natDegree] at h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h
  change (∑ i ∈ Finset.range (Module.finrank ℝ V + 1),
    M.charpoly.coeff i • (X.toLinearMap ^ i) v) = 0 at h
  simp only [toLinearMap_pow_apply] at h
  rw [Finset.sum_range_succ] at h
  have htop : M.charpoly.coeff (Module.finrank ℝ V) = 1 := by
    rw [← M.charpoly_natDegree]
    exact M.charpoly_monic.coeff_natDegree
  rw [htop, one_smul] at h
  have hsum : (∑ i ∈ Finset.range (Module.finrank ℝ V),
      M.charpoly.coeff i • (X ^ i) v) ∈ firstPowers X v := by
    apply (firstPowers X v).sum_mem
    intro i hi
    apply (firstPowers X v).smul_mem
    exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
  have heq : (X ^ Module.finrank ℝ V) v =
      -(∑ i ∈ Finset.range (Module.finrank ℝ V), M.charpoly.coeff i • (X ^ i) v) := by
    have h' : (∑ i ∈ Finset.range (Module.finrank ℝ V),
        M.charpoly.coeff i • (X ^ i) v) + (X ^ Module.finrank ℝ V) v = 0 := h
    calc
      (X ^ Module.finrank ℝ V) v =
          ((∑ i ∈ Finset.range (Module.finrank ℝ V),
            M.charpoly.coeff i • (X ^ i) v) + (X ^ Module.finrank ℝ V) v) -
            (∑ i ∈ Finset.range (Module.finrank ℝ V),
              M.charpoly.coeff i • (X ^ i) v) := by abel
      _ = _ := by rw [h']; simp
  rw [heq]
  exact (firstPowers X v).neg_mem hsum

/-- Cayley--Hamilton makes the finite Krylov span forward invariant. -/
theorem shift_mem_firstPowers (X : V ≃ₗ[ℝ] V) (v : V) {w : V}
    (hw : w ∈ firstPowers X v) : X w ∈ firstPowers X v := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have hstep : X ((X ^ i.val) v) = (X ^ (i.val + 1)) v := by
        rw [pow_succ', LinearEquiv.mul_apply]
      rw [hstep]
      by_cases hi : i.val + 1 < Module.finrank ℝ V
      · exact Submodule.subset_span ⟨⟨i.val + 1, hi⟩, rfl⟩
      · have heq : i.val + 1 = Module.finrank ℝ V := by omega
        rw [heq]
        exact next_power_mem_firstPowers X v
  | zero => simp
  | add a b ha hb iha ihb =>
      simpa only [map_add] using (firstPowers X v).add_mem iha ihb
  | smul r w hw ih =>
      simpa only [map_smul] using (firstPowers X v).smul_mem r ih

/-- The bilateral reachable span has the finite test stated in the manuscript. -/
theorem reachable_eq_firstPowers (X : V ≃ₗ[ℝ] V) (v : V) :
    reachable X v = firstPowers X v := by
  by_cases hD : Module.finrank ℝ V = 0
  · have hz : ∀ w : V, w = 0 :=
      (finrank_zero_iff_forall_zero (K := ℝ) (V := V)).mp hD
    ext w
    simp only [hz w, Submodule.zero_mem]
  · have hDpos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero hD
    apply le_antisymm
    · apply reachable_le_of_shift_mem X v (firstPowers X v)
      · exact Submodule.subset_span ⟨⟨0, hDpos⟩, by simp⟩
      · intro w hw
        exact shift_mem_firstPowers X v hw
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simpa only [zpow_natCast] using zpow_e_mem_reachable X v (i.val : ℤ)

/-- An arbitrary integer iterate is a linear combination of the first `D`
forward iterates. This is also the negative-power part of the finite test. -/
theorem zpow_mem_firstPowers (X : V ≃ₗ[ℝ] V) (v : V) (n : ℤ) :
    (X ^ n) v ∈ firstPowers X v := by
  rw [← reachable_eq_firstPowers]
  exact zpow_e_mem_reachable X v n

/-- Exactly the first `D` scalar tests suffice for invisibility. -/
theorem mem_invisible_iff_fin (X : V ≃ₗ[ℝ] V) (c : Module.Dual ℝ V) (v : V) :
    v ∈ invisible X c ↔
      ∀ i : Fin (Module.finrank ℝ V), c ((X ^ i.val) v) = 0 := by
  constructor
  · intro hv i
    simpa only [zpow_natCast] using (mem_invisible X c v).mp hv (i.val : ℤ)
  · intro hv
    have hspan : firstPowers X v ≤ LinearMap.ker c := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hv i
    rw [mem_invisible]
    intro n
    exact hspan (zpow_mem_firstPowers X v n)

/-- The manuscript's intersection-of-kernels form of the finite test. -/
theorem invisible_eq_iInf_fin (X : V ≃ₗ[ℝ] V) (c : Module.Dual ℝ V) :
    invisible X c =
      ⨅ i : Fin (Module.finrank ℝ V), LinearMap.ker (c.comp (X ^ i.val).toLinearMap) := by
  ext v
  simp only [mem_invisible_iff_fin, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearEquiv.coe_coe]

end HGM.Observation

namespace HGM.RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : RankOneSystem V)

/-- The finite reachable-state test for the exact rank-one-system data. -/
theorem reachable_finite_test : S.reachable =
    Submodule.span ℝ
      (Set.range fun i : Fin (Module.finrank ℝ V) => (S.X ^ i.val) S.e) :=
  Observation.reachable_eq_firstPowers S.X S.e

/-- The finite invisible-state test for the exact rank-one-system data. -/
theorem invisible_finite_test : S.invisible =
    ⨅ i : Fin (Module.finrank ℝ V), LinearMap.ker (S.c.comp (S.X ^ i.val).toLinearMap) :=
  Observation.invisible_eq_iInf_fin S.X S.c

/-- A direct finite membership test, convenient for realizations. -/
theorem mem_invisible_iff_fin (v : V) : v ∈ S.invisible ↔
    ∀ i : Fin (Module.finrank ℝ V), S.c ((S.X ^ i.val) v) = 0 :=
  Observation.mem_invisible_iff_fin S.X S.c v

end HGM.RankOneSystem
