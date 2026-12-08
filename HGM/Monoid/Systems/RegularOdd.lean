import HGM.Monoid.Systems.Spectral

/-! # The eigenvalue one in orthogonal type -/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In orthogonal type, invertibility of `I+A` alone supplies a nonzero
fixed vector of `X`.  This includes the standing systems of the paper. -/
theorem shift_hasEigenvalue_one_of_odd (S : System V) (hν : S.ν = -1)
    (hA : Function.Bijective (fun v : V => v + S.A v)) :
    Module.End.HasEigenvalue S.X.toLinearMap 1 := by
  obtain ⟨w, hw⟩ := hA.2 S.e
  change w + S.A w = S.e at hw
  have hc : S.c w = 1 / 2 := by
    have hh := congrArg S.c hw
    rw [map_add, S.c_A, S.c_e] at hh
    linarith
  have hwne : w ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hc
    norm_num at hc
  have hAw : S.A w = S.e - w := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hw
  have hreverse : S.A (S.iota (S.A w)) = S.iota w := by
    apply S.iota.injective
    rw [S.iota_A_iota, S.A.symm_apply_apply, S.iota_involutive]
  have hi : S.A (S.iota w) + S.iota w = S.A S.e := by
    have hh := congrArg (fun v : V => S.A (S.iota v)) hw
    change S.A (S.iota (w + S.A w)) = S.A (S.iota S.e) at hh
    rw [map_add, map_add, hreverse, S.iota_e] at hh
    exact hh
  have ha : S.A w + S.A (S.A w) = S.A S.e := by
    simpa only [map_add] using congrArg S.A hw
  have hiota : S.iota w = S.A w := by
    apply hA.1
    change S.iota w + S.A (S.iota w) = S.A w + S.A (S.A w)
    rw [add_comm, hi, ha]
  have hφ : S.φ w = -1 := by
    have hh := congrArg S.φ hiota
    rw [S.φ_iota, hν, hAw, map_sub, S.φ_e, hν] at hh
    linarith
  have hu : S.U (S.A w) = -S.X w := by
    rw [S.A_apply, map_neg, S.U_involutive_of_odd hν]
  have hu' : S.U (S.A w) = -w := by
    rw [hAw, map_sub, S.U_e, hν, S.U_apply, hφ]
    simp only [neg_one_smul]
    abel
  have hX : S.X w = w := neg_injective (hu.symm.trans hu')
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hX), hwne⟩

theorem Standing.shift_hasEigenvalue_one_of_odd {S : System V}
    (h : Standing S) (hν : S.ν = -1) :
    Module.End.HasEigenvalue S.X.toLinearMap 1 :=
  HGM.Reversible.shift_hasEigenvalue_one_of_odd S hν h.generator_add_bijective

end HGM.Reversible
