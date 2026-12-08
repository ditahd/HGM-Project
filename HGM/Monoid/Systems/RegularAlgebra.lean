import HGM.Monoid.Systems.Spectral
import HGM.Monoid.Systems.SequencesCyclicity

/-! # Cyclicity and observability of the rank-one generator difference -/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem Reduced.cyclic_B {S : System V} (h : Reduced S) :
    Companion.Cyclic S.B.toLinearMap S.e := by
  apply Companion.eq_top_of_cyclic h.cyclic_X
  · intro v hv
    have hb := Companion.cyclicSpan_invariant S.B.toLinearMap S.e v hv
    simpa only [RankOneSystem.B_apply, LinearEquiv.coe_coe, neg_neg] using
      (Companion.cyclicSpan S.B.toLinearMap S.e).neg_mem hb
  · exact Companion.self_mem_cyclicSpan _ _

omit [FiniteDimensional ℝ V] in
/-- The perturbing covector is the observation of `(I+X)v`. -/
theorem correction_comp_B_apply (S : System V) (v : V) :
    (S.φ.comp S.B.toLinearMap) v = S.c v + S.c (S.X v) := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, RankOneSystem.B_apply,
    RankOneSystem.φ_apply, map_neg, RankOneSystem.h_X]
  ring

omit [FiniteDimensional ℝ V] in
theorem correction_comp_B_shift_pow (S : System V) (n : ℕ) (v : V) :
    (S.φ.comp S.B.toLinearMap) ((S.X.toLinearMap ^ n) v) =
      S.c ((S.X.toLinearMap ^ n) (v + S.X v)) := by
  have hc : (S.X.toLinearMap ^ n) (S.X v) = S.X ((S.X.toLinearMap ^ n) v) := by
    change ((S.X.toLinearMap ^ n) * S.X.toLinearMap) v =
      (S.X.toLinearMap * (S.X.toLinearMap ^ n)) v
    rw [← pow_succ, ← pow_succ']
  rw [correction_comp_B_apply, map_add, hc, map_add]

omit [FiniteDimensional ℝ V] in
theorem signed_shift_pow_apply (S : System V) (n : ℕ) (v : V) :
    (S.B.toLinearMap ^ n) v = (-1 : ℝ) ^ n • (S.X.toLinearMap ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih, map_smul,
      LinearEquiv.coe_coe, RankOneSystem.B_apply]
    simp

/-- Reduced observability transfers to the generator-difference covector
when `I+X` is injective. -/
theorem correction_comp_B_observable (S : System V) (hred : Reduced S)
    (hinj : Function.Injective (fun v : V => v + S.X v)) :
    ∀ v : V, (∀ n : ℕ, (S.φ.comp S.B.toLinearMap) ((S.B.toLinearMap ^ n) v) = 0) →
      v = 0 := by
  intro v hv
  have hzero : ∀ n : ℕ, (S.φ.comp S.B.toLinearMap) ((S.X.toLinearMap ^ n) v) = 0 := by
    intro n
    have hn := hv n
    rw [signed_shift_pow_apply, map_smul, smul_eq_mul] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (by norm_num))
  have hi : v + S.X v ∈ S.invisible := by
    rw [S.mem_invisible_iff_forward]
    intro n
    rw [← Coupled.end_pow_apply]
    rw [← correction_comp_B_shift_pow]
    exact hzero n
  rw [hred.observable] at hi
  have he : v + S.X v = 0 := hi
  apply hinj
  simpa only [map_zero, add_zero] using he

theorem Standing.correction_comp_B_observable {S : System V} (h : Standing S) :
    ∀ v : V, (∀ n : ℕ, (S.φ.comp S.B.toLinearMap) ((S.B.toLinearMap ^ n) v) = 0) →
      v = 0 := HGM.Reversible.correction_comp_B_observable S h.reduced h.shift_add_bijective.1

end HGM.Reversible
