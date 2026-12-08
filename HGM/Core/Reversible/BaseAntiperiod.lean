import HGM.Core.Reversible.Positivity
import HGM.Core.Model.Companion

/-! # A canonical antiperiod is at least two

The actual signed shift is annihilated by `g`, and `g(1) ≠ 0`.
Consequently it cannot be the identity, which excludes antiperiod one
from any canonical even finite-order cone certificate.
-/

namespace HGM.Triple

open Polynomial

/-- The canonical signed shift cannot be the identity: its annihilator
has a nonzero value at one. -/
theorem model_B_ne_one (T : Triple) : T.system.B.toLinearMap ≠ 1 := by
  intro hB
  have hann := T.model_B_aeval_g
  rw [hB] at hann
  have hann' : aeval (algebraMap ℝ (Module.End ℝ T.ModelSpace) (1 : ℝ)) T.g = 0 := by
    simpa only [map_one] using hann
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one] at hann'
  have hz := congrArg (fun F : Module.End ℝ T.ModelSpace => T.system.c (F T.system.e)) hann'
  have heval : T.g.eval 1 = 0 := by
    simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul, T.system.c_e,
      smul_eq_mul, mul_one, LinearMap.zero_apply, map_zero] using hz
  exact T.g_eval_one_ne_zero heval

/-- Every even finite-order cone certificate on a canonical triple has antiperiod
at least two.  This holds for all triples, without a base assumption. -/
theorem evenPhased_antiperiod_ge_two (T : Triple) {n : ℕ}
    (L : T.EvenPhasedSystem n) : 2 ≤ n := by
  by_contra hn
  have hn1 : n = 1 := by
    have hp := L.antiperiod_pos
    omega
  subst n
  have hX : T.system.X.toLinearMap = -LinearMap.id := by
    simpa only [pow_one] using L.antiperiod
  apply T.model_B_ne_one
  apply LinearMap.ext
  intro v
  change -(T.system.X v) = v
  have hx : T.system.X v = -v := by
    simpa only [LinearMap.neg_apply, LinearMap.id_apply] using
      congrArg (fun F : Module.End ℝ T.ModelSpace => F v) hX
  rw [hx, neg_neg]

end HGM.Triple
