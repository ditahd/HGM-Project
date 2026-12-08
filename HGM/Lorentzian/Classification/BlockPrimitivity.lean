import HGM.Core.Blocks.Primitivity
import HGM.Core.Model.Density
import HGM.Lorentzian.Classification.ScalarShiftRigidity

/-!
# Genuine block primitivity of Lorentzian hypergeometric monodromy

This is the actual complex pair on the existing tensor-product model.
Irreducibility, the rank-one difference, and the characteristic polynomials
are the previously proved facts about that pair.  Unit-circle roots and
the trace gap are derived from the given Lorentzian unit-circle triple.
No block-system or monomial reduction is assumed as a premise.
-/

noncomputable section

namespace HGM.Lorentzian

/-- The actual complex monodromy pair of a Lorentzian unit-circle triple
in dimension at least three is primitive in the genuine linear block
sense.  This proves the group-theoretic primitivity assertion, distinct
from absence of a common polynomial power composition. -/
theorem lorentzian_complex_pair_primitive (T : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 3 ≤ T.d) :
    HGM.BlockSystems.PrimitivePair T.complexA T.complexB := by
  have hAunit : ∀ z : ℂ, T.complexA.toLinearMap.charpoly.IsRoot z → ‖z‖ = 1 := by
    intro z hz
    rw [T.complexA_charpoly] at hz
    exact T.f_unitCircle huc z (by
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hz)
  have hBunit : ∀ z : ℂ, T.complexB.toLinearMap.charpoly.IsRoot z → ‖z‖ = 1 := by
    intro z hz
    rw [T.complexB_charpoly] at hz
    exact T.g_unitCircle huc z (by
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hz)
  have htrace : LinearMap.trace ℂ T.ComplexModelSpace T.complexA.toLinearMap -
      LinearMap.trace ℂ T.ComplexModelSpace T.complexB.toLinearMap =
      (T.traceDifference : ℂ) := by
    change LinearMap.trace ℂ T.ComplexModelSpace (T.system.A.toLinearMap.baseChange ℂ) -
      LinearMap.trace ℂ T.ComplexModelSpace (T.system.B.toLinearMap.baseChange ℂ) = _
    rw [LinearMap.trace_baseChange, LinearMap.trace_baseChange,
      ← map_sub, T.model_trace_difference, Complex.coe_algebraMap]
  have hdelta := lorentzian_traceDifference_gt_two T hLor huc hd
  have hgap : 2 < ‖LinearMap.trace ℂ T.ComplexModelSpace T.complexA.toLinearMap -
      LinearMap.trace ℂ T.ComplexModelSpace T.complexB.toLinearMap‖ := by
    have hdelta0 : 0 ≤ T.traceDifference := le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 2) hdelta)
    rw [htrace, Complex.norm_real, Real.norm_of_nonneg hdelta0]
    exact hdelta
  exact HGM.BlockSystems.primitivePair_of_rankOne_unitCircle_trace_gap
    T.complexA T.complexB (fun W hA hB => T.model_irreducible_complex W hA hB)
    hAunit hBunit T.complexSeed
    (Module.Dual.baseChange ℂ (T.system.φ.comp T.system.B.toLinearMap))
    T.model_complex_rank_one hgap

/-- A basis-free form of primitivity for the actual complex monodromy
operators.  Every finite nontrivial direct-sum decomposition into nonzero
submodules is excluded if both generators permute its summands. -/
theorem lorentzian_no_complex_block_system (T : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 3 ≤ T.d)
    {r : ℕ} (hr : 2 ≤ r) (W : Fin r → Submodule ℂ T.ComplexModelSpace)
    (hW : DirectSum.IsInternal W) (hWne : ∀ i, W i ≠ ⊥)
    (pA pB : Equiv.Perm (Fin r))
    (hA : ∀ i, (W i).map T.complexA.toLinearMap = W (pA i))
    (hB : ∀ i, (W i).map T.complexB.toLinearMap = W (pB i)) : False :=
  HGM.BlockSystems.no_internal_block_system_of_primitive
    (lorentzian_complex_pair_primitive T hLor huc hd) hr W hW hWne pA pB hA hB

end HGM.Lorentzian
