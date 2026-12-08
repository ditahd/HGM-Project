import HGM.Core.LinearAlgebra.CyclicEigenspaces
import HGM.Core.LinearAlgebra.SpectralBaseChange

/-! The eigenline and dual-cyclicity assertions for real operators at all
their complex eigenvalues, on the actual tensor-product complexification. -/

noncomputable section

open scoped TensorProduct

namespace HGM.Core.CyclicTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem complex_eigenspace_is_line (T : Module.End ℝ V) (v : V)
    (hcyc : Companion.Cyclic T v) (z : ℂ)
    (hz : Module.End.HasEigenvalue (T.baseChange ℂ) z) :
    Module.finrank ℂ (Module.End.eigenspace (T.baseChange ℂ) z) = 1 :=
  eigenspace_is_line (T.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] v)
    (Reversible.cyclic_baseChange T v hcyc) z hz

theorem complex_dual_eigenspace_is_line (T : Module.End ℝ V) (v : V)
    (hcyc : Companion.Cyclic T v) (z : ℂ)
    (hz : Module.End.HasEigenvalue (T.baseChange ℂ).dualMap z) :
    Module.finrank ℂ (Module.End.eigenspace (T.baseChange ℂ).dualMap z) = 1 :=
  dual_eigenspace_is_line (T.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℝ] v)
    (Reversible.cyclic_baseChange T v hcyc) z hz

theorem complex_dual_is_cyclic (T : Module.End ℝ V) (v : V)
    (hcyc : Companion.Cyclic T v) :
    ∃ l : Module.Dual ℂ (ℂ ⊗[ℝ] V), Companion.Cyclic (T.baseChange ℂ).dualMap l :=
  (exists_cyclic_dual_iff (T.baseChange ℂ)).mpr
    ⟨(1 : ℂ) ⊗ₜ[ℝ] v, Reversible.cyclic_baseChange T v hcyc⟩

/-- The same eigenline assertion for the complexification of the original
real dual operator, without relying on an implicit tensor/dual identification. -/
theorem complexified_real_dual_eigenspace_is_line (T : Module.End ℝ V) (v : V)
    (hcyc : Companion.Cyclic T v) (z : ℂ)
    (hz : Module.End.HasEigenvalue (T.dualMap.baseChange ℂ) z) :
    Module.finrank ℂ (Module.End.eigenspace (T.dualMap.baseChange ℂ) z) = 1 := by
  obtain ⟨l, hl⟩ := (exists_cyclic_dual_iff T).mpr ⟨v, hcyc⟩
  exact complex_eigenspace_is_line T.dualMap l hl z hz

end HGM.Core.CyclicTheory
