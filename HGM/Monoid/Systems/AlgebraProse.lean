import HGM.Monoid.Systems.Core
import HGM.Monoid.Systems.FunctionsUnit
import HGM.Core.Reversible.Coupled

/-! # Elementary algebraic assertions in Part I's prose

The unique rank-one update fixing the observable, including the identity
case, and the exact coupled first-projection properties.
-/

noncomputable section

namespace HGM.Reversible

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem update_fixes_observable_iff (S : System V) (ψ : Module.Dual ℝ V) :
    (∀ v, S.c (((LinearMap.id : V →ₗ[ℝ] V) + ψ.smulRight S.e) (S.B v)) = S.c v) ↔ ψ = S.φ := by
  constructor
  · intro h
    ext w
    obtain ⟨v, rfl⟩ := S.B.surjective w
    have hp := h v
    have hφ := S.c_A v
    rw [RankOneSystem.A_apply, ← map_neg, ← RankOneSystem.B_apply] at hφ
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_add, map_smul, S.c_e, smul_eq_mul, mul_one] at hp
    simp only [RankOneSystem.U_apply, map_add, map_smul, S.c_e,
      smul_eq_mul, mul_one] at hφ
    exact add_left_cancel (hp.trans hφ.symm)
  · rintro rfl v
    change S.c (S.U (S.B v)) = S.c v
    simpa only [RankOneSystem.A_apply, RankOneSystem.B_apply, map_neg] using S.c_A v

theorem existsUnique_update_fixes_observable (S : System V) :
    ∃! ψ : Module.Dual ℝ V,
      ∀ v, S.c (((LinearMap.id : V →ₗ[ℝ] V) + ψ.smulRight S.e) (S.B v)) = S.c v := by
  exact ⟨S.φ, (update_fixes_observable_iff S S.φ).mpr rfl,
    fun ψ h => (update_fixes_observable_iff S ψ).mp h⟩

theorem unit_update_is_identity : unitSystem.U.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact unitSystem_U v

def coupledFirstProjection : (V × W) →ₗ[ℝ] V := LinearMap.fst ℝ V W

theorem coupledFirstProjection_shift (S : System V) (T : System W) (v : V × W) :
    coupledFirstProjection ((Coupled.coupled S T).X v) =
      S.X (coupledFirstProjection v) := rfl

theorem coupledFirstProjection_reversal (S : System V) (T : System W) (v : V × W) :
    coupledFirstProjection ((Coupled.coupled S T).E v) =
      T.ν • S.E (coupledFirstProjection v) := rfl

theorem coupledFirstProjection_ker :
    LinearMap.ker (coupledFirstProjection : (V × W) →ₗ[ℝ] V) =
      (⊥ : Submodule ℝ V).prod (⊤ : Submodule ℝ W) := by
  ext v
  simp [coupledFirstProjection]

theorem coupledFirstProjection_kernel_invariant (S : System V) (T : System W)
    {v : V × W} (hv : v ∈ LinearMap.ker coupledFirstProjection) :
    (Coupled.coupled S T).X v ∈ LinearMap.ker coupledFirstProjection ∧
      (Coupled.coupled S T).E v ∈ LinearMap.ker coupledFirstProjection := by
  have hz : v.1 = 0 := hv
  constructor <;>
    simp [LinearMap.mem_ker, coupledFirstProjection, hz]

/-- Failure of the observable condition is witnessed by `(0,e₂)`. -/
theorem coupledFirstProjection_not_hom (S : System V) (T : System W) :
    ¬ ∃ f : Hom (Coupled.coupled S T) S,
      f.toLinearMap = (coupledFirstProjection : (V × W) →ₗ[ℝ] V) := by
  rintro ⟨f, hf⟩
  have h := f.map_c (0, T.e)
  rw [hf] at h
  have hzero : (0 : ℝ) = 1 := by
    simp [coupledFirstProjection, T.c_e] at h
  norm_num at hzero

end HGM.Reversible
