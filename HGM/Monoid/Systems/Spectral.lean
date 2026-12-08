import HGM.Monoid.Systems.Core
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The spectral exclusions in the regularity hypotheses

The inverse of `I + L` is constructed from bijectivity.  In finite dimension
the latter is equivalent to each usual formulation of the exclusion of `-1`.
The rank-one conclusion only uses surjectivity of `I + X`.
-/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The linear map `I + L`. -/
def addIdentityLinear (L : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := LinearMap.id + L

@[simp] theorem addIdentityLinear_apply (L : V →ₗ[ℝ] V) (v : V) :
    addIdentityLinear L v = v + L v := rfl

/-- The genuine linear equivalence attached to an invertible `I + L`. -/
noncomputable def addIdentityEquiv (L : V →ₗ[ℝ] V)
    (h : Function.Bijective (fun v : V => v + L v)) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (addIdentityLinear L) h

@[simp] theorem addIdentityEquiv_apply (L : V →ₗ[ℝ] V)
    (h : Function.Bijective (fun v : V => v + L v)) (v : V) :
    addIdentityEquiv L h v = v + L v := rfl

theorem addIdentityEquiv_symm_apply (L : V →ₗ[ℝ] V)
    (h : Function.Bijective (fun v : V => v + L v)) (v : V) :
    addIdentityEquiv L h (addIdentityEquiv L h |>.symm v) = v :=
  (addIdentityEquiv L h).apply_symm_apply v

theorem eigenspace_neg_one_eq_ker_addIdentity (L : V →ₗ[ℝ] V) :
    Module.End.eigenspace L (-1) = LinearMap.ker (addIdentityLinear L) := by
  rw [Module.End.eigenspace_def]
  congr 1
  ext v
  simp [addIdentityLinear, add_comm]

theorem addIdentity_injective_iff_not_hasEigenvalue (L : V →ₗ[ℝ] V) :
    Function.Injective (fun v : V => v + L v) ↔ ¬ Module.End.HasEigenvalue L (-1) := by
  change Function.Injective (addIdentityLinear L) ↔ _
  rw [← LinearMap.ker_eq_bot, Module.End.hasEigenvalue_iff,
    eigenspace_neg_one_eq_ker_addIdentity, not_ne_iff]

theorem addIdentity_bijective_iff_not_hasEigenvalue [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) :
    Function.Bijective (fun v : V => v + L v) ↔ ¬ Module.End.HasEigenvalue L (-1) := by
  rw [← addIdentity_injective_iff_not_hasEigenvalue]
  change Function.Bijective (addIdentityLinear L) ↔ Function.Injective (addIdentityLinear L)
  exact ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩

theorem addIdentity_bijective_iff_not_mem_spectrum [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) :
    Function.Bijective (fun v : V => v + L v) ↔ (-1 : ℝ) ∉ spectrum ℝ L := by
  rw [addIdentity_bijective_iff_not_hasEigenvalue,
    Module.End.hasEigenvalue_iff_mem_spectrum]

theorem addIdentity_bijective_iff_charpoly_eval_ne_zero [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) :
    Function.Bijective (fun v : V => v + L v) ↔ L.charpoly.eval (-1) ≠ 0 := by
  rw [addIdentity_bijective_iff_not_hasEigenvalue,
    Module.End.hasEigenvalue_iff_isRoot_charpoly]
  rfl

theorem standing_iff_spectrum [FiniteDimensional ℝ V] (S : System V) :
    Standing S ↔ Reduced S ∧ (-1 : ℝ) ∉ spectrum ℝ S.X.toLinearMap ∧
      (-1 : ℝ) ∉ spectrum ℝ S.A.toLinearMap := by
  unfold Standing
  simp only [← addIdentity_bijective_iff_not_mem_spectrum]
  rfl

theorem standing_iff_charpoly [FiniteDimensional ℝ V] (S : System V) :
    Standing S ↔ Reduced S ∧ S.X.toLinearMap.charpoly.eval (-1) ≠ 0 ∧
      S.A.toLinearMap.charpoly.eval (-1) ≠ 0 := by
  unfold Standing
  simp only [← addIdentity_bijective_iff_charpoly_eval_ne_zero]
  rfl

/-- The inverse of `I + X`, with the regularity hypotheses as its domain. -/
noncomputable def Standing.shiftAddEquiv {S : System V} (h : Standing S) :
    V ≃ₗ[ℝ] V := addIdentityEquiv S.X.toLinearMap h.shift_add_bijective

/-- The inverse of `I + A`, with the regularity hypotheses as its domain. -/
noncomputable def Standing.generatorAddEquiv {S : System V} (h : Standing S) :
    V ≃ₗ[ℝ] V := addIdentityEquiv S.A.toLinearMap h.generator_add_bijective

@[simp] theorem Standing.shiftAddEquiv_apply {S : System V} (h : Standing S) (v : V) :
    h.shiftAddEquiv v = v + S.X v := rfl

@[simp] theorem Standing.generatorAddEquiv_apply {S : System V} (h : Standing S) (v : V) :
    h.generatorAddEquiv v = v + S.A v := rfl

theorem distinguished_ne_zero (S : System V) : S.e ≠ 0 := by
  intro he
  have hc := S.c_e
  rw [he, map_zero] at hc
  exact zero_ne_one hc

/-- If `I + X` is onto, the rank-one correction cannot vanish. -/
theorem correctionFunctional_ne_zero_of_shift_add_surjective (S : System V)
    (h : Function.Surjective (fun v : V => v + S.X v)) : S.φ ≠ 0 := by
  intro hφ
  obtain ⟨v, hv⟩ := h S.e
  have hf := congrArg (fun f : Module.Dual ℝ V => f (S.X v)) hφ
  simp only [HGM.RankOneSystem.φ_apply, HGM.RankOneSystem.h_X,
    LinearMap.zero_apply] at hf
  have hc := congrArg S.c hv
  rw [map_add, S.c_e] at hc
  linarith

/-- The image of the correction is exactly the distinguished line. -/
theorem correction_range_eq_span (S : System V) (hφ : S.φ ≠ 0) :
    LinearMap.range S.correction = ℝ ∙ S.e := by
  have heq : S.correction = (LinearMap.toSpanSingleton ℝ V S.e).comp S.φ := by
    ext v
    rfl
  rw [heq, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (LinearMap.surjective hφ)),
    LinearMap.range_toSpanSingleton]

theorem U_sub_identity_range (S : System V)
    (h : Function.Surjective (fun v : V => v + S.X v)) :
    LinearMap.range (S.U.toLinearMap - LinearMap.id) = ℝ ∙ S.e := by
  have heq : S.U.toLinearMap - LinearMap.id = S.correction := by
    ext v
    simp
  rw [heq]
  exact correction_range_eq_span S (correctionFunctional_ne_zero_of_shift_add_surjective S h)

/-- The paper's `rank(U - I) = 1`, without requiring finite dimension of `V`. -/
theorem U_sub_identity_finrank (S : System V)
    (h : Function.Surjective (fun v : V => v + S.X v)) :
    Module.finrank ℝ (LinearMap.range (S.U.toLinearMap - LinearMap.id)) = 1 := by
  rw [U_sub_identity_range S h]
  exact finrank_span_singleton (distinguished_ne_zero S)

theorem Standing.U_sub_identity_finrank {S : System V} (h : Standing S) :
    Module.finrank ℝ (LinearMap.range (S.U.toLinearMap - LinearMap.id)) = 1 :=
  HGM.Reversible.U_sub_identity_finrank S h.shift_add_bijective.2

end HGM.Reversible
