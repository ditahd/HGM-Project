import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Polynomial.Div

/-!
# Projection onto the fixed space in the sphere-root identity

If a polynomial in an orthogonal transformation sends a vector into the
fixed space, its pairing with that vector is determined by the squared
norm of the fixed projection and the value of the polynomial at 1.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalSphereIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (R : E ≃ₗ[ℝ] E)

/-- The component of β in the 1-eigenspace of R. -/
def fixedProjection (β : E) : E := (LinearMap.ker (R.toLinearMap - 1)).starProjection β

/-- An orthogonal transformation acts by 1 on both sides of the pairing
with a fixed vector. The factor X−1 in p−p(1) therefore contributes zero. -/
theorem inner_aeval_fixed (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (β : E) (p : ℝ[X]) (hfix : R (aeval R.toLinearMap p β) = aeval R.toLinearMap p β) :
    inner ℝ (aeval R.toLinearMap p β) β = ‖fixedProjection R β‖ ^ 2 * p.eval 1 := by
  let K := LinearMap.ker (R.toLinearMap - 1)
  let b := fixedProjection R β
  have hb : b ∈ K := K.starProjection_apply_mem β
  have hRb : R b = b := sub_eq_zero.mp hb
  have hpair (u : E) (hu : u ∈ K) : inner ℝ β u = inner ℝ b u := by
    have hz := Submodule.starProjection_inner_eq_zero β u hu
    rw [inner_sub_left] at hz
    exact sub_eq_zero.mp hz
  have hy : aeval R.toLinearMap p β ∈ K := sub_eq_zero.mpr hfix
  obtain ⟨q, hq⟩ := (X_sub_C_dvd_sub_C_eval : X - C 1 ∣ p - C (p.eval 1))
  have hv := congrArg (fun t : ℝ[X] => aeval R.toLinearMap t β) hq
  simp only [map_sub, aeval_C, map_mul, aeval_X, map_one,
    Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply] at hv
  have ho (u : E) : inner ℝ (R.toLinearMap u) b = inner ℝ u b := by
    simpa only [hRb] using hR u b
  have hz := congrArg (fun u : E => inner ℝ u b) hv
  simp only [inner_sub_left, real_inner_smul_left, ho, sub_self] at hz
  rw [real_inner_comm, hpair _ hy, real_inner_comm, sub_eq_zero.mp hz,
    hpair b hb, real_inner_self_eq_norm_sq, mul_comm]

end HGM.Lorentzian.VerticalSphereIdentity
