import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import HGM.Lorentzian.Vertical.Projection
import HGM.Lorentzian.Vertical.SphereIdentity

/-!
# Vertical displacement and the sphere vector

The transverse component of the second difference is in the image of
`R - I`. If the difference is fixed, this component vanishes by orthogonality.
Its first coordinate therefore measures the fixed component of the displacement.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalSphereIdentity

variable {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (β : EuclideanSpace ℝ (Fin N))

private theorem transverse_aeval (w : HatR N) (hw : w.2.2 = 0) (p : ℝ[X]) :
    (aeval (XHatR R hR β).toLinearMap p w).2 = (aeval R.toLinearMap p w.2.1, 0) := by
  let L := (XHatR R hR β).toLinearMap
  change (aeval L p w).2 = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial k c =>
    have hp (i : ℕ) : ((L ^ i) w).2 = ((R.toLinearMap ^ i) w.2.1, 0) := by
      induction i with
      | zero => simpa using (Prod.ext rfl hw : w.2 = (w.2.1, 0))
      | succ i ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change (R ((L ^ i) w).2.1 + ((L ^ i) w).2.2 • β, ((L ^ i) w).2.2) = _
        simp [ih]
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hp]

/-- Compute the two coordinates left by a polynomial-weighted second difference. -/
theorem second_difference (p : ℝ[X]) :
    let y := aeval R.toLinearMap p β
    aeval (XHatR R hR β).toLinearMap ((X - 1) ^ 2 * p) (eHatR N) =
      (2 * inner ℝ β (R y), R y - y, 0) := by
  let L := (XHatR R hR β).toLinearMap
  let w := L (eHatR N) - eHatR N
  have hw : w.2 = (β, 0) := by simp [w, L, XHatR, eHatR]
  let z := aeval L p w
  have hz : z.2 = (aeval R.toLinearMap p β, 0) := by
    simpa only [hw] using transverse_aeval R hR β w (by rw [hw]) p
  have hp : (X - 1) ^ 2 * p = (X - 1) * (p * (X - 1)) := by ring
  rw [hp, map_mul, map_mul, map_sub, aeval_X, map_one, Module.End.mul_apply,
    Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sub_apply,
    Module.End.one_apply]
  change XHatR R hR β z - z = _
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [XHatR, hz]

/-- A fixed second difference lies on the cusp line. Its scalar depends only on
the orthogonal projection of the translation onto the fixed space of R. -/
theorem fixed_second_difference (p : ℝ[X])
    (hf : let v := aeval (XHatR R hR β).toLinearMap ((X - 1) ^ 2 * p) (eHatR N)
          XHatR R hR β v = v) :
    aeval (XHatR R hR β).toLinearMap ((X - 1) ^ 2 * p) (eHatR N) =
      (‖fixedProjection R β‖ ^ 2 * p.eval 1) • ((2, 0, 0) : HatR N) := by
  let y := aeval R.toLinearMap p β
  rw [second_difference] at hf ⊢
  have hd : R (R y - y) = R y - y := by
    have hv := congrArg (fun v : HatR N => v.2.1) hf
    change R (R y - y) + (0 : ℝ) • β = R y - y at hv
    simpa using hv
  have hy : R y = y := by
    have he := hR y (R y - y)
    rw [hd] at he
    have hz : inner ℝ (R y - y) (R y - y) = 0 := by rw [inner_sub_left, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  change (2 * inner ℝ β (R y), R y - y, 0) = _
  rw [hy, sub_self, real_inner_comm y β, inner_aeval_fixed R hR β p hy]
  simp [mul_comm]

variable (T : HGM.Triple) (P₀ Q₀ : ℤ[X])
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) (hodd : Odd T.d)
    (hann : aeval (XHatR R hR β).toLinearMap (charpolyX T) (eHatR N) = 0)
    (hmom : ∀ n : ℕ, Q2R N (eHatR N) ((XHatR R hR β ^ n) (eHatR N)) =
      PowerSeries.coeff n (1 + T.functionSeries))

include h hodd hann hmom

/-- The fixed component and the derivative normalization in Lemma 10.1(c).
Only the realization's annihilator and forward moments are needed. -/
theorem vertical_fixed_projection :
    Q₀.derivative.eval (-1) ≠ 0 ∧
    ‖fixedProjection R β‖ ^ 2 * (↑(Q₀.derivative.eval (-1)) : ℝ) =
      -4 * (↑(P₀.eval (-1)) : ℝ) ∧
    ‖fixedProjection R β‖ ^ 2 * (↑((sphereCore Q₀).eval 1) : ℝ) =
      2 * (↑(P₀.eval (-1)) : ℝ) ∧
    aeval (XHatR R hR β).toLinearMap ((spherePolynomial Q₀).map (Int.castRingHom ℝ))
      (eHatR N) =
      (‖fixedProjection R β‖ ^ 2 * (↑((sphereCore Q₀).eval 1) : ℝ)) • ((2, 0, 0) : HatR N) := by
  obtain ⟨hfix, hpair⟩ := sphere_root_pairing T P₀ Q₀ h hodd (XHatR R hR β) (Q2R N)
    (eHatR N) (XHatR_isom R hR β) hann hmom
  let p := (sphereCore Q₀).map (Int.castRingHom ℝ)
  have hk : (spherePolynomial Q₀).map (Int.castRingHom ℝ) = (X - 1) ^ 2 * p := by
    simp [spherePolynomial, p]
  have hp : p.eval 1 = (↑((sphereCore Q₀).eval 1) : ℝ) := by
    simp [p]
  rw [hk] at hfix
  have hv := fixed_second_difference R hR β p hfix
  rw [← hk, hp] at hv
  rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at hpair
  have hce : Q2R N (2, 0, 0) (eHatR N) = 1 := by simp [Q2R_apply, eHatR]
  rw [hce, mul_one] at hpair
  have hd : 2 * (↑((sphereCore Q₀).eval 1) : ℝ) = -(↑(Q₀.derivative.eval (-1)) : ℝ) := by
    exact_mod_cast sphereCore_eval_one T P₀ Q₀ h hodd
  have he : ‖fixedProjection R β‖ ^ 2 * (↑(Q₀.derivative.eval (-1)) : ℝ) =
      -4 * (↑(P₀.eval (-1)) : ℝ) := by
    linear_combination ‖fixedProjection R β‖ ^ 2 * hd - 2 * hpair
  refine ⟨?_, he, hpair, hv⟩
  intro hz
  rw [hz, Int.cast_zero, mul_zero] at he
  exact T.f_eval_neg_one_ne_zero (by linarith [neg_eval_f T P₀ Q₀ h])

/-- The sphere vector identity directly in the ambient half-space model. -/
theorem ambient_sphere_id :
    aeval (XHatR R hR β).toLinearMap ((spherePolynomial Q₀).map (Int.castRingHom ℝ))
      (eHatR N) = (2 * (↑(P₀.eval (-1)) : ℝ)) • ((2, 0, 0) : HatR N) := by
  obtain ⟨_, _, hscalar, hv⟩ := vertical_fixed_projection R hR β T P₀ Q₀ h hodd hann hmom
  rw [hv, hscalar]

end HGM.Lorentzian.VerticalSphereIdentity
