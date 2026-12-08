import HGM.Lorentzian.Vertical.SphereIdentity
import HGM.Lorentzian.Vertical.OrbitLattice

/-!
# The normalized cusp in the canonical cyclic model

The sphere polynomial produces a fixed vector in the image of the shift minus
the identity. This image is orthogonal to every fixed vector, giving nullity
without any geometric realization.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.CanonicalCusp

open VerticalSphereIdentity VerticalOrbitLattice

/-- Lemma 10.1(c) in the canonical model. Odd dimension and vertical endpoint
surgery suffice to construct the unique normalized fixed vector. -/
theorem canonical_cusp (T : HGM.Triple) (P₀ Q₀ : ℤ[X])
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) (hodd : Odd T.d) :
    ∃ c : T.ModelSpace, T.system.X c = c ∧ T.orthogonalForm c T.e = 1 ∧
      T.orthogonalForm c c = 0 ∧
      (∀ u, T.system.X u = u → T.orthogonalForm u T.e = 1 → u = c) ∧
      aeval T.system.X.toLinearMap ((spherePolynomial Q₀).map (Int.castRingHom ℝ)) T.e =
        (2 * (↑(P₀.eval (-1)) : ℝ)) • c ∧
      (P₀.eval (-1) = 1 → T.e - (2 : ℝ) • c ∈ orbitLattice T.system.X T.e) := by
  let a := 2 * (↑(P₀.eval (-1)) : ℝ)
  let v := aeval T.system.X.toLinearMap ((spherePolynomial Q₀).map (Int.castRingHom ℝ)) T.e
  have ha : a ≠ 0 := by
    rw [show a = -T.f.eval (-1) from (neg_eval_f T P₀ Q₀ h).symm]
    exact neg_ne_zero.mpr T.f_eval_neg_one_ne_zero
  obtain ⟨hv, hve⟩ : T.system.X v = v ∧ T.orthogonalForm v T.e = a :=
    sphere_root_pairing T P₀ Q₀ h hodd T.system.X T.orthogonalForm T.e T.orthogonalForm_X
      (aeval_charpolyX_eq_zero T T.e) (orthogonalForm_e_X_pow T hodd)
  let c := a⁻¹ • v
  have hc : T.system.X c = c := by simp only [c, map_smul, hv]
  have hce : T.orthogonalForm c T.e = 1 := by
    simp only [c, LinearMap.BilinForm.smul_left, hve, inv_mul_cancel₀ ha]
  have hid : v = a • c := (smul_inv_smul₀ ha v).symm
  refine ⟨c, hc, hce, ?_, ?_, hid, ?_⟩
  · have hdiff (z : T.ModelSpace) : T.orthogonalForm c (T.system.X z - z) = 0 := by
      rw [map_sub, ← hc, T.orthogonalForm_X, hc, sub_self]
    have hcv : T.orthogonalForm c v = 0 := by
      unfold v spherePolynomial
      rw [pow_two, mul_assoc, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_mul, map_sub, aeval_X, map_one, Module.End.mul_apply,
        LinearMap.sub_apply, Module.End.one_apply]
      exact hdiff _
    change T.orthogonalForm c (a⁻¹ • v) = 0
    rw [map_smul, hcv, smul_zero]
  · intro u hu hue
    have hspan : Submodule.span ℝ (Set.range fun i : ℕ => (T.system.X ^ i) T.e) = ⊤ := by
      apply top_unique
      rw [← span_X_orbit_eq_top T]
      exact Submodule.span_mono (fun _ ⟨i, hi⟩ => ⟨i.val, hi⟩)
    have hsep (z : T.ModelSpace) (hz : ∀ n : ℕ, T.orthogonalForm z ((T.system.X ^ n) T.e) = 0) :
        z = 0 := by
      have hzero : T.orthogonalForm z = 0 := by
        apply (orbitBasis T).ext
        intro i
        simp only [orbitBasis_apply, hz, LinearMap.zero_apply]
      exact (orthogonalForm_nondegenerate T).1 z fun w => by rw [hzero, LinearMap.zero_apply]
    have heq := (fixed_iff T.system.X T.orthogonalForm T.e c T.orthogonalForm_X hc hce
      (fun z _ => hsep z) (by rw [hspan]; trivial) u (by rw [hspan]; trivial)).mp hu
    simpa only [hue, one_smul] using heq
  · intro hp
    have ha' : a = 2 := by simp [a, hp]
    rw [ha'] at hid
    rw [← hid]
    exact (orbitLattice T.system.X T.e).sub_mem (base_mem _ _) (aeval_mem _ _ _)

end HGM.Lorentzian.CanonicalCusp
