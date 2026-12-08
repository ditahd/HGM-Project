import HGM.Lorentzian.Vertical.SpherePolynomial

/-!
# The algebraic sphere-root criterion

A fixed vector on the cyclic subspace is determined by its pairing with the basepoint.
To normalize the polynomial vector, pair it with a sufficiently late orbit vector.
Invariance then gives a convolution with the forward moments. Its generating series
has denominator `1 - X`, so its late coefficients equal the numerator at one.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalSphereIdentity

/-- If the first difference of a series is polynomial, the eventual coefficient
is the value of that polynomial at one. -/
private theorem eventual_coeff (F : PowerSeries ℝ) (p : ℝ[X])
    (h : (1 - PowerSeries.X) * F = (p : PowerSeries ℝ))
    (n : ℕ) (hn : p.natDegree ≤ n) : PowerSeries.coeff n F = p.eval 1 := by
  have hs (m : ℕ) : PowerSeries.coeff m F = ∑ j ∈ Finset.range (m + 1), p.coeff j := by
    induction m with
    | zero =>
      have h₀ := congrArg PowerSeries.constantCoeff h
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h₀
    | succ m ih =>
      have hd := congrArg (PowerSeries.coeff (m + 1)) h
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe] at hd
      rw [Finset.sum_range_succ, ← ih]
      linarith
  rw [hs, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : V ≃ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V) (e c : V)

private theorem fixed_pairing (hisom : ∀ u v, B (X u) (X v) = B u v)
    {u : V} (hu : X u = u) (n : ℕ) : B u ((X ^ n) e) = B u e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ← hu, hisom, ih, hu]

/-- Inside the nondegenerate orbit span the fixed space is precisely the cusp line,
with the scalar read off by pairing against the basepoint. -/
theorem fixed_iff (hisom : ∀ u v, B (X u) (X v) = B u v)
    (hc : X c = c) (hce : B c e = 1)
    (hsep : ∀ v ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e),
      (∀ n : ℕ, B v ((X ^ n) e) = 0) → v = 0)
    (hcmem : c ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e))
    (u : V) (humem : u ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e)) :
    X u = u ↔ u = B u e • c := by
  constructor
  · intro hu
    apply sub_eq_zero.mp
    apply hsep _ (Submodule.sub_mem _ humem (Submodule.smul_mem _ _ hcmem))
    intro n
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      fixed_pairing X B e hisom hu, fixed_pairing X B e hisom hc, hce,
      smul_eq_mul, mul_one, sub_self]
  · intro hu
    rw [hu, map_smul, hc]

private theorem pairing_as_coeff (hisom : ∀ u v, B (X u) (X v) = B u v)
    (F : PowerSeries ℝ) (hmom : ∀ n : ℕ, B e ((X ^ n) e) = PowerSeries.coeff n F)
    (k : ℝ[X]) (n : ℕ) (hn : k.natDegree ≤ n) :
    B (aeval X.toLinearMap k e) ((X ^ n) e) =
      PowerSeries.coeff n ((k : PowerSeries ℝ) * F) := by
  have hp (i : ℕ) (u v : V) : B ((X ^ i) u) ((X ^ i) v) = B u v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hisom, ih]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hn), LinearMap.coe_sum, Finset.sum_apply,
    map_sum, LinearMap.coe_sum, Finset.sum_apply, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hni : i + (n - i) = n := by have := Finset.mem_range.mp hi; omega
  have horb : (X ^ n) e = (X ^ i) ((X ^ (n - i)) e) := by
    rw [← LinearEquiv.mul_apply, ← pow_add, hni]
  simp only [LinearMap.smul_apply, linearEquiv_toLinearMap_pow_apply, map_smul,
    smul_eq_mul, Polynomial.coeff_coe, horb, hp, hmom]

/-- For any odd shift polynomial divisible by `X - 1`, its quotient produces
a fixed vector whose pairing with the basepoint is `-f(-1)`. -/
theorem fixed_quotient_pairing (T : HGM.Triple) (hodd : Odd T.d)
    (k : ℝ[X]) (hk : charpolyX T = (Polynomial.X - 1) * k)
    (hisom : ∀ u v, B (X u) (X v) = B u v)
    (hann : aeval X.toLinearMap (charpolyX T) e = 0)
    (hmom : ∀ n : ℕ, B e ((X ^ n) e) = PowerSeries.coeff n (1 + T.functionSeries)) :
    X (aeval X.toLinearMap k e) = aeval X.toLinearMap k e ∧
      B (aeval X.toLinearMap k e) e = -T.f.eval (-1) := by
  have hu : X (aeval X.toLinearMap k e) = aeval X.toLinearMap k e := by
    rw [hk, map_mul, map_sub, aeval_X, map_one, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hann
    exact hann
  refine ⟨hu, ?_⟩
  have hd : T.delta = (1 - Polynomial.X) * k := by
    rw [charpolyX] at hk
    linear_combination -hk
  let p := T.delta - T.f.comp (-Polynomial.X)
  have hν : T.nu = -1 := hodd.neg_one_pow
  have hw : (T.delta : PowerSeries ℝ) * T.functionSeries =
      ((-T.f.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ) := by
    rw [HGM.Triple.functionSeries, mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp),
      mul_one, hν, map_neg, map_one, neg_one_mul]
  have hdiff : (1 - PowerSeries.X) * ((k : PowerSeries ℝ) * (1 + T.functionSeries)) =
      (p : PowerSeries ℝ) := by
    have hds := congrArg (fun q : ℝ[X] => (q : PowerSeries ℝ)) hd
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X] at hds
    rw [← mul_assoc, ← hds, mul_add, mul_one, hw]
    simp only [p, sub_eq_add_neg, Polynomial.coe_add]
  let n := max k.natDegree p.natDegree
  rw [← fixed_pairing X B e hisom hu n, pairing_as_coeff X B e hisom _ hmom k n
    (le_max_left _ _), eventual_coeff _ p hdiff n (le_max_right _ _)]
  simp [p, hd, Polynomial.eval_comp]

/-- The quotient identity on the vertical cyclic subspace. -/
theorem fixed_quotient_id (T : HGM.Triple) (hodd : Odd T.d)
    (k : ℝ[X]) (hk : charpolyX T = (Polynomial.X - 1) * k)
    (hisom : ∀ u v, B (X u) (X v) = B u v)
    (hann : aeval X.toLinearMap (charpolyX T) e = 0)
    (hmom : ∀ n : ℕ, B e ((X ^ n) e) = PowerSeries.coeff n (1 + T.functionSeries))
    (hc : X c = c) (hce : B c e = 1)
    (hsep : ∀ v ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e),
      (∀ n : ℕ, B v ((X ^ n) e) = 0) → v = 0)
    (hcmem : c ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e)) :
    aeval X.toLinearMap k e = (-T.f.eval (-1)) • c := by
  obtain ⟨hu, hpair⟩ := fixed_quotient_pairing X B e T hodd k hk hisom hann hmom
  have humem : aeval X.toLinearMap k e ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self k.natDegree), LinearMap.coe_sum, Finset.sum_apply]
    simp only [LinearMap.smul_apply, linearEquiv_toLinearMap_pow_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hpair]
  exact (fixed_iff X B e c hisom hc hce hsep hcmem _ humem).mp hu

/-- Evaluation of the first endpoint surgery equation at minus one. -/
theorem neg_eval_f (T : HGM.Triple) (P₀ Q₀ : ℤ[X])
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) :
    -T.f.eval (-1) = 2 * (↑(P₀.eval (-1)) : ℝ) := by
  have hcast : (P₀.map (Int.castRingHom ℝ)).eval (-1) = (↑(P₀.eval (-1)) : ℝ) := by
    simpa using Polynomial.eval_map_apply (p := P₀) (Int.castRingHom ℝ) (-1 : ℤ)
  rw [h.1, eval_mul, eval_sub, eval_X, eval_one, hcast]
  ring

/-- The sphere polynomial produces a fixed vector with the indicated pairing,
even before a cusp vector has been chosen. -/
theorem sphere_root_pairing (T : HGM.Triple) (P₀ Q₀ : ℤ[X])
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) (hodd : Odd T.d)
    (X : V ≃ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V) (e : V)
    (hisom : ∀ u v, B (X u) (X v) = B u v)
    (hann : aeval X.toLinearMap (charpolyX T) e = 0)
    (hmom : ∀ n : ℕ, B e ((X ^ n) e) = PowerSeries.coeff n (1 + T.functionSeries)) :
    let v := aeval X.toLinearMap ((spherePolynomial Q₀).map (Int.castRingHom ℝ)) e
    X v = v ∧ B v e = 2 * (↑(P₀.eval (-1)) : ℝ) := by
  rw [← neg_eval_f T P₀ Q₀ h]
  exact fixed_quotient_pairing X B e T hodd _ (charpolyX_eq_sphere T P₀ Q₀ h hodd)
    hisom hann hmom

/-- Lemma 10.1(c) for vertical endpoint surgery. -/
theorem sphere_root_id (T : HGM.Triple) (P₀ Q₀ : ℤ[X])
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) (hodd : Odd T.d)
    (X : V ≃ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V) (e c : V)
    (hisom : ∀ u v, B (X u) (X v) = B u v)
    (hann : aeval X.toLinearMap (charpolyX T) e = 0)
    (hmom : ∀ n : ℕ, B e ((X ^ n) e) = PowerSeries.coeff n (1 + T.functionSeries))
    (hc : X c = c) (hce : B c e = 1)
    (hsep : ∀ v ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e),
      (∀ n : ℕ, B v ((X ^ n) e) = 0) → v = 0)
    (hcmem : c ∈ Submodule.span ℝ (Set.range fun i : ℕ => (X ^ i) e)) :
    aeval X.toLinearMap ((spherePolynomial Q₀).map (Int.castRingHom ℝ)) e =
      (2 * (↑(P₀.eval (-1)) : ℝ)) • c := by
  rw [← neg_eval_f T P₀ Q₀ h]
  exact fixed_quotient_id X B e c T hodd _ (charpolyX_eq_sphere T P₀ Q₀ h hodd)
    hisom hann hmom hc hce hsep hcmem

end HGM.Lorentzian.VerticalSphereIdentity
