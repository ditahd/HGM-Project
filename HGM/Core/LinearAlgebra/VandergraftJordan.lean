import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Minimal-polynomial multiplicity and generalized eigenvector order

These lemmas express maximal Jordan block size without choosing a Jordan basis.
Over any field, the multiplicity of `μ` in the minimal polynomial is exactly the
least exponent which annihilates the maximal generalized `μ`-eigenspace.

The analytic comparison of growth rates for cone-preserving maps is separate.
-/

noncomputable section

namespace HGM.Core.VandergraftJordan

open Polynomial Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coprime polynomials cannot both annihilate a nonzero vector. -/
theorem eq_zero_of_coprime_aeval_apply_eq_zero (T : Module.End K V)
    {p q : K[X]} (hpq : IsCoprime p q) {v : V}
    (hp : aeval T p v = 0) (hq : aeval T q v = 0) : v = 0 := by
  obtain ⟨a, b, hab⟩ := hpq
  have h := congrArg (fun f : Module.End K V => f v) (congrArg (aeval T) hab)
  simpa only [map_add, map_mul, map_one, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.one_apply, hp, hq, map_zero, zero_add] using h.symm

section FiniteDimensional

variable [FiniteDimensional K V]

/-- The multiplicity in the minimal polynomial annihilates every generalized
eigenvector, including vectors presented with a larger exponent. -/
theorem pow_rootMultiplicity_apply_eq_zero (T : Module.End K V) (μ : K)
    {v : V} (hv : v ∈ T.maxGenEigenspace μ) :
    ((T - μ • 1) ^ (minpoly K T).rootMultiplicity μ) v = 0 := by
  obtain ⟨n, hn⟩ := Module.End.mem_genEigenspace_top.mp hv
  change ((T - μ • 1) ^ n) v = 0 at hn
  have hp : minpoly K T ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  obtain ⟨q, hq, hqμ⟩ :=
    (minpoly K T).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp μ
  let m := (minpoly K T).rootMultiplicity μ
  let y := ((T - μ • 1) ^ m) v
  have hyn : ((T - μ • 1) ^ n) y = 0 := by
    dsimp [y]
    rw [← Module.End.mul_apply, ← pow_add, Nat.add_comm, pow_add,
      Module.End.mul_apply, hn, map_zero]
  have hyq : aeval T q y = 0 := by
    have he : aeval T (q * (X - C μ) ^ m) = 0 := by
      rw [mul_comm, ← hq]
      exact minpoly.aeval K T
    have h := congrArg (fun f : Module.End K V => f v) he
    simpa only [map_mul, map_pow, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.zero_apply,
      y] using h
  have hcop : IsCoprime ((X - C μ : K[X]) ^ n) q :=
    ((irreducible_X_sub_C μ).isCoprime_or_dvd q).resolve_right hqμ |>.pow_left
  exact eq_zero_of_coprime_aeval_apply_eq_zero T hcop
    (by simpa only [map_pow, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one] using hyn) hyq

/-- The maximal generalized eigenspace stabilizes at the root multiplicity
of the minimal polynomial. No splitting hypothesis is needed. -/
theorem maxGenEigenspace_eq_genEigenspace_rootMultiplicity
    (T : Module.End K V) (μ : K) :
    T.maxGenEigenspace μ =
      T.genEigenspace μ ((minpoly K T).rootMultiplicity μ) := by
  apply le_antisymm
  · intro v hv
    exact Module.End.mem_genEigenspace_nat.mpr (pow_rootMultiplicity_apply_eq_zero T μ hv)
  · exact T.genEigenspace_le_maximal μ _

/-- An exponent kills the entire generalized `μ`-eigenspace exactly when it
is at least the multiplicity of `μ` in the minimal polynomial. This is the
coordinate-free characterization of maximal Jordan block size. -/
theorem rootMultiplicity_le_iff_pow_eq_zero_on_maxGenEigenspace
    (T : Module.End K V) (μ : K) (k : ℕ) :
    (minpoly K T).rootMultiplicity μ ≤ k ↔
      ∀ v ∈ T.maxGenEigenspace μ, ((T - μ • 1) ^ k) v = 0 := by
  constructor
  · intro hk v hv
    have hv' : v ∈ T.genEigenspace μ ((minpoly K T).rootMultiplicity μ) :=
      maxGenEigenspace_eq_genEigenspace_rootMultiplicity T μ ▸ hv
    exact Module.End.mem_genEigenspace_nat.mp
      ((T.genEigenspace μ).monotone (by simpa using hk) hv')
  · intro hk
    have hp : minpoly K T ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
    obtain ⟨q, hq, hqμ⟩ :=
      (minpoly K T).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp μ
    let m := (minpoly K T).rootMultiplicity μ
    have hkill : aeval T ((X - C μ) ^ k * q) = 0 := by
      ext v
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.zero_apply]
      apply hk
      apply Module.End.mem_genEigenspace_top.mpr
      refine ⟨m, ?_⟩
      change ((T - μ • 1) ^ m) (aeval T q v) = 0
      have he : aeval T ((X - C μ) ^ m * q) = 0 := by
        rw [← hq]
        exact minpoly.aeval K T
      simpa only [map_mul, map_pow, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.zero_apply] using
        congrArg (fun f : Module.End K V => f v) he
    have hdvd := minpoly.dvd K T hkill
    have hqne : q ≠ 0 := by rintro rfl; simp at hqμ
    have hmult : ((X - C μ) ^ k * q).rootMultiplicity μ = k := by
      rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow hqne,
        rootMultiplicity_eq_zero (fun hr => hqμ (dvd_iff_isRoot.mpr hr)), zero_add]
    exact hmult ▸ rootMultiplicity_le_rootMultiplicity_of_dvd
      (mul_ne_zero (pow_ne_zero _ (monic_X_sub_C μ).ne_zero) hqne) hdvd μ

/-- Below the minimal-polynomial multiplicity there is a generalized
eigenvector on which the corresponding power is nonzero. -/
theorem exists_pow_apply_ne_zero_of_lt_rootMultiplicity
    (T : Module.End K V) (μ : K) {k : ℕ}
    (hk : k < (minpoly K T).rootMultiplicity μ) :
    ∃ v ∈ T.maxGenEigenspace μ, ((T - μ • 1) ^ k) v ≠ 0 := by
  by_contra! h
  exact hk.not_ge
    ((rootMultiplicity_le_iff_pow_eq_zero_on_maxGenEigenspace T μ k).mpr h)

/-- Every positive minimal-polynomial multiplicity is realized by a chain
of exactly that length. This supplies the vector used for polynomial lower
bounds on powers of an operator. -/
theorem exists_exact_order_vector (T : Module.End K V) (μ : K)
    (hm : 0 < (minpoly K T).rootMultiplicity μ) :
    ∃ v : V,
      ((T - μ • 1) ^ (minpoly K T).rootMultiplicity μ) v = 0 ∧
      ((T - μ • 1) ^ ((minpoly K T).rootMultiplicity μ - 1)) v ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := exists_pow_apply_ne_zero_of_lt_rootMultiplicity T μ
    (Nat.sub_lt hm (by decide : 0 < 1))
  exact ⟨v, pow_rootMultiplicity_apply_eq_zero T μ hv, hne⟩

end FiniteDimensional

/-- The binomial expansion of powers along a generalized eigenvector,
written directly in the ambient vector space. -/
theorem pow_apply_eq_sum (T : Module.End K V) (μ : K) (v : V) (n : ℕ) :
    (T ^ n) v = ∑ i ∈ Finset.range (n + 1),
      n.choose i • (μ ^ (n - i) • ((T - μ • 1) ^ i) v) := by
  have hcomm : Commute (T - μ • 1) (μ • (1 : Module.End K V)) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (Algebra.commute_algebraMap_right μ (T - μ • 1))
  have hT : T = (T - μ • 1) + μ • 1 := (sub_add_cancel T _).symm
  conv_lhs => rw [hT, hcomm.add_pow']
  rw [LinearMap.coe_sum, Finset.sum_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [LinearMap.smul_apply, smul_pow, one_pow,
    Module.End.mul_apply, Module.End.one_apply, map_smul]

/-- A vector killed by the `m`th shifted power has a binomial expansion
with at most `m` terms. The endpoint hypothesis merely permits writing the
fixed range `m`; it has no spectral content. -/
theorem pow_apply_eq_sum_of_pow_eq_zero (T : Module.End K V) (μ : K)
    {v : V} {m : ℕ} (hv : ((T - μ • 1) ^ m) v = 0)
    {n : ℕ} (hmn : m ≤ n + 1) :
    (T ^ n) v = ∑ i ∈ Finset.range m,
      n.choose i • (μ ^ (n - i) • ((T - μ • 1) ^ i) v) := by
  rw [pow_apply_eq_sum T μ v n]
  symm
  apply Finset.sum_subset (Finset.range_mono hmn)
  intro i hi him
  have hmi : m ≤ i := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using him)
  rw [Module.End.pow_map_zero_of_le hmi hv, smul_zero, smul_zero]

end HGM.Core.VandergraftJordan
