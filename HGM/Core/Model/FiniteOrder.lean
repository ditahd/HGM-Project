import HGM.Core.Model.RepeatedRoots
import HGM.Core.Reversible.CoupledPolynomial
import HGM.Core.FreeGroups.PingPongCanonical
import HGM.Core.LinearAlgebra.SignedPowers
import HGM.Core.Reversible.FiniteSpectrum
import HGM.Core.Blocks.Spectrum
import HGM.Core.Signature.CyclotomicCore
import HGM.Core.Reversible.FiniteOrderExample

/-! # Finite order in the actual cyclic sequence model

The finite-order criterion concerns the canonical operators themselves.
Cyclicity identifies their minimal polynomials with the spectral data;
the polynomial criterion then detects both repeated roots and roots of unity.
-/

noncomputable section
open Polynomial

namespace HGM.FiniteSpectrum

/-- All complex roots are roots of unity, with arbitrary positive orders. -/
def RootUnityRoots (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, aeval z p = 0 → IsOfFinOrder z

theorem RootUnityRoots.mul {p q : ℝ[X]} (hp : RootUnityRoots p)
    (hq : RootUnityRoots q) : RootUnityRoots (p * q) := by
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

theorem RootUnityRoots.endpoint_factor {p : ℝ[X]} (hp : RootUnityRoots p)
    (a : ℝ) (ha : IsOfFinOrder (a : ℂ)) (k : ℕ) :
    RootUnityRoots ((X - C a) ^ k * p) := by
  intro z hz
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, mul_eq_zero] at hz
  rcases hz with hz | hz
  · have heq : z = (a : ℂ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
    simpa only [heq] using ha
  · exact hp z hz

/-- A cyclotomic product has roots of unity, without a squarefreeness
assumption and including the empty product. -/
theorem cyclotomicProduct_rootUnityRoots {p : ℝ[X]}
    (hp : CyclotomicCore.CyclotomicProduct p) : RootUnityRoots p := by
  obtain ⟨ms, hms, rfl⟩ := hp
  induction ms with
  | nil => intro z hz; simp at hz
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons]
    apply RootUnityRoots.mul
    · intro z hz
      letI : NeZero m := ⟨by have := hms m (by simp); omega⟩
      have hz' : (cyclotomic m ℂ).IsRoot z := by
        simpa only [Polynomial.IsRoot.def, ← map_cyclotomic m (algebraMap ℝ ℂ),
          Polynomial.eval_map, Polynomial.aeval_def] using hz
      exact ((isRoot_cyclotomic_iff (R := ℂ)).mp hz').isOfFinOrder (NeZero.ne m)
    · exact ih (fun k hk => hms k (List.mem_cons_of_mem _ hk))

/-- A nonzero endpoint factor occurs simply in a finite-order spectrum. -/
theorem endpoint_factor_iff (p : ℝ[X]) (a : ℝ) (ha : IsOfFinOrder (a : ℂ))
    (hpa : p.eval a ≠ 0) (k : ℕ) (hk : 0 < k) :
    (Squarefree ((X - C a) ^ k * p) ∧ RootUnityRoots ((X - C a) ^ k * p)) ↔
      k = 1 ∧ Squarefree p ∧ RootUnityRoots p := by
  constructor
  · rintro ⟨hsq, hr⟩
    have hk01 := hsq.of_mul_left.eq_zero_or_one_of_pow_of_not_isUnit
      (not_isUnit_X_sub_C a)
    refine ⟨hk01.resolve_left (Nat.ne_of_gt hk), hsq.of_mul_right, ?_⟩
    intro z hz
    apply hr z
    simp only [map_mul, hz, mul_zero]
  · rintro ⟨rfl, hsq, hr⟩
    rw [pow_one]
    have hcop : IsCoprime (X - C a) p :=
      (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
        (by
          intro hd
          exact hpa (eval_eq_zero_of_dvd_of_eval_eq_zero hd (by simp)))
    refine ⟨(separable_X_sub_C.mul
      (PerfectField.separable_iff_squarefree.mpr hsq) hcop).squarefree, ?_⟩
    intro z hz
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · have heq : z = (a : ℂ) := by
        simpa only [map_sub, aeval_X, aeval_C, sub_eq_zero] using hz
      simpa only [heq] using ha
    · exact hr z hz

section Automorphism

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The minimal polynomial detects a specified period of an automorphism. -/
theorem pow_eq_one_iff_minpoly_dvd (M : V ≃ₗ[ℝ] V) (n : ℕ) :
    M ^ n = 1 ↔ minpoly ℝ M.toLinearMap ∣ (X ^ n - 1 : ℝ[X]) := by
  rw [minpoly.dvd_iff]
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
  constructor
  · intro h
    exact (SignedPowers.toLinearMap_pow M n).symm.trans
      (congrArg LinearEquiv.toLinearMap h)
  · intro h
    apply LinearEquiv.toLinearMap_injective
    exact (SignedPowers.toLinearMap_pow M n).trans h

end Automorphism
end HGM.FiniteSpectrum

namespace HGM.Triple

open FiniteSpectrum

theorem model_A_pow_eq_one_iff (T : Triple) (n : ℕ) :
    T.system.A ^ n = 1 ↔ T.f ∣ (X ^ n - 1 : ℝ[X]) := by
  rw [pow_eq_one_iff_minpoly_dvd, T.model_A_minpoly]

theorem model_B_pow_eq_one_iff (T : Triple) (n : ℕ) :
    T.system.B ^ n = 1 ↔ T.g ∣ (X ^ n - 1 : ℝ[X]) := by
  rw [pow_eq_one_iff_minpoly_dvd, T.model_B_minpoly]

/-- A true spectral criterion for finite order of the actual canonical `A`. -/
theorem model_A_finite_order_iff_spectrum (T : Triple) :
    IsOfFinOrder T.system.A ↔ Squarefree T.f ∧ RootUnityRoots T.f := by
  simp only [isOfFinOrder_iff_pow_eq_one, T.model_A_pow_eq_one_iff]
  exact exists_positive_power_divisor_iff T.f T.f_monic

/-- A true spectral criterion for finite order of the actual canonical `B`. -/
theorem model_B_finite_order_iff_spectrum (T : Triple) :
    IsOfFinOrder T.system.B ↔ Squarefree T.g ∧ RootUnityRoots T.g := by
  simp only [isOfFinOrder_iff_pow_eq_one, T.model_B_pow_eq_one_iff]
  exact exists_positive_power_divisor_iff T.g T.g_monic

/-- The repeated fixed root is the only extra obstruction for `A`. -/
theorem model_A_finite_order_iff (T : Triple) :
    IsOfFinOrder T.system.A ↔
      T.kappa1 = 1 ∧ Squarefree T.p.poly ∧ RootUnityRoots T.p.poly := by
  rw [T.model_A_finite_order_iff_spectrum]
  exact endpoint_factor_iff T.p.poly 1 IsOfFinOrder.one
    T.p.at_one_ne_zero T.kappa1 T.kappa1_pos

/-- The manuscript's finite-order criterion for an odd admissible shift. -/
theorem odd_X_finite_order_iff (T : Triple) (hodd : Odd T.d) :
    IsOfFinOrder T.system.X ↔
      T.kappa2 = 1 ∧ Squarefree T.q.poly ∧ RootUnityRoots T.q.poly := by
  rw [← PingPong.B_finite_order_iff_X T.system, T.model_B_finite_order_iff_spectrum]
  have hneg : IsOfFinOrder ((-1 : ℝ) : ℂ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
  simpa only [C_neg, C_1, sub_neg_eq_add] using
    endpoint_factor_iff T.q.poly (-1) hneg T.q.at_neg_one_ne_zero
      T.kappa2 (T.admissible_of_odd_dimension hodd)

/-- The cyclic unsigned shift has the advertised monic spectral polynomial. -/
theorem model_X_minpoly (T : Triple) :
    minpoly ℝ T.system.X.toLinearMap = T.shiftPolynomial := by
  rw [Companion.minpoly_eq_charpoly_of_cyclic _ T.e T.model_cyclic_X,
    T.model_X_charpoly]

/-- An antiperiod gives the exact polynomial divisibility stated in the
description of phased bases. -/
theorem base_antiperiod_polynomial_dvd (T : Triple) (hbase : T.Base) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) :
    T.q.poly.comp (-X) ∣ (X ^ n + 1 : ℝ[X]) := by
  have hd : T.shiftPolynomial ∣ (X ^ n + 1 : ℝ[X]) := by
    rw [← T.model_X_minpoly, minpoly.dvd_iff]
    simp only [map_add, map_pow, aeval_X, map_one]
    change T.system.X.toLinearMap ^ n + LinearMap.id = 0
    rw [ha, neg_add_cancel]
  have hk : T.kappa2 = 0 := hbase
  have hdelta : T.delta = T.q.poly.comp (-X) := by
    simp only [delta, g, hk, pow_zero, one_mul]
  apply dvd_trans (b := T.shiftPolynomial) _ hd
  rw [shiftPolynomial, hdelta]
  exact dvd_mul_left _ _

/-- Every base antiperiod forces simple roots of unity in the actual defect. -/
theorem base_antiperiod_spectrum (T : Triple) (hbase : T.Base) {n : ℕ} (hn : 0 < n)
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) :
    Squarefree T.q.poly ∧ RootUnityRoots T.q.poly := by
  have hXa := SignedPowers.pow_eq_neg_of_linearMap T.system.X ha
  have hX : IsOfFinOrder T.system.X := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n * 2, by omega, ?_⟩
    rw [pow_mul, hXa, SignedPowers.negEquiv_sq]
  have hs := T.model_B_finite_order_iff_spectrum.mp
    ((PingPong.B_finite_order_iff_X T.system).mpr hX)
  have hk : T.kappa2 = 0 := hbase
  simpa only [g, hk, pow_zero, one_mul] using hs

/-- In a root-of-unity hyperbolic block, separation forces both repeated
endpoint roots. This is the necessity statement before `prop:separating`. -/
theorem separated_odd_paired_block_codefects (T : Triple)
    (hblock : Blocks.IsHyperbolicBlock T)
    (hp : RootUnityRoots T.p.poly) (hq : RootUnityRoots T.q.poly)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hs : C.Separated) :
    T.kappa1 = 3 ∧ T.kappa2 = 3 := by
  have hf : RootUnityRoots T.f :=
    hp.endpoint_factor 1 IsOfFinOrder.one T.kappa1
  have hg : RootUnityRoots T.g := by
    have hneg : IsOfFinOrder ((-1 : ℝ) : ℂ) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
    simpa only [C_neg, C_1, sub_neg_eq_add] using hq.endpoint_factor (-1) hneg T.kappa2
  rcases hblock.endpointMultiplicities with ⟨h1, h2⟩
  constructor
  · rcases h1 with h1 | h1
    · have hA : IsOfFinOrder T.system.A := T.model_A_finite_order_iff_spectrum.mpr
        ⟨hblock.squarefree_f_of_kappa1_eq_one h1, hf⟩
      exact False.elim (T.finite_order_A_no_separated_odd_paired hblock.dimension_ge_three
        hblock.dimension_odd hA C hs)
    · exact h1
  · rcases h2 with h2 | h2
    · have hB : IsOfFinOrder T.system.B := T.model_B_finite_order_iff_spectrum.mpr
        ⟨hblock.squarefree_g_of_kappa2_eq_one h2, hg⟩
      have hX := (PingPong.B_finite_order_iff_X T.system).mp hB
      exact False.elim (T.finite_order_X_no_separated_odd_paired hblock.dimension_odd hX C hs)
    · exact h2

/-- The cyclotomic formulation of the two-endpoint necessity. -/
theorem separated_odd_paired_cyclotomic_block_codefects (T : Triple)
    (hblock : Blocks.IsHyperbolicBlock T)
    (hp : CyclotomicCore.CyclotomicProduct T.p.poly)
    (hq : CyclotomicCore.CyclotomicProduct T.q.poly)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hs : C.Separated) :
    T.kappa1 = 3 ∧ T.kappa2 = 3 :=
  T.separated_odd_paired_block_codefects hblock (cyclotomicProduct_rootUnityRoots hp)
    (cyclotomicProduct_rootUnityRoots hq) C hs

/-- In the actual angle presentation, the necessary endpoints are exactly
`a₁=0` and `bₛ=π`. -/
theorem separated_odd_paired_block_endpoints (T : Triple) {s : ℕ}
    (B : Blocks.AngleBlock s) (hd : T.d = 2 * s + 1) (hf : T.f = B.f) (hg : T.g = B.g)
    (hp : RootUnityRoots T.p.poly) (hq : RootUnityRoots T.q.poly)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hs : C.Separated) :
    B.a B.first = 0 ∧ B.b B.last = Real.pi := by
  have hk := T.separated_odd_paired_block_codefects ⟨s, B, hd, hf, hg⟩ hp hq C hs
  exact ⟨(Blocks.block_kappa1_eq_three_iff B hf).mp hk.1,
    (Blocks.block_kappa2_eq_three_iff B hg).mp hk.2⟩

end HGM.Triple
