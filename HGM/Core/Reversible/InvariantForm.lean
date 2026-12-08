import HGM.Core.Reversible.RankOne
import HGM.Core.Companion.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Group.End

/-!
# The invariant form

This file constructs the form of Proposition `prop:form` from the primitive
rank-one system and cyclicity of its distinguished vector. Laurent polynomials
are represented by their finitely supported coefficient functions on `ℤ`.
-/

noncomputable section

namespace HGM.RankOneSystem

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : HGM.RankOneSystem V)

/-- Evaluation of a Laurent polynomial at `A`, applied to `e`. -/
def orbitMap : (ℤ →₀ ℝ) →ₗ[ℝ] V :=
  Finsupp.linearCombination ℝ (fun n : ℤ => (S.A ^ n) S.e)

 theorem A_zpow_nat_apply (n : ℕ) (v : V) :
    (S.A ^ (n : ℤ)) v = (S.A.toLinearMap ^ n) v := by
  rw [zpow_natCast, LinearEquiv.pow_apply, Module.End.pow_apply]
  rfl

/-- Laurent evaluation at `A` as an endomorphism. -/
def laurentEval : (ℤ →₀ ℝ) →ₗ[ℝ] Module.End ℝ V :=
  Finsupp.linearCombination ℝ (fun n : ℤ => (S.A ^ n).toLinearMap)

/-- Laurent evaluation with the direction of the shift reversed. -/
def reversedLaurentEval : (ℤ →₀ ℝ) →ₗ[ℝ] Module.End ℝ V :=
  Finsupp.linearCombination ℝ (fun n : ℤ => (S.A ^ (-n)).toLinearMap)

/-- Cyclicity in the Laurent-polynomial coordinates used in Proposition `prop:form`. -/
def LaurentCyclic : Prop := Function.Surjective S.orbitMap

 theorem laurentCyclic_of_cyclic (hcyc : HGM.Companion.Cyclic S.A.toLinearMap S.e) :
    S.LaurentCyclic := by
  change Function.Surjective (Finsupp.linearCombination ℝ (fun n : ℤ => (S.A ^ n) S.e))
  rw [← span_range_eq_top_iff_surjective_finsuppLinearCombination]
  apply top_unique
  change Submodule.span ℝ (Set.range (fun n : ℕ => (S.A.toLinearMap ^ n) S.e)) = ⊤ at hcyc
  rw [← hcyc]
  apply Submodule.span_mono
  rintro _ ⟨n, rfl⟩
  exact ⟨(n : ℤ), S.A_zpow_nat_apply n S.e⟩

/-- The proposed pairing before descent through Laurent evaluation. -/
def rawForm : (ℤ →₀ ℝ) →ₗ[ℝ] Module.Dual ℝ V :=
  Finsupp.linearCombination ℝ (fun n : ℤ => S.φ.comp (S.A ^ (-n)).toLinearMap)

@[simp] theorem orbitMap_single (n : ℤ) (a : ℝ) :
    S.orbitMap (Finsupp.single n a) = a • (S.A ^ n) S.e := by
  simp only [orbitMap, Finsupp.linearCombination_single]

@[simp] theorem rawForm_single (n : ℤ) (a : ℝ) (v : V) :
    S.rawForm (Finsupp.single n a) v = a * S.φ ((S.A ^ (-n)) v) := by
  simp only [rawForm, Finsupp.linearCombination_single, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, smul_eq_mul]

 theorem laurentEval_e (p : ℤ →₀ ℝ) : S.laurentEval p S.e = S.orbitMap p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single n a => simp only [laurentEval, Finsupp.linearCombination_single, LinearMap.smul_apply, LinearEquiv.coe_coe, orbitMap_single]

 theorem rawForm_reversed_eval (p : ℤ →₀ ℝ) (v : V) :
    S.rawForm p v = S.φ (S.reversedLaurentEval p v) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single n a => simp only [reversedLaurentEval, Finsupp.linearCombination_single, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul, smul_eq_mul, rawForm_single]

 theorem iota_symm_eq : S.iota.symm = S.iota := by
  ext v
  apply S.iota.injective
  simp only [LinearEquiv.apply_symm_apply, S.iota_involutive]

 theorem iota_A_zpow_iota (n : ℤ) (v : V) :
    S.iota ((S.A ^ n) (S.iota v)) = (S.A ^ (-n)) v := by
  have hinv : S.iota⁻¹ = S.iota := S.iota_symm_eq
  have h : MulAut.conj S.iota S.A = S.A⁻¹ := by
    ext w
    change S.iota (S.A (S.iota.symm w)) = S.A.symm w
    rw [S.iota_symm_eq]
    exact S.iota_A_iota w
  have hn : MulAut.conj S.iota (S.A ^ n) = (S.A⁻¹) ^ n := by
    rw [map_zpow, h]
  have hh := congrArg (fun f : V ≃ₗ[ℝ] V => f v) hn
  simpa only [MulAut.conj_apply, LinearEquiv.mul_apply, hinv, inv_zpow'] using hh

 theorem iota_A_zpow (n : ℤ) (v : V) :
    S.iota ((S.A ^ n) v) = (S.A ^ (-n)) (S.iota v) := by
  simpa only [S.iota_involutive] using S.iota_A_zpow_iota n (S.iota v)

 theorem φ_orbit_reverse (n : ℤ) :
    S.φ ((S.A ^ (-n)) S.e) = -S.ν * S.φ ((S.A ^ n) S.e) := by
  have h := S.φ_iota ((S.A ^ n) S.e)
  rw [S.iota_A_zpow, S.iota_e] at h
  exact h

 theorem rawForm_skew (p q : ℤ →₀ ℝ) :
    S.rawForm p (S.orbitMap q) = -S.ν * S.rawForm q (S.orbitMap p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, mul_add, hp, hq]
  | single n a =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, mul_add, hp, hq]
    | single m b =>
      simp only [orbitMap_single, rawForm_single, map_smul, smul_eq_mul]
      have hn : (S.A ^ (-n)) ((S.A ^ m) S.e) = (S.A ^ (m-n)) S.e := by
        rw [← LinearEquiv.mul_apply, ← zpow_add]
        congr 2; ring
      have hm : (S.A ^ (-m)) ((S.A ^ n) S.e) = (S.A ^ (-(m-n))) S.e := by
        rw [← LinearEquiv.mul_apply, ← zpow_add]
        congr 2; ring
      rw [hn, hm, S.φ_orbit_reverse]
      convert congrArg (fun t : ℝ => t * (a * b * S.φ ((S.A ^ (m-n)) S.e)))
        S.ν_sq.symm using 1 <;> ring

 theorem rawForm_ker (hcyc : S.LaurentCyclic) :
    LinearMap.ker S.orbitMap ≤ LinearMap.ker S.rawForm := by
  intro p hp
  ext v
  obtain ⟨q, rfl⟩ := hcyc v
  rw [S.rawForm_skew, LinearMap.mem_ker.mp hp, map_zero, mul_zero]
  rfl

/-- The descended bilinear form of Proposition `prop:form`. -/
def invariantForm (hcyc : S.LaurentCyclic) : LinearMap.BilinForm ℝ V :=
  ((LinearMap.ker S.orbitMap).liftQ S.rawForm (S.rawForm_ker hcyc)).comp
    (S.orbitMap.quotKerEquivOfSurjective hcyc).symm.toLinearMap

 theorem invariantForm_orbitMap (hcyc : S.LaurentCyclic) (p : ℤ →₀ ℝ) (v : V) :
    S.invariantForm hcyc (S.orbitMap p) v = S.rawForm p v := by
  simp only [invariantForm, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- The displayed Laurent-polynomial prescription in Proposition `prop:form`. -/
 theorem invariantForm_laurent_formula (hcyc : S.LaurentCyclic) (p q : ℤ →₀ ℝ) :
    S.invariantForm hcyc (S.laurentEval p S.e) (S.laurentEval q S.e) =
      S.φ (S.reversedLaurentEval p (S.laurentEval q S.e)) := by
  rw [S.laurentEval_e, S.invariantForm_orbitMap, S.rawForm_reversed_eval]

 theorem invariantForm_formula (hcyc : S.LaurentCyclic) (p q : ℤ →₀ ℝ) :
    S.invariantForm hcyc (S.orbitMap p) (S.orbitMap q) =
      S.rawForm p (S.orbitMap q) := S.invariantForm_orbitMap hcyc p _

@[simp] theorem invariantForm_orbit (hcyc : S.LaurentCyclic) (n : ℤ) (v : V) :
    S.invariantForm hcyc ((S.A ^ n) S.e) v = S.φ ((S.A ^ (-n)) v) := by
  simpa only [S.orbitMap_single, S.rawForm_single, one_smul, one_mul] using S.invariantForm_orbitMap hcyc (Finsupp.single n 1) v

@[simp] theorem invariantForm_e_left (hcyc : S.LaurentCyclic) (v : V) :
    S.invariantForm hcyc S.e v = S.φ v := by
  simpa using S.invariantForm_orbit hcyc 0 v

 theorem invariantForm_skew (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc u v = -S.ν * S.invariantForm hcyc v u := by
  obtain ⟨p, rfl⟩ := hcyc u
  obtain ⟨q, rfl⟩ := hcyc v
  simpa only [S.invariantForm_orbitMap] using S.rawForm_skew p q

 theorem invariantForm_symmetric (hcyc : S.LaurentCyclic) (hν : S.ν = -1) :
    (S.invariantForm hcyc).IsSymm := by
  constructor
  intro u v
  simpa only [hν, neg_neg, one_mul] using S.invariantForm_skew hcyc u v

 theorem invariantForm_alternating (hcyc : S.LaurentCyclic) (hν : S.ν = 1) :
    (S.invariantForm hcyc).IsAlt := by
  intro u
  have h := S.invariantForm_skew hcyc u u
  rw [hν] at h
  linarith

 theorem A_zpow_apply_zpow (k n : ℤ) (v : V) :
    (S.A ^ k) ((S.A ^ n) v) = (S.A ^ (k+n)) v := by
  rw [← LinearEquiv.mul_apply, ← zpow_add]

 theorem invariantForm_A_zpow (hcyc : S.LaurentCyclic) (k : ℤ) (u v : V) :
    S.invariantForm hcyc ((S.A ^ k) u) ((S.A ^ k) v) =
      S.invariantForm hcyc u v := by
  obtain ⟨p, rfl⟩ := hcyc u
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single n a =>
    simp only [orbitMap_single, map_smul, LinearMap.smul_apply, smul_eq_mul,
      S.A_zpow_apply_zpow, invariantForm_orbit]
    have hz : -(k+n)+k = -n := by ring
    rw [hz]

 theorem invariantForm_A (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.A u) (S.A v) = S.invariantForm hcyc u v := by
  simpa using S.invariantForm_A_zpow hcyc 1 u v

 theorem invariantForm_U (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.U u) (S.U v) = S.invariantForm hcyc u v := by
  have hu := S.invariantForm_skew hcyc u S.e
  simp only [S.invariantForm_e_left] at hu
  simp only [S.U_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, S.invariantForm_e_left, S.φ_e, hu]
  ring

 theorem invariantForm_U_symm (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.U.symm u) (S.U.symm v) = S.invariantForm hcyc u v := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (S.invariantForm_U hcyc (S.U.symm u) (S.U.symm v)).symm

 theorem B_eq_U_symm_A (v : V) : S.B v = S.U.symm (S.A v) := by
  rw [S.A_apply, map_neg, LinearEquiv.symm_apply_apply, S.B_apply]

 theorem invariantForm_B (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.B u) (S.B v) = S.invariantForm hcyc u v := by
  rw [S.B_eq_U_symm_A, S.B_eq_U_symm_A, S.invariantForm_U_symm,
    S.invariantForm_A]

 theorem invariantForm_iota (hcyc : S.LaurentCyclic) (u v : V) :
    S.invariantForm hcyc (S.iota u) (S.iota v) = -S.ν * S.invariantForm hcyc u v := by
  obtain ⟨p, rfl⟩ := hcyc u
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add]
  | single n a =>
    simp only [orbitMap_single, map_smul, LinearMap.smul_apply, smul_eq_mul,
      S.iota_A_zpow, S.iota_e, S.invariantForm_orbit, neg_neg]
    have hrev := S.iota_A_zpow (-n) v
    simp only [neg_neg] at hrev
    rw [← hrev, S.φ_iota]
    ring

 theorem invariantForm_E_of_odd (hcyc : S.LaurentCyclic) (hν : S.ν = -1)
    (u v : V) :
    S.invariantForm hcyc (S.E u) (S.E v) = S.invariantForm hcyc u v := by
  have h := S.invariantForm_iota hcyc u v
  simp only [S.iota_apply, S.invariantForm_U, hν, neg_neg, one_mul] at h
  exact h

/-- Invariant subspaces for the pair of model generators. -/
def PairIrreducible : Prop :=
  ∀ W : Submodule ℝ V,
    (∀ v ∈ W, S.A v ∈ W) → (∀ v ∈ W, S.B v ∈ W) → W = ⊥ ∨ W = ⊤

 theorem φ_ne_zero_of_A_ne_B (hAB : S.A ≠ S.B) : S.φ ≠ 0 := by
  intro hφ
  apply hAB
  ext v
  simp only [S.A_apply, S.B_apply, S.U_apply, hφ, LinearMap.zero_apply,
    zero_smul, add_zero]

 theorem invariantForm_nondegenerate (hcyc : S.LaurentCyclic)
    (hirred : S.PairIrreducible) (hAB : S.A ≠ S.B) :
    (S.invariantForm hcyc).Nondegenerate := by
  have hker : LinearMap.ker (S.invariantForm hcyc) = ⊥ := by
    have hstable (T : V ≃ₗ[ℝ] V)
        (hinv : ∀ u v, S.invariantForm hcyc (T u) (T v) = S.invariantForm hcyc u v) :
        ∀ u ∈ LinearMap.ker (S.invariantForm hcyc), T u ∈ LinearMap.ker (S.invariantForm hcyc) := by
      intro u hu
      ext v
      have hv := hinv u (T.symm v)
      simpa only [LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp hu,
        LinearMap.zero_apply] using hv
    rcases hirred _ (hstable S.A (S.invariantForm_A hcyc))
      (hstable S.B (S.invariantForm_B hcyc)) with hbot | htop
    · exact hbot
    · exfalso
      apply S.φ_ne_zero_of_A_ne_B hAB
      ext v
      have he : S.e ∈ LinearMap.ker (S.invariantForm hcyc) := by rw [htop]; trivial
      have h := congrArg (fun f : Module.Dual ℝ V => f v) (LinearMap.mem_ker.mp he)
      simpa only [S.invariantForm_e_left, LinearMap.zero_apply] using h
  constructor
  · intro u hu
    exact LinearMap.ker_eq_bot.mp hker (show S.invariantForm hcyc u = S.invariantForm hcyc 0 by simpa using LinearMap.ext hu)
  · intro v hv
    apply LinearMap.ker_eq_bot.mp hker
    ext u
    rw [S.invariantForm_skew, hv u, mul_zero]
    simp

 theorem A_sub_B (v : V) : S.A v - S.B v = S.φ (S.B v) • S.e := by
  simp only [S.A_apply, S.B_apply, S.U_apply, map_neg, neg_smul]
  abel

 theorem A_ne_B_of_coprime_charpoly [FiniteDimensional ℝ V]
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) : S.A ≠ S.B := by
  intro heq
  rw [← heq] at hcop
  obtain ⟨p, q, hpq⟩ := hcop
  have hh := congrArg (fun r : Polynomial ℝ => Polynomial.aeval S.A.toLinearMap r S.e) hpq
  have hA := S.A.toLinearMap.aeval_self_charpoly
  simp [hA] at hh
  have hc := congrArg S.c hh
  simp only [S.c_e, map_zero] at hc
  norm_num at hc

/-- Coprime characteristic polynomials supply the primitive cyclicity and
irreducibility hypotheses, so the form requires no independently assumed
bilinear data. -/
 theorem invariantForm_data_of_coprime_charpoly [FiniteDimensional ℝ V]
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    S.LaurentCyclic ∧ S.PairIrreducible ∧ S.A ≠ S.B := by
  obtain ⟨hcyc, _, hirred⟩ := HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    S.A.toLinearMap S.B.toLinearMap S.e (S.φ.comp S.B.toLinearMap) S.A_sub_B hcop
  exact ⟨S.laurentCyclic_of_cyclic hcyc, hirred, S.A_ne_B_of_coprime_charpoly hcop⟩

/-- The odd-dimensional normalization `Q = -Ω`. -/
def orthogonalForm (hcyc : S.LaurentCyclic) : LinearMap.BilinForm ℝ V :=
  - S.invariantForm hcyc

@[simp] theorem orthogonalForm_apply (hcyc : S.LaurentCyclic) (u v : V) :
    S.orthogonalForm hcyc u v = -S.invariantForm hcyc u v := rfl

@[simp] theorem orthogonalForm_e_left (hcyc : S.LaurentCyclic) (v : V) :
    S.orthogonalForm hcyc S.e v = S.μ v := by
  rw [orthogonalForm_apply, invariantForm_e_left]
  change -(-S.μ v) = S.μ v
  ring

 theorem orthogonalForm_e_e (hcyc : S.LaurentCyclic) (hν : S.ν = -1) :
    S.orthogonalForm hcyc S.e S.e = 2 := by
  rw [orthogonalForm_apply, invariantForm_e_left, S.φ_e, hν]
  norm_num

 theorem orthogonalForm_symmetric (hcyc : S.LaurentCyclic) (hν : S.ν = -1) :
    (S.orthogonalForm hcyc).IsSymm := by
  constructor
  intro u v
  simp only [orthogonalForm_apply, (S.invariantForm_symmetric hcyc hν).eq u v]

 theorem U_reflection (hcyc : S.LaurentCyclic) (hν : S.ν = -1) (v : V) :
    S.U v = v - (S.orthogonalForm hcyc v S.e) • S.e := by
  rw [(S.orthogonalForm_symmetric hcyc hν).eq, S.orthogonalForm_e_left,
    S.U_apply, S.φ_apply, S.μ_apply, sub_eq_add_neg, neg_smul]

 theorem U_symm_transvection (hcyc : S.LaurentCyclic) (hν : S.ν = 1) (v : V) :
    S.U.symm v = v - (S.invariantForm hcyc S.e v) • S.e := by
  simp only [S.U_symm_apply, hν, one_mul, S.invariantForm_e_left]

 theorem invariantForm_e_Ae_of_even (hcyc : S.LaurentCyclic) (hν : S.ν = 1) :
    S.invariantForm hcyc S.e (S.A S.e) = S.delta := by
  rw [S.invariantForm_e_left, S.φ_A_e, hν, one_mul]

 theorem orthogonalForm_e_Ae_of_odd (hcyc : S.LaurentCyclic) (hν : S.ν = -1) :
    S.orthogonalForm hcyc S.e (S.A S.e) = S.delta := by
  rw [S.orthogonalForm_apply, S.invariantForm_e_left, S.φ_A_e, hν]
  ring

 theorem orthogonalForm_nondegenerate (hcyc : S.LaurentCyclic)
    (hirred : S.PairIrreducible) (hAB : S.A ≠ S.B) :
    (S.orthogonalForm hcyc).Nondegenerate := by
  obtain ⟨hleft, hright⟩ := S.invariantForm_nondegenerate hcyc hirred hAB
  constructor
  · intro u hu
    apply hleft u
    intro v
    have h := hu v
    simpa only [orthogonalForm_apply, neg_eq_zero] using h
  · intro v hv
    apply hright v
    intro u
    have h := hv u
    simpa only [orthogonalForm_apply, neg_eq_zero] using h

 theorem orthogonalForm_A (hcyc : S.LaurentCyclic) (u v : V) :
    S.orthogonalForm hcyc (S.A u) (S.A v) = S.orthogonalForm hcyc u v := by
  simp only [orthogonalForm_apply, S.invariantForm_A]

 theorem orthogonalForm_B (hcyc : S.LaurentCyclic) (u v : V) :
    S.orthogonalForm hcyc (S.B u) (S.B v) = S.orthogonalForm hcyc u v := by
  simp only [orthogonalForm_apply, S.invariantForm_B]

 theorem orthogonalForm_U (hcyc : S.LaurentCyclic) (u v : V) :
    S.orthogonalForm hcyc (S.U u) (S.U v) = S.orthogonalForm hcyc u v := by
  simp only [orthogonalForm_apply, S.invariantForm_U]

/-- Existence, nondegeneracy and the full generator invariance from the
companion criterion alone. The form in this conclusion is the constructed
quotient form above. -/
 theorem exists_nondegenerate_invariantForm [FiniteDimensional ℝ V]
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    ∃ Ω : LinearMap.BilinForm ℝ V,
      Ω.Nondegenerate ∧
      (∀ u v, Ω (S.A u) (S.A v) = Ω u v) ∧
      (∀ u v, Ω (S.B u) (S.B v) = Ω u v) ∧
      (∀ u v, Ω (S.U u) (S.U v) = Ω u v) ∧
      (∀ v, Ω S.e v = S.φ v) ∧
      (∀ u v, Ω u v = -S.ν * Ω v u) := by
  obtain ⟨hcyc, hirred, hAB⟩ := S.invariantForm_data_of_coprime_charpoly hcop
  exact ⟨S.invariantForm hcyc, S.invariantForm_nondegenerate hcyc hirred hAB,
    S.invariantForm_A hcyc, S.invariantForm_B hcyc, S.invariantForm_U hcyc,
    S.invariantForm_e_left hcyc, S.invariantForm_skew hcyc⟩

/-- Cast the coefficients of a rational Laurent polynomial to `ℝ`. -/
def castRationalLaurent (_S : HGM.RankOneSystem V) (p : ℤ →₀ ℚ) : ℤ →₀ ℝ :=
  p.mapRange (fun a : ℚ => (a : ℝ)) (Rat.cast_zero)

@[simp] theorem castRationalLaurent_zero : S.castRationalLaurent 0 = 0 := by
  ext n
  simp only [castRationalLaurent, Finsupp.mapRange_apply, Finsupp.zero_apply, Rat.cast_zero]

@[simp] theorem castRationalLaurent_add (p q : ℤ →₀ ℚ) :
    S.castRationalLaurent (p+q) = S.castRationalLaurent p + S.castRationalLaurent q := by
  ext n
  simp only [castRationalLaurent, Finsupp.mapRange_apply, Finsupp.add_apply, Rat.cast_add]

@[simp] theorem castRationalLaurent_single (n : ℤ) (a : ℚ) :
    S.castRationalLaurent (Finsupp.single n a) = Finsupp.single n (a : ℝ) := by
  exact Finsupp.mapRange_single

/-- The rational span of the bilateral cyclic orbit, written using rational
Laurent coefficients. -/
def rationalOrbit (p : ℤ →₀ ℚ) : V := S.orbitMap (S.castRationalLaurent p)

@[simp] theorem rationalOrbit_zero : S.rationalOrbit 0 = 0 := by
  simp only [rationalOrbit, S.castRationalLaurent_zero, map_zero]

@[simp] theorem rationalOrbit_add (p q : ℤ →₀ ℚ) :
    S.rationalOrbit (p+q) = S.rationalOrbit p + S.rationalOrbit q := by
  simp only [rationalOrbit, S.castRationalLaurent_add, map_add]

@[simp] theorem rationalOrbit_single (n : ℤ) (a : ℚ) :
    S.rationalOrbit (Finsupp.single n a) = (a : ℝ) • (S.A ^ n) S.e := by
  rw [rationalOrbit, S.castRationalLaurent_single, S.orbitMap_single]

/-- Rational observations of the cyclic orbit imply rationality of the
constructed form on its rational span. This is the field-of-definition
argument in Proposition `prop:form`; it does not assume any bilinear form. -/
 theorem invariantForm_rational_on_orbits (hcyc : S.LaurentCyclic)
    (hφ : ∀ n : ℤ, ∃ a : ℚ, (a : ℝ) = S.φ ((S.A ^ n) S.e))
    (p q : ℤ →₀ ℚ) :
    ∃ a : ℚ, (a : ℝ) = S.invariantForm hcyc (S.rationalOrbit p) (S.rationalOrbit q) := by
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp only [S.rationalOrbit_zero, map_zero, LinearMap.zero_apply, Rat.cast_zero]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a+b, ?_⟩
    simp only [S.rationalOrbit_add, map_add, LinearMap.add_apply, Rat.cast_add, ha, hb]
  | single n a =>
    induction q using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp only [S.rationalOrbit_zero, map_zero, Rat.cast_zero]⟩
    | add p q hp hq =>
      obtain ⟨b, hb⟩ := hp
      obtain ⟨c, hc⟩ := hq
      refine ⟨b+c, ?_⟩
      simp only [S.rationalOrbit_add, map_add, Rat.cast_add, hb, hc]
    | single m b =>
      obtain ⟨c, hc⟩ := hφ (-n+m)
      refine ⟨a*b*c, ?_⟩
      simp only [S.rationalOrbit_single, map_smul, LinearMap.smul_apply,
        smul_eq_mul, S.invariantForm_orbit, S.A_zpow_apply_zpow, Rat.cast_mul, hc]
      ring

/-- A scalar isometry of a nonzero real bilinear form has scalar `±1`.
This is the kernel calculation used for projective actions. -/
 theorem scalar_isometry_eq_one_or_neg_one
    (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω ≠ 0) (r : ℝ)
    (hinv : ∀ u v, Ω (r • u) (r • v) = Ω u v) : r = 1 ∨ r = -1 := by
  have hex : ∃ u v, Ω u v ≠ 0 := by
    by_contra h
    apply hΩ
    ext u v
    by_contra huv
    exact h ⟨u,v,huv⟩
  obtain ⟨u,v,huv⟩ := hex
  have h := hinv u v
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hr : r * r = 1 := mul_right_cancel₀ huv (by simpa only [one_mul, mul_assoc] using h)
  have hprod : (r - 1) * (r + 1) = 0 := by nlinarith [hr]
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · left; linarith
  · right; linarith

end HGM.RankOneSystem
