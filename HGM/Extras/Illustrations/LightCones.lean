import HGM.Core.Blocks.Triples
import HGM.Core.Model.Lorentz
import HGM.Core.Model.FiniteOrder
import HGM.Monoid.Triples.PositiveBlocks
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.FinCases

/-! Exact spectral instances underlying `fig:lightcone`. The ambient model
is five-dimensional. Rendered decimal coordinates are not used as data. -/

noncomputable section

namespace HGM.IllustrationLightCones

open Polynomial HGM.Blocks
open scoped BigOperators Topology

/-- The first displayed alternating block: the last blue angle is an endpoint. -/
def block₁ : AngleBlock 2 where
  nonempty := by decide
  a := ![Real.pi / 5, 3 * Real.pi / 5]
  b := ![Real.pi / 2, Real.pi]
  a_nonneg i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  a_lt_b i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  b_le_pi i := by fin_cases i <;> simp; linarith [Real.pi_pos]
  alternating i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    simp
    linarith [Real.pi_pos]

/-- The second displayed alternating block has four interior angles. -/
def block₂ : AngleBlock 2 where
  nonempty := by decide
  a := ![Real.pi / 5, 3 * Real.pi / 5]
  b := ![2 * Real.pi / 5, 4 * Real.pi / 5]
  a_nonneg i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  a_lt_b i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  b_le_pi i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  alternating i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    simp
    linarith [Real.pi_pos]

/-- The literal manuscript triple `(Φ₁₀,Φ₄,5)`. -/
def H₁ : HGM.Triple := block₁.toTriple

/-- The literal manuscript triple `(Φ₁₀,Φ₅,5)`. -/
def H₂ : HGM.Triple := block₂.toTriple

@[simp] theorem H₁_dim : H₁.d = 5 := rfl
@[simp] theorem H₂_dim : H₂.d = 5 := rfl

theorem H₁_block : IsHyperbolicBlock H₁ := block₁.toTriple_isHyperbolicBlock
theorem H₂_block : IsHyperbolicBlock H₂ := block₂.toTriple_isHyperbolicBlock

private theorem cos_two_fifths :
    Real.cos (2 * Real.pi / 5) = Real.cos (Real.pi / 5) - 1 / 2 := by
  have hc := Real.quadratic_root_cos_pi_div_five
  have ht := Real.cos_two_mul (Real.pi / 5)
  rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring] at ht
  nlinarith

private theorem cos_three_fifths :
    Real.cos (3 * Real.pi / 5) = 1 / 2 - Real.cos (Real.pi / 5) := by
  rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring,
    Real.cos_pi_sub, cos_two_fifths]
  ring

private theorem cos_four_fifths :
    Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]

private theorem quad_product (a b : ℝ) :
    (X ^ 2 - C a * X + 1) * (X ^ 2 - C b * X + 1) =
      (X ^ 4 - C (a + b) * X ^ 3 + C (a * b + 2) * X ^ 2 - C (a + b) * X + 1 : ℝ[X]) := by
  simp only [map_add, map_mul, map_ofNat]
  ring

private theorem cyc4 : cyclotomic 4 ℝ = X ^ 2 + 1 := by
  have hh := cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (p := 2) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at hh
  simpa only [add_comm] using hh

private theorem cyc5 : cyclotomic 5 ℝ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]
  norm_num [Finset.sum_range_succ]
  ring

private theorem cyc10 : cyclotomic 10 ℝ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero 5 ℝ)
  rw [show 10 = 5 * 2 by rfl, ← cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (by norm_num)]
  rw [cyc5]
  simp
  ring

/-- The displayed two red angles give exactly `Φ₁₀`. -/
theorem red_factorization :
    rootQuadratic (Real.pi / 5) * rootQuadratic (3 * Real.pi / 5) = cyclotomic 10 ℝ := by
  have hc := Real.quadratic_root_cos_pi_div_five
  have hs : 2 * Real.cos (Real.pi / 5) + 2 * Real.cos (3 * Real.pi / 5) = 1 := by
    rw [cos_three_fifths]
    ring
  have hp : (2 * Real.cos (Real.pi / 5)) * (2 * Real.cos (3 * Real.pi / 5)) = -1 := by
    rw [cos_three_fifths]
    nlinarith
  rw [rootQuadratic, rootQuadratic, quad_product, hs, hp, cyc10]
  norm_num

/-- The two interior blue angles in the second panel give exactly `Φ₅`. -/
theorem blue₂_factorization :
    rootQuadratic (2 * Real.pi / 5) * rootQuadratic (4 * Real.pi / 5) = cyclotomic 5 ℝ := by
  have hc := Real.quadratic_root_cos_pi_div_five
  have hs : 2 * Real.cos (2 * Real.pi / 5) + 2 * Real.cos (4 * Real.pi / 5) = -1 := by
    rw [cos_two_fifths, cos_four_fifths]
    ring
  have hp : (2 * Real.cos (2 * Real.pi / 5)) * (2 * Real.cos (4 * Real.pi / 5)) = -1 := by
    rw [cos_two_fifths, cos_four_fifths]
    nlinarith
  rw [rootQuadratic, rootQuadratic, quad_product, hs, hp, cyc5]
  norm_num

theorem blue₁_factorization : rootQuadratic (Real.pi / 2) = cyclotomic 4 ℝ := by
  rw [rootQuadratic, Real.cos_pi_div_two, cyc4]
  simp

@[simp] theorem H₁_p : H₁.p.poly = cyclotomic 10 ℝ := by
  change block₁.p.poly = _
  rw [AngleBlock.p_poly, Fin.prod_univ_two]
  have h1 : Real.pi / 5 ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
  have h3 : 3 * Real.pi / 5 ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
  simpa only [AngleBlock.aDefect_poly, block₁, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_neg h1, if_neg h3] using red_factorization

@[simp] theorem H₂_p : H₂.p.poly = cyclotomic 10 ℝ := by
  change block₂.p.poly = _
  rw [AngleBlock.p_poly, Fin.prod_univ_two]
  have h1 : Real.pi / 5 ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
  have h3 : 3 * Real.pi / 5 ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
  simpa only [AngleBlock.aDefect_poly, block₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_neg h1, if_neg h3] using red_factorization

@[simp] theorem H₁_q : H₁.q.poly = cyclotomic 4 ℝ := by
  change block₁.q.poly = _
  rw [AngleBlock.q_poly, Fin.prod_univ_two]
  have hh : Real.pi / 2 ≠ Real.pi := by linarith [Real.pi_pos]
  simpa [AngleBlock.bDefect_poly, block₁, hh] using blue₁_factorization

@[simp] theorem H₂_q : H₂.q.poly = cyclotomic 5 ℝ := by
  change block₂.q.poly = _
  rw [AngleBlock.q_poly, Fin.prod_univ_two]
  have h2 : 2 * Real.pi / 5 ≠ Real.pi := by linarith [Real.pi_pos]
  have h4 : 4 * Real.pi / 5 ≠ Real.pi := by linarith [Real.pi_pos]
  simpa [AngleBlock.bDefect_poly, block₂, h2, h4] using blue₂_factorization

@[simp] theorem H₁_kappa1 : H₁.kappa1 = 1 := by
  rw [HGM.Triple.kappa1, H₁_p, natDegree_cyclotomic, H₁_dim]
  decide
@[simp] theorem H₁_kappa2 : H₁.kappa2 = 3 := by
  rw [HGM.Triple.kappa2, H₁_q, natDegree_cyclotomic, H₁_dim]
  decide
@[simp] theorem H₂_kappa1 : H₂.kappa1 = 1 := by
  rw [HGM.Triple.kappa1, H₂_p, natDegree_cyclotomic, H₂_dim]
  decide
@[simp] theorem H₂_kappa2 : H₂.kappa2 = 1 := by
  rw [HGM.Triple.kappa2, H₂_q, natDegree_cyclotomic, H₂_dim]
  decide

/-- The first displayed spectral polynomials, including endpoint multiplicities. -/
theorem H₁_spectral :
    H₁.f = (X - 1) * cyclotomic 10 ℝ ∧ H₁.g = (X + 1) ^ 3 * cyclotomic 4 ℝ := by
  simp [HGM.Triple.f, HGM.Triple.g]

/-- The second displayed spectral polynomials have two simple endpoints. -/
theorem H₂_spectral :
    H₂.f = (X - 1) * cyclotomic 10 ℝ ∧ H₂.g = (X + 1) * cyclotomic 5 ℝ := by
  simp [HGM.Triple.f, HGM.Triple.g]

private abbrev ι := algebraMap ℝ[X] (RatFunc ℝ)

/-- The first panel's rational function with its fixed cubic endpoint denominator. -/
theorem H₁_function : H₁.W =
    ι ((X + 1) * anglePolynomial (Real.pi / 5) * anglePolynomial (3 * Real.pi / 5)) /
      ι ((1 - X) ^ 3 * anglePolynomial (Real.pi / 2)) := by
  rw [HGM.Triple.W, H₁_spectral.1, H₁_spectral.2]
  have hn : H₁.nu = -1 := by norm_num [HGM.Triple.nu]
  rw [hn, ← red_factorization, ← blue₁_factorization]
  simp only [mul_comp, sub_comp, add_comp, X_comp, one_comp, pow_comp,
    rootQuadratic_comp_negX, C_neg, C_1]
  congr 1 <;> congr 1 <;> ring

/-- The second panel's rational function with both endpoint multiplicities one. -/
theorem H₂_function : H₂.W =
    ι ((X + 1) * anglePolynomial (Real.pi / 5) * anglePolynomial (3 * Real.pi / 5)) /
      ι ((1 - X) * anglePolynomial (2 * Real.pi / 5) * anglePolynomial (4 * Real.pi / 5)) := by
  rw [HGM.Triple.W, H₂_spectral.1, H₂_spectral.2]
  have hn : H₂.nu = -1 := by norm_num [HGM.Triple.nu]
  rw [hn, ← red_factorization, ← blue₂_factorization]
  simp only [mul_comp, sub_comp, add_comp, X_comp, one_comp,
    rootQuadratic_comp_negX, C_neg, C_1]
  congr 1 <;> congr 1 <;> ring

/-- The unsigned shift in the second panel has this actual degree-five polynomial. -/
theorem H₂_shiftPolynomial : H₂.shiftPolynomial = (X - 1) * cyclotomic 10 ℝ := by
  have hn : H₂.nu = -1 := by norm_num [HGM.Triple.nu]
  rw [HGM.Triple.shiftPolynomial, HGM.Triple.delta, H₂_spectral.2, hn, cyc5, cyc10]
  simp only [mul_comp, add_comp, X_comp, one_comp, pow_comp, C_neg, C_1]
  ring

private theorem X_pow_iff (T : HGM.Triple) (n : ℕ) :
    T.system.X ^ n = 1 ↔ T.shiftPolynomial ∣ (X ^ n - 1 : ℝ[X]) := by
  rw [HGM.FiniteSpectrum.pow_eq_one_iff_minpoly_dvd, T.model_X_minpoly]

/-- The printed finite-shift equality is a theorem about the actual operator. -/
theorem H₂_X_ten : H₂.system.X ^ 10 = 1 := by
  apply (X_pow_iff H₂ 10).mpr
  refine ⟨H₂.g, ?_⟩
  rw [H₂_shiftPolynomial, H₂_spectral.2, cyc5, cyc10]
  ring

private theorem H₂_period_lower (k : ℕ) (hk : 0 < k) (hperiod : H₂.system.X ^ k = 1) : 5 ≤ k := by
  have hdvd := (X_pow_iff H₂ k).mp hperiod
  have hne : (X ^ k - 1 : ℝ[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hk (1 : ℝ)
  have hh := natDegree_le_of_dvd hdvd hne
  simpa only [HGM.Triple.shiftPolynomial_natDegree, H₂_dim, ← C_1,
    natDegree_X_pow_sub_C] using hh

private theorem H₂_X_five_ne_one : H₂.system.X ^ 5 ≠ 1 := by
  intro hperiod
  have hdvd := (X_pow_iff H₂ 5).mp hperiod
  have heq := eq_of_monic_of_dvd_of_natDegree_le H₂.shiftPolynomial_monic
    (monic_X_pow_sub_C (1 : ℝ) (by decide : 5 ≠ 0)) hdvd
    (by simp only [natDegree_X_pow_sub_C, HGM.Triple.shiftPolynomial_natDegree, H₂_dim]; rfl)
  rw [H₂_shiftPolynomial, cyc10] at heq
  have hp : (X - 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1 : ℝ[X]) =
      X ^ 5 - C 2 * X ^ 4 + C 2 * X ^ 3 - C 2 * X ^ 2 + C 2 * X - 1 := by simp only [map_ofNat]; ring
  rw [hp] at heq
  have hh := congrArg (fun P : ℝ[X] => P.coeff 4) heq
  norm_num [coeff_sub, coeff_add, coeff_C_mul, coeff_one, coeff_X_pow] at hh

/-- The least period is ten, discharging the finite-order period requirement. -/
theorem H₂_X_order : orderOf H₂.system.X = 10 := by
  have hdvd : orderOf H₂.system.X ∣ 10 := orderOf_dvd_of_pow_eq_one H₂_X_ten
  have hpos : 0 < orderOf H₂.system.X :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by decide, H₂_X_ten⟩).orderOf_pos
  have hlow := H₂_period_lower _ hpos (pow_orderOf_eq_one H₂.system.X)
  have hupp := Nat.le_of_dvd (by decide : 0 < 10) hdvd
  generalize hn : orderOf H₂.system.X = n at hdvd hpos hlow hupp ⊢
  interval_cases n <;> norm_num at hdvd
  · exact (H₂_X_five_ne_one (by simpa only [hn] using pow_orderOf_eq_one H₂.system.X)).elim
  · rfl

/-- The first actual canonical real form has signature `(1,4)`. -/
theorem H₁_signature :
    ∃ F : H₁.ModelSpace ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 4)),
      ∀ v w, H₁.orthogonalForm v w = HGM.Lorentz.pairing (F v) (F w) := by
  obtain ⟨F, hF⟩ := H₁_block.lorentzian.2.2.1
  exact ⟨F, fun v w => by simpa only [one_mul] using hF v w⟩

/-- The second actual canonical real form has signature `(1,4)`. -/
theorem H₂_signature :
    ∃ F : H₂.ModelSpace ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 4)),
      ∀ v w, H₂.orthogonalForm v w = HGM.Lorentz.pairing (F v) (F w) := by
  obtain ⟨F, hF⟩ := H₂_block.lorentzian.2.2.1
  exact ⟨F, fun v w => by simpa only [one_mul] using hF v w⟩

theorem H₁_normalization : H₁.orthogonalForm H₁.e H₁.e = 2 :=
  H₁.orthogonalForm_e_e H₁_block.dimension_odd

theorem H₂_normalization : H₂.orthogonalForm H₂.e H₂.e = 2 :=
  H₂.orthogonalForm_e_e H₂_block.dimension_odd

theorem H₁_positive : H₁.Positive := H₁_block.positive

theorem H₂_positive : H₂.Positive := H₂_block.positive

/-- A concrete half-light-cone certificate records the signed transitions
and the literal repeated cone in the displayed odd paired system. -/
structure LightConeCertificate (T : HGM.Triple) where
  cone : ProperCone ℝ T.ModelSpace
  cone_eq : (cone : Set T.ModelSpace) = T.lightCone
  salient : HGM.ConeSystems.Salient (cone : Set T.ModelSpace)
  seed_interior : T.e ∈ interior T.lightCone
  X_image : T.system.X '' T.lightCone = T.lightCone
  negU_image : T.system.signedReflection '' T.lightCone = T.lightCone
  negE_image : T.system.negativeReverser '' T.lightCone = T.lightCone
  observations : ∀ v ∈ T.lightCone, 0 ≤ T.system.c v ∧ 0 ≤ T.system.h v
  pairing : ∀ v ∈ T.lightCone, ∀ w ∈ T.lightCone, 0 ≤ T.orthogonalForm v w
  paired : T.OddPairedSystem
  paired_C : (paired.C : Set T.ModelSpace) = T.lightCone
  paired_Y : (paired.Y : Set T.ModelSpace) = T.lightCone

private def LightConeCertificate.ofBlock (T : HGM.Triple) (hb : IsHyperbolicBlock T) :
    LightConeCertificate T := Classical.choice (show Nonempty (LightConeCertificate T) from by
  obtain ⟨_, _, ⟨K, hK, hs, he⟩, hX, hU, hE, hch, hQ, ⟨P, hPC, hPY⟩⟩ :=
    T.lorentz hb.admissible hb.dimension_odd hb.dimension_ge_three
      ⟨hb.p_unitCircleRoots, hb.q_unitCircleRoots⟩ hb.lorentz_signature
  exact ⟨⟨K, hK, hs, by simpa only [hK] using he, hX, hU, hE, hch, hQ, P, hPC, hPY⟩⟩)

/-- All light-cone and signed-preservation assertions for the first panel. -/
def H₁_lightCone : LightConeCertificate H₁ := .ofBlock H₁ H₁_block

/-- All light-cone and signed-preservation assertions for the second panel. -/
def H₂_lightCone : LightConeCertificate H₂ := .ofBlock H₂ H₂_block

namespace LightConeCertificate

variable {T : HGM.Triple} (L : LightConeCertificate T)

include L

/-- Every actual shift phase of the displayed cone is that same cone. -/
theorem phase_eq (k : ℕ) :
    HGM.ConeSystems.oddPhase T.system.X.toLinearMap T.lightCone k = T.lightCone := by
  unfold HGM.ConeSystems.oddPhase
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (T.system.X ∘ (fun v => (T.system.X.toLinearMap ^ k) v)) '' T.lightCone = _
    rw [Set.image_comp, ih]
    exact L.X_image

/-- The two states in the displayed paired certificate have overlapping interiors. -/
theorem paired_not_separated : ¬ L.paired.Separated := by
  rintro ⟨_, hd⟩
  rw [L.paired_C, L.paired_Y] at hd
  exact Set.disjoint_left.mp hd L.seed_interior L.seed_interior

/-- An actual least shift period gives a finite-order cone certificate on the same cone. -/
def phased (m : ℕ) (hm : 0 < m) (ho : Odd T.d) (hd : 3 ≤ T.d)
    (hperiod : T.system.X ^ m = 1) (horder : orderOf T.system.X = m) :
    T.OddPhasedSystem m where
  dimension_at_least_three := hd
  dimension_odd := ho
  period_pos := hm
  period := by
    have hp := congrArg LinearEquiv.toLinearMap hperiod
    simpa only [HGM.SignedPowers.toLinearMap_pow] using hp
  least_period k hk hp := by
    have hkp := HGM.SignedPowers.pow_eq_one_of_linearMap T.system.X hp
    rw [← horder]
    exact Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one hkp)
  C := L.cone.toSubmodule
  closed_C := L.cone.isClosed
  seed := by
    change T.system.e ∈ (L.cone : Set T.ModelSpace)
    rw [T.system_e, L.cone_eq]
    exact interior_subset L.seed_interior
  c_C := by
    intro v hv
    change v ∈ (L.cone : Set T.ModelSpace) at hv
    rw [L.cone_eq] at hv
    exact (L.observations v hv).1
  h_C := by
    intro v hv
    change v ∈ (L.cone : Set T.ModelSpace) at hv
    rw [L.cone_eq] at hv
    exact (L.observations v hv).2
  negE_C_eq := by
    change (fun v => -T.system.E v) '' (L.cone : Set T.ModelSpace) = (L.cone : Set T.ModelSpace)
    rw [L.cone_eq]
    exact L.negE_image
  c_Y := by
    intro k _ _ v hv
    change v ∈ HGM.ConeSystems.oddPhase T.system.X.toLinearMap (L.cone : Set T.ModelSpace) k at hv
    rw [L.cone_eq, L.phase_eq] at hv
    exact (L.observations v hv).1
  h_Y := by
    intro k _ _ v hv
    change v ∈ HGM.ConeSystems.oddPhase T.system.X.toLinearMap (L.cone : Set T.ModelSpace) k at hv
    rw [L.cone_eq, L.phase_eq] at hv
    exact (L.observations v hv).2
  negU_Y := by
    intro k _ _ v hv
    change v ∈ HGM.ConeSystems.oddPhase T.system.X.toLinearMap (L.cone : Set T.ModelSpace) k at hv
    rw [L.cone_eq, L.phase_eq] at hv
    change -T.system.U v ∈ (L.cone : Set T.ModelSpace)
    rw [L.cone_eq, ← L.negU_image]
    exact Set.mem_image_of_mem T.system.signedReflection hv

/-- The intrinsic `μ=1` slice is contained in the displayed observation strip. -/
theorem slice_in_strip (v : T.ModelSpace) (hv : v ∈ T.lightCone)
    (hμ : T.system.μ v = 1) :
    0 ≤ T.system.c v ∧ T.system.c v ≤ 1 ∧ T.system.h v = 1 - T.system.c v := by
  obtain ⟨hc, hh⟩ := L.observations v hv
  rw [HGM.RankOneSystem.μ_apply] at hμ
  exact ⟨hc, by linarith, by linarith⟩

/-- The marked point really is `e/2`, with consecutive observations `1/2`. -/
theorem half_seed (ho : Odd T.d) :
    (1 / 2 : ℝ) • T.e ∈ T.lightCone ∧
      T.system.μ ((1 / 2 : ℝ) • T.e) = 1 ∧
      T.system.c ((1 / 2 : ℝ) • T.e) = 1 / 2 ∧
      T.system.h ((1 / 2 : ℝ) • T.e) = 1 / 2 := by
  have he : T.e ∈ (L.cone : Set T.ModelSpace) := by
    rw [L.cone_eq]
    exact interior_subset L.seed_interior
  have hm := L.cone.smul_mem he (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hc : T.system.c ((1 / 2 : ℝ) • T.e) = 1 / 2 := by
    rw [← T.system_e, map_smul, T.system.c_e]
    norm_num
  have hh : T.system.h ((1 / 2 : ℝ) • T.e) = 1 / 2 := by
    rw [← T.system_e, map_smul, T.system.h_e, T.system_sign_odd ho]
    norm_num
  refine ⟨?_, ?_, hc, hh⟩
  · change (1 / 2 : ℝ) • T.e ∈ (L.cone : Set T.ModelSpace) at hm
    simpa only [L.cone_eq] using hm
  · rw [HGM.RankOneSystem.μ_apply, hc, hh]
    norm_num

end LightConeCertificate

/-- The finite-order cone certificate printed beside the second cone. -/
def H₂_phased : H₂.OddPhasedSystem 10 :=
  H₂_lightCone.phased 10 (by decide) H₂_block.dimension_odd H₂_block.dimension_ge_three
    H₂_X_ten H₂_X_order

@[simp] theorem H₂_phased_C : (H₂_phased.C : Set H₂.ModelSpace) = H₂.lightCone :=
  H₂_lightCone.cone_eq

/-- Every phase, including all nine auxiliary phases, equals the displayed cone. -/
theorem H₂_all_phases (k : ℕ) :
    HGM.ConeSystems.oddPhase H₂.system.X.toLinearMap H₂_phased.C k = H₂.lightCone := by
  rw [H₂_phased_C]
  exact H₂_lightCone.phase_eq k

theorem H₁_paired_not_separated : ¬ H₁_lightCone.paired.Separated :=
  H₁_lightCone.paired_not_separated

theorem H₂_paired_not_separated : ¬ H₂_lightCone.paired.Separated :=
  H₂_lightCone.paired_not_separated

/-- The repeated phased light-cone certificate also fails separation. -/
theorem H₂_phased_not_separated : ¬ H₂_phased.Separated := by
  rintro ⟨_, hd⟩
  have hdis := hd 1 (by decide) (by decide)
  rw [H₂_all_phases, H₂_phased_C] at hdis
  exact Set.disjoint_left.mp hdis H₂_lightCone.seed_interior H₂_lightCone.seed_interior

end HGM.IllustrationLightCones
