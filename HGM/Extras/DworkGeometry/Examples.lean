import HGM.Core.Companion.Unipotent
import HGM.Extras.MinusArcs.PositiveBaseThinFamilies
import HGM.Monoid.Triples.ProductExamples
import HGM.Core.Model.FiniteOrder
import HGM.Core.Reversible.BaseAntiperiod

/-!
# The algebraic quintic example in literal companion coordinates

These are the algebraic assertions of `sec:bg-examples`: the quintic pair has
numerator `(x-1)^4`, denominator `Phi5`, a single unipotent Jordan block,
an alternating nondegenerate form, a genuine relative transvection, a second
generator of order five, and thinness of its actual integral companion group.
The independent identification with geometric Dwork monodromy is separate.
-/

noncomputable section
namespace HGM.Extras.Examples

open Polynomial HGM.ProductExamples HGM.PositiveBaseFamilies

/-- Relative monodromy in every canonical even-dimensional pair is the
actual vector transvection in the direction `B⁻¹e`, with parameter `-1`. -/
theorem canonical_relative_transvection (T : HGM.Triple) (he : Even T.d) :
    T.system.A.symm * T.system.B =
      SymplecticGeneration.transvectionEquiv T.omegaForm
        (T.omegaForm_alternating he) (T.system.B.symm T.e) (-1) := by
  have hrelative : T.system.A.symm * T.system.B =
      T.system.B.symm * T.system.U.symm * T.system.B := by
    change T.system.A⁻¹ * T.system.B =
      T.system.B⁻¹ * T.system.U⁻¹ * T.system.B
    rw [PingPong.A_eq_U_mul_B, mul_inv_rev]
  apply LinearEquiv.ext
  intro v
  have hform := T.omegaForm_B (T.system.B.symm T.e) v
  simp only [LinearEquiv.apply_symm_apply] at hform
  rw [hrelative]
  simp only [LinearEquiv.mul_apply, SymplecticGeneration.transvectionEquiv_apply,
    neg_one_mul, neg_smul]
  rw [T.system.U_symm_transvection T.modelLaurentCyclic (T.system_sign_even he),
    map_sub, map_smul, LinearEquiv.symm_apply_apply]
  change v - (T.omegaForm T.e (T.system.B v)) • T.system.B.symm T.e = _
  rw [hform]
  abel

theorem canonical_relative_ne_one (T : HGM.Triple) :
    T.system.A.symm * T.system.B ≠ 1 := by
  intro h
  have hpair : T.system.B = T.system.A := by
    have hh := congrArg (fun g => T.system.A * g) h
    change T.system.A * (T.system.A⁻¹ * T.system.B) = T.system.A * 1 at hh
    simpa only [mul_inv_cancel_left, mul_one] using hh
  have hp := congrArg (fun g : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace =>
    g.toLinearMap.charpoly) hpair
  change T.system.B.toLinearMap.charpoly = T.system.A.toLinearMap.charpoly at hp
  rw [T.model_B_charpoly, T.model_A_charpoly] at hp
  apply T.g_eval_one_ne_zero
  rw [hp, T.f_eval_one]

theorem quintic_geometric_polynomial : geometricPolynomial 5 = phi5 := by
  norm_num [geometricPolynomial, Finset.sum_range_succ, phi5]
  ring

theorem quintic_base_eq : base5 = geometricBase 5 (by decide) (by decide) := by
  apply HGM.Triple.ext
  · rfl
  · apply CorePoly.ext
    exact quintic_geometric_polynomial.symm
  · rfl

theorem quintic_integer_denominator :
    (geometricIntegerPolynomial 5).map (Int.castRingHom ℝ) = base5.q.poly := by
  rw [geometricIntegerPolynomial_map, quintic_geometric_polynomial]
  rfl

theorem quintic_spectral_data :
    base5.d = 4 ∧ base5.f = (X - 1) ^ 4 ∧ base5.g = phi5 ∧
      base5.f.eval 0 = 1 ∧ base5.g.eval 0 = 1 := by
  refine ⟨rfl, base5_f, base5_g, ?_, ?_⟩
  · norm_num [base5_f]
  · norm_num [base5_g, phi5]

/-- The claimed order is exact, rather than merely a fifth-power identity. -/
theorem quintic_B_order : orderOf base5.system.B = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply (base5.model_B_pow_eq_one_iff 5).mpr
    rw [base5_g]
    refine ⟨X - 1, ?_⟩
    rw [← quintic_geometric_polynomial, geometricPolynomial_mul]
  · intro h
    apply base5.model_B_ne_one
    exact congrArg LinearEquiv.toLinearMap h

/-- The order statement transported to the literal companion realization,
using the proved simultaneous companion dictionary. -/
theorem quintic_companion_B_order :
    orderOf (CompanionCoordinates.system base5 (n := 3) rfl).B = 5 := by
  let sigma := CompanionCoordinates.sigma base5 (n := 3) rfl
  have hconj : linearAutConj sigma
      (CompanionCoordinates.system base5 (n := 3) rfl).B = base5.system.B := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨w, rfl⟩ := sigma.surjective v
    simp only [linearAutConj_apply, LinearEquiv.symm_apply_apply]
    exact CompanionCoordinates.sigma_B base5 rfl w
  have h := (linearAutConj sigma).orderOf_eq
    (CompanionCoordinates.system base5 (n := 3) rfl).B
  rw [hconj, quintic_B_order] at h
  exact h.symm

theorem quintic_single_unipotent_block :
    (base5.system.A.toLinearMap - 1) ^ 4 = 0 ∧
      ∃ b : Module.Basis (Fin 4) ℝ base5.ModelSpace,
        (∀ i, b i = ((base5.system.A.toLinearMap - 1) ^ (i : ℕ)) base5.e) ∧
        ∀ i, base5.system.A (b i) = b i +
          if hi : i.val + 1 < 4 then b ⟨i.val + 1, hi⟩ else 0 :=
  canonical_A_single_unipotent_block base5 base5_f

/-- The actual canonical form is symplectic, including nondegeneracy. -/
theorem quintic_form : base5.omegaForm.IsAlt ∧ base5.omegaForm.Nondegenerate :=
  ⟨base5.omegaForm_alternating (by decide), base5.omegaForm_nondegenerate⟩

theorem quintic_relative_transvection :
    base5.system.A.symm * base5.system.B =
      SymplecticGeneration.transvectionEquiv base5.omegaForm
        (base5.omegaForm_alternating (by decide)) (base5.system.B.symm base5.e) (-1) ∧
      base5.system.A.symm * base5.system.B ≠ 1 :=
  ⟨canonical_relative_transvection base5 (by decide), canonical_relative_ne_one base5⟩

/-- Thinness in the actual complex symplectic closure and the standard
integer lattice of the literal simultaneous companion representation. -/
theorem quintic_companion_thin :
    CompanionCoordinates.Thin base5 1 (geometricIntegerPolynomial 5)
      (by simp [base5, unitTriple]) quintic_integer_denominator := by
  have h := geometric_family_thin 5 (by decide) (by decide) (by decide) 0
  simpa only [Triple.raise_zero, ← quintic_base_eq] using h

/-- Its actual companion closure is the full four-dimensional symplectic
group, so the preceding infinite-index assertion has the claimed ambient
symplectic group. -/
theorem quintic_companion_symplectic_closure :
    HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis base5)
      (CompanionCoordinates.complexGeneratedGroup base5) =
        HGM.SymplecticGeneration.symplecticGroup base5.companionComplexOmega := by
  exact (base5.base_tower_initial_structure base5_positive.1 base5System).companion_dense

/-- The source's more general odd-`N` algebraic pair is a base, with precisely
the polynomial quotient stated there. -/
theorem odd_Dwork_algebraic_data (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).Base ∧
      (geometricBase N hN hodd).f = (X - 1) ^ (N - 1) ∧
      (geometricBase N hN hodd).g = geometricPolynomial N ∧
      geometricPolynomial N * (X - 1) = (X : ℝ[X]) ^ N - 1 :=
  ⟨geometricBase_isBase N hN hodd, geometricBase_Dwork_polynomials N hN hodd⟩

end HGM.Extras.Examples
