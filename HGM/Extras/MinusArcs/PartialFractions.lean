import HGM.Extras.MinusArcs.Angles
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Exact Dwork partial fractions

These are the denominator-cleared polynomial identities of
the minus-arc flag construction, Lemma `lem:partial-fractions`. They follow from Lagrange
interpolation at the actual distinct positive angle coordinates `w θ`.
Homogenization makes the substitution `z = (1+t)^2/t` polynomial, so no
generating-function identity is assumed.
-/

noncomputable section
namespace HGM.Dwork

open Polynomial
open scoped BigOperators

private theorem homogenize_node_product {T : Finset ℝ} {θ : ℝ} (hθ : θ ∈ T) :
    (∏ φ ∈ T.erase θ, (X - C (w φ) : ℝ[X])).homogenize (T.card - 1) =
      ∏ φ ∈ T.erase θ,
        (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (w φ) * MvPolynomial.X 1) := by
  have hdeg : ∀ φ ∈ T.erase θ, (X - C (w φ) : ℝ[X]).natDegree ≤ 1 := by
    intro φ _
    simp
  have hp := Polynomial.homogenize_finsetProd (n := fun _ : ℝ => 1) hdeg
  have hcard : (∑ _φ ∈ T.erase θ, (1 : ℕ)) = T.card - 1 := by
    simp [Finset.card_erase_of_mem hθ]
  rw [hcard] at hp
  rw [hp]
  apply Finset.prod_congr rfl
  intro φ _
  simp [Polynomial.homogenize_sub, Polynomial.homogenize_X]

private theorem delta_homogeneous (θ : ℝ) :
    (1 + X : ℝ[X]) ^ 2 - C (w θ) * X = delta θ := by
  simp only [w, delta, map_add, map_mul, map_ofNat]
  ring

/-- Homogenized Lagrange interpolation for a monomial at the actual angle
nodes, followed by the polynomial substitution `z=(1+t)^2`, `h=t`. -/
theorem partial_fractions_monomial {T : Finset ℝ}
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) (k : ℕ) (hk : k < T.card) :
    (∑ θ ∈ T, C (w θ ^ k / (∏ φ ∈ T.erase θ, (w θ - w φ))) *
      (∏ φ ∈ T.erase θ, delta φ)) =
      ((1 + X : ℝ[X]) ^ 2) ^ k * X ^ (T.card - 1 - k) := by
  have hdegree : (X ^ k : ℝ[X]).degree < (T.card : WithBot ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast hk
  have hlag := Lagrange.eq_interpolate (w_injOn hT) hdegree
  rw [Lagrange.interpolate_eq_sum] at hlag
  simp only [eval_pow, eval_X] at hlag
  have hhom := congrArg (fun p : ℝ[X] => p.homogenize (T.card - 1)) hlag
  dsimp only at hhom
  rw [Polynomial.homogenize_X_pow (by omega), Polynomial.homogenize_finsetSum] at hhom
  simp only [Polynomial.homogenize_C_mul] at hhom
  have hprod :
      (∑ θ ∈ T, MvPolynomial.C (w θ ^ k / (∏ φ ∈ T.erase θ, (w θ - w φ))) *
        (∏ φ ∈ T.erase θ, (X - C (w φ) : ℝ[X])).homogenize (T.card - 1)) =
      ∑ θ ∈ T, MvPolynomial.C (w θ ^ k / (∏ φ ∈ T.erase θ, (w θ - w φ))) *
        (∏ φ ∈ T.erase θ,
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (w φ) * MvPolynomial.X 1)) := by
    apply Finset.sum_congr rfl
    intro θ hθ
    rw [homogenize_node_product hθ]
  rw [hprod] at hhom
  have hev := congrArg (MvPolynomial.aeval ![(1 + X : ℝ[X]) ^ 2, X]) hhom
  simp only [map_mul, map_pow, map_sum, map_prod, map_sub,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, delta_homogeneous] at hev
  exact hev.symm

/-- First denominator-cleared identity of `lem:partial-fractions`. -/
theorem partial_fractions_polynomial {T : Finset ℝ} (hne : T.Nonempty)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    (∑ θ ∈ T, C (epsilon T θ) * (∏ φ ∈ T.erase θ, delta φ)) =
      (1 + X : ℝ[X]) ^ (2 * T.card - 2) := by
  have hk : T.card - 1 < T.card := by have := hne.card_pos; omega
  calc
    (∑ θ ∈ T, C (epsilon T θ) * (∏ φ ∈ T.erase θ, delta φ)) =
        ∑ θ ∈ T, C (w θ ^ (T.card - 1) /
          (∏ φ ∈ T.erase θ, (w θ - w φ))) * (∏ φ ∈ T.erase θ, delta φ) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      rw [epsilon_of_mem hθ]
    _ = ((1 + X : ℝ[X]) ^ 2) ^ (T.card - 1) * X ^ (T.card - 1 - (T.card - 1)) :=
      partial_fractions_monomial hT (T.card - 1) hk
    _ = (1 + X : ℝ[X]) ^ (2 * T.card - 2) := by
      rw [Nat.sub_self, pow_zero, mul_one, ← pow_mul]
      congr 1
      omega

/-- Second denominator-cleared identity of `lem:partial-fractions`, with the
source's necessary two-node hypothesis. -/
theorem partial_fractions_div_w_polynomial {T : Finset ℝ} (hcard : 2 ≤ T.card)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    (∑ θ ∈ T, C (epsilon T θ / w θ) * (∏ φ ∈ T.erase θ, delta φ)) =
      X * (1 + X : ℝ[X]) ^ (2 * T.card - 4) := by
  have hexp : T.card - 1 = T.card - 2 + 1 := by omega
  have hweight (θ : ℝ) (hθ : θ ∈ T) :
      epsilon T θ / w θ = w θ ^ (T.card - 2) /
        (∏ φ ∈ T.erase θ, (w θ - w φ)) := by
    rw [epsilon_of_mem hθ, hexp, pow_succ]
    field_simp [(w_pos (hT θ hθ)).ne', epsilon_denominator_ne_zero hT hθ]
  calc
    (∑ θ ∈ T, C (epsilon T θ / w θ) * (∏ φ ∈ T.erase θ, delta φ)) =
        ∑ θ ∈ T, C (w θ ^ (T.card - 2) /
          (∏ φ ∈ T.erase θ, (w θ - w φ))) * (∏ φ ∈ T.erase θ, delta φ) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      rw [hweight θ hθ]
    _ = ((1 + X : ℝ[X]) ^ 2) ^ (T.card - 2) * X ^ (T.card - 1 - (T.card - 2)) :=
      partial_fractions_monomial hT (T.card - 2) (by omega)
    _ = X * (1 + X : ℝ[X]) ^ (2 * T.card - 4) := by
      rw [show T.card - 1 - (T.card - 2) = 1 by omega, pow_one, ← pow_mul,
        show 2 * (T.card - 2) = 2 * T.card - 4 by omega, mul_comm]

private theorem weighted_series_eq_sum (T : Finset ℝ) (a : ℝ → ℝ) (H : ℕ → ℝ → ℝ) :
    PowerSeries.mk (fun n : ℕ => ∑ θ ∈ T, a θ * H n θ) =
      ∑ θ ∈ T, PowerSeries.C (a θ) * PowerSeries.mk (fun n : ℕ => H n θ) := by
  ext n
  simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]

private theorem coe_weighted_complements (T : Finset ℝ) (a : ℝ → ℝ) :
    ((∑ θ ∈ T, C (a θ) * (∏ φ ∈ T.erase θ, delta φ) : ℝ[X]) : PowerSeries ℝ) =
      ∑ θ ∈ T, PowerSeries.C (a θ) *
        ((∏ φ ∈ T.erase θ, delta φ : ℝ[X]) : PowerSeries ℝ) := by
  change Polynomial.coeToPowerSeries.ringHom (∑ θ ∈ T, C (a θ) *
    (∏ φ ∈ T.erase θ, delta φ)) = _
  simp only [map_sum, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]

private theorem weighted_series_mul_deltaSet (T : Finset ℝ) (a : ℝ → ℝ)
    (H : ℕ → ℝ → ℝ) (R : PowerSeries ℝ)
    (hH : ∀ θ ∈ T, PowerSeries.mk (fun n : ℕ => H n θ) * (delta θ : PowerSeries ℝ) = R) :
    PowerSeries.mk (fun n : ℕ => ∑ θ ∈ T, a θ * H n θ) *
      (deltaSet T : PowerSeries ℝ) =
      R * ((∑ θ ∈ T, C (a θ) * (∏ φ ∈ T.erase θ, delta φ) : ℝ[X]) : PowerSeries ℝ) := by
  rw [weighted_series_eq_sum, coe_weighted_complements, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ hθ
  have hfactor : deltaSet T = delta θ * (∏ φ ∈ T.erase θ, delta φ) :=
    (Finset.mul_prod_erase T delta hθ).symm
  rw [hfactor, Polynomial.coe_mul]
  calc
    PowerSeries.C (a θ) * PowerSeries.mk (fun n : ℕ => H n θ) *
        ((delta θ : PowerSeries ℝ) * ((∏ φ ∈ T.erase θ, delta φ : ℝ[X]) : PowerSeries ℝ)) =
      PowerSeries.C (a θ) *
        (PowerSeries.mk (fun n : ℕ => H n θ) * (delta θ : PowerSeries ℝ)) *
          ((∏ φ ∈ T.erase θ, delta φ : ℝ[X]) : PowerSeries ℝ) := by ring
    _ = R * (PowerSeries.C (a θ) *
        ((∏ φ ∈ T.erase θ, delta φ : ℝ[X]) : PowerSeries ℝ)) := by
      rw [hH θ hθ]
      ring

/-- The weighted `U` generating identity, derived from the actual angle
recurrence and the first partial-fraction polynomial identity. -/
theorem average_U_series_mul_deltaSet {T : Finset ℝ} (hne : T.Nonempty)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => average T (fun θ => U (n : ℤ) θ)) *
      (deltaSet T : PowerSeries ℝ) =
      PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℝ) ^ (2 * T.card - 2) := by
  unfold average
  rw [weighted_series_mul_deltaSet T (epsilon T) (fun n θ => U (n : ℤ) θ)
    PowerSeries.X (fun θ hθ => U_series_mul_delta θ (hT θ hθ)),
    partial_fractions_polynomial hne hT]
  simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]

/-- The weighted `D` generating identity, derived from actual angle
recurrences, with no generating-function hypothesis supplied by the caller. -/
theorem average_D_series_mul_deltaSet {T : Finset ℝ} (hne : T.Nonempty)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => average T (fun θ => D (n : ℤ) θ)) *
      (deltaSet T : PowerSeries ℝ) =
      (1 + PowerSeries.X : PowerSeries ℝ) ^ (2 * T.card - 1) := by
  unfold average
  rw [weighted_series_mul_deltaSet T (epsilon T) (fun n θ => D (n : ℤ) θ)
    (1 + PowerSeries.X) (fun θ hθ => D_series_mul_delta θ (hT θ hθ)),
    partial_fractions_polynomial hne hT]
  simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [← pow_succ']
  congr 1
  have := hne.card_pos
  omega

/-- The reciprocal-node weighted `D` generating identity. The two-node
hypothesis is exactly the one required by the partial-fraction numerator. -/
theorem average_D_div_w_series_mul_deltaSet {T : Finset ℝ} (hcard : 2 ≤ T.card)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => average T (fun θ => D (n : ℤ) θ / w θ)) *
      (deltaSet T : PowerSeries ℝ) =
      PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℝ) ^ (2 * T.card - 3) := by
  have havg (n : ℕ) : average T (fun θ => D (n : ℤ) θ / w θ) =
      ∑ θ ∈ T, (epsilon T θ / w θ) * D (n : ℤ) θ := by
    unfold average
    apply Finset.sum_congr rfl
    intro θ _
    ring
  simp_rw [havg]
  rw [weighted_series_mul_deltaSet T (fun θ => epsilon T θ / w θ)
    (fun n θ => D (n : ℤ) θ) (1 + PowerSeries.X)
    (fun θ hθ => D_series_mul_delta θ (hT θ hθ)),
    partial_fractions_div_w_polynomial hcard hT]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
  calc
    (1 + PowerSeries.X) *
        (PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℝ) ^ (2 * T.card - 4)) =
      PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℝ) ^ (2 * T.card - 4 + 1) := by
        rw [pow_succ']
        ring
    _ = _ := by congr 2; omega

end HGM.Dwork
