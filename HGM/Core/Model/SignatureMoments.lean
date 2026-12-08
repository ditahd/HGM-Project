import HGM.Core.Model.Form
import HGM.Core.LinearAlgebra.CyclicBasis
import HGM.Core.Model.Response
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Continuous response moments of the canonical invariant form

The fixed-denominator response coefficients satisfy a finite triangular
recursion. Consequently their dependence on the spectral coefficients is
continuous, without choosing eigenvectors or varying coordinate spaces.
-/

noncomputable section

namespace HGM.Triple

/-- The actual distinguished response at a nonnegative integer. -/
theorem e_nat_eq_response_coeff (T : HGM.Triple) (n : ℕ) :
    T.e (n : ℤ) = PowerSeries.coeff n T.responseSeries := by
  rw [← T.positivePart_e, Sequence.positivePart_coeff]

/-- Fixed-denominator coefficient recursion, valid at every index, including
zero. Its right hand side involves only earlier response coefficients. -/
theorem response_coeff_recursion (T : HGM.Triple) (n : ℕ) :
    PowerSeries.coeff n T.responseSeries = T.responseNumerator.coeff n -
      ∑ k ∈ Finset.range n, T.delta.coeff (k + 1) *
        PowerSeries.coeff (n - (k + 1)) T.responseSeries := by
  have h := congrArg (fun F : PowerSeries ℝ => PowerSeries.coeff n F)
    T.delta_mul_responseSeries
  change PowerSeries.coeff n ((T.delta : PowerSeries ℝ) * T.responseSeries) =
    PowerSeries.coeff n (T.responseNumerator : PowerSeries ℝ) at h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Polynomial.coeff_coe] at h
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, T.delta_coeff_zero, one_mul] at h
  linarith

/-- Coefficientwise continuous spectral data give continuous actual response
moments. No nonsingularity or simple-spectrum hypothesis is needed here. -/
theorem continuous_response_coeff {S : Type*} [TopologicalSpace S]
    (T : S → HGM.Triple)
    (hN : ∀ n, Continuous (fun s => (T s).responseNumerator.coeff n))
    (hδ : ∀ n, Continuous (fun s => (T s).delta.coeff n)) (n : ℕ) :
    Continuous (fun s => PowerSeries.coeff n (T s).responseSeries) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq : (fun s => PowerSeries.coeff n (T s).responseSeries) =
        (fun s => (T s).responseNumerator.coeff n -
          ∑ k ∈ Finset.range n, (T s).delta.coeff (k + 1) *
            PowerSeries.coeff (n - (k + 1)) (T s).responseSeries) :=
      funext (fun s => (T s).response_coeff_recursion n)
    rw [heq]
    apply (hN n).sub
    apply continuous_finset_sum
    intro k hk
    apply (hδ (k + 1)).mul
    apply ih
    have hk' := Finset.mem_range.mp hk
    omega

/-- The corresponding assertion for the canonical bilateral sequence. -/
theorem continuous_e_nat {S : Type*} [TopologicalSpace S]
    (T : S → HGM.Triple)
    (hN : ∀ n, Continuous (fun s => (T s).responseNumerator.coeff n))
    (hδ : ∀ n, Continuous (fun s => (T s).delta.coeff n)) (n : ℕ) :
    Continuous (fun s => (T s).e (n : ℤ)) := by
  simpa only [e_nat_eq_response_coeff] using continuous_response_coeff T hN hδ n

/-- Division by `1+X` is triangular in the fixed spectral coefficients. -/
theorem responseNumerator_coeff_succ (T : HGM.Triple) (n : ℕ) :
    T.responseNumerator.coeff (n + 1) =
      T.nu * (T.f.coeff (n + 1) * (-1 : ℝ) ^ (n + 1)) -
        T.responseNumerator.coeff n := by
  have h := congrArg (fun P : Polynomial ℝ => P.coeff (n + 1))
    T.responseNumerator_mul
  change ((1 + Polynomial.X) * T.responseNumerator).coeff (n + 1) =
    (Polynomial.C T.nu * T.f.comp (-Polynomial.X)).coeff (n + 1) at h
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    Polynomial.coeff_C_mul, coeff_comp_neg_X_real] at h
  linarith

/-- With fixed dimension, continuity of `f` coefficientwise gives continuity
of its normalized response numerator, even when endpoint multiplicities change. -/
theorem continuous_responseNumerator_coeff {S : Type*} [TopologicalSpace S]
    (T : S → HGM.Triple) (D : ℕ) (hd : ∀ s, (T s).d = D)
    (hF : ∀ n, Continuous (fun s => (T s).f.coeff n)) (n : ℕ) :
    Continuous (fun s => (T s).responseNumerator.coeff n) := by
  have hν : Continuous (fun s => (T s).nu) := by
    have heq : (fun s => (T s).nu) = (fun _ : S => (-1 : ℝ) ^ D) := by
      funext s
      simp only [nu, hd s]
    rw [heq]
    exact continuous_const
  induction n with
  | zero =>
    simpa only [responseNumerator_coeff_zero] using
      (continuous_const : Continuous (fun _ : S => (1 : ℝ)))
  | succ n ih =>
    have heq : (fun s => (T s).responseNumerator.coeff (n + 1)) =
        (fun s => (T s).nu * ((T s).f.coeff (n + 1) * (-1 : ℝ) ^ (n + 1)) -
          (T s).responseNumerator.coeff n) :=
      funext (fun s => (T s).responseNumerator_coeff_succ n)
    rw [heq]
    exact (hν.mul ((hF (n + 1)).mul continuous_const)).sub ih

/-- Reflection of the spectral denominator preserves coefficientwise continuity. -/
theorem continuous_delta_coeff {S : Type*} [TopologicalSpace S]
    (T : S → HGM.Triple)
    (hG : ∀ n, Continuous (fun s => (T s).g.coeff n)) (n : ℕ) :
    Continuous (fun s => (T s).delta.coeff n) := by
  simpa only [delta, coeff_comp_neg_X_real] using (hG n).mul
    (continuous_const : Continuous (fun _ : S => (-1 : ℝ) ^ n))

/-- Canonical moments are continuous in a fixed-dimensional spectral family.
This permits changing root multiplicities while retaining the actual model. -/
theorem continuous_e_nat_of_spectral_coeff {S : Type*} [TopologicalSpace S]
    (T : S → HGM.Triple) (D : ℕ) (hd : ∀ s, (T s).d = D)
    (hF : ∀ n, Continuous (fun s => (T s).f.coeff n))
    (hG : ∀ n, Continuous (fun s => (T s).g.coeff n)) (n : ℕ) :
    Continuous (fun s => (T s).e (n : ℤ)) :=
  continuous_e_nat T (continuous_responseNumerator_coeff T D hd hF)
    (continuous_delta_coeff T hG) n

end HGM.Triple
