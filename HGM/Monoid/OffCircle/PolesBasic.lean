import HGM.Monoid.OffCircle.Canonical
import HGM.Monoid.OffCircle.Root
import HGM.Monoid.Triples.System
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Reduced rational poles and the actual off-circle resolvent response. -/

noncomputable section

open Polynomial

namespace HGM.Monoid.Triples.OffCirclePoles

section ReducedPoles

variable {K : Type*} [Field K]

/-- A pole is a root of the actual reduced denominator of a rational function. -/
def IsPole (F : RatFunc K) (z : K) : Prop := F.denom.IsRoot z

/-- Pole order is measured in the actual reduced denominator. -/
def poleOrder (F : RatFunc K) (z : K) : ℕ := F.denom.rootMultiplicity z

theorem isPole_iff_order_pos (F : RatFunc K) (z : K) :
    IsPole F z ↔ 0 < poleOrder F z := by
  exact (Polynomial.rootMultiplicity_pos (RatFunc.denom_ne_zero F)).symm

theorem numerator_ne_zero_at_pole (F : RatFunc K) (z : K) (hz : IsPole F z) :
    F.num.eval z ≠ 0 := by
  intro hn
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom F
  have hh := congrArg (Polynomial.eval z) hab
  change F.denom.eval z = 0 at hz
  simp only [eval_add, eval_mul, eval_one, hn, hz, mul_zero, add_zero] at hh
  exact zero_ne_one hh

/-- A local pole certificate is a nonzero regular rational factor divided
by the indicated power of the local parameter. -/
def LocalPoleCertificate (F : RatFunc K) (z : K) (m : ℕ) : Prop :=
  0 < m ∧ ∃ P Q : K[X], P.eval z ≠ 0 ∧ Q.eval z ≠ 0 ∧
    F = (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) /
      (RatFunc.X - RatFunc.C z) ^ m

/-- The reduced-denominator definition has the usual faithful local
interpretation: multiplying by `(t-z)^m` leaves a regular nonzero factor. -/
theorem localPoleCertificate (F : RatFunc K) (z : K) (hz : IsPole F z) :
    LocalPoleCertificate F z (poleOrder F z) := by
  obtain ⟨Q, hQ, hnot⟩ :=
    F.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (RatFunc.denom_ne_zero F) z
  refine ⟨(isPole_iff_order_pos F z).mp hz, F.num, Q,
    numerator_ne_zero_at_pole F z hz, ?_, ?_⟩
  · intro hzero
    exact hnot (Polynomial.dvd_iff_isRoot.mpr hzero)
  · change F.denom = (X - C z) ^ poleOrder F z * Q at hQ
    calc
      F = algebraMap K[X] (RatFunc K) F.num /
          algebraMap K[X] (RatFunc K) F.denom := (RatFunc.num_div_denom F).symm
      _ = algebraMap K[X] (RatFunc K) F.num /
          algebraMap K[X] (RatFunc K) ((X - C z) ^ poleOrder F z * Q) :=
        congrArg (fun D : K[X] => algebraMap K[X] (RatFunc K) F.num /
          algebraMap K[X] (RatFunc K) D) hQ
      _ = _ := by
        rw [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        rw [div_mul_eq_div_div, div_right_comm]

theorem pole_of_uncancelled_fraction (F : RatFunc K) (P D : K[X]) (z : K)
    (hF : F = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) D)
    (hD : D ≠ 0) (hDz : D.eval z = 0) (hPz : P.eval z ≠ 0) : IsPole F z := by
  have hc := (RatFunc.num_mul_eq_mul_denom_iff hD).mpr hF
  have he := congrArg (Polynomial.eval z) hc
  simp only [eval_mul, hDz, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hPz

/-- A nonvanishing numerator prevents any reduction from changing the pole order. -/
theorem poleOrder_of_uncancelled_fraction (F : RatFunc K) (P D : K[X]) (z : K)
    (hF : F = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) D)
    (hD : D ≠ 0) (hDz : D.eval z = 0) (hPz : P.eval z ≠ 0) :
    poleOrder F z = D.rootMultiplicity z := by
  have hpole := pole_of_uncancelled_fraction F P D z hF hD hDz hPz
  have hn := numerator_ne_zero_at_pole F z hpole
  have hnum : F.num ≠ 0 := by intro h; simp [h] at hn
  have hP : P ≠ 0 := by intro h; simp [h] at hPz
  have hc := (RatFunc.num_mul_eq_mul_denom_iff hD).mpr hF
  have hm := congrArg (Polynomial.rootMultiplicity z) hc
  rw [rootMultiplicity_mul (mul_ne_zero hnum hD),
    rootMultiplicity_mul (mul_ne_zero hP (RatFunc.denom_ne_zero F)),
    rootMultiplicity_eq_zero hn, rootMultiplicity_eq_zero hPz, zero_add, zero_add] at hm
  exact hm.symm

theorem denominator_root_of_pole_fraction (F : RatFunc K) (P D : K[X]) (z : K)
    (hF : F = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) D)
    (hz : IsPole F z) : D.eval z = 0 := by
  have hdiv : F.denom ∣ D := by
    rw [hF]
    exact RatFunc.denom_div_dvd P D
  obtain ⟨Q, hQ⟩ := hdiv
  rw [hQ, eval_mul, show F.denom.eval z = 0 from hz, zero_mul]

end ReducedPoles

private theorem complexMap_nonzero :
    nonZeroDivisors ℝ[X] ≤
      (nonZeroDivisors ℂ[X]).comap (Polynomial.mapRingHom (algebraMap ℝ ℂ)) := by
    intro P hP
    change P.map (algebraMap ℝ ℂ) ∈ nonZeroDivisors ℂ[X]
    exact mem_nonZeroDivisors_of_ne_zero (Polynomial.map_ne_zero
      (nonZeroDivisors.ne_zero hP))

/-- Faithful extension of the real rational function to complex coefficients. -/
def complexify : RatFunc ℝ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℝ ℂ)) complexMap_nonzero

theorem complexify_injective : Function.Injective complexify := complexify.injective

theorem complexify_fraction (P D : ℝ[X]) :
    complexify (algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) D) =
      algebraMap ℂ[X] (RatFunc ℂ) (P.map (algebraMap ℝ ℂ)) /
        algebraMap ℂ[X] (RatFunc ℂ) (D.map (algebraMap ℝ ℂ)) := by
  exact RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap ℝ ℂ)) complexMap_nonzero P D

def numerator (d : ℕ) : ℝ[X] := (1 + X) ^ (d - 1)

def denominator (d : ℕ) : ℝ[X] :=
  (1 - X) ^ (d - 2) * (1 + 3 * X + X ^ 2)

@[simp] theorem denominator_eval_zero (d : ℕ) : (denominator d).eval 0 = 1 := by
  norm_num [denominator]

theorem denominator_ne_zero (d : ℕ) : denominator d ≠ 0 := by
  intro h
  have hh := denominator_eval_zero d
  simp [h] at hh

/-- This is the literal generic rational resolvent of the canonical triple. -/
def realResponse (d : ℕ) (hd : 3 ≤ d) : RatFunc ℝ :=
  HGM.Reversible.rationalResponse (offCircleTriple d hd).system

theorem realResponse_eq_W_div (d : ℕ) (hd : 3 ≤ d) :
    realResponse d hd = (offCircleTriple d hd).W / (1 + RatFunc.X) := by
  rw [realResponse, HGM.Reversible.rationalResponse, HGM.Triple.system_levelt_function]

theorem realResponse_eq_fraction (d : ℕ) (hd : 3 ≤ d) :
    realResponse d hd = algebraMap ℝ[X] (RatFunc ℝ) (numerator d) /
      algebraMap ℝ[X] (RatFunc ℝ) (denominator d) := by
  have hs : (denominator d : PowerSeries ℝ) * (offCircleTriple d hd).system.response =
      (numerator d : PowerSeries ℝ) := by
    rw [HGM.Triple.system_response]
    rw [show denominator d = (offCircleTriple d hd).delta from
      (offCircleTriple_delta d hd).symm]
    rw [show numerator d = (offCircleTriple d hd).responseNumerator from
      (offCircleTriple_responseNumerator d hd).symm]
    exact (offCircleTriple d hd).delta_mul_responseSeries
  have hf := HGM.Reversible.function_eq_fraction_of_response_identity
    (offCircleTriple d hd).system (numerator d) (denominator d) (denominator_ne_zero d) hs
  have hp : (1 + (RatFunc.X : RatFunc ℝ)) ≠ 0 := by
    have hh : (1 + (Polynomial.X : ℝ[X])) ≠ 0 := by
      intro hz
      have he := congrArg (Polynomial.eval 0) hz
      norm_num at he
    simpa only [map_add, map_one, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero hh
  rw [realResponse, HGM.Reversible.rationalResponse, hf, map_mul, map_add, map_one,
    RatFunc.algebraMap_X]
  have hD : algebraMap ℝ[X] (RatFunc ℝ) (denominator d) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (denominator_ne_zero d)
  field_simp [hp, hD]

/-- The same actual response viewed on the complex affine line. -/
def response (d : ℕ) (hd : 3 ≤ d) : RatFunc ℂ := complexify (realResponse d hd)

theorem response_eq_fraction (d : ℕ) (hd : 3 ≤ d) :
    response d hd =
      algebraMap ℂ[X] (RatFunc ℂ) ((numerator d).map (algebraMap ℝ ℂ)) /
        algebraMap ℂ[X] (RatFunc ℂ) ((denominator d).map (algebraMap ℝ ℂ)) := by
  rw [response, realResponse_eq_fraction, complexify_fraction]

end HGM.Monoid.Triples.OffCirclePoles
