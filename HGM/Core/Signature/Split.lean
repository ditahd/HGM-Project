import HGM.Core.Blocks.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-!
# Splitting a finite ordered multiset of reciprocal root angles

Interpolating a weakly increasing list in `[0,π)` towards any strictly
increasing interior list gives distinct interior angles. Every cross-color
comparison with a fixed disjoint finite list is stable near the original
parameter. The associated products of reciprocal quadratics vary
coefficientwise continuously.

This file constructs spectral polynomial families only. It asserts no
existence or continuity of an invariant-form family.
-/

noncomputable section

open scoped BigOperators
open Filter Topology Polynomial

namespace HGM.Core.SignatureSplit

/-- The affine interpolation used to split repeated upper-half angles. -/
def splitAngle {n : ℕ} (a c : Fin n → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  (1 - ε) * a i + ε * c i

@[simp] theorem splitAngle_zero {n : ℕ} (a c : Fin n → ℝ) (i : Fin n) :
    splitAngle a c 0 i = a i := by simp [splitAngle]

theorem continuous_splitAngle {n : ℕ} (a c : Fin n → ℝ) (i : Fin n) :
    Continuous (fun ε : ℝ => splitAngle a c ε i) := by
  unfold splitAngle
  fun_prop

/-- A positive amount of a strictly ordered list breaks every original tie. -/
theorem splitAngle_strictMono {n : ℕ} (a c : Fin n → ℝ)
    (ha : Monotone a) (hc : StrictMono c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    StrictMono (splitAngle a c ε) := by
  intro i j hij
  have h₁ := mul_nonneg (sub_nonneg.mpr hε1.le) (sub_nonneg.mpr (ha hij.le))
  have h₂ := mul_pos hε (sub_pos.mpr (hc hij))
  unfold splitAngle
  nlinarith

/-- Both endpoint multiplicities disappear from the perturbed half-angle
list; the distinguished single root at `1` is kept separately. -/
theorem splitAngle_mem_Ioo {n : ℕ} (a c : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < Real.pi)
    (hc : ∀ i, 0 < c i ∧ c i < Real.pi)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (i : Fin n) :
    0 < splitAngle a c ε i ∧ splitAngle a c ε i < Real.pi := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hε1.le) (ha i).1
  have h₂ := mul_pos hε (hc i).1
  have h₃ := mul_pos (sub_pos.mpr hε1) (sub_pos.mpr (ha i).2)
  have h₄ := mul_pos hε (sub_pos.mpr (hc i).2)
  unfold splitAngle
  constructor <;> nlinarith

/-- A canonical strictly increasing target list; this also works for the
empty finite list without a separate case. -/
def targetAngle (n : ℕ) (i : Fin n) : ℝ :=
  Real.pi * (((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))

theorem targetAngle_strictMono (n : ℕ) : StrictMono (targetAngle n) := by
  intro i j hij
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  apply (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
  exact_mod_cast Nat.add_lt_add_right hij 1

theorem targetAngle_mem_Ioo (n : ℕ) (i : Fin n) :
    0 < targetAngle n i ∧ targetAngle n i < Real.pi := by
  have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hi : (((i.val + 1 : ℕ) : ℝ)) < ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right i.isLt 1
  constructor
  · unfold targetAngle
    positivity
  · unfold targetAngle
    calc
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left ((div_lt_one hd).mpr hi) Real.pi_pos
      _ = Real.pi := mul_one _

/-- A continuous scalar curve cannot change its comparison with a distinct
fixed value sufficiently near its base point. -/
theorem eventually_comparisons (f : ℝ → ℝ) (hf : ContinuousAt f 0) (b : ℝ)
    (hne : f 0 ≠ b) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (b < f ε ↔ b < f 0) ∧ (f ε < b ↔ f 0 < b) ∧ f ε ≠ b := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have he : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < b :=
      hf.eventually (isOpen_Iio.mem_nhds hab)
    filter_upwards [he] with ε hε
    exact ⟨iff_of_false (not_lt_of_ge hε.le) (not_lt_of_ge hab.le),
      iff_of_true hε hab, ne_of_lt hε⟩
  · have he : ∀ᶠ ε in 𝓝 (0 : ℝ), b < f ε :=
      hf.eventually (isOpen_Ioi.mem_nhds hba)
    filter_upwards [he] with ε hε
    exact ⟨iff_of_true hε hba,
      iff_of_false (not_lt_of_ge hε.le) (not_lt_of_ge hba.le), ne_of_gt hε⟩

/-- Finitely many disjoint red/blue pairs have one common neighborhood on
which all comparisons and all cross-color inequalities are preserved.
Repeated blue values are permitted. -/
theorem eventually_finite_comparisons {n m : ℕ} (f : ℝ → Fin n → ℝ)
    (hf : ∀ i, ContinuousAt (fun ε => f ε i) 0) (b : Fin m → ℝ)
    (hne : ∀ i k, f 0 i ≠ b k) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i k,
      (b k < f ε i ↔ b k < f 0 i) ∧
      (f ε i < b k ↔ f 0 i < b k) ∧ f ε i ≠ b k := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro k
  exact eventually_comparisons (fun ε => f ε i) (hf i) (b k) (hne i k)

/-- All cumulative blue multiplicity counts are stable on one common
neighborhood. This is valid with arbitrary repeated blue roots. -/
theorem eventually_finite_countBelow {n m : ℕ} (f : ℝ → Fin n → ℝ)
    (hf : ∀ i, ContinuousAt (fun ε => f ε i) 0) (b : Fin m → ℝ)
    (hne : ∀ i k, f 0 i ≠ b k) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i,
      HGM.Blocks.countBelow b (f ε i) = HGM.Blocks.countBelow b (f 0 i) := by
  classical
  filter_upwards [eventually_finite_comparisons f hf b hne] with ε hε
  intro i
  unfold HGM.Blocks.countBelow
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hε i k).1

theorem eventually_split_countBelow {n m : ℕ} (a c : Fin n → ℝ) (b : Fin m → ℝ)
    (hne : ∀ i k, a i ≠ b k) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i,
      HGM.Blocks.countBelow b (splitAngle a c ε i) = HGM.Blocks.countBelow b (a i) := by
  simpa only [splitAngle_zero] using eventually_finite_countBelow (splitAngle a c)
    (fun i => (continuous_splitAngle a c i).continuousAt) b (by simpa using hne)

/-- For zero original slots the limit here is the upper end `2π`, rather
than the chosen representative `0`. The resulting cyclic-cut correction is
handled separately in the sign-sum lemmas. -/
theorem eventually_reflected_countBelow {n m : ℕ} (a c : Fin n → ℝ) (b : Fin m → ℝ)
    (hne : ∀ i k, 2 * Real.pi - a i ≠ b k) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i,
      HGM.Blocks.countBelow b (2 * Real.pi - splitAngle a c ε i) =
        HGM.Blocks.countBelow b (2 * Real.pi - a i) := by
  simpa only [splitAngle_zero] using eventually_finite_countBelow
    (fun ε i => 2 * Real.pi - splitAngle a c ε i)
    (fun i => (continuous_const.sub (continuous_splitAngle a c i)).continuousAt)
    b (by simpa using hne)

/-- The upper and reflected lower roots remain cross-disjoint from a fixed
blue multiset on one common neighborhood of the original polynomial. -/
theorem eventually_split_cross_disjoint {n m : ℕ} (a c : Fin n → ℝ) (b : Fin m → ℝ)
    (hne : ∀ i k, a i ≠ b k) (href : ∀ i k, 2 * Real.pi - a i ≠ b k) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i k,
      splitAngle a c ε i ≠ b k ∧ 2 * Real.pi - splitAngle a c ε i ≠ b k := by
  have hp := eventually_finite_comparisons (splitAngle a c)
    (fun i => (continuous_splitAngle a c i).continuousAt) b (by simpa using hne)
  have hm := eventually_finite_comparisons (fun ε i => 2 * Real.pi - splitAngle a c ε i)
    (fun i => (continuous_const.sub (continuous_splitAngle a c i)).continuousAt)
    b (by simpa using href)
  filter_upwards [hp, hm] with ε hp hm
  exact fun i k => ⟨(hp i k).2.2, (hm i k).2.2⟩

/-- Convert an eventual neighborhood statement into an explicit positive
one-sided perturbation radius. -/
theorem exists_pos_radius {P : ℝ → Prop} (hP : ∀ᶠ ε in 𝓝 (0 : ℝ), P ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → P ε := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨δ, hδ, fun ε hε hεδ => hsub ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε] using hεδ

section Coefficients

variable {S : Type*} [TopologicalSpace S]

/-- Coefficientwise continuity is closed under polynomial multiplication;
the convolution at any fixed degree is a finite sum. -/
theorem continuous_coeff_mul (p q : S → ℝ[X])
    (hp : ∀ k, Continuous (fun s => (p s).coeff k))
    (hq : ∀ k, Continuous (fun s => (q s).coeff k)) (k : ℕ) :
    Continuous (fun s => (p s * q s).coeff k) := by
  simp only [Polynomial.coeff_mul]
  exact continuous_finset_sum _ (fun j _ => (hp j.1).mul (hq j.2))

/-- Products of any fixed finite collection of coefficientwise continuous
polynomial families have coefficientwise continuous coefficients. -/
theorem continuous_coeff_prod {ι : Type*} (s : Finset ι) (p : S → ι → ℝ[X])
    (hp : ∀ i ∈ s, ∀ k, Continuous (fun t => (p t i).coeff k)) (k : ℕ) :
    Continuous (fun t => (∏ i ∈ s, p t i).coeff k) := by
  classical
  revert hp k
  induction s using Finset.induction_on with
  | empty =>
    intro hp k
    simpa using (continuous_const : Continuous (fun _t : S => (1 : ℝ[X]).coeff k))
  | @insert i s hi ih =>
    intro hp k
    simp only [Finset.prod_insert hi]
    exact continuous_coeff_mul _ _ (hp i (Finset.mem_insert_self i s))
      (fun j => ih (fun l hl => hp l (Finset.mem_insert_of_mem hl)) j) k

theorem continuous_rootQuadratic_coeff (θ : S → ℝ) (hθ : Continuous θ) (k : ℕ) :
    Continuous (fun s => (HGM.Blocks.rootQuadratic (θ s)).coeff k) := by
  simp only [HGM.Blocks.rootQuadratic, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul]
  exact (continuous_const.sub
    ((continuous_const.mul (Real.continuous_cos.comp hθ)).mul continuous_const)).add continuous_const

/-- The odd-dimensional reciprocal spectral polynomial, with its single
distinguished factor at `1` and all remaining roots paired by inversion. -/
def oddReciprocalPolynomial {n : ℕ} (a : Fin n → ℝ) : ℝ[X] :=
  (X - 1) * ∏ i, HGM.Blocks.rootQuadratic (a i)

theorem continuous_oddReciprocalPolynomial_coeff {n : ℕ} (a : S → Fin n → ℝ)
    (ha : ∀ i, Continuous (fun s => a s i)) (k : ℕ) :
    Continuous (fun s => (oddReciprocalPolynomial (a s)).coeff k) := by
  apply continuous_coeff_mul _ _ (fun _ => continuous_const)
  exact fun k => continuous_coeff_prod Finset.univ
    (fun s i => HGM.Blocks.rootQuadratic (a s i))
    (fun i _ k => continuous_rootQuadratic_coeff _ (ha i) k) k

theorem continuous_splitPolynomial_coeff {n : ℕ} (a c : Fin n → ℝ) (k : ℕ) :
    Continuous (fun ε => (oddReciprocalPolynomial (splitAngle a c ε)).coeff k) :=
  continuous_oddReciprocalPolynomial_coeff (splitAngle a c)
    (continuous_splitAngle a c) k

end Coefficients

end HGM.Core.SignatureSplit
