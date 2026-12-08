import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.Linarith

/-!
# Ingredients for a nonnegative invariant observation

This file supplies independent ingredients for Part I, `lem:PF`:
closedness and invariance of the nonnegative dual cone, nontriviality by
separation, and extraction of a nonzero fixed vector from positive normalized
approximate fixed vectors.

The spectral steps are proved independently in `PerronSpectrum` and
`PerronNoDecay`; `PerronGrowth` supplies the scalar subsequence argument.
The proof of `lem:PF` is assembled in `PerronCesaro` and `PerronMain`.
No conditional approximation lemma below is by itself used as a substitute
for that spectral existence argument.
-/

namespace HGM.Perron

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cone of continuous observations nonnegative on a set. -/
def nonnegativeDual (K : Set E) : PointedCone ℝ (StrongDual ℝ E) where
  carrier := {l | ∀ x ∈ K, 0 ≤ l x}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    exact add_nonneg (hf x hx) (hg x hx)
  smul_mem' := by
    intro a f hf x hx
    exact mul_nonneg a.property (hf x hx)

@[simp] theorem mem_nonnegativeDual (K : Set E) (l : StrongDual ℝ E) :
    l ∈ nonnegativeDual K ↔ ∀ x ∈ K, 0 ≤ l x := Iff.rfl

/-- The dual cone is closed, independently of any closedness assumption on `K`. -/
theorem nonnegativeDual_closed (K : Set E) :
    IsClosed (nonnegativeDual K : Set (StrongDual ℝ E)) := by
  have heq : (nonnegativeDual K : Set (StrongDual ℝ E)) =
      ⋂ x ∈ K, {l : StrongDual ℝ E | 0 ≤ l x} := by
    ext l
    simp
  rw [heq]
  exact isClosed_biInter fun x _ =>
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ ℝ x).continuous)

/-- The transpose action preserves the nonnegative dual cone whenever the
original operator preserves the original cone. -/
theorem comp_mem_nonnegativeDual (K : Set E) (T : E →L[ℝ] E)
    (hT : ∀ x ∈ K, T x ∈ K) {l : StrongDual ℝ E}
    (hl : l ∈ nonnegativeDual K) : l.comp T ∈ nonnegativeDual K := by
  intro x hx
  exact hl (T x) (hT x hx)

/-- If `K` spans the space, its nonnegative dual cone contains no line. -/
theorem nonnegativeDual_salient (K : Set E)
    (hspan : Submodule.span ℝ K = ⊤) (l : StrongDual ℝ E)
    (hl : l ∈ nonnegativeDual K) (hnl : -l ∈ nonnegativeDual K) : l = 0 := by
  have hzero : ∀ x ∈ K, l x = 0 := by
    intro x hx
    apply le_antisymm
    · have h := hnl x hx
      simpa only [ContinuousLinearMap.neg_apply, neg_nonneg] using h
    · exact hl x hx
  have hker : Submodule.span ℝ K ≤ LinearMap.ker l.toLinearMap :=
    Submodule.span_le.mpr hzero
  rw [hspan] at hker
  have hlin : l.toLinearMap = 0 := LinearMap.ker_eq_top.mp (top_unique hker)
  ext x
  exact LinearMap.congr_fun hlin x

/-- Separation produces a nonzero nonnegative observation on every closed
cone that omits a point. This is the nontriviality step for the dual cone. -/
theorem exists_nonzero_nonnegative_of_not_mem (K : ProperCone ℝ E)
    {x : E} (hx : x ∉ K) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ l ∈ nonnegativeDual (K : Set E) := by
  obtain ⟨l, hl, hxneg⟩ := K.hyperplane_separation_point hx
  refine ⟨l, ?_, hl⟩
  intro hz
  simp only [hz, ContinuousLinearMap.zero_apply, lt_self_iff_false] at hxneg

/-- A salient closed cone in a nonzero space has a nonzero nonnegative dual
observation. Mathlib's `ProperCone` records closedness and convexity;
salience is stated explicitly to match the manuscript convention. -/
theorem exists_nonzero_nonnegative [Nontrivial E] (K : ProperCone ℝ E)
    (hK : ∀ x : E, x ∈ K → -x ∈ K → x = 0) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ l ∈ nonnegativeDual (K : Set E) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  by_cases hmem : x ∈ K
  · apply exists_nonzero_nonnegative_of_not_mem K
    exact fun hn => hx (hK x hmem hn)
  · exact exists_nonzero_nonnegative_of_not_mem K hmem

/-- Closed cones contain every convergent sum of their elements. -/
theorem tsum_mem_cone {ι : Type*} (K : PointedCone ℝ E)
    (hK : IsClosed (K : Set E)) (f : ι → E) (hf : ∀ i, f i ∈ K)
    (hs : Summable f) : (∑' i, f i) ∈ K := by
  apply hK.mem_of_tendsto hs.hasSum
  exact Eventually.of_forall fun s => K.sum_mem fun i _ => hf i

/-- Positivity is inherited by every forward power of an invariant operator. -/
theorem pow_mem_cone (K : PointedCone ℝ E) (T : E →L[ℝ] E)
    (hT : ∀ x ∈ K, T x ∈ K) {x : E} (hx : x ∈ K) (n : ℕ) :
    (T ^ n) x ∈ K := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ']
    exact hT _ ih

/-- The Neumann series, when convergent with nonnegative real parameter,
lies in the invariant closed cone. Summability is a separate spectral task. -/
theorem geometric_orbit_sum_mem (K : PointedCone ℝ E)
    (hK : IsClosed (K : Set E)) (T : E →L[ℝ] E)
    (hT : ∀ x ∈ K, T x ∈ K) (r : ℝ) (hr : 0 ≤ r)
    {x : E} (hx : x ∈ K)
    (hs : Summable (fun n : ℕ => r ^ n • (T ^ n) x)) :
    (∑' n : ℕ, r ^ n • (T ^ n) x) ∈ K := by
  apply tsum_mem_cone K hK _ _ hs
  exact fun n => K.smul_mem (pow_nonneg hr n) (pow_mem_cone K T hT hx n)

/-- A convergent geometric orbit series satisfies its resolvent equation. -/
theorem geometric_orbit_sum_equation (T : E →L[ℝ] E) (r : ℝ) (x : E)
    (hs : Summable (fun n : ℕ => r ^ n • (T ^ n) x)) :
    (∑' n : ℕ, r ^ n • (T ^ n) x) =
      x + r • T (∑' n : ℕ, r ^ n • (T ^ n) x) := by
  calc
    (∑' n : ℕ, r ^ n • (T ^ n) x) =
        r ^ 0 • (T ^ 0) x + ∑' n : ℕ, r ^ (n + 1) • (T ^ (n + 1)) x :=
      hs.tsum_eq_zero_add
    _ = x + (r • T) (∑' n : ℕ, r ^ n • (T ^ n) x) := by
      congr 1
      · simp
      · rw [(r • T).map_tsum hs]
        apply tsum_congr
        intro n
        simp only [pow_succ', ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.smul_apply, map_smul, smul_smul]
        rw [mul_comm r (r ^ n)]
    _ = x + r • T (∑' n : ℕ, r ^ n • (T ^ n) x) := rfl

/-- Compactness turns unit approximate fixed vectors in a closed set into a
nonzero actual fixed vector. This elementary extraction step does not use a
Perron or fixed-point existence theorem. -/
theorem exists_fixed_of_unit_approximation [FiniteDimensional ℝ E]
    (K : Set E) (hK : IsClosed K) (T : E →L[ℝ] E) (u : ℕ → E)
    (hu : ∀ n, u n ∈ K) (hnorm : ∀ n, ‖u n‖ = 1)
    (hres : Tendsto (fun n => T (u n) - u n) atTop (𝓝 0)) :
    ∃ v ∈ K, ‖v‖ = 1 ∧ T v = v := by
  have hsphere : ∀ n, u n ∈ Metric.sphere (0 : E) 1 := by
    intro n
    simpa only [Metric.mem_sphere, dist_zero_right] using hnorm n
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hsphere
  have hvK : v ∈ K := hK.mem_of_tendsto hlim (Eventually.of_forall fun n => hu (φ n))
  have hvnorm : ‖v‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hv
  have hlimres : Tendsto (fun n => T (u (φ n)) - u (φ n)) atTop (𝓝 (T v - v)) :=
    (T.continuous.tendsto v |>.comp hlim).sub hlim
  have hzero : T v - v = 0 :=
    tendsto_nhds_unique hlimres (hres.comp hφ.tendsto_atTop)
  exact ⟨v, hvK, hvnorm, sub_eq_zero.mp hzero⟩

/-- Normalization reduces a relative-residual estimate to unit approximate
fixed vectors. No lower bound on the norms is needed beyond nonvanishing. -/
theorem exists_fixed_of_relative_approximation [FiniteDimensional ℝ E]
    (K : PointedCone ℝ E) (hK : IsClosed (K : Set E)) (T : E →L[ℝ] E)
    (a : ℕ → E) (ha : ∀ n, a n ∈ K) (ha0 : ∀ n, a n ≠ 0)
    (hres : Tendsto (fun n => ‖T (a n) - a n‖ / ‖a n‖) atTop (𝓝 0)) :
    ∃ v ∈ K, v ≠ 0 ∧ T v = v := by
  let u : ℕ → E := fun n => ‖a n‖⁻¹ • a n
  have hu : ∀ n, u n ∈ K := by
    intro n
    exact K.smul_mem (inv_nonneg.mpr (norm_nonneg _)) (ha n)
  have hunorm : ∀ n, ‖u n‖ = 1 := by
    intro n
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha0 n))]
  have hures : Tendsto (fun n => T (u n) - u n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq : (fun n => ‖T (u n) - u n‖) =
        (fun n => ‖T (a n) - a n‖ / ‖a n‖) := by
      funext n
      dsimp [u]
      rw [map_smul, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact mul_comm _ _ |>.trans (div_eq_mul_inv _ _).symm
    rw [heq]
    exact hres
  obtain ⟨v, hv, hvnorm, hfixed⟩ :=
    exists_fixed_of_unit_approximation (K : Set E) hK T u hu hunorm hures
  refine ⟨v, hv, ?_, hfixed⟩
  intro hv0
  simp only [hv0, norm_zero, zero_ne_one] at hvnorm

/-- Pullback of continuous observations, as a continuous linear operator. -/
noncomputable def pullback (T : E →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip T

@[simp] theorem pullback_apply (T : E →L[ℝ] E) (l : StrongDual ℝ E) :
    pullback T l = l.comp T := rfl

/-- The exact compactness conclusion needed by `lem:PF`, after an analytic
construction of positive approximate invariant observations has been supplied.
The spectral construction is assembled separately in `PerronMain`. -/
theorem exists_invariant_observation_of_relative_approximation
    [FiniteDimensional ℝ E] (K : Set E) (T : E →L[ℝ] E)
    (a : ℕ → StrongDual ℝ E)
    (ha : ∀ n, ∀ x ∈ K, 0 ≤ a n x) (ha0 : ∀ n, a n ≠ 0)
    (hres : Tendsto (fun n => ‖(a n).comp T - a n‖ / ‖a n‖) atTop (𝓝 0)) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ (∀ x ∈ K, 0 ≤ l x) ∧ l.comp T = l := by
  obtain ⟨l, hl, hl0, hfix⟩ :=
    exists_fixed_of_relative_approximation (nonnegativeDual K)
      (nonnegativeDual_closed K) (pullback T) a ha ha0 hres
  exact ⟨l, hl0, hl, hfix⟩

/-- An interior primal vector controls the norm of every nonnegative dual
observation. This is the no-cancellation estimate for positive dual sums. -/
theorem norm_le_evaluation_div (K : Set E) (e : E) (ε : ℝ) (hε : 0 < ε)
    (hball : Metric.closedBall e ε ⊆ K) (l : StrongDual ℝ E)
    (hl : l ∈ nonnegativeDual K) : ‖l‖ ≤ l e / ε := by
  have he : e ∈ K := hball (by simp [hε.le])
  have hle : 0 ≤ l e := hl e he
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hle hε.le)
  intro x hx
  have hplus : e + ε • x ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, hx, mul_one,
      le_refl]
  have hminus : e + ε • (-x) ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, norm_neg,
      hx, mul_one, le_refl]
  have hp := hl _ hplus
  have hm := hl _ hminus
  simp only [map_add, map_smul, smul_eq_mul, map_neg] at hp hm
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h : -l x ≤ l e / ε := (le_div_iff₀ hε).2 (by nlinarith)
    linarith
  · exact (le_div_iff₀ hε).2 (by nlinarith)

/-- A single positive constant bounds positive dual norms by evaluation at any
interior primal vector. In particular a nonzero positive dual form is strictly
positive on such a vector. -/
theorem exists_norm_le_evaluation (K : Set E) {e : E} (he : e ∈ interior K) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ nonnegativeDual K, ‖l‖ ≤ C * l e := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  refine ⟨(r / 2)⁻¹, inv_pos.mpr (half_pos hr), ?_⟩
  intro l hl
  have hclosed : Metric.closedBall e (r / 2) ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  simpa only [div_eq_mul_inv, mul_comm] using
    norm_le_evaluation_div K e (r / 2) (half_pos hr) hclosed l hl

/-- Strict positivity on the interior, derived quantitatively from the norm
estimate rather than assumed as a property of the dual cone. -/
theorem evaluation_pos_of_nonzero (K : Set E) {e : E} (he : e ∈ interior K)
    {l : StrongDual ℝ E} (hl : l ∈ nonnegativeDual K) (hl0 : l ≠ 0) : 0 < l e := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_evaluation K he
  have hn : 0 < ‖l‖ := norm_pos_iff.mpr hl0
  have hb := hbound l hl
  nlinarith

/-- Positive dual vectors cannot cancel: their norm sum is controlled by the
norm of their vector sum using one interior primal vector. -/
theorem sum_norm_le_norm_sum (K : Set E) {e : E} (he : e ∈ interior K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (f : ℕ → StrongDual ℝ E),
      (∀ i ∈ s, f i ∈ nonnegativeDual K) →
      (∑ i ∈ s, ‖f i‖) ≤ C * ‖∑ i ∈ s, f i‖ := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_evaluation K he
  refine ⟨C * (‖e‖ + 1), mul_pos hC (by positivity), ?_⟩
  intro s f hf
  calc
    (∑ i ∈ s, ‖f i‖) ≤ ∑ i ∈ s, C * f i e :=
      Finset.sum_le_sum fun i hi => hbound (f i) (hf i hi)
    _ = C * (∑ i ∈ s, f i) e := by
      simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum]
    _ ≤ C * (‖∑ i ∈ s, f i‖ * ‖e‖) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact (le_abs_self _).trans ((∑ i ∈ s, f i).le_opNorm e)
    _ ≤ C * (‖e‖ + 1) * ‖∑ i ∈ s, f i‖ := by nlinarith [norm_nonneg (∑ i ∈ s, f i)]

end HGM.Perron
