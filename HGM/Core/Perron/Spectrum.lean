import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Subexponential growth from complex spectrum

The complex spectral hypothesis in the cone Perron argument implies an
exponential bound with every rate greater than one. These bounds are derived
from Gelfand's formula, not assumed as replacement spectral hypotheses.
-/

noncomputable section

namespace HGM.Perron

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

/-- Gelfand's formula gives a uniform exponential bound for any rate above
one when the complex spectrum is contained in the closed unit disc. -/
theorem norm_pow_le_of_spectrum_le_one
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) (ha : ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * r ^ n := by
  have hrad : spectralRadius ℂ a ≤ 1 := by
    apply iSup₂_le
    intro z hz
    exact_mod_cast ha z hz
  have hfinite : spectralRadius ℂ a ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hrad
  have ht : Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / n : ℝ)) atTop
      (𝓝 (spectralRadius ℂ a).toReal) := by
    have h := (ENNReal.tendsto_toReal hfinite).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a)
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      using h
  have hradr : (spectralRadius ℂ a).toReal < r := by
    have hle : (spectralRadius ℂ a).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hrad
    exact hle.trans_lt hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hradr)
  let C : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), ‖a ^ i‖ / r ^ i
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsum : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖a ^ i‖ / r ^ i :=
    Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro n
  by_cases hn : n < N + 1
  · have hterm : ‖a ^ n‖ / r ^ n ≤ ∑ i ∈ Finset.range (N + 1), ‖a ^ i‖ / r ^ i :=
      Finset.single_le_sum (f := fun i : ℕ => ‖a ^ i‖ / r ^ i)
        (fun i _ => div_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        (Finset.mem_range.mpr hn)
    apply (div_le_iff₀ (pow_pos hr0 n)).mp
    dsimp [C]
    linarith
  · have hn0 : n ≠ 0 := by omega
    have hroot : ‖a ^ n‖ ^ ((n : ℝ)⁻¹) < r := by
      simpa only [one_div] using hN n (by omega)
    have hpow : ‖a ^ n‖ ≤ r ^ n := by
      rw [← Real.rpow_inv_natCast_pow (norm_nonneg _) hn0]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hroot.le n
    exact hpow.trans (le_mul_of_one_le_left (pow_nonneg hr0.le _) (by dsimp [C]; linarith))

section RealOperators

open Module

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- The complex matrix of a real operator in the given basis. Its spectrum
is precisely the complex spectrum used in the real finite-dimensional theory. -/
def complexMatrix (b : Basis ι ℝ E) (T : E →L[ℝ] E) : Matrix ι ι ℂ :=
  (LinearMap.toMatrix b b T.toLinearMap).map Complex.ofRealHom

@[simp] theorem complexMatrix_pow (b : Basis ι ℝ E) (T : E →L[ℝ] E) (n : ℕ) :
    complexMatrix b (T ^ n) = complexMatrix b T ^ n := by
  unfold complexMatrix
  rw [show (T ^ n).toLinearMap = T.toLinearMap ^ n from
    (ContinuousLinearMap.toLinearMapRingHom : (E →L[ℝ] E) →+* (E →ₗ[ℝ] E)).map_pow T n]
  rw [← LinearMap.toMatrix_pow, Matrix.map_pow]

/-- Complexification preserves the coordinate matrix operator norm. -/
theorem norm_complexMatrix (b : Basis ι ℝ E) (T : E →L[ℝ] E) :
    ‖complexMatrix b T‖ = ‖LinearMap.toMatrix b b T.toLinearMap‖ := by
  simp only [Matrix.linfty_opNorm_def, complexMatrix, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Complex.nnnorm_real]

/-- Norm comparison between an operator and its complex coordinate matrix. -/
theorem norm_le_complexMatrix (b : Basis ι ℝ E) (T : E →L[ℝ] E) :
    ‖T‖ ≤ (‖b.equivFunL.symm.toContinuousLinearMap‖ *
      ‖b.equivFunL.toContinuousLinearMap‖) * ‖complexMatrix b T‖ := by
  let e := b.equivFunL
  let M := LinearMap.toMatrix b b T.toLinearMap
  rw [norm_complexMatrix]
  apply T.opNorm_le_bound (by positivity)
  intro x
  have hm : M *ᵥ e x = e (T x) := LinearMap.toMatrix_mulVec_repr b b T.toLinearMap x
  calc
    ‖T x‖ = ‖e.symm (M *ᵥ e x)‖ := by rw [hm, e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖M *ᵥ e x‖ :=
      e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖M‖ * ‖e x‖) := by
      gcongr
      exact Matrix.linfty_opNorm_mulVec M (e x)
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖M‖ *
        (‖e.toContinuousLinearMap‖ * ‖x‖)) := by
      gcongr
      exact e.toContinuousLinearMap.le_opNorm x
    _ = (‖b.equivFunL.symm.toContinuousLinearMap‖ *
        ‖b.equivFunL.toContinuousLinearMap‖) * ‖LinearMap.toMatrix b b T.toLinearMap‖ * ‖x‖ := by
      dsimp [e, M]
      ring

/-- The genuine spectral-to-growth implication for a real finite-dimensional
operator, expressed using any real basis and its complex coordinate matrix. -/
theorem norm_pow_le_of_complex_spectrum_le_one (b : Basis ι ℝ E)
    (T : E →L[ℝ] E)
    (hT : ∀ z ∈ spectrum ℂ (complexMatrix b T), ‖z‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * r ^ n := by
  obtain ⟨D, hD, hbound⟩ := norm_pow_le_of_spectrum_le_one (complexMatrix b T) hT hr
  let B := ‖b.equivFunL.symm.toContinuousLinearMap‖ * ‖b.equivFunL.toContinuousLinearMap‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(B + 1) * D, by positivity, ?_⟩
  intro n
  calc
    ‖T ^ n‖ ≤ B * ‖complexMatrix b T ^ n‖ := by
      simpa only [complexMatrix_pow] using norm_le_complexMatrix b (T ^ n)
    _ ≤ B * (D * r ^ n) := mul_le_mul_of_nonneg_left (hbound n) hB
    _ ≤ ((B + 1) * D) * r ^ n := by
      have h : 0 ≤ D * r ^ n := mul_nonneg hD.le (pow_nonneg (zero_lt_one.trans hr).le n)
      nlinarith

/-- The unit-circle hypothesis of the manuscript is a special case of the
closed unit-disc hypothesis needed for subexponential growth. -/
theorem norm_pow_le_of_complex_spectrum_eq_one (b : Basis ι ℝ E)
    (T : E →L[ℝ] E)
    (hT : ∀ z ∈ spectrum ℂ (complexMatrix b T), ‖z‖ = 1)
    {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * r ^ n :=
  norm_pow_le_of_complex_spectrum_le_one b T (fun z hz => (hT z hz).le) hr

/-- The characteristic polynomial description is independent of the basis. -/
theorem complexMatrix_charpoly [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (T : E →L[ℝ] E) :
    (complexMatrix b T).charpoly = T.toLinearMap.charpoly.map Complex.ofRealHom := by
  rw [complexMatrix, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

/-- The complex spectrum of a real operator does not depend on its real basis. -/
theorem spectrum_complexMatrix_basis_independent [FiniteDimensional ℝ E]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis ι ℝ E) (c : Basis κ ℝ E) (T : E →L[ℝ] E) :
    spectrum ℂ (complexMatrix b T) = spectrum ℂ (complexMatrix c T) := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.mem_spectrum_iff_isRoot_charpoly,
    complexMatrix_charpoly, complexMatrix_charpoly]

/-- The continuous dual basis corresponding to a real basis. -/
def continuousDualBasis [FiniteDimensional ℝ E] (b : Basis ι ℝ E) :
    Basis ι ℝ (StrongDual ℝ E) :=
  b.dualBasis.map LinearMap.toContinuousLinearMap

@[simp] theorem continuousDualBasis_apply [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (i : ι) (x : E) :
    continuousDualBasis b i x = b.repr x i := by
  simp [continuousDualBasis]

@[simp] theorem continuousDualBasis_repr [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (l : StrongDual ℝ E) (i : ι) :
    (continuousDualBasis b).repr l i = l (b i) := by
  simp [continuousDualBasis, Basis.map_repr]

/-- Pullback has the transposed matrix in the continuous dual basis. The
operator `S` is identified by its evaluation rule so this lemma works with
any definition of the continuous pullback operator. -/
theorem complexMatrix_pullback [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (T : E →L[ℝ] E)
    (S : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)
    (hS : ∀ l x, S l x = l (T x)) :
    complexMatrix (continuousDualBasis b) S = (complexMatrix b T).transpose := by
  ext i j
  simp only [complexMatrix, Matrix.map_apply, LinearMap.toMatrix_apply,
    continuousDualBasis_repr, Matrix.transpose_apply]
  change Complex.ofRealHom (S (continuousDualBasis b j) (b i)) = _
  rw [hS]
  simp

/-- Pullback preserves the complex spectrum. -/
theorem spectrum_complexMatrix_pullback [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (T : E →L[ℝ] E)
    (S : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)
    (hS : ∀ l x, S l x = l (T x)) :
    spectrum ℂ (complexMatrix (continuousDualBasis b) S) =
      spectrum ℂ (complexMatrix b T) := by
  rw [complexMatrix_pullback b T S hS]
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose]

end RealOperators

end HGM.Perron
