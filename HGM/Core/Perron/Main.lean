import HGM.Core.Perron.Cesaro
import HGM.Core.Perron.NoDecay

/-!
# A nonnegative invariant observation

This file assembles the proof of Part I, `lem:PF`. The complex
unit-circle spectral hypothesis supplies both subexponential power bounds
and absence of nonzero decaying orbits. Cesàro sums in the positive dual
cone then yield a nonzero invariant observation.

Mathlib's `ProperCone` means a closed convex cone containing zero.
The manuscript's additional salience and solidness requirements are
therefore explicit hypotheses below.
-/

namespace HGM.Perron

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- `lem:PF`: a real operator with unit-circle complex spectrum preserving a
proper cone admits a nonzero nonnegative invariant continuous observation.
The spectral hypothesis is stated in any chosen real basis. -/
theorem exists_nonnegative_invariant_observation
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (T : E →L[ℝ] E)
    (hT : ∀ z ∈ spectrum ℂ (complexMatrix b T), ‖z‖ = 1)
    (K : ProperCone ℝ E)
    (hsalient : ∀ x : E, x ∈ K → -x ∈ K → x = 0)
    (hsolid : (interior (K : Set E)).Nonempty)
    (hTK : ∀ x ∈ K, T x ∈ K) :
    ∃ l : StrongDual ℝ E, l ≠ 0 ∧ (∀ x ∈ K, 0 ≤ l x) ∧ l.comp T = l := by
  obtain ⟨e, he⟩ := hsolid
  obtain ⟨l₀, hl₀0, hl₀⟩ := exists_nonzero_nonnegative K hsalient
  have hdual : ∀ z ∈ spectrum ℂ (complexMatrix (continuousDualBasis b) (pullback T)),
      ‖z‖ = 1 := by
    intro z hz
    rw [spectrum_complexMatrix_pullback b T (pullback T) (fun _ _ => rfl)] at hz
    exact hT z hz
  have hnd : ¬ Tendsto (fun n : ℕ => (pullback T ^ n) l₀) atTop (𝓝 0) := by
    intro hdecay
    exact hl₀0 (eq_zero_of_tendsto_pow_of_complex_spectrum_eq_one
      (continuousDualBasis b) (pullback T) hdual hdecay)
  have hsub : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖pullback T ^ n‖ ≤ C * r ^ n := by
    intro r hr
    exact norm_pow_le_of_complex_spectrum_eq_one
      (continuousDualBasis b) (pullback T) hdual hr
  exact exists_invariant_observation_of_subexponential_orbit
    (K : Set E) he T hTK l₀ hl₀ hnd hsub

/-- A basis-free version of `lem:PF`, with the manuscript eigenvalue condition
expressed as unit modulus of every complex root of the real characteristic
polynomial. The conclusion is stated for ordinary linear forms. -/
theorem exists_nonnegative_invariant_linear_form (T : E →ₗ[ℝ] E)
    (hT : ∀ z : ℂ, (T.charpoly.map Complex.ofRealHom).IsRoot z → ‖z‖ = 1)
    (K : ProperCone ℝ E)
    (hsalient : ∀ x : E, x ∈ K → -x ∈ K → x = 0)
    (hsolid : (interior (K : Set E)).Nonempty)
    (hTK : ∀ x ∈ K, T x ∈ K) :
    ∃ l : E →ₗ[ℝ] ℝ, l ≠ 0 ∧ (∀ x ∈ K, 0 ≤ l x) ∧ l.comp T = l := by
  let Tc : E →L[ℝ] E := T.toContinuousLinearMap
  let b := Module.finBasis ℝ E
  have hspec : ∀ z ∈ spectrum ℂ (complexMatrix b Tc), ‖z‖ = 1 := by
    intro z hz
    apply hT z
    have hz' := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    rw [complexMatrix_charpoly] at hz'
    exact hz'
  obtain ⟨l, hl0, hlK, hlT⟩ := exists_nonnegative_invariant_observation
    b Tc hspec K hsalient hsolid hTK
  refine ⟨l.toLinearMap, ?_, hlK, ?_⟩
  · intro hzero
    apply hl0
    ext x
    exact LinearMap.congr_fun hzero x
  · ext x
    exact congrArg (fun f : E →L[ℝ] ℝ => f x) hlT

end HGM.Perron
