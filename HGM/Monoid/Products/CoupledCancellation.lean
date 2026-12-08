import HGM.Core.Reversible.CoupledResponse
import HGM.Monoid.Products.Cancellation
import HGM.Core.Reversible.Observation
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# From rational coordinates to the actual paired observation kernel

The coordinate hypotheses specify the generating polynomials and their
rational generating-series identities.  Under these data the polynomial
syzygy is transported to the kernel on the actual state space.  Instantiation
for the canonical triple model is separate from these linear-algebra lemmas.
-/

noncomputable section

namespace HGM.CoupledCancellation

open Polynomial

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂]

/-- Faithful generating-polynomial coordinates for a system, with the actual
generating-series identity. -/
structure RationalCoordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : RankOneSystem V) (d : ℕ) where
  denominator : ℝ[X]
  denominator_ne_zero : denominator ≠ 0
  numerator : V ≃ₗ[ℝ] degreeLT ℝ d
  series_spec : ∀ v, (denominator : PowerSeries ℝ) * S.observationSeries v =
    ((numerator v : ℝ[X]) : PowerSeries ℝ)

namespace RationalCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {S : RankOneSystem V} {d : ℕ}

/-- The polynomial numerator of the normalized transfer function. -/
def transferNumerator (C : RationalCoordinates S d) : ℝ[X] :=
  (1 + Polynomial.X) * (C.numerator S.e : ℝ[X])

/-- Normalizing the response multiplies its numerator by `1+t`. -/
theorem transfer_spec (C : RationalCoordinates S d) :
    (C.denominator : PowerSeries ℝ) * S.transfer =
      (C.transferNumerator : PowerSeries ℝ) := by
  calc
    _ = (1 + PowerSeries.X) *
        ((C.denominator : PowerSeries ℝ) * S.observationSeries S.e) := by
      unfold RankOneSystem.transfer RankOneSystem.response
      ring
    _ = (1 + PowerSeries.X) * ((C.numerator S.e : ℝ[X]) : PowerSeries ℝ) := by
      rw [C.series_spec]
    _ = _ := by simp [transferNumerator]

end RationalCoordinates

variable {S : RankOneSystem V₁} {T : RankOneSystem V₂} {d₁ d₂ : ℕ}

/-- The numerator identity for the observation of an arbitrary paired state. -/
theorem paired_numerator_identity (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) (z : V₁) (w : V₂) :
    ((C₁.denominator * C₂.denominator : ℝ[X]) : PowerSeries ℝ) *
        (Coupled.coupled S T).observationSeries (z,w) =
      ((C₂.transferNumerator * (C₁.numerator z : ℝ[X]) +
        C₁.denominator * (C₂.numerator w : ℝ[X]) : ℝ[X]) : PowerSeries ℝ) := by
  rw [Coupled.paired_observation_series]
  calc
    _ = ((C₁.denominator : PowerSeries ℝ) * S.observationSeries z) *
          ((C₂.denominator : PowerSeries ℝ) * T.transfer) +
        (C₁.denominator : PowerSeries ℝ) *
          ((C₂.denominator : PowerSeries ℝ) * T.observationSeries w) := by
      rw [Polynomial.coe_mul]
      ring
    _ = _ := by rw [C₁.series_spec, C₂.transfer_spec, C₂.series_spec]; simp; ring

/-- Vanishing of the actual observation series is exactly its polynomial
numerator identity. -/
theorem paired_series_zero_iff (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) (z : V₁) (w : V₂) :
    (Coupled.coupled S T).observationSeries (z,w) = 0 ↔
      C₂.transferNumerator * (C₁.numerator z : ℝ[X]) +
        C₁.denominator * (C₂.numerator w : ℝ[X]) = 0 := by
  have hD : ((C₁.denominator * C₂.denominator : ℝ[X]) : PowerSeries ℝ) ≠ 0 := by
    exact fun h => (mul_ne_zero C₁.denominator_ne_zero C₂.denominator_ne_zero)
      ((Polynomial.coe_eq_zero_iff).mp h)
  have h := paired_numerator_identity C₁ C₂ z w
  constructor
  · intro hz
    rw [hz, mul_zero] at h
    exact Polynomial.coe_eq_zero_iff.mp h.symm
  · intro hz
    rw [hz, Polynomial.coe_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hD

/-- Removing the common factor from the two numerator coefficients gives the
exact reduced kernel equation. -/
theorem paired_series_zero_iff_reduced (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A)) (z : V₁) (w : V₂) :
    (Coupled.coupled S T).observationSeries (z,w) = 0 ↔
      ν • (A * (C₁.numerator z : ℝ[X])) + B * (C₂.numerator w : ℝ[X]) = 0 := by
  rw [paired_series_zero_iff C₁ C₂]
  have hs : s ≠ 0 := by
    intro hs
    exact C₁.denominator_ne_zero (by rw [hD, hs, zero_mul])
  have hfac : C₂.transferNumerator * (C₁.numerator z : ℝ[X]) +
        C₁.denominator * (C₂.numerator w : ℝ[X]) =
      s * (ν • (A * (C₁.numerator z : ℝ[X])) + B * (C₂.numerator w : ℝ[X])) := by
    rw [hD, hP]
    simp only [Polynomial.smul_eq_C_mul]
    ring
  rw [hfac, mul_eq_zero]
  exact or_iff_right hs

/-- The explicit generating-polynomial kernel formula, now on the actual pair
state space rather than a freely chosen pair of polynomials. -/
theorem paired_series_kernel_parameter (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0)
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m)
    (z : V₁) (w : V₂) :
    (Coupled.coupled S T).observationSeries (z,w) = 0 ↔
      ∃ k : ℝ[X], k.degree < m ∧ (C₁.numerator z : ℝ[X]) = B * k ∧
        (C₂.numerator w : ℝ[X]) = -ν • (A * k) := by
  rw [paired_series_zero_iff_reduced C₁ C₂ hD hP]
  have hz : (C₁.numerator z : ℝ[X]).degree < (B.natDegree + m : ℕ) := by
    simpa only [← hd₁] using (mem_degreeLT.mp (C₁.numerator z).property)
  have hw : (C₂.numerator w : ℝ[X]).degree < (A.natDegree + m : ℕ) := by
    simpa only [← hd₂] using (mem_degreeLT.mp (C₂.numerator w).property)
  constructor
  · intro h
    exact (Cancellation.bounded_polynomial_syzygy hAB hA hB hν m).mp ⟨hz,hw,h⟩
  · intro h
    exact ((Cancellation.bounded_polynomial_syzygy hAB hA hB hν m).mpr h).2.2

/-- The observation generating series as a linear map. -/
def seriesMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : RankOneSystem V) : V →ₗ[ℝ] PowerSeries ℝ where
  toFun := S.observationSeries
  map_add' v w := by
    ext n
    simp only [RankOneSystem.coeff_observationSeries, map_add]
  map_smul' r v := by
    ext n
    simp only [RankOneSystem.coeff_observationSeries, map_smul,
      RingHom.id_apply]

/-- States whose entire nonnegative-index observation series vanishes. -/
def seriesKernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : RankOneSystem V) : Submodule ℝ V := (seriesMap S).ker

@[simp] theorem mem_seriesKernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : RankOneSystem V) (v : V) : v ∈ seriesKernel S ↔ S.observationSeries v = 0 := Iff.rfl

/-- Faithful numerator coordinates transport the actual paired kernel to the
bounded polynomial kernel. -/
def coordinateKernelMap (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m) :
    seriesKernel (Coupled.coupled S T) →ₗ[ℝ] Cancellation.boundedKernel A B ν m where
  toFun v := ⟨((C₁.numerator (v : V₁ × V₂).1 : ℝ[X]),
    (C₂.numerator (v : V₁ × V₂).2 : ℝ[X])), by
    apply Cancellation.mem_boundedKernel.mpr
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← hd₁] using mem_degreeLT.mp (C₁.numerator (v : V₁ × V₂).1).property
    · simpa only [← hd₂] using mem_degreeLT.mp (C₂.numerator (v : V₁ × V₂).2).property
    · exact (paired_series_zero_iff_reduced C₁ C₂ hD hP _ _).mp v.property⟩
  map_add' v w := by
    apply Subtype.ext
    ext <;> simp
  map_smul' r v := by
    apply Subtype.ext
    ext <;> simp

/-- The polynomial coordinate map loses no states of the observation kernel. -/
theorem coordinateKernelMap_bijective (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m) :
    Function.Bijective (coordinateKernelMap C₁ C₂ hD hP m hd₁ hd₂) := by
  constructor
  · intro v w h
    apply Subtype.ext
    apply Prod.ext
    · apply C₁.numerator.injective
      apply Subtype.ext
      exact congrArg (fun u : Cancellation.boundedKernel A B ν m => (u : ℝ[X] × ℝ[X]).1) h
    · apply C₂.numerator.injective
      apply Subtype.ext
      exact congrArg (fun u : Cancellation.boundedKernel A B ν m => (u : ℝ[X] × ℝ[X]).2) h
  · intro v
    obtain ⟨hz,hw,h⟩ := Cancellation.mem_boundedKernel.mp v.property
    let z : degreeLT ℝ d₁ := ⟨(v : ℝ[X] × ℝ[X]).1, by
      apply mem_degreeLT.mpr
      simpa only [hd₁] using hz⟩
    let w : degreeLT ℝ d₂ := ⟨(v : ℝ[X] × ℝ[X]).2, by
      apply mem_degreeLT.mpr
      simpa only [hd₂] using hw⟩
    refine ⟨⟨(C₁.numerator.symm z, C₂.numerator.symm w), ?_⟩, ?_⟩
    · apply (paired_series_zero_iff_reduced C₁ C₂ hD hP _ _).mpr
      simpa only [C₁.numerator.apply_symm_apply, C₂.numerator.apply_symm_apply] using h
    · apply Subtype.ext
      exact Prod.ext
        (congrArg (fun p : degreeLT ℝ d₁ => (p : ℝ[X])) (C₁.numerator.apply_symm_apply z))
        (congrArg (fun p : degreeLT ℝ d₂ => (p : ℝ[X])) (C₂.numerator.apply_symm_apply w))

/-- The actual pair-space observation kernel in faithful rational coordinates. -/
def coordinateKernelEquiv (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m) :
    seriesKernel (Coupled.coupled S T) ≃ₗ[ℝ] Cancellation.boundedKernel A B ν m :=
  LinearEquiv.ofBijective _ (coordinateKernelMap_bijective C₁ C₂ hD hP m hd₁ hd₂)

/-- The degree of the common observation factor is the dimension of the
actual paired observation kernel. -/
theorem finrank_seriesKernel (C₁ : RationalCoordinates S d₁)
    (C₂ : RationalCoordinates T d₂) {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0)
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m) :
    Module.finrank ℝ (seriesKernel (Coupled.coupled S T)) = m := by
  rw [(coordinateKernelEquiv C₁ C₂ hD hP m hd₁ hd₂).finrank_eq]
  exact Cancellation.finrank_boundedKernel A B ν m hAB hA hB hν

/-- Finite dimensionality identifies a vanishing nonnegative observation
series with the manuscript's bilateral invisible-state subspace. -/
theorem seriesKernel_eq_invisible {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : RankOneSystem V) : seriesKernel S = S.invisible := by
  ext v
  rw [mem_seriesKernel, S.mem_invisible_iff_forward]
  constructor
  · intro hv n
    have h := congrArg (PowerSeries.coeff n) hv
    simpa only [RankOneSystem.coeff_observationSeries, map_zero] using h
  · intro hv
    ext n
    simpa only [RankOneSystem.coeff_observationSeries, map_zero] using hv n

/-- The explicit formula for the actual bilateral observation kernel of the
pair space, in the generating-polynomial coordinates. -/
theorem paired_invisible_parameter [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (C₁ : RationalCoordinates S d₁) (C₂ : RationalCoordinates T d₂)
    {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0)
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m)
    (z : V₁) (w : V₂) :
    (z,w) ∈ (Coupled.coupled S T).invisible ↔
      ∃ k : ℝ[X], k.degree < m ∧ (C₁.numerator z : ℝ[X]) = B * k ∧
        (C₂.numerator w : ℝ[X]) = -ν • (A * k) := by
  rw [← seriesKernel_eq_invisible, mem_seriesKernel]
  exact paired_series_kernel_parameter C₁ C₂ hD hP hAB hA hB hν m hd₁ hd₂ z w

/-- The dimension of the actual bilateral observation kernel, the observation
half of `eq:cancellation-dimensions`. -/
theorem finrank_paired_invisible [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (C₁ : RationalCoordinates S d₁) (C₂ : RationalCoordinates T d₂)
    {A B s : ℝ[X]} {ν : ℝ}
    (hD : C₁.denominator = s * B)
    (hP : C₂.transferNumerator = ν • (s * A))
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0)
    (m : ℕ) (hd₁ : d₁ = B.natDegree + m) (hd₂ : d₂ = A.natDegree + m) :
    Module.finrank ℝ (Coupled.coupled S T).invisible = m := by
  rw [← seriesKernel_eq_invisible]
  exact finrank_seriesKernel C₁ C₂ hD hP hAB hA hB hν m hd₁ hd₂

/-- With coprime cross coefficients, observation is injective on the whole
pair space, the injectivity assertion underlying `prop:composite` (b). -/
theorem paired_observation_injective [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (C₁ : RationalCoordinates S d₁) (C₂ : RationalCoordinates T d₂)
    (hcop : IsCoprime C₂.transferNumerator C₁.denominator)
    (hP : C₂.transferNumerator ≠ 0)
    (hd₁ : d₁ = C₁.denominator.natDegree)
    (hd₂ : d₂ = C₂.transferNumerator.natDegree) :
    Function.Injective (Coupled.coupled S T).observation := by
  apply LinearMap.ker_eq_bot.mp
  change (Coupled.coupled S T).invisible = ⊥
  apply Submodule.finrank_eq_zero.mp
  exact finrank_paired_invisible C₁ C₂
    (A := C₂.transferNumerator) (B := C₁.denominator) (s := 1) (ν := 1)
    (by simp) (by simp) hcop hP C₁.denominator_ne_zero one_ne_zero 0
    (by simpa using hd₁) (by simpa using hd₂)

end HGM.CoupledCancellation
