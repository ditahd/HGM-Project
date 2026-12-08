import HGM.Monoid.Systems.FunctionsRational
import HGM.Monoid.Systems.FunctionsClassification
import HGM.Monoid.Systems.RationalNormalizationSequence
import HGM.Monoid.Systems.Sequences

/-! # Realization and classification of all reciprocal real rational functions

Every normalized reciprocal rational function is realized by its actual
finite-recurrent bilateral coefficient sequence. No pole-location or standing
assumption enters this construction.
-/

noncomputable section
open Polynomial
namespace HGM.Reversible

namespace RationalFunction

/-- The unique normalized reduced polynomial presentation of `W/(1+t)`. -/
def fraction (W : RationalFunction) : NormalizedFraction W.response :=
  normalizedFraction W.response W.response_eval_zero

/-- Any displayed lowest-terms presentation with denominator constant one
has numerator constant one, as a consequence of normalization. -/
def fractionOfPresentation (W : RationalFunction) (P D : ℝ[X])
    (hf : algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) D = W.response)
    (hcop : IsCoprime P D) (hD0 : D.coeff 0 = 1) : NormalizedFraction W.response where
  numerator := P
  denominator := D
  fraction := hf
  coprime := hcop
  numerator_zero := by
    have hDe : D.eval 0 ≠ 0 := by
      simpa only [← Polynomial.coeff_zero_eq_eval_zero, hD0] using
        (one_ne_zero : (1 : ℝ) ≠ 0)
    have h := W.response_eval_zero
    rw [← hf, eval_fraction P D hDe] at h
    simpa only [← Polynomial.coeff_zero_eq_eval_zero, hD0, div_one] using h
  denominator_zero := hD0

/-- The Taylor series at zero of the actual rational function, obtained
from its normalized reduced response fraction. -/
def expansion (W : RationalFunction) : PowerSeries ℝ :=
  (1 + PowerSeries.X) * ((W.fraction.numerator : PowerSeries ℝ) *
    (W.fraction.denominator : PowerSeries ℝ)⁻¹)

/-- The actual bilateral reversible recurrence sequence of an arbitrary admissible function. -/
def sequence (W : RationalFunction) : Sequence W.ν :=
  W.fraction.toSequence W.ν W.type_sq W.response_reciprocal

/-- The sequence is exactly the paper's positive Taylor coefficients with
the prescribed signed extension to every negative index. -/
theorem sequence_signedExtension (W : RationalFunction) :
    rationalSignedExtension W.ν (fun n => PowerSeries.coeff n
      ((W.fraction.numerator : PowerSeries ℝ) *
        (W.fraction.denominator : PowerSeries ℝ)⁻¹)) = W.sequence.coeff :=
  W.fraction.toSequence_signedExtension W.ν W.type_sq W.response_reciprocal

/-- The state space consists literally of shifted coefficient sequences. -/
abbrev ModelSpace (W : RationalFunction) := shiftSpan W.sequence.coeff

/-- The reduced Levelt realization of the full rational function. -/
def model (W : RationalFunction) : System W.ModelSpace := W.sequence.system

instance modelSpace_finiteDimensional (W : RationalFunction) :
    FiniteDimensional ℝ W.ModelSpace := W.sequence.finite

theorem model_reduced (W : RationalFunction) : Reduced W.model := W.sequence.reduced

@[simp] theorem model_type (W : RationalFunction) : W.model.ν = W.ν := rfl

/-- The realized transfer series is the Taylor expansion of the given
rational function. -/
theorem model_transfer (W : RationalFunction) : W.model.transfer = W.expansion := by
  rw [HGM.RankOneSystem.transfer]
  change (1 + PowerSeries.X) *
    (W.fraction.toSequence W.ν W.type_sq W.response_reciprocal).system.response = _
  rw [W.fraction.toSequence_response W.ν W.type_sq W.response_reciprocal]
  rfl

/-- The scalar response of the realized system has the original reduced
numerator and denominator as its exact series identity. -/
theorem model_response_identity (W : RationalFunction) :
    (W.fraction.denominator : PowerSeries ℝ) * W.model.response =
      (W.fraction.numerator : PowerSeries ℝ) :=
  W.fraction.toSequence_response_identity W.ν W.type_sq W.response_reciprocal

/-- The literal sequence realization has exactly the requested actual rational
function, rather than merely a matching formal expression. -/
@[simp] theorem function_model (W : RationalFunction) : function W.model = W.val := by
  have h1 : (1 + RatFunc.X : RatFunc ℝ) ≠ 0 := by
    intro h
    have hp : (1 + Polynomial.X : Polynomial ℝ) = 0 := by
      apply RatFunc.algebraMap_injective ℝ
      simpa using h
    have hh := congrArg (fun p : Polynomial ℝ => p.coeff 0) hp
    simp at hh
  calc
    function W.model =
        algebraMap ℝ[X] (RatFunc ℝ) ((1 + Polynomial.X) * W.fraction.numerator) /
          algebraMap ℝ[X] (RatFunc ℝ) W.fraction.denominator :=
      function_eq_fraction_of_response_identity W.model _ _
        W.fraction.denominator_ne_zero W.model_response_identity
    _ = (1 + RatFunc.X) * W.response := by
      rw [map_mul, map_add, map_one, RatFunc.algebraMap_X, mul_div_assoc,
        W.fraction.fraction]
    _ = W.val := by
      exact mul_div_cancel₀ W.val h1

/-- The dimension is the degree of the actual reduced denominator. -/
theorem model_dimension (W : RationalFunction) :
    Module.finrank ℝ W.ModelSpace = W.fraction.denominator.natDegree :=
  W.fraction.toSequence_finrank W.ν W.type_sq W.response_reciprocal

/-- The actual model shift has the reduced denominator's reverse as its
characteristic polynomial. -/
theorem model_charpoly (W : RationalFunction) :
    W.model.X.toLinearMap.charpoly = W.fraction.denominator.reverse :=
  W.fraction.toSequence_charpoly W.ν W.type_sq W.response_reciprocal

/-- In every basis, the characteristic determinant is the reduced denominator. -/
theorem model_det (W : RationalFunction) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ W.ModelSpace) :
    (1 - (Polynomial.X : ℝ[X]) •
      (LinearMap.toMatrix b b W.model.X.toLinearMap).map Polynomial.C).det =
        W.fraction.denominator :=
  W.fraction.toSequence_det W.ν W.type_sq W.response_reciprocal b

/-- The invariant polynomial definition is the same exact determinant. -/
theorem model_responseDenominator (W : RationalFunction) :
    responseDenominator W.model = W.fraction.denominator := by
  classical
  let b := Module.finBasis ℝ W.ModelSpace
  rw [responseDenominator, determinantPolynomial_eq_det b]
  have hB : W.model.B.toLinearMap = -W.model.X.toLinearMap := by ext v; simp
  rw [hB]
  have hm : (LinearMap.toMatrix b b (-W.model.X.toLinearMap)).map Polynomial.C =
      -(LinearMap.toMatrix b b W.model.X.toLinearMap).map Polynomial.C := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.neg_apply, LinearMap.toMatrix_apply,
      LinearMap.neg_apply, _root_.map_neg, Finsupp.coe_neg, Pi.neg_apply]
  rw [hm, smul_neg, ← sub_eq_add_neg]
  exact W.model_det b

end RationalFunction

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The actual rational transfer function has the observed transfer series
as its Taylor expansion at zero. -/
theorem system_expansion (S : System V) :
    (systemRationalFunction S).expansion = S.transfer := by
  rw [← (systemRationalFunction S).model_transfer]
  apply (function_eq_iff_transfer_eq _ _).mp
  simp

/-- The linear Taylor coefficient is the paper's trace difference. -/
theorem function_linear_coefficient (S : System V) :
    PowerSeries.coeff 1 (systemRationalFunction S).expansion =
      LinearMap.trace ℝ V S.A.toLinearMap - LinearMap.trace ℝ V S.B.toLinearMap := by
  rw [system_expansion, transfer_coeff_one, delta_eq_trace]

/-- Every reduced finite-dimensional reversible linear system is its scalar-function model. -/
def realizationIso (S : System V) (hS : Reduced S) :
    Iso S (systemRationalFunction S).model :=
  Iso.ofFunction hS (systemRationalFunction S).model_reduced (by simp)

/-- Every finite-dimensional system has the prescribed model after reduction. -/
def reductionRealizationIso (S : System V) :
    Iso S.reduced (systemRationalFunction S).model :=
  Iso.ofFunction (reduced_reduced S) (systemRationalFunction S).model_reduced (by simp)

/-- Minimal dimension is the degree of the genuine reduced response denominator. -/
theorem reduced_dimension (S : System V) (hS : Reduced S) :
    Module.finrank ℝ V = (systemRationalFunction S).fraction.denominator.natDegree :=
  (realizationIso S hS).toLinearEquiv.finrank_eq.trans
    (systemRationalFunction S).model_dimension

/-- The exact denominator statement holds for every reduced system. -/
theorem reduced_responseDenominator (S : System V) (hS : Reduced S) :
    responseDenominator S = (systemRationalFunction S).fraction.denominator :=
  (realizationIso S hS).responseDenominator_eq.trans
    (systemRationalFunction S).model_responseDenominator

/-- The dimension formula is independent of the chosen normalized
lowest-terms presentation. -/
theorem reduced_dimension_of_fraction (S : System V) (hS : Reduced S)
    (q : NormalizedFraction (systemRationalFunction S).response) :
    Module.finrank ℝ V = q.denominator.natDegree := by
  rw [q.denominator_unique (systemRationalFunction S).fraction]
  exact reduced_dimension S hS

/-- Every normalized lowest-terms presentation gives the exact same
characteristic determinant. -/
theorem reduced_responseDenominator_of_fraction (S : System V) (hS : Reduced S)
    (q : NormalizedFraction (systemRationalFunction S).response) :
    responseDenominator S = q.denominator := by
  rw [q.denominator_unique (systemRationalFunction S).fraction]
  exact reduced_responseDenominator S hS

/-- The paper's dimension formula accepts any actual lowest-terms fraction,
with numerator normalization derived automatically. -/
theorem reduced_dimension_of_presentation (S : System V) (hS : Reduced S)
    (P D : ℝ[X])
    (hf : algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) D =
      rationalResponse S) (hcop : IsCoprime P D) (hD0 : D.coeff 0 = 1) :
    Module.finrank ℝ V = D.natDegree :=
  reduced_dimension_of_fraction S hS
    ((systemRationalFunction S).fractionOfPresentation P D hf hcop hD0)

theorem reduced_responseDenominator_of_presentation (S : System V) (hS : Reduced S)
    (P D : ℝ[X])
    (hf : algebraMap ℝ[X] (RatFunc ℝ) P / algebraMap ℝ[X] (RatFunc ℝ) D =
      rationalResponse S) (hcop : IsCoprime P D) (hD0 : D.coeff 0 = 1) :
    responseDenominator S = D :=
  reduced_responseDenominator_of_fraction S hS
    ((systemRationalFunction S).fractionOfPresentation P D hf hcop hD0)

end HGM.Reversible
