import HGM.Monoid.Systems.Core
import HGM.Core.Companion.Basic
import HGM.Core.Reversible.CoupledResponse
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Rational functions attached to arbitrary reversible linear systems

The reciprocal rational functions here include all real poles and zeros.
They are distinct from the smaller angle-factor group `FunctionGroup.Data`.
-/

noncomputable section
open Polynomial

namespace HGM.Reversible

/-- Polynomial evaluation at the inverse indeterminate. -/
def invertPolynomialMap : ℝ[X] →+* RatFunc ℝ :=
  (Polynomial.aeval ((RatFunc.X : RatFunc ℝ)⁻¹)).toRingHom

theorem invertPolynomialMap_injective : Function.Injective invertPolynomialMap := by
  apply transcendental_iff_injective.mp
  intro h
  exact RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)

theorem invertPolynomialMap_nonzero :
    nonZeroDivisors ℝ[X] ≤ (nonZeroDivisors (RatFunc ℝ)).comap invertPolynomialMap := by
  intro p hp
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  apply nonZeroDivisors.ne_zero hp
  apply invertPolynomialMap_injective
  simpa using hz

/-- The field homomorphism substituting `1/t` for `t`. -/
def invertSubstitution : RatFunc ℝ →+* RatFunc ℝ :=
  RatFunc.liftRingHom invertPolynomialMap invertPolynomialMap_nonzero

@[simp] theorem invertSubstitution_algebraMap (p : ℝ[X]) :
    invertSubstitution (algebraMap ℝ[X] (RatFunc ℝ) p) =
      Polynomial.aeval ((RatFunc.X : RatFunc ℝ)⁻¹) p := by
  exact RatFunc.liftRingHom_algebraMap _ _ p

@[simp] theorem invertSubstitution_X :
    invertSubstitution (RatFunc.X : RatFunc ℝ) = RatFunc.X⁻¹ := by
  rw [← RatFunc.algebraMap_X, invertSubstitution_algebraMap]
  simp

@[simp] theorem invertSubstitution_C (a : ℝ) :
    invertSubstitution (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_C, invertSubstitution_algebraMap]
  simp

/-- A rational function has a zero at `a` exactly when its reduced numerator
vanishes there. Coprimality of numerator and denominator excludes a pole. -/
def VanishesAt (W : RatFunc ℝ) (a : ℝ) : Prop := W.num.eval a = 0

/-- Regularity at a point is expressed using the actual reduced denominator. -/
def RegularAt (W : RatFunc ℝ) (a : ℝ) : Prop := W.denom.eval a ≠ 0

/-- The full normalized reciprocal real rational-function class. -/
structure RationalFunction where
  val : RatFunc ℝ
  ν : ℝ
  type_sq : ν * ν = 1
  regular : RegularAt val 0
  normalized : RatFunc.eval (RingHom.id ℝ) 0 val = 1
  reciprocal : invertSubstitution val = RatFunc.C ν * val

instance : Coe RationalFunction (RatFunc ℝ) := ⟨RationalFunction.val⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The polynomial `det(I+tT)`, in basis-independent form. -/
def determinantPolynomial (T : V →ₗ[ℝ] V) : ℝ[X] :=
  T.charpoly.reverse.comp (-Polynomial.X)

/-- The scalar transfer function, as an actual rational function. The determinant
identity identifies it with `(1+t)c(I-tX)⁻¹e`. -/
def function (S : System V) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial S.A.toLinearMap) /
    algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial S.B.toLinearMap)

/-- The characteristic denominator `det(I-tX)` before cancellation. -/
def responseDenominator (S : System V) : ℝ[X] := determinantPolynomial S.B.toLinearMap

/-- The actual rational resolvent response `W/(1+t)`. -/
def rationalResponse (S : System V) : RatFunc ℝ :=
  function S / (1 + RatFunc.X)

end HGM.Reversible
