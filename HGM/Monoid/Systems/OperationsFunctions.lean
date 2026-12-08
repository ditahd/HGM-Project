import HGM.Monoid.Systems.Operations
import HGM.Monoid.Systems.FunctionsSeries

/-! # The rational function of the actual reduced product -/

noncomputable section
namespace HGM.Reversible

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]

/-- A product identity between the actual transfer series is an identity in
the real rational-function field. -/
theorem function_mul_of_transfer_mul (S : System V) (T : System W) (R : System Z)
    (h : R.transfer = S.transfer * T.transfer) :
    function R = function S * function T := by
  unfold function
  rw [div_mul_div_comm, ← map_mul, ← map_mul]
  apply (fraction_eq_iff_series_cross _ _ _ _
    (determinantPolynomial_ne_zero R.B.toLinearMap)
    (mul_ne_zero (determinantPolynomial_ne_zero S.B.toLinearMap)
      (determinantPolynomial_ne_zero T.B.toLinearMap))).mpr
  simp only [Polynomial.coe_mul, function_series_relation, h]
  ring

theorem function_coupled (S : System V) (T : System W) :
    function (coupled S T) = function S * function T :=
  function_mul_of_transfer_mul S T (coupled S T) (coupled_transfer S T)

theorem function_reducedProduct (S : System V) (T : System W) :
    function (reducedProduct S T) = function S * function T :=
  function_mul_of_transfer_mul S T (reducedProduct S T) (reducedProduct_transfer S T)

end HGM.Reversible
