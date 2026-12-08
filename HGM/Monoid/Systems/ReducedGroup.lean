import HGM.Monoid.Systems.FunctionsDefs
import HGM.Monoid.Systems.Operations

/-!+# The full normalized reciprocal rational-function group

No condition on the location of poles or zeros is imposed. The scalar
reciprocity type is determined by the rational function itself.
-/

noncomputable section

namespace HGM.Reversible

namespace RationalFunction

theorem val_ne_zero (W : RationalFunction) : W.val ≠ 0 := by
  intro h
  have hn := W.normalized
  rw [h, RatFunc.eval_zero] at hn
  exact zero_ne_one hn

theorem type_eq_of_val_eq {W Z : RationalFunction} (h : W.val = Z.val) : W.ν = Z.ν := by
  apply RatFunc.C_injective
  apply mul_right_cancel₀ W.val_ne_zero
  calc
    RatFunc.C W.ν * W.val = invertSubstitution W.val := W.reciprocal.symm
    _ = RatFunc.C Z.ν * W.val := by rw [h, Z.reciprocal]

@[ext] theorem ext {W Z : RationalFunction} (h : W.val = Z.val) : W = Z := by
  have ht := type_eq_of_val_eq h
  cases W
  cases Z
  cases h
  cases ht
  rfl

theorem val_injective : Function.Injective RationalFunction.val := fun _ _ => ext

theorem num_eval_ne_zero (W : RationalFunction) : W.val.num.eval 0 ≠ 0 := by
  intro h
  have hn := W.normalized
  change W.val.num.eval 0 / W.val.denom.eval 0 = 1 at hn
  rw [h, zero_div] at hn
  exact zero_ne_one hn

/-- Regularity of a product follows from divisibility of its reduced
denominator, so cancellation is fully allowed. -/
theorem regular_mul {W Z : RatFunc ℝ} (hW : RegularAt W 0) (hZ : RegularAt Z 0) :
    RegularAt (W * Z) 0 := by
  intro h
  have hz := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (RatFunc.denom_mul_dvd W Z) h
  rw [Polynomial.eval_mul] at hz
  exact (mul_ne_zero hW hZ) hz

theorem regular_inv (W : RationalFunction) : RegularAt W.val⁻¹ 0 := by
  intro h
  exact W.num_eval_ne_zero (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (RatFunc.denom_inv_dvd W.val_ne_zero) h)

def one : RationalFunction where
  val := 1
  ν := 1
  type_sq := by norm_num
  regular := by simp [RegularAt, RatFunc.denom_one]
  normalized := by simp
  reciprocal := by simp

def mul (W Z : RationalFunction) : RationalFunction where
  val := W.val * Z.val
  ν := W.ν * Z.ν
  type_sq := by
    calc
      (W.ν * Z.ν) * (W.ν * Z.ν) = (W.ν * W.ν) * (Z.ν * Z.ν) := by ring
      _ = 1 := by rw [W.type_sq, Z.type_sq]; norm_num
  regular := regular_mul W.regular Z.regular
  normalized := by
    rw [RatFunc.eval_mul (f := RingHom.id ℝ) (a := 0) (x := W.val) (y := Z.val)
        (show W.val.denom.eval 0 ≠ 0 from W.regular)
        (show Z.val.denom.eval 0 ≠ 0 from Z.regular),
      W.normalized, Z.normalized, one_mul]
  reciprocal := by
    rw [map_mul, W.reciprocal, Z.reciprocal, map_mul]
    ring

def inv (W : RationalFunction) : RationalFunction where
  val := W.val⁻¹
  ν := W.ν
  type_sq := W.type_sq
  regular := regular_inv W
  normalized := by
    have h := RatFunc.eval_mul (x := W.val) (y := W.val⁻¹)
      (f := RingHom.id ℝ) (a := 0)
      (show W.val.denom.eval 0 ≠ 0 from W.regular)
      (show (W.val⁻¹).denom.eval 0 ≠ 0 from W.regular_inv)
    rw [mul_inv_cancel₀ W.val_ne_zero, RatFunc.eval_one, W.normalized, one_mul] at h
    exact h.symm
  reciprocal := by
    rw [map_inv₀, W.reciprocal, mul_inv, ← map_inv₀]
    rw [inv_eq_of_mul_eq_one_left W.type_sq]

instance : CommGroup RationalFunction where
  one := one
  mul := mul
  inv := inv
  mul_assoc W Z Q := by apply ext; exact mul_assoc _ _ _
  one_mul W := by apply ext; exact one_mul _
  mul_one W := by apply ext; exact mul_one _
  inv_mul_cancel W := by apply ext; exact inv_mul_cancel₀ W.val_ne_zero
  mul_comm W Z := by apply ext; exact mul_comm _ _

@[simp] theorem val_one : (1 : RationalFunction).val = 1 := rfl
@[simp] theorem val_mul (W Z : RationalFunction) : (W * Z).val = W.val * Z.val := rfl
@[simp] theorem val_inv (W : RationalFunction) : (W⁻¹).val = W.val⁻¹ := rfl
@[simp] theorem type_one : (1 : RationalFunction).ν = 1 := rfl
@[simp] theorem type_mul (W Z : RationalFunction) : (W * Z).ν = W.ν * Z.ν := rfl
@[simp] theorem type_inv (W : RationalFunction) : (W⁻¹).ν = W.ν := rfl

/-- The full normalized reciprocal class is a subgroup of the nonzero real
rational functions, rather than a group of unit-circle factor records. -/
def valUnitsHom : RationalFunction →* (RatFunc ℝ)ˣ where
  toFun W := Units.mk0 W.val W.val_ne_zero
  map_one' := by ext; rfl
  map_mul' W Z := by ext; rfl

theorem valUnitsHom_injective : Function.Injective valUnitsHom := by
  intro W Z h
  apply ext
  exact congrArg Units.val h

end RationalFunction
end HGM.Reversible
