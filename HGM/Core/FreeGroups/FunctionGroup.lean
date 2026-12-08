import HGM.Core.Reversible.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

/-! # Angle factors and the group of rational functions

This file formalizes `def:group` and the factor-uniqueness argument in
`lem:model-group` of Part I.
-/

noncomputable section
open Polynomial

namespace HGM.FunctionGroup

/-- The open angle interval used in `def:group`. -/
abbrev Angle := {θ : ℝ // 0 < θ ∧ θ < Real.pi}

/-- The factor `P_θ(t)` of the manuscript. -/
def angleFactor (θ : Angle) : ℝ[X] :=
  X ^ 2 + C (2 * Real.cos θ) * X + 1

/-- The reciprocal defect factor associated to an angle. -/
def defectFactor (θ : Angle) : ℝ[X] :=
  X ^ 2 - C (2 * Real.cos θ) * X + 1

@[simp] theorem angleFactor_natDegree (θ : Angle) : (angleFactor θ).natDegree = 2 := by
  unfold angleFactor
  compute_degree <;> norm_num

@[simp] theorem defectFactor_natDegree (θ : Angle) : (defectFactor θ).natDegree = 2 := by
  unfold defectFactor
  compute_degree <;> norm_num

theorem angleFactor_monic (θ : Angle) : (angleFactor θ).Monic := by
  unfold angleFactor
  monicity <;> norm_num

theorem defectFactor_monic (θ : Angle) : (defectFactor θ).Monic := by
  unfold defectFactor
  monicity <;> norm_num

theorem cos_bounds (θ : Angle) : -1 < Real.cos θ ∧ Real.cos θ < 1 := by
  constructor
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi θ.property.1.le le_rfl θ.property.2
    simpa using h
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl θ.property.2.le θ.property.1
    simpa using h

theorem angleFactor_eval_pos (θ : Angle) (x : ℝ) : 0 < (angleFactor θ).eval x := by
  have hcos := cos_bounds θ
  have hc : 0 < 1 - (Real.cos θ) ^ 2 := by nlinarith
  have hs := sq_nonneg (x + Real.cos θ)
  simp only [angleFactor, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  nlinarith

theorem defectFactor_eval_pos (θ : Angle) (x : ℝ) : 0 < (defectFactor θ).eval x := by
  have hcos := cos_bounds θ
  have hc : 0 < 1 - (Real.cos θ) ^ 2 := by nlinarith
  have hs := sq_nonneg (x - Real.cos θ)
  simp only [defectFactor, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  nlinarith

theorem angleFactor_irreducible (θ : Angle) : Irreducible (angleFactor θ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · intro x hx
    exact (ne_of_gt (angleFactor_eval_pos θ x)) hx

theorem defectFactor_irreducible (θ : Angle) : Irreducible (defectFactor θ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · intro x hx
    exact (ne_of_gt (defectFactor_eval_pos θ x)) hx

theorem angleFactor_injective : Function.Injective angleFactor := by
  intro θ φ h
  apply Subtype.ext
  apply Real.injOn_cos ⟨θ.property.1.le, θ.property.2.le⟩
    ⟨φ.property.1.le, φ.property.2.le⟩
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
  simp [angleFactor] at hcoeff
  linarith

theorem defectFactor_injective : Function.Injective defectFactor := by
  intro θ φ h
  apply Subtype.ext
  apply Real.injOn_cos ⟨θ.property.1.le, θ.property.2.le⟩
    ⟨φ.property.1.le, φ.property.2.le⟩
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
  simp [defectFactor] at hcoeff
  linarith

/-- Reflection of angles, which describes the duality operation. -/
def reflectAngle (θ : Angle) : Angle :=
  ⟨Real.pi - θ, by constructor <;> linarith [θ.property.1, θ.property.2]⟩

@[simp] theorem reflectAngle_involutive (θ : Angle) :
    reflectAngle (reflectAngle θ) = θ := by
  apply Subtype.ext
  simp [reflectAngle]

@[simp] theorem angleFactor_comp_neg_X (θ : Angle) :
    (angleFactor θ).comp (-X) = angleFactor (reflectAngle θ) := by
  simp [angleFactor, reflectAngle, Real.cos_pi_sub]

@[simp] theorem defectFactor_eq_comp_neg_X (θ : Angle) :
    defectFactor θ = (angleFactor θ).comp (-X) := by
  simp [defectFactor, angleFactor]
  ring

end HGM.FunctionGroup

namespace HGM.FunctionGroup

/-- All the irreducible factors appearing in `def:group`. -/
inductive FactorIndex
  | plus
  | minus
  | angle (θ : Angle)

/-- The literal factors in the manuscript, including `1-t`. -/
def factor : FactorIndex → ℝ[X]
  | .plus => X + 1
  | .minus => 1 - X
  | .angle θ => angleFactor θ

/-- Monic representatives of the factors. -/
def monicFactor : FactorIndex → ℝ[X]
  | .plus => X + 1
  | .minus => X - 1
  | .angle θ => angleFactor θ

theorem monicFactor_monic (i : FactorIndex) : (monicFactor i).Monic := by
  cases i with
  | plus => simpa [monicFactor] using monic_X_add_C (1 : ℝ)
  | minus => simpa [monicFactor] using monic_X_sub_C (1 : ℝ)
  | angle θ => exact angleFactor_monic θ

theorem factor_irreducible (i : FactorIndex) : Irreducible (factor i) := by
  cases i with
  | plus => simpa [factor] using irreducible_X_sub_C (-1 : ℝ)
  | minus =>
    have h : (1 - X : ℝ[X]) = -(X - C 1) := by simp
    rw [factor, h]
    exact (Associated.neg_left (Associated.refl (X - C (1 : ℝ)))).symm.irreducible (irreducible_X_sub_C (1 : ℝ))
  | angle θ => exact angleFactor_irreducible θ

@[simp] theorem factor_ne_zero (i : FactorIndex) : factor i ≠ 0 :=
  (factor_irreducible i).ne_zero

@[simp] theorem normalize_factor (i : FactorIndex) : normalize (factor i) = monicFactor i := by
  cases i with
  | plus => exact (monicFactor_monic .plus).normalize_eq_self
  | minus =>
    have h : (1 - X : ℝ[X]) = -(X - C 1) := by simp
    change normalize (1 - X : ℝ[X]) = X - 1
    rw [h]
    trans normalize (X - C (1 : ℝ))
    · exact normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr (Associated.neg_left (Associated.refl _)))
    · exact (monic_X_sub_C (1 : ℝ)).normalize_eq_self
  | angle θ => exact (angleFactor_monic θ).normalize_eq_self

theorem monicFactor_injective : Function.Injective monicFactor := by
  intro i j h
  cases i <;> cases j
  all_goals try rfl
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num [monicFactor] at hc
  · have hd := congrArg (fun p : ℝ[X] => p.natDegree) h
    norm_num only [monicFactor, angleFactor_natDegree, show (X + 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℝ), show (X - 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℝ)] at hd
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num [monicFactor] at hc
  · have hd := congrArg (fun p : ℝ[X] => p.natDegree) h
    norm_num only [monicFactor, angleFactor_natDegree, show (X + 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℝ), show (X - 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℝ)] at hd
  · have hd := congrArg (fun p : ℝ[X] => p.natDegree) h
    norm_num only [monicFactor, angleFactor_natDegree, show (X + 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℝ), show (X - 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℝ)] at hd
  · have hd := congrArg (fun p : ℝ[X] => p.natDegree) h
    norm_num only [monicFactor, angleFactor_natDegree, show (X + 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℝ), show (X - 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℝ)] at hd
  · exact congrArg FactorIndex.angle (angleFactor_injective h)

theorem factor_coprime {i j : FactorIndex} (hij : i ≠ j) : IsCoprime (factor i) (factor j) := by
  apply (factor_irreducible i).isCoprime_or_dvd (factor j) |>.resolve_right
  intro hd
  have hassoc : Associated (factor i) (factor j) :=
    (factor_irreducible i).associated_of_dvd (factor_irreducible j) hd
  apply hij
  apply monicFactor_injective
  simpa only [← normalize_factor] using (normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hassoc))

/-- A finite product of literal factors with nonnegative exponents. -/
def natProduct (e : FactorIndex →₀ ℕ) : ℝ[X] := e.prod fun i n => factor i ^ n

theorem natProduct_ne_zero (e : FactorIndex →₀ ℕ) : natProduct e ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (factor_ne_zero i)

/-- The multiplicity of a factor in a natural-exponent product. -/
theorem factorization_natProduct (e : FactorIndex →₀ ℕ) :
    factorization (natProduct e) = e.sum (fun i n => Finsupp.single (monicFactor i) n) := by
  classical
  induction e using Finsupp.induction with
  | zero => simp [natProduct]
  | @single_add i n e hi hn ih =>
    rw [natProduct, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero]
    change factorization (factor i ^ n * natProduct e) = _
    rw [factorization_mul (pow_ne_zero _ (factor_ne_zero i)) (natProduct_ne_zero e),
      factorization_pow, ih]
    have hf : factorization (factor i) = Finsupp.single (monicFactor i) 1 := by
      simp [factorization, UniqueFactorizationMonoid.normalizedFactors_irreducible
        (factor_irreducible i), normalize_factor]
    rw [hf]
    simp [Finsupp.sum_add_index', Finsupp.single_add]

/-- Reading one exponent back from unique factorization. -/
theorem factorization_natProduct_apply (e : FactorIndex →₀ ℕ) (i : FactorIndex) :
    factorization (natProduct e) (monicFactor i) = e i := by
  classical
  rw [factorization_natProduct, Finsupp.sum_apply]
  simp_rw [Finsupp.single_apply, monicFactor_injective.eq_iff]
  exact Finsupp.sum_ite_self_eq' e i

/-- Positive exponents of an integer vector. -/
def posPart (e : FactorIndex →₀ ℤ) : FactorIndex →₀ ℕ :=
  e.mapRange Int.toNat (by simp)

/-- Absolute values of its negative exponents. -/
def negPart (e : FactorIndex →₀ ℤ) : FactorIndex →₀ ℕ :=
  e.mapRange (fun z => (-z).toNat) (by simp)

/-- An actual rational function with the indicated integer exponents. -/
def rationalFunction (e : FactorIndex →₀ ℤ) : RatFunc ℝ :=
  algebraMap ℝ[X] (RatFunc ℝ) (natProduct (posPart e)) /
    algebraMap ℝ[X] (RatFunc ℝ) (natProduct (negPart e))

/-- Unique factorization recovers all integer exponents from the rational function,
    the essential assertion of `lem:model-group(a)`. -/
theorem rationalFunction_injective : Function.Injective rationalFunction := by
  classical
  intro e f h
  have he := RatFunc.algebraMap_ne_zero (natProduct_ne_zero (negPart e))
  have hf := RatFunc.algebraMap_ne_zero (natProduct_ne_zero (negPart f))
  have hc := (div_eq_div_iff he hf).mp h
  rw [← map_mul, ← map_mul] at hc
  have hp := (RatFunc.algebraMap_injective ℝ) hc
  have hfac := congrArg factorization hp
  rw [factorization_mul (natProduct_ne_zero _) (natProduct_ne_zero _),
    factorization_mul (natProduct_ne_zero _) (natProduct_ne_zero _)] at hfac
  ext i
  have hv := congrArg (fun v : ℝ[X] →₀ ℕ => v (monicFactor i)) hfac
  simp only [Finsupp.add_apply, factorization_natProduct_apply, posPart, negPart,
    Finsupp.mapRange_apply] at hv
  omega

end HGM.FunctionGroup

namespace HGM.FunctionGroup

/-- Finite exponent data satisfying the balance condition in `def:group`. -/
structure Data where
  kappa1 : ℤ
  kappa2 : ℤ
  angles : Angle →₀ ℤ
  balance : kappa1 - kappa2 + 2 * angles.sum (fun _ z => z) = 0

namespace Data

@[ext] theorem ext {a b : Data} (h1 : a.kappa1 = b.kappa1)
    (h2 : a.kappa2 = b.kappa2) (hk : a.angles = b.angles) : a = b := by
  cases a
  cases b
  simp_all

/-- The balance condition eliminates the second endpoint exponent. -/
theorem kappa2_eq (a : Data) :
    a.kappa2 = a.kappa1 + 2 * a.angles.sum (fun _ z => z) := by
  linarith [a.balance]

/-- The first endpoint exponent and all angle exponents determine the data. -/
theorem ext_of_kappa1_angles {a b : Data} (h1 : a.kappa1 = b.kappa1)
    (hk : a.angles = b.angles) : a = b := by
  apply ext h1 _ hk
  rw [a.kappa2_eq, b.kappa2_eq, h1, hk]

/-- Multiplication of functions adds all their exponents. -/
def mul (a b : Data) : Data where
  kappa1 := a.kappa1 + b.kappa1
  kappa2 := a.kappa2 + b.kappa2
  angles := a.angles + b.angles
  balance := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    linarith [a.balance, b.balance]

/-- The exponent data of the identity rational function. -/
def one : Data where
  kappa1 := 0
  kappa2 := 0
  angles := 0
  balance := by simp

/-- Inversion negates the exponent data. -/
def inv (a : Data) : Data where
  kappa1 := -a.kappa1
  kappa2 := -a.kappa2
  angles := -a.angles
  balance := by
    rw [Finsupp.sum_neg_index]
    · rw [Finsupp.sum_neg]
      linarith [a.balance]
    · intros; rfl

/-- Signed exponents for the three kinds of irreducible factor. -/
def exponents (a : Data) : FactorIndex →₀ ℤ :=
  Finsupp.single .plus a.kappa1 + Finsupp.single .minus (-a.kappa2) +
    a.angles.mapDomain FactorIndex.angle

@[simp] theorem exponents_plus (a : Data) : a.exponents .plus = a.kappa1 := by
  classical
  simp [exponents, Finsupp.mapDomain_notin_range]

@[simp] theorem exponents_minus (a : Data) : a.exponents .minus = -a.kappa2 := by
  classical
  simp [exponents, Finsupp.mapDomain_notin_range]

@[simp] theorem exponents_angle (a : Data) (θ : Angle) : a.exponents (.angle θ) = a.angles θ := by
  classical
  simp [exponents, Finsupp.mapDomain_apply (fun _ _ h => FactorIndex.angle.inj h)]

theorem exponents_injective : Function.Injective exponents := by
  intro a b h
  apply ext
  · simpa using congrArg (fun e => e .plus) h
  · have hh := congrArg (fun e => e .minus) h
    simpa using hh
  · ext θ
    simpa using congrArg (fun e => e (.angle θ)) h

/-- The rational function of balanced exponent data, with no positivity restriction. -/
def function (a : Data) : RatFunc ℝ := rationalFunction a.exponents

/-- `lem:model-group(a)`: exponent data are uniquely determined by the rational function. -/
theorem function_injective : Function.Injective function :=
  rationalFunction_injective.comp exponents_injective

end Data

/-- Products of reciprocal defect factors, indexed by angle multiplicity. -/
def defectProduct (n : Angle →₀ ℕ) : ℝ[X] := n.prod fun θ m => defectFactor θ ^ m

theorem defectProduct_monic (n : Angle →₀ ℕ) : (defectProduct n).Monic := by
  classical
  exact Polynomial.monic_prod_of_monic _ _ fun θ _ => (defectFactor_monic θ).pow _

theorem defectProduct_natDegree (n : Angle →₀ ℕ) :
    (defectProduct n).natDegree = 2 * n.sum (fun _ m => m) := by
  classical
  unfold defectProduct Finsupp.prod
  rw [Polynomial.natDegree_prod_of_monic]
  · simp only [natDegree_pow, defectFactor_natDegree]
    simp [Finsupp.sum, Finset.mul_sum, mul_comm]
  · intro θ _
    exact (defectFactor_monic θ).pow _

namespace Data

/-- The numerator core polynomial `p_W` of `def:group`. -/
def p (a : Data) : ℝ[X] := defectProduct (a.angles.mapRange Int.toNat (by simp))

/-- The denominator core polynomial `q_W` of `def:group`. -/
def q (a : Data) : ℝ[X] :=
  defectProduct (a.angles.mapRange (fun z => (-z).toNat) (by simp))

/-- The dimension of a group element may be negative before positivity is imposed. -/
def dimension (a : Data) : ℤ := a.kappa1 + a.p.natDegree

theorem dimension_eq_kappa2_add_degree_q (a : Data) :
    a.dimension = a.kappa2 + a.q.natDegree := by
  have hsplit :
      (↑((a.angles.mapRange Int.toNat (by simp)).sum (fun _ (n : ℕ) => n)) : ℤ) -
        (↑((a.angles.mapRange (fun z : ℤ => (-z).toNat) (by simp)).sum (fun _ (n : ℕ) => n)) : ℤ) =
          a.angles.sum (fun _ z => z) := by
    rw [Nat.cast_finsupp_sum, Nat.cast_finsupp_sum]
    rw [Finsupp.sum_mapRange_index, Finsupp.sum_mapRange_index]
    · rw [← Finsupp.sum_sub]
      congr 1
      funext θ z
      omega
    · intro; rfl
    · intro; rfl
  have hdegp := defectProduct_natDegree (a.angles.mapRange Int.toNat (by simp))
  have hdegq := defectProduct_natDegree (a.angles.mapRange (fun z => (-z).toNat) (by simp))
  simp only [dimension, p, q]
  rw [hdegp, hdegq]
  push_cast
  have hb := a.balance
  push_cast at hsplit
  linarith

end Data
end HGM.FunctionGroup

namespace HGM.FunctionGroup

/-- The same rational function written using literal integer powers. -/
def zProduct (e : FactorIndex →₀ ℤ) : RatFunc ℝ :=
  e.prod fun i z => (algebraMap ℝ[X] (RatFunc ℝ) (factor i)) ^ z

theorem zpow_eq_nat_parts (x : RatFunc ℝ) (z : ℤ) :
    x ^ z = x ^ z.toNat / x ^ (-z).toNat := by
  cases z with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc]

theorem rationalFunction_eq_zProduct (e : FactorIndex →₀ ℤ) :
    rationalFunction e = zProduct e := by
  classical
  unfold rationalFunction natProduct posPart negPart zProduct
  simp only [map_finsuppProd, map_pow]
  rw [Finsupp.prod_mapRange_index, Finsupp.prod_mapRange_index]
  · simp_rw [zpow_eq_nat_parts]
    exact (Finset.prod_div_distrib _ _).symm
  · intro; simp
  · intro; simp

theorem zProduct_add (e f : FactorIndex →₀ ℤ) :
    zProduct (e + f) = zProduct e * zProduct f := by
  classical
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) fun i _ _ =>
    zpow_add₀ (RatFunc.algebraMap_ne_zero (factor_ne_zero i)) _ _

@[simp] theorem zProduct_zero : zProduct 0 = 1 := by simp [zProduct]

theorem zProduct_neg (e : FactorIndex →₀ ℤ) : zProduct (-e) = (zProduct e)⁻¹ := by
  classical
  unfold zProduct
  rw [Finsupp.prod_neg_index]
  · simp only [zpow_neg, Finsupp.prod, Finset.prod_inv_distrib]
  · intro; simp

@[simp] theorem rationalFunction_zero : rationalFunction 0 = 1 := by
  rw [rationalFunction_eq_zProduct, zProduct_zero]

theorem rationalFunction_add (e f : FactorIndex →₀ ℤ) :
    rationalFunction (e + f) = rationalFunction e * rationalFunction f := by
  simp only [rationalFunction_eq_zProduct, zProduct_add]

theorem rationalFunction_neg (e : FactorIndex →₀ ℤ) :
    rationalFunction (-e) = (rationalFunction e)⁻¹ := by
  simp only [rationalFunction_eq_zProduct, zProduct_neg]

namespace Data

@[simp] theorem exponents_mul (a b : Data) : (a.mul b).exponents = a.exponents + b.exponents := by
  classical
  ext i
  cases i <;> simp [mul, add_comm]

@[simp] theorem exponents_one : one.exponents = 0 := by
  simp [exponents, one]

@[simp] theorem exponents_inv (a : Data) : a.inv.exponents = -a.exponents := by
  classical
  ext i
  cases i <;> simp [inv]

/-- `lem:model-group(a)`: multiplication adds endpoint multiplicities and angle exponents. -/
theorem function_mul (a b : Data) : (a.mul b).function = a.function * b.function := by
  simp only [function, exponents_mul, rationalFunction_add]

@[simp] theorem function_one : one.function = 1 := by
  simp [function]

theorem function_inv (a : Data) : a.inv.function = a.function⁻¹ := by
  simp only [function, exponents_inv, rationalFunction_neg]

end Data

/-- The reflection of angles is an equivalence. -/
def reflectEquiv : Angle ≃ Angle where
  toFun := reflectAngle
  invFun := reflectAngle
  left_inv := reflectAngle_involutive
  right_inv := reflectAngle_involutive

namespace Data

/-- The dual operation on balanced exponent data, `lem:model-group(c)`. -/
def dual (a : Data) : Data where
  kappa1 := a.kappa2
  kappa2 := a.kappa1
  angles := -(a.angles.mapDomain reflectAngle)
  balance := by
    rw [Finsupp.sum_neg_index (fun _ => rfl), Finsupp.sum_mapDomain_index]
    · rw [Finsupp.sum_neg]
      linarith [a.balance]
    · intro; rfl
    · intro _ _ _; simp [add_comm]

@[simp] theorem dual_kappa1 (a : Data) : a.dual.kappa1 = a.kappa2 := rfl
@[simp] theorem dual_kappa2 (a : Data) : a.dual.kappa2 = a.kappa1 := rfl

/-- The angle multiplicity formula in `lem:model-group(c)`. -/
@[simp] theorem dual_angle (a : Data) (θ : Angle) :
    a.dual.angles θ = -a.angles (reflectAngle θ) := by
  change -((a.angles.mapDomain reflectEquiv) θ) = _
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

@[simp] theorem dual_dual (a : Data) : a.dual.dual = a := by
  refine Data.ext (a := a.dual.dual) (b := a) ?_ ?_ ?_
  · rfl
  · rfl
  · ext θ; simp

@[simp] theorem dual_mul (a b : Data) : (a.mul b).dual = a.dual.mul b.dual := by
  refine Data.ext (a := (a.mul b).dual) (b := a.dual.mul b.dual) ?_ ?_ ?_
  · rfl
  · rfl
  · ext θ; simp [mul, add_comm]

@[simp] theorem dual_one : one.dual = one := by
  apply ext <;> simp [one]
  ext θ
  simp

/-- The exponent vector of `L=(1+t)/(1-t)`. -/
def L : Data where
  kappa1 := 1
  kappa2 := 1
  angles := 0
  balance := by simp

@[simp] theorem dual_L : L.dual = L := by
  apply ext <;> simp [L]
  ext θ
  simp

end Data
end HGM.FunctionGroup

namespace HGM.FunctionGroup

namespace Data

@[simp] theorem function_ne_zero (a : Data) : a.function ≠ 0 := by
  exact div_ne_zero
    (RatFunc.algebraMap_ne_zero (natProduct_ne_zero _))
    (RatFunc.algebraMap_ne_zero (natProduct_ne_zero _))

instance : CommGroup Data where
  mul := mul
  one := one
  inv := inv
  mul_assoc a b c := by
    apply Data.ext <;> dsimp [mul]
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  one_mul a := by
    change Data.mul Data.one a = a
    apply Data.ext <;> simp [Data.mul, Data.one]
  mul_one a := by
    change Data.mul a Data.one = a
    apply Data.ext <;> simp [Data.mul, Data.one]
  inv_mul_cancel a := by
    change Data.mul (Data.inv a) a = Data.one
    apply Data.ext <;> simp [Data.mul, Data.inv, Data.one]
  mul_comm a b := by
    apply Data.ext <;> dsimp [mul]
    · exact add_comm _ _
    · exact add_comm _ _
    · exact add_comm _ _

/-- The endpoint multiplicity pair is a homomorphism, as asserted in `lem:model-group(a)`. -/
def kappaHom : Data →* Multiplicative (ℤ × ℤ) where
  toFun a := Multiplicative.ofAdd (a.kappa1, a.kappa2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The group embeds faithfully in the units of the rational function field. -/
def functionHom : Data →* (RatFunc ℝ)ˣ where
  toFun a := Units.mk0 a.function a.function_ne_zero
  map_one' := Units.ext function_one
  map_mul' a b := Units.ext (function_mul a b)

theorem functionHom_injective : Function.Injective functionHom := by
  intro a b h
  exact function_injective (congrArg Units.val h)

/-- `lem:model-group(c)`: duality is an involutive group automorphism. -/
def dualEquiv : Data ≃* Data where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual
  map_mul' := dual_mul

end Data

/-- Reflection exchanges the two endpoint factors and reflects interior angles. -/
def reflectIndex : FactorIndex → FactorIndex
  | .plus => .minus
  | .minus => .plus
  | .angle θ => .angle (reflectAngle θ)

@[simp] theorem reflectIndex_involutive (i : FactorIndex) :
    reflectIndex (reflectIndex i) = i := by cases i <;> simp [reflectIndex]

/-- Substitution of `-t` in a polynomial, followed by inclusion in `ℝ(t)`. -/
def negPolynomialMap : ℝ[X] →+* RatFunc ℝ :=
  (algebraMap ℝ[X] (RatFunc ℝ)).comp (Polynomial.compRingHom (-X))

theorem negPolynomialMap_nonzero :
    nonZeroDivisors ℝ[X] ≤ (nonZeroDivisors (RatFunc ℝ)).comap negPolynomialMap := by
  intro p hp
  apply mem_nonZeroDivisors_of_ne_zero
  apply RatFunc.algebraMap_ne_zero
  exact (Polynomial.comp_neg_X_eq_zero_iff (p := p)).not.mpr (nonZeroDivisors.ne_zero hp)

/-- Substitution `W(t) ↦ W(-t)` as a homomorphism of the rational function field. -/
def negSubstitution : RatFunc ℝ →+* RatFunc ℝ :=
  RatFunc.liftRingHom negPolynomialMap negPolynomialMap_nonzero

@[simp] theorem negSubstitution_algebraMap (p : ℝ[X]) :
    negSubstitution (algebraMap ℝ[X] (RatFunc ℝ) p) =
      algebraMap ℝ[X] (RatFunc ℝ) (p.comp (-X)) := by
  exact RatFunc.liftRingHom_algebraMap _ _ p

@[simp] theorem factor_comp_neg_X (i : FactorIndex) :
    (factor i).comp (-X) = factor (reflectIndex i) := by
  cases i <;> simp [factor, reflectIndex] <;> ring

theorem negSubstitution_zProduct (e : FactorIndex →₀ ℤ) :
    negSubstitution (zProduct e) = zProduct (e.mapDomain reflectIndex) := by
  classical
  unfold zProduct
  rw [map_finsuppProd, Finsupp.prod_mapDomain_index]
  · apply Finsupp.prod_congr
    intro i _
    simp only [map_zpow₀, negSubstitution_algebraMap, factor_comp_neg_X]
  · intro; simp
  · intro i m n
    exact zpow_add₀ (RatFunc.algebraMap_ne_zero (factor_ne_zero i)) m n

namespace Data

@[simp] theorem exponents_dual (a : Data) :
    a.dual.exponents = -(a.exponents.mapDomain reflectIndex) := by
  classical
  let heq : FactorIndex ≃ FactorIndex :=
    ⟨reflectIndex, reflectIndex, reflectIndex_involutive, reflectIndex_involutive⟩
  ext i
  change a.dual.exponents i = -((a.exponents.mapDomain heq) i)
  rw [Finsupp.mapDomain_equiv_apply]
  cases i <;> simp [heq, reflectIndex]

/-- The automorphism on exponent data is the manuscript's actual rational-function
    duality `W^∨(t)=1/W(-t)`, completing the functional part of `lem:model-group(c)`. -/
theorem function_dual (a : Data) : a.dual.function = (negSubstitution a.function)⁻¹ := by
  simp only [function, rationalFunction_eq_zProduct, exponents_dual, zProduct_neg,
    negSubstitution_zProduct]

end Data
end HGM.FunctionGroup


namespace HGM.FunctionGroup

theorem defectFactor_reciprocal (θ : Angle) : (defectFactor θ).reverse = defectFactor θ := by
  ext n
  by_cases hn : n ≤ 2
  · rw [Polynomial.coeff_reverse, defectFactor_natDegree]
    interval_cases n <;> norm_num [defectFactor, Polynomial.revAt, Polynomial.coeff_one]
  · have hn' : (defectFactor θ).natDegree < n := by simpa using Nat.lt_of_not_ge hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.reverse_natDegree_le _) hn'),
      Polynomial.coeff_eq_zero_of_natDegree_lt hn']

/-- Each interior angle gives one admissible defect factor. -/
def angleDefect (θ : Angle) : HGM.CorePoly where
  poly := defectFactor θ
  monic := defectFactor_monic θ
  reciprocal := defectFactor_reciprocal θ
  even_degree := by simp
  at_one_ne_zero := ne_of_gt (defectFactor_eval_pos θ 1)
  at_neg_one_ne_zero := ne_of_gt (defectFactor_eval_pos θ (-1))

@[simp] theorem angleDefect_poly (θ : Angle) : (angleDefect θ).poly = defectFactor θ := rfl

theorem defectFactor_coprime {θ φ : Angle} (h : θ ≠ φ) :
    IsCoprime (defectFactor θ) (defectFactor φ) := by
  apply ((defectFactor_irreducible θ).isCoprime_or_dvd (defectFactor φ)).resolve_right
  intro hd
  apply h
  apply defectFactor_injective
  exact Polynomial.eq_of_monic_of_associated (defectFactor_monic θ) (defectFactor_monic φ)
    ((defectFactor_irreducible θ).associated_of_dvd (defectFactor_irreducible φ) hd)

end HGM.FunctionGroup

namespace HGM.FunctionGroup

@[simp] theorem defectFactor_comp_neg_X (θ : Angle) :
    (defectFactor θ).comp (-X) = angleFactor θ := by
  rw [defectFactor_eq_comp_neg_X, Polynomial.comp_neg_X_comp_neg_X]

/-- The part of a function contributed by its interior angles. -/
def angleZProduct (k : Angle →₀ ℤ) : RatFunc ℝ :=
  k.prod fun θ z => (algebraMap ℝ[X] (RatFunc ℝ) (angleFactor θ)) ^ z

theorem zProduct_mapDomain_angle (k : Angle →₀ ℤ) :
    zProduct (k.mapDomain FactorIndex.angle) = angleZProduct k := by
  classical
  unfold zProduct angleZProduct
  rw [Finsupp.prod_mapDomain_index]
  · rfl
  · intro; simp
  · intro i m n
    exact zpow_add₀ (RatFunc.algebraMap_ne_zero (factor_ne_zero i)) m n

theorem algebraMap_defectProduct_comp_neg_X (n : Angle →₀ ℕ) :
    algebraMap ℝ[X] (RatFunc ℝ) ((defectProduct n).comp (-X)) =
      n.prod (fun θ m => (algebraMap ℝ[X] (RatFunc ℝ) (angleFactor θ)) ^ m) := by
  classical
  change algebraMap ℝ[X] (RatFunc ℝ) ((Polynomial.compRingHom (-X)) _) = _
  rw [defectProduct, map_finsuppProd, map_finsuppProd]
  simp only [map_pow, Polynomial.coe_compRingHom_apply, defectFactor_comp_neg_X]

theorem angleZProduct_eq_defect_ratio (k : Angle →₀ ℤ) :
    angleZProduct k =
      algebraMap ℝ[X] (RatFunc ℝ)
        ((defectProduct (k.mapRange Int.toNat (by simp))).comp (-X)) /
      algebraMap ℝ[X] (RatFunc ℝ)
        ((defectProduct (k.mapRange (fun z => (-z).toNat) (by simp))).comp (-X)) := by
  classical
  rw [algebraMap_defectProduct_comp_neg_X, algebraMap_defectProduct_comp_neg_X,
    Finsupp.prod_mapRange_index, Finsupp.prod_mapRange_index]
  · unfold angleZProduct
    simp_rw [zpow_eq_nat_parts]
    exact Finset.prod_div_distrib _ _
  · intro; simp
  · intro; simp

namespace Data

/-- The explicit rational-function formula in `def:group`, with its reduced angle
    numerator and denominator. Integer powers allow arbitrary endpoint multiplicities. -/
theorem function_formula (a : Data) :
    a.function =
      (algebraMap ℝ[X] (RatFunc ℝ) (X + 1)) ^ a.kappa1 *
      (algebraMap ℝ[X] (RatFunc ℝ) (1 - X)) ^ (-a.kappa2) *
      (algebraMap ℝ[X] (RatFunc ℝ) (a.p.comp (-X)) /
        algebraMap ℝ[X] (RatFunc ℝ) (a.q.comp (-X))) := by
  classical
  rw [function, rationalFunction_eq_zProduct, exponents, zProduct_add, zProduct_add,
    zProduct_mapDomain_angle, angleZProduct_eq_defect_ratio]
  simp only [zProduct, Finsupp.prod_single_index, zpow_zero, factor, p, q]

/-- The distinguished element has the manuscript's literal function `L`. -/
theorem function_L : L.function =
    algebraMap ℝ[X] (RatFunc ℝ) (X + 1) /
      algebraMap ℝ[X] (RatFunc ℝ) (1 - X) := by
  rw [function_formula]
  simp [L, p, q, defectProduct, div_eq_mul_inv]

end Data
end HGM.FunctionGroup

namespace HGM.FunctionGroup

theorem defectProduct_reciprocal (n : Angle →₀ ℕ) :
    (defectProduct n).reverse = defectProduct n := by
  classical
  have hp : ∀ θ (m : ℕ), (defectFactor θ ^ m).reverse = defectFactor θ ^ m := by
    intro θ m
    induction m with
    | zero => simp only [pow_zero, ← C_1, reverse_C]
    | succ m ih => rw [pow_succ, reverse_mul_of_domain, ih, defectFactor_reciprocal]
  unfold defectProduct Finsupp.prod
  induction n.support using Finset.induction with
  | empty => simp only [Finset.prod_empty, ← C_1, reverse_C]
  | @insert θ s hθ ih =>
    rw [Finset.prod_insert hθ, reverse_mul_of_domain, hp, ih]

theorem defectProduct_eval_pos (n : Angle →₀ ℕ) (x : ℝ) :
    0 < (defectProduct n).eval x := by
  classical
  unfold defectProduct Finsupp.prod
  rw [Polynomial.eval_prod]
  apply Finset.prod_pos
  intro θ _
  simp only [eval_pow]
  exact pow_pos (defectFactor_eval_pos θ x) _

/-- Any finite angle multiset yields a defect in the sense of `def:admissible`. -/
def productDefect (n : Angle →₀ ℕ) : HGM.CorePoly where
  poly := defectProduct n
  monic := defectProduct_monic n
  reciprocal := defectProduct_reciprocal n
  even_degree := by rw [defectProduct_natDegree]; exact even_two_mul _
  at_one_ne_zero := ne_of_gt (defectProduct_eval_pos n 1)
  at_neg_one_ne_zero := ne_of_gt (defectProduct_eval_pos n (-1))

@[simp] theorem productDefect_poly (n : Angle →₀ ℕ) : (productDefect n).poly = defectProduct n := rfl

theorem defectProduct_coprime_of_disjoint {m n : Angle →₀ ℕ}
    (h : Disjoint m.support n.support) : IsCoprime (defectProduct m) (defectProduct n) := by
  classical
  unfold defectProduct Finsupp.prod
  apply IsCoprime.prod_left
  intro θ hθ
  apply IsCoprime.prod_right
  intro φ hφ
  apply (defectFactor_coprime _).pow
  intro hθφ
  subst φ
  exact (Finset.disjoint_left.mp h hθ hφ)

namespace Data

/-- The numerator core polynomial of balanced exponent data. -/
def pDefect (a : Data) : HGM.CorePoly := productDefect (a.angles.mapRange Int.toNat (by simp))

/-- The denominator core polynomial of balanced exponent data. -/
def qDefect (a : Data) : HGM.CorePoly :=
  productDefect (a.angles.mapRange (fun z => (-z).toNat) (by simp))

@[simp] theorem pDefect_poly (a : Data) : a.pDefect.poly = a.p := rfl
@[simp] theorem qDefect_poly (a : Data) : a.qDefect.poly = a.q := rfl

/-- Positive and negative multiplicities never contain a common angle. -/
theorem p_coprime_q (a : Data) : IsCoprime a.p a.q := by
  apply defectProduct_coprime_of_disjoint
  classical
  apply Finset.disjoint_left.mpr
  intro θ hp hq
  simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hp hq
  omega

/-- Positive endpoint multiplicities recover the unique admissible triple of
    `lem:model-group(b)`; root location is established in `UnitCircle`. -/
def toTriple (a : Data) (h1 : 1 ≤ a.kappa1) (h2 : 1 ≤ a.kappa2) : HGM.Triple where
  p := a.pDefect
  q := a.qDefect
  d := a.dimension.toNat
  coprime := a.p_coprime_q
  p_degree_lt := by
    change a.p.natDegree < a.dimension.toNat
    have hd : a.dimension = a.kappa1 + a.p.natDegree := rfl
    omega
  q_degree_le := by
    change a.q.natDegree ≤ a.dimension.toNat
    have hd := a.dimension_eq_kappa2_add_degree_q
    omega

@[simp] theorem toTriple_p_poly (a : Data) (h1 h2) : (a.toTriple h1 h2).p.poly = a.p := rfl
@[simp] theorem toTriple_q_poly (a : Data) (h1 h2) : (a.toTriple h1 h2).q.poly = a.q := rfl

@[simp] theorem toTriple_kappa1 (a : Data) (h1 h2) :
    ((a.toTriple h1 h2).kappa1 : ℤ) = a.kappa1 := by
  simp only [Triple.kappa1, toTriple]
  change ((a.dimension.toNat - a.p.natDegree : ℕ) : ℤ) = a.kappa1
  have hd : a.dimension = a.kappa1 + a.p.natDegree := rfl
  omega

@[simp] theorem toTriple_kappa2 (a : Data) (h1 h2) :
    ((a.toTriple h1 h2).kappa2 : ℤ) = a.kappa2 := by
  simp only [Triple.kappa2, toTriple]
  change ((a.dimension.toNat - a.q.natDegree : ℕ) : ℤ) = a.kappa2
  have hd := a.dimension_eq_kappa2_add_degree_q
  omega

theorem toTriple_admissible (a : Data) (h1 h2) : (a.toTriple h1 h2).Admissible := by
  have hk := a.toTriple_kappa2 h1 h2
  unfold Triple.Admissible
  omega

end Data
end HGM.FunctionGroup

namespace HGM.Triple

/-- Endpoint and defect factorization of the rational function of a triple. -/
theorem W_factor_formula (T : Triple) :
    T.W =
      (algebraMap ℝ[X] (RatFunc ℝ) (X + 1)) ^ (T.kappa1 : ℤ) *
      (algebraMap ℝ[X] (RatFunc ℝ) (1 - X)) ^ (-(T.kappa2 : ℤ)) *
      (algebraMap ℝ[X] (RatFunc ℝ) (T.p.poly.comp (-X)) /
        algebraMap ℝ[X] (RatFunc ℝ) (T.q.poly.comp (-X))) := by
  have hp : (-X - 1 : ℝ[X]) ^ T.kappa1 = C T.nu * (X + 1) ^ T.kappa1 := by
    rw [show (-X - 1 : ℝ[X]) = C (-1) * (X + 1) by simp; ring,
      mul_pow, ← C_pow, T.neg_one_pow_kappa1]
  have hn : C T.nu * T.f.comp (-X) = (X + 1) ^ T.kappa1 * T.p.poly.comp (-X) := by
    simp only [f, mul_comp, pow_comp, sub_comp, X_comp, one_comp]
    rw [hp]
    have hs : C T.nu * C T.nu = (1 : ℝ[X]) := by
      rw [← C_mul, ← pow_two, T.nu_sq, C_1]
    calc
      _ = (C T.nu * C T.nu) * ((X + 1) ^ T.kappa1 * T.p.poly.comp (-X)) := by ring
      _ = _ := by rw [hs, one_mul]
  have hd : T.g.comp (-X) = (1 - X) ^ T.kappa2 * T.q.poly.comp (-X) := by
    simp only [g, mul_comp, pow_comp, add_comp, X_comp, one_comp]
    congr 2
    ring
  rw [W, hn, hd]
  simp only [map_mul, map_pow, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv_rev]
  ring

end HGM.Triple

namespace HGM.FunctionGroup.Data

/-- The constructed admissible triple has exactly the original rational function. -/
theorem toTriple_W (a : Data) (h1 h2) : (a.toTriple h1 h2).W = a.function := by
  rw [HGM.Triple.W_factor_formula, function_formula, toTriple_kappa1, toTriple_kappa2,
    toTriple_p_poly, toTriple_q_poly]

end HGM.FunctionGroup.Data

namespace HGM.FunctionGroup

/-- The two constructions of rational substitution `t ↦ -t` coincide. -/
theorem negSubstitution_eq_negX (w : RatFunc ℝ) :
    negSubstitution w = HGM.Triple.negX w := by
  induction w using RatFunc.induction_on with
  | f p q hq =>
    rw [map_div₀, negSubstitution_algebraMap, negSubstitution_algebraMap,
      HGM.Triple.negX_apply_div]

namespace Data

/-- No other triple can have the same function as the recovered triple. -/
theorem eq_toTriple_of_W_eq (a : Data) (h1 h2) (T : HGM.Triple)
    (hW : T.W = a.function) : T = a.toTriple h1 h2 := by
  apply HGM.Triple.W_injective
  rw [toTriple_W]
  exact hW

/-- Recovering triples commutes with the manuscript's duality. -/
theorem toTriple_dual (a : Data) (h1 : 1 ≤ a.kappa1) (h2 : 1 ≤ a.kappa2) :
    a.dual.toTriple h2 h1 = (a.toTriple h1 h2).dual (a.toTriple_admissible h1 h2) := by
  apply HGM.Triple.W_injective
  rw [toTriple_W, function_dual, HGM.Triple.dual_W, toTriple_W,
    negSubstitution_eq_negX]

/-- The degree of the numerator core polynomial after duality is the original denominator degree. -/
theorem dual_p_natDegree (a : Data) : a.dual.p.natDegree = a.q.natDegree := by
  simp only [p, q, defectProduct_natDegree]
  congr 1
  rw [Finsupp.sum_mapRange_index, Finsupp.sum_mapRange_index]
  · change (-a.angles.mapDomain reflectAngle).sum (fun _ z => z.toNat) = _
    rw [Finsupp.sum_neg_index (fun _ => rfl),
      Finsupp.sum_mapDomain_index_inj (Function.Involutive.injective reflectAngle_involutive)]
  · intro; rfl
  · intro; rfl

/-- Duality preserves the dimension defined in `def:group`, including ambient
    elements whose endpoint multiplicities are negative. -/
theorem dimension_dual (a : Data) : a.dual.dimension = a.dimension := by
  rw [dimension, dual_kappa1, dual_p_natDegree, dimension_eq_kappa2_add_degree_q]

end Data
end HGM.FunctionGroup

namespace HGM.FunctionGroup

namespace Data

@[simp] theorem toTriple_dimension (a : Data) (h1 h2) :
    ((a.toTriple h1 h2).d : ℤ) = a.dimension := by
  change (a.dimension.toNat : ℤ) = a.dimension
  have hd : a.dimension = a.kappa1 + a.p.natDegree := rfl
  omega

end Data

/-- The literal subgroup of rational-function units in `def:group`. Its membership
    condition is precisely existence of finite balanced integer exponent data. -/
def rationalGroup : Subgroup (RatFunc ℝ)ˣ := Data.functionHom.range

/-- `lem:model-group(a)`: balanced exponent data and the actual rational-function
    group are equivalent, by the proved uniqueness of irreducible exponents. -/
def modelEquiv : Data ≃* rationalGroup :=
  MulEquiv.ofBijective Data.functionHom.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr Data.functionHom_injective,
      Data.functionHom.rangeRestrict_surjective⟩

/-- The endpoint multiplicity homomorphism on the actual rational-function group. -/
def kappa : rationalGroup →* Multiplicative (ℤ × ℤ) :=
  Data.kappaHom.comp modelEquiv.symm.toMonoidHom

/-- Duality on the actual rational-function group. -/
def dualEquiv : rationalGroup ≃* rationalGroup :=
  (modelEquiv.symm.trans Data.dualEquiv).trans modelEquiv

@[simp] theorem dualEquiv_involutive (w : rationalGroup) : dualEquiv (dualEquiv w) = w := by
  simp [dualEquiv, Data.dualEquiv]

end HGM.FunctionGroup

namespace HGM.FunctionGroup

/-- Natural-exponent products also have unique multiplicities. -/
theorem natProduct_injective : Function.Injective natProduct := by
  intro n m h
  ext i
  have he := congrArg (fun p : ℝ[X] => factorization p (monicFactor i)) h
  simpa only [factorization_natProduct_apply] using he

/-- Uniqueness of the finite angle multiplicities of a core polynomial. -/
theorem defectProduct_injective : Function.Injective defectProduct := by
  classical
  intro n m h
  apply Finsupp.mapDomain_injective (f := FactorIndex.angle) (fun _ _ h => FactorIndex.angle.inj h)
  apply natProduct_injective
  have hn : ∀ k : Angle →₀ ℕ,
      natProduct (k.mapDomain FactorIndex.angle) = (defectProduct k).comp (-X) := by
    intro k
    unfold natProduct defectProduct
    rw [Finsupp.prod_mapDomain_index_inj (fun _ _ h => FactorIndex.angle.inj h)]
    change _ = (Polynomial.compRingHom (-X)) _
    rw [map_finsuppProd]
    simp only [map_pow, Polynomial.coe_compRingHom_apply, defectFactor_comp_neg_X, factor]
  rw [hn, hn, h]

end HGM.FunctionGroup
