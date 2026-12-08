import HGM.Core.Reversible.RankOne
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Powers of the signed shift

All sign computations take place in the automorphism group. In particular,
the proofs do not normalize powers in the endomorphism ring of the actual
sequence space.
-/

namespace HGM.SignedPowers

/-- An even power of an involution is the identity. -/
theorem pow_eq_one_of_even {G : Type*} [Monoid G] (z : G) (hz : z ^ 2 = 1)
    {n : ℕ} (hn : Even n) : z ^ n = 1 := by
  obtain ⟨k, hk⟩ := hn
  have hk' : n = 2 * k := by simpa only [two_mul] using hk
  rw [hk', pow_mul, hz, one_pow]

/-- An odd power of an involution is itself. -/
theorem pow_eq_self_of_odd {G : Type*} [Monoid G] (z : G) (hz : z ^ 2 = 1)
    {n : ℕ} (hn : Odd n) : z ^ n = z := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_add, pow_mul, hz, one_pow, pow_one, one_mul]

section LinearEquiv

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The central scalar `-I` is an involution. -/
theorem negEquiv_sq : (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ^ 2 = 1 := by
  ext v
  simp only [pow_two, LinearEquiv.mul_apply, LinearEquiv.neg_apply,
    neg_neg]
  rfl

/-- Scalar negation commutes with every linear automorphism. -/
theorem negEquiv_commute (T : V ≃ₗ[ℝ] V) :
    Commute (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) T := by
  change LinearEquiv.neg ℝ * T = T * LinearEquiv.neg ℝ
  ext v
  simp only [LinearEquiv.mul_apply, LinearEquiv.neg_apply, map_neg]

/-- Scalar negation belongs to the center of the automorphism group. -/
theorem negEquiv_mem_center :
    (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ∈ Subgroup.center (V ≃ₗ[ℝ] V) := by
  apply Subgroup.mem_center_iff.mpr
  intro T
  exact (negEquiv_commute T).symm.eq

/-- A normalized observation witnesses the nontriviality of `-I`. -/
theorem negEquiv_ne_one_of_observation (e : V) (c : V →ₗ[ℝ] ℝ) (hce : c e = 1) :
    (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ≠ 1 := by
  intro he
  have hc := congrArg (fun T : V ≃ₗ[ℝ] V => c (T e)) he
  change c (-e) = c e at hc
  rw [map_neg, hce] at hc
  norm_num at hc

/-- Forgetting invertibility preserves every natural power. -/
theorem toLinearMap_pow (X : V ≃ₗ[ℝ] V) (k : ℕ) :
    (X ^ k).toLinearMap = X.toLinearMap ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', LinearEquiv.coe_toLinearMap_mul, ih]

/-- A linear-map period is also a period in the automorphism group. -/
theorem pow_eq_one_of_linearMap (X : V ≃ₗ[ℝ] V) {k : ℕ}
    (h : X.toLinearMap ^ k = LinearMap.id) : X ^ k = 1 := by
  apply LinearEquiv.toLinearMap_injective
  rw [toLinearMap_pow, h]
  rfl

/-- A linear-map antiperiod is also an antiperiod in the automorphism group. -/
theorem pow_eq_neg_of_linearMap (X : V ≃ₗ[ℝ] V) {k : ℕ}
    (h : X.toLinearMap ^ k = -LinearMap.id) : X ^ k = LinearEquiv.neg ℝ := by
  apply LinearEquiv.toLinearMap_injective
  rw [toLinearMap_pow, h]
  rfl

end LinearEquiv

end HGM.SignedPowers

namespace HGM.RankOneSystem

open SignedPowers

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : RankOneSystem V)

/-- The signed shift is the product of the central involution and the shift. -/
theorem B_eq_neg_mul_X : S.B = (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) * S.X := by
  ext v
  rfl

/-- The commuting scalar and shift powers can be computed independently. -/
theorem B_pow_eq_neg_pow_mul_X_pow (k : ℕ) :
    S.B ^ k = (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ^ k * S.X ^ k := by
  rw [S.B_eq_neg_mul_X, (negEquiv_commute S.X).mul_pow]

/-- An even shift period gives a period of the signed shift. -/
theorem B_pow_eq_one_of_even_period {m : ℕ} (hm : Even m) (hX : S.X ^ m = 1) :
    S.B ^ m = 1 := by
  rw [S.B_pow_eq_neg_pow_mul_X_pow,
    pow_eq_one_of_even (LinearEquiv.neg ℝ) negEquiv_sq hm, hX, one_mul]

/-- An odd shift antiperiod gives a period of the signed shift. -/
theorem B_pow_eq_one_of_odd_antiperiod {n : ℕ} (hn : Odd n)
    (hX : S.X ^ n = LinearEquiv.neg ℝ) : S.B ^ n = 1 := by
  rw [S.B_pow_eq_neg_pow_mul_X_pow,
    pow_eq_self_of_odd (LinearEquiv.neg ℝ) negEquiv_sq hn, hX, ← pow_two,
    negEquiv_sq]

/-- An even shift antiperiod gives the same central antiperiod of the
signed shift. -/
theorem B_pow_eq_neg_of_even_antiperiod {n : ℕ} (hn : Even n)
    (hX : S.X ^ n = LinearEquiv.neg ℝ) : S.B ^ n = LinearEquiv.neg ℝ := by
  rw [S.B_pow_eq_neg_pow_mul_X_pow,
    pow_eq_one_of_even (LinearEquiv.neg ℝ) negEquiv_sq hn, hX, one_mul]

/-- The even-period calculation with the linear-map period supplied by
an odd finite-order cone system. -/
theorem B_pow_eq_one_of_even_linearPeriod {m : ℕ} (hm : Even m)
    (hX : S.X.toLinearMap ^ m = LinearMap.id) : S.B ^ m = 1 :=
  S.B_pow_eq_one_of_even_period hm (pow_eq_one_of_linearMap S.X hX)

/-- The odd-antiperiod calculation with the linear-map antiperiod supplied
by an even finite-order cone system. -/
theorem B_pow_eq_one_of_odd_linearAntiperiod {n : ℕ} (hn : Odd n)
    (hX : S.X.toLinearMap ^ n = -LinearMap.id) : S.B ^ n = 1 :=
  S.B_pow_eq_one_of_odd_antiperiod hn (pow_eq_neg_of_linearMap S.X hX)

/-- The even-antiperiod calculation with the linear-map antiperiod supplied
by an even finite-order cone system. -/
theorem B_pow_eq_neg_of_even_linearAntiperiod {n : ℕ} (hn : Even n)
    (hX : S.X.toLinearMap ^ n = -LinearMap.id) : S.B ^ n = LinearEquiv.neg ℝ :=
  S.B_pow_eq_neg_of_even_antiperiod hn (pow_eq_neg_of_linearMap S.X hX)

end HGM.RankOneSystem
