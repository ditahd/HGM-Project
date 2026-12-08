import HGM.Lorentzian.Classification.McKeeSmythLattice
import HGM.Core.Companion.LeveltCompanion

/-! Literal rational companion operators of an oriented interlacing pair. -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial LeveltTheorem McKeeSmyth

/-- A common positive-definite inner product with the exceptional vector of square two. -/
structure Normalized {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A B : V ≃ₗ[ℚ] V) (a : V) (G : LinearMap.BilinForm ℚ V) : Prop where
  symm : G.IsSymm
  pos : ∀ x ≠ 0, 0 < G x x
  inv₀ : ∀ x y, G (A x) (A y) = G x y
  inv₁ : ∀ x y, G (B x) (B y) = G x y
  norm : G a a = 2

variable {P Q : ℤ[X]} (D : InterlacingData P Q)

/-- The standard companion coordinates. The degree `D.m` is positive. -/
abbrev E := Coordinates ℚ (D.m - 1)

/-- The first companion uses `P` for `true` and `Q` for `false`. -/
def poly (_D : InterlacingData P Q) (b : Bool) : ℤ[X] := if b then P else Q

def coeffs (b : Bool) : E D :=
  coefficients ((poly D b).map (Int.castRingHom ℚ)) (D.m - 1)

lemma coeffs_zero (b : Bool) : coeffs D b 0 = if b then 1 else -1 := by
  cases b <;> simp [coeffs, coefficients, poly, D.P_coeff_zero, D.Q_coeff_zero]

/-- Invertible Levelt companion on the common coordinate space. -/
def S (b : Bool) : E D ≃ₗ[ℚ] E D :=
  companionEquiv (coeffs D b) (by rw [coeffs_zero]; split <;> norm_num)

/-- The signed rotation generating the core orbit. -/
def R (b : Bool) : E D ≃ₗ[ℚ] E D := (S D b).trans (LinearEquiv.neg ℚ)

@[simp] lemma R_apply (b : Bool) (x : E D) : R D b x = -S D b x := rfl

lemma R_toLinearMap (b : Bool) : (R D b).toLinearMap = -(S D b).toLinearMap := rfl


lemma S_charpoly (b : Bool) :
    (S D b).toLinearMap.charpoly = (poly D b).map (Int.castRingHom ℚ) := by
  have hm : (poly D b).Monic := by cases b <;> [exact D.hQm; exact D.hPm]
  have hd : (poly D b).natDegree = D.m := by cases b <;> [exact D.hQd; exact D.hPd]
  apply companion_charpoly _ (hm.map _)
  rw [hm.natDegree_map, hd, Nat.sub_add_cancel D.hm]

/-- A distinguished generator of the exceptional line. -/
def seed (b : Bool) : E D := coeffs D (!b) - coeffs D b

lemma seed_ne_zero (b : Bool) : seed D b ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  cases b <;> norm_num [seed, coeffs_zero] at h₀

lemma S_sub (b : Bool) (v : E D) :
    S D b v - S D (!b) v = v (Fin.last (D.m - 1)) • seed D b :=
  companion_sub_apply _ _ _

lemma seed_exceptional (b : Bool) :
    ∃ x, x - S D (!b) ((S D b).symm x) = seed D b := by
  use S D b (epsilon (Fin.last (D.m - 1)))
  rw [LinearEquiv.symm_apply_apply, S_sub]
  simp

end HGM.Lorentzian.RationalCore
