import HGM.Core.Signature.RealInertia
import HGM.Core.LinearAlgebra.Lorentz
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lorentz normal form from intrinsic real inertia

The real normal form theorem in mathlib normalizes a nondegenerate quadratic
form to coefficients ±1.  The intrinsic positive index then identifies its
single positive coordinate.  Splitting that coordinate gives an actual
linear equivalence with the Lorentz pairing.
-/

noncomputable section
set_option autoImplicit false

namespace HGM.Core.SignatureReal

open LinearMap Module
open LinearMap (BilinForm)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting one coordinate is a linear equivalence. -/
def splitCoordinate (i : ι) : (ι → ℝ) ≃ₗ[ℝ] (ℝ × ({j : ι // j ≠ i} → ℝ)) where
  __ := Equiv.funSplitAt i ℝ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinates with one distinguished time coordinate, and all other
coordinates reindexed as a Euclidean space. -/
def lorentzCoordinateEquiv (i : ι) {n : ℕ} (e : {j : ι // j ≠ i} ≃ Fin n) :
    (ι → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (splitCoordinate i).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr
      ((LinearEquiv.piCongrLeft' ℝ (fun _ : {j : ι // j ≠ i} => ℝ) e).trans
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv))

theorem pairing_lorentzCoordinateEquiv (i : ι) {n : ℕ}
    (e : {j : ι // j ≠ i} ≃ Fin n) (x y : ι → ℝ) :
    HGM.Lorentz.pairing (lorentzCoordinateEquiv i e x) (lorentzCoordinateEquiv i e y) =
      x i * y i - ∑ j : {j : ι // j ≠ i}, x j * y j := by
  change x i * y i - (∑ j : Fin n, y (e.symm j) * x (e.symm j)) = _
  congr 1
  simpa only [mul_comm] using
    (Equiv.sum_comp e.symm (fun j : {j : ι // j ≠ i} => x j * y j))

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A real symmetric nondegenerate bilinear form has an actual coordinate
expansion with all diagonal weights equal to ±1. -/
theorem exists_real_sign_coordinates (B : BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ (w : Fin (finrank ℝ V) → ℝ)
      (E : V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ)),
      (∀ i, w i = -1 ∨ w i = 1) ∧
      ∀ x, B x x = ∑ i, w i * (E x i) ^ 2 := by
  have hassoc : QuadraticMap.associated (R := ℝ) B.toQuadraticMap = B :=
    QuadraticMap.associated_left_inverse ℝ hB.eq
  obtain ⟨w, hw, ⟨E⟩⟩ :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared B.toQuadraticMap
      (by rw [hassoc]; exact hnd.1)
  refine ⟨w, E.toLinearEquiv, hw, ?_⟩
  intro x
  simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
    ← pow_two] using (E.map_app x).symm

omit [FiniteDimensional ℝ V] in
/-- Polarization turns actual diagonal quadratic coordinates into the
corresponding bilinear coordinates. -/
theorem bilinear_eq_of_real_diagonal {κ : Type*} [Fintype κ]
    (B : BilinForm ℝ V) (hB : B.IsSymm) (E : V ≃ₗ[ℝ] (κ → ℝ))
    (w : κ → ℝ) (hdiag : ∀ x, B x x = ∑ i, w i * (E x i) ^ 2)
    (x y : V) : B x y = ∑ i, w i * E x i * E y i := by
  rw [hB.polarization, hdiag, hdiag, hdiag,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add, Pi.add_apply]
  ring

/-- A symmetric nondegenerate real bilinear form with intrinsic positive
index one has an actual Lorentz normal-form witness. -/
theorem exists_lorentz_normal_form (B : BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hpos : HGM.realPositiveIndex B = 1) :
    ∃ F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ V - 1))),
      ∀ x y, B x y = HGM.Lorentz.pairing (F x) (F y) := by
  classical
  obtain ⟨w, E, hw, hdiag⟩ := exists_real_sign_coordinates B hB hnd
  have hcount : Fintype.card {i // 0 < w i} = 1 := by
    rw [← hpos]
    symm
    apply realPositiveIndex_eq_card B (Basis.ofEquivFun E) w
    simpa only [Basis.ofEquivFun_repr_apply] using hdiag
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcount
  have hwpos : w i₀.val = 1 := by
    rcases hw i₀.val with h | h
    · linarith [i₀.property]
    · exact h
  have hwneg (j : Fin (finrank ℝ V)) (hj : j ≠ i₀.val) : w j = -1 := by
    rcases hw j with h | h
    · exact h
    · have heq : (⟨j, by rw [h]; norm_num⟩ : {i // 0 < w i}) = i₀ := hi₀ _
      exact False.elim (hj (congrArg Subtype.val heq))
  have hcard : Fintype.card {j : Fin (finrank ℝ V) // j ≠ i₀.val} =
      finrank ℝ V - 1 := by
    simp
  let e : {j : Fin (finrank ℝ V) // j ≠ i₀.val} ≃ Fin (finrank ℝ V - 1) :=
    Fintype.equivFinOfCardEq hcard
  refine ⟨E.trans (lorentzCoordinateEquiv i₀.val e), ?_⟩
  intro x y
  change B x y = HGM.Lorentz.pairing
    (lorentzCoordinateEquiv i₀.val e (E x)) (lorentzCoordinateEquiv i₀.val e (E y))
  rw [pairing_lorentzCoordinateEquiv,
    bilinear_eq_of_real_diagonal B hB E w hdiag,
    Fintype.sum_eq_add_sum_subtype_ne _ i₀.val, hwpos, one_mul]
  have hrest :
      (∑ j : {j : Fin (finrank ℝ V) // j ≠ i₀.val}, w j * E x j * E y j) =
        -(∑ j : {j : Fin (finrank ℝ V) // j ≠ i₀.val}, E x j * E y j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hwneg j j.property]
    ring
  rw [hrest]
  ring

/-- Negative index one gives the negative of the Lorentz pairing. -/
theorem exists_negative_lorentz_normal_form (B : BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hneg : realNegativeIndex B = 1) :
    ∃ F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ V - 1))),
      ∀ x y, B x y = -HGM.Lorentz.pairing (F x) (F y) := by
  have hnd' : (-B).Nondegenerate := by
    constructor
    · intro x hx
      exact hnd.1 x (fun y => neg_eq_zero.mp (hx y))
    · intro y hy
      exact hnd.2 y (fun x => neg_eq_zero.mp (hy x))
  obtain ⟨F, hF⟩ := exists_lorentz_normal_form (-B) hB.neg hnd' hneg
  refine ⟨F, ?_⟩
  intro x y
  have h := hF x y
  change -B x y = _ at h
  linarith

/-- Signed intrinsic index one produces exactly the signed Lorentz normal
form used by `ModelLorentz.HasLorentzSignature`. -/
theorem exists_signed_lorentz_normal_form (B : BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hindex : HGM.realPositiveIndex (s • B) = 1) :
    ∃ F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ V - 1))),
      ∀ x y, B x y = s * HGM.Lorentz.pairing (F x) (F y) := by
  rcases hs with rfl | rfl
  · simp only [one_smul] at hindex
    obtain ⟨F, hF⟩ := exists_lorentz_normal_form B hB hnd hindex
    exact ⟨F, by simpa only [one_mul] using hF⟩
  · have hscale : (-1 : ℝ) • B = -B := by
      ext x y
      change (-1 : ℝ) * B x y = -(B x y)
      ring
    have hneg : realNegativeIndex B = 1 := by
      change HGM.realPositiveIndex (-B) = 1
      rw [← hscale]
      exact hindex
    obtain ⟨F, hF⟩ := exists_negative_lorentz_normal_form B hB hnd hneg
    exact ⟨F, by simpa only [neg_one_mul] using hF⟩

end HGM.Core.SignatureReal
