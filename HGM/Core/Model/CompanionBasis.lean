import HGM.Core.Companion.Certificate
import HGM.Core.Model.Arithmetic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.Subfield.Basic

/-! # A simultaneous companion basis for the canonical model

The basis is the image of the ordinary coordinate basis under the proved
observation isomorphism of the explicit companion system. This constructs the
basis in `prop:pair(c)` directly.
-/

noncomputable section
open Polynomial Finset

namespace HGM.CompanionCoordinates

/-- The actual simultaneous companion basis of the recurrence space. -/
def modelBasis (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    Module.Basis (Fin (n+1)) ℝ T.ModelSpace :=
  (Pi.basisFun ℝ (Fin (n+1))).map (sigma T hd)

/-- In this basis the first canonical generator has the standard companion matrix of `f`. -/
theorem modelBasis_A (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    LinearMap.toMatrix (modelBasis T hd) (modelBasis T hd) T.system.A.toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n+1))) (Pi.basisFun ℝ (Fin (n+1)))
        (companion (coefficients T.f n)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change ((Pi.basisFun ℝ (Fin (n+1))).repr
      ((sigma T hd).symm (T.system.A (sigma T hd ((Pi.basisFun ℝ (Fin (n+1))) j))))) i = _
  rw [← sigma_A, LinearEquiv.symm_apply_apply]
  rw [← system_A T hd]
  rfl

/-- The same basis simultaneously puts the second generator in companion form. -/
theorem modelBasis_B (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    LinearMap.toMatrix (modelBasis T hd) (modelBasis T hd) T.system.B.toLinearMap =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n+1))) (Pi.basisFun ℝ (Fin (n+1)))
        (companion (coefficients T.g n)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change ((Pi.basisFun ℝ (Fin (n+1))).repr
      ((sigma T hd).symm (T.system.B (sigma T hd ((Pi.basisFun ℝ (Fin (n+1))) j))))) i = _
  rw [← sigma_B, LinearEquiv.symm_apply_apply]
  rw [← system_B T hd]
  rfl

/-- The companion map preserves coordinates in any coefficient subfield. -/
lemma companion_valuesIn {n : ℕ} (K : Subfield ℝ) (a v : Coordinates n)
    (ha : ∀ i, a i ∈ K) (hv : ∀ i, v i ∈ K) : ∀ i, companion a v i ∈ K := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact K.mul_mem (K.neg_mem (ha 0)) (hv (Fin.last n))
  · exact K.sub_mem (hv j.castSucc) (K.mul_mem (ha j.succ) (hv (Fin.last n)))

lemma systemX_valuesIn (T : Triple) {n : ℕ} (hd : T.d = n + 1) (K : Subfield ℝ)
    (hg : ∀ i : Fin (n+1), T.g.coeff i ∈ K) {v : Coordinates n}
    (hv : ∀ i, v i ∈ K) : ∀ i, (system T hd).X v i ∈ K := by
  intro i
  rw [system_X_apply]
  exact K.neg_mem (companion_valuesIn K (coefficients T.g n) v hg hv i)

lemma systemX_pow_valuesIn (T : Triple) {n : ℕ} (hd : T.d = n + 1) (K : Subfield ℝ)
    (hg : ∀ i : Fin (n+1), T.g.coeff i ∈ K) {v : Coordinates n}
    (hv : ∀ i, v i ∈ K) (k : ℕ) : ∀ i, ((system T hd).X ^ k) v i ∈ K := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    exact systemX_valuesIn T hd K hg ih

/-- The explicit observation dictionary has its values in the coefficient
subfield whenever its coordinate vector does. -/
theorem sigma_valuesIn (T : Triple) {n : ℕ} (hd : T.d = n + 1) (K : Subfield ℝ)
    (hg : ∀ i : Fin (n+1), T.g.coeff i ∈ K) (hg1 : T.g.eval 1 ∈ K)
    {v : Coordinates n} (hv : ∀ i, v i ∈ K) (k : ℕ) : sigma T hd v k ∈ K := by
  rw [sigma_apply, zpow_natCast]
  rw [system_c]
  change -((T.g.eval 1)⁻¹ * total (((system T hd).X ^ k) v)) ∈ K
  apply K.neg_mem
  apply K.mul_mem (K.inv_mem hg1)
  rw [total_apply]
  apply K.sum_mem
  intro i _
  exact systemX_pow_valuesIn T hd K hg hv k i

/-- For rational defects, every vector of the simultaneous companion basis
is an actual rational-valued bilateral sequence. -/
theorem modelBasis_rational (T : Triple) {n : ℕ} (hd : T.d = n + 1)
    (Q : ℚ[X]) (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (j : Fin (n+1)) :
    T.RationalSequence (modelBasis T hd j) := by
  let K : Subfield ℝ := (Rat.castHom ℝ).fieldRange
  let G : ℚ[X] := (X + 1) ^ T.kappa2 * Q
  have hG : G.map (Rat.castHom ℝ) = T.g := by
    simp [G, Triple.g, hQ]
  have hg (i : Fin (n+1)) : T.g.coeff i ∈ K := by
    refine ⟨G.coeff i, ?_⟩
    have h := congrArg (fun P : ℝ[X] => P.coeff i) hG
    change (G.map (Rat.castHom ℝ)).coeff i = T.g.coeff i at h
    simpa only [Polynomial.coeff_map] using h
  have hg1 : T.g.eval 1 ∈ K := by
    refine ⟨G.eval 1, ?_⟩
    have h := congrArg (fun P : ℝ[X] => P.eval 1) hG
    change (G.map (Rat.castHom ℝ)).eval 1 = T.g.eval 1 at h
    simpa only [Polynomial.eval_map, Polynomial.eval₂_at_one] using h
  apply (T.rational_iff_initial Q hQ _).mpr
  intro i
  change sigma T hd ((Pi.basisFun ℝ (Fin (n+1))) j) i ∈ K
  apply sigma_valuesIn T hd K hg hg1
  intro k
  simp only [Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> first | exact K.one_mem | exact K.zero_mem

/-- A simultaneous companion basis with its dimension index chosen from the
triple itself, without any auxiliary dimension-identification premise. -/
def canonicalModelBasis (T : Triple) : Module.Basis (Fin (T.d-1+1)) ℝ T.ModelSpace :=
  modelBasis T (n := T.d-1) (by have h := T.dimension_pos; omega)

/-- The real existence assertion of `prop:pair(c)`. -/
theorem simultaneous_companion_basis (T : Triple) :
    ∃ b : Module.Basis (Fin (T.d-1+1)) ℝ T.ModelSpace,
      LinearMap.toMatrix b b T.system.A.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d-1+1))) (Pi.basisFun ℝ (Fin (T.d-1+1)))
          (companion (coefficients T.f (T.d-1))) ∧
      LinearMap.toMatrix b b T.system.B.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d-1+1))) (Pi.basisFun ℝ (Fin (T.d-1+1)))
          (companion (coefficients T.g (T.d-1))) := by
  exact ⟨canonicalModelBasis T, modelBasis_A T (by have h := T.dimension_pos; omega), modelBasis_B T (by have h := T.dimension_pos; omega)⟩

/-- The rational-basis assertion of `prop:pair(c)`. -/
theorem rational_simultaneous_companion_basis (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    ∃ b : Module.Basis (Fin (T.d-1+1)) ℝ T.ModelSpace,
      (∀ i, T.RationalSequence (b i)) ∧
      LinearMap.toMatrix b b T.system.A.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d-1+1))) (Pi.basisFun ℝ (Fin (T.d-1+1)))
          (companion (coefficients T.f (T.d-1))) ∧
      LinearMap.toMatrix b b T.system.B.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d-1+1))) (Pi.basisFun ℝ (Fin (T.d-1+1)))
          (companion (coefficients T.g (T.d-1))) := by
  refine ⟨canonicalModelBasis T, ?_, modelBasis_A T (by have h := T.dimension_pos; omega), modelBasis_B T (by have h := T.dimension_pos; omega)⟩
  intro i
  exact modelBasis_rational T (by have h := T.dimension_pos; omega) Q hQ i

end HGM.CompanionCoordinates
