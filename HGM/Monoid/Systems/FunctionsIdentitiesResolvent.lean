import HGM.Monoid.Systems.FunctionsIdentitiesNormalization

/-! # The scalar rational resolvent of a reversible linear system

The determinant ratio is the actual scalar matrix resolvent.  Its matrix
description may use any finite basis, and the resulting scalar is independent
of that choice because it equals the basis-independent rational response.
-/

noncomputable section
open Polynomial

namespace HGM.Reversible

private theorem scalar_resolvent_normalizations {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (t : R) (M P : Matrix n n R)
    (u : Matrix n Unit R) (c l : Matrix Unit n R)
    (hRight : P * (1 + t • M) = 1) (hLeft : (1 + t • M) * P = 1)
    (hcu : c * u = 1) (hcM : c * M + l * M = c) :
    ((1 + t) * (c * P * u) () () =
        1 + t * (c * P * ((1 : Matrix n n R) - M) * u) () ()) ∧
      ((1 + t) * (c * P * u) () () =
        1 + t * (l * M * P * u) () ()) := by
  have hr : c * P * u + t • (c * P * M * u) = 1 := by
    calc
      _ = c * (P * (1 + t • M)) * u := by
        simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
          Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [hRight, Matrix.mul_one, hcu]
  have hl : c * P * u + t • (c * M * P * u) = 1 := by
    calc
      _ = c * ((1 + t • M) * P) * u := by
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
          Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [hLeft, Matrix.mul_one, hcu]
  have hr' := congrArg (fun z : Matrix Unit Unit R => z () ()) hr
  have hl' := congrArg (fun z : Matrix Unit Unit R => z () ()) hl
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at hr' hl'
  have hp : (c * P * ((1 : Matrix n n R) - M) * u) () () =
      (c * P * u) () () - (c * P * M * u) () () := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_apply]
  have hLM : l * M = c - c * M := by
    apply (eq_sub_iff_add_eq).mpr
    simpa only [add_comm] using hcM
  have hq : (l * M * P * u) () () =
      (c * P * u) () () - (c * M * P * u) () () := by
    rw [hLM, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_apply]
  constructor
  · rw [hp]
    calc
      _ = ((c * P * u) () () + t * (c * P * M * u) () ()) +
          t * ((c * P * u) () () - (c * P * M * u) () ()) := by ring
      _ = _ := by rw [hr']
  · rw [hq]
    calc
      _ = ((c * P * u) () () + t * (c * M * P * u) () ()) +
          t * ((c * P * u) () () - (c * M * P * u) () ()) := by ring
      _ = _ := by rw [hl']

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `I+tT`, with its scalar field left generic during construction. -/
def matrixPencil {R : Type*} [CommRing R] [Algebra ℝ R]
    (b : Module.Basis ι ℝ V) (T : V →ₗ[ℝ] V) (t : R) : Matrix ι ι R :=
  1 + t • (LinearMap.toMatrix b b T).map (algebraMap ℝ R)

/-- The matrix `I-tT`. -/
def negativeMatrixPencil {R : Type*} [CommRing R] [Algebra ℝ R]
    (b : Module.Basis ι ℝ V) (T : V →ₗ[ℝ] V) (t : R) : Matrix ι ι R :=
  1 - t • (LinearMap.toMatrix b b T).map (algebraMap ℝ R)

theorem matrixPencil_det {R : Type*} [CommRing R] [Algebra ℝ R]
    (b : Module.Basis ι ℝ V) (T : V →ₗ[ℝ] V) (t : R) :
    (matrixPencil b T t).det = aeval t (determinantPolynomial T) :=
  (aeval_determinantPolynomial b T t).symm

/-- The rational matrix `(I-tX)⁻¹`, with `B=-X`. -/
def resolventMatrix (b : Module.Basis ι ℝ V) (S : System V) :
    Matrix ι ι (RatFunc ℝ) :=
  (matrixPencil b S.B.toLinearMap (RatFunc.X : RatFunc ℝ))⁻¹

/-- Observation of the genuine rational matrix resolvent. -/
def scalarResolvent (b : Module.Basis ι ℝ V) (S : System V) : RatFunc ℝ :=
  ((Companion.basisRow b S.c).map RatFunc.C * resolventMatrix b S *
    (Companion.basisColumn b S.e).map RatFunc.C) () ()

omit [FiniteDimensional ℝ V] in
/-- The sign convention `B=-X` gives the usual resolvent matrix literally. -/
theorem resolventMatrix_eq_inverse_one_sub_X (b : Module.Basis ι ℝ V)
    (S : System V) : resolventMatrix b S =
      (negativeMatrixPencil b S.X.toLinearMap (RatFunc.X : RatFunc ℝ))⁻¹ := by
  have hb : S.B.toLinearMap = -S.X.toLinearMap := by
    ext v
    rfl
  have hm : (LinearMap.toMatrix b b S.B.toLinearMap).map (RatFunc.C (K := ℝ)) =
      -(LinearMap.toMatrix b b S.X.toLinearMap).map RatFunc.C := by
    rw [hb, map_neg]
    ext i j
    simp
  simp only [resolventMatrix, matrixPencil, negativeMatrixPencil,
    RatFunc.algebraMap_eq_C, hm, smul_neg, sub_eq_add_neg]

theorem resolventMatrix_spec (b : Module.Basis ι ℝ V) (S : System V) :
    matrixPencil b S.B.toLinearMap (RatFunc.X : RatFunc ℝ) * resolventMatrix b S = 1 := by
  apply Matrix.mul_nonsing_inv
  apply isUnit_iff_ne_zero.mpr
  rw [matrixPencil_det, RatFunc.aeval_X_left_eq_algebraMap]
  exact RatFunc.algebraMap_ne_zero (determinantPolynomial_ne_zero S.B.toLinearMap)

theorem resolventMatrix_spec_left (b : Module.Basis ι ℝ V) (S : System V) :
    resolventMatrix b S *
      matrixPencil b S.B.toLinearMap (RatFunc.X : RatFunc ℝ) = 1 := by
  apply Matrix.nonsing_inv_mul
  apply isUnit_iff_ne_zero.mpr
  rw [matrixPencil_det, RatFunc.aeval_X_left_eq_algebraMap]
  exact RatFunc.algebraMap_ne_zero (determinantPolynomial_ne_zero S.B.toLinearMap)

/-- The determinant quotient is `(1+t)c(I-tX)⁻¹e`, with the inverse computed
in the rational function field rather than supplied as a realization premise. -/
theorem function_eq_scalarResolvent (b : Module.Basis ι ℝ V) (S : System V) :
    function S = (1 + RatFunc.X) * scalarResolvent b S := by
  let MR := LinearMap.toMatrix b b S.B.toLinearMap
  let NR := LinearMap.toMatrix b b S.A.toLinearMap
  let uR := Companion.basisColumn b S.e
  let cR := Companion.basisRow b S.c
  let lR := Companion.basisRow b S.φ
  let M := MR.map (RatFunc.C (K := ℝ))
  let N := NR.map (RatFunc.C (K := ℝ))
  let u := uR.map (RatFunc.C (K := ℝ))
  let c := cR.map (RatFunc.C (K := ℝ))
  let l := lR.map (RatFunc.C (K := ℝ))
  have hnR : NR = MR + uR * lR * MR := by
    dsimp [NR, MR, uR, lR]
    rw [A_eq_B_add_rankOne, Companion.toMatrix_rank_one]
  have hcuR : cR * uR = 1 := by
    ext i j
    simpa using (Companion.basisRow_mul_basisColumn b S.c S.e).trans S.c_e
  have hcR : cR * NR = cR := by
    dsimp [cR, NR]
    rw [Companion.basisRow_mul_toMatrix]
    congr 1
    ext v
    exact S.c_A v
  have hn : N = M + u * l * M := by
    dsimp [N, M, u, l]
    rw [hnR, Matrix.map_add RatFunc.C (map_add _)]
    simp only [Matrix.map_mul]
  have hcu : c * u = 1 := by
    dsimp [c, u]
    rw [← Matrix.map_mul, hcuR]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hcN : c * N = c := by
    dsimp [c, N]
    rw [← Matrix.map_mul, hcR]
  have h := Companion.rank_one_determinant_resolvent
    (RatFunc.X : RatFunc ℝ) M N (resolventMatrix b S) u c l hn hcu hcN
      (resolventMatrix_spec b S)
  have hA := (aeval_determinantPolynomial b S.A.toLinearMap
    (RatFunc.X : RatFunc ℝ)).symm.trans (RatFunc.aeval_X_left_eq_algebraMap _)
  have hB := (aeval_determinantPolynomial b S.B.toLinearMap
    (RatFunc.X : RatFunc ℝ)).symm.trans (RatFunc.aeval_X_left_eq_algebraMap _)
  simp only [RatFunc.algebraMap_eq_C] at hA hB
  dsimp [N, NR, M, MR] at h
  rw [hA, hB] at h
  rw [function, div_eq_iff (RatFunc.algebraMap_ne_zero
    (determinantPolynomial_ne_zero S.B.toLinearMap))]
  simpa only [scalarResolvent, c, u, cR, uR, mul_assoc, mul_comm, mul_left_comm] using h

/-- The rational response is precisely the observed rational resolvent. -/
theorem rationalResponse_eq_scalarResolvent (b : Module.Basis ι ℝ V)
    (S : System V) : rationalResponse S = scalarResolvent b S := by
  have h : (1 + (RatFunc.X : RatFunc ℝ)) ≠ 0 := by
    intro hz
    have : (1 + Polynomial.X : ℝ[X]) = 0 := by
      apply RatFunc.algebraMap_injective ℝ
      simpa using hz
    have hc := congrArg (fun p : ℝ[X] => p.coeff 0) this
    simp at hc
  rw [rationalResponse, function_eq_scalarResolvent b, mul_div_cancel_left₀ _ h]

/-- Both normalized formulas in Proposition `prop:levelt-function`(b), as
identities of actual rational functions and rational matrix inverses. -/
theorem function_resolvent_normalizations (b : Module.Basis ι ℝ V) (S : System V) :
    (function S = 1 + RatFunc.X *
      ((Companion.basisRow b S.c).map RatFunc.C * resolventMatrix b S *
        ((1 : Matrix ι ι (RatFunc ℝ)) +
          (LinearMap.toMatrix b b S.X.toLinearMap).map RatFunc.C) *
          (Companion.basisColumn b S.e).map RatFunc.C) () ()) ∧
    (function S = 1 - RatFunc.X *
      ((Companion.basisRow b S.φ).map RatFunc.C *
        (LinearMap.toMatrix b b S.X.toLinearMap).map RatFunc.C *
          resolventMatrix b S * (Companion.basisColumn b S.e).map RatFunc.C) () ()) := by
  let MR := LinearMap.toMatrix b b S.B.toLinearMap
  let cR := Companion.basisRow b S.c
  let lR := Companion.basisRow b S.φ
  let uR := Companion.basisColumn b S.e
  let M := MR.map (RatFunc.C (K := ℝ))
  let c := cR.map (RatFunc.C (K := ℝ))
  let l := lR.map (RatFunc.C (K := ℝ))
  let u := uR.map (RatFunc.C (K := ℝ))
  have hcuR : cR * uR = 1 := by
    ext i j
    simpa using (Companion.basisRow_mul_basisColumn b S.c S.e).trans S.c_e
  have hcu : c * u = 1 := by
    dsimp [c, u]
    rw [← Matrix.map_mul, hcuR]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hf : S.c.comp S.B.toLinearMap + S.φ.comp S.B.toLinearMap = S.c := by
    ext v
    change S.c (-S.X v) + S.φ (-S.X v) = S.c v
    rw [map_neg, map_neg, RankOneSystem.φ_apply, S.h_X]
    ring
  have hcMR : cR * MR + lR * MR = cR := by
    dsimp [cR, lR, MR]
    rw [Companion.basisRow_mul_toMatrix, Companion.basisRow_mul_toMatrix]
    ext i j
    exact congrArg (fun f : Module.Dual ℝ V => f (b j)) hf
  have hcM : c * M + l * M = c := by
    dsimp [c, M, l]
    rw [← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add RatFunc.C (map_add _), hcMR]
  have hX : (LinearMap.toMatrix b b S.X.toLinearMap).map (RatFunc.C (K := ℝ)) = -M := by
    have hx : S.X.toLinearMap = -S.B.toLinearMap := by
      ext v
      simp
    dsimp [M, MR]
    rw [hx, map_neg]
    ext i j
    simp
  have h := scalar_resolvent_normalizations (RatFunc.X : RatFunc ℝ) M
    (resolventMatrix b S) u c l (resolventMatrix_spec_left b S)
      (resolventMatrix_spec b S) hcu hcM
  constructor
  · rw [function_eq_scalarResolvent b S]
    change (1 + RatFunc.X) * (c * resolventMatrix b S * u) () () = _
    rw [h.1]
    simp only [hX, sub_eq_add_neg, c, u, cR, uR]
  · rw [function_eq_scalarResolvent b S]
    change (1 + RatFunc.X) * (c * resolventMatrix b S * u) () () = _
    rw [h.2]
    simp only [hX, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, mul_neg,
      sub_neg_eq_add, l, u, lR, uR]

theorem function_eq_one_add_resolvent (b : Module.Basis ι ℝ V) (S : System V) :
    function S = 1 + RatFunc.X *
      ((Companion.basisRow b S.c).map RatFunc.C * resolventMatrix b S *
        ((1 : Matrix ι ι (RatFunc ℝ)) +
          (LinearMap.toMatrix b b S.X.toLinearMap).map RatFunc.C) *
          (Companion.basisColumn b S.e).map RatFunc.C) () () :=
  (function_resolvent_normalizations b S).1

theorem function_eq_one_sub_phi_resolvent (b : Module.Basis ι ℝ V) (S : System V) :
    function S = 1 - RatFunc.X *
      ((Companion.basisRow b S.φ).map RatFunc.C *
        (LinearMap.toMatrix b b S.X.toLinearMap).map RatFunc.C *
          resolventMatrix b S * (Companion.basisColumn b S.e).map RatFunc.C) () () :=
  (function_resolvent_normalizations b S).2

end HGM.Reversible
