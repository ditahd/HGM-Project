import HGM.Core.Lattices.RootLatticeADE
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! # Integral isometries with exceptional root lattices -/

namespace HGM.Lorentzian

open HGM.Core.RootLatticeADE

/-- Cartan matrix of E₆, E₇ or E₈ in Bourbaki order (indices start at zero).
The chain is 0, 2, 3, …, m − 1, with vertex 1 attached at 3. -/
def eCartan (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  if i = j then 2 else if b = a + (if a < 2 then 2 else 1) then -1 else 0

/-- An isometry onto the entire free integral module in simple-root coordinates. -/
def IsECartan (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ f : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ), ∀ x y, BZ (eCartan m) (f x) (f y) = BZ G x y

private def asMatrix (m : ℕ) (A : List (List ℤ)) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (A.getD i.val []).getD j.val 0

private def rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (A i)

private theorem rows_inj {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ}
    (h : rows A = rows B) : A = B :=
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

private def product {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (List.ofFn fun k => A i k * B k j).sum

private theorem product_eq_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    product A B = A * B := by
  ext i j
  exact Fin.sum_ofFn _

/-- Check BF = I and FᵀC = GB with C the exceptional Cartan matrix.
The second identity avoids computing a triple product. -/
def checkECartan (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (F B : List (List ℤ)) : Bool :=
  let f := asMatrix m F
  let b := asMatrix m B
  (rows (product b f) == rows (1 : Matrix (Fin m) (Fin m) ℤ)) &&
    (rows (product f.transpose (eCartan m)) == rows (product G b))

/-- A successful check supplies an inverse over ℤ and preserves all pairings. -/
theorem isECartan_of_check (m : ℕ) (G : Matrix (Fin m) (Fin m) ℤ) (F B : List (List ℤ))
    (h : checkECartan m G F B = true) : IsECartan m G := by
  let f := asMatrix m F
  let b := asMatrix m B
  simp only [checkECartan, Bool.and_eq_true, beq_iff_eq, product_eq_mul] at h
  have hbf : b * f = 1 := rows_inj h.1
  have hfb : f * b = 1 := mul_eq_one_comm.mp hbf
  have hgram : f.transpose * eCartan m = G * b := rows_inj h.2
  let e : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := LinearEquiv.ofLinear f.mulVecLin b.mulVecLin
    (LinearMap.ext fun v => by
      change f.mulVec (b.mulVec v) = v
      rw [Matrix.mulVec_mulVec, hfb, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      change b.mulVec (f.mulVec v) = v
      rw [Matrix.mulVec_mulVec, hbf, Matrix.one_mulVec])
  refine ⟨e, fun x y => ?_⟩
  change dotProduct (f.mulVec x) ((eCartan m).mulVec (f.mulVec y)) = dotProduct x (G.mulVec y)
  rw [← Matrix.vecMul_transpose f x, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hgram, Matrix.mulVec_mulVec, mul_assoc, hbf, mul_one]

end HGM.Lorentzian
