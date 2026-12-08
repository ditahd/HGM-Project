import HGM.Core.Signature.ComplexExistence
import HGM.Core.Signature.ComplexSimple
import HGM.Core.Signature.ComplexLimit

/-! # The simple-spectrum BH formula in matrix coordinates -/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignatureMatrix

open Matrix Polynomial Module
open HGM.SignatureMatrixInertia HGM.SignaturePhases
open HGM.Core.ComplexSignatureInvariant
open HGM.Core.ComplexSignatureExistence
open HGM.Core.ComplexSignatureCompanion
open HGM.Core.ComplexSignaturePerturb

/-- The sign sum with the manuscript's one-based first index. -/
def signSum {d : ℕ} (α β : Fin d → ℝ) : ℝ :=
  ∑ j, (HGM.Blocks.rootSign (j.val + 1) (HGM.Blocks.countBelow β (α j)) : ℝ)

def absInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) : ℝ :=
  |(HGM.SignatureInertia.positiveIndex (matrixForm H) : ℝ) -
    HGM.SignatureInertia.negativeIndex (matrixForm H)|

/-- Every nonzero invariant Hermitian matrix has the BH signature when the
first spectrum is simple.  The second spectrum may have repeated roots. -/
theorem absInertia_eq_of_simple {d : ℕ} [Nonempty (Fin d)]
    (A B H : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hstrict : StrictMono α) (hdisjoint : ∀ i k, β k ≠ α i)
    (hpolyA : A.charpoly = rootPolynomial α)
    (hpolyB : B.charpoly = rootPolynomial β)
    (hrank : finrank ℂ (B.toLin' - A.toLin').range = 1)
    (hHne : H ≠ 0) (hHherm : H.IsHermitian)
    (hHA : Aᴴ * H * A = H) (hHB : Bᴴ * H * B = H) :
    absInertia H = |signSum α β| := by
  classical
  have hA := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots A
    (fun i => rootExp (α i)) hpolyA (fun i => star_rootExp_mul_self _)
  have hB := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots B
    (fun i => rootExp (β i)) hpolyB (fun i => star_rootExp_mul_self _)
  have hcop : IsCoprime A.charpoly B.charpoly := by
    rw [hpolyA, hpolyB]
    exact rootPolynomial_isCoprime α β hα hβ hdisjoint
  have hirr := irreducible_unitEquiv_pair A B hA hB hrank hcop
  have hFne : matrixForm H ≠ 0 := by
    intro hz
    apply hHne
    have hh := congrArg
      (LinearMap.toMatrix₂ (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))) hz
    simpa only [toMatrix_matrixForm, map_zero] using hh
  have hFA := form_invariant_of_matrix A H hA hHA
  have hFB := form_invariant_of_matrix B H hB hHB
  have hnd := separatingLeft_of_irreducible _ _ hirr (matrixForm H) hFne hFA hFB
  obtain ⟨u, ℓ, hu, hℓ, hBA⟩ := HGM.LeveltTheorem.exists_rankOne_factorization
    (B.toLin' - A.toLin') hrank
  have hnℓ : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ
  have hAB (x : Fin d → ℂ) :
      unitEquiv A hA x - B.toLin' x = (-ℓ) x • u := by
    change A.toLin' x - B.toLin' x = _
    calc
      A.toLin' x - B.toLin' x = -(B.toLin' x - A.toLin' x) := by abel
      _ = -(ℓ x • u) := by rw [← hBA x]; rfl
      _ = (-ℓ) x • u := by simp
  exact HGM.Core.ComplexSignatureSimple.abs_inertia_difference_of_simple_pair
    (by simp) (matrixForm H) (matrixForm_isSymm H hHherm) hnd
    (unitEquiv A hA) B.toLin' hFA hFB α β hα hβ hstrict hdisjoint
    (by simpa only [unitEquiv_toLinearMap, Matrix.charpoly_toLin'] using hpolyA)
    (by simpa only [Matrix.charpoly_toLin'] using hpolyB)
    (by simpa only [unitEquiv_toLinearMap, Matrix.charpoly_toLin'] using hcop)
    u hu (-ℓ) hnℓ hAB

/-- Matrix coordinates for algebraic Levelt rigidity. -/
theorem exists_matrix_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℂ)
    (hrank : finrank ℂ (B.toLin' - A.toLin').range = 1)
    (hrank' : finrank ℂ (D.toLin' - C.toLin').range = 1)
    (hcop : IsCoprime A.charpoly B.charpoly)
    (hA : A.charpoly = C.charpoly) (hB : B.charpoly = D.charpoly) :
    ∃ P : Matrix ι ι ℂ, IsUnit P ∧ P * A = C * P ∧ P * B = D * P := by
  obtain ⟨E, hEA, hEB⟩ := HGM.LeveltTheorem.same_charpolys_simultaneous_conjugacy
    A.toLin' B.toLin' C.toLin' D.toLin' hrank hrank'
    (by simpa only [Matrix.charpoly_toLin'] using hcop)
    (by simpa only [Matrix.charpoly_toLin'] using hA)
    (by simpa only [Matrix.charpoly_toLin'] using hB)
  let P : Matrix ι ι ℂ := E.toLinearMap.toMatrix'
  have hP : IsUnit P := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simpa only [P, LinearMap.toMatrix_eq_toMatrix'] using
      E.isUnit_det (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)
  refine ⟨P, hP, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    simp only [P, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact hEA x
  · apply Matrix.toLin'.injective
    simp only [P, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact hEB x

/-- Congruence carries an invariant form along a matrix intertwiner. -/
theorem congruence_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C P K : Matrix ι ι ℂ)
    (hPA : P * A = C * P) (hK : Cᴴ * K * C = K) :
    Aᴴ * (Pᴴ * K * P) * A = Pᴴ * K * P := by
  calc
    Aᴴ * (Pᴴ * K * P) * A = (P * A)ᴴ * K * (P * A) := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    _ = (C * P)ᴴ * K * (C * P) := by rw [hPA]
    _ = Pᴴ * (Cᴴ * K * C) * P := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    _ = Pᴴ * K * P := by rw [hK]

end HGM.Core.ComplexSignatureMatrix
