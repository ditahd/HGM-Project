import HGM.Lorentzian.RationalCore.Rigidity
import HGM.Core.Companion.LeveltBasisConjugacy
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The normalized positive form on the rational companions

The integral Toeplitz form for the interlacing pair is preserved by the
`Q`-companion and its product with reflection in the first coordinate
vector. Levelt conjugacy transports this form to the two standard companions.
Both orders admit the same construction.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Matrix McKeeSmyth Core.RootLatticeADE

variable {P Q : ℤ[X]} (D : InterlacingData P Q)

private abbrev W := Fin D.m → ℚ

private def gram : LinearMap.BilinForm ℚ (W D) :=
  (D.gramMatrix.map (Int.castRingHom ℚ)).toBilin'

private lemma gram_symm : (gram D).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simp only [gram, Matrix.toBilin'_apply', Matrix.dotProduct_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    ← Matrix.transpose_map, D.gramMatrix_transpose]

private lemma gram_pos (x : W D) (hx : x ≠ 0) : 0 < gram D x x := by
  let y : Fin D.m → ℝ := fun i => x i
  have hy : y ≠ 0 := by
    intro h
    apply hx
    funext i
    have hi : (x i : ℝ) = 0 := congrFun h i
    exact_mod_cast hi
  have hc : (gram D x x : ℝ) = BR D.gramMatrix y y := by
    simp [gram, Matrix.toBilin'_apply', BR, Matrix.mulVec, dotProduct, y]
  exact Rat.cast_pos.mp (hc.symm ▸ D.gramMatrix_posDef y hy)

private def shift : Module.End ℚ (W D) :=
  (D.companionB.map (Int.castRingHom ℚ)).toLin'

private lemma shift_inv (x y : W D) : gram D (shift D x) (shift D y) = gram D x y := by
  have hZ : D.companionBᵀ * D.gramMatrix * D.companionB = D.gramMatrix := by
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp]
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.BilinForm.comp_apply, Matrix.toBilin'_apply', Matrix.toLin'_apply,
      BZ] using D.companionB_isometry u v
  rw [← LinearMap.BilinForm.comp_apply, gram, shift, Matrix.toBilin'_comp,
    ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hZ]

private def e₀ : W D := Pi.single ⟨0, D.hm⟩ 1

private lemma e₀_norm : gram D (e₀ D) (e₀ D) = 2 := by
  simp [gram, e₀, Matrix.toBilin'_single, D.gramMatrix_diag]

private def refl : Module.End ℚ (W D) :=
  (D.reflE0.map (Int.castRingHom ℚ)).toLin'

private lemma refl_apply (x : W D) : refl D x = x - gram D (e₀ D) x • e₀ D := by
  rw [gram, e₀, Matrix.toBilin'_apply', single_one_dotProduct]
  ext i
  simp only [refl, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    InterlacingData.reflE0, map_sub, apply_ite, map_one, map_zero, sub_mul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    ite_mul, one_mul, zero_mul]
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, D.hm⟩ := Fin.ext hi
    simp [hi']
  · have hi' : i ≠ ⟨0, D.hm⟩ := fun h => hi (congrArg Fin.val h)
    simp [hi, hi']

private lemma refl_inv (x y : W D) : gram D (refl D x) (refl D y) = gram D x y := by
  simp only [refl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, e₀_norm, (gram_symm D).eq x (e₀ D)]
  ring

private lemma shift_charpoly : (shift D).charpoly = Q.map (Int.castRingHom ℚ) := by
  rw [shift, Matrix.charpoly_toLin', Matrix.charpoly_map, D.companionB_charpoly]

private lemma shift_refl_charpoly :
    ((shift D).comp (refl D)).charpoly = P.map (Int.castRingHom ℚ) := by
  rw [shift, refl, ← Matrix.toLin'_mul, ← Matrix.map_mul, Matrix.charpoly_toLin',
    Matrix.charpoly_map, D.companionB_mul_reflE0_charpoly]

private lemma exists_intertwiner :
    ∃ σ : W D ≃ₗ[ℚ] E D,
      (∀ x, σ (shift D x) = S D false (σ x)) ∧
      (∀ x, σ (shift D (refl D x)) = S D true (σ x)) := by
  have hd : Module.finrank ℚ (W D) = D.m - 1 + 1 := by
    rw [Nat.sub_add_cancel D.hm]
    simp [W]
  have hdiff (x : W D) :
      shift D x - (shift D).comp (refl D) x = gram D (e₀ D) x • shift D (e₀ D) := by
    rw [LinearMap.comp_apply, refl_apply, map_sub, map_smul, sub_sub_cancel]
  have hcop : IsCoprime (shift D).charpoly ((shift D).comp (refl D)).charpoly := by
    rw [shift_charpoly, shift_refl_charpoly]
    simpa [S_charpoly, poly] using S_coprime D false
  obtain ⟨σ, hQ, hP⟩ := LeveltTheorem.exists_simultaneous_companion_intertwining
    (shift D) ((shift D).comp (refl D)) (shift D (e₀ D)) (gram D (e₀ D)) hdiff hcop hd
  rw [shift_charpoly] at hQ
  rw [shift_refl_charpoly] at hP
  exact ⟨σ, hQ, hP⟩

/-- Transport the integral Toeplitz model to the literal companions. Existence
of the normalized inner product only needs a nonzero vector. -/
theorem exists_normalized (b : Bool) (a : E D) (ha : a ≠ 0) :
    ∃ G, Normalized (S D b) (S D (!b)) a G := by
  obtain ⟨σ, hQ, hP⟩ := exists_intertwiner D
  let F := (gram D).comp σ.symm.toLinearMap σ.symm.toLinearMap
  have hpos (x : E D) (hx : x ≠ 0) : 0 < F x x :=
    gram_pos D (σ.symm x) (by simpa using hx)
  have hsymm (x y : E D) : F x y = F y x :=
    (gram_symm D).eq (σ.symm x) (σ.symm y)
  have hinv (c : Bool) (x y : E D) : F (S D c x) (S D c y) = F x y := by
    obtain ⟨u, rfl⟩ := σ.surjective x
    obtain ⟨v, rfl⟩ := σ.surjective y
    have hσ (w z : W D) : F (σ w) (σ z) = gram D w z := by
      change gram D (σ.symm (σ w)) (σ.symm (σ z)) = _
      rw [σ.symm_apply_apply, σ.symm_apply_apply]
    cases c
    · rw [← hQ, ← hQ, hσ, hσ, shift_inv]
    · rw [← hP, ← hP, hσ, hσ, shift_inv, refl_inv]
  refine ⟨(2 / F a a) • F, ⟨fun x y => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.smul_apply, hsymm x y]
  · intro x hx
    exact mul_pos (div_pos (by norm_num) (hpos a ha)) (hpos x hx)
  · intro x y
    simp only [LinearMap.smul_apply, hinv]
  · intro x y
    simp only [LinearMap.smul_apply, hinv]
  · exact div_mul_cancel₀ 2 (hpos a ha).ne'

/-- Proposition 8.1. In either order, every nonzero rational vector on
the exceptional line determines a unique normalized common inner product.
The associated reflection formula is `core_reflection`. -/
theorem core_form (b : Bool) (a : E D) (ha : a ≠ 0)
    (he : ∃ x, x - S D (!b) ((S D b).symm x) = a) :
    ∃! G, Normalized (S D b) (S D (!b)) a G := by
  obtain ⟨G, hG⟩ := exists_normalized D b a ha
  exact ⟨G, hG, fun _ hH =>
    hH.unique hG he (core_difference D b a ha he) (S_coprime D b)⟩

end HGM.Lorentzian.RationalCore
