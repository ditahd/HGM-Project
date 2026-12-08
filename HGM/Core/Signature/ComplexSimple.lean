import HGM.Core.Signature.Basic
import HGM.Core.Signature.RootPhases
import Mathlib.Tactic

/-!
# Signature of a general complex rank-one pair with simple first spectrum

The rank-one change of generator may be a unitary pseudo-reflection,
including a unipotent one.  No real structure or involutive-reflection
normalization is imposed.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignatureSimple

open LinearMap Finset Module
open HGM.Signature HGM.SignaturePhases

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The rank-one change of generator associated to a vector and covector. -/
def rankOneChange (u : V) (φ : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V :=
  LinearMap.id - φ.smulRight u

@[simp] theorem rankOneChange_apply (u x : V) (φ : V →ₗ[ℂ] ℂ) :
    rankOneChange u φ x = x - φ x • u := rfl

/-- Invariance under a rank-one change forces its fixed hyperplane to be
orthogonal to the direction of its image.  This also covers unipotent changes. -/
theorem pairing_zero_on_fixed_hyperplane (F : ComplexForm V) (u : V)
    (φ : V →ₗ[ℂ] ℂ) (hφ : φ ≠ 0)
    (hF : ∀ x y, F (rankOneChange u φ x) (rankOneChange u φ y) = F x y)
    (y : V) (hy : φ y = 0) : F u y = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    ext x
    exact h x
  have h := hF x y
  simp only [rankOneChange_apply, hy, zero_smul, sub_zero, map_sub,
    map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, starRingEnd_apply,
    smul_eq_mul] at h
  have hz : star (φ x) * F u y = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left (star_ne_zero.mpr hx)

/-- The invariant form's pairing with the rank-one direction is a scalar
multiple of the defining covector. -/
theorem pairing_eq_scalar_covector (F : ComplexForm V) (u : V)
    (hu : u ≠ 0) (hnd : F.SeparatingLeft) (φ : V →ₗ[ℂ] ℂ) (hφ : φ ≠ 0)
    (hF : ∀ x y, F (rankOneChange u φ x) (rankOneChange u φ y) = F x y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, F u y = c * φ y := by
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hφ
    ext x
    exact h x
  have hp (y : V) : F u y = (F u x / φ x) * φ y := by
    have hz := pairing_zero_on_fixed_hyperplane F u φ hφ hF
      (y - (φ y / φ x) • x) (by simp [map_sub, map_smul, hx])
    simp only [map_sub, map_smul, smul_eq_mul] at hz
    apply (sub_eq_zero.mp hz).trans
    ring
  refine ⟨F u x / φ x, ?_, hp⟩
  intro hc
  apply hu
  apply hnd
  intro y
  rw [hp y, hc, zero_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates of a general rank-one perturbation in a normalized
eigenbasis; the covector need not be a real-valued form pairing. -/
theorem toMatrix_rankOneChange_comp (A : V →ₗ[ℂ] V) (e : Basis ι ℂ V)
    (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (u : V) (hu : ∑ i, e i = u) (φ : V →ₗ[ℂ] ℂ) :
    LinearMap.toMatrix e e ((rankOneChange u φ).comp A) =
      HGM.SignatureResidues.rankOnePerturbation a (fun j => φ (e j)) := by
  have hcoord (i : ι) : e.repr u i = 1 := by
    rw [← hu]
    simp
  ext i j
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, rankOneChange_apply,
    he, map_smul, map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Basis.repr_self_apply, hcoord, mul_one,
    HGM.SignatureResidues.rankOnePerturbation]
  by_cases hij : i = j <;> simp [hij, eq_comm]; ring

/-- The covector coordinates are the actual characteristic-polynomial
residues of the second operator. -/
theorem covector_eq_residue [FiniteDimensional ℂ V]
    (A B : V →ₗ[ℂ] V) (e : Basis ι ℂ V) (a : ι → ℂ)
    (he : ∀ i, A (e i) = a i • e i) (u : V) (hu : ∑ i, e i = u)
    (φ : V →ₗ[ℂ] ℂ) (hB : B = (rankOneChange u φ).comp A)
    (ha : ∀ i, a i ≠ 0) (hinj : Function.Injective a) (j : ι) :
    φ (e j) = B.charpoly.eval (a j) /
      (a j * ∏ k ∈ Finset.univ.erase j, (a j - a k)) := by
  have hp : (∏ k ∈ Finset.univ.erase j, (a j - a k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm)
  apply (eq_div_iff (mul_ne_zero (ha j) hp)).mpr
  rw [hB, ← LinearMap.charpoly_toMatrix _ e,
    toMatrix_rankOneChange_comp A e a he u hu φ,
    HGM.SignatureResidues.eval_charpoly_rankOnePerturbation]
  ring

theorem rankOneChange_invariant_of_pair
    (F : ComplexForm V) (A : V ≃ₗ[ℂ] V) (B : V →ₗ[ℂ] V)
    (u : V) (φ : V →ₗ[ℂ] ℂ)
    (hB : B = (rankOneChange u φ).comp A.toLinearMap)
    (hAinv : ∀ x y, F (A x) (A y) = F x y)
    (hBinv : ∀ x y, F (B x) (B y) = F x y) :
    ∀ x y, F (rankOneChange u φ x) (rankOneChange u φ y) = F x y := by
  intro x y
  have h₁ := hBinv (A.symm x) (A.symm y)
  have h₂ := hAinv (A.symm x) (A.symm y)
  simpa [hB] using h₁.trans h₂.symm

/-- The full BH sign sum for a general complex rank-one pair in a normalized
simple eigenbasis.  Only the first spectrum must be simple; repetitions in
the second spectrum are permitted. -/
theorem abs_inertia_difference_of_normalized_eigenbasis
    [FiniteDimensional ℂ V] {d : ℕ} [Nonempty (Fin d)]
    (F : ComplexForm V) (hherm : F.IsSymm) (hnd : F.SeparatingLeft)
    (A : V ≃ₗ[ℂ] V) (B : V →ₗ[ℂ] V)
    (hAinv : ∀ x y, F (A x) (A y) = F x y)
    (hBinv : ∀ x y, F (B x) (B y) = F x y)
    (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hstrict : StrictMono α) (hdisjoint : ∀ i k, β k ≠ α i)
    (e : Basis (Fin d) ℂ V) (he : ∀ i, A (e i) = rootExp (α i) • e i)
    (u : V) (hu : ∑ i, e i = u) (hu0 : u ≠ 0)
    (φ : V →ₗ[ℂ] ℂ) (hφ : φ ≠ 0)
    (hB : B = (rankOneChange u φ).comp A.toLinearMap)
    (hpolyB : B.charpoly = ∏ k, (Polynomial.X - Polynomial.C (rootExp (β k)))) :
    |(HGM.SignatureInertia.positiveIndex F : ℝ) -
        HGM.SignatureInertia.negativeIndex F| =
      |∑ j, (HGM.Blocks.rootSign (j.val + 1)
        (HGM.Blocks.countBelow β (α j)) : ℝ)| := by
  classical
  have hinj : Function.Injective (fun i => rootExp (α i)) := by
    intro i j hij
    exact hstrict.injective
      (rootExp_injOn_Ico (hα i) (hα j) hij)
  have horth := eigenbasis_orthogonal F A.toLinearMap hAinv e
    (fun i => rootExp (α i)) he
    (fun i => star_rootExp_mul_self (α i)) hinj
  obtain ⟨c, hc, hpair⟩ := pairing_eq_scalar_covector F u hu0 hnd φ hφ
    (rankOneChange_invariant_of_pair F A B u φ hB hAinv hBinv)
  have hres (j : Fin d) : φ (e j) =
      residuePhase α β * (HGM.SignatureSigns.sineRatio α β j : ℂ) := by
    rw [covector_eq_residue A.toLinearMap B e (fun i => rootExp (α i)) he u hu φ hB
      (fun i => circleRoot_ne_zero (α i)) hinj j, hpolyB]
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using rootExp_quotient_eq_sineRatio α β j
  have hweight (j : Fin d) : ((F (e j) (e j)).re : ℂ) =
      (c * residuePhase α β) * (HGM.SignatureSigns.sineRatio α β j : ℂ) := by
    rw [← self_eq_re F hherm, ← sum_basis_pairing F e horth u hu,
      hpair, hres]
    ring
  obtain ⟨r, hr, hreal⟩ := real_scalar_of_real_residues
    (c * residuePhase α β) (mul_ne_zero hc (residuePhase_ne_zero α β))
    (HGM.SignatureSigns.sineRatio α β) (fun j => (F (e j) (e j)).re)
    (fun j => HGM.SignatureSigns.sineRatio_ne_zero α β j hα hβ hstrict hdisjoint)
    hweight
  rw [abs_inertia_difference_of_real_scalar F e
    (fun j => (F (e j) (e j)).re) (HGM.SignatureSigns.sineRatio α β)
    (HGM.SignatureInertia.real_diagonal_of_complex F e _
      (orthogonal_self_expansion F e horth hherm)) r hr hreal]
  exact HGM.SignatureSigns.abs_sum_sineRatio_sign α β hα hβ hstrict hdisjoint

/-- The simple-spectrum formula for an arbitrary complex rank-one pair.
The coprime characteristic polynomials supply cyclicity, so no eigenbasis
or normalization is assumed by this interface. -/
theorem abs_inertia_difference_of_simple_pair
    [FiniteDimensional ℂ V] {d : ℕ} [Nonempty (Fin d)]
    (hdim : d = Module.finrank ℂ V)
    (F : ComplexForm V) (hherm : F.IsSymm) (hnd : F.SeparatingLeft)
    (A : V ≃ₗ[ℂ] V) (B : V →ₗ[ℂ] V)
    (hAinv : ∀ x y, F (A x) (A y) = F x y)
    (hBinv : ∀ x y, F (B x) (B y) = F x y)
    (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hstrict : StrictMono α) (hdisjoint : ∀ i k, β k ≠ α i)
    (hpolyA : A.toLinearMap.charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (rootExp (α k))))
    (hpolyB : B.charpoly = ∏ k, (Polynomial.X - Polynomial.C (rootExp (β k))))
    (hcoprime : IsCoprime A.toLinearMap.charpoly B.charpoly)
    (u : V) (hu : u ≠ 0) (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0)
    (hAB : ∀ x, A x - B x = ℓ x • u) :
    |(HGM.SignatureInertia.positiveIndex F : ℝ) -
        HGM.SignatureInertia.negativeIndex F| =
      |∑ j, (HGM.Blocks.rootSign (j.val + 1)
        (HGM.Blocks.countBelow β (α j)) : ℝ)| := by
  classical
  have hinj : Function.Injective (fun i => rootExp (α i)) := by
    intro i j hij
    exact hstrict.injective (rootExp_injOn_Ico (hα i) (hα j) hij)
  obtain ⟨e₀, he₀⟩ := exists_eigenbasis_of_charpoly A.toLinearMap
    (fun i => rootExp (α i)) hinj (by simpa using hdim) hpolyA
  have hcyc := (HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    A.toLinearMap B u ℓ hAB hcoprime).1
  obtain ⟨e, he, heu⟩ := exists_normalized_eigenbasis A.toLinearMap e₀
    (fun i => rootExp (α i)) he₀ u hcyc
  let φ : V →ₗ[ℂ] ℂ := ℓ.comp A.symm.toLinearMap
  have hφ : φ ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    have hh := congrArg (fun ψ : V →ₗ[ℂ] ℂ => ψ (A x)) hz
    simpa [φ] using hh
  have hB : B = (rankOneChange u φ).comp A.toLinearMap := by
    ext x
    change B x = A x - φ (A x) • u
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, A.symm_apply_apply]
    calc
      B x = A x - (A x - B x) := by abel
      _ = A x - ℓ x • u := by rw [hAB x]
  exact abs_inertia_difference_of_normalized_eigenbasis F hherm hnd A B hAinv hBinv
    α β hα hβ hstrict hdisjoint e he u heu hu φ hφ hB hpolyB

end HGM.Core.ComplexSignatureSimple
