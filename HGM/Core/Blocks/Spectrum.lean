import HGM.Core.Blocks.Basic
import HGM.Core.Signature.UnitCircle
import Mathlib.Algebra.Squarefree.Basic

/-!
# Simple spectra away from block endpoints

The spectral input to the endpoint necessity argument for hyperbolic blocks:
when a endpoint multiplicity is one, its entire spectral polynomial is squarefree.
The proof uses the actual distinct alternating angles in `IsHyperbolicBlock`.
-/

noncomputable section

namespace HGM.Blocks

open Polynomial
open scoped BigOperators

/-- Distinct interior-angle quadratics form a squarefree product; none has
a real zero, so adjoining an arbitrary real linear factor preserves this. -/
theorem squarefree_linear_mul_angleProduct {ι : Type*} [Fintype ι]
    (a : ι → FunctionGroup.Angle) (ha : Function.Injective a) (r : ℝ) :
    Squarefree ((X - C r) * ∏ i, FunctionGroup.defectFactor (a i)) := by
  classical
  have hprod : Squarefree (∏ i, FunctionGroup.defectFactor (a i)) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      exact (FunctionGroup.defectFactor_coprime (ha.ne hij)).isRelPrime
    · intro i _
      exact (FunctionGroup.defectFactor_irreducible (a i)).squarefree
  have hcop : IsCoprime (X - C r) (∏ i, FunctionGroup.defectFactor (a i)) := by
    apply IsCoprime.prod_right
    intro i _
    apply ((irreducible_X_sub_C r).isCoprime_or_dvd
      (FunctionGroup.defectFactor (a i))).resolve_right
    intro hd
    have hz : (FunctionGroup.defectFactor (a i)).eval r = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero hd (by simp)
    exact (ne_of_gt (FunctionGroup.defectFactor_eval_pos (a i) r)) hz
  exact squarefree_mul_iff.mpr
    ⟨hcop.isRelPrime, (irreducible_X_sub_C r).squarefree, hprod⟩

namespace AngleBlock

variable {s : ℕ} (B : AngleBlock s)

/-- Without the zero endpoint, every angle in the first family is interior. -/
theorem a_pos_of_no_zero_endpoint (ha : B.a B.first ≠ 0) (i : Fin s) : 0 < B.a i := by
  have hi : B.a i ≠ 0 := by
    intro hi
    exact ha ((B.a_eq_zero_iff i).mp hi).2
  exact lt_of_le_of_ne (B.a_nonneg i) hi.symm

/-- Without the pi endpoint, every angle in the second family is interior. -/
theorem b_lt_pi_of_no_pi_endpoint (hb : B.b B.last ≠ Real.pi) (i : Fin s) :
    B.b i < Real.pi := by
  have hi : B.b i ≠ Real.pi := by
    intro hi
    exact hb ((B.b_eq_pi_iff i).mp hi).2
  exact lt_of_le_of_ne (B.b_le_pi i) hi

/-- The first block spectral polynomial is squarefree when its optional
zero endpoint is absent. -/
theorem squarefree_f_of_no_zero_endpoint (ha : B.a B.first ≠ 0) : Squarefree B.f := by
  let a : Fin s → FunctionGroup.Angle := fun i =>
    ⟨B.a i, B.a_pos_of_no_zero_endpoint ha i, B.a_lt_pi i⟩
  have hainj : Function.Injective a := by
    intro i j hij
    exact B.a_strictMono.injective (congrArg Subtype.val hij)
  have h := squarefree_linear_mul_angleProduct a hainj 1
  simpa only [AngleBlock.f, FunctionGroup.defectFactor, rootQuadratic, map_one] using h

/-- The second block spectral polynomial is squarefree when its optional
pi endpoint is absent. -/
theorem squarefree_g_of_no_pi_endpoint (hb : B.b B.last ≠ Real.pi) : Squarefree B.g := by
  let b : Fin s → FunctionGroup.Angle := fun i =>
    ⟨B.b i, B.b_pos i, B.b_lt_pi_of_no_pi_endpoint hb i⟩
  have hbinj : Function.Injective b := by
    intro i j hij
    exact B.b_strictMono.injective (congrArg Subtype.val hij)
  have h := squarefree_linear_mul_angleProduct b hbinj (-1)
  simpa only [AngleBlock.g, FunctionGroup.defectFactor, rootQuadratic,
    map_neg, map_one, sub_neg_eq_add] using h

end AngleBlock

/-- A first endpoint multiplicity of one gives a squarefree first spectral polynomial
for an actual hyperbolic block. -/
theorem IsHyperbolicBlock.squarefree_f_of_kappa1_eq_one {T : HGM.Triple}
    (h : IsHyperbolicBlock T) (hk : T.kappa1 = 1) : Squarefree T.f := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  rw [hf]
  apply B.squarefree_f_of_no_zero_endpoint
  intro ha
  have hk' := block_kappa1 B hf
  rw [if_pos ha] at hk'
  omega

/-- A second endpoint multiplicity of one gives a squarefree second spectral polynomial
for an actual hyperbolic block. -/
theorem IsHyperbolicBlock.squarefree_g_of_kappa2_eq_one {T : HGM.Triple}
    (h : IsHyperbolicBlock T) (hk : T.kappa2 = 1) : Squarefree T.g := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  rw [hg]
  apply B.squarefree_g_of_no_pi_endpoint
  intro hb
  have hk' := block_kappa2 B hg
  rw [if_pos hb] at hk'
  omega

end HGM.Blocks
