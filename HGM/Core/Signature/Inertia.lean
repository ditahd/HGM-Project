import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Inertia of a diagonal complex form

The positive index is defined using all positive definite complex subspaces.
A diagonal coordinate expression computes this index by the signs of its real
weights.  Thus the count is a consequence of a dimension bound and an attaining
subspace, rather than a definition of the signature in a chosen basis.
-/

noncomputable section
namespace HGM.SignatureInertia

open Module Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev ComplexForm (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

/-- Strict positivity on the nonzero vectors of a complex subspace. -/
def PositiveOn (B : ComplexForm V) (W : Submodule ℂ V) : Prop :=
  ∀ x : W, x ≠ 0 → 0 < (B x x).re

/-- All dimensions attained by positive complex subspaces. -/
def positiveDimensions (B : ComplexForm V) : Set ℕ :=
  {n | ∃ W : Submodule ℂ V, PositiveOn B W ∧ finrank ℂ W = n}

/-- The positive inertia index, intrinsically defined by subspaces. -/
def positiveIndex (B : ComplexForm V) : ℕ := sSup (positiveDimensions B)

/-- The negative inertia index is the positive index of the negative form. -/
def negativeIndex (B : ComplexForm V) : ℕ := positiveIndex (-B)

theorem positiveOn_bot (B : ComplexForm V) : PositiveOn B ⊥ := by
  intro x hx
  exact False.elim (hx (Subsingleton.elim _ _))

theorem positiveDimensions_nonempty (B : ComplexForm V) :
    (positiveDimensions B).Nonempty :=
  ⟨_, ⊥, positiveOn_bot B, rfl⟩

theorem positiveIndex_le (B : ComplexForm V) (n : ℕ)
    (h : ∀ W : Submodule ℂ V, PositiveOn B W → finrank ℂ W ≤ n) :
    positiveIndex B ≤ n := by
  apply csSup_le (positiveDimensions_nonempty B)
  rintro _ ⟨W, hW, rfl⟩
  exact h W hW

section finite
variable [FiniteDimensional ℂ V]

theorem positiveDimensions_bddAbove (B : ComplexForm V) :
    BddAbove (positiveDimensions B) := by
  refine ⟨finrank ℂ V, ?_⟩
  rintro _ ⟨W, _, rfl⟩
  exact Submodule.finrank_le W

theorem finrank_le_positiveIndex (B : ComplexForm V) (W : Submodule ℂ V)
    (hW : PositiveOn B W) : finrank ℂ W ≤ positiveIndex B :=
  le_csSup (positiveDimensions_bddAbove B) ⟨W, hW, rfl⟩

end finite

variable {ι : Type*} [Fintype ι]

/-- Projection onto an arbitrary collection of basis coordinates. -/
def coordinateProjection (e : Basis ι ℂ V) (p : ι → Prop) :
    V →ₗ[ℂ] ({i // p i} → ℂ) where
  toFun x i := e.repr x i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Inclusion of functions on a collection of basis coordinates, with zero
coefficients in all other coordinates. -/
def coordinateInclusion (e : Basis ι ℂ V) (p : ι → Prop) [DecidablePred p] :
    ({i // p i} → ℂ) →ₗ[ℂ] V :=
  e.equivFun.symm.toLinearMap.comp
    ({ toFun := fun c i => if h : p i then c ⟨i, h⟩ else 0
       map_add' := by intro c d; ext i; by_cases h : p i <;> simp [h]
       map_smul' := by intro a c; ext i; by_cases h : p i <;> simp [h] } :
      ({i // p i} → ℂ) →ₗ[ℂ] (ι → ℂ))

@[simp] theorem repr_coordinateInclusion (e : Basis ι ℂ V) (p : ι → Prop)
    [DecidablePred p] (c : {i // p i} → ℂ) (i : ι) :
    e.repr (coordinateInclusion e p c) i = if h : p i then c ⟨i, h⟩ else 0 := by
  rw [← Basis.equivFun_apply]
  change e.equivFun (e.equivFun.symm
    (fun j => if h : p j then c ⟨j, h⟩ else 0)) i = _
  exact congrFun (e.equivFun.apply_symm_apply _) i

@[simp] theorem projection_inclusion (e : Basis ι ℂ V) (p : ι → Prop)
    [DecidablePred p] (c : {i // p i} → ℂ) :
    coordinateProjection e p (coordinateInclusion e p c) = c := by
  ext i
  simp [coordinateProjection, i.property]

theorem coordinateInclusion_injective (e : Basis ι ℂ V) (p : ι → Prop)
    [DecidablePred p] : Function.Injective (coordinateInclusion e p) := by
  intro c d h
  have := congrArg (coordinateProjection e p) h
  simpa using this

/-- The coordinate subspace has exactly the number of chosen coordinates. -/
theorem finrank_coordinateInclusion_range (e : Basis ι ℂ V) (p : ι → Prop)
    [DecidablePred p] :
    finrank ℂ (LinearMap.range (coordinateInclusion e p)) = Fintype.card {i // p i} := by
  rw [LinearMap.finrank_range_of_inj (coordinateInclusion_injective e p), finrank_pi]

/-- On a positive subspace, projection to the positive coordinates is injective.
Otherwise a nonzero kernel vector would have a nonpositive quadratic value. -/
theorem positive_projection_injective (B : ComplexForm V) (e : Basis ι ℂ V)
    (w : ι → ℝ)
    (hdiag : ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i))
    (W : Submodule ℂ V) (hW : PositiveOn B W) :
    Function.Injective ((coordinateProjection e (fun i => 0 < w i)).comp W.subtype) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change coordinateProjection e (fun i => 0 < w i) (x : V) = 0 at hx
  by_contra hne
  have hpos := hW x hne
  rw [hdiag] at hpos
  have hnonpos : (∑ i, w i * Complex.normSq (e.repr (x : V) i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < w i
    · have hc : e.repr (x : V) i = 0 := congrFun hx ⟨i, hi⟩
      simp [hc]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)
  exact (not_lt_of_ge hnonpos) hpos

/-- Every positive subspace is bounded by the positive weight count. -/
theorem positive_finrank_le (B : ComplexForm V) (e : Basis ι ℂ V)
    (w : ι → ℝ)
    (hdiag : ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i))
    (W : Submodule ℂ V) (hW : PositiveOn B W) :
    finrank ℂ W ≤ Fintype.card {i // 0 < w i} := by
  classical
  have h := LinearMap.finrank_le_finrank_of_injective
    (positive_projection_injective B e w hdiag W hW)
  simpa only [finrank_pi] using h

/-- The subspace supported on positive weight coordinates is positive. -/
theorem positiveOn_positive_range (B : ComplexForm V) (e : Basis ι ℂ V)
    (w : ι → ℝ)
    (hdiag : ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i)) :
    PositiveOn B (LinearMap.range (coordinateInclusion e (fun i => 0 < w i))) := by
  classical
  intro x hx
  obtain ⟨c, hc⟩ := x.property
  have hcne : c ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    simpa [h] using hc.symm
  have hex : ∃ i, c i ≠ 0 := Function.ne_iff.mp hcne
  obtain ⟨i, hi⟩ := hex
  rw [hdiag]
  apply Finset.sum_pos'
  · intro j _
    rw [← hc, repr_coordinateInclusion]
    split_ifs with hj
    · exact mul_nonneg (le_of_lt hj) (Complex.normSq_nonneg _)
    · simp
  · refine ⟨i.val, Finset.mem_univ _, ?_⟩
    rw [← hc, repr_coordinateInclusion]
    simpa only [dif_pos i.property] using
      mul_pos i.property (Complex.normSq_pos.mpr hi)

/-- Taking real parts converts the standard complex diagonal expansion to
real weights times squared complex norms. -/
theorem real_diagonal_of_complex (B : ComplexForm V) (e : Basis ι ℂ V)
    (w : ι → ℝ)
    (hdiag : ∀ x, B x x = ∑ i, (w i : ℂ) * (star (e.repr x i) * e.repr x i)) :
    ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i) := by
  intro x
  rw [hdiag, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_re]

variable [FiniteDimensional ℂ V]

/-- The positive inertia index equals the number of positive diagonal weights. -/
theorem positiveIndex_eq_card (B : ComplexForm V) (e : Basis ι ℂ V)
    (w : ι → ℝ)
    (hdiag : ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i)) :
    positiveIndex B = Fintype.card {i // 0 < w i} := by
  classical
  apply le_antisymm
  · exact positiveIndex_le B _ (positive_finrank_le B e w hdiag)
  · rw [← finrank_coordinateInclusion_range e (fun i => 0 < w i)]
    exact finrank_le_positiveIndex B _ (positiveOn_positive_range B e w hdiag)

/-- The negative inertia index equals the number of negative diagonal weights. -/
theorem negativeIndex_eq_card (B : ComplexForm V) (e : Basis ι ℂ V)
    (w : ι → ℝ)
    (hdiag : ∀ x, (B x x).re = ∑ i, w i * Complex.normSq (e.repr x i)) :
    negativeIndex B = Fintype.card {i // w i < 0} := by
  have hn : ∀ x, ((-B) x x).re = ∑ i, (-w i) * Complex.normSq (e.repr x i) := by
    intro x
    simp only [LinearMap.neg_apply, Complex.neg_re, hdiag, neg_mul, Finset.sum_neg_distrib]
  simpa only [negativeIndex, neg_pos] using positiveIndex_eq_card (-B) e (fun i => -w i) hn

end HGM.SignatureInertia
