import HGM.Core.LinearAlgebra.RationalPositivePlane
import HGM.Core.Signature.Inertia

/-!
# Intrinsic inertia of real diagonal forms

The index used here is the existing `HGM.realPositiveIndex`. Its value for
a diagonal quadratic expansion is proved by a dimension bound on positive
subspaces and by construction of an attaining coordinate subspace.
-/

noncomputable section
set_option autoImplicit false

namespace HGM.Core.SignatureReal

open LinearMap Module
open LinearMap (BilinForm)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- An upper bound on dimensions of actual positive subspaces bounds the
intrinsically defined real positive index. -/
theorem realPositiveIndex_le (B : BilinForm ℝ V) (n : ℕ)
    (h : ∀ P : Submodule ℝ V,
      (∀ x ∈ P, x ≠ 0 → 0 < B x x) → finrank ℝ P ≤ n) :
    HGM.realPositiveIndex B ≤ n := by
  unfold HGM.realPositiveIndex
  apply csSup_le
  · refine ⟨0, ⊥, by simp, ?_⟩
    intro x hx hx0
    exact False.elim (hx0 (by simpa using hx))
  · rintro _ ⟨P, rfl, hP⟩
    exact h P hP

/-- The dimension of every genuine positive subspace is bounded by the
existing real positive index. -/
theorem finrank_le_realPositiveIndex (B : BilinForm ℝ V) (P : Submodule ℝ V)
    (hP : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    finrank ℝ P ≤ HGM.realPositiveIndex B := by
  unfold HGM.realPositiveIndex
  apply le_csSup
  · refine ⟨finrank ℝ V, ?_⟩
    rintro _ ⟨S, rfl, _⟩
    exact Submodule.finrank_le S
  · exact ⟨P, rfl, hP⟩

/-- Real linear equivalence preserves the intrinsic positive index when it
identifies the actual bilinear forms. -/
theorem realPositiveIndex_congr (B : BilinForm ℝ V) (C : BilinForm ℝ W)
    (E : V ≃ₗ[ℝ] W) (hform : ∀ x y, B x y = C (E x) (E y)) :
    HGM.realPositiveIndex B = HGM.realPositiveIndex C := by
  unfold HGM.realPositiveIndex
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨P, hdim, hpos⟩
    refine ⟨P.map E.toLinearMap, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, hdim]
    · intro y hy hy0
      obtain ⟨x, hx, rfl⟩ := hy
      change 0 < C (E x) (E x)
      rw [← hform]
      apply hpos x hx
      intro hx0
      apply hy0
      simp [hx0]
  · rintro ⟨P, hdim, hpos⟩
    refine ⟨P.map E.symm.toLinearMap, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, hdim]
    · intro y hy hy0
      obtain ⟨x, hx, rfl⟩ := hy
      change 0 < B (E.symm x) (E.symm x)
      rw [hform]
      simp only [E.apply_symm_apply]
      apply hpos x hx
      intro hx0
      apply hy0
      simp [hx0]

variable {ι : Type*} [Fintype ι]

/-- Projection to a chosen set of coordinates of a real basis. -/
def realCoordinateProjection (e : Basis ι ℝ V) (p : ι → Prop) :
    V →ₗ[ℝ] ({i // p i} → ℝ) where
  toFun x i := e.repr x i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The coordinate subspace with all remaining coordinates set to zero. -/
def realCoordinateInclusion (e : Basis ι ℝ V) (p : ι → Prop) [DecidablePred p] :
    ({i // p i} → ℝ) →ₗ[ℝ] V :=
  e.equivFun.symm.toLinearMap.comp
    ({ toFun := fun c i => if h : p i then c ⟨i, h⟩ else 0
       map_add' := by intro c d; ext i; by_cases h : p i <;> simp [h]
       map_smul' := by intro a c; ext i; by_cases h : p i <;> simp [h] } :
      ({i // p i} → ℝ) →ₗ[ℝ] (ι → ℝ))

omit [FiniteDimensional ℝ V] in
@[simp] theorem repr_realCoordinateInclusion (e : Basis ι ℝ V) (p : ι → Prop)
    [DecidablePred p] (c : {i // p i} → ℝ) (i : ι) :
    e.repr (realCoordinateInclusion e p c) i = if h : p i then c ⟨i, h⟩ else 0 := by
  rw [← Basis.equivFun_apply]
  change e.equivFun (e.equivFun.symm
    (fun j => if h : p j then c ⟨j, h⟩ else 0)) i = _
  exact congrFun (e.equivFun.apply_symm_apply _) i

omit [FiniteDimensional ℝ V] in
@[simp] theorem realProjection_inclusion (e : Basis ι ℝ V) (p : ι → Prop)
    [DecidablePred p] (c : {i // p i} → ℝ) :
    realCoordinateProjection e p (realCoordinateInclusion e p c) = c := by
  ext i
  simp [realCoordinateProjection, i.property]

omit [FiniteDimensional ℝ V] in
theorem realCoordinateInclusion_injective (e : Basis ι ℝ V) (p : ι → Prop)
    [DecidablePred p] : Function.Injective (realCoordinateInclusion e p) := by
  intro c d h
  have := congrArg (realCoordinateProjection e p) h
  simpa using this

omit [FiniteDimensional ℝ V] in
theorem finrank_realCoordinateInclusion_range (e : Basis ι ℝ V) (p : ι → Prop)
    [DecidablePred p] :
    finrank ℝ (LinearMap.range (realCoordinateInclusion e p)) = Fintype.card {i // p i} := by
  rw [LinearMap.finrank_range_of_inj (realCoordinateInclusion_injective e p), finrank_pi]

omit [FiniteDimensional ℝ V] in
/-- Projection onto the positive diagonal coordinates is injective on every
actual positive real subspace. -/
theorem real_positive_projection_injective (B : BilinForm ℝ V) (e : Basis ι ℝ V)
    (w : ι → ℝ) (hdiag : ∀ x, B x x = ∑ i, w i * (e.repr x i) ^ 2)
    (P : Submodule ℝ V) (hP : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    Function.Injective ((realCoordinateProjection e (fun i => 0 < w i)).comp P.subtype) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change realCoordinateProjection e (fun i => 0 < w i) (x : V) = 0 at hx
  by_contra hne
  have hneV : (x : V) ≠ 0 := fun h => hne (Subtype.ext h)
  have hpos := hP x x.property hneV
  rw [hdiag] at hpos
  have hnonpos : (∑ i, w i * (e.repr (x : V) i) ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < w i
    · have hc : e.repr (x : V) i = 0 := congrFun hx ⟨i, hi⟩
      simp [hc]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
  exact (not_lt_of_ge hnonpos) hpos

omit [FiniteDimensional ℝ V] in
/-- The positive diagonal count bounds every actual positive subspace. -/
theorem real_positive_finrank_le (B : BilinForm ℝ V) (e : Basis ι ℝ V)
    (w : ι → ℝ) (hdiag : ∀ x, B x x = ∑ i, w i * (e.repr x i) ^ 2)
    (P : Submodule ℝ V) (hP : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    finrank ℝ P ≤ Fintype.card {i // 0 < w i} := by
  classical
  have h := LinearMap.finrank_le_finrank_of_injective
    (real_positive_projection_injective B e w hdiag P hP)
  simpa only [finrank_pi] using h

omit [FiniteDimensional ℝ V] in
/-- The positive coordinate subspace attains the positive diagonal count. -/
theorem real_positiveOn_positive_range (B : BilinForm ℝ V) (e : Basis ι ℝ V)
    (w : ι → ℝ) (hdiag : ∀ x, B x x = ∑ i, w i * (e.repr x i) ^ 2) :
    ∀ x ∈ LinearMap.range (realCoordinateInclusion e (fun i => 0 < w i)),
      x ≠ 0 → 0 < B x x := by
  classical
  intro x hx hx0
  obtain ⟨c, rfl⟩ := hx
  have hcne : c ≠ 0 := by
    intro h
    exact hx0 (by simp [h])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hcne
  rw [hdiag]
  apply Finset.sum_pos'
  · intro j _
    rw [repr_realCoordinateInclusion]
    split_ifs with hj
    · exact mul_nonneg (le_of_lt hj) (sq_nonneg _)
    · simp
  · refine ⟨i.val, Finset.mem_univ _, ?_⟩
    rw [repr_realCoordinateInclusion]
    simpa only [dif_pos i.property] using mul_pos i.property (sq_pos_of_ne_zero hi)

/-- Actual diagonal expansion computes the existing intrinsic real positive
index, including degenerate diagonal forms. -/
theorem realPositiveIndex_eq_card (B : BilinForm ℝ V) (e : Basis ι ℝ V)
    (w : ι → ℝ) (hdiag : ∀ x, B x x = ∑ i, w i * (e.repr x i) ^ 2) :
    HGM.realPositiveIndex B = Fintype.card {i // 0 < w i} := by
  classical
  apply le_antisymm
  · exact realPositiveIndex_le B _ (real_positive_finrank_le B e w hdiag)
  · rw [← finrank_realCoordinateInclusion_range e (fun i => 0 < w i)]
    exact finrank_le_realPositiveIndex B _ (real_positiveOn_positive_range B e w hdiag)

/-- The intrinsic real negative index, using the established positive-index
definition on the negative bilinear form. -/
def realNegativeIndex (B : BilinForm ℝ V) : ℕ := HGM.realPositiveIndex (-B)

theorem realNegativeIndex_eq_card (B : BilinForm ℝ V) (e : Basis ι ℝ V)
    (w : ι → ℝ) (hdiag : ∀ x, B x x = ∑ i, w i * (e.repr x i) ^ 2) :
    realNegativeIndex B = Fintype.card {i // w i < 0} := by
  have hn : ∀ x, (-B) x x = ∑ i, (-w i) * (e.repr x i) ^ 2 := by
    intro x
    simp only [LinearMap.neg_apply, hdiag, neg_mul, Finset.sum_neg_distrib]
  simpa only [realNegativeIndex, neg_pos] using
    realPositiveIndex_eq_card (-B) e (fun i => -w i) hn

end HGM.Core.SignatureReal
