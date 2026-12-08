import HGM.Core.Reversible.RankOne
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two half light cones

The geometric input to `prop:lorentz` in Part I. We use the sign convention
`Q(t,x) = t² - ‖x‖²`, so the positive half light cone is `‖x‖ ≤ t`.
The isometry dichotomy below is proved from the Lorentz pairing, without assuming
that an isometry already preserves a chosen half cone.
-/

namespace HGM.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The future half light cone, including its vertex. -/
def futureCone : PointedCone ℝ (ℝ × E) where
  carrier := {v | ‖v.2‖ ≤ v.1}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    exact (norm_add_le _ _).trans (add_le_add hv hw)
  smul_mem' := by
    intro a v hv
    change ‖(a : ℝ) • v.2‖ ≤ (a : ℝ) * v.1
    rw [norm_smul, Real.norm_of_nonneg a.property]
    exact mul_le_mul_of_nonneg_left hv a.property

@[simp] theorem mem_futureCone (v : ℝ × E) : v ∈ futureCone ↔ ‖v.2‖ ≤ v.1 := Iff.rfl

/-- Convexity of each nappe, the first geometric assertion of `prop:lorentz`. -/
theorem futureCone_convex : Convex ℝ (futureCone (E := E) : Set (ℝ × E)) := futureCone.convex

/-- Each nappe is closed. -/
theorem futureCone_closed : IsClosed (futureCone (E := E) : Set (ℝ × E)) :=
  isClosed_le (continuous_snd.norm) continuous_fst

/-- Opposite nappes intersect only at the vertex. -/
theorem futureCone_salient {v : ℝ × E} (hv : v ∈ futureCone) (hnv : -v ∈ futureCone) :
    v = 0 := by
  change ‖v.2‖ ≤ v.1 at hv
  change ‖-v.2‖ ≤ -v.1 at hnv
  rw [norm_neg] at hnv
  have hx : v.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg v.2])
  have ht : v.1 = 0 := by simpa [hx] using (le_antisymm (by linarith [norm_nonneg v.2]) (by simpa [hx] using hv))
  exact Prod.ext ht hx

/-- Strictly timelike future vectors are interior points. -/
theorem mem_interior_futureCone {v : ℝ × E} (hv : ‖v.2‖ < v.1) :
    v ∈ interior (futureCone (E := E) : Set (ℝ × E)) := by
  apply mem_interior.mpr
  refine ⟨{w : ℝ × E | ‖w.2‖ < w.1}, ?_, ?_, hv⟩
  · intro w hw
    exact (show ‖w.2‖ < w.1 from hw).le
  · exact isOpen_lt continuous_snd.norm continuous_fst

/-- The interior consists exactly of the strictly timelike future vectors. -/
theorem mem_interior_futureCone_iff {v : ℝ × E} :
    v ∈ interior (futureCone (E := E) : Set (ℝ × E)) ↔ ‖v.2‖ < v.1 := by
  constructor
  · intro hv
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv) with ⟨ε, hε, hball⟩
    have hd : dist (v.1 - ε / 2) v.1 = ε / 2 := by
      rw [Real.dist_eq]
      have heq : v.1 - ε / 2 - v.1 = -(ε / 2) := by ring
      rw [heq, abs_neg, abs_of_pos (half_pos hε)]
    have hw : (v.1 - ε / 2, v.2) ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, Prod.dist_eq, hd, dist_self,
        max_eq_left (le_of_lt (half_pos hε))]
      exact half_lt_self hε
    have hm := hball hw
    change ‖v.2‖ ≤ v.1 - ε / 2 at hm
    linarith
  · exact mem_interior_futureCone

/-- In particular each half cone has nonempty interior. -/
theorem futureCone_interior_nonempty : (interior (futureCone (E := E) : Set (ℝ × E))).Nonempty := by
  refine ⟨(1, 0), mem_interior_futureCone ?_⟩
  simp

/-- Every vector is a difference of two vectors in the same half cone. -/
theorem futureCone_reproducing (v : ℝ × E) :
    ∃ a ∈ futureCone, ∃ b ∈ futureCone, a - b = v := by
  refine ⟨(v.1 + (‖v.2‖ + |v.1|), v.2), ?_, (‖v.2‖ + |v.1|, 0), ?_, ?_⟩
  · change ‖v.2‖ ≤ v.1 + (‖v.2‖ + |v.1|)
    linarith [neg_abs_le v.1]
  · change ‖(0 : E)‖ ≤ ‖v.2‖ + |v.1|
    simpa using add_nonneg (norm_nonneg v.2) (abs_nonneg v.1)
  · ext <;> simp

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- The Lorentz bilinear pairing, with one positive direction. -/
def pairing (v w : ℝ × E) : ℝ := v.1 * w.1 - inner ℝ v.2 w.2

/-- Its associated quadratic form. -/
def quadratic (v : ℝ × E) : ℝ := pairing v v

omit [NormedSpace ℝ E] in
@[simp] theorem quadratic_eq (v : ℝ × E) : quadratic v = v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  simp [quadratic, pairing, pow_two]

omit [NormedSpace ℝ E] in
@[simp] theorem pairing_neg_left (v w : ℝ × E) : pairing (-v) w = -pairing v w := by
  simp [pairing, inner_neg_left]
  ring

omit [NormedSpace ℝ E] in
@[simp] theorem pairing_neg_right (v w : ℝ × E) : pairing v (-w) = -pairing v w := by
  simp [pairing, inner_neg_right]
  ring

omit [NormedSpace ℝ E] in
@[simp] theorem quadratic_neg (v : ℝ × E) : quadratic (-v) = quadratic v := by
  simp [quadratic, pairing]

omit [NormedSpace ℝ E] in
@[simp] theorem pairing_axis (v : ℝ × E) : pairing v (1, 0) = v.1 := by
  simp [pairing]

omit [NormedSpace ℝ E] in
@[simp] theorem quadratic_axis : quadratic (1, (0 : E)) = 1 := by simp

/-- The full light cone is exactly the union of the two nappes. -/
theorem quadratic_nonneg_iff (v : ℝ × E) :
    0 ≤ quadratic v ↔ v ∈ futureCone ∨ -v ∈ futureCone := by
  simp only [quadratic_eq, mem_futureCone, Prod.fst_neg, Prod.snd_neg, norm_neg]
  constructor
  · intro h
    by_cases ht : 0 ≤ v.1
    · left
      nlinarith [norm_nonneg v.2]
    · right
      nlinarith [norm_nonneg v.2]
  · rintro (h | h) <;> nlinarith [norm_nonneg v.2]

/-- Cauchy--Schwarz gives nonnegative Lorentz pairing on a single nappe. -/
theorem pairing_nonneg {v w : ℝ × E} (hv : v ∈ futureCone) (hw : w ∈ futureCone) :
    0 ≤ pairing v w := by
  have hi := real_inner_le_norm v.2 w.2
  have hmul := mul_le_mul hv hw (norm_nonneg w.2) ((norm_nonneg v.2).trans hv)
  exact sub_nonneg.mpr (hi.trans hmul)

/-- Pairing with a strictly timelike vector is strictly positive away from the vertex.
This is the equality assertion used in `prop:lorentz`. -/
theorem pairing_pos {v w : ℝ × E} (hv : v ∈ futureCone) (hv0 : v ≠ 0)
    (hw : ‖w.2‖ < w.1) : 0 < pairing v w := by
  have ht : 0 < v.1 := by
    have ht0 : 0 ≤ v.1 := (norm_nonneg v.2).trans hv
    apply lt_of_le_of_ne ht0
    intro h
    apply hv0
    have hx : v.2 = 0 := norm_eq_zero.mp (by simpa [← h] using hv)
    exact Prod.ext h.symm hx
  have hmul₁ : ‖v.2‖ * ‖w.2‖ ≤ v.1 * ‖w.2‖ :=
    mul_le_mul_of_nonneg_right hv (norm_nonneg w.2)
  have hmul₂ : v.1 * ‖w.2‖ < v.1 * w.1 := mul_lt_mul_of_pos_left hw ht
  exact sub_pos.mpr ((real_inner_le_norm v.2 w.2).trans_lt (hmul₁.trans_lt hmul₂))

/-- A future timelike anchor singles out its nappe by the sign of the pairing. -/
theorem mem_futureCone_iff_pairing {v w : ℝ × E} (hw : ‖w.2‖ < w.1) :
    v ∈ futureCone ↔ 0 ≤ quadratic v ∧ 0 ≤ pairing v w := by
  constructor
  · intro hv
    exact ⟨(quadratic_nonneg_iff v).mpr (Or.inl hv), pairing_nonneg hv (le_of_lt hw)⟩
  · rintro ⟨hq, hp⟩
    rcases (quadratic_nonneg_iff v).mp hq with hv | hv
    · exact hv
    · by_cases hzero : v = 0
      · simp [hzero]
      · have hneg : -v ≠ 0 := neg_ne_zero.mpr hzero
        have hstrict := pairing_pos hv hneg hw
        rw [pairing_neg_left] at hstrict
        linarith

/-- A nonzero vector in the full cone with positive quadratic value is timelike. -/
theorem strict_of_quadratic_pos {v : ℝ × E} (hv : v ∈ futureCone)
    (hq : 0 < quadratic v) : ‖v.2‖ < v.1 := by
  rw [quadratic_eq] at hq
  by_contra h
  have heq := le_antisymm hv (le_of_not_gt h)
  rw [heq] at hq
  linarith

/-- A Lorentz isometry carrying the time axis to the future preserves the future cone.
The orientation hypothesis asks only about one timelike vector. -/
theorem isometry_preserves_futureCone (T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))
    (hT : ∀ v w, pairing (T v) (T w) = pairing v w)
    (haxis : T (1, 0) ∈ futureCone) :
    ∀ v, T v ∈ futureCone ↔ v ∈ futureCone := by
  have hq : ∀ v, quadratic (T v) = quadratic v := fun v => hT v v
  have htime : ‖(T (1, 0)).2‖ < (T (1, 0)).1 :=
    strict_of_quadratic_pos haxis (by rw [hq]; simp)
  intro v
  rw [mem_futureCone_iff_pairing htime, hq, hT]
  constructor
  · rintro ⟨hquad, htime⟩
    rw [pairing_axis] at htime
    rcases (quadratic_nonneg_iff v).mp hquad with hv | hv
    · exact hv
    · change ‖-v.2‖ ≤ -v.1 at hv
      rw [norm_neg] at hv
      change ‖v.2‖ ≤ v.1
      linarith [norm_nonneg v.2]
  · intro hv
    exact ⟨(quadratic_nonneg_iff v).mpr (Or.inl hv), by
      simpa using (norm_nonneg v.2).trans hv⟩

/-- Consequently preservation is equality of the two cone sets. -/
theorem isometry_image_futureCone (T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))
    (hT : ∀ v w, pairing (T v) (T w) = pairing v w)
    (haxis : T (1, 0) ∈ futureCone) :
    T '' (futureCone (E := E) : Set (ℝ × E)) = (futureCone (E := E) : Set (ℝ × E)) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (isometry_preserves_futureCone T hT haxis w).mpr hw
  · intro hv
    refine ⟨T.symm v, ?_, T.apply_symm_apply v⟩
    apply (isometry_preserves_futureCone T hT haxis (T.symm v)).mp
    simpa using hv

/-- Every Lorentz isometry either preserves the chosen half cone or exchanges the two.
This supplies the component assertion of `prop:lorentz` without a connectedness argument. -/
theorem isometry_nappe_dichotomy (T : (ℝ × E) ≃ₗ[ℝ] (ℝ × E))
    (hT : ∀ v w, pairing (T v) (T w) = pairing v w) :
    (∀ v, T v ∈ futureCone ↔ v ∈ futureCone) ∨
    (∀ v, -(T v) ∈ futureCone ↔ v ∈ futureCone) := by
  have hq : 0 ≤ quadratic (T (1, 0)) := by
    change 0 ≤ pairing (T (1, 0)) (T (1, 0))
    rw [hT]
    simp [pairing]
  rcases (quadratic_nonneg_iff (T (1, 0))).mp hq with hp | hn
  · exact Or.inl (isometry_preserves_futureCone T hT hp)
  · right
    let S : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) := T.trans (LinearEquiv.neg ℝ)
    have hS : ∀ v w, pairing (S v) (S w) = pairing v w := by
      intro v w
      change pairing (-(T v)) (-(T w)) = pairing v w
      simp only [pairing_neg_left, pairing_neg_right, neg_neg]
      exact hT v w
    exact isometry_preserves_futureCone S hS hn

end InnerProduct

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The half cone in a space equipped with Lorentz coordinates. -/
noncomputable def transportedCone (F : V ≃L[ℝ] (ℝ × E)) : PointedCone ℝ V :=
  futureCone.comap F.toLinearMap

@[simp] theorem mem_transportedCone (F : V ≃L[ℝ] (ℝ × E)) (v : V) :
    v ∈ transportedCone F ↔ F v ∈ futureCone := Iff.rfl

/-- A coordinate change carries the closedness of a half cone. -/
theorem transportedCone_closed (F : V ≃L[ℝ] (ℝ × E)) :
    IsClosed (transportedCone F : Set V) :=
  futureCone_closed.preimage F.continuous

/-- A coordinate change carries the absence of lines. -/
theorem transportedCone_salient (F : V ≃L[ℝ] (ℝ × E)) {v : V}
    (hv : v ∈ transportedCone F) (hnv : -v ∈ transportedCone F) : v = 0 := by
  apply F.injective
  rw [map_zero]
  exact futureCone_salient hv (by simpa using hnv)

/-- Lorentz coordinates identify the interior exactly. -/
theorem mem_interior_transportedCone_iff (F : V ≃L[ℝ] (ℝ × E)) {v : V} :
    v ∈ interior (transportedCone F : Set V) ↔ ‖(F v).2‖ < (F v).1 := by
  change v ∈ interior (F.toHomeomorph ⁻¹' (futureCone (E := E) : Set (ℝ × E))) ↔ _
  rw [← F.toHomeomorph.preimage_interior]
  exact mem_interior_futureCone_iff

/-- Thus the transported cone is solid. -/
theorem transportedCone_interior_nonempty (F : V ≃L[ℝ] (ℝ × E)) :
    (interior (transportedCone F : Set V)).Nonempty := by
  refine ⟨F.symm (1, 0), (mem_interior_transportedCone_iff F).mpr ?_⟩
  simp

variable [InnerProductSpace ℝ E]

/-- Intrinsic description of the nappe selected by any future timelike anchor.
This is the normalization step identifying `K` with `𝒩` in `prop:lorentz`. -/
theorem transportedCone_eq_halfCone (F : V ≃L[ℝ] (ℝ × E)) (e : V)
    (he : ‖(F e).2‖ < (F e).1) :
    (transportedCone F : Set V) =
      {v | 0 ≤ quadratic (F v) ∧ 0 ≤ pairing (F v) (F e)} := by
  ext v
  exact mem_futureCone_iff_pairing he

end Coordinates

section SignOfAction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The sign-fixing step in `lem:convex`: if the square has a nonzero fixed
vector in a salient cone and there is no eigenvector of eigenvalue `-1`,
the map cannot exchange that cone with its negative. The existence of the
fixed vector is the separate Perron--Frobenius input in the manuscript. -/
theorem not_swap_of_square_fixed (K : PointedCone ℝ V) (T : V →ₗ[ℝ] V)
    (hK : ∀ v, v ∈ K → -v ∈ K → v = 0)
    (hneg : ∀ v, T v = -v → v = 0)
    (v : V) (hv : v ∈ K) (hv0 : v ≠ 0) (hfixed : T (T v) = v) :
    ¬ (∀ w ∈ K, -(T w) ∈ K) := by
  intro hswap
  have hw : v - T v ∈ K := by simpa only [sub_eq_add_neg] using K.add_mem hv (hswap v hv)
  have heigen : T (v - T v) = -(v - T v) := by
    rw [map_sub, hfixed, neg_sub]
  have hw0 := hneg (v - T v) heigen
  have hTv : T v = v := (sub_eq_zero.mp hw0).symm
  exact hv0 (hK v hv (by simpa [hTv] using hswap v hv))

/-- For an odd rank-one system, the fixed space of `-U` is precisely the seed
line. This is the fixed-space calculation in `lem:convex`. -/
theorem negU_fixed_iff (S : HGM.RankOneSystem V) (hν : S.ν = -1) (v : V) :
    -S.U v = v ↔ ∃ t : ℝ, v = t • S.e := by
  constructor
  · intro hv
    rw [S.U_apply, show S.φ v = -S.μ v from rfl] at hv
    simp only [neg_add, neg_smul, neg_neg] at hv
    have hs : v + v = S.μ v • S.e := by
      calc
        v + v = v + (-v + S.μ v • S.e) := congrArg (v + ·) hv.symm
        _ = S.μ v • S.e := by abel
    refine ⟨(2 : ℝ)⁻¹ * S.μ v, ?_⟩
    calc
      v = (2 : ℝ)⁻¹ • (v + v) := by
        rw [← two_smul ℝ v, smul_smul]
        norm_num
      _ = ((2 : ℝ)⁻¹ * S.μ v) • S.e := by rw [hs, smul_smul]
  · rintro ⟨t, rfl⟩
    rw [map_smul, S.U_e, hν]
    simp

end SignOfAction
end HGM.Lorentz
