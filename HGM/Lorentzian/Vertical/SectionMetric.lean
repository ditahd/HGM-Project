import HGM.Lorentzian.Vertical.HalfSpace

/-!
# The hyperbolic metric of the linear sections in Theorem 8.2

Projection along a timelike unit vector gives the triangle inequality. In the
unit hyperboloid model, distance from `(1,0,1)` controls all three coordinates.
This makes closed balls in every linear section compact, hence the metric is
complete. The metric instance is on a separate type to keep the ordinary
product metric on coordinate tuples.
-/

noncomputable section

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ}

theorem distance_nonneg (x y : Sheet N) : 0 ≤ distance x y :=
  Real.arcosh_nonneg (one_le_pair x y)

theorem distance_comm (x y : Sheet N) : distance x y = distance y x :=
  congrArg Real.arcosh ((Q2R_isSymm N).eq _ _)

theorem distance_eq_zero (x y : Sheet N) : distance x y = 0 ↔ x = y :=
  (Real.arcosh_eq_zero_iff (one_le_pair x y)).trans (pair_eq_one_iff x y)

/-- On a timelike orthogonal complement the Lorentz form is nonpositive.
Subtract a multiple of the timelike vector to kill the last coordinate. -/
theorem tangent_nonpos (y : Sheet N) (v : HatR N) (h : Q2R N y.val v = 0) :
    Q2R N v v ≤ 0 := by
  let t := v.2.2 / y.val.2.2
  let w := v - t • y.val
  have hw : w.2.2 = 0 := by
    change v.2.2 - t * y.val.2.2 = 0
    rw [show t * y.val.2.2 = v.2.2 from div_mul_cancel₀ _ y.property.2.ne', sub_self]
  have hww : Q2R N w w ≤ 0 := by
    rw [Q2R_apply, hw, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖w.2.1‖]
  simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    (Q2R_isSymm N).eq v y.val, h, y.property.1] at hww
  linarith [sq_nonneg t]

theorem distance_triangle (x y z : Sheet N) :
    distance x z ≤ distance x y + distance y z := by
  let a := Q2R N x.val y.val
  let b := Q2R N y.val z.val
  let c := Q2R N x.val z.val
  have ha : 1 ≤ a := one_le_pair x y
  have hb : 1 ≤ b := one_le_pair y z
  have hc : 1 ≤ c := one_le_pair x z
  -- Test the projection of t x + z to the tangent space at y.
  have hquad (t : ℝ) :
      (1 - a ^ 2) * (t * t) + (2 * (c - a * b)) * t + (1 - b ^ 2) ≤ 0 := by
    let v := t • x.val + z.val - (t * a + b) • y.val
    have hv : Q2R N y.val v = 0 := by
      simp only [v, map_sub, map_add, map_smul, smul_eq_mul,
        (Q2R_isSymm N).eq y.val x.val, y.property.1, a, b]
      ring
    convert tangent_nonpos y v hv using 1
    simp only [v, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, (Q2R_isSymm N).eq y.val x.val,
      (Q2R_isSymm N).eq z.val y.val, (Q2R_isSymm N).eq z.val x.val,
      x.property.1, y.property.1, z.property.1, a, b, c]
    ring
  have hsq : (c - a * b) ^ 2 ≤ (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith only [ha]), Real.sq_sqrt (by nlinarith only [hb])]
    have h := discrim_le_zero_of_nonpos hquad
    unfold discrim at h
    linarith only [h]
  have hbound := (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))
  have hcosh : Real.cosh (distance x z) ≤ Real.cosh (distance x y + distance y z) := by
    change Real.cosh (Real.arcosh c) ≤ Real.cosh (Real.arcosh a + Real.arcosh b)
    rw [Real.cosh_add, Real.cosh_arcosh hc, Real.cosh_arcosh ha, Real.cosh_arcosh hb,
      Real.sinh_arcosh ha, Real.sinh_arcosh hb]
    linarith only [hbound]
  simpa only [abs_of_nonneg (distance_nonneg x z),
    abs_of_nonneg (add_nonneg (distance_nonneg x y) (distance_nonneg y z))] using
      Real.cosh_le_cosh.mp hcosh

private theorem continuous_pair : Continuous (fun q : HatR N × HatR N => Q2R N q.1 q.2) := by
  simp only [Q2R_apply]
  fun_prop

theorem continuous_distance : Continuous (fun q : Sheet N × Sheet N => distance q.1 q.2) :=
  Real.continuousOn_arcosh.comp_continuous
    (continuous_pair.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) (fun q => one_le_pair q.1 q.2)

/-- Points of a linear section, with their induced hyperbolic distance. -/
@[ext] structure SectionPoint (V : Submodule ℝ (HatR N)) where
  point : Upper N
  mem_slice : point ∈ slice V

instance (V : Submodule ℝ (HatR N)) : MetricSpace (SectionPoint V) where
  dist x y := upperDistance x.point y.point
  dist_self _ := (distance_eq_zero _ _).mpr rfl
  dist_comm _ _ := distance_comm _ _
  dist_triangle _ _ _ := distance_triangle _ _ _
  eq_of_dist_eq_zero h := SectionPoint.ext ((chart N).injective ((distance_eq_zero _ _).mp h))

theorem section_dist {V : Submodule ℝ (HatR N)} (x y : SectionPoint V) :
    dist x y = upperDistance x.point y.point := rfl

/-- Truncating the future sheet at a bounded time coordinate gives a compact
set in the ordinary ambient topology. -/
private theorem compact_truncation (V : Submodule ℝ (HatR N)) (C : ℝ) :
    IsCompact {x : Sheet N | x.val ∈ V ∧ x.val.1 + x.val.2.2 ≤ C} := by
  let S : Set (HatR N) :=
    {v | Q2R N v v = 1 ∧ 0 ≤ v.2.2 ∧ v ∈ V ∧ v.1 + v.2.2 ≤ C}
  have hs : IsClosed S :=
    (isClosed_eq (continuous_pair.comp (continuous_id.prodMk continuous_id)) continuous_const).inter
      ((isClosed_le continuous_const continuous_snd.snd).inter
        (V.closed_of_finiteDimensional.inter
          (isClosed_le (continuous_fst.add continuous_snd.snd) continuous_const)))
  have hpos (v : HatR N) (hv : v ∈ S) : 0 < v.1 ∧ 0 < v.2.2 := by
    have he := hv.1
    rw [Q2R_apply, real_inner_self_eq_norm_sq] at he
    have hp : 0 < v.1 * v.2.2 := by nlinarith only [he, sq_nonneg ‖v.2.1‖]
    exact (mul_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_ge hv.2.1) h.2)
  have hb : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : HatR N)]
    refine ⟨C, fun v hv => ?_⟩
    obtain ⟨hs₀, ht₀⟩ := hpos v hv
    have he := hv.1
    have hle := hv.2.2.2
    rw [Q2R_apply, real_inner_self_eq_norm_sq] at he
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def,
      Real.norm_of_nonneg hs₀.le, Real.norm_of_nonneg ht₀.le]
    refine max_le (by linarith) (max_le ?_ (by linarith))
    apply le_trans _ hle
    nlinarith [sq_nonneg (v.1 - v.2.2), norm_nonneg v.2.1]
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : Sheet N → HatR N) ''
      {x : Sheet N | x.val ∈ V ∧ x.val.1 + x.val.2.2 ≤ C} = S := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property.1, x.property.2.le, hx⟩
    · intro hv
      exact ⟨⟨v, hv.1, (hpos v hv).2⟩, hv.2.2, rfl⟩
  exact himg.symm ▸ Metric.isCompact_of_isClosed_isBounded hs hb

private def origin (N : ℕ) : Sheet N :=
  ⟨(1, 0, 1), by simp [Q2R_apply], zero_lt_one⟩

private theorem origin_bound (x : Sheet N) (R : ℝ) (h : distance (origin N) x ≤ R) :
    x.val.1 + x.val.2.2 ≤ 2 * Real.cosh R := by
  have hn := distance_nonneg (origin N) x
  have hc : Real.cosh (distance (origin N) x) ≤ Real.cosh R :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hn, abs_of_nonneg (hn.trans h)])
  rw [distance, Real.cosh_arcosh (one_le_pair _ _), Q2R_apply] at hc
  simp only [origin, inner_zero_left] at hc
  linarith

instance (V : Submodule ℝ (HatR N)) : ProperSpace (SectionPoint V) where
  isCompact_closedBall p R := by
    let C := 2 * Real.cosh (distance (origin N) (chart N p.point) + R)
    let K : Set (Sheet N) := {x | x.val ∈ V ∧ x.val.1 + x.val.2.2 ≤ C}
    have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_truncation V C)
    let f : K → SectionPoint V := fun x =>
      ⟨(chart N).symm x.val, by
        change (chart N ((chart N).symm x.val)).val ∈ V
        rw [Equiv.apply_symm_apply]
        exact x.property.1⟩
    have hf : Continuous f := by
      apply continuous_iff_continuous_dist.mpr
      simp only [section_dist, f, upperDistance, Equiv.apply_symm_apply]
      exact continuous_distance.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    apply (isCompact_range hf).of_isClosed_subset Metric.isClosed_closedBall
    intro q hq
    have hle : distance (chart N p.point) (chart N q.point) ≤ R := by
      change dist p q ≤ R
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hq
    have hbound := (distance_triangle (origin N) (chart N p.point) (chart N q.point)).trans
      (add_le_add_right hle _)
    refine ⟨⟨chart N q.point, q.mem_slice, origin_bound _ _ hbound⟩, ?_⟩
    exact SectionPoint.ext ((chart N).symm_apply_apply _)

/-- In particular both orbit sections are complete for the upper half-space distance. -/
theorem section_complete (V : Submodule ℝ (HatR N)) : CompleteSpace (SectionPoint V) :=
  inferInstance

end HGM.Lorentzian.HalfSpace
