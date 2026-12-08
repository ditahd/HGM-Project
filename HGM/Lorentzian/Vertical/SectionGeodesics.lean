import HGM.Lorentzian.Vertical.HalfSpace

/-!
# Geodesics of Lorentz sections (Theorem 8.2)

The unit future sheet has a unique constant-speed geodesic through two prescribed
points at times zero and one. Its formula lies in the linear span of those points
for every real time. The chart transports these results to upper half-space.
-/

noncomputable section

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ}

private theorem sinh_distance_ne {x y : Sheet N} (h : x ≠ y) :
    Real.sinh (distance x y) ≠ 0 := by
  apply ne_of_gt
  apply Real.sinh_pos_iff.mpr
  apply Real.arcosh_pos
  exact lt_of_le_of_ne (one_le_pair x y) (fun h' => h ((pair_eq_one_iff x y).mp h'.symm))

/-- Linear interpolation in a Lorentz plane by the hyperbolic functions.
It reduces to the constant point when the endpoints coincide. -/
private def line (x y : Sheet N) (t : ℝ) : HatR N :=
  let L := distance x y
  Real.cosh (t * L) • x.val +
    (Real.sinh (t * L) / Real.sinh L) • (y.val - Real.cosh L • x.val)

private theorem line_zero (x y : Sheet N) : line x y 0 = x.val := by
  simp [line]

private theorem line_one (x y : Sheet N) : line x y 1 = y.val := by
  by_cases h : x = y
  · subst y
    simp [line, distance, x.property.1]
  · simp [line, sinh_distance_ne h]

private theorem pair_line (x y : Sheet N) (s t : ℝ) :
    Q2R N (line x y s) (line x y t) = Real.cosh ((s - t) * distance x y) := by
  by_cases h : x = y
  · subst y
    simp [line, distance, x.property.1]
  let L := distance x y
  let v := y.val - Real.cosh L • x.val
  have hxy : Q2R N x.val y.val = Real.cosh L :=
    (Real.cosh_arcosh (one_le_pair x y)).symm
  have hxv : Q2R N x.val v = 0 := by
    simp [v, hxy, x.property.1]
  have hvx : Q2R N v x.val = 0 := (Q2R_isSymm N).eq _ _ |>.trans hxv
  have hvv : Q2R N v v = -Real.sinh L ^ 2 := by
    rw [show Q2R N v v = Q2R N v y.val - Real.cosh L * Q2R N v x.val by
      simp only [v, map_sub, map_smul, smul_eq_mul], hvx]
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, y.property.1, hxy, mul_zero, sub_zero]
    linarith [Real.cosh_sq_sub_sinh_sq L]
  change Q2R N (Real.cosh (s * L) • x.val + (Real.sinh (s * L) / Real.sinh L) • v)
    (Real.cosh (t * L) • x.val + (Real.sinh (t * L) / Real.sinh L) • v) =
    Real.cosh ((s - t) * L)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, x.property.1, hxv, hvx, hvv, sub_mul, Real.cosh_sub]
  have hn : Real.sinh L ≠ 0 := sinh_distance_ne h
  field_simp
  ring

private theorem line_unit (x y : Sheet N) (t : ℝ) :
    Q2R N (line x y t) (line x y t) = 1 := by
  simp [pair_line]

/-- A unit vector pairing positively with a future point lies on the same sheet. -/
private theorem future_of_pair_pos (x : Sheet N) (v : HatR N)
    (hv : Q2R N v v = 1) (h : 0 < Q2R N v x.val) : 0 < v.2.2 := by
  rcases lt_trichotomy v.2.2 0 with hneg | hzero | hpos
  · let w : Sheet N := ⟨-v, by simpa using hv, neg_pos.mpr hneg⟩
    have hw := one_le_pair w x
    change 1 ≤ Q2R N (-v) x.val at hw
    rw [map_neg, LinearMap.neg_apply] at hw
    linarith
  · rw [Q2R_apply, hzero, real_inner_self_eq_norm_sq] at hv
    nlinarith [sq_nonneg ‖v.2.1‖]
  · exact hpos

/-- The complete geodesic with endpoints at times zero and one. -/
def geodesic (x y : Sheet N) (t : ℝ) : Sheet N :=
  ⟨line x y t, line_unit x y t, future_of_pair_pos x _ (line_unit x y t) (by
    rw [← line_zero x y, pair_line]
    exact Real.cosh_pos _)⟩

@[simp] theorem geodesic_zero (x y : Sheet N) : geodesic x y 0 = x :=
  Subtype.ext (line_zero x y)

@[simp] theorem geodesic_one (x y : Sheet N) : geodesic x y 1 = y :=
  Subtype.ext (line_one x y)

theorem distance_geodesic (x y : Sheet N) (s t : ℝ) :
    distance (geodesic x y s) (geodesic x y t) = |s - t| * distance x y := by
  change Real.arcosh (Q2R N (line x y s) (line x y t)) = _
  rw [pair_line, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _), abs_mul,
    abs_of_nonneg (show 0 ≤ distance x y from Real.arcosh_nonneg (one_le_pair x y))]

theorem geodesic_mem (V : Submodule ℝ (HatR N)) {x y : Sheet N}
    (hx : x.val ∈ V) (hy : y.val ∈ V) (t : ℝ) : (geodesic x y t).val ∈ V :=
  V.add_mem (V.smul_mem _ hx) (V.smul_mem _ (V.sub_mem hy (V.smul_mem _ hx)))

/-- The distances from the endpoints characterize every point on the line.
The result applies to extensions beyond either endpoint as well as to segments. -/
theorem eq_geodesic_of_distances {x y z : Sheet N} {t : ℝ}
    (hx : distance x z = |t| * distance x y)
    (hy : distance y z = |1 - t| * distance x y) : z = geodesic x y t := by
  let w := geodesic x y t
  have hpair (v : Sheet N) (h : distance v z = distance v w) :
      Q2R N v.val z.val = Q2R N v.val w.val := by
    simpa only [distance, Real.cosh_arcosh (one_le_pair v z),
      Real.cosh_arcosh (one_le_pair v w)] using congrArg Real.cosh h
  have hxw := hpair x (hx.trans (by simpa [w] using (distance_geodesic x y 0 t).symm))
  have hyw := hpair y (hy.trans (by simpa [w] using (distance_geodesic x y 1 t).symm))
  symm
  apply (pair_eq_one_iff w z).mp
  calc
    Q2R N w.val z.val = Q2R N w.val w.val := by
      change Q2R N (line x y t) z.val = Q2R N (line x y t) w.val
      simp only [line, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, hxw, hyw]
    _ = 1 := w.property.1

/-- Constant-speed geodesics transported by the upper-half-space chart. -/
def upperGeodesic (x y : Upper N) (t : ℝ) : Upper N :=
  (chart N).symm (geodesic (chart N x) (chart N y) t)

@[simp] theorem chart_upperGeodesic (x y : Upper N) (t : ℝ) :
    chart N (upperGeodesic x y t) = geodesic (chart N x) (chart N y) t :=
  (chart N).apply_symm_apply _

@[simp] theorem upperGeodesic_zero (x y : Upper N) : upperGeodesic x y 0 = x := by
  simp [upperGeodesic]

@[simp] theorem upperGeodesic_one (x y : Upper N) : upperGeodesic x y 1 = y := by
  simp [upperGeodesic]

theorem upperDistance_upperGeodesic (x y : Upper N) (s t : ℝ) :
    upperDistance (upperGeodesic x y s) (upperGeodesic x y t) =
      |s - t| * upperDistance x y := by
  simp only [upperDistance, chart_upperGeodesic, distance_geodesic]

theorem eq_upperGeodesic_of_distances {x y z : Upper N} {t : ℝ}
    (hx : upperDistance x z = |t| * upperDistance x y)
    (hy : upperDistance y z = |1 - t| * upperDistance x y) : z = upperGeodesic x y t := by
  apply (chart N).injective
  rw [chart_upperGeodesic]
  exact eq_geodesic_of_distances hx hy

theorem upperGeodesic_mem (V : Submodule ℝ (HatR N)) {x y : Upper N}
    (hx : x ∈ slice V) (hy : y ∈ slice V) (t : ℝ) : upperGeodesic x y t ∈ slice V := by
  change (chart N (upperGeodesic x y t)).val ∈ V
  rw [chart_upperGeodesic]
  exact geodesic_mem V hx hy t

/-- The ambient geodesic exists on the whole real line and is unique. -/
theorem existsUnique_upperGeodesic (x y : Upper N) :
    ∃! γ : ℝ → Upper N, γ 0 = x ∧ γ 1 = y ∧
      ∀ s t, upperDistance (γ s) (γ t) = |s - t| * upperDistance x y := by
  refine ⟨upperGeodesic x y, ⟨upperGeodesic_zero _ _, upperGeodesic_one _ _,
    upperDistance_upperGeodesic _ _⟩, ?_⟩
  rintro γ ⟨h₀, h₁, hd⟩
  funext t
  exact eq_upperGeodesic_of_distances (by simpa [h₀] using hd 0 t) (by simpa [h₁] using hd 1 t)

/-- Total geodesy of every linear section. Any ambient constant-speed line
through two points of the section stays inside it at every real time. -/
theorem slice_totally_geodesic (V : Submodule ℝ (HatR N)) (γ : ℝ → Upper N)
    (hγ : ∀ s t, upperDistance (γ s) (γ t) = |s - t| * upperDistance (γ 0) (γ 1))
    (h₀ : γ 0 ∈ slice V) (h₁ : γ 1 ∈ slice V) (t : ℝ) : γ t ∈ slice V := by
  have he : γ t = upperGeodesic (γ 0) (γ 1) t :=
    eq_upperGeodesic_of_distances (by simpa using hγ 0 t) (hγ 1 t)
  rw [he]
  exact upperGeodesic_mem V h₀ h₁ t

end HGM.Lorentzian.HalfSpace
