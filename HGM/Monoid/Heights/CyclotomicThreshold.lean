import HGM.Monoid.Heights.Construction

/-! # The explicit thin-family threshold and its degree bound

The functions are the manuscript's actual `D(p,q)`, `R(p,q)`, and
`τ(p,q)`.  Their upper bound uses the actual spectral height, including
the refined range-one case.
-/

noncomputable section
open Polynomial

namespace HGM.Height

private theorem angleSum_count_bounds {α : Type*} (angle : α → ℝ)
    (direction : α → Bool) (w : List α) (x : ℝ) :
    -((w.filter fun a => !(direction a)).length : ℤ) ≤ angleSum angle direction w x ∧
      angleSum angle direction w x ≤ ((w.filter direction).length : ℤ) := by
  induction w with
  | nil => simp [angleSum]
  | cons a w ih =>
    cases hd : direction a <;> by_cases hx : angle a ≤ x <;>
      simp [angleSum_cons, increment, hd, hx] at * <;> omega

/-- The root-word color counts are exactly the half degrees of the two
defects, including multiplicities. -/
theorem rootWord_degree_counts (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    let n := UnitCircle.angleMultiplicity T.p hp
    let m := UnitCircle.angleMultiplicity T.q hq
    let w := rootWord n m
    T.p.poly.natDegree = 2 * (w.filter (rootDirection n)).length ∧
      T.q.poly.natDegree = 2 * (w.filter fun a => !(rootDirection n a)).length := by
  dsimp only
  let n := UnitCircle.angleMultiplicity T.p hp
  let m := UnitCircle.angleMultiplicity T.q hq
  have hd := defect_angleMultiplicity_disjoint T hp hq
  have hP := congrArg Multiset.card (rootWord_up_multiset n m hd)
  have hQ := congrArg Multiset.card (rootWord_down_multiset n m hd)
  simp only [Multiset.coe_card, Finsupp.card_toMultiset] at hP hQ
  constructor
  · rw [UnitCircle.angleMultiplicity_factorization T.p hp,
      FunctionGroup.defectProduct_natDegree]
    exact congrArg (fun l : ℕ => 2*l) hP.symm
  · rw [UnitCircle.angleMultiplicity_factorization T.q hq,
      FunctionGroup.defectProduct_natDegree]
    exact congrArg (fun l : ℕ => 2*l) hQ.symm

/-- `H⁺ ≤ deg p/2` and `H⁻ ≤ deg q/2`, proved for the actual height. -/
theorem height_degree_bounds (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    2 * (UnitCircle.tripleData T hp hq).height.upper ≤ T.p.poly.natDegree ∧
      -2 * (UnitCircle.tripleData T hp hq).height.lower ≤ T.q.poly.natDegree := by
  let n := UnitCircle.angleMultiplicity T.p hp
  let m := UnitCircle.angleMultiplicity T.q hq
  let w := rootWord n m
  have hd := defect_angleMultiplicity_disjoint T hp hq
  have hcounts := rootWord_degree_counts T hp hq
  have hb (x : ℝ) := angleSum_count_bounds Subtype.val (rootDirection n) w x
  have he (x : ℝ) : (UnitCircle.tripleData T hp hq).height x =
      angleSum Subtype.val (rootDirection n) w x :=
    data_height_eq_angleSum _ n m hd rfl x
  obtain ⟨xu,hxu⟩ := (UnitCircle.tripleData T hp hq).height.exists_upper
  obtain ⟨xl,hxl⟩ := (UnitCircle.tripleData T hp hq).height.exists_lower
  have hu := (hb xu).2
  have hl := (hb xl).1
  rw [← he xu,hxu] at hu
  rw [← he xl,hxl] at hl
  have hPcast : (T.p.poly.natDegree : ℤ) =
      2*((w.filter (rootDirection n)).length : ℤ) := by exact_mod_cast hcounts.1
  have hQcast : (T.q.poly.natDegree : ℤ) =
      2*((w.filter fun a => !(rootDirection n a)).length : ℤ) := by exact_mod_cast hcounts.2
  constructor
  · rw [hPcast]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · rw [hQcast]
    calc
      -2 * (UnitCircle.tripleData T hp hq).height.lower =
          2 * (-(UnitCircle.tripleData T hp hq).height.lower) := by ring
      _ ≤ 2*((w.filter fun a => !(rootDirection n a)).length : ℤ) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_neg] using neg_le_neg hl) (by norm_num)

/-- The final height is half the difference of the defect degrees. -/
theorem height_final_degree_balance (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    2 * (UnitCircle.tripleData T hp hq).height Real.pi =
      (T.p.poly.natDegree : ℤ) - T.q.poly.natDegree := by
  have h := (UnitCircle.tripleData T hp hq).balance_height
  have hpdeg := T.kappa1_add_degree
  have hqdeg := T.kappa2_add_degree
  simp only [UnitCircle.tripleData_kappa1, UnitCircle.tripleData_kappa2] at h
  omega

end HGM.Height

namespace HGM.Triple

/-- The manuscript's block dimension `D(p,q)`. -/
def heightDimension (T : HGM.Triple) (hp : UnitCircle.UnitCircleRoots T.p.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) : ℤ := (UnitCircle.tripleData T hp hq).threshold

/-- The manuscript's height range `R(p,q)`. -/
def heightRange (T : HGM.Triple) (hp : UnitCircle.UnitCircleRoots T.p.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) : ℤ :=
  (UnitCircle.tripleData T hp hq).height.upper - (UnitCircle.tripleData T hp hq).height.lower

/-- The exact threshold of `thm:B` (b), including the empty pair. -/
def thinThreshold (T : HGM.Triple) (hp : UnitCircle.UnitCircleRoots T.p.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) : ℤ :=
  max 4 (T.heightDimension hp hq + if T.heightRange hp hq = 1 then 1 else 0)

theorem four_le_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    4 ≤ T.thinThreshold hp hq := le_max_left _ _

/-- The degree-only threshold bound, in its exact half-degree integer form. -/
theorem thinThreshold_le_degree_halves (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (mp mq : ℕ) (hmp : T.p.poly.natDegree = mp+mp) (hmq : T.q.poly.natDegree = mq+mq) :
    T.thinThreshold hp hq ≤ max 4 (3 * ((mp : ℤ)+mq)) := by
  let a := UnitCircle.tripleData T hp hq
  have hzero := a.height_zero
  have hlu := a.height.lower_le_value 0
  have huu := a.height.value_le_upper 0
  rw [hzero] at hlu huu
  have hbounds := Height.height_degree_bounds T hp hq
  have hfinal := Height.height_final_degree_balance T hp hq
  have hfl := a.height.lower_le_value Real.pi
  have hfu := a.height.value_le_upper Real.pi
  have hD : T.heightDimension hp hq =
      (T.p.poly.natDegree : ℤ) + a.height.upper - 3*a.height.lower := by
    unfold heightDimension FunctionGroup.Data.threshold
    rw [UnitCircle.tripleData_p]
  have hu : a.height.upper ≤ mp := by dsimp only [a] at *; omega
  have hl : -(a.height.lower) ≤ mq := by dsimp only [a] at *; omega
  by_cases hr : T.heightRange hp hq = 1
  · have hr' : a.height.upper - a.height.lower = 1 := hr
    have hcases : (a.height.upper = 1 ∧ a.height.lower = 0) ∨
        (a.height.upper = 0 ∧ a.height.lower = -1) := by omega
    have hsmall : T.heightDimension hp hq + 1 ≤ max 4 (3*((mp : ℤ)+mq)) := by
      rcases hcases with ⟨hup,hlo⟩ | ⟨hup,hlo⟩
      · by_cases hmq0 : mq = 0
        · have hfinal' : a.height Real.pi ≤ 1 := by omega
          have hmp1 : mp ≤ 1 := by dsimp only [a] at *; omega
          exact (by omega : T.heightDimension hp hq+1 ≤ 4).trans (le_max_left _ _)
        · exact (by omega : T.heightDimension hp hq+1 ≤ 3*((mp : ℤ)+mq)).trans
            (le_max_right _ _)
      · by_cases hmp0 : mp = 0
        · exact (by omega : T.heightDimension hp hq+1 ≤ 4).trans (le_max_left _ _)
        · have hfinal' : a.height Real.pi ≤ 0 := by omega
          have hpq : mp ≤ mq := by dsimp only [a] at *; omega
          exact (by omega : T.heightDimension hp hq+1 ≤ 3*((mp : ℤ)+mq)).trans
            (le_max_right _ _)
    simpa only [thinThreshold, hr, if_true] using max_le (le_max_left _ _) hsmall
  · have hDle : T.heightDimension hp hq ≤ 3*((mp : ℤ)+mq) := by omega
    simpa only [thinThreshold, hr, if_false, add_zero] using max_le_max (le_refl 4) hDle

/-- The exact degree-only inequality in `thm:B` (b).  It does not require
the defects to be integral. -/
theorem thinThreshold_degree_bound (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    (T.thinThreshold hp hq : ℚ) ≤
      max 4 ((3 : ℚ)/2 * ((T.p.poly.natDegree : ℚ)+T.q.poly.natDegree)) := by
  obtain ⟨mp,hmp⟩ := T.p.even_degree
  obtain ⟨mq,hmq⟩ := T.q.even_degree
  have h := T.thinThreshold_le_degree_halves hp hq mp mq hmp hmq
  calc
    (T.thinThreshold hp hq : ℚ) ≤ max 4 (3*((mp : ℚ)+mq)) := by exact_mod_cast h
    _ = max 4 ((3 : ℚ)/2 * ((T.p.poly.natDegree : ℚ)+T.q.poly.natDegree)) := by
      congr 1
      rw [hmp,hmq]
      push_cast
      ring

/-- The unit-defect exception has exactly threshold four. -/
theorem thinThreshold_unit (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hP : T.p.poly = 1) (hQ : T.q.poly = 1) : T.thinThreshold hp hq = 4 := by
  have hb := T.thinThreshold_degree_bound hp hq
  rw [hP,hQ] at hb
  norm_num at hb
  have hlo := T.four_le_thinThreshold hp hq
  have hhi : T.thinThreshold hp hq ≤ 4 := by exact_mod_cast hb
  omega

end HGM.Triple
