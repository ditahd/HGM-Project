import HGM.Extras.BelowThreshold.Data
import HGM.Monoid.Heights.CyclotomicThreshold

/-! # Exact comparison with the paper's block threshold -/

noncomputable section
namespace HGM.Extras.BelowThreshold

open Polynomial

private theorem numerator_degree : triple.p.poly.natDegree = 0 := by
  change (1 : ℝ[X]).natDegree = 0
  norm_num

theorem height_extrema :
    (UnitCircle.tripleData triple triple_unitCircle.1 triple_unitCircle.2).height.upper = 0 ∧
      (UnitCircle.tripleData triple triple_unitCircle.1 triple_unitCircle.2).height.lower = -2 := by
  let a := UnitCircle.tripleData triple triple_unitCircle.1 triple_unitCircle.2
  have hq : triple.q.poly.natDegree = 4 := denominator_degree
  have hb := Height.height_degree_bounds triple triple_unitCircle.1 triple_unitCircle.2
  have hf := Height.height_final_degree_balance triple triple_unitCircle.1 triple_unitCircle.2
  rw [numerator_degree, hq] at hb hf
  have hz := a.height_zero
  have hu := a.height.value_le_upper 0
  have hl := a.height.lower_le_value Real.pi
  rw [hz] at hu
  change 2*a.height.upper ≤ (0 : ℤ) ∧ -2*a.height.lower ≤ 4 at hb
  change 2*a.height Real.pi = (0 : ℤ)-4 at hf
  change a.height.upper = 0 ∧ a.height.lower = -2
  omega

theorem block_dimension :
    triple.heightDimension triple_unitCircle.1 triple_unitCircle.2 = 6 := by
  unfold HGM.Triple.heightDimension FunctionGroup.Data.threshold
  rw [UnitCircle.tripleData_p, numerator_degree, height_extrema.1, height_extrema.2]
  norm_num

theorem height_range : triple.heightRange triple_unitCircle.1 triple_unitCircle.2 = 2 := by
  unfold HGM.Triple.heightRange
  rw [height_extrema.1, height_extrema.2]
  norm_num

theorem block_threshold : triple.thinThreshold triple_unitCircle.1 triple_unitCircle.2 = 6 := by
  rw [HGM.Triple.thinThreshold, block_dimension, height_range]
  norm_num

theorem below_block_threshold :
    (triple.d : ℤ) < triple.thinThreshold triple_unitCircle.1 triple_unitCircle.2 := by
  rw [triple_d, block_threshold]
  norm_num

end HGM.Extras.BelowThreshold
