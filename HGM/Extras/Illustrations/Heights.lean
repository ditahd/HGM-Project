import HGM.Extras.Illustrations.Products
import HGM.Monoid.Heights.Construction
import HGM.Monoid.Heights.LowerBound

/-!
# Exact height walk of the nonseed illustration

The five letters below are recovered from the actual defects of the triple
`IllustrationProducts.T`.  Their level chains recover the displayed factors
`C`, `B`, and `D`, and the generic block lower bound proves optimality of
its total dimension eleven among block products with these defects.
-/

noncomputable section

namespace HGM.IllustrationHeights

open Polynomial FunctionGroup Height IllustrationProducts

/-- Exponent data of the actual dimension-eleven illustrated triple. -/
def dataT : Data := UnitCircle.tripleData T T_unitCircleRoots.1 T_unitCircleRoots.2

/-- Its signed angles are recovered from the coprime polynomial defects. -/
theorem dataT_angles : dataT.angles = UnitCircle.angleCast redT - UnitCircle.angleCast blue := by
  change UnitCircle.angleCast (UnitCircle.angleMultiplicity T.p _) -
    UnitCircle.angleCast (UnitCircle.angleMultiplicity T.q _) = _
  rw [T_angle_multiplicities.1, T_angle_multiplicities.2]

theorem red_blue_disjoint : DisjointMultiplicities redT blue := by
  have h := defect_angleMultiplicity_disjoint T T_unitCircleRoots.1 T_unitCircleRoots.2
  rwa [T_angle_multiplicities.1, T_angle_multiplicities.2] at h

private theorem angles_distinct : pi4 ≠ pi3 ∧ pi4 ≠ pi2 ∧ pi4 ≠ twoPi3 ∧
    pi4 ≠ threePi4 ∧ pi3 ≠ pi2 ∧ pi3 ≠ twoPi3 ∧ pi3 ≠ threePi4 ∧
    pi2 ≠ twoPi3 ∧ pi2 ≠ threePi4 ∧ twoPi3 ≠ threePi4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro he; have hv := congrArg Subtype.val he
  all_goals simp only [pi4_val, pi3_val, pi2_val, twoPi3_val, threePi4_val] at hv
  all_goals linarith [Real.pi_pos]

private theorem all_directions : rootDirection redT pi4 = false ∧
    rootDirection redT pi3 = true ∧ rootDirection redT pi2 = true ∧
    rootDirection redT twoPi3 = true ∧ rootDirection redT threePi4 = false := by
  rcases angles_distinct with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  simp [rootDirection, redT, h1, h2, h3, h5, h6, h8, h5.symm, h6.symm,
    h7.symm, h8.symm, h9.symm, h10.symm]

@[simp] theorem direction_pi4 : rootDirection redT pi4 = false := all_directions.1
@[simp] theorem direction_pi3 : rootDirection redT pi3 = true := all_directions.2.1
@[simp] theorem direction_pi2 : rootDirection redT pi2 = true := all_directions.2.2.1
@[simp] theorem direction_twoPi3 : rootDirection redT twoPi3 = true := all_directions.2.2.2.1
@[simp] theorem direction_threePi4 : rootDirection redT threePi4 = false := all_directions.2.2.2.2

/-- The joint sorted root word is obtained from the actual angle multiplicities. -/
theorem T_rootWord : rootWord redT blue = [pi4, pi3, pi2, twoPi3, threePi4] := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact rootWord_sorted redT blue
  · simp [List.pairwise_cons]
    repeat' constructor
    all_goals change (_ : ℝ) ≤ _
    all_goals dsimp [pi4, pi3, pi2, twoPi3, threePi4]
    all_goals linarith [Real.pi_pos]
  · apply Multiset.coe_eq_coe.mp
    rw [rootWord_multiset]
    simp only [redT, blue, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul]
    change (({pi3} : Multiset Angle) + {pi2} + {twoPi3}) + ({pi4} + {threePi4}) =
      ({pi4} : Multiset Angle) + ({pi3} + ({pi2} + ({twoPi3} + {threePi4})))
    simp only [add_assoc, add_left_comm, add_comm]

/-- The exact colors `baaab` of the illustrated polynomial roots. -/
theorem T_colors : (rootWord redT blue).map (rootDirection redT) =
    [false, true, true, true, false] := by simp [T_rootWord]

/-- The prefix heights, including the initial height zero. -/
theorem T_prefix_heights : (rootWord redT blue).scanl (next (rootDirection redT)) 0 =
    [0, -1, 0, 1, 2, 1] := by
  simp [T_rootWord, next, increment]

/-- The height function of the actual triple is its cumulative signed root count. -/
theorem T_height (x : ℝ) : dataT.height x =
    -(if Real.pi / 4 ≤ x then 1 else 0) +
      (if Real.pi / 3 ≤ x then 1 else 0) +
      (if Real.pi / 2 ≤ x then 1 else 0) +
      (if 2 * Real.pi / 3 ≤ x then 1 else 0) -
      (if 3 * Real.pi / 4 ≤ x then 1 else 0) := by
  rw [data_height_eq_angleSum dataT redT blue red_blue_disjoint dataT_angles,
    T_rootWord]
  simp only [angleSum_cons, angleSum_nil, direction_pi4, direction_pi3, direction_pi2,
    direction_twoPi3, direction_threePi4, pi4_val, pi3_val, pi2_val, twoPi3_val,
    threePi4_val, increment, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> omega

/-- The six intervals and their exact right-continuous cumulative heights. -/
theorem T_height_intervals (x : ℝ) :
    (x < Real.pi / 4 → dataT.height x = 0) ∧
    (Real.pi / 4 ≤ x → x < Real.pi / 3 → dataT.height x = -1) ∧
    (Real.pi / 3 ≤ x → x < Real.pi / 2 → dataT.height x = 0) ∧
    (Real.pi / 2 ≤ x → x < 2 * Real.pi / 3 → dataT.height x = 1) ∧
    (2 * Real.pi / 3 ≤ x → x < 3 * Real.pi / 4 → dataT.height x = 2) ∧
    (3 * Real.pi / 4 ≤ x → dataT.height x = 1) := by
  rw [T_height]
  constructor
  · intro hx
    simp only [if_neg (by linarith [Real.pi_pos] : ¬ Real.pi / 4 ≤ x),
      if_neg (by linarith [Real.pi_pos] : ¬ Real.pi / 3 ≤ x),
      if_neg (by linarith [Real.pi_pos] : ¬ Real.pi / 2 ≤ x),
      if_neg (by linarith [Real.pi_pos] : ¬ 2 * Real.pi / 3 ≤ x),
      if_neg (by linarith [Real.pi_pos] : ¬ 3 * Real.pi / 4 ≤ x)]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hx
    all_goals try intro hy
    all_goals split_ifs <;> try omega
    all_goals linarith [Real.pi_pos]

/-- The true profile extrema are `H⁺=2` and `H⁻=1`. -/
theorem T_height_extrema : dataT.height.upper = 2 ∧ dataT.height.lower = -1 := by
  rw [data_height_upper dataT redT blue red_blue_disjoint dataT_angles,
    data_height_lower dataT redT blue red_blue_disjoint dataT_angles, T_rootWord]
  norm_num [high, low, next, increment]

/-- There are exactly three integer edges, representing half-levels `-1/2,1/2,3/2`. -/
theorem T_chainEdges : chainEdges (rootDirection redT) (rootWord redT blue) =
    {-1, 0, 1} := by
  ext k
  rw [chainEdges, T_rootWord]
  norm_num [low, high, next, increment, Finset.mem_Ico]
  omega

/-- The three nonempty crossing chains are exactly the three displayed factors. -/
theorem T_chain_count : (chainEdges (rootDirection redT) (rootWord redT blue)).card = 3 := by
  rw [T_chainEdges]
  norm_num

theorem T_range : dataT.height.upper - dataT.height.lower = 3 := by
  rw [T_height_extrema.1, T_height_extrema.2]
  norm_num

/-- The numerator degree in the actual defect triple is six. -/
theorem T_numerator_degree : T.p.poly.natDegree = 6 := by
  have h := T.kappa1_add_degree
  rw [codefects_T.1] at h
  change 5 + T.p.poly.natDegree = 11 at h
  omega

/-- The exact block threshold computed from the actual triple is eleven. -/
theorem T_threshold : dataT.threshold = 11 := by
  have hp : dataT.p = T.p.poly := UnitCircle.tripleData_p T _ _
  rw [Data.threshold, hp, T_numerator_degree,
    T_height_extrema.1, T_height_extrema.2]
  norm_num

/-- The displayed triple attains its block threshold. -/
theorem T_cost : dataT.psi = 0 := by
  rw [Data.psi_eq_threshold_sub_dimension, T_threshold]
  have hd : dataT.dimension = 11 := UnitCircle.tripleData_dimension T _ _
  rw [hd]
  norm_num

/-- The downward-then-upward chain crossing the half-level `-1/2`. -/
theorem T_crossings_neg_one : crossings (rootDirection redT) (-1) 0
    (rootWord redT blue) = [pi4, pi3] := by
  norm_num [T_rootWord, crossings, edge, next, increment]

/-- The upward chain crossing the half-level `1/2`. -/
theorem T_crossings_zero : crossings (rootDirection redT) 0 0
    (rootWord redT blue) = [pi2] := by
  norm_num [T_rootWord, crossings, edge, next, increment]

/-- The upward-then-downward chain crossing the half-level `3/2`. -/
theorem T_crossings_one : crossings (rootDirection redT) 1 0
    (rootWord redT blue) = [twoPi3, threePi4] := by
  norm_num [T_rootWord, crossings, edge, next, increment]

/-- Endpoint completion of the three actual crossing chains. -/
theorem T_completed_chains :
    complete false ((crossings (rootDirection redT) (-1) 0
      (rootWord redT blue)).map Subtype.val) =
      [(0, Real.pi / 4), (Real.pi / 3, Real.pi)] ∧
    complete true ((crossings (rootDirection redT) 0 0
      (rootWord redT blue)).map Subtype.val) = [(Real.pi / 2, Real.pi)] ∧
    complete true ((crossings (rootDirection redT) 1 0
      (rootWord redT blue)).map Subtype.val) = [(2 * Real.pi / 3, 3 * Real.pi / 4)] := by
  rw [T_crossings_neg_one, T_crossings_zero, T_crossings_one]
  exact ⟨rfl, rfl, rfl⟩

/-- The completed negative-level chain is the actual factor `C`. -/
theorem T_chain_C (hk : (-1 : ℤ) ∈ chainEdges (rootDirection redT) (rootWord redT blue)) :
    (rootWordBlock redT blue (-1) hk).toTriple = C := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_p, rootWordBlock_p_poly, interiorWord_up_product]
    simp only [show decide ((0 : ℤ) ≤ -1) = false by decide]
    rw [T_completed_chains.1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [if_true, one_mul]
    change (if Real.pi / 3 = 0 then 1 else Blocks.rootQuadratic (Real.pi / 3)) = phi6.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_q, rootWordBlock_q_poly, interiorWord_down_product]
    simp only [show decide ((0 : ℤ) ≤ -1) = false by decide]
    rw [T_completed_chains.1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [if_true, mul_one]
    change (if Real.pi / 4 = Real.pi then 1 else Blocks.rootQuadratic (Real.pi / 4)) = phi8minus.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · rw [Blocks.AngleBlock.toTriple_dim]
    simp only [show decide ((0 : ℤ) ≤ -1) = false by decide]
    rw [T_completed_chains.1]
    rfl

/-- The completed middle chain is the actual factor `B`. -/
theorem T_chain_B (hk : (0 : ℤ) ∈ chainEdges (rootDirection redT) (rootWord redT blue)) :
    (rootWordBlock redT blue 0 hk).toTriple = B := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_p, rootWordBlock_p_poly, interiorWord_up_product]
    simp only [show decide ((0 : ℤ) ≤ 0) = true by decide]
    rw [T_completed_chains.2.1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change (if Real.pi / 2 = 0 then 1 else Blocks.rootQuadratic (Real.pi / 2)) = phi4.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_q, rootWordBlock_q_poly, interiorWord_down_product]
    simp only [show decide ((0 : ℤ) ≤ 0) = true by decide]
    rw [T_completed_chains.2.1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [if_true]
    rfl
  · rw [Blocks.AngleBlock.toTriple_dim]
    simp only [show decide ((0 : ℤ) ≤ 0) = true by decide]
    rw [T_completed_chains.2.1]
    rfl

/-- The completed upper chain is the actual factor `D`. -/
theorem T_chain_D (hk : (1 : ℤ) ∈ chainEdges (rootDirection redT) (rootWord redT blue)) :
    (rootWordBlock redT blue 1 hk).toTriple = D := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_p, rootWordBlock_p_poly, interiorWord_up_product]
    simp only [show decide ((0 : ℤ) ≤ 1) = true by decide]
    rw [T_completed_chains.2.2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change (if 2 * Real.pi / 3 = 0 then 1 else
      Blocks.rootQuadratic (2 * Real.pi / 3)) = phi3.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_q, rootWordBlock_q_poly, interiorWord_down_product]
    simp only [show decide ((0 : ℤ) ≤ 1) = true by decide]
    rw [T_completed_chains.2.2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    change (if 3 * Real.pi / 4 = Real.pi then 1 else
      Blocks.rootQuadratic (3 * Real.pi / 4)) = phi8plus.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · rw [Blocks.AngleBlock.toTriple_dim]
    simp only [show decide ((0 : ℤ) ≤ 1) = true by decide]
    rw [T_completed_chains.2.2]
    rfl

/-- The three genuine crossing factors have dimensions `5,3,3`. -/
theorem T_chain_dimensions :
    (rootWordBlock redT blue (-1) (by rw [T_chainEdges]; simp)).toTriple.d = 5 ∧
    (rootWordBlock redT blue 0 (by rw [T_chainEdges]; simp)).toTriple.d = 3 ∧
    (rootWordBlock redT blue 1 (by rw [T_chainEdges]; simp)).toTriple.d = 3 := by
  rw [T_chain_C, T_chain_B, T_chain_D]
  exact ⟨rfl, rfl, rfl⟩

/-- These exact three chains give the no-cancellation, dimension-eleven product. -/
theorem T_chain_factorization :
    (C.product B).product D = T ∧
    ((C.product B).cancellation D).poly = 1 ∧
    (C.cancellation B).poly = 1 ∧
    [C.d, B.d, D.d] = [5, 3, 3] ∧ C.d + B.d + D.d = 11 := by
  refine ⟨C_product_B_product_D, ?_, ?_, rfl, rfl⟩
  · exact C_B_D_no_cancellation.2
  · exact C_B_D_no_cancellation.1

/-- A concrete three-block witness attaining total dimension eleven. -/
theorem T_block_factorization :
    (∀ U ∈ [C, B, D], Blocks.IsHyperbolicBlock U) ∧
    ([C, B, D].map HGM.Triple.W).prod = T.W ∧
    ([C, B, D].map HGM.Triple.d).sum = 11 ∧ [C, B, D].length = 3 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl
    · exact C_isHyperbolicBlock
    · exact B_isHyperbolicBlock
    · exact D_isHyperbolicBlock
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc]
    exact C_B_D_functions

/-- Any triple with the illustrated defects has the same actual block threshold. -/
theorem threshold_of_same_defects (U : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots U.p.poly) (hq : UnitCircle.UnitCircleRoots U.q.poly)
    (hUp : U.p = T.p) (hUq : U.q = T.q) :
    (UnitCircle.tripleData U hp hq).threshold = 11 := by
  have hn : UnitCircle.angleMultiplicity U.p hp = redT := by
    simpa only [hUp] using T_angle_multiplicities.1
  have hm : UnitCircle.angleMultiplicity U.q hq = blue := by
    simpa only [hUq] using T_angle_multiplicities.2
  rw [tripleData_threshold_eq_word, hn, hm, hUp, T_numerator_degree, T_rootWord]
  norm_num [high, low, next, increment]

/-- Every block-function product, with any nonnegative lift and these actual
polynomial defects, has dimension at least eleven. -/
theorem T_optimal_block_dimension (ts : List HGM.Triple)
    (hblock : ∀ U ∈ ts, Blocks.IsHyperbolicBlock U)
    (k : ℤ) (hk : 0 ≤ k) (U : HGM.Triple) (hUp : U.p = T.p) (hUq : U.q = T.q)
    (hW : U.W = (ts.map HGM.Triple.W).prod * HGM.Triple.L ^ k) :
    11 ≤ U.d := by
  obtain ⟨hp, hq, hbound⟩ := lower_bound_blocks ts hblock k hk U hW
  rw [threshold_of_same_defects U hp hq hUp hUq] at hbound
  exact_mod_cast hbound

end HGM.IllustrationHeights
