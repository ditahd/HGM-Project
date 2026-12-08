import HGM.Monoid.Heights.BlockHeightCost
import HGM.Monoid.Heights.Group

/-! The lower-bound argument for products of actual hyperbolic block functions. -/

noncomputable section

namespace HGM.Height
open FunctionGroup

private theorem data_function_mul (a b : Data) :
    (a * b).function = a.function * b.function := by
  change (Data.mul a b).function = _
  exact Data.function_mul a b

/-- Nonnegative endpoint exponents already force unit-circle defects for any
spectral triple representing the function. A common lift gives positive
endpoint exponents, so this includes a product with no blocks and lift zero. -/
theorem unitCircleRoots_of_data_function (a : Data)
    (h1 : 0 ≤ a.kappa1) (h2 : 0 ≤ a.kappa2) (T : HGM.Triple)
    (hW : T.W = a.function) :
    UnitCircle.UnitCircleRoots T.p.poly ∧ UnitCircle.UnitCircleRoots T.q.poly := by
  let c := a * Data.L
  have hc1 : 1 ≤ c.kappa1 := by change 1 ≤ a.kappa1 + 1; omega
  have hc2 : 1 ≤ c.kappa2 := by change 1 ≤ a.kappa2 + 1; omega
  have hcW : T.lift.W = c.function := by
    rw [HGM.Triple.lift_W, hW]
    change HGM.Triple.L * a.function = (a * Data.L).function
    rw [data_function_mul, Data.function_L]
    exact mul_comm _ _
  have heq := Data.eq_toTriple_of_W_eq c hc1 hc2 T.lift hcW
  have hroots := UnitCircle.toTriple_unitCircleRoots c hc1 hc2
  rw [← heq] at hroots
  exact hroots

/-- Recovering the data identifies the actual threshold and dimension. -/
theorem threshold_le_dimension_of_cost (a : Data)
    (h1 : 0 ≤ a.kappa1) (h2 : 0 ≤ a.kappa2) (hpsi : a.psi ≤ 0)
    (T : HGM.Triple) (hW : T.W = a.function) :
    ∃ hp : UnitCircle.UnitCircleRoots T.p.poly,
      ∃ hq : UnitCircle.UnitCircleRoots T.q.poly,
        (UnitCircle.tripleData T hp hq).threshold ≤ (T.d : ℤ) := by
  obtain ⟨hp, hq⟩ := unitCircleRoots_of_data_function a h1 h2 T hW
  have ha : UnitCircle.tripleData T hp hq = a := by
    apply Data.function_injective
    exact (UnitCircle.tripleData_function T hp hq).trans hW
  refine ⟨hp, hq, ?_⟩
  rw [← ha, Data.psi_eq_threshold_sub_dimension,
    UnitCircle.tripleData_dimension] at hpsi
  omega

private theorem kappa1_list_prod_nonneg (as : List Data)
    (h : ∀ a ∈ as, 0 ≤ a.kappa1) : 0 ≤ as.prod.kappa1 := by
  induction as with
  | nil => change 0 ≤ (0 : ℤ); exact le_rfl
  | cons a as ih =>
    change 0 ≤ a.kappa1 + as.prod.kappa1
    exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem kappa2_list_prod_nonneg (as : List Data)
    (h : ∀ a ∈ as, 0 ≤ a.kappa2) : 0 ≤ as.prod.kappa2 := by
  induction as with
  | nil => change 0 ≤ (0 : ℤ); exact le_rfl
  | cons a as ih =>
    change 0 ≤ a.kappa2 + as.prod.kappa2
    exact add_nonneg (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- The exact lower bound once the nonpositive block costs have been supplied. -/
theorem threshold_le_dimension_product (as : List Data)
    (h1 : ∀ a ∈ as, 0 ≤ a.kappa1) (h2 : ∀ a ∈ as, 0 ≤ a.kappa2)
    (hc : ∀ a ∈ as, a.psi ≤ 0) (k : ℤ) (hk : 0 ≤ k)
    (T : HGM.Triple) (hW : T.W = (as.prod * Data.L ^ k).function) :
    ∃ hp : UnitCircle.UnitCircleRoots T.p.poly,
      ∃ hq : UnitCircle.UnitCircleRoots T.q.poly,
        (UnitCircle.tripleData T hp hq).threshold ≤ (T.d : ℤ) := by
  have h1p := kappa1_list_prod_nonneg as h1
  have h2p := kappa2_list_prod_nonneg as h2
  apply threshold_le_dimension_of_cost (as.prod * Data.L ^ k) _ _
    (Data.psi_list_prod_mul_L_zpow_nonpos as hc k hk) T hW
  · rw [← Data.lift_eq_L_zpow]
    change 0 ≤ as.prod.kappa1 + k
    omega
  · rw [← Data.lift_eq_L_zpow]
    change 0 ≤ as.prod.kappa2 + k
    omega

/-- Actual exponent data of a block, using its genuine unit-circle defects. -/
def blockData {s : ℕ} (B : Blocks.AngleBlock s) : Data :=
  UnitCircle.tripleData B.toTriple B.p_unitCircleRoots B.q_unitCircleRoots

@[simp] theorem blockData_function {s : ℕ} (B : Blocks.AngleBlock s) :
    (blockData B).function = B.toTriple.W :=
  UnitCircle.tripleData_function _ _ _

theorem blockData_psi_nonpos {s : ℕ} (B : Blocks.AngleBlock s) :
    (blockData B).psi ≤ 0 := B.data_psi_nonpos _ _

private theorem dataFunction_prod (as : List Data) :
    as.prod.function = (as.map Data.function).prod := by
  induction as with
  | nil => exact Data.function_one
  | cons a as ih => rw [List.prod_cons, data_function_mul, ih, List.map_cons, List.prod_cons]

private theorem function_L_zpow (k : ℤ) :
    (Data.L ^ k).function = HGM.Triple.L ^ k := by
  have h := congrArg Units.val (map_zpow Data.functionHom Data.L k)
  simpa [Data.functionHom, Data.function_L, HGM.Triple.L] using h

/-- `prop:lower-bound` for an arbitrary finite product of hyperbolic block
functions and a nonnegative lift, allowing cancellation among defects. -/
theorem lower_bound_block_functions (bs : List (Σ s, Blocks.AngleBlock s))
    (k : ℤ) (hk : 0 ≤ k) (T : HGM.Triple)
    (hW : T.W = (bs.map (fun B => B.2.toTriple.W)).prod * HGM.Triple.L ^ k) :
    ∃ hp : UnitCircle.UnitCircleRoots T.p.poly,
      ∃ hq : UnitCircle.UnitCircleRoots T.q.poly,
        (UnitCircle.tripleData T hp hq).threshold ≤ (T.d : ℤ) := by
  let as : List Data := bs.map (fun B => blockData B.2)
  have h1 : ∀ a ∈ as, 0 ≤ a.kappa1 := by
    intro a ha
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp ha
    change 0 ≤ ((B.2.toTriple.kappa1 : ℕ) : ℤ)
    exact Int.natCast_nonneg _
  have h2 : ∀ a ∈ as, 0 ≤ a.kappa2 := by
    intro a ha
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp ha
    change 0 ≤ ((B.2.toTriple.kappa2 : ℕ) : ℤ)
    exact Int.natCast_nonneg _
  have hc : ∀ a ∈ as, a.psi ≤ 0 := by
    intro a ha
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp ha
    exact blockData_psi_nonpos B.2
  apply threshold_le_dimension_product as h1 h2 hc k hk T
  rw [data_function_mul, dataFunction_prod, function_L_zpow]
  simpa only [as, List.map_map, Function.comp_def, blockData_function] using hW

private theorem blockFunctions_models (ts : List HGM.Triple)
    (h : ∀ T ∈ ts, Blocks.IsHyperbolicBlock T) :
    ∃ bs : List (Σ s, Blocks.AngleBlock s),
      bs.map (fun B => B.2.toTriple.W) = ts.map HGM.Triple.W := by
  induction ts with
  | nil => exact ⟨[], rfl⟩
  | cons T ts ih =>
    obtain ⟨s, B, _, hf, hg⟩ := h T (by simp)
    have hW : B.toTriple.W = T.W := by rw [B.W_formula hf hg, B.toTriple_W]
    obtain ⟨bs, hbs⟩ := ih (fun U hU => h U (by simp [hU]))
    refine ⟨⟨s, B⟩ :: bs, ?_⟩
    simp only [List.map_cons, hW, hbs]

/-- `prop:lower-bound` for any list of triples satisfying the manuscript's
hyperbolic-block definition. -/
theorem lower_bound_blocks (ts : List HGM.Triple)
    (hblock : ∀ U ∈ ts, Blocks.IsHyperbolicBlock U)
    (k : ℤ) (hk : 0 ≤ k) (T : HGM.Triple)
    (hW : T.W = (ts.map HGM.Triple.W).prod * HGM.Triple.L ^ k) :
    ∃ hp : UnitCircle.UnitCircleRoots T.p.poly,
      ∃ hq : UnitCircle.UnitCircleRoots T.q.poly,
        (UnitCircle.tripleData T hp hq).threshold ≤ (T.d : ℤ) := by
  obtain ⟨bs, hbs⟩ := blockFunctions_models ts hblock
  apply lower_bound_block_functions bs k hk T
  simpa only [hbs] using hW

end HGM.Height
