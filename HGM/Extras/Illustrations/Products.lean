import HGM.Core.Blocks.Triples
import HGM.Core.Reversible.TripleProduct
import HGM.Core.Signature.UnitCircle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact algebra of the nonseed root and tower illustrations

The triples and factorization identities in `fig:roots` and
`fig:tower-dual` of Part I are exact symbolic instances of the
spectral, product, block, lifting, and duality conventions.
-/

noncomputable section

namespace HGM.IllustrationProducts

open Polynomial FunctionGroup Blocks

/-- The five increasing interior angles in the root and walk illustrations. -/
def pi4 : Angle := ⟨Real.pi / 4, by constructor <;> linarith [Real.pi_pos]⟩
def pi3 : Angle := ⟨Real.pi / 3, by constructor <;> linarith [Real.pi_pos]⟩
def pi2 : Angle := ⟨Real.pi / 2, by constructor <;> linarith [Real.pi_pos]⟩
def twoPi3 : Angle := ⟨2 * Real.pi / 3, by constructor <;> linarith [Real.pi_pos]⟩
def threePi4 : Angle := ⟨3 * Real.pi / 4, by constructor <;> linarith [Real.pi_pos]⟩

@[simp] theorem pi4_val : (pi4 : ℝ) = Real.pi / 4 := rfl
@[simp] theorem pi3_val : (pi3 : ℝ) = Real.pi / 3 := rfl
@[simp] theorem pi2_val : (pi2 : ℝ) = Real.pi / 2 := rfl
@[simp] theorem twoPi3_val : (twoPi3 : ℝ) = 2 * Real.pi / 3 := rfl
@[simp] theorem threePi4_val : (threePi4 : ℝ) = 3 * Real.pi / 4 := rfl

theorem angles_increasing : (pi4 : ℝ) < pi3 ∧ (pi3 : ℝ) < pi2 ∧
    (pi2 : ℝ) < twoPi3 ∧ (twoPi3 : ℝ) < threePi4 := by
  simp only [pi4_val, pi3_val, pi2_val, twoPi3_val, threePi4_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos]

@[simp] theorem cos_pi3 : Real.cos (pi3 : ℝ) = 1 / 2 := Real.cos_pi_div_three
@[simp] theorem cos_pi2 : Real.cos (pi2 : ℝ) = 0 := Real.cos_pi_div_two
@[simp] theorem cos_pi4 : Real.cos (pi4 : ℝ) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
@[simp] theorem cos_twoPi3 : Real.cos (twoPi3 : ℝ) = -(1 / 2 : ℝ) := by
  rw [twoPi3_val, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
@[simp] theorem cos_threePi4 : Real.cos (threePi4 : ℝ) = -(Real.sqrt 2 / 2) := by
  rw [threePi4_val, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]

/-- The displayed real quadratic `Φ₈⁻`. -/
def phi8minus : HGM.CorePoly := angleDefect pi4
/-- The displayed real quadratic `Φ₈⁺`. -/
def phi8plus : HGM.CorePoly := angleDefect threePi4
def phi3 : HGM.CorePoly := angleDefect twoPi3
def phi4 : HGM.CorePoly := angleDefect pi2
def phi6 : HGM.CorePoly := angleDefect pi3
def phi8 : HGM.CorePoly := phi8minus.mul phi8plus

theorem phi3_poly : phi3.poly = X ^ 2 + X + 1 := by
  simp only [phi3, angleDefect_poly, defectFactor, cos_twoPi3]
  norm_num
theorem phi4_poly : phi4.poly = X ^ 2 + 1 := by
  simp only [phi4, angleDefect_poly, defectFactor, cos_pi2]
  simp
theorem phi6_poly : phi6.poly = X ^ 2 - X + 1 := by
  simp only [phi6, angleDefect_poly, defectFactor, cos_pi3]
  norm_num
theorem phi8minus_poly : phi8minus.poly = X ^ 2 - C (Real.sqrt 2) * X + 1 := by
  simp only [phi8minus, angleDefect_poly, defectFactor, cos_pi4]
  rw [show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring]
theorem phi8plus_poly : phi8plus.poly = X ^ 2 + C (Real.sqrt 2) * X + 1 := by
  simp only [phi8plus, angleDefect_poly, defectFactor, cos_threePi4]
  rw [show 2 * -(Real.sqrt 2 / 2) = -Real.sqrt 2 by ring, C_neg]
  ring

theorem phi8_poly : phi8.poly = X ^ 4 + 1 := by
  have hs : (C (Real.sqrt 2) : ℝ[X]) ^ 2 = 2 := by
    rw [← C_pow, Real.sq_sqrt (by norm_num), C_ofNat]
  rw [phi8, CorePoly.mul_poly, phi8minus_poly, phi8plus_poly]
  calc
    _ = (X ^ 2 + 1) ^ 2 - (C (Real.sqrt 2)) ^ 2 * X ^ 2 := by ring
    _ = _ := by rw [hs]; ring

theorem phi3_eq_cyclotomic : phi3.poly = cyclotomic 3 ℝ := by rw [phi3_poly, cyclotomic_three]
theorem phi6_eq_cyclotomic : phi6.poly = cyclotomic 6 ℝ := by rw [phi6_poly, cyclotomic_six]
theorem phi4_eq_cyclotomic : phi4.poly = cyclotomic 4 ℝ := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (p := 2) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h, phi4_poly]
  ring

theorem phi8_eq_cyclotomic : phi8.poly = cyclotomic 8 ℝ := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (p := 2) (n := 2) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h, phi8_poly]
  ring

private theorem red_blue_coprime {a b : Angle}
    (ha : a = pi3 ∨ a = pi2 ∨ a = twoPi3)
    (hb : b = pi4 ∨ b = threePi4) : IsCoprime (defectFactor a) (defectFactor b) := by
  apply defectFactor_coprime
  intro heq
  have hv := congrArg Subtype.val heq
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
  all_goals simp only [pi4_val, pi3_val, pi2_val, twoPi3_val, threePi4_val] at hv
  all_goals linarith [Real.pi_pos]

private theorem phi3_blue_coprime : IsCoprime phi3.poly phi8.poly := by
  exact (red_blue_coprime (Or.inr (Or.inr rfl)) (Or.inl rfl)).mul_right
    (red_blue_coprime (Or.inr (Or.inr rfl)) (Or.inr rfl))
private theorem phi4_blue_coprime : IsCoprime phi4.poly phi8.poly := by
  exact (red_blue_coprime (Or.inr (Or.inl rfl)) (Or.inl rfl)).mul_right
    (red_blue_coprime (Or.inr (Or.inl rfl)) (Or.inr rfl))
private theorem phi6_blue_coprime : IsCoprime phi6.poly phi8.poly := by
  exact (red_blue_coprime (Or.inl rfl) (Or.inl rfl)).mul_right
    (red_blue_coprime (Or.inl rfl) (Or.inr rfl))

private theorem phi3_degree : phi3.poly.natDegree = 2 := defectFactor_natDegree _
private theorem phi4_degree : phi4.poly.natDegree = 2 := defectFactor_natDegree _
private theorem phi6_degree : phi6.poly.natDegree = 2 := defectFactor_natDegree _
private theorem phi8_degree : phi8.poly.natDegree = 4 := by
  rw [phi8, CorePoly.mul_poly, natDegree_mul phi8minus.ne_zero phi8plus.ne_zero]
  rw [show phi8minus.poly.natDegree = 2 from defectFactor_natDegree pi4,
    show phi8plus.poly.natDegree = 2 from defectFactor_natDegree threePi4]

/-- The left two-factor example `(Φ₃Φ₆,Φ₈,8)`. -/
def A : HGM.Triple where
  p := phi3.mul phi6
  q := phi8
  d := 8
  coprime := phi3_blue_coprime.mul_left phi6_blue_coprime
  p_degree_lt := by
    rw [CorePoly.mul_poly, natDegree_mul phi3.ne_zero phi6.ne_zero, phi3_degree, phi6_degree]
    decide
  q_degree_le := by rw [phi8_degree]; decide

/-- The one-interior-root block `(Φ₄,1,3)`. -/
def B : HGM.Triple where
  p := phi4
  q := HGM.CorePoly.one
  d := 3
  coprime := isCoprime_one_right
  p_degree_lt := by rw [phi4_degree]; decide
  q_degree_le := by change (1 : ℝ[X]).natDegree ≤ 3; rw [natDegree_one]; decide

/-- The common product `(Φ₃Φ₄Φ₆,Φ₈,11)`. -/
def T : HGM.Triple where
  p := (phi3.mul phi4).mul phi6
  q := phi8
  d := 11
  coprime := (phi3_blue_coprime.mul_left phi4_blue_coprime).mul_left phi6_blue_coprime
  p_degree_lt := by
    rw [CorePoly.mul_poly, natDegree_mul (phi3.mul phi4).ne_zero phi6.ne_zero,
      CorePoly.mul_poly, natDegree_mul phi3.ne_zero phi4.ne_zero,
      phi3_degree, phi4_degree, phi6_degree]
    decide
  q_degree_le := by rw [phi8_degree]; decide

/-- The two-endpoint block `(Φ₆,Φ₈⁻,5)`. -/
def C : HGM.Triple where
  p := phi6
  q := phi8minus
  d := 5
  coprime := red_blue_coprime (Or.inl rfl) (Or.inl rfl)
  p_degree_lt := by rw [phi6_degree]; decide
  q_degree_le := by change (defectFactor pi4).natDegree ≤ 5; rw [defectFactor_natDegree]; decide

/-- The no-endpoint block `(Φ₃,Φ₈⁺,3)`. -/
def D : HGM.Triple where
  p := phi3
  q := phi8plus
  d := 3
  coprime := red_blue_coprime (Or.inr (Or.inr rfl)) (Or.inr rfl)
  p_degree_lt := by rw [phi3_degree]; decide
  q_degree_le := by change (defectFactor threePi4).natDegree ≤ 3; rw [defectFactor_natDegree]; decide

@[simp] theorem A_data : A.p.poly = cyclotomic 3 ℝ * cyclotomic 6 ℝ ∧
    A.q.poly = cyclotomic 8 ℝ ∧ A.d = 8 := by
  simp only [A, CorePoly.mul_poly, phi3_eq_cyclotomic, phi6_eq_cyclotomic, phi8_eq_cyclotomic,
    and_self]
@[simp] theorem B_data : B.p.poly = cyclotomic 4 ℝ ∧ B.q.poly = 1 ∧ B.d = 3 := by
  simp only [B, phi4_eq_cyclotomic, CorePoly.one_poly, and_self]
@[simp] theorem T_data : T.p.poly = cyclotomic 3 ℝ * cyclotomic 4 ℝ * cyclotomic 6 ℝ ∧
    T.q.poly = cyclotomic 8 ℝ ∧ T.d = 11 := by
  simp only [T, CorePoly.mul_poly, phi3_eq_cyclotomic, phi4_eq_cyclotomic,
    phi6_eq_cyclotomic, phi8_eq_cyclotomic, and_self]

@[simp] theorem codefects_A : A.kappa1 = 4 ∧ A.kappa2 = 4 := by
  simp only [A, Triple.kappa1, Triple.kappa2, CorePoly.mul_poly, natDegree_mul phi3.ne_zero phi6.ne_zero,
    phi3_degree, phi6_degree, phi8_degree]
  decide
@[simp] theorem codefects_B : B.kappa1 = 1 ∧ B.kappa2 = 3 := by
  simp only [B, Triple.kappa1, Triple.kappa2, phi4_degree, CorePoly.one_poly, natDegree_one]
  decide
@[simp] theorem codefects_T : T.kappa1 = 5 ∧ T.kappa2 = 7 := by
  change 11 - (phi3.poly * phi4.poly * phi6.poly).natDegree = 5 ∧
    11 - phi8.poly.natDegree = 7
  rw [natDegree_mul (mul_ne_zero phi3.ne_zero phi4.ne_zero) phi6.ne_zero,
    natDegree_mul phi3.ne_zero phi4.ne_zero, phi3_degree, phi4_degree, phi6_degree, phi8_degree]
  decide
@[simp] theorem codefects_C : C.kappa1 = 3 ∧ C.kappa2 = 3 := by
  change 5 - phi6.poly.natDegree = 3 ∧ 5 - phi8minus.poly.natDegree = 3
  rw [phi6_degree, show phi8minus.poly.natDegree = 2 from defectFactor_natDegree pi4]
  decide
@[simp] theorem codefects_D : D.kappa1 = 1 ∧ D.kappa2 = 1 := by
  change 3 - phi3.poly.natDegree = 1 ∧ 3 - phi8plus.poly.natDegree = 1
  rw [phi3_degree, show phi8plus.poly.natDegree = 2 from defectFactor_natDegree threePi4]
  decide

end HGM.IllustrationProducts

namespace HGM.IllustrationProducts

open Polynomial FunctionGroup Blocks

/-- Both opposite-color pairs are coprime in the displayed two-factor product. -/
theorem A_B_coprime : IsCoprime A.p.poly B.q.poly ∧ IsCoprime B.p.poly A.q.poly :=
  ⟨isCoprime_one_right, phi4_blue_coprime⟩

theorem A_B_no_cancellation : (A.cancellation B).poly = 1 :=
  (A.cancellation_eq_one_iff B).mpr A_B_coprime

/-- The first displayed product is an equality of the actual triples. -/
theorem A_product_B : A.product B = T := by
  rw [Triple.product_eq_productNoCancellation A B A_B_coprime.1 A_B_coprime.2]
  apply Triple.ext
  · apply HGM.CorePoly.ext
    change (phi3.poly * phi6.poly) * phi4.poly = (phi3.poly * phi4.poly) * phi6.poly
    ring
  · apply HGM.CorePoly.ext
    change phi8.poly * 1 = phi8.poly
    exact mul_one _
  · rfl

private theorem C_B_coprime : IsCoprime C.p.poly B.q.poly ∧ IsCoprime B.p.poly C.q.poly :=
  ⟨isCoprime_one_right, red_blue_coprime (Or.inr (Or.inl rfl)) (Or.inl rfl)⟩

private def CB : HGM.Triple := C.productNoCancellation B C_B_coprime.1 C_B_coprime.2

private theorem C_product_B : C.product B = CB :=
  Triple.product_eq_productNoCancellation C B C_B_coprime.1 C_B_coprime.2

private theorem CB_D_coprime : IsCoprime CB.p.poly D.q.poly ∧ IsCoprime D.p.poly CB.q.poly := by
  constructor
  · exact (red_blue_coprime (Or.inl rfl) (Or.inr rfl)).mul_left
      (red_blue_coprime (Or.inr (Or.inl rfl)) (Or.inr rfl))
  · change IsCoprime phi3.poly (phi8minus.poly * 1)
    rw [mul_one]
    exact red_blue_coprime (Or.inr (Or.inr rfl)) (Or.inl rfl)

/-- Each stage of the three-factor display has no opposite-color cancellation. -/
theorem C_B_D_no_cancellation : (C.cancellation B).poly = 1 ∧
    ((C.product B).cancellation D).poly = 1 := by
  constructor
  · exact (C.cancellation_eq_one_iff B).mpr C_B_coprime
  · rw [C_product_B]
    exact (CB.cancellation_eq_one_iff D).mpr CB_D_coprime

/-- The three explicit blocks have the same actual product triple. -/
theorem C_product_B_product_D : (C.product B).product D = T := by
  rw [C_product_B, Triple.product_eq_productNoCancellation CB D CB_D_coprime.1 CB_D_coprime.2]
  apply Triple.ext
  · apply HGM.CorePoly.ext
    change (phi6.poly * phi4.poly) * phi3.poly = (phi3.poly * phi4.poly) * phi6.poly
    ring
  · apply HGM.CorePoly.ext
    change (phi8minus.poly * 1) * phi8plus.poly = phi8minus.poly * phi8plus.poly
    rw [mul_one]
  · rfl

/-- The products of functions in the figure are the functions of those actual products. -/
theorem A_B_functions : A.W * B.W = T.W := by
  rw [← Triple.product_W, A_product_B]

theorem C_B_D_functions : C.W * B.W * D.W = T.W := by
  rw [← Triple.product_W, ← Triple.product_W, C_product_B_product_D]

/-- The common product has strictly positive second endpoint multiplicity. -/
theorem T_admissible : T.Admissible := by
  unfold Triple.Admissible
  rw [codefects_T.2]
  decide

/-- Negating the nonendpoint roots preserves this particular first defect. -/
theorem T_p_negation_symmetry : T.p.poly.comp (-X) = T.p.poly := by
  change ((phi3.poly * phi4.poly) * phi6.poly).comp (-X) =
    (phi3.poly * phi4.poly) * phi6.poly
  simp only [mul_comp, phi3_poly, phi4_poly, phi6_poly, add_comp, sub_comp,
    pow_comp, X_comp, one_comp]
  ring

/-- Negating the nonendpoint roots preserves this particular second defect. -/
theorem T_q_negation_symmetry : T.q.poly.comp (-X) = T.q.poly := by
  change phi8.poly.comp (-X) = phi8.poly
  rw [phi8_poly]
  simp only [add_comp, pow_comp, X_comp, one_comp]
  ring

/-- The literal color-swapped triple in the tower-dual illustration. -/
def Tdual : HGM.Triple where
  p := T.q
  q := T.p
  d := 11
  coprime := T.coprime.symm
  p_degree_lt := by change phi8.poly.natDegree < 11; rw [phi8_degree]; decide
  q_degree_le := by
    change (phi3.poly * phi4.poly * phi6.poly).natDegree ≤ 11
    rw [natDegree_mul (mul_ne_zero phi3.ne_zero phi4.ne_zero) phi6.ne_zero,
      natDegree_mul phi3.ne_zero phi4.ne_zero, phi3_degree, phi4_degree, phi6_degree]
    decide

/-- Here true duality is exactly the displayed color swap. -/
theorem T_dual_eq_color_swap : T.dual T_admissible = Tdual := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    exact T_q_negation_symmetry
  · apply HGM.CorePoly.ext
    exact T_p_negation_symmetry
  · rfl

@[simp] theorem Tdual_data : Tdual.p.poly = cyclotomic 8 ℝ ∧
    Tdual.q.poly = cyclotomic 3 ℝ * cyclotomic 4 ℝ * cyclotomic 6 ℝ ∧ Tdual.d = 11 := by
  exact ⟨T_data.2.1, T_data.1, rfl⟩

theorem Tdual_codefects : Tdual.kappa1 = 7 ∧ Tdual.kappa2 = 5 := by
  rw [← T_dual_eq_color_swap, Triple.dual_kappa1, Triple.dual_kappa2]
  exact ⟨codefects_T.2, codefects_T.1⟩

theorem Tdual_function : Tdual.W = (Triple.negX T.W)⁻¹ := by
  rw [← T_dual_eq_color_swap, Triple.dual_W]

/-- The lifted endpoint of the tower has exactly dimension twelve and the same defects. -/
theorem T_lift_data : T.lift.p = T.p ∧ T.lift.q = T.q ∧ T.lift.d = 12 := ⟨rfl, rfl, rfl⟩

theorem T_lift_codefects : T.lift.kappa1 = 6 ∧ T.lift.kappa2 = 8 := by
  rw [Triple.lift_kappa1, Triple.lift_kappa2, codefects_T.1, codefects_T.2]
  decide

theorem T_lift_function : T.lift.W = T.W * Triple.L := by
  rw [Triple.lift_W, mul_comm]

end HGM.IllustrationProducts

namespace HGM.IllustrationProducts

open Polynomial FunctionGroup Blocks

/-- Full block angles `a=(0,π/3), b=(π/4,π)` of the factor `C`. -/
def blockC : Blocks.AngleBlock 2 where
  nonempty := by decide
  a i := if i = 0 then 0 else Real.pi / 3
  b i := if i = 0 then Real.pi / 4 else Real.pi
  a_nonneg := by
    intro i
    fin_cases i
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · change 0 ≤ Real.pi / 3; linarith [Real.pi_pos]
  a_lt_b := by
    intro i
    fin_cases i
    · change (0 : ℝ) < Real.pi / 4; linarith [Real.pi_pos]
    · change Real.pi / 3 < Real.pi; linarith [Real.pi_pos]
  b_le_pi := by
    intro i
    fin_cases i
    · change Real.pi / 4 ≤ Real.pi; linarith [Real.pi_pos]
    · exact le_rfl
  alternating := by
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    change Real.pi / 4 < Real.pi / 3
    linarith [Real.pi_pos]

/-- Full block angles `a=(π/2), b=(π)` of the factor `B`. -/
def blockB : Blocks.AngleBlock 1 where
  nonempty := by decide
  a _ := Real.pi / 2
  b _ := Real.pi
  a_nonneg := by intro i; linarith [Real.pi_pos]
  a_lt_b := by intro i; linarith [Real.pi_pos]
  b_le_pi := by intro i; exact le_rfl
  alternating := by intro i j hij; exact False.elim (not_lt_of_ge (by omega) hij)

/-- Full block angles `a=(2π/3), b=(3π/4)` of the factor `D`. -/
def blockD : Blocks.AngleBlock 1 where
  nonempty := by decide
  a _ := 2 * Real.pi / 3
  b _ := 3 * Real.pi / 4
  a_nonneg := by intro i; linarith [Real.pi_pos]
  a_lt_b := by intro i; linarith [Real.pi_pos]
  b_le_pi := by intro i; linarith [Real.pi_pos]
  alternating := by intro i j hij; exact False.elim (not_lt_of_ge (by omega) hij)

theorem blockC_toTriple : blockC.toTriple = C := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_p, Blocks.AngleBlock.p_poly, Fin.prod_univ_two]
    simp only [Blocks.AngleBlock.aDefect_poly]
    change (if (0 : ℝ) = 0 then 1 else rootQuadratic 0) *
      (if Real.pi / 3 = 0 then 1 else rootQuadratic (Real.pi / 3)) = phi6.poly
    rw [if_pos rfl, if_neg (by linarith [Real.pi_pos]), one_mul]
    rfl
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_q, Blocks.AngleBlock.q_poly, Fin.prod_univ_two]
    simp only [Blocks.AngleBlock.bDefect_poly]
    change (if Real.pi / 4 = Real.pi then 1 else rootQuadratic (Real.pi / 4)) *
      (if Real.pi = Real.pi then 1 else rootQuadratic Real.pi) = phi8minus.poly
    rw [if_neg (by linarith [Real.pi_pos]), if_pos rfl, mul_one]
    rfl
  · rfl

theorem blockB_toTriple : blockB.toTriple = B := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_p, Blocks.AngleBlock.p_poly, Fin.prod_univ_one]
    simp only [Blocks.AngleBlock.aDefect_poly]
    change (if Real.pi / 2 = 0 then 1 else rootQuadratic (Real.pi / 2)) = phi4.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_q, Blocks.AngleBlock.q_poly, Fin.prod_univ_one]
    simp only [Blocks.AngleBlock.bDefect_poly]
    change (if Real.pi = Real.pi then 1 else rootQuadratic Real.pi) = (1 : ℝ[X])
    rw [if_pos rfl]
  · rfl

theorem blockD_toTriple : blockD.toTriple = D := by
  apply Triple.ext
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_p, Blocks.AngleBlock.p_poly, Fin.prod_univ_one]
    simp only [Blocks.AngleBlock.aDefect_poly]
    change (if 2 * Real.pi / 3 = 0 then 1 else rootQuadratic (2 * Real.pi / 3)) = phi3.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · apply HGM.CorePoly.ext
    rw [Blocks.AngleBlock.toTriple_q, Blocks.AngleBlock.q_poly, Fin.prod_univ_one]
    simp only [Blocks.AngleBlock.bDefect_poly]
    change (if 3 * Real.pi / 4 = Real.pi then 1 else rootQuadratic (3 * Real.pi / 4)) = phi8plus.poly
    rw [if_neg (by linarith [Real.pi_pos])]
    rfl
  · rfl

theorem C_isHyperbolicBlock : Blocks.IsHyperbolicBlock C := by
  rw [← blockC_toTriple]
  exact blockC.toTriple_isHyperbolicBlock

theorem B_isHyperbolicBlock : Blocks.IsHyperbolicBlock B := by
  rw [← blockB_toTriple]
  exact blockB.toTriple_isHyperbolicBlock

theorem D_isHyperbolicBlock : Blocks.IsHyperbolicBlock D := by
  rw [← blockD_toTriple]
  exact blockD.toTriple_isHyperbolicBlock

/-- The generic unit-adjoined monoid unit specializes to this particular triple. -/
def towerT : HGM.TripleMonoid := (⟨T, T_admissible⟩ : HGM.AdmissibleTriple)

theorem tower_unit : towerT * 1 = towerT := mul_one _
theorem tower_unit_function : HGM.TripleMonoid.W 1 = 1 := map_one _

/-- The displayed `P_θ(t)` as an actual rational function. -/
def P (θ : Angle) : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) (angleFactor θ)
def plus : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) (X + 1)
def minus : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) (1 - X)

/-- Exact angle-factor function of the left triple. -/
theorem A_function : A.W = plus ^ 4 * P pi3 * P twoPi3 /
    (minus ^ 4 * P pi4 * P threePi4) := by
  rw [Triple.W_factor_formula, codefects_A.1, codefects_A.2]
  simp only [A, CorePoly.mul_poly, phi8, phi3, phi6, phi8minus, phi8plus,
    angleDefect_poly, mul_comp, defectFactor_comp_neg_X, map_mul,
    zpow_natCast, zpow_neg, P, plus, minus, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact angle-factor function of the one-sided endpoint block. -/
theorem B_function : B.W = plus * P pi2 / (minus ^ 3) := by
  rw [Triple.W_factor_formula, codefects_B.1, codefects_B.2]
  simp only [B, phi4, angleDefect_poly, CorePoly.one_poly, one_comp, map_one,
    defectFactor_comp_neg_X, zpow_natCast, zpow_neg, P, plus, minus,
    div_eq_mul_inv]
  ring

/-- Exact angle-factor function of the common dimension-eleven product. -/
theorem T_function : T.W = plus ^ 5 * P pi3 * P pi2 * P twoPi3 /
    (minus ^ 7 * P pi4 * P threePi4) := by
  rw [Triple.W_factor_formula, codefects_T.1, codefects_T.2]
  simp only [T, CorePoly.mul_poly, phi8, phi3, phi4, phi6, phi8minus, phi8plus,
    angleDefect_poly, mul_comp, defectFactor_comp_neg_X, map_mul,
    zpow_natCast, zpow_neg, P, plus, minus, div_eq_mul_inv, mul_inv_rev]
  ring

theorem C_function : C.W = plus ^ 3 * P pi3 / (minus ^ 3 * P pi4) := by
  rw [Triple.W_factor_formula, codefects_C.1, codefects_C.2]
  simp only [C, phi6, phi8minus, angleDefect_poly, defectFactor_comp_neg_X,
    zpow_natCast, zpow_neg, P, plus, minus, div_eq_mul_inv, mul_inv_rev]
  ring

theorem D_function : D.W = plus * P twoPi3 / (minus * P threePi4) := by
  rw [Triple.W_factor_formula, codefects_D.1, codefects_D.2]
  simp only [D, phi3, phi8plus, angleDefect_poly, defectFactor_comp_neg_X,
    zpow_natCast, zpow_neg, P, plus, minus, div_eq_mul_inv, mul_inv_rev]
  ring

end HGM.IllustrationProducts

namespace HGM.IllustrationProducts

open Polynomial FunctionGroup

theorem Tdual_angle_function : Tdual.W = plus ^ 7 * P pi4 * P threePi4 /
    (minus ^ 5 * P pi3 * P pi2 * P twoPi3) := by
  rw [Triple.W_factor_formula, Tdual_codefects.1, Tdual_codefects.2]
  simp only [Tdual, T, CorePoly.mul_poly, phi8, phi3, phi4, phi6, phi8minus, phi8plus,
    angleDefect_poly, mul_comp, defectFactor_comp_neg_X, map_mul,
    zpow_natCast, zpow_neg, P, plus, minus, div_eq_mul_inv, mul_inv_rev]
  ring

theorem T_lift_angle_function : T.lift.W = plus ^ 6 * P pi3 * P pi2 * P twoPi3 /
    (minus ^ 8 * P pi4 * P threePi4) := by
  rw [Triple.W_factor_formula, T_lift_codefects.1, T_lift_codefects.2]
  simp only [Triple.lift, T, CorePoly.mul_poly, phi8, phi3, phi4, phi6, phi8minus, phi8plus,
    angleDefect_poly, mul_comp, defectFactor_comp_neg_X, map_mul,
    zpow_natCast, zpow_neg, P, plus, minus, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The endpoint entries of the root diagrams are actual root multiplicities. -/
theorem T_endpoint_multiplicities :
    T.f.rootMultiplicity 1 = 5 ∧ T.g.rootMultiplicity (-1) = 7 := by
  rw [Triple.f_rootMultiplicity_one, Triple.g_rootMultiplicity_neg_one]
  exact codefects_T

theorem Tdual_endpoint_multiplicities :
    Tdual.f.rootMultiplicity 1 = 7 ∧ Tdual.g.rootMultiplicity (-1) = 5 := by
  rw [Triple.f_rootMultiplicity_one, Triple.g_rootMultiplicity_neg_one]
  exact Tdual_codefects

theorem T_lift_endpoint_multiplicities :
    T.lift.f.rootMultiplicity 1 = 6 ∧ T.lift.g.rootMultiplicity (-1) = 8 := by
  rw [Triple.f_rootMultiplicity_one, Triple.g_rootMultiplicity_neg_one]
  exact T_lift_codefects

/-- A real polynomial has integer coefficients if it is an integer polynomial
under the standard coefficient map. -/
def HasIntegerCoefficients (p : ℝ[X]) : Prop :=
  ∃ q : ℤ[X], q.map (Int.castRingHom ℝ) = p

private theorem cyclotomic_integer (n : ℕ) : HasIntegerCoefficients (cyclotomic n ℝ) :=
  ⟨cyclotomic n ℤ, map_cyclotomic n (Int.castRingHom ℝ)⟩

private theorem integer_mul {p q : ℝ[X]} (hp : HasIntegerCoefficients p)
    (hq : HasIntegerCoefficients q) : HasIntegerCoefficients (p * q) := by
  obtain ⟨pZ, rfl⟩ := hp
  obtain ⟨qZ, rfl⟩ := hq
  exact ⟨pZ * qZ, by rw [Polynomial.map_mul]⟩

/-- Both defects of `A` are integral, as asserted in the root caption. -/
theorem A_integer_defects : HasIntegerCoefficients A.p.poly ∧ HasIntegerCoefficients A.q.poly := by
  rw [A_data.1, A_data.2.1]
  exact ⟨integer_mul (cyclotomic_integer 3) (cyclotomic_integer 6), cyclotomic_integer 8⟩

theorem B_integer_defects : HasIntegerCoefficients B.p.poly ∧ HasIntegerCoefficients B.q.poly := by
  rw [B_data.1, B_data.2.1]
  exact ⟨cyclotomic_integer 4, ⟨1, by simp only [Polynomial.map_one]⟩⟩

theorem T_integer_defects : HasIntegerCoefficients T.p.poly ∧ HasIntegerCoefficients T.q.poly := by
  rw [T_data.1, T_data.2.1]
  exact ⟨integer_mul (integer_mul (cyclotomic_integer 3) (cyclotomic_integer 4))
    (cyclotomic_integer 6), cyclotomic_integer 8⟩

theorem phi8minus_coeff_one : phi8minus.poly.coeff 1 = -Real.sqrt 2 := by
  rw [phi8minus_poly]
  norm_num [Polynomial.coeff_one]

theorem phi8plus_coeff_one : phi8plus.poly.coeff 1 = Real.sqrt 2 := by
  rw [phi8plus_poly]
  norm_num [Polynomial.coeff_one]

/-- The two displayed quadratic factors are genuinely nonintegral. -/
theorem phi8minus_not_integer : ¬ HasIntegerCoefficients phi8minus.poly := by
  rintro ⟨pZ, h⟩
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
  dsimp only at hc
  rw [Polynomial.coeff_map, phi8minus_coeff_one] at hc
  exact (irrational_sqrt_two.neg.ne_int (pZ.coeff 1)) hc.symm

theorem phi8plus_not_integer : ¬ HasIntegerCoefficients phi8plus.poly := by
  rintro ⟨pZ, h⟩
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
  dsimp only at hc
  rw [Polynomial.coeff_map, phi8plus_coeff_one] at hc
  exact (irrational_sqrt_two.ne_int (pZ.coeff 1)) hc.symm

theorem C_noninteger_defect : ¬ HasIntegerCoefficients C.q.poly := phi8minus_not_integer
theorem D_noninteger_defect : ¬ HasIntegerCoefficients D.q.poly := phi8plus_not_integer

end HGM.IllustrationProducts

namespace HGM.IllustrationProducts

open Polynomial FunctionGroup

/-- The red and blue interior angle multiplicities of the illustrated product. -/
def redA : Angle →₀ ℕ := Finsupp.single pi3 1 + Finsupp.single twoPi3 1
def redT : Angle →₀ ℕ := Finsupp.single pi3 1 + Finsupp.single pi2 1 + Finsupp.single twoPi3 1
def blue : Angle →₀ ℕ := Finsupp.single pi4 1 + Finsupp.single threePi4 1

private theorem defectProduct_single (θ : Angle) :
    FunctionGroup.defectProduct (Finsupp.single θ 1) = defectFactor θ := by
  simp only [FunctionGroup.defectProduct, Finsupp.prod_single_index, pow_zero, pow_one]

theorem A_angle_factorizations : A.p.poly = FunctionGroup.defectProduct redA ∧
    A.q.poly = FunctionGroup.defectProduct blue := by
  unfold redA blue
  rw [UnitCircle.defectProduct_add, UnitCircle.defectProduct_add,
    defectProduct_single, defectProduct_single, defectProduct_single, defectProduct_single]
  constructor
  · change defectFactor twoPi3 * defectFactor pi3 = defectFactor pi3 * defectFactor twoPi3
    exact mul_comm _ _
  · rfl

theorem T_angle_factorizations : T.p.poly = FunctionGroup.defectProduct redT ∧
    T.q.poly = FunctionGroup.defectProduct blue := by
  unfold redT blue
  rw [UnitCircle.defectProduct_add, UnitCircle.defectProduct_add, UnitCircle.defectProduct_add,
    defectProduct_single, defectProduct_single, defectProduct_single,
    defectProduct_single, defectProduct_single]
  constructor
  · change defectFactor twoPi3 * defectFactor pi2 * defectFactor pi3 =
      defectFactor pi3 * defectFactor pi2 * defectFactor twoPi3
    ring
  · rfl

theorem B_angle_factorizations : B.p.poly = FunctionGroup.defectProduct (Finsupp.single pi2 1) ∧
    B.q.poly = FunctionGroup.defectProduct 0 := by
  rw [defectProduct_single]
  exact ⟨rfl, by simp only [FunctionGroup.defectProduct, Finsupp.prod_zero_index]; rfl⟩

theorem C_angle_factorizations : C.p.poly = FunctionGroup.defectProduct (Finsupp.single pi3 1) ∧
    C.q.poly = FunctionGroup.defectProduct (Finsupp.single pi4 1) := by
  rw [defectProduct_single, defectProduct_single]
  exact ⟨rfl, rfl⟩

theorem D_angle_factorizations : D.p.poly = FunctionGroup.defectProduct (Finsupp.single twoPi3 1) ∧
    D.q.poly = FunctionGroup.defectProduct (Finsupp.single threePi4 1) := by
  rw [defectProduct_single, defectProduct_single]
  exact ⟨rfl, rfl⟩

theorem A_unitCircleRoots : UnitCircle.UnitCircleRoots A.p.poly ∧
    UnitCircle.UnitCircleRoots A.q.poly := by
  rw [A_angle_factorizations.1, A_angle_factorizations.2]
  exact ⟨UnitCircle.defectProduct_unitCircleRoots _, UnitCircle.defectProduct_unitCircleRoots _⟩

theorem T_unitCircleRoots : UnitCircle.UnitCircleRoots T.p.poly ∧
    UnitCircle.UnitCircleRoots T.q.poly := by
  rw [T_angle_factorizations.1, T_angle_factorizations.2]
  exact ⟨UnitCircle.defectProduct_unitCircleRoots _, UnitCircle.defectProduct_unitCircleRoots _⟩

/-- The chosen intrinsic angle multiplicities are exactly the displayed lists,
with coefficient one at each listed angle. -/
theorem T_angle_multiplicities :
    UnitCircle.angleMultiplicity T.p T_unitCircleRoots.1 = redT ∧
      UnitCircle.angleMultiplicity T.q T_unitCircleRoots.2 = blue := by
  constructor
  · apply FunctionGroup.defectProduct_injective
    rw [← UnitCircle.angleMultiplicity_factorization]
    exact T_angle_factorizations.1
  · apply FunctionGroup.defectProduct_injective
    rw [← UnitCircle.angleMultiplicity_factorization]
    exact T_angle_factorizations.2

@[simp] theorem reflect_pi4 : reflectAngle pi4 = threePi4 := by
  apply Subtype.ext
  change Real.pi - Real.pi / 4 = 3 * Real.pi / 4
  ring
@[simp] theorem reflect_threePi4 : reflectAngle threePi4 = pi4 := by
  rw [← reflect_pi4, reflectAngle_involutive]
@[simp] theorem reflect_pi3 : reflectAngle pi3 = twoPi3 := by
  apply Subtype.ext
  change Real.pi - Real.pi / 3 = 2 * Real.pi / 3
  ring
@[simp] theorem reflect_twoPi3 : reflectAngle twoPi3 = pi3 := by
  rw [← reflect_pi3, reflectAngle_involutive]
@[simp] theorem reflect_pi2 : reflectAngle pi2 = pi2 := by
  apply Subtype.ext
  change Real.pi - Real.pi / 2 = Real.pi / 2
  ring

/-- The exact red interior angle multiset is invariant under the negation reflection. -/
theorem T_red_reflection_symmetry : redT.mapDomain reflectAngle = redT := by
  classical
  simp only [redT, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    reflect_pi3, reflect_pi2, reflect_twoPi3]
  abel

/-- The exact blue interior angle multiset has the same reflection symmetry. -/
theorem T_blue_reflection_symmetry : blue.mapDomain reflectAngle = blue := by
  classical
  simp only [blue, Finsupp.mapDomain_add, Finsupp.mapDomain_single, reflect_pi4, reflect_threePi4]
  exact add_comm _ _

end HGM.IllustrationProducts

namespace HGM.IllustrationProducts

open Polynomial FunctionGroup

private theorem exact_angleMultiplicity (p : HGM.CorePoly) (hp : UnitCircle.UnitCircleRoots p.poly)
    (n : Angle →₀ ℕ) (h : p.poly = FunctionGroup.defectProduct n) :
    UnitCircle.angleMultiplicity p hp = n := by
  apply FunctionGroup.defectProduct_injective
  rw [← UnitCircle.angleMultiplicity_factorization]
  exact h

private theorem roots_of_angle_factorization (p : HGM.CorePoly) (n : Angle →₀ ℕ)
    (h : p.poly = FunctionGroup.defectProduct n) : UnitCircle.UnitCircleRoots p.poly := by
  rw [h]
  exact UnitCircle.defectProduct_unitCircleRoots n

theorem B_unitCircleRoots : UnitCircle.UnitCircleRoots B.p.poly ∧
    UnitCircle.UnitCircleRoots B.q.poly :=
  ⟨roots_of_angle_factorization _ _ B_angle_factorizations.1,
    roots_of_angle_factorization _ _ B_angle_factorizations.2⟩

theorem C_unitCircleRoots : UnitCircle.UnitCircleRoots C.p.poly ∧
    UnitCircle.UnitCircleRoots C.q.poly :=
  ⟨roots_of_angle_factorization _ _ C_angle_factorizations.1,
    roots_of_angle_factorization _ _ C_angle_factorizations.2⟩

theorem D_unitCircleRoots : UnitCircle.UnitCircleRoots D.p.poly ∧
    UnitCircle.UnitCircleRoots D.q.poly :=
  ⟨roots_of_angle_factorization _ _ D_angle_factorizations.1,
    roots_of_angle_factorization _ _ D_angle_factorizations.2⟩

theorem A_angle_multiplicities :
    UnitCircle.angleMultiplicity A.p A_unitCircleRoots.1 = redA ∧
      UnitCircle.angleMultiplicity A.q A_unitCircleRoots.2 = blue :=
  ⟨exact_angleMultiplicity _ _ _ A_angle_factorizations.1,
    exact_angleMultiplicity _ _ _ A_angle_factorizations.2⟩

theorem B_angle_multiplicities :
    UnitCircle.angleMultiplicity B.p B_unitCircleRoots.1 = Finsupp.single pi2 1 ∧
      UnitCircle.angleMultiplicity B.q B_unitCircleRoots.2 = 0 :=
  ⟨exact_angleMultiplicity _ _ _ B_angle_factorizations.1,
    exact_angleMultiplicity _ _ _ B_angle_factorizations.2⟩

theorem C_angle_multiplicities :
    UnitCircle.angleMultiplicity C.p C_unitCircleRoots.1 = Finsupp.single pi3 1 ∧
      UnitCircle.angleMultiplicity C.q C_unitCircleRoots.2 = Finsupp.single pi4 1 :=
  ⟨exact_angleMultiplicity _ _ _ C_angle_factorizations.1,
    exact_angleMultiplicity _ _ _ C_angle_factorizations.2⟩

theorem D_angle_multiplicities :
    UnitCircle.angleMultiplicity D.p D_unitCircleRoots.1 = Finsupp.single twoPi3 1 ∧
      UnitCircle.angleMultiplicity D.q D_unitCircleRoots.2 = Finsupp.single threePi4 1 :=
  ⟨exact_angleMultiplicity _ _ _ D_angle_factorizations.1,
    exact_angleMultiplicity _ _ _ D_angle_factorizations.2⟩

theorem Tdual_angle_factorizations : Tdual.p.poly = FunctionGroup.defectProduct blue ∧
    Tdual.q.poly = FunctionGroup.defectProduct redT :=
  ⟨T_angle_factorizations.2, T_angle_factorizations.1⟩

theorem T_lift_angle_factorizations : T.lift.p.poly = FunctionGroup.defectProduct redT ∧
    T.lift.q.poly = FunctionGroup.defectProduct blue := T_angle_factorizations

/-- The actual lift is the actual product with the elementary triple. -/
theorem T_product_lifting : T.product HGM.Triple.elementary = T.lift := T.product_elementary

theorem tower_lifting_factor : HGM.Triple.elementary.kappa1 = 1 ∧
    HGM.Triple.elementary.kappa2 = 1 ∧ HGM.Triple.elementary.W = HGM.Triple.L := by
  refine ⟨?_, ?_, HGM.Triple.elementary_W⟩
  all_goals change 1 - (1 : ℝ[X]).natDegree = 1
  all_goals rw [natDegree_one]

theorem tower_unit_has_no_roots : (1 : ℝ[X]).roots = 0 := Polynomial.roots_one

end HGM.IllustrationProducts

namespace HGM.IllustrationProducts
open Polynomial

/-- The exact quadratic splitting responsible for cancellation of irrational coefficients. -/
theorem phi8_split : phi8minus.poly * phi8plus.poly = cyclotomic 8 ℝ := phi8_eq_cyclotomic

theorem C_data : C.p.poly = cyclotomic 6 ℝ ∧
    C.q.poly = X ^ 2 - Polynomial.C (Real.sqrt 2) * X + 1 ∧ C.d = 5 :=
  ⟨phi6_eq_cyclotomic, phi8minus_poly, rfl⟩

theorem D_data : D.p.poly = cyclotomic 3 ℝ ∧
    D.q.poly = X ^ 2 + Polynomial.C (Real.sqrt 2) * X + 1 ∧ D.d = 3 :=
  ⟨phi3_eq_cyclotomic, phi8plus_poly, rfl⟩

end HGM.IllustrationProducts
