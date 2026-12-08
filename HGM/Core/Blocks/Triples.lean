import HGM.Core.Blocks.Basic
import HGM.Core.FreeGroups.FunctionGroup

/-! # Constructing an admissible triple from block angles

The optional endpoint quadratics are removed from the defects, where they
increase the corresponding endpoint multiplicity from one to three.  This supplies the
polynomial construction implicit in `def:blocks-block`.
-/

noncomputable section
open Polynomial
open scoped BigOperators

namespace HGM.Blocks

/-- The angle factor `P_θ(t)`, with both endpoint values included. -/
def anglePolynomial (θ : ℝ) : ℝ[X] :=
  X ^ 2 + C (2 * Real.cos θ) * X + 1

@[simp] theorem anglePolynomial_zero : anglePolynomial 0 = (X + 1 : ℝ[X]) ^ 2 := by
  norm_num [anglePolynomial, map_ofNat]
  ring

@[simp] theorem anglePolynomial_pi : anglePolynomial Real.pi = (1 - X : ℝ[X]) ^ 2 := by
  norm_num [anglePolynomial, map_ofNat]
  ring

@[simp] theorem rootQuadratic_comp_negX (θ : ℝ) :
    (rootQuadratic θ).comp (-X) = anglePolynomial θ := by
  simp [rootQuadratic, anglePolynomial]

private def defectListProduct : List HGM.CorePoly → HGM.CorePoly
  | [] => HGM.CorePoly.one
  | p :: ps => HGM.CorePoly.mul p (defectListProduct ps)

private theorem defectListProduct_poly (ps : List HGM.CorePoly) :
    (defectListProduct ps).poly = (ps.map HGM.CorePoly.poly).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [defectListProduct, ih]

/-- A finite indexed product of actual defects. -/
def defectProduct {s : ℕ} (p : Fin s → HGM.CorePoly) : HGM.CorePoly :=
  defectListProduct (List.ofFn p)

@[simp] theorem defectProduct_poly {s : ℕ} (p : Fin s → HGM.CorePoly) :
    (defectProduct p).poly = ∏ i, (p i).poly := by
  simp [defectProduct, defectListProduct_poly, List.map_ofFn, List.prod_ofFn]

namespace AngleBlock

variable {s : ℕ} (B : AngleBlock s)

/-- Remove the `a=0` endpoint before forming the first defect. -/
def aDefect (i : Fin s) : HGM.CorePoly :=
  if h : B.a i = 0 then HGM.CorePoly.one else
    HGM.FunctionGroup.angleDefect
      ⟨B.a i, lt_of_le_of_ne (B.a_nonneg i) (Ne.symm h), B.a_lt_pi i⟩

/-- Remove the `b=π` endpoint before forming the second defect. -/
def bDefect (i : Fin s) : HGM.CorePoly :=
  if h : B.b i = Real.pi then HGM.CorePoly.one else
    HGM.FunctionGroup.angleDefect
      ⟨B.b i, B.b_pos i, lt_of_le_of_ne (B.b_le_pi i) h⟩

@[simp] theorem aDefect_poly (i : Fin s) :
    (B.aDefect i).poly = if B.a i = 0 then 1 else rootQuadratic (B.a i) := by
  unfold aDefect
  split_ifs <;> rfl

@[simp] theorem bDefect_poly (i : Fin s) :
    (B.bDefect i).poly = if B.b i = Real.pi then 1 else rootQuadratic (B.b i) := by
  unfold bDefect
  split_ifs <;> rfl

/-- The first defect, containing precisely the nonzero `a` angles. -/
def p : HGM.CorePoly := defectProduct B.aDefect

/-- The second defect, containing precisely the non-`π` `b` angles. -/
def q : HGM.CorePoly := defectProduct B.bDefect

@[simp] theorem p_poly : B.p.poly = ∏ i, (B.aDefect i).poly := defectProduct_poly _
@[simp] theorem q_poly : B.q.poly = ∏ i, (B.bDefect i).poly := defectProduct_poly _

theorem p_natDegree_le : B.p.poly.natDegree ≤ 2 * s := by
  rw [p_poly, natDegree_prod_of_monic _ _ (fun i _ => (B.aDefect i).monic)]
  calc
    (∑ i, (B.aDefect i).poly.natDegree) ≤ ∑ _i : Fin s, 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [aDefect_poly]
      split_ifs <;> simp
    _ = 2 * s := by simp [Nat.mul_comm]

theorem q_natDegree_le : B.q.poly.natDegree ≤ 2 * s := by
  rw [q_poly, natDegree_prod_of_monic _ _ (fun i _ => (B.bDefect i).monic)]
  calc
    (∑ i, (B.bDefect i).poly.natDegree) ≤ ∑ _i : Fin s, 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [bDefect_poly]
      split_ifs <;> simp
    _ = 2 * s := by simp [Nat.mul_comm]

theorem aDefect_bDefect_coprime (i j : Fin s) :
    IsCoprime (B.aDefect i).poly (B.bDefect j).poly := by
  unfold aDefect bDefect
  split_ifs
  all_goals try exact isCoprime_one_left
  all_goals try exact isCoprime_one_right
  apply HGM.FunctionGroup.defectFactor_coprime
  intro heq
  exact B.a_ne_b i j (congrArg Subtype.val heq)

theorem p_q_coprime : IsCoprime B.p.poly B.q.poly := by
  rw [p_poly, q_poly]
  exact IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ =>
    B.aDefect_bDefect_coprime i j

/-- The admissible triple canonically constructed from alternating block angles. -/
def toTriple : HGM.Triple where
  p := B.p
  q := B.q
  d := 2 * s + 1
  coprime := B.p_q_coprime
  p_degree_lt := lt_of_le_of_lt B.p_natDegree_le (by omega)
  q_degree_le := B.q_natDegree_le.trans (by omega)

@[simp] theorem toTriple_dim : B.toTriple.d = 2 * s + 1 := rfl
@[simp] theorem toTriple_p : B.toTriple.p = B.p := rfl
@[simp] theorem toTriple_q : B.toTriple.q = B.q := rfl

/-- Removing the zero endpoint leaves its quadratic as a separate square. -/
theorem prod_a_factors :
    (∏ i, rootQuadratic (B.a i)) =
      (if B.a B.first = 0 then (X - 1 : ℝ[X]) ^ 2 else 1) * B.p.poly := by
  classical
  have hterm : ∀ i, rootQuadratic (B.a i) =
      (if B.a i = 0 then (X - 1 : ℝ[X]) ^ 2 else 1) * (B.aDefect i).poly := by
    intro i
    rw [aDefect_poly]
    split_ifs with hi
    · simp [hi]
    · simp
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← p_poly]
  congr 1
  by_cases hfirst : B.a B.first = 0
  · have heq : ∀ i, B.a i = 0 ↔ i = B.first := by
      intro i
      rw [B.a_eq_zero_iff]
      simp only [hfirst, and_true]
    simp_rw [heq]
    simp
  · have hneq : ∀ i, B.a i ≠ 0 := fun i hi => hfirst ((B.a_eq_zero_iff i).mp hi).2
    simp [hneq]

/-- Removing the `π` endpoint leaves its quadratic as a separate square. -/
theorem prod_b_factors :
    (∏ i, rootQuadratic (B.b i)) =
      (if B.b B.last = Real.pi then (X + 1 : ℝ[X]) ^ 2 else 1) * B.q.poly := by
  classical
  have hterm : ∀ i, rootQuadratic (B.b i) =
      (if B.b i = Real.pi then (X + 1 : ℝ[X]) ^ 2 else 1) * (B.bDefect i).poly := by
    intro i
    rw [bDefect_poly]
    split_ifs with hi
    · simp [hi]
    · simp
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, ← q_poly]
  congr 1
  by_cases hlast : B.b B.last = Real.pi
  · have heq : ∀ i, B.b i = Real.pi ↔ i = B.last := by
      intro i
      rw [B.b_eq_pi_iff]
      simp only [hlast, and_true]
    simp_rw [heq]
    simp
  · have hneq : ∀ i, B.b i ≠ Real.pi := fun i hi => hlast ((B.b_eq_pi_iff i).mp hi).2
    simp [hneq]

/-- First spectral factorization after assigning the endpoint to the endpoint multiplicity. -/
theorem f_factorization : B.f =
    (X - 1) ^ (if B.a B.first = 0 then 3 else 1) * B.p.poly := by
  rw [f, prod_a_factors]
  split_ifs <;> simp [pow_succ, mul_assoc]

/-- Second spectral factorization after assigning the endpoint to the endpoint multiplicity. -/
theorem g_factorization : B.g =
    (X + 1) ^ (if B.b B.last = Real.pi then 3 else 1) * B.q.poly := by
  rw [g, prod_b_factors]
  split_ifs <;> simp [pow_succ, mul_assoc]

theorem toTriple_kappa1 :
    B.toTriple.kappa1 = if B.a B.first = 0 then 3 else 1 := by
  have hdeg := congrArg Polynomial.natDegree B.f_factorization
  have hx : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hlin : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  rw [B.f_natDegree, natDegree_mul (hx.pow _).ne_zero B.p.ne_zero, natDegree_pow, hlin,
    mul_one] at hdeg
  change 2 * s + 1 - B.p.poly.natDegree = _
  omega

theorem toTriple_kappa2 :
    B.toTriple.kappa2 = if B.b B.last = Real.pi then 3 else 1 := by
  have hdeg := congrArg Polynomial.natDegree B.g_factorization
  have hx : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  have hlin : (X + 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℝ)
  rw [B.g_natDegree, natDegree_mul (hx.pow _).ne_zero B.q.ne_zero, natDegree_pow, hlin,
    mul_one] at hdeg
  change 2 * s + 1 - B.q.poly.natDegree = _
  omega

@[simp] theorem toTriple_f : B.toTriple.f = B.f := by
  rw [HGM.Triple.f, toTriple_kappa1, toTriple_p, ← f_factorization]

@[simp] theorem toTriple_g : B.toTriple.g = B.g := by
  rw [HGM.Triple.g, toTriple_kappa2, toTriple_q, ← g_factorization]

/-- Every alternating angle array actually defines a hyperbolic block triple. -/
theorem toTriple_isHyperbolicBlock : IsHyperbolicBlock B.toTriple :=
  ⟨s, B, rfl, B.toTriple_f, B.toTriple_g⟩

theorem toTriple_admissible : B.toTriple.Admissible :=
  B.toTriple_isHyperbolicBlock.admissible

/-- The function of a block is `L ∏ P_a/P_b`, including endpoint factors,
as asserted in the prose following `def:blocks-block`. -/
theorem W_formula {T : HGM.Triple} (hf : T.f = B.f) (hg : T.g = B.g) :
    T.W = HGM.Triple.L * ∏ i,
      (algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial (B.a i)) /
        algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial (B.b i))) := by
  have hdim : T.d = 2 * s + 1 := by
    simpa using congrArg Polynomial.natDegree hf
  have hodd : Odd T.d := ⟨s, hdim⟩
  have hnu : T.nu = -1 := hodd.neg_one_pow
  have hn : C T.nu * T.f.comp (-X) = (X + 1) * ∏ i, anglePolynomial (B.a i) := by
    rw [hnu, hf, f, mul_comp, prod_comp]
    simp only [sub_comp, X_comp, one_comp, rootQuadratic_comp_negX, C_neg, C_1]
    ring
  have hd : T.g.comp (-X) = (1 - X) * ∏ i, anglePolynomial (B.b i) := by
    rw [hg, g, mul_comp, prod_comp]
    simp only [add_comp, X_comp, one_comp, rootQuadratic_comp_negX]
    ring
  rw [HGM.Triple.W, hn, hd, HGM.Triple.L]
  simp only [map_mul, map_prod, Finset.prod_div_distrib]
  rw [div_mul_div_comm]

@[simp] theorem toTriple_W : B.toTriple.W = HGM.Triple.L * ∏ i,
    (algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial (B.a i)) /
      algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial (B.b i))) :=
  B.W_formula B.toTriple_f B.toTriple_g

/-- Any triple with the block's first spectral polynomial has exactly the
endpoint-free first defect constructed above. -/
theorem p_poly_of_f_eq {T : HGM.Triple} (hf : T.f = B.f) : T.p.poly = B.p.poly := by
  have heq := hf
  rw [HGM.Triple.f, block_kappa1 B hf, B.f_factorization] at heq
  have hx : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  exact mul_left_cancel₀ (hx.pow _).ne_zero heq

/-- Any triple with the block's second spectral polynomial has exactly the
endpoint-free second defect constructed above. -/
theorem q_poly_of_g_eq {T : HGM.Triple} (hg : T.g = B.g) : T.q.poly = B.q.poly := by
  have heq := hg
  rw [HGM.Triple.g, block_kappa2 B hg, B.g_factorization] at heq
  have hx : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  exact mul_left_cancel₀ (hx.pow _).ne_zero heq

end AngleBlock

/-- The both-endpoint dimension-three block in the example following
`def:blocks-block`. -/
def endpointBlock : AngleBlock 1 where
  nonempty := le_rfl
  a := fun _ => 0
  b := fun _ => Real.pi
  a_nonneg := fun _ => le_rfl
  a_lt_b := fun _ => Real.pi_pos
  b_le_pi := fun _ => le_rfl
  alternating := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    omega

@[simp] theorem endpointBlock_p : endpointBlock.toTriple.p.poly = 1 := by
  simp [AngleBlock.p_poly, AngleBlock.aDefect_poly, endpointBlock]

@[simp] theorem endpointBlock_q : endpointBlock.toTriple.q.poly = 1 := by
  simp [AngleBlock.q_poly, AngleBlock.bDefect_poly, endpointBlock]

@[simp] theorem endpointBlock_dimension : endpointBlock.toTriple.d = 3 := rfl

/-- The function of `(1,1,3)` is exactly `L³`. -/
theorem endpointBlock_W : endpointBlock.toTriple.W = HGM.Triple.L ^ 3 := by
  have hratio :
      algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial 0) /
        algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial Real.pi) = HGM.Triple.L ^ 2 := by
    rw [anglePolynomial_zero, anglePolynomial_pi, map_pow, map_pow, ← div_pow]
    rfl
  rw [AngleBlock.toTriple_W]
  simp only [Fin.prod_univ_one]
  change HGM.Triple.L *
    (algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial 0) /
      algebraMap ℝ[X] (RatFunc ℝ) (anglePolynomial Real.pi)) = HGM.Triple.L ^ 3
  rw [hratio]
  ring

end HGM.Blocks
