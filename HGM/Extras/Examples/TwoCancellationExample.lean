import HGM.Monoid.Products.PairedReachability
import Mathlib.Tactic.ComputeDegree

/-! # The same product, two different reductions

The exact triples and dimensions in `ex:two-cancellations`.  All dimensions
refer to the actual paired sequence models and their reachable and invisible
subspaces.
-/

noncomputable section
open Polynomial

namespace HGM.TwoCancellationExample

/-- The third cyclotomic polynomial occurring in the example. -/
def phi3 : ℝ[X] := X ^ 2 + X + 1

@[simp] theorem phi3_natDegree : phi3.natDegree = 2 := by
  unfold phi3
  compute_degree
  norm_num

theorem phi3_monic : phi3.Monic := by
  unfold phi3
  monicity
  norm_num

theorem phi3_reverse : phi3.reverse = phi3 := by
  unfold Polynomial.reverse
  rw [phi3_natDegree]
  have hp : phi3 = (X ^ 2 + X ^ 1 + X ^ 0 : ℝ[X]) := by simp [phi3]
  rw [hp, reflect_add, reflect_add, reflect_monomial, reflect_monomial, reflect_monomial]
  norm_num [Polynomial.revAt_le]
  ring

/-- `Phi₃` is an admissible defect, including its endpoint conditions. -/
def defect3 : CorePoly where
  poly := phi3
  monic := phi3_monic
  reciprocal := phi3_reverse
  even_degree := by rw [phi3_natDegree]; exact ⟨1, rfl⟩
  at_one_ne_zero := by norm_num [phi3]
  at_neg_one_ne_zero := by norm_num [phi3]

@[simp] theorem defect3_poly : defect3.poly = phi3 := rfl

/-- The first triple of `ex:two-cancellations`: `(Phi₃,1,3)`. -/
def T : Triple where
  p := defect3
  q := CorePoly.one
  d := 3
  coprime := isCoprime_one_right
  p_degree_lt := by simp
  q_degree_le := by simp

/-- The second triple of `ex:two-cancellations`: `(1,Phi₃,3)`. -/
def S : Triple where
  p := CorePoly.one
  q := defect3
  d := 3
  coprime := isCoprime_one_left
  p_degree_lt := by simp
  q_degree_le := by simp

/-- Their common reduced product `(1,1,4)`. -/
def four : Triple where
  p := CorePoly.one
  q := CorePoly.one
  d := 4
  coprime := isCoprime_one_left
  p_degree_lt := by simp
  q_degree_le := by simp

@[simp] theorem T_d : T.d = 3 := rfl
@[simp] theorem S_d : S.d = 3 := rfl
@[simp] theorem four_d : four.d = 4 := rfl

/-- In the order `T,S`, the unreached factor is exactly `Phi₃`. -/
@[simp] theorem TS_r12 : T.p.gcd S.q = defect3 := by
  apply CorePoly.ext
  change GCDMonoid.gcd phi3 phi3 = phi3
  rw [gcd_same, phi3_monic.normalize_eq_self]

/-- In the order `T,S`, the invisible factor is the unit polynomial. -/
@[simp] theorem TS_r21 : S.p.gcd T.q = CorePoly.one := by
  apply CorePoly.ext
  simp [S, T]

/-- The full polynomial cancellation of the product is `Phi₃`. -/
@[simp] theorem TS_cancellation : T.cancellation S = defect3 := by
  apply CorePoly.ext
  change GCDMonoid.gcd (phi3 * 1) (1 * phi3) = phi3
  rw [mul_one, one_mul, gcd_same, phi3_monic.normalize_eq_self]

/-- The reduced product is literally `(1,1,4)`. -/
theorem product_TS : T.product S = four := by
  apply Triple.ext
  · apply CorePoly.ext
    rw [Triple.product_p_poly, TS_cancellation]
    change (phi3 * 1) / phi3 = 1
    rw [mul_one, EuclideanDomain.div_self phi3_monic.ne_zero]
  · apply CorePoly.ext
    rw [Triple.product_q_poly, TS_cancellation]
    change (1 * phi3) / phi3 = 1
    rw [one_mul, EuclideanDomain.div_self phi3_monic.ne_zero]
  · rw [Triple.product_d, TS_cancellation]
    norm_num

/-- The reverse order has the same four-dimensional reduced product. -/
theorem product_ST : S.product T = four := by
  rw [Triple.product_comm]
  exact product_TS

/-- The pair space before either reduction has dimension six. -/
theorem pair_finrank_TS : Module.finrank ℝ (T.ModelSpace × S.ModelSpace) = 6 := by
  rw [Module.finrank_prod, T.model_finrank, S.model_finrank]
  rfl

/-- The reversed pair space also has dimension six. -/
theorem pair_finrank_ST : Module.finrank ℝ (S.ModelSpace × T.ModelSpace) = 6 := by
  rw [Module.finrank_prod, S.model_finrank, T.model_finrank]
  rfl

/-- In the order `T,S`, only four dimensions are reachable. -/
theorem reachable_finrank_TS :
    Module.finrank ℝ (Coupled.coupled T.system S.system).reachable = 4 := by
  rw [T.paired_reachable_finrank S, TS_r12]
  norm_num

/-- In the order `T,S`, observation has zero-dimensional kernel. -/
theorem invisible_finrank_TS :
    Module.finrank ℝ (Coupled.coupled T.system S.system).invisible = 0 := by
  rw [T.paired_invisible_finrank S, TS_r21]
  simp

/-- The observation map in the order `T,S` is injective on the whole pair space. -/
theorem observation_injective_TS :
    Function.Injective (Coupled.coupled T.system S.system).observation := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp invisible_finrank_TS

/-- In the reverse order, all six dimensions are reachable. -/
theorem reachable_finrank_ST :
    Module.finrank ℝ (Coupled.coupled S.system T.system).reachable = 6 := by
  rw [S.paired_reachable_finrank T, TS_r21]
  norm_num

/-- The reverse ordering reaches every state in its pair space. -/
theorem reachable_eq_top_ST :
    (Coupled.coupled S.system T.system).reachable = ⊤ := by
  exact Submodule.eq_top_of_finrank_eq (reachable_finrank_ST.trans pair_finrank_ST.symm)

/-- In the reverse order, observation removes a two-dimensional kernel. -/
theorem invisible_finrank_ST :
    Module.finrank ℝ (Coupled.coupled S.system T.system).invisible = 2 := by
  rw [S.paired_invisible_finrank T, TS_r12]
  exact phi3_natDegree

/-- The sequence model obtained from either order has dimension four. -/
theorem product_model_finrank : Module.finrank ℝ four.ModelSpace = 4 :=
  four.model_finrank

end HGM.TwoCancellationExample
