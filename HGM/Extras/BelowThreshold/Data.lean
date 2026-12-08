import HGM.Monoid.Triples.ProductExamples
import HGM.Core.Signature.CyclotomicCore
import HGM.Core.Reversible.ObservationFiniteOrder
import HGM.Core.Model.Lorentz

/-! # The literal below-threshold example `(1, Φ₁₀, 5)`

The rational rays used later are the candidate matrix in Bajpai--Nitsche,
Thin Monodromy in O(5), §4.1.8. Their properties are proved over the actual
companion realization, rather than imported as a thinness assertion.
-/

noncomputable section

namespace HGM.Extras.BelowThreshold

open Polynomial HGM.CompanionCoordinates HGM.ProductExamples

def denominatorDefect : CorePoly := defect5.vee

@[simp] theorem denominator_poly : denominatorDefect.poly = X^4-X^3+X^2-X+1 := by
  simp [denominatorDefect, CorePoly.vee_poly, defect5, phi5]; ring

@[simp] theorem denominator_degree : denominatorDefect.poly.natDegree = 4 := by
  change defect5.vee.poly.natDegree = 4
  rw [CorePoly.vee_natDegree]
  exact phi5_degree

private theorem cyclotomic_five : cyclotomic 5 ℝ = X^4+X^3+X^2+X+1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]
  norm_num [Finset.sum_range_succ]
  ring

theorem denominator_cyclotomic : denominatorDefect.poly = cyclotomic 10 ℝ := by
  rw [denominator_poly]
  symm
  apply mul_right_cancel₀ (cyclotomic_ne_zero 5 ℝ)
  rw [show 10 = 5*2 by rfl,
    ← cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (by norm_num), cyclotomic_five]
  simp
  ring

def triple : HGM.Triple := unitTriple denominatorDefect 5 (by decide)
  (by rw [denominator_degree]; decide)

@[simp] theorem triple_p : triple.p.poly = 1 := rfl
@[simp] theorem triple_q : triple.q.poly = X^4-X^3+X^2-X+1 := denominator_poly
@[simp] theorem triple_d : triple.d = 5 := rfl
@[simp] theorem triple_kappa1 : triple.kappa1 = 5 := by
  change 5 - (1 : ℝ[X]).natDegree = 5
  norm_num
@[simp] theorem triple_kappa2 : triple.kappa2 = 1 := by
  change 5 - denominatorDefect.poly.natDegree = 1
  rw [denominator_degree]
@[simp] theorem triple_f : triple.f = (X-1)^5 := by
  rw [Triple.f, triple_kappa1, triple_p]
  simp
@[simp] theorem triple_g : triple.g = X^5+1 := by
  rw [Triple.g, triple_kappa2, triple_q]
  norm_num
  ring

theorem triple_admissible : triple.Admissible := by
  change 0 < triple.kappa2
  rw [triple_kappa2]
  decide

theorem triple_unitCircle : triple.UnitCircle := by
  constructor
  · intro z hz
    simp at hz
  · change UnitCircle.UnitCircleRoots denominatorDefect.poly
    rw [denominator_cyclotomic]
    exact CyclotomicCore.cyclotomic_unitCircleRoots 10 (by decide)

abbrev Vec := Fin 5 → ℝ
def raw : RankOneSystem Vec := CompanionCoordinates.system triple (n := 4) rfl

@[simp] theorem index_two (h : 2 < 5) : (⟨2,h⟩ : Fin 5) = 2 := Fin.ext rfl
@[simp] theorem index_three (h : 3 < 5) : (⟨3,h⟩ : Fin 5) = 3 := Fin.ext rfl
@[simp] theorem index_four (h : 4 < 5) : (⟨4,h⟩ : Fin 5) = 4 := Fin.ext rfl

@[simp] theorem raw_type : raw.ν = -1 := by
  change (-1 : ℝ)^5 = -1
  norm_num

@[simp] theorem raw_X (v : Vec) : raw.X v = ![v 4,-v 0,-v 1,-v 2,-v 3] := by
  unfold raw
  rw [system_X_apply, triple_g]
  ext i
  fin_cases i <;> norm_num [companion, coefficients, Polynomial.coeff_one, Polynomial.coeff_X,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go,
    Fin.last, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.rev]; rfl

@[simp] theorem raw_E (v : Vec) : raw.E v = ![-v 0,v 4,v 3,v 2,v 1] := by
  unfold raw
  rw [system_E_apply, triple_g]
  ext i
  fin_cases i <;> norm_num [Elinear, companion, coefficients, reversal_apply,
    Polynomial.coeff_one, Polynomial.coeff_X, Matrix.vecCons, Fin.cons, Fin.cases,
    Fin.induction, Fin.induction.go, Fin.last, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.rev]

@[simp] theorem raw_e : raw.e = ![-2,5,-10,10,-5] := by
  change seed triple.f triple.g 4 = _
  rw [triple_f, triple_g]
  have hf : (X-1 : ℝ[X])^5 = X^5-5*X^4+10*X^3-10*X^2+5*X-1 := by ring
  rw [hf]
  ext i
  fin_cases i <;> norm_num [seed, coefficients, Polynomial.coeff_one, Polynomial.coeff_X,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go,
    Fin.last, Fin.succ, Fin.castSucc, Fin.rev]

@[simp] theorem raw_phi (v : Vec) : raw.φ v = v 0 := by
  exact congrArg (fun f : Module.Dual ℝ Vec => f v) (system_phi triple rfl)

@[simp] theorem raw_c (v : Vec) : raw.c v = -(v 0+v 1+v 2+v 3+v 4)/2 := by
  change observation (triple.g.eval 1) v = _
  rw [triple_g, observation_apply, total_apply]
  norm_num [Fin.sum_univ_succ, Fin.succ, Fin.castSucc]; ring

@[simp] theorem raw_h (v : Vec) : raw.h v = (v 1+v 2+v 3+v 4-v 0)/2 := by
  have hh := raw.φ_apply v
  rw [raw_phi, raw_c] at hh
  linarith

@[simp] theorem raw_U (v : Vec) : raw.U v = v + v 0 • ![-2,5,-10,10,-5] := by
  rw [RankOneSystem.U_apply, raw_phi, raw_e]

theorem raw_period : raw.X.toLinearMap ^ 5 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext i
  fin_cases i <;> norm_num [pow_succ', Module.End.mul_apply, raw_X,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

theorem raw_least_period (k : ℕ) (hk : 0 < k)
    (hp : raw.X.toLinearMap ^ k = LinearMap.id) : 5 ≤ k := by
  by_contra h
  have hlt : k < 5 := by omega
  interval_cases k <;>
    have hh := congrArg (fun f : Module.End ℝ Vec => f ![1,0,0,0,0] 0) hp
  all_goals norm_num [pow_succ', Module.End.mul_apply, raw_X,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] at hh

/-- The actual coordinate dictionary to the canonical recurrence system. -/
def observationHom : ObservationCones.SystemHom raw triple.system where
  toLinearMap := (CompanionCoordinates.sigma triple rfl).toLinearMap
  map_X := sigma_X triple rfl
  map_E := sigma_E triple rfl
  map_e := sigma_e triple rfl
  pull_c := sigma_c triple rfl

end HGM.Extras.BelowThreshold
