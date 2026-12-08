import HGM.Extras.BelowThreshold.Data
import HGM.Monoid.Triples.FiniteConeClosure
import HGM.Monoid.Systems.SequencesCyclicity
import HGM.Monoid.Systems.MorphismsTransport
import HGM.Core.Reversible.Separation

/-! # An exact rational finite-order cone for the below-threshold example

The finite identities below validate every return on the supplied rays.
They therefore prove invariance of the entire cone, independently of any
finite observation prefix or any previously asserted thinness result.
-/

noncomputable section
namespace HGM.Extras.BelowThreshold
open HGM.ConeSystems HGM.FiniteCertificates

def ray (i : Fin 12) : Vec :=
  match i.val with
  | 0 => ![-10,15,-53,71,-43]
  | 1 => ![-10,43,-71,53,-15]
  | 2 => ![-1,1,-4,6,-4]
  | 3 => ![-1,4,-6,4,-1]
  | 4 => ![0,1,-3,3,-1]
  | 5 => ![0,1,-2,2,-1]
  | 6 => ![-1,5,-9,8,-3]
  | 7 => ![-3,14,-25,21,-7]
  | 8 => ![-7,32,-56,45,-14]
  | 9 => ![-7,14,-45,56,-32]
  | 10 => ![-3,7,-21,25,-14]
  | _ => ![-1,3,-8,9,-5]

set_option maxHeartbeats 2000000 in
def returnIndex (k : Fin 4) (i : Fin 12) (j : Fin 5) : Fin 12 :=
  match k.val, i.val with
  | 0, 0 => ![3,4,5,7,11] j
  | 0, 1 => ![1,3,4,0,0] j
  | 0, 2 => ![4,7,11,0,0] j
  | 0, 3 => ![3,0,0,0,0] j
  | 0, 4 => ![3,4,0,0,0] j
  | 0, 5 => ![6,0,0,0,0] j
  | 0, 6 => ![7,0,0,0,0] j
  | 0, 7 => ![8,0,0,0,0] j
  | 0, 8 => ![1,3,4,7,0] j
  | 0, 9 => ![1,2,4,5,0] j
  | 0, 10 => ![3,4,5,7,10] j
  | 0, 11 => ![3,4,6,11,0] j
  | 1, 0 => ![4,5,6,7,10] j
  | 1, 1 => ![2,4,6,7,11] j
  | 1, 2 => ![4,5,7,10,0] j
  | 1, 3 => ![4,7,11,0,0] j
  | 1, 4 => ![3,4,6,10,0] j
  | 1, 5 => ![3,4,11,0,0] j
  | 1, 6 => ![2,3,4,5,0] j
  | 1, 7 => ![4,5,8,9,0] j
  | 1, 8 => ![4,5,6,8,9] j
  | 1, 9 => ![3,4,6,9,11] j
  | 1, 10 => ![4,5,7,10,0] j
  | 1, 11 => ![2,3,4,5,0] j
  | 2, 0 => ![3,4,6,10,11] j
  | 2, 1 => ![4,5,7,10,11] j
  | 2, 2 => ![4,6,10,0,0] j
  | 2, 3 => ![4,5,7,10,0] j
  | 2, 4 => ![2,4,7,11,0] j
  | 2, 5 => ![2,4,6,0,0] j
  | 2, 6 => ![2,3,4,5,0] j
  | 2, 7 => ![4,5,7,10,0] j
  | 2, 8 => ![2,4,6,8,11] j
  | 2, 9 => ![4,5,8,9,11] j
  | 2, 10 => ![4,5,8,9,0] j
  | 2, 11 => ![2,3,4,5,0] j
  | 3, 0 => ![0,2,4,0,0] j
  | 3, 1 => ![2,4,5,6,10] j
  | 3, 2 => ![2,0,0,0,0] j
  | 3, 3 => ![4,6,10,0,0] j
  | 3, 4 => ![2,4,0,0,0] j
  | 3, 5 => ![11,0,0,0,0] j
  | 3, 6 => ![2,4,6,11,0] j
  | 3, 7 => ![2,4,5,7,10] j
  | 3, 8 => ![0,3,4,5,0] j
  | 3, 9 => ![0,2,4,10,0] j
  | 3, 10 => ![9,0,0,0,0] j
  | 3, 11 => ![10,0,0,0,0] j
  | _, _ => 0

set_option maxHeartbeats 2000000 in
def returnCoeff (k : Fin 4) (i : Fin 12) (j : Fin 5) : ℝ :=
  match k.val, i.val with
  | 0, 0 => ![6,24,1,9,10] j
  | 0, 1 => ![1,5,2,0,0] j
  | 0, 2 => ![2,1,1,0,0] j
  | 0, 3 => ![1,0,0,0,0] j
  | 0, 4 => ![1,1,0,0,0] j
  | 0, 5 => ![1,0,0,0,0] j
  | 0, 6 => ![1,0,0,0,0] j
  | 0, 7 => ![1,0,0,0,0] j
  | 0, 8 => ![1,1,2,1,0] j
  | 0, 9 => ![5/2,7,47/2,15,0] j
  | 0, 10 => ![5,8,4,2,1] j
  | 0, 11 => ![2,3,2,1,0] j
  | 1, 0 => ![37,19,5,11,11] j
  | 1, 1 => ![1,28,5,11,14] j
  | 1, 2 => ![3,2,1,1,0] j
  | 1, 3 => ![2,1,1,0,0] j
  | 1, 4 => ![1/3,2,5/3,1/3,0] j
  | 1, 5 => ![1,2,1,0,0] j
  | 1, 6 => ![3,5,9,5,0] j
  | 1, 7 => ![10,10,2,1,0] j
  | 1, 8 => ![22,18,3,4,2] j
  | 1, 9 => ![9,41,22,2,11] j
  | 1, 10 => ![40/3,20/3,14/3,11/3,0] j
  | 1, 11 => ![4,5,11,5,0] j
  | 2, 0 => ![1,28,14,11,5] j
  | 2, 1 => ![37,19,11,11,5] j
  | 2, 2 => ![2,1,1,0,0] j
  | 2, 3 => ![3,2,1,1,0] j
  | 2, 4 => ![1/3,2,1/3,5/3,0] j
  | 2, 5 => ![1,2,1,0,0] j
  | 2, 6 => ![5,4,11,5,0] j
  | 2, 7 => ![40/3,20/3,11/3,14/3,0] j
  | 2, 8 => ![9,41,11,2,22] j
  | 2, 9 => ![22,18,2,4,3] j
  | 2, 10 => ![10,10,1,2,0] j
  | 2, 11 => ![5,3,9,5,0] j
  | 3, 0 => ![1,5,2,0,0] j
  | 3, 1 => ![6,24,1,10,9] j
  | 3, 2 => ![1,0,0,0,0] j
  | 3, 3 => ![2,1,1,0,0] j
  | 3, 4 => ![1,1,0,0,0] j
  | 3, 5 => ![1,0,0,0,0] j
  | 3, 6 => ![2,3,1,2,0] j
  | 3, 7 => ![5,8,4,1,2] j
  | 3, 8 => ![5/2,7,47/2,15,0] j
  | 3, 9 => ![1,1,2,1,0] j
  | 3, 10 => ![1,0,0,0,0] j
  | 3, 11 => ![1,0,0,0,0] j
  | _, _ => 0

def generators : Finset Vec := by
  classical
  exact Finset.univ.image ray
def cone : PointedCone ℝ Vec := PointedCone.span ℝ (Set.range ray)

theorem cone_eq_finiteCone : cone = finiteCone generators := by
  classical
  simp only [cone, finiteCone, generators, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem ray_mem (i : Fin 12) : ray i ∈ cone := by
  apply PointedCone.subset_span
  exact ⟨i, rfl⟩

theorem cone_nonnegative (l : Vec →ₗ[ℝ] ℝ) (h : ∀ i, 0 ≤ l (ray i)) :
    ∀ v ∈ cone, 0 ≤ l v := by
  change PointedCone.span ℝ (Set.range ray) ≤ nonnegative l
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

theorem cone_map (L : Vec →ₗ[ℝ] Vec) (h : ∀ i, L (ray i) ∈ cone) :
    ∀ v ∈ cone, L v ∈ cone := by
  have hh : cone.map L ≤ cone := by
    rw [cone, map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
    exact h i
  exact fun v hv => hh ⟨v, hv, rfl⟩

set_option maxHeartbeats 2000000 in
theorem returnCoeff_nonnegative (k : Fin 4) (i : Fin 12) (j : Fin 5) :
    0 ≤ returnCoeff k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [returnCoeff, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0+f 1+f 2+f 3+f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  norm_num [Fin.succ]; ring

set_option maxHeartbeats 4000000 in
theorem return_identity (k : Fin 4) (i : Fin 12) :
    -(raw.U ((raw.X.toLinearMap ^ (k.val+1)) (ray i))) =
      ∑ j : Fin 5, returnCoeff k i j • ray (returnIndex k i j) := by
  fin_cases k <;> fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [returnCoeff, returnIndex, ray, pow_succ', pow_zero, Module.End.one_apply, Module.End.mul_apply,
      raw_X, raw_U, sum_five, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]

theorem return_ray_mem (k : Fin 4) (i : Fin 12) :
    -(raw.U ((raw.X.toLinearMap ^ (k.val+1)) (ray i))) ∈ cone := by
  rw [return_identity]
  apply cone.sum_mem
  intro j _
  exact cone.smul_mem (returnCoeff_nonnegative k i j) (ray_mem _)

def reverseIndex : Fin 12 → Fin 12 := ![1,0,3,2,4,5,11,10,9,8,7,6]

theorem negative_reversal_ray (i : Fin 12) : -(raw.E (ray i)) = ray (reverseIndex i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [ray, reverseIndex, raw_E, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]

theorem negE_mem {v : Vec} (hv : v ∈ cone) : -(raw.E v) ∈ cone := by
  exact cone_map (-raw.E.toLinearMap)
    (fun i => by simpa only [LinearMap.neg_apply, LinearEquiv.coe_coe,
      negative_reversal_ray] using ray_mem (reverseIndex i)) v hv

theorem negative_reversal_image : (fun v => -(raw.E v)) '' (cone : Set Vec) = cone := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact negE_mem hv
  · intro v hv
    refine ⟨-(raw.E v), negE_mem hv, ?_⟩
    change -(raw.E (-(raw.E v))) = v
    rw [map_neg, raw.E_involutive, neg_neg]

set_option maxHeartbeats 2000000 in
theorem phase_ray_signs (k : Fin 5) (i : Fin 12) :
    0 ≤ raw.c ((raw.X.toLinearMap ^ k.val) (ray i)) ∧
      0 ≤ raw.h ((raw.X.toLinearMap ^ k.val) (ray i)) := by
  fin_cases k <;> fin_cases i <;>
    norm_num [ray, pow_succ', pow_zero, Module.End.one_apply, Module.End.mul_apply, raw_X, raw_c, raw_h, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]

theorem phase_signs {v : Vec} (hv : v ∈ cone) (k : ℕ) (hk : k < 5) :
    0 ≤ raw.c ((raw.X.toLinearMap ^ k) v) ∧
      0 ≤ raw.h ((raw.X.toLinearMap ^ k) v) := by
  constructor
  · exact cone_nonnegative (raw.c.comp (raw.X.toLinearMap ^ k))
      (fun i => (phase_ray_signs ⟨k, hk⟩ i).1) v hv
  · exact cone_nonnegative (raw.h.comp (raw.X.toLinearMap ^ k))
      (fun i => (phase_ray_signs ⟨k, hk⟩ i).2) v hv

theorem phase_return {v : Vec} (hv : v ∈ cone) (k : ℕ) (hk : 0 < k) (hkn : k < 5) :
    -(raw.U ((raw.X.toLinearMap ^ k) v)) ∈ cone := by
  have he : (k-1)+1 = k := by omega
  exact cone_map (-(raw.U.toLinearMap.comp (raw.X.toLinearMap ^ k)))
    (fun i => by simpa only [LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, he] using return_ray_mem ⟨k-1, by omega⟩ i) v hv

theorem seed_mem : raw.e ∈ cone := by
  have he : raw.e = ray 2 + ray 3 := by
    rw [raw_e]
    ext j
    fin_cases j <;> norm_num [ray, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]
  rw [he]
  exact cone.add_mem (ray_mem 2) (ray_mem 3)

def separator : Module.Dual ℝ Vec where
  toFun v := 5*v 0+3*v 1+v 2-v 3-3*v 4
  map_add' := by
    intro v w
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro r v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem separator_apply (v : Vec) :
    separator v = 5*v 0+3*v 1+v 2-v 3-3*v 4 := rfl

theorem separator_ne_zero : separator ≠ 0 := by
  intro hz
  have hh := congrArg (fun l : Module.Dual ℝ Vec => l ![1,0,0,0,0]) hz
  norm_num [separator_apply, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply] at hh

theorem separator_nonnegative : ∀ v ∈ cone, 0 ≤ separator v := by
  apply cone_nonnegative
  intro i
  fin_cases i <;> norm_num [separator_apply, ray, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]

set_option maxHeartbeats 2000000 in
theorem separator_phase_ray (k : Fin 4) (i : Fin 12) :
    separator ((raw.X.toLinearMap ^ (k.val+1)) (ray i)) ≤ 0 := by
  fin_cases k <;> fin_cases i <;>
    norm_num [separator_apply, ray, pow_succ', pow_zero, Module.End.one_apply, Module.End.mul_apply, raw_X, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, Fin.succ, Fin.castSucc, Fin.castAdd,
      LinearEquiv.coe_coe, LinearMap.coe_coe, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Finset.sum_apply, smul_eq_mul, LinearMap.zero_apply, -RankOneSystem.U_apply,
      -RankOneSystem.φ_apply, -RankOneSystem.h_apply]

theorem separator_phase_nonpositive {v : Vec} (hv : v ∈ cone)
    (k : ℕ) (hk : 0 < k) (hkn : k < 5) :
    separator ((raw.X.toLinearMap ^ k) v) ≤ 0 := by
  have he : (k-1)+1 = k := by omega
  have hh := cone_nonnegative (-(separator.comp (raw.X.toLinearMap ^ k)))
    (fun i => by
      change 0 ≤ -separator ((raw.X.toLinearMap ^ k) (ray i))
      exact neg_nonneg.mpr (by simpa only [he] using separator_phase_ray ⟨k-1, by omega⟩ i)) v hv
  exact neg_nonneg.mp hh

theorem disjoint_phases (k : ℕ) (hk : 0 < k) (hkn : k < 5) :
    Disjoint (interior (cone : Set Vec))
      (interior (oddPhase raw.X.toLinearMap cone k)) := by
  apply Separation.disjoint_interiors separator separator_ne_zero separator_nonnegative
  rintro _ ⟨v, hv, rfl⟩
  exact separator_phase_nonpositive hv k hk hkn

def modelIso : Reversible.Iso raw triple.system where
  toLinearEquiv := CompanionCoordinates.sigma triple rfl
  map_X := observationHom.map_X
  map_E := observationHom.map_E
  map_e := observationHom.map_e
  map_c := observationHom.pull_c

theorem cone_interior : (interior (cone : Set Vec)).Nonempty := by
  have hr : Reversible.Reduced raw := modelIso.reduced_iff.mpr
    ⟨triple.system_reachable, triple.system_observable⟩
  apply Separation.interior_nonempty_of_cyclic cone raw.A.toLinearMap raw.e seed_mem
    (fun v hv => ?_) hr.cyclic_A
  change -(raw.U (raw.X v)) ∈ cone
  simpa only [pow_one] using phase_return hv 1 (by decide) (by decide)

def rawTable : OddFiniteOrder raw.X.toLinearMap raw.U.toLinearMap raw.E.toLinearMap
    raw.e raw.c raw.h 5 5 where
  dimension_at_least_three := by decide
  dimension_odd := by decide
  period_pos := by decide
  period := raw_period
  least_period := raw_least_period
  C := cone
  closed_C := by
    rw [cone_eq_finiteCone]
    exact ReversibleChecks.isClosed_finiteCone generators
  seed := seed_mem
  c_C := fun v hv => by simpa using (phase_signs hv 0 (by decide)).1
  h_C := fun v hv => by simpa using (phase_signs hv 0 (by decide)).2
  negE_C_eq := negative_reversal_image
  c_Y := by
    rintro k hk hkn _ ⟨v, hv, rfl⟩
    exact (phase_signs hv k hkn).1
  h_Y := by
    rintro k hk hkn _ ⟨v, hv, rfl⟩
    exact (phase_signs hv k hkn).2
  negU_Y := by
    rintro k hk hkn _ ⟨v, hv, rfl⟩
    exact phase_return hv k hk hkn

theorem rawTable_separated : rawTable.Separated :=
  ⟨cone_interior, disjoint_phases⟩

end HGM.Extras.BelowThreshold
