import HGM.Monoid.Heights.BlockWords
import HGM.Core.Blocks.Triples
import HGM.Monoid.Heights.AngleProfile
import HGM.Monoid.Heights.Group
import HGM.Core.Signature.UnitCircle

/-! Cost of the actual spectral data of a hyperbolic block. -/

noncomputable section

namespace HGM.Blocks.AngleBlock

local instance : DecidableEq (RatFunc ℝ) := Classical.decEq _
open FunctionGroup
open HGM.Height

variable {s : ℕ} (B : Blocks.AngleBlock s)

/-- The numerator's interior angle multiplicities. -/
def aMultiplicity : Angle →₀ ℕ :=
  ∑ i, if h : B.a i = 0 then 0 else
    Finsupp.single ⟨B.a i, lt_of_le_of_ne (B.a_nonneg i) (Ne.symm h), B.a_lt_pi i⟩ 1

/-- The denominator's interior angle multiplicities. -/
def bMultiplicity : Angle →₀ ℕ :=
  ∑ i, if h : B.b i = Real.pi then 0 else
    Finsupp.single ⟨B.b i, B.b_pos i, lt_of_le_of_ne (B.b_le_pi i) h⟩ 1

private theorem defectProduct_add (n m : Angle →₀ ℕ) :
    FunctionGroup.defectProduct (n + m) =
      FunctionGroup.defectProduct n * FunctionGroup.defectProduct m := by
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem defectProduct_sum {ι : Type*} (t : Finset ι) (f : ι → Angle →₀ ℕ) :
    FunctionGroup.defectProduct (∑ i ∈ t, f i) =
      ∏ i ∈ t, FunctionGroup.defectProduct (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [FunctionGroup.defectProduct]
  | @insert i t hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, defectProduct_add, ih]

private theorem defectProduct_single (θ : Angle) (n : ℕ) :
    FunctionGroup.defectProduct (Finsupp.single θ n) = defectFactor θ ^ n := by
  exact Finsupp.prod_single_index (pow_zero _)

theorem aMultiplicity_factorization :
    FunctionGroup.defectProduct B.aMultiplicity = B.p.poly := by
  rw [aMultiplicity, defectProduct_sum, B.p_poly]
  apply Finset.prod_congr rfl
  intro i _
  unfold aDefect
  split_ifs <;> simp [FunctionGroup.defectProduct]

theorem bMultiplicity_factorization :
    FunctionGroup.defectProduct B.bMultiplicity = B.q.poly := by
  rw [bMultiplicity, defectProduct_sum, B.q_poly]
  apply Finset.prod_congr rfl
  intro i _
  unfold bDefect
  split_ifs <;> simp [FunctionGroup.defectProduct]

theorem p_unitCircleRoots : UnitCircle.UnitCircleRoots B.p.poly := by
  rw [← B.aMultiplicity_factorization]
  exact UnitCircle.defectProduct_unitCircleRoots _

theorem q_unitCircleRoots : UnitCircle.UnitCircleRoots B.q.poly := by
  rw [← B.bMultiplicity_factorization]
  exact UnitCircle.defectProduct_unitCircleRoots _

/-- Chosen spectral multiplicities agree with the literal block angles. -/
theorem angleMultiplicity_p (hp : UnitCircle.UnitCircleRoots B.p.poly) :
    UnitCircle.angleMultiplicity B.p hp = B.aMultiplicity := by
  apply FunctionGroup.defectProduct_injective
  rw [← UnitCircle.angleMultiplicity_factorization B.p hp, B.aMultiplicity_factorization]

theorem angleMultiplicity_q (hq : UnitCircle.UnitCircleRoots B.q.poly) :
    UnitCircle.angleMultiplicity B.q hq = B.bMultiplicity := by
  apply FunctionGroup.defectProduct_injective
  rw [← UnitCircle.angleMultiplicity_factorization B.q hq, B.bMultiplicity_factorization]

private def sumAt (n : Angle →₀ ℕ) (x : ℝ) : ℤ :=
  n.sum (fun θ k => if (θ : ℝ) ≤ x then (k : ℤ) else 0)

private theorem sumAt_add (n m : Angle →₀ ℕ) (x : ℝ) :
    sumAt (n + m) x = sumAt n x + sumAt m x := by
  unfold sumAt
  apply Finsupp.sum_add_index'
  · intro θ; simp
  · intro θ a b; split_ifs <;> simp

private theorem sumAt_sum {ι : Type*} (t : Finset ι) (f : ι → Angle →₀ ℕ) (x : ℝ) :
    sumAt (∑ i ∈ t, f i) x = ∑ i ∈ t, sumAt (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [sumAt]
  | @insert i t hi ih => simp [Finset.sum_insert hi, sumAt_add, ih]

private theorem sumAt_single (θ : Angle) (n : ℕ) (x : ℝ) :
    sumAt (Finsupp.single θ n) x = if (θ : ℝ) ≤ x then (n : ℤ) else 0 := by
  unfold sumAt
  apply Finsupp.sum_single_index
  simp

private theorem sumAt_aMultiplicity (x : ℝ) : sumAt B.aMultiplicity x =
    ∑ i, if B.a i = 0 then 0 else if B.a i ≤ x then (1 : ℤ) else 0 := by
  rw [aMultiplicity, sumAt_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all [sumAt]

private theorem sumAt_bMultiplicity (x : ℝ) : sumAt B.bMultiplicity x =
    ∑ i, if B.b i = Real.pi then 0 else if B.b i ≤ x then (1 : ℤ) else 0 := by
  rw [bMultiplicity, sumAt_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all [sumAt]

private theorem angleSum_interiorWord (ps : List (ℝ × ℝ)) (x : ℝ) :
    angleSum Prod.snd Prod.fst (interiorWord ps) x =
      (ps.map fun p => (if p.1 = 0 then 0 else if p.1 ≤ x then (1 : ℤ) else 0) -
        (if p.2 = Real.pi then 0 else if p.2 ≤ x then (1 : ℤ) else 0)).sum := by
  induction ps with
  | nil => simp [interiorWord]
  | cons p ps ih =>
    unfold interiorWord at ih ⊢
    simp only [angleSum, increment] at ih
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, angleSum]
    split_ifs <;> (simp_all [increment]; try omega)
    all_goals (split_ifs <;> simp_all <;> linarith)

/-- The actual height of a block is its literal interior word height. -/
theorem data_height_eq_word (hp : UnitCircle.UnitCircleRoots B.p.poly)
    (hq : UnitCircle.UnitCircleRoots B.q.poly) (x : ℝ) :
    (UnitCircle.tripleData B.toTriple hp hq).height x =
      angleSum Prod.snd Prod.fst B.word x := by
  rw [Data.height_apply]
  change (UnitCircle.angleCast (UnitCircle.angleMultiplicity B.p hp) -
    UnitCircle.angleCast (UnitCircle.angleMultiplicity B.q hq)).sum _ = _
  rw [B.angleMultiplicity_p hp, B.angleMultiplicity_q hq, Finsupp.sum_sub_index]
  · unfold UnitCircle.angleCast
    rw [Finsupp.sum_mapRange_index (fun _ => by simp),
      Finsupp.sum_mapRange_index (fun _ => by simp)]
    change sumAt B.aMultiplicity x - sumAt B.bMultiplicity x = _
    rw [sumAt_aMultiplicity, sumAt_bMultiplicity]
    rw [word, angleSum_interiorWord]
    simp only [pairs, List.map_ofFn, List.sum_ofFn, Function.comp_def, Finset.sum_sub_distrib]
  · intro θ a b
    split_ifs <;> simp

private theorem profile_ext {H K : HeightCost.Profile ℝ} (h : ∀ x, H x = K x) : H = K := by
  cases H
  cases K
  congr
  exact funext h

/-- `lem:psi(b)` for the actual balanced data of a block. -/
theorem data_psi (hp : UnitCircle.UnitCircleRoots B.p.poly)
    (hq : UnitCircle.UnitCircleRoots B.q.poly) :
    (UnitCircle.tripleData B.toTriple hp hq).psi =
      if s = 1 ∧ B.a B.first = 0 ∧ B.b B.last = Real.pi then -3 else 0 := by
  have hh : (UnitCircle.tripleData B.toTriple hp hq).height =
      angleProfile Prod.snd Prod.fst 0 B.word := by
    apply profile_ext
    intro x
    rw [angleProfile_apply, zero_add]
    exact B.data_height_eq_word hp hq x
  unfold Data.psi
  rw [hh, angleProfile_psi_eq_heightProfile_psi Prod.snd Prod.fst 0 B.word
    B.word_pairwise_le (angle_color_of_pairwise_strict Prod.snd Prod.fst B.word B.word_pairwise)]
  simpa only [UnitCircle.tripleData_kappa1, B.toTriple_kappa1, Nat.cast_ite,
    Nat.cast_ofNat, Nat.cast_one] using B.word_height_cost

/-- Every hyperbolic block has nonpositive cost, including the exceptional `L³`. -/
theorem data_psi_nonpos (hp : UnitCircle.UnitCircleRoots B.p.poly)
    (hq : UnitCircle.UnitCircleRoots B.q.poly) :
    (UnitCircle.tripleData B.toTriple hp hq).psi ≤ 0 := by
  rw [B.data_psi hp hq]
  split_ifs <;> decide

private theorem lift_three_function :
    (Data.lift 3).function = HGM.Triple.L ^ (3 : ℕ) := by
  rw [Data.lift_eq_L_zpow]
  have h := congrArg Units.val (map_pow Data.functionHom Data.L 3)
  simpa [Data.functionHom, Data.function_L, HGM.Triple.L] using h

/-- The exceptional endpoint pattern is exactly the model element `L³`. -/
theorem exceptional_iff_data_lift_three
    (hp : UnitCircle.UnitCircleRoots B.p.poly) (hq : UnitCircle.UnitCircleRoots B.q.poly) :
    (s = 1 ∧ B.a B.first = 0 ∧ B.b B.last = Real.pi) ↔
      UnitCircle.tripleData B.toTriple hp hq = Data.lift 3 := by
  constructor
  · rintro ⟨hs, ha, hb⟩
    have haz : ∀ i, B.a i = 0 := by
      intro i
      have hi : i = B.first := Fin.ext (by have := i.isLt; simp only [first_val]; omega)
      simpa only [hi] using ha
    have hbπ : ∀ i, B.b i = Real.pi := by
      intro i
      have hi : i = B.last := Fin.ext (by have := i.isLt; simp only [last_val]; omega)
      simpa only [hi] using hb
    apply Data.ext_of_kappa1_angles
    · simp only [UnitCircle.tripleData_kappa1, B.toTriple_kappa1, if_pos ha]
      rfl
    · change UnitCircle.angleCast (UnitCircle.angleMultiplicity B.p hp) -
        UnitCircle.angleCast (UnitCircle.angleMultiplicity B.q hq) = 0
      rw [B.angleMultiplicity_p hp, B.angleMultiplicity_q hq]
      simp [aMultiplicity, bMultiplicity, haz, hbπ, UnitCircle.angleCast]
  · intro he
    have hk1 := congrArg Data.kappa1 he
    have hk2 := congrArg Data.kappa2 he
    have hd := congrArg Data.dimension he
    have ha : B.a B.first = 0 := by
      by_contra h
      simp [UnitCircle.tripleData_kappa1, B.toTriple_kappa1, h, Data.lift] at hk1
    have hb : B.b B.last = Real.pi := by
      by_contra h
      simp [UnitCircle.tripleData_kappa2, B.toTriple_kappa2, h, Data.lift] at hk2
    have hdim : ((2 * s + 1 : ℕ) : ℤ) = 3 := by
      rw [UnitCircle.tripleData_dimension] at hd
      simpa [Data.dimension, Data.lift, Data.p, FunctionGroup.defectProduct] using hd
    exact ⟨by omega, ha, hb⟩

/-- The exceptional empty-word criterion agrees with the function `L³`. -/
theorem exceptional_iff_function_lift_three
    (hp : UnitCircle.UnitCircleRoots B.p.poly) (hq : UnitCircle.UnitCircleRoots B.q.poly) :
    (s = 1 ∧ B.a B.first = 0 ∧ B.b B.last = Real.pi) ↔
      B.toTriple.W = HGM.Triple.L ^ (3 : ℕ) := by
  rw [B.exceptional_iff_data_lift_three hp hq]
  constructor
  · intro he
    rw [← UnitCircle.tripleData_function B.toTriple hp hq, he, lift_three_function]
  · intro he
    apply Data.function_injective
    rw [UnitCircle.tripleData_function B.toTriple hp hq, lift_three_function, he]

/-- The function-based form of `lem:psi(b)`, including precisely its named
exception `W=L³`. -/
theorem data_psi_function (hp : UnitCircle.UnitCircleRoots B.p.poly)
    (hq : UnitCircle.UnitCircleRoots B.q.poly) :
    (UnitCircle.tripleData B.toTriple hp hq).psi =
      if B.toTriple.W = HGM.Triple.L ^ (3 : ℕ) then -3 else 0 := by
  simpa only [B.exceptional_iff_function_lift_three hp hq] using B.data_psi hp hq

end HGM.Blocks.AngleBlock

namespace HGM.Blocks

local instance : DecidableEq (RatFunc ℝ) := Classical.decEq _

/-- Every manuscript hyperbolic block is the canonical triple of its angle data. -/
theorem IsHyperbolicBlock.exists_eq_toTriple {T : HGM.Triple}
    (h : IsHyperbolicBlock T) :
    ∃ s : ℕ, ∃ B : AngleBlock s, T = B.toTriple := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  refine ⟨s, B, HGM.Triple.ext ?_ ?_ hd⟩
  · exact HGM.CorePoly.ext (B.p_poly_of_f_eq hf)
  · exact HGM.CorePoly.ext (B.q_poly_of_g_eq hg)

/-- `lem:psi(b)` for every triple satisfying the manuscript block definition. -/
theorem IsHyperbolicBlock.cost {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    ∃ hp : UnitCircle.UnitCircleRoots T.p.poly,
      ∃ hq : UnitCircle.UnitCircleRoots T.q.poly,
        (UnitCircle.tripleData T hp hq).psi =
          if T.W = HGM.Triple.L ^ (3 : ℕ) then -3 else 0 := by
  obtain ⟨s, B, rfl⟩ := h.exists_eq_toTriple
  exact ⟨B.p_unitCircleRoots, B.q_unitCircleRoots,
    B.data_psi_function B.p_unitCircleRoots B.q_unitCircleRoots⟩

end HGM.Blocks
