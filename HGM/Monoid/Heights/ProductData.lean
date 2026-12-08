import HGM.Monoid.Heights.Group
import HGM.Core.Signature.UnitCircle
import HGM.Monoid.Heights.Construction

/-!
# The exact group identity of the level-crossing product

The polynomial product and dimension identities of `prop:construction`
are converted to an equality in the actual function group. This is the
paper-specific bridge used to prove saturation of the positive monoid.
-/

noncomputable section

namespace HGM.FunctionGroup

open UnitCircle

variable {ι : Type*}

/-- Defect formation takes a finite sum of multiplicities to the product. -/
theorem defectProduct_finset_sum (s : Finset ι) (f : ι → Angle →₀ ℕ) :
    defectProduct (∑ i ∈ s, f i) = ∏ i ∈ s, defectProduct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [defectProduct]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, UnitCircle.defectProduct_add, ih, Finset.prod_insert hi]

/-- Casting finite angle multiplicities commutes with addition. -/
theorem angleCast_add (n m : Angle →₀ ℕ) :
    angleCast (n + m) = angleCast n + angleCast m := by
  ext θ
  simp [angleCast]

/-- Casting finite angle multiplicities commutes with finite sums. -/
theorem angleCast_finset_sum (s : Finset ι) (f : ι → Angle →₀ ℕ) :
    angleCast (∑ i ∈ s, f i) = ∑ i ∈ s, angleCast (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext θ; simp [angleCast]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, angleCast_add, ih, Finset.sum_insert hi]

namespace Data

/-- Multiplication adds the first endpoint exponent in every finite product. -/
theorem finset_prod_kappa1 (s : Finset ι) (f : ι → Data) :
    (∏ i ∈ s, f i).kappa1 = ∑ i ∈ s, (f i).kappa1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    change (f i).kappa1 + (∏ j ∈ s, f j).kappa1 = _
    rw [ih]

/-- Multiplication adds the interior exponent function in every finite product. -/
theorem finset_prod_angles (s : Finset ι) (f : ι → Data) :
    (∏ i ∈ s, f i).angles = ∑ i ∈ s, (f i).angles := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    change (f i).angles + (∏ j ∈ s, f j).angles = _
    rw [ih]

@[simp] theorem L_zpow_kappa1 (k : ℤ) : (L ^ k).kappa1 = k := by
  rw [← lift_eq_L_zpow]
  rfl

@[simp] theorem L_zpow_kappa2 (k : ℤ) : (L ^ k).kappa2 = k := by
  rw [← lift_eq_L_zpow]
  rfl

@[simp] theorem L_zpow_angles (k : ℤ) : (L ^ k).angles = 0 := by
  rw [← lift_eq_L_zpow]
  rfl

/-- Multiplication by an arbitrary integral lift translates the block cost. -/
theorem psi_L_zpow_mul (k : ℤ) (a : Data) : (L ^ k * a).psi = a.psi - k := by
  have hupper := psi_mul_le (L ^ k) a
  have hlower := psi_mul_le (L ^ (-k)) (L ^ k * a)
  have hcancel : L ^ (-k) * (L ^ k * a) = a := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [hcancel, psi_L_zpow] at hlower
  rw [psi_L_zpow] at hupper
  omega

/-- Lifting does not change the numerator core polynomial. -/
@[simp] theorem p_L_zpow_mul (k : ℤ) (a : Data) : (L ^ k * a).p = a.p := by
  change defectProduct (((L ^ k).angles + a.angles).mapRange Int.toNat (by simp)) = _
  rw [L_zpow_angles, zero_add]
  rfl

/-- Lifting does not change the denominator core polynomial. -/
@[simp] theorem q_L_zpow_mul (k : ℤ) (a : Data) : (L ^ k * a).q = a.q := by
  change defectProduct (((L ^ k).angles + a.angles).mapRange (fun z => (-z).toNat)
    (by simp)) = _
  rw [L_zpow_angles, zero_add]
  rfl

/-- The integer dimension changes by exactly the lift exponent. -/
@[simp] theorem dimension_L_zpow_mul (k : ℤ) (a : Data) :
    (L ^ k * a).dimension = k + a.dimension := by
  rw [dimension, p_L_zpow_mul]
  change (L ^ k).kappa1 + a.kappa1 + a.p.natDegree = _
  rw [L_zpow_kappa1, dimension]
  omega

/-- Both reduced defects are trivial exactly when every interior exponent is zero. -/
theorem p_eq_one_and_q_eq_one_iff (a : Data) :
    (a.p = 1 ∧ a.q = 1) ↔ a.angles = 0 := by
  constructor
  · rintro ⟨hp, hq⟩
    have hpos : a.angles.mapRange Int.toNat (by simp) = 0 := by
      apply defectProduct_injective
      change a.p = defectProduct 0
      simpa [defectProduct] using hp
    have hneg : a.angles.mapRange (fun z => (-z).toNat) (by simp) = 0 := by
      apply defectProduct_injective
      change a.q = defectProduct 0
      simpa [defectProduct] using hq
    ext θ
    have hpθ := congrArg (fun f : Angle →₀ ℕ => f θ) hpos
    have hqθ := congrArg (fun f : Angle →₀ ℕ => f θ) hneg
    simp only [Finsupp.mapRange_apply, Finsupp.zero_apply] at hpθ hqθ
    change a.angles θ = 0
    omega
  · intro h
    constructor <;> simp [p, q, h, defectProduct]

/-- Vanishing interior exponents characterize pure lift powers. -/
theorem eq_L_zpow_of_angles_eq_zero (a : Data) (ha : a.angles = 0) :
    a = L ^ a.kappa1 := by
  apply ext_of_kappa1_angles
  · rw [L_zpow_kappa1]
  · rw [L_zpow_angles, ha]

end Data

/-- The exact group identity underlying the level-crossing saturation bound.
Only the proved defect-product and dimension identities are needed; no
positivity or saturation conclusion is among the hypotheses. -/
theorem tripleData_finite_product_eq_lift_cost [Fintype ι]
    (T : HGM.Triple) (hp : UnitCircleRoots T.p.poly) (hq : UnitCircleRoots T.q.poly)
    (B : ι → HGM.Triple)
    (hBp : ∀ i, UnitCircleRoots (B i).p.poly)
    (hBq : ∀ i, UnitCircleRoots (B i).q.poly)
    (hprodP : (∏ i, (B i).p.poly) = T.p.poly)
    (hprodQ : (∏ i, (B i).q.poly) = T.q.poly)
    (hdim : (∑ i, ((B i).d : ℤ)) = (tripleData T hp hq).threshold) :
    (∏ i, tripleData (B i) (hBp i) (hBq i)) =
      Data.L ^ (tripleData T hp hq).psi * tripleData T hp hq := by
  classical
  have hsumP : (∑ i, angleMultiplicity (B i).p (hBp i)) = angleMultiplicity T.p hp := by
    apply defectProduct_injective
    rw [defectProduct_finset_sum]
    simpa only [← angleMultiplicity_factorization] using hprodP
  have hsumQ : (∑ i, angleMultiplicity (B i).q (hBq i)) = angleMultiplicity T.q hq := by
    apply defectProduct_injective
    rw [defectProduct_finset_sum]
    simpa only [← angleMultiplicity_factorization] using hprodQ
  have hdegNat : T.p.poly.natDegree = ∑ i, (B i).p.poly.natDegree := by
    rw [← hprodP, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (B i).p.monic)]
  have hdeg : (T.p.poly.natDegree : ℤ) = ∑ i, ((B i).p.poly.natDegree : ℤ) := by
    exact_mod_cast hdegNat
  have hk (i : ι) : ((B i).kappa1 : ℤ) = ((B i).d : ℤ) - ((B i).p.poly.natDegree : ℤ) := by
    have h := (B i).kappa1_add_degree
    omega
  apply Data.ext_of_kappa1_angles
  · rw [Data.finset_prod_kappa1]
    change (∑ i, ((B i).kappa1 : ℤ)) =
      (Data.L ^ (tripleData T hp hq).psi).kappa1 + (tripleData T hp hq).kappa1
    simp_rw [hk]
    rw [Finset.sum_sub_distrib, hdim, ← hdeg, Data.L_zpow_kappa1]
    rw [Data.psi_eq_threshold_sub_dimension, Data.dimension, tripleData_p]
    omega
  · rw [Data.finset_prod_angles]
    change (∑ i, (angleCast (angleMultiplicity (B i).p (hBp i)) -
      angleCast (angleMultiplicity (B i).q (hBq i)))) =
      (Data.L ^ (tripleData T hp hq).psi).angles + (tripleData T hp hq).angles
    rw [Data.L_zpow_angles, zero_add, Finset.sum_sub_distrib,
      ← angleCast_finset_sum, ← angleCast_finset_sum, hsumP, hsumQ]
    rfl

end HGM.FunctionGroup

namespace HGM.Height

open HGM.FunctionGroup HGM.UnitCircle

/-- The finite set of occupied level edges in the actual spectral construction. -/
def factorIndices (T : HGM.Triple) (hp : UnitCircleRoots T.p.poly)
    (hq : UnitCircleRoots T.q.poly) : Finset ℤ :=
  chainEdges (rootDirection (angleMultiplicity T.p hp))
    (rootWord (angleMultiplicity T.p hp) (angleMultiplicity T.q hq))

/-- The actual hyperbolic block attached to an occupied level edge. -/
def factorTriple (T : HGM.Triple) (hp : UnitCircleRoots T.p.poly)
    (hq : UnitCircleRoots T.q.poly) (k : factorIndices T hp hq) : HGM.Triple :=
  (rootWordBlock (angleMultiplicity T.p hp) (angleMultiplicity T.q hq) k k.property).toTriple

/-- `prop:construction` as the exact identity needed for saturation in `thm:A`.
The root hypotheses for each factor follow from its divisibility into the
original defect products. -/
theorem level_crossing_data_product (T : HGM.Triple)
    (hp : UnitCircleRoots T.p.poly) (hq : UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    ∃ hBp : ∀ k : factorIndices T hp hq, UnitCircleRoots (factorTriple T hp hq k).p.poly,
      ∃ hBq : ∀ k : factorIndices T hp hq, UnitCircleRoots (factorTriple T hp hq k).q.poly,
        (∀ k, Blocks.IsHyperbolicBlock (factorTriple T hp hq k)) ∧
        (∏ k, tripleData (factorTriple T hp hq k) (hBp k) (hBq k)) =
          Data.L ^ (tripleData T hp hq).psi * tripleData T hp hq := by
  classical
  obtain ⟨_, hblock, hpp, hqq, hdim, _, _⟩ := level_crossing_factorization T hp hq hne
  let B := factorTriple T hp hq
  have hBp : ∀ k : factorIndices T hp hq, UnitCircleRoots (B k).p.poly := by
    intro k
    apply UnitCircle.roots_of_dvd hp
    rw [← hpp]
    exact Finset.dvd_prod_of_mem (fun k : factorIndices T hp hq => (B k).p.poly)
      (Finset.mem_univ k)
  have hBq : ∀ k : factorIndices T hp hq, UnitCircleRoots (B k).q.poly := by
    intro k
    apply UnitCircle.roots_of_dvd hq
    rw [← hqq]
    exact Finset.dvd_prod_of_mem (fun k : factorIndices T hp hq => (B k).q.poly)
      (Finset.mem_univ k)
  refine ⟨hBp, hBq, hblock, ?_⟩
  exact tripleData_finite_product_eq_lift_cost T hp hq B hBp hBq hpp hqq hdim

end HGM.Height
