import HGM.Monoid.Heights.Words
import HGM.Monoid.Heights.AngleProfile
import HGM.Monoid.Heights.Group
import HGM.Core.Signature.UnitCircle

/-! # Actual spectral heights from the sorted root word

The positive and negative multiplicities of a coprime defect pair give the
same cumulative height function as their joint sorted root word.
-/

noncomputable section

namespace HGM.Height

open FunctionGroup

/-- Additive form of summing a function over a multiplicity multiset. -/
theorem sum_map_toMultiset {α M : Type*} [AddCommMonoid M]
    (n : α →₀ ℕ) (f : α → M) :
    (n.toMultiset.map f).sum = n.sum (fun a k => k • f a) := by
  classical
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun (a : M) (k : ℕ) => k • a)
      (fun _ => zero_nsmul _) (fun _ _ _ => add_nsmul _ _ _)]

/-- A signed word sum is the positive subword sum minus the negative subword sum. -/
theorem angleSum_filter_sub {α : Type*} (angle : α → ℝ) (direction : α → Bool)
    (w : List α) (x : ℝ) :
    angleSum angle direction w x =
      (((w.filter direction).map fun a => if angle a ≤ x then (1 : ℤ) else 0).sum) -
        (((w.filter fun a => !(direction a)).map fun a =>
          if angle a ≤ x then (1 : ℤ) else 0).sum) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases ha : direction a <;> by_cases hx : angle a ≤ x <;>
      simp [angleSum_cons, ha, hx, increment, ih] <;> omega

/-- The cumulative count of the root word recovers the signed multiplicity sum. -/
theorem rootWord_angleSum (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m)
    (x : ℝ) :
    angleSum Subtype.val (rootDirection n) (rootWord n m) x =
      (UnitCircle.angleCast n - UnitCircle.angleCast m).sum
        (fun θ z => if (θ : ℝ) ≤ x then z else 0) := by
  classical
  rw [angleSum_filter_sub]
  change (((((rootWord n m).filter (rootDirection n)) : Multiset Angle).map
      (fun (θ : Angle) => if (θ : ℝ) ≤ x then (1 : ℤ) else 0)).sum) -
    (((((rootWord n m).filter (fun θ => !(rootDirection n θ))) : Multiset Angle).map
      (fun (θ : Angle) => if (θ : ℝ) ≤ x then (1 : ℤ) else 0)).sum) = _
  rw [rootWord_up_multiset n m hd, rootWord_down_multiset n m hd,
    sum_map_toMultiset, sum_map_toMultiset]
  rw [Finsupp.sum_sub_index]
  · unfold UnitCircle.angleCast
    rw [Finsupp.sum_mapRange_index
      (h := fun (θ : Angle) (z : ℤ) => if (θ : ℝ) ≤ x then z else 0) (fun _ => by simp),
      Finsupp.sum_mapRange_index
      (h := fun (θ : Angle) (z : ℤ) => if (θ : ℝ) ≤ x then z else 0) (fun _ => by simp)]
    congr 1 <;> apply Finsupp.sum_congr <;> intro θ hθ <;> split_ifs <;> simp
  · intro θ a b
    split_ifs <;> simp

/-- The actual model-group height is exactly its signed root-word count. -/
theorem data_height_eq_angleSum (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) (x : ℝ) :
    a.height x = angleSum Subtype.val (rootDirection n) (rootWord n m) x := by
  rw [Data.height_apply, ha]
  exact (rootWord_angleSum n m hd x).symm

private theorem profile_ext {H K : HeightCost.Profile ℝ} (h : ∀ x, H x = K x) : H = K := by
  cases H
  cases K
  congr
  exact funext h

/-- Profile form of the exact root-word height identity. -/
theorem data_height_eq_angleProfile (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) :
    a.height = angleProfile Subtype.val (rootDirection n) 0 (rootWord n m) := by
  apply profile_ext
  intro x
  rw [angleProfile_apply, zero_add]
  exact data_height_eq_angleSum a n m hd ha x

/-- The actual spectral height minimum is the root-word minimum, including
repeated roots at the same angle. -/
theorem data_height_lower (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) :
    a.height.lower = low (rootDirection n) 0 (rootWord n m) := by
  rw [data_height_eq_angleProfile a n m hd ha]
  exact angleProfile_lower _ _ _ _ (rootWord_sorted n m) (rootWord_angle_color n m)

/-- The actual spectral height maximum is the root-word maximum. -/
theorem data_height_upper (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) :
    a.height.upper = high (rootDirection n) 0 (rootWord n m) := by
  rw [data_height_eq_angleProfile a n m hd ha]
  exact angleProfile_upper _ _ _ _ (rootWord_sorted n m) (rootWord_angle_color n m)

/-- Disjoint signed multiplicities recover the actual numerator core polynomial. -/
theorem data_p_eq_defectProduct (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) :
    a.p = defectProduct n := by
  unfold Data.p
  rw [ha, UnitCircle.positive_signedAngles hd]

/-- The model-group block threshold is exactly the manuscript's degree and
word-height threshold. -/
theorem data_threshold_eq_word (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) :
    a.threshold = (defectProduct n).natDegree +
      high (rootDirection n) 0 (rootWord n m) -
        3 * low (rootDirection n) 0 (rootWord n m) := by
  unfold Data.threshold
  rw [data_p_eq_defectProduct a n m hd ha, data_height_upper a n m hd ha,
    data_height_lower a n m hd ha]

/-- The actual model-group cost is exactly the sorted root-word cost. -/
theorem data_psi_eq_word (a : Data) (n m : Angle →₀ ℕ)
    (hd : DisjointMultiplicities n m)
    (ha : a.angles = UnitCircle.angleCast n - UnitCircle.angleCast m) :
    a.psi = (heightProfile (rootDirection n) 0 (rootWord n m)).psi a.kappa1 := by
  unfold Data.psi
  rw [data_height_eq_angleProfile a n m hd ha]
  exact angleProfile_psi_eq_heightProfile_psi _ _ _ _
    (rootWord_sorted n m) (rootWord_angle_color n m) _

/-- The root multiplicities of a coprime unit-circle core polynomial pair are disjoint. -/
theorem defect_angleMultiplicity_disjoint (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    DisjointMultiplicities (UnitCircle.angleMultiplicity T.p hp)
      (UnitCircle.angleMultiplicity T.q hq) := by
  apply UnitCircle.multiplicities_disjoint
  rw [← UnitCircle.angleMultiplicity_factorization T.p hp,
    ← UnitCircle.angleMultiplicity_factorization T.q hq]
  exact T.coprime

/-- The threshold of an actual triple equals `deg p + H⁺ + 3H⁻` computed
from its joint sorted root word. -/
theorem tripleData_threshold_eq_word (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    (UnitCircle.tripleData T hp hq).threshold = T.p.poly.natDegree +
      high (rootDirection (UnitCircle.angleMultiplicity T.p hp)) 0
        (rootWord (UnitCircle.angleMultiplicity T.p hp) (UnitCircle.angleMultiplicity T.q hq)) -
      3 * low (rootDirection (UnitCircle.angleMultiplicity T.p hp)) 0
        (rootWord (UnitCircle.angleMultiplicity T.p hp) (UnitCircle.angleMultiplicity T.q hq)) := by
  rw [data_threshold_eq_word _ _ _ (defect_angleMultiplicity_disjoint T hp hq) rfl,
    ← UnitCircle.angleMultiplicity_factorization T.p hp]

end HGM.Height
