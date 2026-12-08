import HGM.Core.Signature.Split
import HGM.Core.Signature.SplitSigns
import HGM.Core.Blocks.Roots
import HGM.Core.Signature.RootPhases
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Interval.Finset.Fin

/-!
# Complete simple spectral data for the split reciprocal polynomial

The root list contains the distinguished root `1`, all upper-half roots,
and their reflected partners. The explicit rank permutation sorts the list
for strictly increasing interior half-angles. Its polynomial factorization
and injectivity supply genuine unit-circle and simple-root certificates.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace HGM.Core.SignatureSplit

open HGM.Core.SignatureSplitSigns

/-- Number of zero slots in the original upper-half list. Each contributes
two additional copies of the root `1`. -/
def zeroCount {n : ℕ} (a : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i => a i = 0).card

theorem zeroCount_le {n : ℕ} (a : Fin n → ℝ) : zeroCount a ≤ n := by
  classical
  simpa only [zeroCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.filter_subset (fun i => a i = 0) (Finset.univ : Finset (Fin n)))

/-- In a weakly sorted nonnegative list, the zero slots are exactly an
initial segment. This supplies the sign lemma's concrete prefix parameter. -/
theorem eq_zero_iff_lt_zeroCount {n : ℕ} (a : Fin n → ℝ)
    (hm : Monotone a) (ha : ∀ i, 0 ≤ a i) (i : Fin n) :
    a i = 0 ↔ i.val < zeroCount a := by
  classical
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j => a j = 0) := by
      intro j hj
      have hji : j ≤ i := Finset.mem_Iic.mp hj
      have haj : a j = 0 := le_antisymm (hi ▸ hm hji) (ha j)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩
    have hc := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at hc
    exact lt_of_lt_of_le (Nat.lt_succ_self i.val) hc
  · intro hi
    by_contra hz
    have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hz)
    have hsub : Finset.univ.filter (fun j => a j = 0) ⊆ Finset.Iio i := by
      intro j hj
      have hj0 := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Iio.mpr
      by_contra hji
      have hle : i ≤ j := le_of_not_gt hji
      have hij := hm hle
      linarith
    have hc := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at hc
    exact (not_lt_of_ge hc) hi

theorem rootMultiplicity_one_oddReciprocalPolynomial {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < Real.pi) :
    Polynomial.rootMultiplicity 1 (oddReciprocalPolynomial a) = 1 + 2 * zeroCount a := by
  classical
  have hx : (X - 1 : ℝ[X]) ≠ 0 := by
    simpa only [C_1] using (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  have hp : (∏ i, HGM.Blocks.rootQuadratic (a i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => HGM.Blocks.rootQuadratic_monic (a i))
  have hsum : (∑ i, Polynomial.rootMultiplicity 1 (HGM.Blocks.rootQuadratic (a i))) =
      2 * zeroCount a := by
    calc
      _ = ∑ i, if a i = 0 then 2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact HGM.Blocks.rootQuadratic_rootMultiplicity_one (ha i).1 (ha i).2
      _ = _ := by
        simp only [Finset.sum_ite, Finset.sum_const,
          nsmul_eq_mul, zeroCount]
        exact Nat.mul_comm _ _
  rw [oddReciprocalPolynomial, Polynomial.rootMultiplicity_mul (mul_ne_zero hx hp.ne_zero)]
  rw [HGM.Blocks.rootMultiplicity_prod_monic Finset.univ
    (fun i => HGM.Blocks.rootQuadratic (a i)) (fun i => HGM.Blocks.rootQuadratic_monic (a i)) 1,
    hsum]
  congr 1
  simpa only [C_1] using (Polynomial.rootMultiplicity_X_sub_C_self (x := (1 : ℝ)))

abbrev RootIndex (n : ℕ) := Option (Fin n × Bool)

/-- Full-turn representatives of a list of positive half-angles. The
formula is continuous even when an original zero slot has reflected limit
`2π`; the cyclic-cut sign correction is handled by the signs module. -/
def fullAngle {n : ℕ} (a : Fin n → ℝ) : RootIndex n → ℝ
  | none => 0
  | some (i, false) => a i
  | some (i, true) => 2 * Real.pi - a i

theorem fullAngle_mem_Ico {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < Real.pi) (k : RootIndex n) :
    0 ≤ fullAngle a k ∧ fullAngle a k < 2 * Real.pi := by
  rcases k with _ | ⟨i, b⟩
  · simp only [fullAngle]
    exact ⟨le_rfl, by positivity⟩
  · cases b <;> simp only [fullAngle] <;>
      constructor <;> nlinarith [(ha i).1, (ha i).2, Real.pi_pos]

theorem fullAngle_injective {n : ℕ} (a : Fin n → ℝ) (hstrict : StrictMono a)
    (ha : ∀ i, 0 < a i ∧ a i < Real.pi) : Function.Injective (fullAngle a) := by
  intro x y hxy
  rcases x with _ | ⟨i, b⟩
  · rcases y with _ | ⟨j, c⟩
    · rfl
    · cases c <;> simp only [fullAngle] at hxy <;>
        exfalso <;> nlinarith [(ha j).1, (ha j).2, Real.pi_pos]
  · rcases y with _ | ⟨j, c⟩
    · cases b <;> simp only [fullAngle] at hxy <;>
        exfalso <;> nlinarith [(ha i).1, (ha i).2, Real.pi_pos]
    · cases b <;> cases c <;> simp only [fullAngle] at hxy
      · have hij : i = j := hstrict.injective hxy
        subst j
        rfl
      · exfalso
        nlinarith [(ha i).2, (ha j).2]
      · exfalso
        nlinarith [(ha i).2, (ha j).2]
      · have hij : i = j := hstrict.injective (by linarith : a i = a j)
        subst j
        rfl

/-- Sorting by the explicit finite rank permutation. -/
def sortedAngle {n : ℕ} (a : Fin n → ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  fullAngle a ((newRankEquiv n).symm j)

theorem sortedAngle_mem_Ico {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < Real.pi) (j : Fin (2 * n + 1)) :
    0 ≤ sortedAngle a j ∧ sortedAngle a j < 2 * Real.pi :=
  fullAngle_mem_Ico a ha _

theorem sortedAngle_strictMono {n : ℕ} (a : Fin n → ℝ) (hstrict : StrictMono a)
    (ha : ∀ i, 0 < a i ∧ a i < Real.pi) : StrictMono (sortedAngle a) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (newRankEquiv n).surjective i
  obtain ⟨y, rfl⟩ := (newRankEquiv n).surjective j
  simp only [sortedAngle, Equiv.symm_apply_apply]
  change ((newRankEquiv n) x).val < ((newRankEquiv n) y).val at hij
  rcases x with _ | ⟨i, b⟩
  · rcases y with _ | ⟨j, c⟩
    · simp only [newRankEquiv_none] at hij
      omega
    · cases c <;> simp only [fullAngle] <;>
        nlinarith [(ha j).1, (ha j).2, Real.pi_pos]
  · rcases y with _ | ⟨j, c⟩
    · cases b <;>
        simp only [newRankEquiv_none, newRankEquiv_positive, newRankEquiv_reflected] at hij <;>
        omega
    · cases b <;> cases c <;>
        simp only [newRankEquiv_positive, newRankEquiv_reflected] at hij
      · exact hstrict (by omega : i < j)
      · simp only [fullAngle]
        nlinarith [(ha i).2, (ha j).2]
      · have hi := i.isLt
        have hj := j.isLt
        omega
      · have hji : j < i := by have hi := i.isLt; have hj := j.isLt; omega
        have hij' := hstrict hji
        simp only [fullAngle]
        linarith

/-- Exact factorization of the real spectral polynomial after complexification.
This identity includes all multiplicities and is valid at the original
parameter as well as at split parameters. -/
theorem oddReciprocalPolynomial_map {n : ℕ} (a : Fin n → ℝ) :
    (oddReciprocalPolynomial a).map Complex.ofRealHom =
      ∏ k : RootIndex n, (X - C (HGM.Blocks.circleRoot (fullAngle a k))) := by
  rw [oddReciprocalPolynomial, Polynomial.map_mul, Polynomial.map_prod]
  simp_rw [HGM.Blocks.rootQuadratic_map_complex]
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, fullAngle, HGM.Blocks.circleRoot_zero,
    HGM.Blocks.circleRoot_reflected, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, C_1]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

theorem oddReciprocalPolynomial_map_sorted {n : ℕ} (a : Fin n → ℝ) :
    (oddReciprocalPolynomial a).map Complex.ofRealHom =
      ∏ j : Fin (2 * n + 1), (X - C (HGM.Blocks.circleRoot (sortedAngle a j))) := by
  rw [oddReciprocalPolynomial_map]
  simpa only [sortedAngle] using
    (Equiv.prod_comp (newRankEquiv n).symm
      (fun k => (X - C (HGM.Blocks.circleRoot (fullAngle a k))) :
        RootIndex n → ℂ[X])).symm

/-- Turns rather than radians, matching the signature theorem's root-list
interface. -/
def normalizedAngle {n : ℕ} (a : Fin n → ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  sortedAngle a j / (2 * Real.pi)

theorem normalizedAngle_mem_Ico {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < Real.pi) (j : Fin (2 * n + 1)) :
    0 ≤ normalizedAngle a j ∧ normalizedAngle a j < 1 := by
  have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact ⟨div_nonneg (sortedAngle_mem_Ico a ha j).1 hpos.le,
    (div_lt_one hpos).mpr (sortedAngle_mem_Ico a ha j).2⟩

theorem normalizedAngle_strictMono {n : ℕ} (a : Fin n → ℝ) (hstrict : StrictMono a)
    (ha : ∀ i, 0 < a i ∧ a i < Real.pi) : StrictMono (normalizedAngle a) := by
  intro i j hij
  exact div_lt_div_of_pos_right (sortedAngle_strictMono a hstrict ha hij)
    (mul_pos (by norm_num) Real.pi_pos)

theorem rootExp_normalize (t : ℝ) :
    HGM.SignaturePhases.rootExp (t / (2 * Real.pi)) = HGM.Blocks.circleRoot t := by
  have hc : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have ht : (2 * Real.pi) * (t / (2 * Real.pi)) = t := by field_simp
  change Complex.exp (((2 * Real.pi * (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = _
  rw [ht]
  rfl

theorem oddReciprocalPolynomial_map_normalized {n : ℕ} (a : Fin n → ℝ) :
    (oddReciprocalPolynomial a).map Complex.ofRealHom =
      ∏ j : Fin (2 * n + 1), (X - C (HGM.SignaturePhases.rootExp (normalizedAngle a j))) := by
  rw [oddReciprocalPolynomial_map_sorted]
  apply Finset.prod_congr rfl
  intro j _
  rw [normalizedAngle, rootExp_normalize]

/-- Changing from radians to turns preserves every cumulative blue count,
with all multiplicities retained. -/
theorem countBelow_normalize {m : ℕ} (b : Fin m → ℝ) (t : ℝ) :
    HGM.Blocks.countBelow (fun k => b k / (2 * Real.pi)) (t / (2 * Real.pi)) =
      HGM.Blocks.countBelow b t := by
  unfold HGM.Blocks.countBelow
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact div_lt_div_iff_of_pos_right (mul_pos (by norm_num) Real.pi_pos)

theorem circleRoot_fullAngle_injective {n : ℕ} (a : Fin n → ℝ)
    (hstrict : StrictMono a) (ha : ∀ i, 0 < a i ∧ a i < Real.pi) :
    Function.Injective (fun k : RootIndex n => HGM.Blocks.circleRoot (fullAngle a k)) := by
  intro i j hij
  exact fullAngle_injective a hstrict ha
    (HGM.Blocks.circleRoot_injective_on (fullAngle_mem_Ico a ha i)
      (fullAngle_mem_Ico a ha j) hij)

/-- The strict interior half-angle hypotheses give a genuinely separable
spectral polynomial, rather than just a chosen list with distinct indices. -/
theorem oddReciprocalPolynomial_separable {n : ℕ} (a : Fin n → ℝ)
    (hstrict : StrictMono a) (ha : ∀ i, 0 < a i ∧ a i < Real.pi) :
    (oddReciprocalPolynomial a).Separable := by
  apply (Polynomial.separable_map Complex.ofRealHom).mp
  rw [oddReciprocalPolynomial_map]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr (circleRoot_fullAngle_injective a hstrict ha)

/-- All roots stay on the unit circle, including at repeated endpoints. -/
theorem oddReciprocalPolynomial_unitCircleRoots {n : ℕ} (a : Fin n → ℝ) :
    HGM.UnitCircle.UnitCircleRoots (oddReciprocalPolynomial a) := by
  intro z hz
  change Polynomial.eval₂ Complex.ofRealHom z (oddReciprocalPolynomial a) = 0 at hz
  have he : eval z ((oddReciprocalPolynomial a).map Complex.ofRealHom) = 0 := by
    simpa only [Polynomial.eval_map] using hz
  rw [oddReciprocalPolynomial_map, Polynomial.eval_prod] at he
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp he
  have hroot : z = HGM.Blocks.circleRoot (fullAngle a k) := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hk
  rw [hroot]
  exact HGM.Blocks.norm_circleRoot _

theorem splitPolynomial_separable {n : ℕ} (a c : Fin n → ℝ)
    (ham : Monotone a) (hcm : StrictMono c)
    (ha : ∀ i, 0 ≤ a i ∧ a i < Real.pi) (hc : ∀ i, 0 < c i ∧ c i < Real.pi)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (oddReciprocalPolynomial (splitAngle a c ε)).Separable :=
  oddReciprocalPolynomial_separable _ (splitAngle_strictMono a c ham hcm hε hε1)
    (splitAngle_mem_Ioo a c ha hc hε hε1)

end HGM.Core.SignatureSplit
