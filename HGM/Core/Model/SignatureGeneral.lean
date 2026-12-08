import HGM.Core.Model.SignatureGram
import HGM.Core.Blocks.Converse
import HGM.Core.Signature.SplitRoots
import HGM.Core.Signature.SplitSigns

/-!
# The canonical signature formula with repeated roots

The first spectrum is split through actual admissible polynomial triples.
The canonical cyclic Gram matrix supplies continuity of the actual invariant
form, and the finite cyclic-cut identity identifies the limiting sign sum.
-/

noncomputable section

open Polynomial Module Filter Topology
open scoped BigOperators

namespace HGM.ModelSignatureGeneral

open HGM.Core.SignatureSplit HGM.Core.SignatureSplitSigns
open HGM.BlockConverse

/-- The checked simple-root formula, expressed in the manuscript's radians. -/
theorem simple_radian_formula (T : HGM.Triple) (hodd : Odd T.d)
    (R : RootAngles T) (hstrict : StrictMono R.red) :
    |(SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        SignatureInertia.negativeIndex T.signatureForm| = |R.signedSum| := by
  let S : T.SignatureRootAngles :=
    { red := fun i => R.red i / (2 * Real.pi)
      blue := fun i => R.blue i / (2 * Real.pi)
      red_mem := fun i => ⟨div_nonneg (R.red_mem i).1 (by positivity),
        (div_lt_one (by positivity)).mpr (R.red_mem i).2⟩
      blue_mem := fun i => ⟨div_nonneg (R.blue_mem i).1 (by positivity),
        (div_lt_one (by positivity)).mpr (R.blue_mem i).2⟩
      f_roots := by
        rw [R.f_factor]
        apply Finset.prod_congr rfl
        intro i _
        rw [rootExp_normalize]
      g_roots := by
        rw [R.g_factor]
        apply Finset.prod_congr rfl
        intro i _
        rw [rootExp_normalize] }
  have hs : StrictMono S.red := by
    intro i j hij
    exact div_lt_div_of_pos_right (hstrict hij) (by positivity)
  have h := T.simple_signature hodd S hs
  simpa only [S, RootAngles.signedSum, countBelow_normalize] using h

/-- A finite product of genuine interior defects. -/
def angleDefectProduct {n : ℕ} (a : Fin n → FunctionGroup.Angle) : HGM.CorePoly :=
  Blocks.defectProduct (fun i => FunctionGroup.angleDefect (a i))

@[simp] theorem angleDefectProduct_poly {n : ℕ} (a : Fin n → FunctionGroup.Angle) :
    (angleDefectProduct a).poly = ∏ i, Blocks.rootQuadratic (a i) := by
  rw [angleDefectProduct, Blocks.defectProduct_poly]
  rfl

@[simp] theorem angleDefectProduct_degree {n : ℕ} (a : Fin n → FunctionGroup.Angle) :
    (angleDefectProduct a).poly.natDegree = 2 * n := by
  rw [angleDefectProduct_poly, natDegree_prod_of_monic _ _
    (fun i _ => Blocks.rootQuadratic_monic (a i))]
  simp [Nat.mul_comm]

/-- An actual triple with simple endpoint endpoint multiplicity `κ₁=1`; coprimality is a
polynomial condition, established below from separated interior roots. -/
def interiorTriple (T : HGM.Triple) {n : ℕ} (a : Fin n → FunctionGroup.Angle)
    (hd : T.d = 2 * n + 1) (hcop : IsCoprime (angleDefectProduct a).poly T.q.poly) :
    HGM.Triple where
  p := angleDefectProduct a
  q := T.q
  d := T.d
  coprime := hcop
  p_degree_lt := by rw [angleDefectProduct_degree, hd]; omega
  q_degree_le := T.q_degree_le

@[simp] theorem interiorTriple_d (T : HGM.Triple) {n : ℕ} (a : Fin n → FunctionGroup.Angle)
    (hd hcop) : (interiorTriple T a hd hcop).d = T.d := rfl

@[simp] theorem interiorTriple_kappa1 (T : HGM.Triple) {n : ℕ}
    (a : Fin n → FunctionGroup.Angle) (hd hcop) :
    (interiorTriple T a hd hcop).kappa1 = 1 := by
  change T.d - (angleDefectProduct a).poly.natDegree = 1
  rw [angleDefectProduct_degree, hd]
  omega

@[simp] theorem interiorTriple_f (T : HGM.Triple) {n : ℕ}
    (a : Fin n → FunctionGroup.Angle) (hd hcop) :
    (interiorTriple T a hd hcop).f = oddReciprocalPolynomial (fun i => (a i : ℝ)) := by
  rw [HGM.Triple.f, interiorTriple_kappa1, pow_one]
  change (X - 1) * (angleDefectProduct a).poly = _
  rw [angleDefectProduct_poly]
  rfl

@[simp] theorem interiorTriple_g (T : HGM.Triple) {n : ℕ}
    (a : Fin n → FunctionGroup.Angle) (hd hcop) :
    (interiorTriple T a hd hcop).g = T.g := rfl

end HGM.ModelSignatureGeneral

namespace HGM.BlockConverse.HalfAngles

open HGM.ModelSignatureGeneral HGM.Core.SignatureSplit HGM.Core.SignatureSplitSigns

variable {T : HGM.Triple} {r m : ℕ} (D : HGM.BlockConverse.HalfAngles T r m)

include D

/-- The missing copies of `1` are represented by an initial list of zero
half-angle slots; every slot retains its own multiplicity. -/
def padded (z : ℕ) : Fin (z + r) → ℝ :=
  Fin.addCases (fun _ : Fin z => 0) (fun i => (D.red i : ℝ))

theorem padded_mem (z : ℕ) (i : Fin (z + r)) :
    0 ≤ D.padded z i ∧ D.padded z i < Real.pi := by
  induction i using Fin.addCases with
  | left i => simpa only [padded, Fin.addCases_left] using
      (show (0 : ℝ) ≤ 0 ∧ 0 < Real.pi from ⟨le_rfl, Real.pi_pos⟩)
  | right i => simpa only [padded, Fin.addCases_right] using
      ⟨(D.red i).property.1.le, (D.red i).property.2⟩

theorem padded_mono (z : ℕ) : Monotone (D.padded z) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp only [padded, Fin.addCases_left, le_refl]
    | right j => simpa only [padded, Fin.addCases_left, Fin.addCases_right] using
        (D.red j).property.1.le
  | right i =>
    induction j using Fin.addCases with
    | left j => have hj := j.isLt; change z + i.val ≤ j.val at hij; omega
    | right j =>
      simpa only [padded, Fin.addCases_right] using D.red_mono
        (show i ≤ j by change i.val ≤ j.val; change z + i.val ≤ z + j.val at hij; omega)

theorem padded_disjoint (z : ℕ) :
    ∀ i j, D.padded z i ≠ (D.blue j : ℝ) := by
  intro i j
  induction i using Fin.addCases with
  | left i => simpa only [padded, Fin.addCases_left] using ne_of_lt (D.blue j).property.1
  | right i => simpa only [padded, Fin.addCases_right] using D.disjoint i j

theorem dimension_padded (z : ℕ) (hκ : T.kappa1 = 1 + 2 * z) :
    T.d = 2 * (z + r) + 1 := by
  have h := D.dimension_red
  omega

theorem padded_f (z : ℕ) (hκ : T.kappa1 = 1 + 2 * z) :
    T.f = oddReciprocalPolynomial (D.padded z) := by
  rw [HGM.Triple.f, D.p_factor, oddReciprocalPolynomial]
  unfold padded
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Blocks.rootQuadratic_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← pow_mul, ← pow_succ']
  congr 2
  omega

theorem interior_coprime {n : ℕ} (a : Fin n → FunctionGroup.Angle)
    (hsep : ∀ i j, (a i : ℝ) ≠ (D.blue j : ℝ)) :
    IsCoprime (angleDefectProduct a).poly T.q.poly := by
  rw [angleDefectProduct_poly, D.q_factor]
  apply IsCoprime.prod_left
  intro i _
  apply IsCoprime.prod_right
  intro j _
  exact FunctionGroup.defectFactor_coprime (by
    intro hij
    exact hsep i j (congrArg Subtype.val hij))

/-- The cumulative count at every original zero slot is zero. -/
theorem padded_count_zero (z : ℕ) (i : Fin (z + r)) (hi : i.val < z) :
    Blocks.countBelow (fun j => (D.blue j : ℝ)) (D.padded z i) = 0 := by
  induction i using Fin.addCases with
  | left i =>
    unfold Blocks.countBelow
    have hempty : (Finset.univ.filter fun j : Fin m => (D.blue j : ℝ) < D.padded z (Fin.castAdd r i)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j _
      simpa only [padded, Fin.addCases_left] using not_lt_of_ge (D.blue j).property.1.le
    rw [hempty, Finset.card_empty]
  | right i => change z + i.val < z at hi; omega

theorem padded_oldTotal (hodd : Odd T.d) (z : ℕ) (hκ : T.kappa1 = 1 + 2 * z) :
    oldTotal z (fun i => Blocks.countBelow (fun j => (D.blue j : ℝ)) (D.padded z i)) =
      D.signedSum := by
  classical
  rw [HGM.BlockConverse.HalfAngles.signedSum, Blocks.sum_rootSign_no_crossings,
    if_neg (Nat.not_even_iff_odd.mpr (D.kappa1_odd hodd))]
  unfold oldTotal HGM.BlockConverse.HalfAngles.positiveSign HGM.BlockConverse.HalfAngles.below
  congr 2
  rw [Finset.sum_filter, Fin.sum_univ_add]
  have hzero : (∑ i : Fin z, if z ≤ (Fin.castAdd r i).val then
      Blocks.rootSign ((Fin.castAdd r i).val + z + 2)
        (Blocks.countBelow (fun j => (D.blue j : ℝ)) (D.padded z (Fin.castAdd r i))) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [Fin.val_castAdd, if_neg (not_le.mpr i.isLt)]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_natAdd, padded, Fin.addCases_right, Nat.le_add_right, if_true]
  congr 1
  omega

/-- Strict interior half-angles give the actual simple-root formula in the
half-list coordinates used by the cyclic-cut calculation. -/
theorem simple_formula (hodd : Odd T.d) (hκ : T.kappa1 = 1)
    (hstrict : StrictMono (fun i => (D.red i : ℝ))) :
    |(SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        SignatureInertia.negativeIndex T.signatureForm| = |D.signedSum| := by
  let a : Fin r → ℝ := fun i => D.red i
  have ha (i : Fin r) : 0 < a i ∧ a i < Real.pi := (D.red i).property
  have hd : T.d = 2 * r + 1 := by have := D.dimension_red; omega
  have hf : T.f = oddReciprocalPolynomial a := by
    rw [HGM.Triple.f, hκ, pow_one, D.p_factor]
    rfl
  let R : RootAngles T :=
    { red := fun i => sortedAngle a (Fin.cast hd i)
      blue := D.rootAngles.blue
      red_mem := fun i => sortedAngle_mem_Ico a ha _
      blue_mem := D.rootAngles.blue_mem
      red_mono := fun i j hij => (sortedAngle_strictMono a hstrict ha).monotone hij
      f_factor := by
        rw [hf, oddReciprocalPolynomial_map_sorted]
        exact (Fin.prod_congr' (fun j => X - C (Blocks.circleRoot (sortedAngle a j))) hd).symm
      g_factor := D.rootAngles.g_factor }
  have hR : StrictMono R.red := fun i j hij => sortedAngle_strictMono a hstrict ha hij
  have h := simple_radian_formula T hodd R hR
  rw [R.signedSum_eq D.rootAngles, D.rootAngles_signedSum, D.fullSignedSum_eq hodd] at h
  exact h

/-- The full repeated-first-root formula for the actual canonical form in
the genuine half-angle data. The splitting family is constructed here from
these polynomial factors; no form-family or signature identity is assumed. -/
theorem signature_formula (hodd : Odd T.d) :
    |(SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        SignatureInertia.negativeIndex T.signatureForm| = |D.signedSum| := by
  classical
  obtain ⟨z, hz⟩ := D.kappa1_odd hodd
  have hκ : T.kappa1 = 1 + 2 * z := by omega
  let n := z + r
  let a : Fin n → ℝ := D.padded z
  let c := targetAngle n
  let b : Fin m → ℝ := fun j => D.blue j
  have ha (i : Fin n) : 0 ≤ a i ∧ a i < Real.pi := D.padded_mem z i
  have ham : Monotone a := D.padded_mono z
  have hcm : StrictMono c := targetAngle_strictMono n
  have hc (i : Fin n) : 0 < c i ∧ c i < Real.pi := targetAngle_mem_Ioo n i
  have hsep : ∀ i j, a i ≠ b j := D.padded_disjoint z
  have hec := eventually_finite_comparisons (splitAngle a c)
    (fun i => (continuous_splitAngle a c i).continuousAt) b (by simpa using hsep)
  have hen := eventually_split_countBelow a c b hsep
  obtain ⟨δ, hδ, hδP⟩ := exists_pos_radius (hec.and hen)
  let ρ : ℝ := min (δ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (by norm_num)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let S := Set.Icc (0 : ℝ) ρ
  let o : S := ⟨0, ⟨le_rfl, hρ.le⟩⟩
  have hbounds (ε : S) (hne : (ε : ℝ) ≠ 0) : 0 < (ε : ℝ) ∧ (ε : ℝ) < 1 :=
    ⟨lt_of_le_of_ne ε.property.1 (Ne.symm hne), ε.property.2.trans_lt hρ1⟩
  let A (ε : S) (hne : (ε : ℝ) ≠ 0) : Fin n → FunctionGroup.Angle := fun i =>
    ⟨splitAngle a c ε i, splitAngle_mem_Ioo a c ha hc
      (hbounds ε hne).1 (hbounds ε hne).2 i⟩
  have hAsep (ε : S) (hne : (ε : ℝ) ≠ 0) :
      ∀ i j, (A ε hne i : ℝ) ≠ (D.blue j : ℝ) := by
    intro i j
    exact ((hδP ε (hbounds ε hne).1 (ε.property.2.trans_lt hρδ)).1 i j).2.2
  have hdim : T.d = 2 * n + 1 := D.dimension_padded z hκ
  let P (ε : S) (hne : (ε : ℝ) ≠ 0) :=
    interiorTriple T (A ε hne) hdim (D.interior_coprime _ (hAsep ε hne))
  let F : S → HGM.Triple := fun ε => if h : (ε : ℝ) = 0 then T else P ε h
  have hFd (ε : S) : (F ε).d = T.d := by
    dsimp [F]
    split_ifs <;> rfl
  have hFg (ε : S) : (F ε).g = T.g := by
    dsimp [F]
    split_ifs <;> rfl
  have hFf (ε : S) : (F ε).f = oddReciprocalPolynomial (splitAngle a c ε) := by
    by_cases h : (ε : ℝ) = 0
    · simp only [F, dif_pos h, h]
      have hs : splitAngle a c 0 = a := funext (splitAngle_zero a c)
      rw [hs]
      exact D.padded_f z hκ
    · simp only [F, dif_neg h, P, interiorTriple_f]
      rfl
  have hFcont (k : ℕ) : Continuous (fun ε : S => (F ε).f.coeff k) := by
    simp only [hFf]
    exact (continuous_splitPolynomial_coeff a c k).comp continuous_subtype_val
  have hGcont (k : ℕ) : Continuous (fun ε : S => (F ε).g.coeff k) := by
    simp only [hFg]
    exact continuous_const
  have hFo : F o = T := by simp only [F, o, dif_pos rfl]
  have ho : Odd (F o).d := by rw [hFd]; exact hodd
  have hei := HGM.Triple.signatureForm_inertia_locally_constant_of_spectral_coeff
    F T.d hFd hFcont hGcont o ho
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hei
  let t : ℝ := min (η / 2) (ρ / 2)
  have ht : 0 < t := lt_min (half_pos hη) (half_pos hρ)
  have htρ : t < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have htη : t < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let ε : S := ⟨t, ⟨ht.le, htρ.le⟩⟩
  have hε : (ε : ℝ) ≠ 0 := ne_of_gt ht
  have hdist : dist ε o < η := by
    change dist t (0 : ℝ) < η
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htη
  obtain ⟨hip, hin⟩ := hball hdist
  have hFε : F ε = P ε hε := by simp only [F, dif_neg hε]
  let E : HGM.BlockConverse.HalfAngles (F ε) n m :=
    { red := A ε hε
      blue := D.blue
      red_mono := (splitAngle_strictMono a c ham hcm (hbounds ε hε).1
        (hbounds ε hε).2).monotone
      blue_mono := D.blue_mono
      disjoint := hAsep ε hε
      p_factor := by rw [hFε]; exact angleDefectProduct_poly _
      q_factor := by rw [hFε]; exact D.q_factor }
  have hEκ : (F ε).kappa1 = 1 := by rw [hFε]; exact interiorTriple_kappa1 _ _ _ _
  have hEodd : Odd (F ε).d := by rw [hFd]; exact hodd
  have hEs := E.simple_formula hEodd hEκ
    (splitAngle_strictMono a c ham hcm (hbounds ε hε).1 (hbounds ε hε).2)
  let N : Fin n → ℕ := fun i => Blocks.countBelow b (a i)
  have hcounts (i : Fin n) : E.below i = N i :=
    (hδP ε (hbounds ε hε).1 (ε.property.2.trans_lt hρδ)).2 i
  have hEsum : E.signedSum = newTotal N := by
    rw [HGM.BlockConverse.HalfAngles.signedSum, hEκ, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, Blocks.rootSign]
    unfold newTotal HGM.BlockConverse.HalfAngles.positiveSign
    simp only [hEκ, hcounts]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega
  have hNzero (i : Fin n) (hi : i.val < z) : N i = 0 := D.padded_count_zero z i hi
  have hcut : |newTotal N| = |D.signedSum| := by
    rw [abs_newTotal_eq_abs_oldTotal (show z ≤ n by dsimp [n]; omega) N hNzero]
    exact congrArg abs (D.padded_oldTotal hodd z hκ)
  rw [hEsum] at hEs
  rw [hip, hin, hFo] at hEs
  exact hEs.trans hcut

end HGM.BlockConverse.HalfAngles

namespace HGM.BlockConverse.RootAngles

variable {T : HGM.Triple} (R : HGM.BlockConverse.RootAngles T)

include R

/-- The exact canonical complex signature formula for arbitrary repeated
same-color roots. Complete root lists and their polynomial factorizations
are the only spectral data supplied as premises. -/
theorem signature_formula (hodd : Odd T.d) :
    |(HGM.SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        HGM.SignatureInertia.negativeIndex T.signatureForm| = |R.signedSum| := by
  obtain ⟨r, m, ⟨D⟩⟩ := HGM.BlockConverse.exists_halfAngles T
    R.p_unitCircleRoots R.q_unitCircleRoots
  have h := D.signature_formula hodd
  rw [← D.fullSignedSum_eq hodd, ← D.rootAngles_signedSum,
    ← R.signedSum_eq D.rootAngles] at h
  exact h

/-- Part (a) of the signature lemma for the actual canonical complex form,
with the polynomial and ordering converse now discharged. -/
theorem isHyperbolicBlock_iff_signature (hodd : Odd T.d) (hd : 3 ≤ T.d)
    (hadm : T.Admissible) :
    HGM.Blocks.IsHyperbolicBlock T ↔
      |(HGM.SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        HGM.SignatureInertia.negativeIndex T.signatureForm| = (T.d : ℤ) - 2 := by
  rw [R.signature_formula hodd]
  exact R.isHyperbolicBlock_iff hodd hd hadm

/-- The adjacent-sign rule retains multiplicities even when two adjacent
first roots coincide. The lower endpoint is excluded by actual coprimality. -/
theorem adjacent_flip (i j : Fin T.d) (hji : j.val = i.val + 1) :
    HGM.Blocks.rootSign (j.val + 1) (HGM.Blocks.countBelow R.blue (R.red j)) =
        -HGM.Blocks.rootSign (i.val + 1) (HGM.Blocks.countBelow R.blue (R.red i)) ↔
      Even (HGM.Blocks.countBetween R.blue (R.red i) (R.red j)) := by
  have hij : i ≤ j := by change i.val ≤ j.val; omega
  have h := HGM.Blocks.rootSign_flip_iff_even_between R.blue (i.val + 1)
    (R.red_mono hij) (fun k => (R.disjoint i k).symm)
  simpa only [hji, Nat.add_assoc] using h

/-- The manuscript's `p=1` conclusion, for the actual canonical form. -/
theorem signature_difference_of_p_one (hodd : Odd T.d) (hp : T.p.poly = 1) :
    |(HGM.SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        HGM.SignatureInertia.negativeIndex T.signatureForm| = 1 := by
  obtain ⟨r, m, ⟨D⟩⟩ := HGM.BlockConverse.exists_halfAngles T
    R.p_unitCircleRoots R.q_unitCircleRoots
  have hr : r = 0 := by
    have h := D.p_degree
    rw [hp, Polynomial.natDegree_one] at h
    omega
  subst r
  have h := D.signature_formula hodd
  simp only [HGM.BlockConverse.HalfAngles.signedSum, Fin.sum_univ_zero, mul_zero,
    add_zero] at h
  rw [HGM.Blocks.sum_rootSign_no_crossings,
    if_neg (Nat.not_even_iff_odd.mpr (D.kappa1_odd hodd))] at h
  norm_num at h
  exact h

end HGM.BlockConverse.RootAngles

namespace HGM.Triple

/-- The original unit-circle hypothesis supplies complete ordered source
root lists, with all multiplicities retained. -/
theorem exists_signature_rootAngles (T : HGM.Triple)
    (hp : HGM.UnitCircle.UnitCircleRoots T.p.poly)
    (hq : HGM.UnitCircle.UnitCircleRoots T.q.poly) :
    Nonempty (HGM.BlockConverse.RootAngles T) := by
  obtain ⟨r, m, ⟨D⟩⟩ := HGM.BlockConverse.exists_halfAngles T hp hq
  exact ⟨D.rootAngles⟩

end HGM.Triple
