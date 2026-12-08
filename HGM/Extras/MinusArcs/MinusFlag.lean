import HGM.Extras.MinusArcs.Minus
import HGM.Extras.MinusArcs.Flag
import HGM.Extras.MinusArcs.Arcs
import HGM.Extras.MinusArcs.Folding
import HGM.Extras.MinusArcs.FacetBound

/-! # The explicit minus-floor flag certificates

The cones in this file are the spans of the literal flag generators in
the minus-arc flag construction, Theorem `thm:flag-minus`. All angle and coefficient estimates
are proved for the actual minus arcs.
-/

noncomputable section
namespace HGM.Dwork

open Real Set Polynomial
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {m : ℕ}

/-- A weighted prefix vector has exactly the prescribed partial-fraction
pairing. -/
theorem dot_weighted_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (r : ℕ) (H K : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (fun i => K (θ i)*prefixEpsilon θ r i) =
      average (prefixSet θ r) (fun a => H a*K a) := by
  rw [dotForm_apply,← sum_epsilon_nodes θ hinj (prefixSet θ r) (prefixSet_subset_nodes θ r)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [prefixEpsilon]
  ring

theorem dot_prefixEpsilon (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (r : ℕ) (H : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (prefixEpsilon θ r) = average (prefixSet θ r) H := by
  simpa only [one_mul,mul_one] using dot_weighted_prefixEpsilon θ hinj r H (fun _ => 1)

/-- The two new even generators have the exact pairings from the source. -/
theorem dot_flagF (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (s : Fin m) (H : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (flagF θ s) =
      w (θ s)*average (prefixSet θ (s.val+1)) (fun a => H a/w a) := by
  rw [dotForm_apply,← sum_epsilon_nodes θ hinj (prefixSet θ (s.val+1))
    (prefixSet_subset_nodes θ (s.val+1)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [flagF_formula θ hinj hθ]
  simp only [prefixEpsilon]
  ring

theorem dot_flagG (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (s : Fin m) (H : ℝ → ℝ) :
    dotForm (fun i => H (θ i)) (flagG θ s) =
      w (θ s)*average (prefixSet θ (s.val+1)) (fun a => (w a-1)*H a/w a) := by
  rw [dotForm_apply,← sum_epsilon_nodes θ hinj (prefixSet θ (s.val+1))
    (prefixSet_subset_nodes θ (s.val+1)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [flagG_formula θ hinj hθ]
  simp only [prefixEpsilon]
  ring

theorem wU_flagF (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (s : Fin m) (k : ℤ) :
    diagonal (fun i => w (θ i)*U k (θ i)) (flagF θ s) =
      w (θ s) • (fun i => U k (θ i)*prefixEpsilon θ (s.val+1) i) := by
  ext i
  simp only [diagonal_apply,Pi.smul_apply,smul_eq_mul,flagF_formula θ hinj hθ]
  field_simp [(w_pos (hθ i)).ne']

theorem wU_flagG (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (s : Fin m) (k : ℤ) :
    diagonal (fun i => w (θ i)*U k (θ i)) (flagG θ s) =
      w (θ s) • (fun i => (w (θ i)-1)*U k (θ i)*prefixEpsilon θ (s.val+1) i) := by
  ext i
  simp only [diagonal_apply,Pi.smul_apply,smul_eq_mul,flagG_formula θ hinj hθ]
  field_simp [(w_pos (hθ i)).ne']

/-- Linear maps with the smaller prefix seed lift to every later prefix by
adding the explicit nonnegative flag tail. -/
theorem rankOneMap_lift_prefix (θ : Fin m → ℝ) (r t : ℕ)
    (htr : t ≤ r) (hrm : r ≤ m) (H G : Vec m) {v : Vec m}
    (hv : rankOneMap (prefixEpsilon θ t) H G v ∈ evenFlagCone θ t)
    (hG : 0 ≤ dotForm G v) :
    rankOneMap (prefixEpsilon θ r) H G v ∈ evenFlagCone θ r := by
  have heq : rankOneMap (prefixEpsilon θ r) H G v =
      rankOneMap (prefixEpsilon θ t) H G v +
        dotForm G v • (prefixEpsilon θ r-prefixEpsilon θ t) := by
    simp only [rankOneMap_apply,smul_sub]
    abel
  rw [heq]
  exact (evenFlagCone θ r).add_mem (evenFlagCone_mono θ htr hv)
    (PointedCone.smul_mem _ hG (prefixEpsilon_sub_mem_evenFlagCone θ t r htr hrm))

theorem rankOneMap_prefix_supported (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (r : ℕ) (H G : Vec m) {v : Vec m} (hv : PrefixSupported r v) :
    PrefixSupported r (rankOneMap (prefixEpsilon θ r) H G v) := by
  intro i hi
  simp only [rankOneMap_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diagonal_apply]
  rw [hv i hi,prefixEpsilon_supported θ hinj r i hi]
  ring

theorem weighted_prefix_supported (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (r : ℕ) (K : ℝ → ℝ) :
    PrefixSupported r (fun i => K (θ i)*prefixEpsilon θ r i) := by
  intro i hi
  change K (θ i)*prefixEpsilon θ r i = 0
  rw [prefixEpsilon_supported θ hinj r i hi,mul_zero]

/-- Paired fusion gives every facet of the `ue` return on a basis vector.
The scalar input consists solely of basis-average domination and signs. -/
theorem ue_U_prefix_mem_spine (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (N r : ℕ)
    (hroot : ∀ i, MinusRoot (N : ℤ) (θ i))
    (hdom : ∀ s : Fin m, s.val < r → ∀ l ∈ Finset.Ioo (0 : ℤ) (N : ℤ),
      average (prefixSet θ r \ prefixSet θ s.val) (U l) ≤ average (prefixSet θ r) (U l))
    (hpos : ∀ l ∈ Finset.Ioo (0 : ℤ) (N : ℤ), 0 ≤ average (prefixSet θ r) (U l))
    (j a : ℕ) (hj : j < N) (ha : a = j ∨ a = j+1) (k : ℤ)
    (hk : 0 < k ∧ k < (N : ℤ)) :
    ueMap θ (prefixEpsilon θ r) a j
      (fun i => U k (θ i)*prefixEpsilon θ r i) ∈ flagSpineCone θ r := by
  classical
  apply (mem_flagSpineCone_iff θ hinj hθ r
    (rankOneMap_prefix_supported θ hinj r _ _ (weighted_prefix_supported θ hinj r _))).mpr
  intro s hs
  change 0 ≤ facet θ s (rankOneMap (prefixEpsilon θ r)
    (fun i => -U (a : ℤ) (θ i)) (fun i => D (j : ℤ) (θ i))
      (fun i => U k (θ i)*prefixEpsilon θ r i))
  rw [facet_rankOneMap_prefixEpsilon θ hinj hθ s r hs
    (fun β => -U (a : ℤ) β) (D (j : ℤ)) (U k)]
  have hT : ∀ β ∈ prefixSet θ r, (0 < β ∧ β < π) ∧ MinusRoot (N : ℤ) β := by
    intro β hβ
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hβ
    exact ⟨hθ i,hroot i⟩
  have hA : ∀ β ∈ prefixSet θ r \ prefixSet θ s.val,
      (0 < β ∧ β < π) ∧ MinusRoot (N : ℤ) β :=
    fun β hβ => hT β (Finset.mem_sdiff.mp hβ).1
  have hp := paired_fusion_average_le a j (by exact_mod_cast hj) ha hk
    (prefixSet θ r \ prefixSet θ s.val) (prefixSet θ r) hA hT (hdom s hs) hpos
  have hn : average (prefixSet θ r \ prefixSet θ s.val)
      (fun β => -U (a : ℤ) β*U k β) =
      -average (prefixSet θ r \ prefixSet θ s.val) (fun β => U (a : ℤ) β*U k β) := by
    simp only [average,neg_mul,mul_neg,Finset.sum_neg_distrib]
  rw [hn]
  linarith

/-- The `ue` return is valid on every positive folded new generator. -/
theorem ue_folded_prefix_mem_spine (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (N r : ℕ)
    (hroot : ∀ i, MinusRoot (N : ℤ) (θ i))
    (hdom : ∀ s : Fin m, s.val < r → ∀ l ∈ Finset.Ioo (0 : ℤ) (N : ℤ),
      average (prefixSet θ r \ prefixSet θ s.val) (U l) ≤ average (prefixSet θ r) (U l))
    (hpos : ∀ l ∈ Finset.Ioo (0 : ℤ) (N : ℤ), 0 ≤ average (prefixSet θ r) (U l))
    (j a : ℕ) (hj : j < N) (ha : a = j ∨ a = j+1) {K : ℝ → ℝ}
    (hK : FoldingExpansion (N : ℤ) K) :
    ueMap θ (prefixEpsilon θ r) a j
      (fun i => K (θ i)*prefixEpsilon θ r i) ∈ flagSpineCone θ r := by
  classical
  obtain ⟨c,hc,hK⟩ := hK
  have heq : (fun i => K (θ i)*prefixEpsilon θ r i) =
      ∑ l ∈ Finset.Ioo (0 : ℤ) (N : ℤ),
        c l • (fun i => U l (θ i)*prefixEpsilon θ r i) := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hK (θ i) (hθ i) (hroot i),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq,map_sum]
  apply (flagSpineCone θ r).sum_mem
  intro l hl
  rw [map_smul]
  exact PointedCone.smul_mem _ (hc l hl)
    (ue_U_prefix_mem_spine θ hinj hθ N r hroot hdom hpos j a hj ha l (Finset.mem_Ioo.mp hl))

/-- Every positive folded function gives an odd-cone vector, by its actual
finite expansion in the prescribed generators. -/
theorem folded_diagonal_mem_oddFlagCone (θ : Fin m → ℝ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (N r : ℕ)
    (hroot : ∀ i, MinusRoot (N : ℤ) (θ i)) {H : ℝ → ℝ}
    (hH : FoldingExpansion (N : ℤ) H) {v : Vec m}
    (hv : v ∈ evenFlagCone θ r) :
    diagonal (fun i => w (θ i) * H (θ i)) v ∈ oddFlagCone θ r N := by
  classical
  obtain ⟨c,hc,hH⟩ := hH
  have heq : diagonal (fun i => w (θ i)*H (θ i)) v =
      ∑ l ∈ Finset.Ioo (0 : ℤ) (N : ℤ),
        c l • diagonal (fun i => w (θ i)*U l (θ i)) v := by
    ext i
    simp only [diagonal_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hH (θ i) (hθ i) (hroot i),Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq]
  apply (oddFlagCone θ r N).sum_mem
  intro l hl
  apply PointedCone.smul_mem _ (hc l hl)
  have hl' := Finset.mem_Ioo.mp hl
  have he : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (by omega)
  simpa only [he] using wU_mem_oddFlagCone θ r N l.toNat (by omega) (by omega) hv

/-- Condition (iv): every `D_j` diagonal preserves the odd cone. The
coefficients come from the universal folding identity, not a matrix test. -/
theorem D_diagonal_mem_oddFlagCone (θ : Fin m → ℝ)
    (hθ : ∀ i, 0 < θ i ∧ θ i < π) (N r j : ℕ)
    (hroot : ∀ i, MinusRoot (N : ℤ) (θ i)) (hj : j < N)
    {v : Vec m} (hv : v ∈ oddFlagCone θ r N) :
    diagonal (fun i => D (j : ℤ) (θ i)) v ∈ oddFlagCone θ r N := by
  classical
  apply linear_mem_span (oddGenerators θ r N) (oddFlagCone θ r N)
    (diagonal (fun i => D (j : ℤ) (θ i))) _ hv
  intro v hv
  obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have hk' := Finset.mem_Icc.mp hk
  have hy' : y ∈ evenFlagCone θ r := PointedCone.subset_span hy
  have hfold := D_product_expansion (N := (N : ℤ)) (n := (k : ℤ)) j
    (by exact_mod_cast hj) ⟨by omega,by omega⟩
  have hmem := folded_diagonal_mem_oddFlagCone θ hθ N r hroot hfold hy'
  convert hmem using 1
  ext i
  simp only [diagonal_apply]
  ring

/-- The finite-node implementation of a prefix is exactly the manuscript's
initial minus arc. -/
theorem prefixSet_minusAngle (N m r : ℕ) (hr : r ≤ m) :
    prefixSet (fun i : Fin m => minusAngle N i.val) r = minusArc N r := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr (Finset.mem_filter.mp hi).2,rfl⟩
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hir : i < r := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨⟨i,lt_of_lt_of_le hir hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hir⟩,rfl⟩

/-- The concrete nodes have the required distinctness. -/
theorem minusNodes_injective (N m : ℕ) (hN : 0 < N) :
    Function.Injective (fun i : Fin m => minusAngle N i.val) := by
  intro i j h
  apply Fin.ext
  exact (minusAngle_strictMono N hN).injective h

/-- Root hypotheses for folding are proved from the literal angles. -/
theorem minusNodes_root (N m : ℕ) (hN : 0 < N) (i : Fin m) :
    MinusRoot (N : ℤ) (minusAngle N i.val) := by
  exact ⟨by simpa only [Int.cast_natCast] using minusAngle_sin_frequency N i.val hN,
    by simpa only [Int.cast_natCast] using minusAngle_cos_frequency N i.val hN⟩

theorem icoeff_three (P : ℝ[X]) (k : ℤ) :
    icoeff ((1 + Polynomial.X + Polynomial.X ^ 2)*P) k =
      icoeff P k + icoeff P (k-1) + icoeff P (k-2) := by
  have he : (1 + Polynomial.X + Polynomial.X ^ 2)*P =
      P + Polynomial.X*P + Polynomial.X*(Polynomial.X*P) := by ring
  rw [he,icoeff_add,icoeff_add,icoeff_X_mul,icoeff_X_mul,icoeff_X_mul]
  simp only [show k-1-1 = k-2 by omega]

/-- The scalar `D` signs on every inserted `f` generator. -/
theorem minus_flagF_D_nonneg (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (s : Fin m) (k : ℕ) (hk : k < N) :
    0 ≤ dotForm (fun i => D (k : ℤ) (minusAngle N i.val))
      (flagF (fun i : Fin m => minusAngle N i.val) s) := by
  let θ := fun i : Fin m => minusAngle N i.val
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  change 0 ≤ dotForm (fun i => D (k : ℤ) (θ i)) (flagF θ s)
  rw [dot_flagF θ hinj hθ s, prefixSet_minusAngle N m (s.val+1) (by omega)]
  by_cases hs : s.val = 0
  · have hsθ : θ s = π / (N : ℝ) := by simp [θ,minusAngle,hs]
    have hsingle : average (minusArc N 1) (fun a => D (k : ℤ) a/w a) =
        D (k : ℤ) (π / (N : ℝ))/w (π / (N : ℝ)) := by
      simp [minusArc,minusAngle,average,epsilon]
    rw [hs,Nat.zero_add,hsθ,hsingle]
    have hw := w_pos (firstMinus_angle hN)
    have he : w (π / (N : ℝ))*(D (k : ℤ) (π / (N : ℝ))/w (π / (N : ℝ))) =
        D (k : ℤ) (π / (N : ℝ)) := by field_simp
    rw [he]
    exact firstMinus_D_nonneg hN hk
  · have hr : 2 ≤ s.val+1 := by omega
    have hNr : 2*(s.val+1) ≤ N := by omega
    rw [minus_average_D_div_w (by omega) hr hNr hk]
    exact mul_nonneg (w_pos (hθ s)).le (minusb_nonneg hr hNr _)

/-- The compensating generator occurs only after the first node; its
`D` signs are the three explicit neighboring nonnegative coefficients. -/
theorem minus_flagG_D_nonneg (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (s : Fin m) (hsw : w (minusAngle N s.val) < 1) (k : ℕ) (hk : k < N) :
    0 ≤ dotForm (fun i => D (k : ℤ) (minusAngle N i.val))
      (flagG (fun i : Fin m => minusAngle N i.val) s) := by
  let θ := fun i : Fin m => minusAngle N i.val
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  have hs : s.val ≠ 0 := by
    intro hz
    have hw := firstMinus_w_gt_one hN
    have he : minusAngle N s.val = π / (N : ℝ) := by simp [minusAngle,hz]
    rw [he] at hsw
    linarith
  have hr : 2 ≤ s.val+1 := by omega
  have hNr : 2*(s.val+1) ≤ N := by omega
  change 0 ≤ dotForm (fun i => D (k : ℤ) (θ i)) (flagG θ s)
  rw [dot_flagG θ hinj hθ s,prefixSet_minusAngle N m (s.val+1) (by omega),
    minus_average_w_sub_one_D_div_w (by omega) hr hNr hk,icoeff_three]
  exact mul_nonneg (w_pos (hθ s)).le
    (add_nonneg (add_nonneg (minusb_nonneg hr hNr _) (minusb_nonneg hr hNr _))
      (minusb_nonneg hr hNr _))

/-- Condition (ii) on the entire actual even cone. -/
theorem minus_D_sign (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (k : ℕ) (hk : k < N) {v : Vec m}
    (hv : v ∈ evenFlagCone (fun i : Fin m => minusAngle N i.val) r) :
    0 ≤ dotForm (fun i => D (k : ℤ) (minusAngle N i.val)) v := by
  classical
  apply form_nonneg_span (evenGenerators (fun i : Fin m => minusAngle N i.val) r)
    (dotForm (fun i => D (k : ℤ) (minusAngle N i.val))) _ hv
  intro v hv
  change v ∈ evenGenerators (fun i : Fin m => minusAngle N i.val) r at hv
  unfold evenGenerators at hv
  rcases Finset.mem_union.mp hv with hf | hg
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    exact minus_flagF_D_nonneg N m hN hm s k hk
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hg
    exact minus_flagG_D_nonneg N m hN hm s (Finset.mem_filter.mp hs).2.2 k hk

theorem U_basis_expansion {N k : ℤ} (hk : 0 < k ∧ k < N) : FoldingExpansion N (U k) := by
  classical
  refine ⟨fun l => if l = k then 1 else 0,?_,?_⟩
  · intro l hl
    dsimp only
    split_ifs <;> norm_num
  · intro θ hθ hroot
    simp [Finset.mem_Ioo,hk.1,hk.2]

/-- Every actual initial-minus average is nonnegative on the complete
positive folding cone. -/
theorem minus_folded_average_nonneg {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hNr : 2*r ≤ N) {K : ℝ → ℝ} (hK : FoldingExpansion (N : ℤ) K) :
    0 ≤ average (minusArc N r) K := by
  apply hK.average_nonneg
  · intro β hβ
    refine ⟨minusArc_bounds hN hNr β hβ,?_⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hβ
    exact ⟨by simpa only [Int.cast_natCast] using minusAngle_sin_frequency N j hN,
      by simpa only [Int.cast_natCast] using minusAngle_cos_frequency N j hN⟩
  · intro l hl
    have hl' := Finset.mem_Ioo.mp hl
    have he : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (by omega)
    simpa only [he] using minus_average_U_nonneg hN hr hNr (k := l.toNat) (by omega)

theorem minus_folded_prefix_form_nonneg (N m : ℕ) (hN : 0 < N) (hm : 2*m ≤ N)
    (s : Fin m) {K : ℝ → ℝ} (hK : FoldingExpansion (N : ℤ) K)
    (l : ℕ) (hl : 1 ≤ l) (hlN : l < N) :
    0 ≤ dotForm (fun i => U (l : ℤ) (minusAngle N i.val))
      (fun i : Fin m => K (minusAngle N i.val)*
        prefixEpsilon (fun i : Fin m => minusAngle N i.val) (s.val+1) i) := by
  rw [dot_weighted_prefixEpsilon _ (minusNodes_injective N m hN),
    prefixSet_minusAngle N m (s.val+1) (by omega)]
  have hmul := hK.mul_U (n := (l : ℤ)) ⟨by omega,by omega⟩
  have hpos := minus_folded_average_nonneg hN (by omega : 1 ≤ s.val+1)
    (by omega : 2*(s.val+1) ≤ N) hmul
  convert hpos using 1
  apply average_congr
  intro β hβ
  ring

theorem minus_folded_prefix_total_nonneg (N m : ℕ) (hN : 0 < N) (hm : 2*m ≤ N)
    (s : Fin m) {K : ℝ → ℝ} (hK : FoldingExpansion (N : ℤ) K) :
    0 ≤ total (fun i : Fin m => K (minusAngle N i.val)*
      prefixEpsilon (fun i : Fin m => minusAngle N i.val) (s.val+1) i) := by
  change 0 ≤ dotForm (fun _ : Fin m => 1) _
  rw [dot_weighted_prefixEpsilon _ (minusNodes_injective N m hN) (s.val+1) (fun _ => 1) K,
    prefixSet_minusAngle N m (s.val+1) (by omega)]
  simp only [one_mul]
  exact minus_folded_average_nonneg hN (by omega) (by omega) hK

/-- The first clause of condition (i), for the full conic span. -/
theorem minus_U_sign (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (hlN : l < N) {v : Vec m}
    (hv : v ∈ oddFlagCone (fun i : Fin m => minusAngle N i.val) r N) :
    0 ≤ dotForm (fun i => U (l : ℤ) (minusAngle N i.val)) v := by
  classical
  let θ := fun i : Fin m => minusAngle N i.val
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  apply form_nonneg_span (oddGenerators θ r N) _ _ hv
  intro v hv
  obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have hk' := Finset.mem_Icc.mp hk
  rcases Finset.mem_union.mp hy with hf | hg
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    rw [wU_flagF θ hinj hθ s,map_smul,smul_eq_mul]
    exact mul_nonneg (w_pos (hθ s)).le
      (minus_folded_prefix_form_nonneg N m (by omega) hm s
        (U_basis_expansion ⟨by omega,by omega⟩) l hl hlN)
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hg
    rw [wU_flagG θ hinj hθ s,map_smul,smul_eq_mul]
    exact mul_nonneg (w_pos (hθ s)).le
      (minus_folded_prefix_form_nonneg N m (by omega) hm s
        (w_sub_one_product_expansion (by omega) ⟨by omega,by omega⟩) l hl hlN)

/-- The total-mass clause of condition (i). -/
theorem minus_total_sign (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N) {v : Vec m}
    (hv : v ∈ oddFlagCone (fun i : Fin m => minusAngle N i.val) r N) :
    0 ≤ total v := by
  classical
  let θ := fun i : Fin m => minusAngle N i.val
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  apply form_nonneg_span (oddGenerators θ r N) _ _ hv
  intro v hv
  obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have hk' := Finset.mem_Icc.mp hk
  rcases Finset.mem_union.mp hy with hf | hg
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    rw [wU_flagF θ hinj hθ s,map_smul,smul_eq_mul]
    exact mul_nonneg (w_pos (hθ s)).le
      (minus_folded_prefix_total_nonneg N m (by omega) hm s
        (U_basis_expansion ⟨by omega,by omega⟩))
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hg
    rw [wU_flagG θ hinj hθ s,map_smul,smul_eq_mul]
    exact mul_nonneg (w_pos (hθ s)).le
      (minus_folded_prefix_total_nonneg N m (by omega) hm s
        (w_sub_one_product_expansion (by omega) ⟨by omega,by omega⟩))

theorem minus_D_on_odd (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (j : ℕ) (hj : j < N) {v : Vec m}
    (hv : v ∈ oddFlagCone (fun i : Fin m => minusAngle N i.val) r N) :
    0 ≤ dotForm (fun i => D (j : ℤ) (minusAngle N i.val)) v := by
  rw [← total_diagonal]
  apply minus_total_sign N m r hN hm
  exact D_diagonal_mem_oddFlagCone _ (fun i => minusAngle_bounds (by omega) hm i.isLt)
    N r j (minusNodes_root N m (by omega)) hj hv

theorem minus_wU_on_even (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) {v : Vec m}
    (hv : v ∈ evenFlagCone (fun i : Fin m => minusAngle N i.val) r) :
    0 ≤ dotForm (fun i => w (minusAngle N i.val)*U (k : ℤ) (minusAngle N i.val)) v := by
  rw [← total_diagonal]
  exact minus_total_sign N m r hN hm (wU_mem_oddFlagCone _ r N k hk hkN hv)

/-- The scalar domination needed for every actual prefix facet. -/
theorem minus_prefix_domination (N m r : ℕ) (hN : 0 < N) (hm : 2*m ≤ N)
    (hr : 1 ≤ r) (hrm : r ≤ m) (s : Fin m) (hs : s.val < r)
    (l : ℤ) (hl : l ∈ Finset.Ioo (0 : ℤ) (N : ℤ)) :
    average (prefixSet (fun i : Fin m => minusAngle N i.val) r \
      prefixSet (fun i : Fin m => minusAngle N i.val) s.val) (U l) ≤
      average (prefixSet (fun i : Fin m => minusAngle N i.val) r) (U l) := by
  rw [prefixSet_minusAngle N m r hrm,prefixSet_minusAngle N m s.val (by omega)]
  have hl' := Finset.mem_Ioo.mp hl
  have he : (l.toNat : ℤ) = l := Int.toNat_of_nonneg (by omega)
  have hA : (minusArc N r \ minusArc N s.val).Nonempty := by
    apply Finset.card_pos.mp
    rw [minusArc_sdiff_card hN (by omega : s.val ≤ r)]
    omega
  simpa only [he] using minus_average_U_domination hN hr (by omega : 2*r ≤ N)
    (k := l.toNat) (by omega) _ hA (fun a ha => (Finset.mem_sdiff.mp ha).1)

theorem minus_ue_folded_local (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (hr : 1 ≤ r) (hrm : r ≤ m) (j a : ℕ) (hj : j < N) (ha : a = j ∨ a = j+1)
    {K : ℝ → ℝ} (hK : FoldingExpansion (N : ℤ) K) :
    ueMap (fun i : Fin m => minusAngle N i.val)
      (prefixEpsilon (fun i : Fin m => minusAngle N i.val) r) a j
      (fun i => K (minusAngle N i.val)*
        prefixEpsilon (fun i : Fin m => minusAngle N i.val) r i) ∈
      evenFlagCone (fun i : Fin m => minusAngle N i.val) r := by
  apply flagSpineCone_le
  apply ue_folded_prefix_mem_spine _ (minusNodes_injective N m (by omega))
    (fun i => minusAngle_bounds (by omega) hm i.isLt) N r
    (minusNodes_root N m (by omega))
    (minus_prefix_domination N m r (by omega) hm hr hrm) _ j a hj ha hK
  intro l hl
  rw [prefixSet_minusAngle N m r hrm]
  exact minus_folded_average_nonneg (by omega) hr (by omega) (U_basis_expansion (Finset.mem_Ioo.mp hl))

/-- Condition (vi) for every generator and hence the whole odd cone. -/
theorem minus_ue_return (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N) (hrm : r ≤ m)
    (j a : ℕ) (hj : j < N) (ha : a = j ∨ a = j+1) {v : Vec m}
    (hv : v ∈ oddFlagCone (fun i : Fin m => minusAngle N i.val) r N) :
    ueMap (fun i : Fin m => minusAngle N i.val)
      (prefixEpsilon (fun i : Fin m => minusAngle N i.val) r) a j v ∈
      evenFlagCone (fun i : Fin m => minusAngle N i.val) r := by
  classical
  let θ := fun i : Fin m => minusAngle N i.val
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  apply linear_mem_span (oddGenerators θ r N) (evenFlagCone θ r)
    (ueMap θ (prefixEpsilon θ r) a j) _ hv
  intro v hv
  obtain ⟨k,hk,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have hk' := Finset.mem_Icc.mp hk
  rcases Finset.mem_union.mp hy with hf | hg
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    have hsr := (Finset.mem_filter.mp hs).2
    have hfmem : flagF θ s ∈ evenFlagCone θ (s.val+1) := by
      apply flagSpineCone_le
      exact PointedCone.subset_span ⟨s,by omega,rfl⟩
    apply rankOneMap_lift_prefix θ r (s.val+1) (by omega) hrm
    · change ueMap θ (prefixEpsilon θ (s.val+1)) a j _ ∈ _
      rw [wU_flagF θ hinj hθ s,map_smul]
      exact PointedCone.smul_mem _ (w_pos (hθ s)).le
        (minus_ue_folded_local N m (s.val+1) hN hm (by omega) (by omega) j a hj ha
          (U_basis_expansion ⟨by omega,by omega⟩))
    · exact minus_D_on_odd N m (s.val+1) hN hm j hj
        (wU_mem_oddFlagCone θ (s.val+1) N k hk'.1 (by omega) hfmem)
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hg
    have hsr := (Finset.mem_filter.mp hs).2.1
    have hsw := (Finset.mem_filter.mp hs).2.2
    have hgmem : flagG θ s ∈ evenFlagCone θ (s.val+1) := by
      change flagG θ s ∈ PointedCone.span ℝ (evenGenerators θ (s.val+1) : Set (Vec m))
      apply PointedCone.subset_span
      change flagG θ s ∈ evenGenerators θ (s.val+1)
      unfold evenGenerators
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by omega,hsw⟩⟩,rfl⟩)
    apply rankOneMap_lift_prefix θ r (s.val+1) (by omega) hrm
    · change ueMap θ (prefixEpsilon θ (s.val+1)) a j _ ∈ _
      rw [wU_flagG θ hinj hθ s,map_smul]
      exact PointedCone.smul_mem _ (w_pos (hθ s)).le
        (minus_ue_folded_local N m (s.val+1) hN hm (by omega) (by omega) j a hj ha
          (w_sub_one_product_expansion (by omega) ⟨by omega,by omega⟩))
    · exact minus_D_on_odd N m (s.val+1) hN hm j hj
        (wU_mem_oddFlagCone θ (s.val+1) N k hk'.1 (by omega) hgmem)

end HGM.Dwork
