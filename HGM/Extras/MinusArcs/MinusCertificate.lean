import HGM.Extras.MinusArcs.MinusReturns
import HGM.Extras.MinusArcs.FlagReturns

/-! # Completion of the universal minus-floor certificate -/

noncomputable section
namespace HGM.Dwork
open Real Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 1500000

variable {m : ℕ}

theorem minus_facet_ee_f_same (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (s t : Fin m) (hst : s.val < t.val) (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    w (minusAngle N t.val)*icoeff (minusb N (t.val+1)) ((k : ℤ)-2) ≤
      facet (fun i : Fin m => minusAngle N i.val) s
        (eeMap (fun i : Fin m => minusAngle N i.val)
          (prefixEpsilon (fun i : Fin m => minusAngle N i.val) (t.val+1)) k k
          (flagF (fun i : Fin m => minusAngle N i.val) t)) := by
  let θ := fun i : Fin m => minusAngle N i.val
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  rw [facet_ee_flagF θ (minusNodes_injective N m (by omega)) hθ s t hst.le k k,
    prefixSet_minusAngle N m (t.val+1) (by omega),prefixSet_minusAngle N m s.val (by omega)]
  exact mul_le_mul_of_nonneg_left
    (minus_facet_bound_same (by omega : 2*(t.val+1) ≤ N) (by omega : s.val+2 ≤ t.val+1)
      (k := (k : ℤ)) (by omega) (by omega)) (w_pos (hθ t)).le

theorem minus_facet_ee_f_prev (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (s t : Fin m) (hst : s.val < t.val) (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    w (minusAngle N t.val)*icoeff (minusb N (t.val+1)) ((k : ℤ)-1) ≤
      facet (fun i : Fin m => minusAngle N i.val) s
        (eeMap (fun i : Fin m => minusAngle N i.val)
          (prefixEpsilon (fun i : Fin m => minusAngle N i.val) (t.val+1)) k (k-1)
          (flagF (fun i : Fin m => minusAngle N i.val) t)) := by
  let θ := fun i : Fin m => minusAngle N i.val
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  rw [facet_ee_flagF θ (minusNodes_injective N m (by omega)) hθ s t hst.le k (k-1),
    prefixSet_minusAngle N m (t.val+1) (by omega),prefixSet_minusAngle N m s.val (by omega),
    show ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 by omega]
  exact mul_le_mul_of_nonneg_left
    (minus_facet_bound_prev (by omega : 2*(t.val+1) ≤ N) (by omega : s.val+2 ≤ t.val+1)
      (k := (k : ℤ)) (by omega) (by omega)) (w_pos (hθ t)).le

/-- The new `f` return, including its singleton first-node case. -/
theorem minus_ee_flagF_local (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (t : Fin m) (k i : ℕ) (hk : 1 ≤ k) (hkN : k < N) (hi : i = k-1 ∨ i = k) :
    eeMap (fun j : Fin m => minusAngle N j.val)
      (prefixEpsilon (fun j : Fin m => minusAngle N j.val) (t.val+1)) k i
      (flagF (fun j : Fin m => minusAngle N j.val) t) ∈
      evenFlagCone (fun j : Fin m => minusAngle N j.val) (t.val+1) := by
  let θ := fun j : Fin m => minusAngle N j.val
  let v := eeMap θ (prefixEpsilon θ (t.val+1)) k i (flagF θ t)
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ j, 0 < θ j ∧ θ j < π := fun j => minusAngle_bounds (by omega) hm j.isLt
  have hv : PrefixSupported (t.val+1) v :=
    rankOneMap_prefix_supported θ hinj _ _ _ (flagF_supported θ hinj t)
  have hlast : facet θ t v =
      w (θ t)*average (minusArc N (t.val+1)) (U (k : ℤ))-D (i : ℤ) (θ t) := by
    rw [facet_ee_flagF_last θ hinj hθ t k i,prefixSet_minusAngle N m (t.val+1) (by omega)]
  have hold (s : Fin m) (hs : s.val < t.val) : 0 ≤ facet θ s v := by
    have hr : 2 ≤ t.val+1 := by omega
    have hNr : 2*(t.val+1) ≤ N := by omega
    rcases hi with hi | hi
    · subst i
      exact (mul_nonneg (w_pos (hθ t)).le (minusb_nonneg hr hNr _)).trans
        (minus_facet_ee_f_prev N m hN hm s t hs k hk hkN)
    · subst i
      exact (mul_nonneg (w_pos (hθ t)).le (minusb_nonneg hr hNr _)).trans
        (minus_facet_ee_f_same N m hN hm s t hs k hk hkN)
  by_cases ht0 : t.val = 0
  · apply flagSpineCone_le
    apply (mem_flagSpineCone_iff θ hinj hθ _ hv).mpr
    intro s hs
    have he : s = t := Fin.ext (by omega)
    subst s
    rw [hlast,ht0]
    have hα : θ t = π/(N : ℝ) := by simp [θ,minusAngle,ht0]
    simp only [Nat.zero_add]
    rw [hα]
    have havg : average (minusArc N 1) (U (k : ℤ)) = U (k : ℤ) (π/(N : ℝ)) := by
      simp [average,epsilon,minusArc,minusAngle]
    rw [havg]
    exact firstMinus_ee_nonneg hN hk hkN hi
  by_cases hearly : θ t ≤ 2*π/3
  · apply flagSpineCone_le
    apply (mem_flagSpineCone_iff θ hinj hθ _ hv).mpr
    intro s hs
    by_cases heq : s = t
    · subst s
      rw [hlast]
      exact minus_last_facet_nonneg_early N m hN hm t (by omega) hearly k i hk hkN hi
    · exact hold s (by have hh : s.val ≠ t.val := fun h => heq (Fin.ext h); omega)
  · have hlate : 2*π/3 < θ t := lt_of_not_ge hearly
    have hw := late_angle_w (hθ t) hlate
    apply compensation θ hinj hθ t hw.1 hw.2 hv
    intro s hs
    have hr : 2 ≤ t.val+1 := by omega
    have hNr : 2*(t.val+1) ≤ N := by omega
    have havg := minus_average_U_eq_minusb (by omega : 0 < N) hr hNr hkN
    have htab := late_minus_facet_tables hr hNr (hθ t) (minusNodes_root N m (by omega) t)
      hlate (k : ℤ) (by omega) (by omega)
    rcases hi with hi | hi
    · subst i
      apply f_compensation_from_bounds (d := D ((k-1 : ℕ) : ℤ) (θ t)) hw.1 hw.2
        (minusb_nonneg hr hNr ((k : ℤ)-1)) (minusb_nonneg hr hNr ((k : ℤ)-2))
        (minus_facet_ee_f_prev N m hN hm s t hs k hk hkN) _ _
      · rw [hlast,havg]
      · simpa only [show ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 by omega] using htab.2
    · subst i
      apply f_compensation_from_bounds (d := D (k : ℤ) (θ t)) hw.1 hw.2
        (minusb_nonneg hr hNr ((k : ℤ)-2)) (minusb_nonneg hr hNr ((k : ℤ)-1))
        (minus_facet_ee_f_same N m hN hm s t hs k hk hkN) _ htab.1
      rw [hlast,havg]
      ring

theorem minus_facet_ee_g_same (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (s t : Fin m) (hst : s.val < t.val) (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    w (minusAngle N t.val)*(icoeff (minusb N (t.val+1)) ((k : ℤ)-3)+
      icoeff (minusb N (t.val+1)) ((k : ℤ)-2)+icoeff (minusb N (t.val+1)) ((k : ℤ)-1)) ≤
      facet (fun i : Fin m => minusAngle N i.val) s
        (eeMap (fun i : Fin m => minusAngle N i.val)
          (prefixEpsilon (fun i : Fin m => minusAngle N i.val) (t.val+1)) k k
          (flagG (fun i : Fin m => minusAngle N i.val) t)) := by
  let θ := fun i : Fin m => minusAngle N i.val
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  rw [facet_ee_flagG θ (minusNodes_injective N m (by omega)) hθ s t hst.le k k,
    prefixSet_minusAngle N m (t.val+1) (by omega),prefixSet_minusAngle N m s.val (by omega)]
  exact mul_le_mul_of_nonneg_left
    (minus_g_facet_bound_same (by omega : 2*(t.val+1) ≤ N) (by omega : s.val+2 ≤ t.val+1)
      (k : ℤ) (by omega) (by omega)) (w_pos (hθ t)).le

theorem minus_facet_ee_g_prev (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (s t : Fin m) (hst : s.val < t.val) (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    w (minusAngle N t.val)*(icoeff (minusb N (t.val+1)) ((k : ℤ)-2)+
      icoeff (minusb N (t.val+1)) ((k : ℤ)-1)+icoeff (minusb N (t.val+1)) (k : ℤ)) ≤
      facet (fun i : Fin m => minusAngle N i.val) s
        (eeMap (fun i : Fin m => minusAngle N i.val)
          (prefixEpsilon (fun i : Fin m => minusAngle N i.val) (t.val+1)) k (k-1)
          (flagG (fun i : Fin m => minusAngle N i.val) t)) := by
  let θ := fun i : Fin m => minusAngle N i.val
  have hθ : ∀ i, 0 < θ i ∧ θ i < π := fun i => minusAngle_bounds (by omega) hm i.isLt
  rw [facet_ee_flagG θ (minusNodes_injective N m (by omega)) hθ s t hst.le k (k-1),
    prefixSet_minusAngle N m (t.val+1) (by omega),prefixSet_minusAngle N m s.val (by omega),
    show ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 by omega]
  exact mul_le_mul_of_nonneg_left
    (minus_g_facet_bound_prev (by omega : 2*(t.val+1) ≤ N) (by omega : s.val+2 ≤ t.val+1)
      (k : ℤ) (by omega) (by omega)) (w_pos (hθ t)).le

theorem w_lt_one_angle_late {θ : ℝ} (hθ : 0 < θ ∧ θ < π) (hw : w θ < 1) :
    2*π/3 < θ := by
  by_contra hh
  have hc := cos_le_cos_of_nonneg_of_le_pi hθ.1.le
    (show 2*π/3 ≤ π by linarith [pi_pos]) (le_of_not_gt hh)
  have he : cos (2*π/3) = -(1/2 : ℝ) := by
    rw [show 2*π/3 = 2*(π/3) by ring,cos_two_mul,cos_pi_div_three]
    norm_num
  rw [he] at hc
  dsimp [w] at hw
  linarith

/-- The new compensating generator return. -/
theorem minus_ee_flagG_local (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (t : Fin m) (htw : w (minusAngle N t.val) < 1) (k i : ℕ)
    (hk : 1 ≤ k) (hkN : k < N) (hi : i = k-1 ∨ i = k) :
    eeMap (fun j : Fin m => minusAngle N j.val)
      (prefixEpsilon (fun j : Fin m => minusAngle N j.val) (t.val+1)) k i
      (flagG (fun j : Fin m => minusAngle N j.val) t) ∈
      evenFlagCone (fun j : Fin m => minusAngle N j.val) (t.val+1) := by
  let θ := fun j : Fin m => minusAngle N j.val
  let v := eeMap θ (prefixEpsilon θ (t.val+1)) k i (flagG θ t)
  have hinj := minusNodes_injective N m (by omega)
  have hθ : ∀ j, 0 < θ j ∧ θ j < π := fun j => minusAngle_bounds (by omega) hm j.isLt
  have hlate := w_lt_one_angle_late (hθ t) htw
  have hw := late_angle_w (hθ t) hlate
  have ht : 1 ≤ t.val := by
    by_contra ht
    have ht0 : t.val = 0 := by omega
    have hh := firstMinus_w_gt_one hN
    have he : θ t = π/(N : ℝ) := by simp [θ,minusAngle,ht0]
    change w (θ t) < 1 at htw
    rw [he] at htw
    linarith
  have hr : 2 ≤ t.val+1 := by omega
  have hNr : 2*(t.val+1) ≤ N := by omega
  have hv : PrefixSupported (t.val+1) v :=
    rankOneMap_prefix_supported θ hinj _ _ _ (flagG_supported θ hinj t)
  have hlast : facet θ t v =
      w (θ t)*average (minusArc N (t.val+1)) (fun a => (w a-1)*U (k : ℤ) a)+
        (1-w (θ t))*D (i : ℤ) (θ t) := by
    rw [facet_ee_flagG_last θ hinj hθ t k i,prefixSet_minusAngle N m (t.val+1) (by omega)]
  have hR : -(1-w (θ t))*|D (i : ℤ) (θ t)| ≤ facet θ t v := by
    have havg := minus_folded_average_nonneg (by omega : 0 < N) (by omega : 1 ≤ t.val+1) hNr
      (w_sub_one_product_expansion (by omega : 1 < (N : ℤ)) (n := (k : ℤ)) ⟨by omega,by omega⟩)
    have hmul := mul_nonneg hw.1.le havg
    have habs := mul_le_mul_of_nonneg_left (neg_abs_le (D (i : ℤ) (θ t)))
      (show 0 ≤ 1-w (θ t) by linarith)
    rw [hlast]
    nlinarith
  have htab := late_minus_g_facet_tables hr hNr (hθ t) (minusNodes_root N m (by omega) t)
    hlate (k : ℤ) (by omega) (by omega)
  apply compensation θ hinj hθ t hw.1 hw.2 hv
  intro s hs
  rcases hi with hi | hi
  · subst i
    apply g_compensation_from_bounds hw.1 hw.2
      (minus_facet_ee_g_prev N m hN hm s t hs k hk hkN) hR
    simpa only [show ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 by omega] using htab.2
  · subst i
    exact g_compensation_from_bounds hw.1 hw.2
      (minus_facet_ee_g_same N m hN hm s t hs k hk hkN) hR htab.1

/-- Condition (vii), first on the literal finite generators, then on their
whole conic span. The change of prefix seed adds a positive flag tail. -/
theorem minus_ee_return (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N) (hrm : r ≤ m)
    (k i : ℕ) (hk : 1 ≤ k) (hkN : k < N) (hi : i = k-1 ∨ i = k) {v : Vec m}
    (hv : v ∈ evenFlagCone (fun j : Fin m => minusAngle N j.val) r) :
    eeMap (fun j : Fin m => minusAngle N j.val)
      (prefixEpsilon (fun j : Fin m => minusAngle N j.val) r) k i v ∈
      evenFlagCone (fun j : Fin m => minusAngle N j.val) r := by
  classical
  let θ := fun j : Fin m => minusAngle N j.val
  apply linear_mem_span (evenGenerators θ r) (evenFlagCone θ r)
    (eeMap θ (prefixEpsilon θ r) k i) _ hv
  intro v hv
  change v ∈ evenGenerators θ r at hv
  unfold evenGenerators at hv
  rcases Finset.mem_union.mp hv with hf | hg
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
    have htr := (Finset.mem_filter.mp ht).2
    have hfmem : flagF θ t ∈ evenFlagCone θ (t.val+1) := by
      apply flagSpineCone_le
      exact PointedCone.subset_span ⟨t,by omega,rfl⟩
    exact rankOneMap_lift_prefix θ r (t.val+1) (by omega) hrm _ _
      (minus_ee_flagF_local N m hN hm t k i hk hkN hi)
      (minus_wU_on_even N m (t.val+1) hN hm k hk hkN hfmem)
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
    have htr := (Finset.mem_filter.mp ht).2.1
    have htw := (Finset.mem_filter.mp ht).2.2
    have hgmem : flagG θ t ∈ evenFlagCone θ (t.val+1) := by
      change flagG θ t ∈ PointedCone.span ℝ (evenGenerators θ (t.val+1) : Set (Vec m))
      apply PointedCone.subset_span
      change flagG θ t ∈ evenGenerators θ (t.val+1)
      unfold evenGenerators
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by omega,htw⟩⟩,rfl⟩)
    exact rankOneMap_lift_prefix θ r (t.val+1) (by omega) hrm _ _
      (minus_ee_flagG_local N m hN hm t htw k i hk hkN hi)
      (minus_wU_on_even N m (t.val+1) hN hm k hk hkN hgmem)

/-- All seven inequalities of `thm:flag-minus`, proved for the explicit
finite flag generators at every initial minus arc. -/
def minus_flag_decoupled (N m r : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N) (hrm : r ≤ m) :
    DecoupledData (fun i : Fin m => minusAngle N i.val)
      (prefixEpsilon (fun i : Fin m => minusAngle N i.val) r) N
      (oddFlagCone (fun i : Fin m => minusAngle N i.val) r N)
      (evenFlagCone (fun i : Fin m => minusAngle N i.val) r) where
  U_sign k hk hkN v hv := minus_U_sign N m r hN hm k hk hkN hv
  total_sign v hv := minus_total_sign N m r hN hm hv
  D_sign k hkN v hv := minus_D_sign N m r hN hm k hkN hv
  seed := prefixEpsilon_mem_evenFlagCone _ r hrm
  D_diagonal j hj v hv := D_diagonal_mem_oddFlagCone _
    (fun i => minusAngle_bounds (by omega) hm i.isLt) N r j
    (minusNodes_root N m (by omega)) hj hv
  wU_diagonal k hk hkN v hv := wU_mem_oddFlagCone _ r N k hk hkN hv
  ue_return j hj a ha v hv := minus_ue_return N m r hN hm hrm j a hj ha hv
  ee_return k hk hkN i hi v hv := minus_ee_return N m r hN hm hrm k i hk hkN hi hv

end HGM.Dwork
