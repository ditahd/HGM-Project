import HGM.Extras.MinusArcs.MinusFlag

/-! # The even return of the minus-floor flag

This completes condition (vii) using the exact old-facet coefficient bound,
the two-angle estimate, and the explicit late-angle endpoint tables.
-/

noncomputable section
namespace HGM.Dwork

open Real Set Polynomial
open scoped BigOperators
set_option maxHeartbeats 1500000

variable {m : ℕ}

theorem late_angle_D_abs {θ : ℝ} (hθ : 0 < θ ∧ θ < π)
    (hlate : 2*π/3 ≤ θ) (n : ℤ) : |D n θ| ≤ 2 := by
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ π/3 by linarith [pi_pos])
    (show θ/2 ≤ π/2 by linarith [hθ.2]) (show π/3 ≤ θ/2 by linarith)
  have hsin : (1/2 : ℝ) ≤ sin (θ/2) := by
    linarith [sin_pi_div_three_gt_four_fifths]
  exact (D_abs_le_inverse_sin hθ n).trans
    ((div_le_iff₀ (sin_half_pos_of_angle hθ)).mpr (by linarith))

theorem late_angle_w {θ : ℝ} (hθ : 0 < θ ∧ θ < π)
    (hlate : 2*π/3 < θ) : 0 < w θ ∧ w θ < 1 := by
  refine ⟨w_pos hθ,?_⟩
  have hcos := cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ 2*π/3 by positivity) hθ.2.le hlate
  have he : cos (2*π/3) = -(1/2 : ℝ) := by
    rw [show 2*π/3 = 2*(π/3) by ring,cos_two_mul,cos_pi_div_three]
    norm_num
  rw [he] at hcos
  dsimp [w]
  linarith

/-- Actual endpoint values and the uniform Dirichlet bound discharge the
entire late-angle table, including `N=4`. -/
theorem late_minus_facet_tables {N r : ℕ} (hr : 2 ≤ r) (hNr : 2*r ≤ N)
    {θ : ℝ} (hθ : 0 < θ ∧ θ < π) (hroot : MinusRoot (N : ℤ) θ)
    (hlate : 2*π/3 < θ) (k : ℤ) (hk : 1 ≤ k) (hkN : k < (N : ℤ)) :
    D k θ ≤ icoeff (minusb N r) (k-2) + w θ*icoeff (minusb N r) (k-1) ∧
      D (k-1) θ ≤ icoeff (minusb N r) (k-1) + w θ*icoeff (minusb N r) (k-2) := by
  have hw := late_angle_w hθ hlate
  have hDlast : D ((N : ℤ)-1) θ = 1 := by
    simpa only [sub_zero,D_zero hθ] using D_reflect_of_minus_frequency (N : ℤ) 0 hroot.1 hroot.2
  have hDpen : D ((N : ℤ)-2) θ = w θ-1 := by
    have hh := D_reflect_of_minus_frequency (N : ℤ) 1 hroot.1 hroot.2
    rw [show (N : ℤ)-1-1 = (N : ℤ)-2 by omega,D_one hθ] at hh
    exact hh
  have hD2 : D 2 θ ≤ 1 := by rw [D_two hθ]; nlinarith
  have hDante : D ((N : ℤ)-3) θ ≤ 1 := by
    have hh := D_reflect_of_minus_frequency (N : ℤ) 2 hroot.1 hroot.2
    rw [show (N : ℤ)-1-2 = (N : ℤ)-3 by omega] at hh
    rw [hh]
    exact hD2
  exact late_newF_bounds (N : ℤ) (by omega) (icoeff (minusb N r)) (fun n => D n θ) (w θ)
    hw.1.le hw.2.le (minusb_nonneg hr hNr) (minusb_zero hr hNr) (minusb_top hr hNr)
    (minusb_interior hr hNr) (fun n => (le_abs_self _).trans (late_angle_D_abs hθ hlate.le n))
    (D_zero hθ) (D_one hθ) hD2 hDlast hDpen hDante k hk hkN

theorem late_minus_g_facet_tables {N r : ℕ} (hr : 2 ≤ r) (hNr : 2*r ≤ N)
    {θ : ℝ} (hθ : 0 < θ ∧ θ < π) (hroot : MinusRoot (N : ℤ) θ)
    (hlate : 2*π/3 < θ) (k : ℤ) (hk : 1 ≤ k) (hkN : k < (N : ℤ)) :
    |D k θ| ≤ icoeff (minusb N r) (k-3) + icoeff (minusb N r) (k-2) + icoeff (minusb N r) (k-1) ∧
      |D (k-1) θ| ≤ icoeff (minusb N r) (k-2) + icoeff (minusb N r) (k-1) + icoeff (minusb N r) k := by
  have hw := late_angle_w hθ hlate
  have hDpen : D ((N : ℤ)-2) θ = w θ-1 := by
    have hh := D_reflect_of_minus_frequency (N : ℤ) 1 hroot.1 hroot.2
    rw [show (N : ℤ)-1-1 = (N : ℤ)-2 by omega,D_one hθ] at hh
    exact hh
  exact late_newG_bounds (N : ℤ) (by omega) (icoeff (minusb N r)) (fun n => D n θ) (w θ)
    hw.1.le hw.2.le (minusb_nonneg hr hNr) (minusb_zero hr hNr) (minusb_top hr hNr)
    (minusb_interior hr hNr) (late_angle_D_abs hθ hlate.le) (D_one hθ) hDpen k hk hkN

/-- The elementary two-node partial fraction used to compare the last
facet with the two-angle estimate. -/
theorem average_pair_sub_right {α β : ℝ} (hαβ : α ≠ β) (hw : w α ≠ w β) (H : ℝ → ℝ) :
    average {α,β} H - H β = w α*(H α-H β)/(w α-w β) := by
  classical
  have he : ({α,β} : Finset ℝ).erase β = {α} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simp [average,epsilon,hαβ,hαβ.symm,he]
  field_simp [sub_ne_zero.mpr hw,sub_ne_zero.mpr hw.symm]
  ring

/-- The last new `f` facet on the first two thirds of the circle. Subset
domination reduces the actual prefix average to its first and last nodes,
where the checked two-angle estimate applies. -/
theorem minus_last_facet_nonneg_early (N m : ℕ) (hN : 3 ≤ N) (hm : 2*m ≤ N)
    (t : Fin m) (ht : 1 ≤ t.val) (hβ : minusAngle N t.val ≤ 2*π/3)
    (k i : ℕ) (hk : 1 ≤ k) (hkN : k < N) (hi : i = k-1 ∨ i = k) :
    0 ≤ w (minusAngle N t.val)*average (minusArc N (t.val+1)) (U (k : ℤ)) -
      D (i : ℤ) (minusAngle N t.val) := by
  let α := π/(N : ℝ)
  let β := minusAngle N t.val
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hα := firstMinus_angle hN
  have hβangle : 0 < β ∧ β < π := minusAngle_bounds (by omega) hm t.isLt
  have hαβ : α < β := by
    have hh := minusAngle_strictMono N (by omega) (show 0 < t.val by omega)
    simpa [α,β,minusAngle] using hh
  have hN5 : 5 ≤ N := by
    by_contra hn
    have hn4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have htr : (1 : ℝ) ≤ t.val := by exact_mod_cast ht
    have harg := (div_le_iff₀ hNp).mp hβ
    nlinarith [pi_pos]
  have hgap : 0 < cos α-cos β :=
    sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi hα.1.le hβangle.2.le hαβ)
  have hww : w α-w β = 2*(cos α-cos β) := by dsimp [w]; ring
  have hw : w α ≠ w β := by intro hh; rw [hh,sub_self] at hww; linarith
  have hαmem : α ∈ minusArc N (t.val+1) := by
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp [α,minusAngle]
  have hβmem : β ∈ minusArc N (t.val+1) :=
    Finset.mem_image.mpr ⟨t.val,Finset.mem_range.mpr (by omega),rfl⟩
  have hAS : ({α,β} : Finset ℝ) ⊆ minusArc N (t.val+1) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hαmem
    · rw [Finset.mem_singleton] at ha
      simpa only [ha] using hβmem
  have hdom := minus_average_U_domination (by omega : 0 < N) (by omega : 1 ≤ t.val+1)
    (by omega : 2*(t.val+1) ≤ N) hkN {α,β} (by simp) hAS
  obtain ⟨i',hi',hpair⟩ : ∃ i' : ℕ, (i' = k ∨ i'+1 = k) ∧
      D (i : ℤ) β + D (i' : ℤ) β = w β*U (k : ℤ) β := by
    have hkm : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := by omega
    have hp := D_add_D_prev (k : ℤ) hβangle
    rcases hi with hi | hi
    · refine ⟨k,Or.inl rfl,?_⟩
      rw [hi,hkm]
      simpa only [add_comm] using hp
    · refine ⟨k-1,Or.inr (by omega),?_⟩
      rw [hi,hkm]
      exact hp
  have hjβ : (((2*t.val+1 : ℕ) : ℝ)*π/(N : ℝ)) = β := by
    simp [β,minusAngle,Nat.cast_add,Nat.cast_mul]
  have htwo := two_angle hN5 (by omega : 3 ≤ 2*t.val+1)
    (show Odd (2*t.val+1) from ⟨t.val,rfl⟩) hk hkN hi'
    (by simpa only [hjβ] using hβ)
  rw [hjβ] at htwo
  have heq : w β*(average {α,β} (U (k : ℤ))-U (k : ℤ) β)+D (i' : ℤ) β =
      4*(1+cos α)*(1+cos β)*
        ((U (k : ℤ) α-U (k : ℤ) β)/(2*(cos α-cos β)))+D (i' : ℤ) β := by
    rw [average_pair_sub_right hαβ.ne hw,hww]
    dsimp [w]
    ring
  have htwo' : 0 ≤ w β*(average {α,β} (U (k : ℤ))-U (k : ℤ) β)+D (i' : ℤ) β := by
    rw [heq]
    exact htwo
  have hmul := mul_le_mul_of_nonneg_left hdom (w_pos hβangle).le
  change 0 ≤ w β*average (minusArc N (t.val+1)) (U (k : ℤ))-D (i : ℤ) β
  nlinarith

theorem ee_g_difference_three (T A : Finset ℝ) (k i : ℤ) :
    average T (fun θ => (w θ-1)*U k θ) -
      average A (fun θ => (w θ-1)*D i θ/w θ) =
    (average T (U (k-1))-average A (fun θ => D (i-1) θ/w θ)) +
    (average T (U k)-average A (fun θ => D i θ/w θ)) +
    (average T (U (k+1))-average A (fun θ => D (i+1) θ/w θ)) := by
  have hU : average T (fun θ => (w θ-1)*U k θ) =
      average T (U (k-1))+average T (U k)+average T (U (k+1)) := by
    have he : (fun θ => (w θ-1)*U k θ) =
        (fun θ => U (k-1) θ+U k θ+U (k+1) θ) := funext (U_three_term k)
    rw [he,average_add,average_add]
  have hD : average A (fun θ => (w θ-1)*D i θ/w θ) =
      average A (fun θ => D (i-1) θ/w θ)+average A (fun θ => D i θ/w θ)+
        average A (fun θ => D (i+1) θ/w θ) := by
    have he : (fun θ => (w θ-1)*D i θ/w θ) =
        (fun θ => D (i-1) θ/w θ+D i θ/w θ+D (i+1) θ/w θ) := by
      funext θ
      rw [D_three_term]
      ring
    rw [he,average_add,average_add]
  rw [hU,hD]
  ring

/-- The three consecutive coefficients in the old facets of a new `g`
return. The two neighboring endpoint identities are included in the
coefficient theorem, so this also covers `k=1` and `k=N-1`. -/
theorem minus_g_facet_bound_same {N r t : ℕ} (hNr : 2*r ≤ N) (ht : t+2 ≤ r)
    (k : ℤ) (hk : 1 ≤ k) (hkN : k < (N : ℤ)) :
    icoeff (minusb N r) (k-3)+icoeff (minusb N r) (k-2)+icoeff (minusb N r) (k-1) ≤
      average (minusArc N r) (fun θ => (w θ-1)*U k θ) -
        average (minusArc N r \ minusArc N t) (fun θ => (w θ-1)*D k θ/w θ) := by
  rw [ee_g_difference_three]
  have h1 := minus_facet_bound_same hNr ht (k := k-1) (by omega) (by omega)
  have h2 := minus_facet_bound_same hNr ht (k := k) (by omega) (by omega)
  have h3 := minus_facet_bound_same hNr ht (k := k+1) (by omega) (by omega)
  have he1 : k-1-2 = k-3 := by omega
  have he3 : k+1-2 = k-1 := by omega
  rw [he1] at h1
  rw [he3] at h3
  linarith

theorem minus_g_facet_bound_prev {N r t : ℕ} (hNr : 2*r ≤ N) (ht : t+2 ≤ r)
    (k : ℤ) (hk : 1 ≤ k) (hkN : k < (N : ℤ)) :
    icoeff (minusb N r) (k-2)+icoeff (minusb N r) (k-1)+icoeff (minusb N r) k ≤
      average (minusArc N r) (fun θ => (w θ-1)*U k θ) -
        average (minusArc N r \ minusArc N t) (fun θ => (w θ-1)*D (k-1) θ/w θ) := by
  rw [ee_g_difference_three]
  have h1 := minus_facet_bound_prev hNr ht (k := k-1) (by omega) (by omega)
  have h2 := minus_facet_bound_prev hNr ht (k := k) (by omega) (by omega)
  have h3 := minus_facet_bound_prev hNr ht (k := k+1) (by omega) (by omega)
  have he1 : k-1-1 = k-2 := by omega
  have he3 : k+1-1 = k := by omega
  rw [he1] at h1
  rw [he3] at h3
  simp only [he1,show k-1+1 = k by omega]
  linarith

/-- The exact rational compensation algebra for an `f` return. -/
theorem f_compensation_from_bounds {w L R A B d : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hL : w*A ≤ L) (hR : R = w*(A+B)-d) (hd : d ≤ A+w*B) :
    0 ≤ (1-w)*L+w*min R 0 := by
  have hL0 : 0 ≤ L := (mul_nonneg hw0.le hA).trans hL
  by_cases hR0 : 0 ≤ R
  · rw [min_eq_right hR0]
    exact add_nonneg (mul_nonneg (by linarith) hL0) (by simp)
  · rw [min_eq_left (by linarith : R ≤ 0)]
    have hmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1-w by linarith)
    have hpos := mul_nonneg hw0.le (sub_nonneg.mpr hd)
    nlinarith [hR]

/-- The corresponding compensation algebra for a `g` return. -/
theorem g_compensation_from_bounds {w L R S d : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hL : w*S ≤ L)
    (hR : -(1-w)*|d| ≤ R) (hS : |d| ≤ S) :
    0 ≤ (1-w)*L+w*min R 0 := by
  have hS0 : 0 ≤ S := (abs_nonneg d).trans hS
  have hL0 : 0 ≤ L := (mul_nonneg hw0.le hS0).trans hL
  by_cases hR0 : 0 ≤ R
  · rw [min_eq_right hR0]
    exact add_nonneg (mul_nonneg (by linarith) hL0) (by simp)
  · rw [min_eq_left (by linarith : R ≤ 0)]
    have hmul := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1-w by linarith)
    have hmulR := mul_le_mul_of_nonneg_left hR hw0.le
    have hpos := mul_nonneg (mul_nonneg hw0.le (show 0 ≤ 1-w by linarith))
      (sub_nonneg.mpr hS)
    nlinarith

end HGM.Dwork
