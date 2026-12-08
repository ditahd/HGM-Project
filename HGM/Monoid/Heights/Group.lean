import HGM.Core.FreeGroups.FunctionGroup
import HGM.Monoid.Heights.Cost

/-! # Heights and cost of the actual function group

The height function is the cumulative sum of the finitely supported interior
angle exponents in `def:height` of Part I.
-/

noncomputable section

namespace HGM.FunctionGroup
namespace Data

private theorem finite_range_sum_steps (s : Finset Angle) (e : Angle → ℤ) :
    (Set.range fun x : ℝ => ∑ θ ∈ s, if (θ : ℝ) ≤ x then e θ else 0).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert θ s hθ ih =>
    have hs : (Set.range fun x : ℝ => if (θ : ℝ) ≤ x then e θ else 0).Finite :=
      Set.finite_range_ite Set.finite_range_const Set.finite_range_const
    simp only [Finset.sum_insert hθ]
    apply (Set.Finite.image2 (· + ·) hs ih).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

/-- The actual cumulative angle-exponent function, with its finite range. -/
def height (a : Data) : HGM.HeightCost.Profile ℝ where
  value x := a.angles.sum (fun θ z => if (θ : ℝ) ≤ x then z else 0)
  finite_range := finite_range_sum_steps a.angles.support a.angles

@[simp] theorem height_apply (a : Data) (x : ℝ) :
    a.height x = a.angles.sum (fun θ z => if (θ : ℝ) ≤ x then z else 0) := rfl

private theorem profile_ext {H K : HGM.HeightCost.Profile ℝ}
    (h : ∀ x, H x = K x) : H = K := by
  cases H
  cases K
  congr
  exact funext h

/-- The height of a product is the sum of the heights (`lem:psi(a)`). -/
theorem height_mul_apply (a b : Data) (x : ℝ) :
    (a * b).height x = a.height x + b.height x := by
  change (a.angles + b.angles).sum (fun θ z => if (θ : ℝ) ≤ x then z else 0) = _
  rw [Finsupp.sum_add_index']
  · rfl
  · intro θ
    simp
  · intro θ m n
    split_ifs <;> simp

/-- Profile form of height additivity. -/
theorem height_mul (a b : Data) : (a * b).height = a.height.add b.height := by
  apply profile_ext
  exact height_mul_apply a b

@[simp] theorem height_one : (1 : Data).height = HGM.HeightCost.Profile.const 0 := by
  apply profile_ext
  intro x
  change Data.one.height x = 0
  simp [height, Data.one]

/-- Both extrema of the product height satisfy the subadditivity assertions
in `lem:psi(a)`. -/
theorem height_upper_mul_le (a b : Data) :
    (a * b).height.upper ≤ a.height.upper + b.height.upper := by
  rw [height_mul]
  exact HGM.HeightCost.Profile.upper_add_le _ _

theorem height_neg_lower_mul_le (a b : Data) :
    -(a * b).height.lower ≤ -a.height.lower + -b.height.lower := by
  rw [height_mul]
  exact HGM.HeightCost.Profile.neg_lower_add_le _ _

/-- The cost of an actual balanced model-group element. -/
def psi (a : Data) : ℤ := a.height.psi a.kappa1

/-- Cost subadditivity on the actual model group (`lem:psi(a)`). -/
theorem psi_mul_le (a b : Data) : (a * b).psi ≤ a.psi + b.psi := by
  change (a * b).height.psi (a.kappa1 + b.kappa1) ≤ _
  rw [height_mul]
  exact HGM.HeightCost.Profile.psi_add_le _ _ _ _

/-- The group height vanishes at the left endpoint. -/
@[simp] theorem height_zero (a : Data) : a.height 0 = 0 := by
  classical
  change a.angles.sum (fun θ z => if (θ : ℝ) ≤ 0 then z else 0) = 0
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro θ _
  exact if_neg (not_le.mpr θ.property.1)

/-- The final height is the total angle exponent. -/
@[simp] theorem height_pi (a : Data) :
    a.height Real.pi = a.angles.sum (fun _ z => z) := by
  change a.angles.sum (fun θ z => if (θ : ℝ) ≤ Real.pi then z else 0) = _
  apply Finsupp.sum_congr
  intro θ _
  exact if_pos θ.property.2.le

/-- The manuscript's endpoint balance expressed through the actual height. -/
theorem balance_height (a : Data) : a.kappa2 - a.kappa1 = 2 * a.height Real.pi := by
  rw [height_pi]
  have := a.balance
  omega

/-- The integer lift with arbitrary exponent, including negative powers. -/
def lift (k : ℤ) : Data where
  kappa1 := k
  kappa2 := k
  angles := 0
  balance := by simp

@[simp] theorem height_lift (k : ℤ) : (lift k).height = HGM.HeightCost.Profile.const 0 := by
  apply profile_ext
  intro x
  simp [height, lift]

/-- Every integer lift has cost minus its exponent (`lem:psi(a)`). -/
@[simp] theorem psi_lift (k : ℤ) : (lift k).psi = -k := by
  unfold psi
  rw [height_lift]
  exact HGM.HeightCost.Profile.psi_zero k

private theorem lift_nat_eq (n : ℕ) : lift n = L ^ n := by
  induction n with
  | zero =>
    change lift (0 : ℤ) = Data.one
    apply Data.ext <;> rfl
  | succ n ih =>
    rw [pow_succ, ← ih]
    change lift ((n + 1 : ℕ) : ℤ) = Data.mul (lift n) L
    apply Data.ext <;> simp [lift, Data.mul, L]

/-- The explicit lift is exactly the integer power of the manuscript's `L`. -/
theorem lift_eq_L_zpow (k : ℤ) : lift k = L ^ k := by
  cases k with
  | ofNat n => exact lift_nat_eq n
  | negSucc n =>
    rw [zpow_negSucc, ← lift_nat_eq]
    change lift (Int.negSucc n) = Data.inv (lift ((n + 1 : ℕ) : ℤ))
    apply Data.ext <;> simp [lift, Data.inv] <;> omega

@[simp] theorem psi_L_zpow (k : ℤ) : (L ^ k).psi = -k := by
  rw [← lift_eq_L_zpow, psi_lift]

/-- The block threshold computed from the actual numerator core polynomial and height. -/
def threshold (a : Data) : ℤ :=
  a.p.natDegree + a.height.upper - 3 * a.height.lower

/-- The cost is threshold minus dimension, as stated in `def:height`. -/
theorem psi_eq_threshold_sub_dimension (a : Data) :
    a.psi = a.threshold - a.dimension := by
  unfold psi threshold dimension HGM.HeightCost.Profile.psi
  omega


private theorem finite_right_cut (s : Finset Angle) (x : ℝ) :
    ∃ y, x < y ∧ ∀ θ ∈ s, x < (θ : ℝ) → y ≤ (θ : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x + 1, by linarith, by simp⟩
  | @insert θ s hθ ih =>
    obtain ⟨y, hxy, hy⟩ := ih
    by_cases hxθ : x < (θ : ℝ)
    · refine ⟨min y (θ : ℝ), lt_min hxy hxθ, ?_⟩
      intro φ hφ hxφ
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hy φ hφ hxφ)
    · refine ⟨y, hxy, ?_⟩
      intro φ hφ hxφ
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact (hxθ hxφ).elim
      · exact hy φ hφ hxφ

private theorem finite_left_cut (s : Finset Angle) (x : ℝ) :
    ∃ y, y < x ∧ ∀ θ ∈ s, (θ : ℝ) < x → (θ : ℝ) ≤ y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x - 1, by linarith, by simp⟩
  | @insert θ s hθ ih =>
    obtain ⟨y, hyx, hy⟩ := ih
    by_cases hθx : (θ : ℝ) < x
    · refine ⟨max y (θ : ℝ), max_lt hyx hθx, ?_⟩
      intro φ hφ hφx
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact le_max_right _ _
      · exact (hy φ hφ hφx).trans (le_max_left _ _)
    · refine ⟨y, hyx, ?_⟩
      intro φ hφ hφx
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact (hθx hφx).elim
      · exact hy φ hφ hφx

/-- The left-limit height in the duality calculation of `lem:psi(a)`. -/
def heightLeft (a : Data) (x : ℝ) : ℤ :=
  a.angles.sum (fun θ z => if (θ : ℝ) < x then z else 0)

/-- Moving the cut just to its right realizes a closed-cut height as a
left-limit height, including at repeated roots. -/
theorem heightLeft_realize_right (a : Data) (x : ℝ) :
    ∃ y, a.heightLeft y = a.height x := by
  classical
  obtain ⟨y, hxy, hy⟩ := finite_right_cut a.angles.support x
  refine ⟨y, ?_⟩
  change a.angles.sum (fun θ z => if (θ : ℝ) < y then z else 0) =
    a.angles.sum (fun θ z => if (θ : ℝ) ≤ x then z else 0)
  apply Finsupp.sum_congr
  intro θ hθ
  have hiff : (θ : ℝ) < y ↔ (θ : ℝ) ≤ x := by
    constructor
    · intro hθy
      by_contra h
      have := hy θ hθ (lt_of_not_ge h)
      linarith
    · intro hθx
      exact hθx.trans_lt hxy
  simp only [hiff]

/-- Moving the cut just to its left realizes a left-limit height as a
closed-cut height. -/
theorem height_realize_left (a : Data) (x : ℝ) :
    ∃ y, a.height y = a.heightLeft x := by
  classical
  obtain ⟨y, hyx, hy⟩ := finite_left_cut a.angles.support x
  refine ⟨y, ?_⟩
  change a.angles.sum (fun θ z => if (θ : ℝ) ≤ y then z else 0) =
    a.angles.sum (fun θ z => if (θ : ℝ) < x then z else 0)
  apply Finsupp.sum_congr
  intro θ hθ
  have hiff : (θ : ℝ) ≤ y ↔ (θ : ℝ) < x :=
    ⟨fun hθy => hθy.trans_lt hyx, fun hθx => hy θ hθ hθx⟩
  simp only [hiff]

/-- Strict and non-strict cumulative sums take exactly the same height values. -/
theorem range_heightLeft (a : Data) :
    Set.range a.heightLeft = Set.range a.height.value := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact a.height_realize_left x
  · rintro ⟨x, rfl⟩
    exact a.heightLeft_realize_right x

/-- The actual dual height is the reflected left-limit profile translated by
the final height, as used in `lem:psi(a)`. -/
theorem height_dual_apply (a : Data) (x : ℝ) :
    a.dual.height x = a.heightLeft (Real.pi - x) - a.height Real.pi := by
  classical
  change (-(a.angles.mapDomain reflectAngle)).sum
    (fun θ z => if (θ : ℝ) ≤ x then z else 0) = _
  rw [Finsupp.sum_neg_index (fun θ => by simp)]
  rw [Finsupp.sum_mapDomain_index (fun θ => by simp)
    (fun θ m n => by split_ifs <;> simp [add_comm])]
  rw [height_pi]
  unfold heightLeft
  rw [← Finsupp.sum_sub]
  apply Finsupp.sum_congr
  intro θ _
  dsimp only [reflectAngle]
  by_cases hθ : (θ : ℝ) < Real.pi - x
  · have hn : ¬Real.pi - (θ : ℝ) ≤ x := by linarith
    simp [hθ, hn]
  · have hy : Real.pi - (θ : ℝ) ≤ x := by linarith
    simp [hθ, hy]

/-- The reflected dual profile has exactly the translated original height range. -/
theorem range_height_dual (a : Data) :
    Set.range a.dual.height.value =
      Set.range (a.height.translate (a.height Real.pi)).value := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := a.height_realize_left (Real.pi - x)
    refine ⟨y, ?_⟩
    change a.height y - a.height Real.pi = a.dual.height x
    rw [hy, height_dual_apply]
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := a.heightLeft_realize_right x
    refine ⟨Real.pi - y, ?_⟩
    change a.dual.height (Real.pi - y) = a.height x - a.height Real.pi
    rw [height_dual_apply, show Real.pi - (Real.pi - y) = y by ring, hy]

/-- Cost is invariant under the actual duality operation (`lem:psi(a)`). -/
@[simp] theorem psi_dual (a : Data) : a.dual.psi = a.psi := by
  change a.dual.height.psi a.kappa2 = a.height.psi a.kappa1
  exact HGM.HeightCost.Profile.psi_dual_range a.height a.dual.height
    (a.height Real.pi) a.kappa1 a.kappa2 a.range_height_dual a.balance_height


/-- Extending the angle domain to all real numbers adds no initial heights. -/
theorem height_eq_zero_of_nonpos (a : Data) (x : ℝ) (hx : x ≤ 0) :
    a.height x = 0 := by
  classical
  change a.angles.sum (fun θ z => if (θ : ℝ) ≤ x then z else 0) = 0
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro θ _
  exact if_neg (not_le.mpr (hx.trans_lt θ.property.1))

/-- Extending the angle domain beyond `π` adds no final heights. -/
theorem height_eq_final_of_ge_pi (a : Data) (x : ℝ) (hx : Real.pi ≤ x) :
    a.height x = a.height Real.pi := by
  rw [height_pi]
  change a.angles.sum (fun θ z => if (θ : ℝ) ≤ x then z else 0) = _
  apply Finsupp.sum_congr
  intro θ _
  exact if_pos (θ.property.2.le.trans hx)

/-- The all-real height profile has exactly the range of the manuscript's
height function restricted to the closed angle interval `[0,π]`. -/
theorem range_height_on_Icc (a : Data) :
    Set.range (fun x : Set.Icc (0 : ℝ) Real.pi => a.height x) =
      Set.range a.height.value := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : x ≤ 0
    · refine ⟨⟨0, le_rfl, Real.pi_pos.le⟩, ?_⟩
      change a.height 0 = a.height x
      rw [height_zero, height_eq_zero_of_nonpos a x hx]
    · by_cases hπ : Real.pi ≤ x
      · refine ⟨⟨Real.pi, Real.pi_pos.le, le_rfl⟩, ?_⟩
        change a.height Real.pi = a.height x
        exact (height_eq_final_of_ge_pi a x hπ).symm
      · exact ⟨⟨x, (lt_of_not_ge hx).le, (lt_of_not_ge hπ).le⟩, rfl⟩


@[simp] theorem psi_one : (1 : Data).psi = 0 := by
  change Data.one.height.psi 0 = 0
  change (1 : Data).height.psi 0 = 0
  rw [height_one]
  simp

/-- Cost subadditivity for a finite product of actual model-group elements. -/
theorem psi_list_prod_le (as : List Data) : as.prod.psi ≤ (as.map psi).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      (psi_mul_le a as.prod).trans (add_le_add le_rfl ih)

/-- A product of nonpositive-cost factors and a nonnegative lift has
nonpositive cost. -/
theorem psi_list_prod_mul_L_zpow_nonpos (as : List Data)
    (has : ∀ a ∈ as, a.psi ≤ 0) (k : ℤ) (hk : 0 ≤ k) :
    (as.prod * L ^ k).psi ≤ 0 := by
  have hsum : (as.map psi).sum ≤ 0 := by
    induction as with
    | nil => simp
    | cons a as ih =>
      have ha := has a (by simp)
      have htail := ih (fun b hb => has b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons]
      omega
  have hprod := psi_list_prod_le as
  have hmul := psi_mul_le as.prod (L ^ k)
  rw [psi_L_zpow] at hmul
  omega

/-- The dimension inequality of `prop:lower-bound` at the model-group level,
after establishing the costs of the factors. -/
theorem threshold_le_dimension_list_prod (as : List Data)
    (has : ∀ a ∈ as, a.psi ≤ 0) (k : ℤ) (hk : 0 ≤ k) :
    (as.prod * L ^ k).threshold ≤ (as.prod * L ^ k).dimension := by
  have h := psi_list_prod_mul_L_zpow_nonpos as has k hk
  rw [psi_eq_threshold_sub_dimension] at h
  omega

end Data
end HGM.FunctionGroup
