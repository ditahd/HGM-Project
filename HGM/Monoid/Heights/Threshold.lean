import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.LeastGreatest
import Lean.Elab.Tactic.Omega

/-!
# Integer positivity thresholds

This file proves the group-theoretic argument in Part I,
Proposition `prop:threshold`. Its hypotheses are the preceding structural
results: positivity is a submonoid, the lift is positive, the first endpoint multiplicity
is additive and nonnegative on positive elements, and every group element
has a positive lift. No threshold conclusion is included in the hypotheses.

The concrete manuscript group and actual positive triples are connected to
these hypotheses in `HGM.ActualThreshold`. This file keeps the general
group-theoretic proof independent of that specialization.
-/

namespace HGM

/-- The structural input for the actual positivity threshold. The endpoint multiplicity
homomorphism takes values in the multiplicative presentation of `ℤ`, so its
multiplication law expresses addition of endpoint multiplicities. -/
structure PositiveLiftSystem (G : Type*) [CommGroup G] where
  positive : Submonoid G
  lift : G
  lift_mem : lift ∈ positive
  codefect : G →* Multiplicative ℤ
  codefect_lift : codefect lift = Multiplicative.ofAdd 1
  codefect_nonneg : ∀ {w : G}, w ∈ positive → 0 ≤ Multiplicative.toAdd (codefect w)
  saturation : ∀ w : G, ∃ n : ℤ, lift ^ n * w ∈ positive

namespace PositiveLiftSystem

variable {G : Type*} [CommGroup G] (S : PositiveLiftSystem G)

/-- First integer endpoint multiplicity. -/
def κ (w : G) : ℤ := Multiplicative.toAdd (S.codefect w)

@[simp] theorem κ_one : S.κ 1 = 0 := by simp [κ]

@[simp] theorem κ_mul (v w : G) : S.κ (v * w) = S.κ v + S.κ w := by
  simp [κ]

@[simp] theorem κ_lift : S.κ S.lift = 1 := by simp [κ, S.codefect_lift]

@[simp] theorem κ_zpow (w : G) (n : ℤ) : S.κ (w ^ n) = n * S.κ w := by
  simp [κ]

@[simp] theorem κ_lifted (w : G) (n : ℤ) :
    S.κ (S.lift ^ n * w) = n + S.κ w := by simp

/-- The endpoint multiplicity bounds the entire set of positive lifts from below. -/
theorem neg_codefect_le_of_mem {w : G} {n : ℤ}
    (h : S.lift ^ n * w ∈ S.positive) : -S.κ w ≤ n := by
  have := S.codefect_nonneg h
  change 0 ≤ S.κ (S.lift ^ n * w) at this
  rw [κ_lifted] at this
  omega

/-- Multiplication by a nonnegative power of the positive lift preserves positivity. -/
theorem lift_upward {w : G} {n m : ℤ} (hn : S.lift ^ n * w ∈ S.positive)
    (hnm : n ≤ m) : S.lift ^ m * w ∈ S.positive := by
  have hdiff : 0 ≤ m - n := sub_nonneg.mpr hnm
  have hp : S.lift ^ (m - n) ∈ S.positive := by
    rw [← Int.toNat_of_nonneg hdiff]
    simpa only [zpow_natCast] using S.positive.pow_mem S.lift_mem (m - n).toNat
  have hm := S.positive.mul_mem hp hn
  simpa only [← mul_assoc, ← zpow_add, sub_add_cancel] using hm

/-- A positive lift exists, and its set of exponents has a least member. -/
theorem exists_least_positive_lift (w : G) :
    ∃ n : ℤ, S.lift ^ n * w ∈ S.positive ∧
      ∀ m : ℤ, S.lift ^ m * w ∈ S.positive → n ≤ m := by
  exact Int.exists_least_of_bdd
    ⟨-S.κ w, fun _ h => S.neg_codefect_le_of_mem h⟩ (S.saturation w)

/-- `Npos` of Proposition `prop:threshold`. -/
noncomputable def threshold (w : G) : ℤ :=
  Classical.choose (S.exists_least_positive_lift w)

theorem threshold_mem (w : G) : S.lift ^ S.threshold w * w ∈ S.positive :=
  (Classical.choose_spec (S.exists_least_positive_lift w)).1

theorem threshold_le_of_mem {w : G} {n : ℤ}
    (h : S.lift ^ n * w ∈ S.positive) : S.threshold w ≤ n :=
  (Classical.choose_spec (S.exists_least_positive_lift w)).2 n h

/-- The integer chosen for the threshold is the minimum in the manuscript definition. -/
theorem isLeast_threshold (w : G) :
    IsLeast {n : ℤ | S.lift ^ n * w ∈ S.positive} (S.threshold w) :=
  ⟨S.threshold_mem w, fun _ hn => S.threshold_le_of_mem hn⟩

/-- The positive lifts form exactly the upper ray starting at `Npos`. -/
theorem mem_iff_threshold_le (w : G) (n : ℤ) :
    S.lift ^ n * w ∈ S.positive ↔ S.threshold w ≤ n :=
  ⟨S.threshold_le_of_mem, fun h => S.lift_upward (S.threshold_mem w) h⟩

/-- A supplied explicit saturation bound bounds the actual threshold. -/
theorem threshold_le_bound (ψ : G → ℤ)
    (hψ : ∀ w, S.lift ^ ψ w * w ∈ S.positive) (w : G) :
    S.threshold w ≤ ψ w :=
  S.threshold_le_of_mem (hψ w)

/-- The universal endpoint multiplicity lower bound, including pure lift powers. -/
theorem neg_codefect_le_threshold (w : G) : -S.κ w ≤ S.threshold w :=
  S.neg_codefect_le_of_mem (S.threshold_mem w)

@[simp] theorem threshold_one : S.threshold 1 = 0 := by
  apply le_antisymm
  · exact S.threshold_le_of_mem (by simp)
  · simpa using S.neg_codefect_le_threshold 1

/-- Translation by any integer power of the lift translates the threshold. -/
theorem threshold_zpow_mul (w : G) (k : ℤ) :
    S.threshold (S.lift ^ k * w) = S.threshold w - k := by
  have heq (n : ℤ) : S.lift ^ n * (S.lift ^ k * w) = S.lift ^ (n + k) * w := by
    rw [← mul_assoc, ← zpow_add]
  apply le_antisymm
  · apply S.threshold_le_of_mem
    rw [heq, sub_add_cancel]
    exact S.threshold_mem w
  · have h := S.threshold_le_of_mem (w := w)
      (n := S.threshold (S.lift ^ k * w) + k)
      (by rw [← heq]; exact S.threshold_mem _)
    omega

/-- `Npos(LW) = Npos(W) - 1`. -/
theorem threshold_lift_mul (w : G) :
    S.threshold (S.lift * w) = S.threshold w - 1 := by
  simpa using S.threshold_zpow_mul w 1

/-- `Npos(L^k) = -k`. -/
@[simp] theorem threshold_lift_zpow (k : ℤ) : S.threshold (S.lift ^ k) = -k := by
  simpa using S.threshold_zpow_mul 1 k

/-- Subadditivity follows from closure of the positive submonoid. -/
theorem threshold_mul_le (v w : G) :
    S.threshold (v * w) ≤ S.threshold v + S.threshold w := by
  apply S.threshold_le_of_mem
  have h := S.positive.mul_mem (S.threshold_mem v) (S.threshold_mem w)
  simpa only [zpow_add, mul_mul_mul_comm] using h

/-- An automorphism preserving the lift and the positive submonoid preserves
all positive-lift exponents. This applies to manuscript duality. -/
theorem dual_lift_mem_iff (dual : G ≃* G) (hL : dual S.lift = S.lift)
    (hM : ∀ w, dual w ∈ S.positive ↔ w ∈ S.positive) (w : G) (n : ℤ) :
    S.lift ^ n * dual w ∈ S.positive ↔ S.lift ^ n * w ∈ S.positive := by
  simpa only [map_mul, map_zpow, hL] using hM (S.lift ^ n * w)

/-- Dual invariance of the actual threshold. -/
theorem threshold_dual (dual : G ≃* G) (hL : dual S.lift = S.lift)
    (hM : ∀ w, dual w ∈ S.positive ↔ w ∈ S.positive) (w : G) :
    S.threshold (dual w) = S.threshold w := by
  apply le_antisymm
  · exact S.threshold_le_of_mem
      ((S.dual_lift_mem_iff dual hL hM w _).2 (S.threshold_mem w))
  · exact S.threshold_le_of_mem
      ((S.dual_lift_mem_iff dual hL hM w _).1 (S.threshold_mem (dual w)))

/-- An element is a pure power of the distinguished lift. -/
def IsLiftPower (w : G) : Prop := ∃ k : ℤ, w = S.lift ^ k

/-- A nonpower of the lift remains different from the identity after any lift. -/
theorem lifted_ne_one {w : G} (hw : ¬ S.IsLiftPower w) (n : ℤ) :
    S.lift ^ n * w ≠ 1 := by
  intro h
  apply hw
  refine ⟨-n, ?_⟩
  have h' := congrArg (fun x => S.lift ^ (-n) * x) h
  simpa only [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
    mul_one] using h'

/-- The strict endpoint multiplicity lower bound for elements that are not lift powers.
The additional input says that both endpoint multiplicities are at least one on nonidentity
positive elements, as supplied by positive admissible triples. -/
theorem one_sub_min_le_threshold
    (κ₂ : G → ℤ)
    (hκ₂ : ∀ w n, κ₂ (S.lift ^ n * w) = n + κ₂ w)
    (hstrict : ∀ {v : G}, v ∈ S.positive → v ≠ 1 →
      1 ≤ S.κ v ∧ 1 ≤ κ₂ v)
    {w : G} (hw : ¬ S.IsLiftPower w) :
    1 - min (S.κ w) (κ₂ w) ≤ S.threshold w := by
  have h := hstrict (S.threshold_mem w) (S.lifted_ne_one hw _)
  rw [κ_lifted, hκ₂] at h
  rcases le_total (S.κ w) (κ₂ w) with hle | hle
  · rw [min_eq_left hle]
    omega
  · rw [min_eq_right hle]
    omega

/-- Abstract family interpretation of `prop:threshold`: if positivity at each
dimension is represented by the corresponding lift, the least positive
dimension is the original dimension plus the actual threshold. The concrete
triple-to-group correspondence is a separate specialization obligation. -/
theorem least_positive_dimension (w : G) (d : ℤ) (positiveAt : ℤ → Prop)
    (hfamily : ∀ n : ℤ, positiveAt (d + n) ↔ S.lift ^ n * w ∈ S.positive) :
    IsLeast {e : ℤ | positiveAt e} (d + S.threshold w) := by
  constructor
  · exact (hfamily _).2 (S.threshold_mem w)
  · intro e he
    have h : positiveAt (d + (e - d)) := by simpa using he
    have hn := S.threshold_le_of_mem ((hfamily (e - d)).1 h)
    omega

end PositiveLiftSystem
end HGM
