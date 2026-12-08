import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring

/-! Bilateral linear recurrences and their finite coordinates (Definition
`def:sequence-space` and Lemma `lem:seq` of Part I). -/

noncomputable section

namespace HGM.Sequence

open Finset

variable {R : Type*} [CommRing R]

/-- The manuscript's recurrence, with coefficients indexed from zero. -/
def space (d : ℕ) (Δ : ℕ → R) : Submodule R (ℤ → R) where
  carrier := {a | ∀ n, ∑ i ∈ range (d + 1), Δ i * a (n - i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ha n, hb n, add_zero]
  smul_mem' := by
    intro r a ha n
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (Δ _) r]
    rw [← mul_sum, ha n, mul_zero]

instance (d : ℕ) (Δ : ℕ → R) : CoeFun (space d Δ) (fun _ => ℤ → R) := ⟨fun a => a.val⟩

@[simp] theorem mem_space {d : ℕ} {Δ : ℕ → R} {a : ℤ → R} :
    a ∈ space d Δ ↔ ∀ n, ∑ i ∈ range (d + 1), Δ i * a (n - i) = 0 := Iff.rfl

/-- Translation is the bilateral shift on the actual recurrence submodule. -/
def translate (d : ℕ) (Δ : ℕ → R) (k : ℤ) : space d Δ ≃ₗ[R] space d Δ where
  toFun a := ⟨fun n => a (n + k), by
    intro n
    simpa only [sub_add_eq_add_sub] using a.property (n + k)⟩
  invFun a := ⟨fun n => a (n - k), by
    intro n
    simpa only [sub_sub, sub_add_eq_add_sub, add_comm] using a.property (n - k)⟩
  left_inv a := by ext n; simp
  right_inv a := by ext n; simp
  map_add' a b := by ext n; rfl
  map_smul' r a := by ext n; rfl

@[simp] theorem translate_apply (d : ℕ) (Δ : ℕ → R) (k : ℤ)
    (a : space d Δ) (n : ℤ) : translate d Δ k a n = a (n + k) := rfl

def shift (d : ℕ) (Δ : ℕ → R) : space d Δ ≃ₗ[R] space d Δ := translate d Δ 1

def c {d : ℕ} {Δ : ℕ → R} : space d Δ →ₗ[R] R where
  toFun a := a 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def h {d : ℕ} {Δ : ℕ → R} : space d Δ →ₗ[R] R where
  toFun a := a (-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem c_translate (d : ℕ) (Δ : ℕ → R) (k : ℤ) (a : space d Δ) :
    c (translate d Δ k a) = a k := by simp [c]

@[simp] theorem h_eq_c_inverse_shift (d : ℕ) (Δ : ℕ → R) (a : space d Δ) :
    h a = c ((shift d Δ).symm a) := rfl

/-- The state transition for a recurrence written in forward form. -/
def step {m : ℕ} (q : Fin (m + 1) → R) : (Fin (m + 1) → R) →ₗ[R] (Fin (m + 1) → R) where
  toFun v := Fin.lastCases (∑ i, q i * v i) (fun i => v i.succ)
  map_add' v w := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [mul_add, sum_add_distrib]
    · simp
  map_smul' r v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (q _) r]
      rw [← mul_sum]
      rfl
    · simp

@[simp] theorem step_castSucc {m : ℕ} (q : Fin (m + 1) → R)
    (v : Fin (m + 1) → R) (i : Fin m) : step q v i.castSucc = v i.succ := by simp [step]

@[simp] theorem step_last {m : ℕ} (q : Fin (m + 1) → R)
    (v : Fin (m + 1) → R) : step q v (Fin.last m) = ∑ i, q i * v i := by simp [step]

/-- A unit trailing coefficient makes the state transition reversible over any
commutative ring, in particular over both the rationals and the integers. -/
def stepEquiv {m : ℕ} (q : Fin (m + 1) → R) (u : Rˣ) (hu : q 0 = u) :
    (Fin (m + 1) → R) ≃ₗ[R] (Fin (m + 1) → R) where
  toLinearMap := step q
  invFun w := Fin.cons ((↑u⁻¹ : R) * (w (Fin.last m) - ∑ j : Fin m, q j.succ * w j.castSucc))
    (fun j => w j.castSucc)
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [step, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cons_zero]
      rw [Fin.sum_univ_succ, add_sub_cancel_right, hu]
      simp [← mul_assoc]
    · simp [step]
  right_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [step, Fin.lastCases_last]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hu]
      simp [← mul_assoc]
    · simp [step]

@[simp] theorem stepEquiv_apply {m : ℕ} (q : Fin (m + 1) → R) (u : Rˣ)
    (hu : q 0 = u) (v : Fin (m + 1) → R) : stepEquiv q u hu v = step q v := rfl

/-- The bilateral orbit of the first coordinate of a reversible state. -/
def orbit {m : ℕ} (T : (Fin (m + 1) → R) ≃ₗ[R] (Fin (m + 1) → R))
    (v : Fin (m + 1) → R) (n : ℤ) : R := (T ^ n) v 0

lemma orbit_coord {m : ℕ} (q : Fin (m + 1) → R) (u : Rˣ) (hu : q 0 = u)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) (n : ℤ) :
    (stepEquiv q u hu ^ n) v i = orbit (stepEquiv q u hu) v (n + i) := by
  induction i using Fin.induction generalizing n with
  | zero => simp [orbit]
  | succ i ih =>
    have hh := ih (n + 1)
    rw [show n + 1 = 1 + n by omega, zpow_add, zpow_one, LinearEquiv.mul_apply,
      stepEquiv_apply, step_castSucc] at hh
    simpa only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using hh.trans
      (congrArg (orbit (stepEquiv q u hu) v) (by simp only [Fin.val_castSucc]; omega))

lemma orbit_forward {m : ℕ} (q : Fin (m + 1) → R) (u : Rˣ) (hu : q 0 = u)
    (v : Fin (m + 1) → R) (n : ℤ) :
    orbit (stepEquiv q u hu) v (n + (m + 1)) =
      ∑ i, q i * orbit (stepEquiv q u hu) v (n + i) := by
  have hh := orbit_coord q u hu v (Fin.last m) (n + 1)
  rw [show n + 1 = 1 + n by omega, zpow_add, zpow_one, LinearEquiv.mul_apply,
    stepEquiv_apply, step_last] at hh
  have hh' : (∑ i, q i * (stepEquiv q u hu ^ n) v i) =
      orbit (stepEquiv q u hu) v (n + (m + 1)) := by
    convert hh using 1; simp only [Fin.val_last]; congr 1; omega
  rw [← hh']
  exact sum_congr rfl (fun i _ => by rw [orbit_coord])

/-- Reindexing the recurrence in the forward direction. -/
lemma mem_space_iff_forward {d : ℕ} {Δ : ℕ → R} (h0 : Δ 0 = 1) (a : ℤ → R) :
    a ∈ space d Δ ↔ ∀ n : ℤ, a (n + d) =
      ∑ i ∈ range d, -Δ (d - i) * a (n + i) := by
  have reflsum (n : ℤ) :
      (∑ i ∈ range (d + 1), Δ i * a (n + d - i)) =
        (∑ i ∈ range d, Δ (d - i) * a (n + i)) + a (n + d) := by
    rw [← sum_range_reflect (fun i => Δ i * a (n + d - i)) (d + 1)]
    simp only [Nat.add_sub_cancel]
    have hh : (∑ i ∈ range (d + 1), Δ (d - i) * a (n + d - ↑(d - i))) =
        ∑ i ∈ range (d + 1), Δ (d - i) * a (n + i) := by
      refine sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ d := by have := mem_range.mp hi; omega
      rw [Nat.cast_sub hi']
      congr 2
      omega
    rw [hh, sum_range_succ]
    simp [h0]
  constructor
  · intro ha n
    have hh := ha (n + d)
    change (∑ i ∈ range (d + 1), Δ i * a (n + d - i)) = 0 at hh
    rw [reflsum] at hh
    simpa only [neg_mul, sum_neg_distrib] using eq_neg_of_add_eq_zero_right hh
  · intro ha n
    have hh := ha (n - d)
    have hs := reflsum (n - d)
    simp only [sub_add_cancel] at hs hh
    rw [hs]
    rw [hh]
    simp only [neg_mul, sum_neg_distrib, add_neg_cancel]

/-- A window of consecutive values, viewed as the recurrence state. -/
def window {d : ℕ} (a : ℤ → R) (n : ℤ) : Fin d → R := fun i => a (n + i)

lemma window_next {m : ℕ} {q : Fin (m + 1) → R} {a : ℤ → R}
    (ha : ∀ n : ℤ, a (n + (m + 1)) = ∑ i, q i * a (n + i)) (n : ℤ) :
    step q (window a n) = window a (n + 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [step_last, window, Fin.val_last]
    rw [← ha n]
    congr 1
    omega
  · simp only [step_castSucc, window, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]
    congr 1
    omega

lemma forward_ext {m : ℕ} (q : Fin (m + 1) → R) (u : Rˣ) (hu : q 0 = u)
    {a b : ℤ → R}
    (ha : ∀ n : ℤ, a (n + (m + 1)) = ∑ i, q i * a (n + i))
    (hb : ∀ n : ℤ, b (n + (m + 1)) = ∑ i, q i * b (n + i))
    (hinit : window (d := m + 1) a 0 = window b 0) : a = b := by
  have hw (n : ℤ) : window (d := m + 1) a n = window b n := by
    induction n using Int.induction_on with
    | zero => exact hinit
    | succ n ih =>
      rw [← window_next ha, ← window_next hb, ih]
    | pred n ih =>
      apply (stepEquiv q u hu).injective
      change step q (window a (-↑n - 1)) = step q (window b (-↑n - 1))
      rw [window_next ha, window_next hb]
      convert ih using 1 <;> congr 1 <;> omega
  funext n
  have hh := congrFun (hw n) 0
  simpa [window] using hh

/-- Forward recurrence coefficients obtained from the fixed denominator. -/
def forwardCoeffs (d : ℕ) (Δ : ℕ → R) : Fin d → R := fun i => -Δ (d - i)

lemma forward_form {d : ℕ} {Δ : ℕ → R} (h0 : Δ 0 = 1) {a : ℤ → R}
    (ha : a ∈ space d Δ) :
    ∀ n : ℤ, a (n + d) = ∑ i : Fin d, forwardCoeffs d Δ i * a (n + i) := by
  intro n
  change a (n + d) = ∑ i : Fin d, -Δ (d - i) * a (n + i)
  rw [Fin.sum_univ_eq_sum_range (fun i => -Δ (d - i) * a (n + i)) d]
  exact (mem_space_iff_forward h0 a).mp ha n

/-- Arbitrary initial values extend uniquely to a bilateral recurrence sequence. -/
def initialEquivSucc (m : ℕ) (Δ : ℕ → R) (h0 : Δ 0 = 1)
    (u : Rˣ) (hd : Δ (m + 1) = u) : space (m + 1) Δ ≃ₗ[R] (Fin (m + 1) → R) := by
  let q := forwardCoeffs (m + 1) Δ
  have hq : q 0 = (-u : Rˣ) := by simp [q, forwardCoeffs, hd]
  let T := stepEquiv q (-u) hq
  let F : space (m + 1) Δ →ₗ[R] (Fin (m + 1) → R) :=
    { toFun := fun a i => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro a b hab
    apply Subtype.ext
    apply forward_ext q (-u) hq (forward_form h0 a.property) (forward_form h0 b.property)
    funext i
    change a (0 + i) = b (0 + i)
    simpa [F] using congrFun hab i
  · intro v
    have hv : orbit T v ∈ space (m + 1) Δ := by
      apply (mem_space_iff_forward h0 _).mpr
      intro n
      have hh := orbit_forward q (-u) hq v n
      change orbit T v (n + (m + 1)) =
        ∑ i : Fin (m + 1), -Δ (m + 1 - i) * orbit T v (n + i) at hh
      rw [Fin.sum_univ_eq_sum_range (fun i => -Δ (m + 1 - i) * orbit T v (n + i)) (m + 1)] at hh
      exact hh
    refine ⟨⟨orbit T v, hv⟩, ?_⟩
    funext i
    change orbit T v (i : ℤ) = v i
    have hh := orbit_coord q (-u) hq v i 0
    simpa [T] using hh.symm

@[simp] theorem initialEquivSucc_apply (m : ℕ) (Δ : ℕ → R) (h0 : Δ 0 = 1)
    (u : Rˣ) (hd : Δ (m + 1) = u) (a : space (m + 1) Δ) (i : Fin (m + 1)) :
    initialEquivSucc m Δ h0 u hd a i = a i := rfl

/-- The initial-value isomorphism in arbitrary positive order. -/
def initialEquiv (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (h0 : Δ 0 = 1)
    (u : Rˣ) (hd : Δ d = u) : space d Δ ≃ₗ[R] (Fin d → R) := by
  cases d with
  | zero => omega
  | succ m => exact initialEquivSucc m Δ h0 u hd

@[simp] theorem initialEquiv_apply (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (h0 : Δ 0 = 1)
    (u : Rˣ) (hd : Δ d = u) (a : space d Δ) (i : Fin d) :
    initialEquiv d Δ hpos h0 u hd a i = a i := by
  cases d with
  | zero => omega
  | succ m => rfl

/-- Any consecutive block, including one beginning at a negative index, is a
system of linear coordinates on the recurrence space. -/
def consecutiveEquiv (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (h0 : Δ 0 = 1)
    (u : Rˣ) (hd : Δ d = u) (k : ℤ) : space d Δ ≃ₗ[R] (Fin d → R) :=
  (translate d Δ k).trans (initialEquiv d Δ hpos h0 u hd)

@[simp] theorem consecutiveEquiv_apply (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d)
    (h0 : Δ 0 = 1) (u : Rˣ) (hd : Δ d = u) (k : ℤ) (a : space d Δ) (i : Fin d) :
    consecutiveEquiv d Δ hpos h0 u hd k a i = a (k + i) := by
  simp [consecutiveEquiv, add_comm]

/-- Reciprocity preserves the signed reversal of an actual bilateral sequence. -/
lemma reversal_mem (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) {a : ℤ → R} (ha : a ∈ space d Δ) :
    (fun n => -a (-1 - n)) ∈ space d Δ := by
  intro n
  have hh : (∑ i ∈ range (d + 1), Δ i * a (-1 - n + i)) = 0 := by
    calc
      _ = ∑ i ∈ range (d + 1), Δ (d - i) * a (-1 - n + ↑(d - i)) := by
        simpa only [Nat.add_sub_cancel] using
          (sum_range_reflect (fun i => Δ i * a (-1 - n + i)) (d + 1)).symm
      _ = ν * ∑ i ∈ range (d + 1), Δ i * a ((-1 - n + d) - i) := by
        rw [mul_sum]
        refine sum_congr rfl (fun i hi => ?_)
        have hi' : i ≤ d := by have := mem_range.mp hi; omega
        rw [hrec i hi', Nat.cast_sub hi', mul_assoc]
        have he : (-1 : ℤ) - n + ((d : ℤ) - i) = (-1 - n + d) - i := by omega
        rw [he]
      _ = 0 := by rw [ha (-1 - n + d), mul_zero]
  have heq : (∑ i ∈ range (d + 1), Δ i * -a (-1 - (n - i))) =
      -(∑ i ∈ range (d + 1), Δ i * a (-1 - n + i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_neg]
    have he : (-1 : ℤ) - (n - i) = -1 - n + i := by omega
    rw [he]
  rw [heq, hh, neg_zero]

/-- The manuscript's signed reversal `E`. -/
def reversal (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) : space d Δ ≃ₗ[R] space d Δ where
  toFun a := ⟨fun n => -a (-1 - n), reversal_mem d Δ ν hrec a.property⟩
  invFun a := ⟨fun n => -a (-1 - n), reversal_mem d Δ ν hrec a.property⟩
  left_inv a := by
    ext n
    change - -a (-1 - (-1 - n)) = a n
    simp
  right_inv a := by
    ext n
    change - -a (-1 - (-1 - n)) = a n
    simp
  map_add' a b := by ext n; simp [add_comm]
  map_smul' r a := by ext n; simp

@[simp] theorem reversal_apply (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (a : space d Δ) (n : ℤ) :
    reversal d Δ ν hrec a n = -a (-1 - n) := rfl

@[simp] theorem h_eq_neg_c_reversal (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (a : space d Δ) :
    h a = -c (reversal d Δ ν hrec a) := by simp [h, c]

@[simp] theorem translate_zero (d : ℕ) (Δ : ℕ → R) : translate d Δ 0 = 1 := by
  ext a n
  simp

/-- Translation of indices agrees with composition of shifts. -/
theorem translate_add (d : ℕ) (Δ : ℕ → R) (j k : ℤ) :
    translate d Δ (j + k) = translate d Δ j * translate d Δ k := by
  ext a n
  simp [add_assoc]

@[simp] theorem translate_inv (d : ℕ) (Δ : ℕ → R) (k : ℤ) :
    (translate d Δ k)⁻¹ = translate d Δ (-k) := by
  ext a n
  rfl

/-- Integer powers of the shift are translation by the same integer. -/
theorem shift_zpow (d : ℕ) (Δ : ℕ → R) (k : ℤ) :
    shift d Δ ^ k = translate d Δ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ih]
    exact (translate_add d Δ k 1).symm
  | pred k ih =>
    rw [zpow_sub_one, ih]
    change translate d Δ (-↑k) * (translate d Δ 1)⁻¹ = _
    rw [translate_inv, ← translate_add]
    simp only [sub_eq_add_neg]

@[simp] theorem shift_zpow_apply (d : ℕ) (Δ : ℕ → R) (k : ℤ) (a : space d Δ) (n : ℤ) :
    (shift d Δ ^ k) a n = a (n + k) := by rw [shift_zpow]; rfl

@[simp] theorem h_translate (d : ℕ) (Δ : ℕ → R) (k : ℤ) (a : space d Δ) :
    h (translate d Δ k a) = a (k - 1) := by simp [h, sub_eq_add_neg, add_comm]

@[simp] theorem reversal_reversal (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (a : space d Δ) :
    reversal d Δ ν hrec (reversal d Δ ν hrec a) = a := by ext n; simp

/-- Signed reversal conjugates a translation to its inverse. -/
theorem reversal_translate (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (k : ℤ) (a : space d Δ) :
    reversal d Δ ν hrec (translate d Δ k a) =
      translate d Δ (-k) (reversal d Δ ν hrec a) := by
  ext n
  simp only [reversal_apply, translate_apply]
  have he : (-1 : ℤ) - n + k = -1 - (n + -k) := by omega
  rw [he]

@[simp] theorem c_translate_reversal (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (k : ℤ) (a : space d Δ) :
    c (translate d Δ k (reversal d Δ ν hrec a)) = -a (-1 - k) := by simp

@[simp] theorem h_translate_reversal (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (k : ℤ) (a : space d Δ) :
    h (translate d Δ k (reversal d Δ ν hrec a)) = -a (-k) := by
  simp only [h_translate, reversal_apply]
  rw [show (-1 : ℤ) - (k - 1) = -k by omega]

/-- The reversed observation formulas in `lem:S-terms` under antiperiodicity. -/
theorem c_translate_reversal_antiperiodic (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (N k : ℤ) (a : space d Δ)
    (hanti : ∀ j : ℤ, a (j + N) = -a j) :
    c (translate d Δ k (reversal d Δ ν hrec a)) = a (N - 1 - k) := by
  rw [c_translate_reversal]
  have hh := hanti (-1 - k)
  rw [show (-1 : ℤ) - k + N = N - 1 - k by omega] at hh
  exact hh.symm

theorem h_translate_reversal_antiperiodic (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (N k : ℤ) (a : space d Δ)
    (hanti : ∀ j : ℤ, a (j + N) = -a j) :
    h (translate d Δ k (reversal d Δ ν hrec a)) = a (N - k) := by
  rw [h_translate_reversal]
  have hh := hanti (-k)
  rw [show -k + N = N - k by omega] at hh
  exact hh.symm

section ScalarExtension

variable {S : Type*} [CommRing S]

/-- Change the coefficient ring of a bilateral recurrence.  This transports
integer and rational initial values into real recurrence sequences. -/
def mapCoefficients (φ : R →+* S) (d : ℕ) (Δ : ℕ → R) :
    space d Δ →ₛₗ[φ] space d (φ ∘ Δ) where
  toFun a := ⟨fun n => φ (a n), by
    intro n
    simpa only [Function.comp_apply, map_sum, map_mul, map_zero] using
      congrArg φ (a.property n)⟩
  map_add' a b := by ext n; exact map_add φ _ _
  map_smul' r a := by ext n; exact map_mul φ _ _

@[simp] theorem mapCoefficients_apply (φ : R →+* S) (d : ℕ) (Δ : ℕ → R)
    (a : space d Δ) (n : ℤ) : mapCoefficients φ d Δ a n = φ (a n) := rfl

/-- For coefficients from a smaller ring with unit end coefficients, being
valued in that ring is equivalent to having initial values in that ring.
Specializing to `ℤ → ℝ` or `ℚ → ℝ` proves the integral and rational assertions
of `lem:seq`. -/
theorem scalar_range_iff_initial (φ : R →+* S) (d : ℕ) (Δ : ℕ → R)
    (hpos : 0 < d) (h0 : Δ 0 = 1) (u : Rˣ) (hd : Δ d = u)
    (a : space d (φ ∘ Δ)) :
    (∀ n : ℤ, a n ∈ Set.range φ) ↔ ∀ i : Fin d, a i ∈ Set.range φ := by
  constructor
  · intro ha i
    exact ha i
  · intro hi
    let v : Fin d → R := fun i => Classical.choose (hi i)
    have hv (i : Fin d) : φ (v i) = a i := Classical.choose_spec (hi i)
    let b := (initialEquiv d Δ hpos h0 u hd).symm v
    have hb (i : Fin d) : b i = v i := by
      have hh := congrFun ((initialEquiv d Δ hpos h0 u hd).apply_symm_apply v) i
      simpa only [initialEquiv_apply] using hh
    have h0' : (φ ∘ Δ) 0 = 1 := by simp [h0]
    have hd' : (φ ∘ Δ) d = ((Units.map φ.toMonoidHom u : Sˣ) : S) := by simp [hd]
    have hab : mapCoefficients φ d Δ b = a := by
      apply (initialEquiv d (φ ∘ Δ) hpos h0' (Units.map φ.toMonoidHom u) hd').injective
      funext i
      simp only [initialEquiv_apply, mapCoefficients_apply, hb i, hv i]
    intro n
    refine ⟨b n, ?_⟩
    exact congrArg (fun x : space d (φ ∘ Δ) => x n) hab

@[simp] theorem mapCoefficients_translate (φ : R →+* S) (d : ℕ) (Δ : ℕ → R)
    (k : ℤ) (a : space d Δ) :
    mapCoefficients φ d Δ (translate d Δ k a) =
      translate d (φ ∘ Δ) k (mapCoefficients φ d Δ a) := by ext n; rfl

/-- Coefficient extension commutes with signed reversal. -/
theorem mapCoefficients_reversal (φ : R →+* S) (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hrec : ∀ i ≤ d, Δ (d - i) = ν * Δ i) (a : space d Δ) :
    mapCoefficients φ d Δ (reversal d Δ ν hrec a) =
      reversal d (φ ∘ Δ) (φ ν)
        (fun i hi => by simp only [Function.comp_apply]; rw [hrec i hi, map_mul])
        (mapCoefficients φ d Δ a) := by
  ext n
  simp only [mapCoefficients_apply, reversal_apply, map_neg]

end ScalarExtension

end HGM.Sequence
