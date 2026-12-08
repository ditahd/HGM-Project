import HGM.Core.Reversible.Observation
import Mathlib.Tactic

/-!
# The sequence model of an arbitrary linearly recurrent reversible recurrence sequence

This module constructs the literal shift-span model in Definition
`def:levelt-sequence` and Theorem `thm:sequence-model` of the new paper.
No polynomial endpoint or unit-circle assumption is imposed.
-/

noncomputable section

namespace HGM.Reversible

/-- A bilateral translate of a real sequence. -/
def shifted (s : ℤ → ℝ) (k : ℤ) : ℤ → ℝ := fun n => s (n + k)

/-- The actual real linear span of all bilateral translates. -/
def shiftSpan (s : ℤ → ℝ) : Submodule ℝ (ℤ → ℝ) :=
  Submodule.span ℝ (Set.range (shifted s))

instance shiftSpanCoeFun (s : ℤ → ℝ) : CoeFun (shiftSpan s) (fun _ => ℤ → ℝ) :=
  ⟨fun a => a.val⟩

theorem shifted_mem_shiftSpan (s : ℤ → ℝ) (k : ℤ) : shifted s k ∈ shiftSpan s :=
  Submodule.subset_span ⟨k, rfl⟩

theorem self_mem_shiftSpan (s : ℤ → ℝ) : s ∈ shiftSpan s := by
  have h := shifted_mem_shiftSpan s 0
  have hz : shifted s 0 = s := by funext n; exact congrArg s (add_zero n)
  rwa [hz] at h

theorem shifted_mem_of_mem_shiftSpan (s : ℤ → ℝ) (k : ℤ)
    {a : ℤ → ℝ} (ha : a ∈ shiftSpan s) : shifted a k ∈ shiftSpan s := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨m, rfl⟩ := ha
      have heq : shifted (shifted s m) k = shifted s (k + m) := by
        funext n
        simp only [shifted, add_assoc]
      rw [heq]
      exact shifted_mem_shiftSpan s _
  | zero => change (0 : ℤ → ℝ) ∈ shiftSpan s; exact (shiftSpan s).zero_mem
  | add a b ha hb iha ihb =>
      simpa only [shifted, Pi.add_apply] using (shiftSpan s).add_mem iha ihb
  | smul r a ha ih =>
      simpa only [shifted, Pi.smul_apply] using (shiftSpan s).smul_mem r ih

/-- Bilateral translation restricts to an automorphism of the shift span. -/
def translate (s : ℤ → ℝ) (k : ℤ) : shiftSpan s ≃ₗ[ℝ] shiftSpan s where
  toFun a := ⟨shifted a k, shifted_mem_of_mem_shiftSpan s k a.property⟩
  invFun a := ⟨shifted a (-k), shifted_mem_of_mem_shiftSpan s (-k) a.property⟩
  left_inv a := by ext n; simp [shifted]
  right_inv a := by ext n; simp [shifted]
  map_add' a b := by ext n; rfl
  map_smul' r a := by ext n; rfl

@[simp] theorem translate_apply (s : ℤ → ℝ) (k : ℤ)
    (a : shiftSpan s) (n : ℤ) : translate s k a n = a (n + k) := rfl

@[simp] theorem translate_symm_apply (s : ℤ → ℝ) (k : ℤ)
    (a : shiftSpan s) (n : ℤ) : (translate s k).symm a n = a (n - k) := by
  change a (n + -k) = a (n - k)
  rw [sub_eq_add_neg]

/-- A normalized reciprocal bilateral sequence whose shifts span a finite
dimensional space. The sign condition is the source's `ν ∈ {1,-1}`. -/
structure Sequence (ν : ℝ) where
  coeff : ℤ → ℝ
  type_sq : ν * ν = 1
  normalized : coeff 0 = 1
  reciprocal : ∀ n : ℤ, coeff (-1 - n) = -ν * coeff n
  finite : FiniteDimensional ℝ (shiftSpan coeff)

namespace Sequence

variable {ν : ℝ} (s : Sequence ν)

instance : CoeFun (Sequence ν) (fun _ => ℤ → ℝ) := ⟨fun s => s.coeff⟩

instance finiteDimensional : FiniteDimensional ℝ (shiftSpan s.coeff) := s.finite

/-- Signed reversal preserves the shift span by the reciprocal identity. -/
theorem reversal_mem {a : ℤ → ℝ} (ha : a ∈ shiftSpan s.coeff) :
    (fun n : ℤ => -a (-1 - n)) ∈ shiftSpan s.coeff := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
      obtain ⟨k, rfl⟩ := ha
      have heq : (fun n : ℤ => -(shifted s.coeff k) (-1 - n)) =
          ν • shifted s.coeff (-k) := by
        funext n
        simp only [shifted, Pi.smul_apply, smul_eq_mul]
        rw [show -1 - n + k = -1 - (n + -k) by omega, s.reciprocal]
        ring
      rw [heq]
      exact (shiftSpan s.coeff).smul_mem ν (shifted_mem_shiftSpan s.coeff _)
  | zero =>
      have hz : (fun n : ℤ => -((0 : ℤ → ℝ) (-1 - n))) = 0 := by ext n; simp
      rw [hz]
      exact (shiftSpan s.coeff).zero_mem
  | add a b ha hb iha ihb =>
      simpa only [Pi.add_apply, neg_add] using (shiftSpan s.coeff).add_mem iha ihb
  | smul r a ha ih =>
      convert (shiftSpan s.coeff).smul_mem r ih using 1
      funext n
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- The literal reversal `(Ea)_n = -a_{-1-n}`. -/
def reversal : shiftSpan s.coeff ≃ₗ[ℝ] shiftSpan s.coeff where
  toFun a := ⟨fun n => -a (-1 - n), s.reversal_mem a.property⟩
  invFun a := ⟨fun n => -a (-1 - n), s.reversal_mem a.property⟩
  left_inv a := by ext n; simp
  right_inv a := by ext n; simp
  map_add' a b := by
    ext n
    change -(a (-1-n) + b (-1-n)) = -a (-1-n) + -b (-1-n)
    ring
  map_smul' r a := by ext n; simp

@[simp] theorem reversal_apply (a : shiftSpan s.coeff) (n : ℤ) :
    s.reversal a n = -a (-1 - n) := rfl

/-- Evaluation at zero on the shift span. -/
def evaluation : Module.Dual ℝ (shiftSpan s.coeff) where
  toFun a := a 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The given sequence as the distinguished state of its own span. -/
def distinguished : shiftSpan s.coeff := ⟨s.coeff, self_mem_shiftSpan s.coeff⟩

/-- The actual reversible linear system of an arbitrary reversible recurrence sequence. -/
def system : HGM.RankOneSystem (shiftSpan s.coeff) where
  ν := ν
  ν_sq := s.type_sq
  X := translate s.coeff 1
  E := s.reversal
  e := s.distinguished
  c := s.evaluation
  E_involutive a := by ext n; simp
  reverse a := by
    ext n
    change -(-a (-1 - (-1 - n + 1))) = a (n + -1)
    rw [neg_neg]
    exact congrArg a (by omega)
  c_E a := by
    change -a (-1 - 0) = -a (0 + -1)
    simp only [sub_zero, zero_add]
  c_e := s.normalized
  E_e := by
    ext n
    change -s.coeff (-1 - n) = ν * s.coeff n
    rw [s.reciprocal]
    ring

@[simp] theorem system_sign : s.system.ν = ν := rfl
@[simp] theorem system_e_apply (n : ℤ) : s.system.e n = s.coeff n := rfl
@[simp] theorem system_X_apply (a : shiftSpan s.coeff) (n : ℤ) :
    s.system.X a n = a (n + 1) := rfl
@[simp] theorem system_E_apply (a : shiftSpan s.coeff) (n : ℤ) :
    s.system.E a n = -a (-1 - n) := rfl
@[simp] theorem system_c_apply (a : shiftSpan s.coeff) : s.system.c a = a 0 := rfl

/-- The actual bilateral powers of the model shift are translations. -/
theorem system_X_zpow_apply (a : shiftSpan s.coeff) (k n : ℤ) :
    (s.system.X ^ k) a n = a (n + k) := by
  induction k using Int.induction_on generalizing n with
  | zero => simp
  | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, zpow_add]
      simpa [system, ih, add_assoc] using ih (n := n + 1)
  | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add]
      simpa [system, ih, sub_eq_add_neg, add_assoc] using ih (n := n - 1)

/-- Every observation of a sequence-model state is its corresponding term. -/
theorem system_observation (a : shiftSpan s.coeff) :
    s.system.observation a = (a : ℤ → ℝ) := by
  ext n
  change (s.system.X ^ n) a 0 = a n
  simpa using s.system_X_zpow_apply a n 0

theorem system_observable : s.system.invisible = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  apply Subtype.ext
  have h : s.system.observation a = 0 := ha
  rwa [s.system_observation] at h

theorem system_reachable : s.system.reachable = ⊤ := by
  have hspan : shiftSpan s.coeff ≤ s.system.reachable.map (shiftSpan s.coeff).subtype := by
    apply Submodule.span_le.mpr
    rintro a ⟨k, rfl⟩
    refine ⟨(s.system.X ^ k) s.system.e,
      Observation.zpow_e_mem_reachable s.system.X s.system.e k, ?_⟩
    funext n
    exact s.system_X_zpow_apply s.system.e k n
  apply top_unique
  intro a ha
  obtain ⟨v, hv, heq⟩ := hspan a.property
  have hva : v = a := Subtype.ext heq
  exact hva ▸ hv

/-- The distinguished sequence is exactly the prescribed input sequence. -/
theorem system_response : s.system.observation s.system.e = s.coeff :=
  s.system_observation s.system.e

/-- The explicit rank-one action on the sequence span. -/
theorem system_U_apply (a : shiftSpan s.coeff) (n : ℤ) :
    s.system.U a n = a n - (a (-1) + a 0) * s.coeff n := by
  rw [s.system.U_apply]
  change a n + s.system.φ a * s.coeff n = _
  rw [HGM.RankOneSystem.φ_apply]
  change a n + -(a 0 + a (-1)) * s.coeff n = _
  ring

end Sequence

end HGM.Reversible
