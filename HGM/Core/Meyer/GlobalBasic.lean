import HGM.Core.Meyer.Representation
import HGM.Core.Meyer.OddLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin

/-!
# Algebraic and local glue for the rational four- and five-variable argument

This file proves coefficient transport, the representation/isotropy bridge,
and the good-prime and real-place inputs. It contains no rational
local-to-global assumption or conclusion.
-/

namespace HGM.Core.Meyer

open scoped BigOperators

variable {K L : Type*} [Field K] [Field L]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem diagonal_map (f : K →+* L) (a x : ι → K) :
    diagonal (fun i => f (a i)) (fun i => f (x i)) = f (diagonal a x) := by
  simp [diagonal, map_sum, map_mul, map_pow]

theorem represents_map (f : K →+* L) (a : ι → K) (t : K)
    (h : Represents a t) : Represents (fun i => f (a i)) (f t) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨fun i => f (x i), (diagonal_map f a x).trans (congrArg f hx)⟩

theorem isotropic_map (f : K →+* L) (a : ι → K) (h : Isotropic a) :
    Isotropic (fun i => f (a i)) := by
  obtain ⟨x, hx, hzero⟩ := h
  refine ⟨fun i => f (x i), ?_, ?_⟩
  · intro hz
    apply hx
    funext i
    apply f.injective
    simpa only [map_zero, Pi.zero_apply] using congrFun hz i
  · rw [diagonal_map, hzero, map_zero]

theorem diagonal_reindex (e : ι ≃ κ) (a x : κ → K) :
    diagonal (fun i => a (e i)) (fun i => x (e i)) = diagonal a x := by
  exact e.sum_comp (fun j => a j * x j ^ 2)

theorem isotropic_reindex_iff (e : ι ≃ κ) (a : κ → K) :
    Isotropic (fun i => a (e i)) ↔ Isotropic a := by
  constructor
  · rintro ⟨x, hx, hz⟩
    refine ⟨fun j => x (e.symm j), ?_, ?_⟩
    · intro he
      apply hx
      funext i
      simpa using congrFun he (e i)
    · simpa using (diagonal_reindex e.symm (fun i => a (e i)) x).trans hz
  · rintro ⟨x, hx, hz⟩
    refine ⟨fun i => x (e i), ?_, (diagonal_reindex e a x).trans hz⟩
    intro he
    apply hx
    funext j
    simpa using congrFun he (e.symm j)

theorem diagonal_smul_vector (a x : ι → K) (r : K) :
    diagonal a (r • x) = diagonal a x * r ^ 2 := by
  simp only [diagonal, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem represents_mul_sq (a : ι → K) (t r : K) (h : Represents a t) :
    Represents a (t * r ^ 2) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨r • x, by rw [diagonal_smul_vector, hx]⟩

/-- Adjoin the coefficient `-t` to turn representation of `t` into isotropy. -/
def augmented (a : ι → K) (t : K) : Unit ⊕ ι → K :=
  Sum.elim (fun _ => -t) a

theorem diagonal_augmented (a : ι → K) (t : K) (x : Unit ⊕ ι → K) :
    diagonal (augmented a t) x =
      -t * x (.inl ()) ^ 2 + diagonal a (fun i => x (.inr i)) := by
  simp [diagonal, augmented, Fintype.sum_sum_type]

omit [Fintype ι] in
theorem augmented_ne_zero (a : ι → K) (t : K) (ha : ∀ i, a i ≠ 0)
    (ht : t ≠ 0) : ∀ i, augmented a t i ≠ 0 := by
  intro i
  cases i with
  | inl u => exact neg_ne_zero.mpr ht
  | inr i => exact ha i

theorem isotropic_augmented_of_represents (a : ι → K) (t : K)
    (h : Represents a t) : Isotropic (augmented a t) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨Sum.elim (fun _ => 1) x, ?_, ?_⟩
  · intro hz
    have := congrFun hz (.inl ())
    exact one_ne_zero this
  · rw [diagonal_augmented]
    change -t * 1 ^ 2 + diagonal a x = 0
    rw [hx]
    ring

/-- The leading coordinate may vanish: in that case the original form is
isotropic and its proved algebraic universality supplies the value. -/
theorem represents_of_isotropic_augmented [NeZero (2 : K)]
    (a : ι → K) (t : K) (ha : ∀ i, a i ≠ 0)
    (h : Isotropic (augmented a t)) : Represents a t := by
  obtain ⟨x, hx, hz⟩ := h
  rw [diagonal_augmented] at hz
  by_cases hlead : x (.inl ()) = 0
  · have htail : (fun i => x (.inr i)) ≠ 0 := by
      intro htail
      apply hx
      funext i
      cases i with
      | inl u => simpa using hlead
      | inr i => exact congrFun htail i
    apply represents_of_isotropic a ha ⟨_, htail, ?_⟩ t
    simpa [hlead] using hz
  · refine ⟨fun i => x (.inr i) / x (.inl ()), ?_⟩
    have htail : diagonal a (fun i => x (.inr i)) = t * x (.inl ()) ^ 2 := by
      linear_combination hz
    calc
      diagonal a (fun i => x (.inr i) / x (.inl ())) =
          diagonal a (fun i => x (.inr i)) / x (.inl ()) ^ 2 := by
        simp only [diagonal, div_pow, mul_div_assoc, Finset.sum_div]
      _ = t := by rw [htail]; exact mul_div_cancel_right₀ t (pow_ne_zero _ hlead)

theorem represents_iff_isotropic_augmented [NeZero (2 : K)]
    (a : ι → K) (t : K) (ha : ∀ i, a i ≠ 0) :
    Represents a t ↔ Isotropic (augmented a t) :=
  ⟨isotropic_augmented_of_represents a t,
    represents_of_isotropic_augmented a t ha⟩

omit [Fintype ι] in
theorem augmented_map (f : K →+* L) (a : ι → K) (t : K) :
    (fun i => f (augmented a t i)) =
      augmented (fun i => f (a i)) (f t) := by
  funext i
  cases i <;> simp [augmented]

omit [Fintype ι] [Fintype κ] in
theorem difference_map (f : K →+* L) (a : ι → K) (b : κ → K) :
    (fun i => f (difference a b i)) =
      difference (fun i => f (a i)) (fun i => f (b i)) := by
  funext i
  cases i <;> simp [difference]

/-- A positive coefficient represents every nonnegative real number. -/
theorem represents_real_of_positive_coefficient (a : ι → ℝ)
    (ha : ∃ i, 0 < a i) (t : ℝ) (ht : 0 ≤ t) : Represents a t := by
  classical
  obtain ⟨i, hi⟩ := ha
  refine ⟨Pi.single i (Real.sqrt (t / a i)), ?_⟩
  have heval (r : ℝ) : diagonal a (Pi.single i r) = a i * r ^ 2 := by
    simp [diagonal, Pi.single_apply]
  rw [heval, Real.sq_sqrt (div_nonneg ht hi.le)]
  exact mul_div_cancel₀ t hi.ne'

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- Three norm-one coefficients suffice for actual odd-prime isotropy,
on an arbitrary finite coordinate type. -/
theorem isotropic_padic_of_norm_eq_one (hodd : p ≠ 2) (a : ι → ℚ_[p])
    (hcard : 3 ≤ Fintype.card ι) (ha : ∀ i, ‖a i‖ = 1) : Isotropic a := by
  classical
  have hc : 2 < (Finset.univ : Finset ι).card := by
    simpa only [Finset.card_univ] using lt_of_lt_of_le (by decide : 2 < 3) hcard
  obtain ⟨i, j, k, _, _, _, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hc
  let b : ι → ℤ_[p] := fun l => ⟨a l, (ha l).le⟩
  have hb (l : ι) : IsUnit (b l) := PadicInt.isUnit_iff.mpr (ha l)
  obtain ⟨x, hx, hz⟩ :=
    HGM.Core.MeyerOddLocal.integral_diagonal_isotropic_of_three_units
      hodd b i j k hij hik hjk (hb i) (hb j) (hb k)
  refine ⟨fun l => (x l : ℚ_[p]), ?_, ?_⟩
  · intro he
    apply hx
    funext l
    exact PadicInt.coe_eq_zero.mp (congrFun he l)
  · have he := congrArg (PadicInt.Coe.ringHom (p := p)) hz
    simpa only [map_sum, map_mul, map_pow, map_zero] using he

/-- Away from the bad primes and the selected prime, both binary and
ternary subforms represent the selected norm-one value. -/
theorem represents_padic_of_norm_eq_one (hodd : p ≠ 2) (a : ι → ℚ_[p])
    (hcard : 2 ≤ Fintype.card ι) (ha : ∀ i, ‖a i‖ = 1)
    (t : ℚ_[p]) (ht : ‖t‖ = 1) : Represents a t := by
  apply represents_of_isotropic_augmented a t
    (fun i => norm_ne_zero_iff.mp (by rw [ha i]; exact one_ne_zero))
  apply isotropic_padic_of_norm_eq_one hodd (augmented a t)
  · simpa only [Fintype.card_sum, Fintype.card_unit] using Nat.add_le_add_left hcard 1
  · intro i
    cases i with
    | inl u => simpa [augmented] using ht
    | inr i => exact ha i

end Padic

end HGM.Core.Meyer
