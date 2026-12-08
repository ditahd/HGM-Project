import HGM.Extras.MinusArcs.Angles
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic

/-!
# Folding on the minus angle set

The finite convolution and coefficient calculation in the minus-arc flag construction, Lemma
`folding`, specialized to the even period `2N` needed by the minus floor.
All kernels below are actual finitely supported functions on the integers.
-/

noncomputable section
namespace HGM.Dwork

open scoped BigOperators

/-- The real Fourier transform of an even kernel supported in `(-N,N)`. -/
def kernelFourier (N : ℤ) (η : ℤ → ℝ) (θ : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioo (-N) N, η d * Real.cos ((d : ℝ) * θ)

/-- The coefficient after the three possible signed folds. -/
def foldingCoeff (N n : ℤ) (η : ℤ → ℝ) (l : ℤ) : ℝ :=
  η (l - n) - η (l + n) - η (2 * N - l - n)

/-- Even kernels whose values decrease separately on the two parity classes.
The support bound is exactly the manuscript's `2R < 2N`. -/
structure FoldableKernel (N : ℤ) (η : ℤ → ℝ) : Prop where
  even : ∀ d, η (-d) = η d
  nonneg : ∀ d, 0 ≤ η d
  antitone_parity : ∀ a b : ℤ, 0 ≤ a → a ≤ b → Even (b - a) → η b ≤ η a
  support : ∀ d : ℤ, N ≤ |d| → η d = 0

/-- At these roots, the sine sequence has period `2N` and changes sign after `N`. -/
def MinusRoot (N : ℤ) (θ : ℝ) : Prop :=
  Real.sin ((N : ℝ) * θ) = 0 ∧ Real.cos ((N : ℝ) * θ) = -1

/-- A positive expansion in `U_1,...,U_(N-1)` at every minus root in `(0,π)`. -/
def FoldingExpansion (N : ℤ) (H : ℝ → ℝ) : Prop :=
  ∃ c : ℤ → ℝ, (∀ l ∈ Finset.Ioo (0 : ℤ) N, 0 ≤ c l) ∧
    ∀ θ, (0 < θ ∧ θ < Real.pi) → MinusRoot N θ →
      H θ = ∑ l ∈ Finset.Ioo (0 : ℤ) N, c l * U l θ

theorem cos_mul_U (d n : ℤ) (θ : ℝ) :
    2 * Real.cos ((d : ℝ) * θ) * U n θ = U (n + d) θ + U (n - d) θ := by
  unfold U
  push_cast
  rw [show ((n : ℝ) + (d : ℝ)) * θ = (n : ℝ) * θ + (d : ℝ) * θ by ring,
    show ((n : ℝ) - (d : ℝ)) * θ = (n : ℝ) * θ - (d : ℝ) * θ by ring,
    ← add_div, sin_add_step]
  ring

theorem U_add_N {N : ℤ} {θ : ℝ} (h : MinusRoot N θ) (n : ℤ) :
    U (N + n) θ = -U n θ := by
  unfold U
  push_cast
  rw [add_mul, Real.sin_add, h.1, h.2]
  ring

theorem U_N {N : ℤ} {θ : ℝ} (h : MinusRoot N θ) : U N θ = 0 := by
  simp [U, h.1]

theorem U_two_N_sub {N : ℤ} {θ : ℝ} (h : MinusRoot N θ) (n : ℤ) :
    U (2 * N - n) θ = -U n θ := by
  have h₁ := U_add_N h (N - n)
  have h₂ := U_add_N h (-n)
  rw [show N + (N - n) = 2 * N - n by ring] at h₁
  rw [show N + -n = N - n by ring, U_neg] at h₂
  rw [h₁, h₂]
  ring

private theorem sum_neg_interval (N : ℤ) (f : ℤ → ℝ) :
    (∑ i ∈ Finset.Ioo (-N) 0, f i) = ∑ l ∈ Finset.Ioo (0 : ℤ) N, f (-l) := by
  apply Finset.sum_bij (fun i _ => -i)
  · intro i hi
    simp only [Finset.mem_Ioo] at hi ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro j hj
    refine ⟨-j, ?_, by simp⟩
    simp only [Finset.mem_Ioo] at hj ⊢
    omega
  · intro i hi
    simp

private theorem sum_upper_interval (N : ℤ) (f : ℤ → ℝ) :
    (∑ i ∈ Finset.Ioo N (2 * N), f i) =
      ∑ l ∈ Finset.Ioo (0 : ℤ) N, f (2 * N - l) := by
  apply Finset.sum_bij (fun i _ => 2 * N - i)
  · intro i hi
    simp only [Finset.mem_Ioo] at hi ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro j hj
    refine ⟨2 * N - j, ?_, by omega⟩
    simp only [Finset.mem_Ioo] at hj ⊢
    omega
  · intro i hi
    congr 1
    ring

private theorem sum_three_intervals {N : ℤ} (hN : 0 < N) (f : ℤ → ℝ)
    (h0 : f 0 = 0) (hmid : f N = 0) :
    (∑ i ∈ Finset.Ioo (-N) (2 * N), f i) =
      ∑ l ∈ Finset.Ioo (0 : ℤ) N, (f l + f (-l) + f (2 * N - l)) := by
  have hd₁ : Disjoint (Finset.Ioo (-N) (0 : ℤ)) (Finset.Ioo 0 N) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_Ioo] at hi hj
    omega
  have hd₂ : Disjoint (Finset.Ioo (-N) (0 : ℤ) ∪ Finset.Ioo 0 N)
      (Finset.Ioo N (2 * N)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_union, Finset.mem_Ioo] at hi hj
    rcases hi with hi | hi <;> omega
  have hs : Finset.Ioo (-N) (2 * N) = insert 0 (insert N
      ((Finset.Ioo (-N) 0 ∪ Finset.Ioo 0 N) ∪ Finset.Ioo N (2 * N))) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union]
    omega
  have h0s : (0 : ℤ) ∉ insert N
      ((Finset.Ioo (-N) 0 ∪ Finset.Ioo 0 N) ∪ Finset.Ioo N (2 * N)) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hNs : N ∉ ((Finset.Ioo (-N) 0 ∪ Finset.Ioo 0 N) ∪
      Finset.Ioo N (2 * N)) := by
    simp only [Finset.mem_union, Finset.mem_Ioo]
    omega
  rw [hs, Finset.sum_insert h0s, Finset.sum_insert hNs, h0, hmid,
    zero_add, zero_add, Finset.sum_union hd₂, Finset.sum_union hd₁,
    sum_neg_interval, sum_upper_interval]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- The even-kernel convolution identity, with no positivity assumption. -/
theorem kernel_identity (N n : ℤ) (η : ℤ → ℝ) (heven : ∀ d, η (-d) = η d)
    (θ : ℝ) :
    kernelFourier N η θ * U n θ =
      ∑ d ∈ Finset.Ioo (-N) N, η d * U (n + d) θ := by
  have hs : (∑ d ∈ Finset.Ioo (-N) N, η d * U (n - d) θ) =
      ∑ d ∈ Finset.Ioo (-N) N, η d * U (n + d) θ := by
    apply Finset.sum_bij (fun d _ => -d)
    · intro d hd
      simp only [Finset.mem_Ioo] at hd ⊢
      omega
    · intro d hd e he hde
      omega
    · intro d hd
      refine ⟨-d, ?_, by simp⟩
      simp only [Finset.mem_Ioo] at hd ⊢
      omega
    · intro d hd
      rw [heven]
      congr 2
  have hm : 2 * (kernelFourier N η θ * U n θ) =
      (∑ d ∈ Finset.Ioo (-N) N, η d * U (n + d) θ) +
      ∑ d ∈ Finset.Ioo (-N) N, η d * U (n - d) θ := by
    unfold kernelFourier
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    calc
      _ = η d * (2 * Real.cos ((d : ℝ) * θ) * U n θ) := by ring
      _ = _ := by rw [cos_mul_U]; ring
  rw [hs] at hm
  linarith

/-- Exact three-term folding at all the minus roots. -/
theorem kernel_folding {N n : ℤ} (hn : 0 < n ∧ n < N) (η : ℤ → ℝ)
    (heven : ∀ d, η (-d) = η d)
    (hsupport : ∀ d : ℤ, N ≤ |d| → η d = 0)
    {θ : ℝ} (hθ : MinusRoot N θ) :
    kernelFourier N η θ * U n θ =
      ∑ l ∈ Finset.Ioo (0 : ℤ) N, foldingCoeff N n η l * U l θ := by
  rw [kernel_identity N n η heven]
  have ht : (∑ d ∈ Finset.Ioo (-N) N, η d * U (n + d) θ) =
      ∑ i ∈ Finset.Ioo (-N) (2 * N), η (i - n) * U i θ := by
    refine Finset.sum_bij_ne_zero (fun d _ _ => n + d) ?_ ?_ ?_ ?_
    · intro d hd hd0
      simp only [Finset.mem_Ioo] at hd ⊢
      omega
    · intro d hd hd0 e he he0 hde
      dsimp at hde
      omega
    · intro i hi hi0
      have hei : η (i - n) ≠ 0 := (mul_ne_zero_iff.mp hi0).1
      have hlt : |i - n| < N := by
        by_contra h
        exact hei (hsupport (i - n) (by omega))
      refine ⟨i - n, ?_, ?_, by dsimp; omega⟩
      · simp only [Finset.mem_Ioo]
        have := neg_abs_le (i - n)
        have := le_abs_self (i - n)
        omega
      · simpa only [show n + (i - n) = i by ring] using hi0
    · intro d hd hd0
      simp
  rw [ht, sum_three_intervals (by omega) _ (by simp) (by simp [U_N hθ])]
  apply Finset.sum_congr rfl
  intro l hl
  rw [U_neg, U_two_N_sub hθ]
  have he : η (-l - n) = η (l + n) := by
    rw [show -l - n = -(l + n) by ring, heven]
  rw [he]
  unfold foldingCoeff
  ring

private theorem kernel_abs {N : ℤ} {η : ℤ → ℝ} (h : FoldableKernel N η) (d : ℤ) :
    η |d| = η d := by
  by_cases hd : 0 ≤ d
  · simp [abs_of_nonneg hd]
  · rw [abs_of_neg (by omega), h.even]

/-- The corrections cannot both occur, and each is bounded by the leading term. -/
theorem foldingCoeff_bounds {N n l : ℤ} {η : ℤ → ℝ}
    (hη : FoldableKernel N η) (hn : 0 < n ∧ n < N) (hl : 0 < l ∧ l < N) :
    0 ≤ foldingCoeff N n η l ∧ foldingCoeff N n η l ≤ η (l - n) := by
  have ha : η (l + n) ≤ η (l - n) := by
    rw [← kernel_abs hη (l - n)]
    apply hη.antitone_parity _ _ (abs_nonneg _)
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · by_cases hh : n ≤ l
      · rw [abs_of_nonneg (by omega)]
        exact ⟨n, by ring⟩
      · rw [abs_of_neg (by omega)]
        exact ⟨l, by ring⟩
  have hb : η (2 * N - l - n) ≤ η (l - n) := by
    rw [← kernel_abs hη (l - n)]
    apply hη.antitone_parity _ _ (abs_nonneg _)
    · exact abs_le.mpr ⟨by omega, by omega⟩
    · by_cases hh : n ≤ l
      · rw [abs_of_nonneg (by omega)]
        exact ⟨N - l, by ring⟩
      · rw [abs_of_neg (by omega)]
        exact ⟨N - n, by ring⟩
  have hz : η (l + n) = 0 ∨ η (2 * N - l - n) = 0 := by
    by_cases hh : N ≤ l + n
    · exact Or.inl (hη.support _ (hh.trans (le_abs_self _)))
    · exact Or.inr (hη.support _ ((by omega : N ≤ 2 * N - l - n).trans (le_abs_self _)))
  have hpos₁ := hη.nonneg (l + n)
  have hpos₂ := hη.nonneg (2 * N - l - n)
  unfold foldingCoeff
  rcases hz with hz | hz <;> rw [hz] <;> constructor <;> linarith

/-- Folding gives a positive expansion for every foldable kernel. -/
theorem foldable_kernel_expansion {N n : ℤ} {η : ℤ → ℝ}
    (hη : FoldableKernel N η) (hn : 0 < n ∧ n < N) :
    FoldingExpansion N (fun θ => kernelFourier N η θ * U n θ) := by
  refine ⟨foldingCoeff N n η, ?_, ?_⟩
  · intro l hl
    exact (foldingCoeff_bounds hη hn (Finset.mem_Ioo.mp hl)).1
  · intro θ hangle hθ
    exact kernel_folding hn η hη.even hη.support hθ

/-- The two parity kernels of the Chebyshev functions, including `U_0 = 0`. -/
def uKernel (a : ℕ) (d : ℤ) : ℝ :=
  if |d| < (a : ℤ) ∧ (d + (a : ℤ) - 1) % 2 = 0 then 1 else 0

/-- The consecutive interval kernel of `D_b`. -/
def dKernel (b : ℕ) (d : ℤ) : ℝ := if |d| ≤ (b : ℤ) then 1 else 0

theorem uKernel_foldable {N : ℤ} (a : ℕ) (ha : (a : ℤ) ≤ N) :
    FoldableKernel N (uKernel a) := by
  constructor
  · intro d
    unfold uKernel
    have hp : (-d + (a : ℤ) - 1) % 2 = 0 ↔ (d + (a : ℤ) - 1) % 2 = 0 := by omega
    simp only [abs_neg, hp]
  · intro d
    unfold uKernel
    split_ifs <;> norm_num
  · intro x y hx hxy hpar
    rcases hpar with ⟨k, hk⟩
    unfold uKernel
    split_ifs with hy hz <;> try norm_num
    exfalso
    simp only [abs_of_nonneg hx, abs_of_nonneg (by omega : 0 ≤ y)] at *
    omega
  · intro d hd
    unfold uKernel
    rw [if_neg]
    omega

theorem dKernel_foldable {N : ℤ} (b : ℕ) (hb : (b : ℤ) < N) :
    FoldableKernel N (dKernel b) := by
  constructor
  · intro d
    simp [dKernel]
  · intro d
    unfold dKernel
    split_ifs <;> norm_num
  · intro x y hx hxy hpar
    unfold dKernel
    split_ifs with hy hz <;> try norm_num
    exfalso
    simp only [abs_of_nonneg hx, abs_of_nonneg (by omega : 0 ≤ y)] at *
    omega
  · intro d hd
    unfold dKernel
    rw [if_neg]
    omega

theorem dKernel_eq_add (b : ℕ) (d : ℤ) :
    dKernel b d = uKernel b d + uKernel (b + 1) d := by
  unfold dKernel uKernel
  push_cast
  by_cases hd : 0 ≤ d
  · simp only [abs_of_nonneg hd]
    split_ifs <;> norm_num <;> omega
  · simp only [abs_of_neg (by omega : d < 0)]
    split_ifs <;> norm_num <;> omega

/-- The exact finite Fourier sum of the `U_a` kernel. -/
theorem uKernel_fourier_sum {N : ℤ} (a : ℕ) (ha : (a : ℤ) ≤ N) (θ : ℝ) :
    kernelFourier N (uKernel a) θ =
      ∑ i ∈ Finset.range a, Real.cos (((1 - (a : ℤ) + 2 * (i : ℤ) : ℤ) : ℝ) * θ) := by
  symm
  unfold kernelFourier
  refine Finset.sum_bij_ne_zero (fun i _ _ => 1 - (a : ℤ) + 2 * (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi hi0
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioo]
    omega
  · intro i hi hi0 j hj hj0 hij
    dsimp at hij
    omega
  · intro d hd hd0
    have hu : uKernel a d ≠ 0 := (mul_ne_zero_iff.mp hd0).1
    have hc : |d| < (a : ℤ) ∧ (d + (a : ℤ) - 1) % 2 = 0 := by
      by_contra hh
      rw [uKernel, if_neg hh] at hu
      exact hu rfl
    have hdd := abs_lt.mp hc.1
    refine ⟨((d + (a : ℤ) - 1) / 2).toNat, ?_, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · have he : 1 - (a : ℤ) + 2 *
          (↑((d + (a : ℤ) - 1) / 2).toNat : ℤ) = d := by omega
      simpa only [he] using (mul_ne_zero_iff.mp hd0).2
    · dsimp
      omega
  · intro i hi hi0
    have hi' := Finset.mem_range.mp hi
    have hc : |1 - (a : ℤ) + 2 * (i : ℤ)| < (a : ℤ) ∧
        (1 - (a : ℤ) + 2 * (i : ℤ) + (a : ℤ) - 1) % 2 = 0 := by
      exact ⟨abs_lt.mpr ⟨by omega, by omega⟩, by omega⟩
    simp [uKernel, hc]

private theorem cos_sum_sine (a : ℕ) (θ : ℝ) :
    Real.sin θ *
      (∑ i ∈ Finset.range a, Real.cos (((1 - (a : ℤ) + 2 * (i : ℤ) : ℤ) : ℝ) * θ)) =
        Real.sin ((a : ℝ) * θ) := by
  have hi (i : ℕ) :
      2 * Real.sin θ * Real.cos (((1 - (a : ℤ) + 2 * (i : ℤ) : ℤ) : ℝ) * θ) =
        Real.sin ((2 * ((i : ℝ) + 1) - (a : ℝ)) * θ) -
        Real.sin ((2 * (i : ℝ) - (a : ℝ)) * θ) := by
    push_cast
    rw [show (2 * ((i : ℝ) + 1) - (a : ℝ)) * θ =
        ((1 - (a : ℝ) + 2 * (i : ℝ)) * θ) + θ by ring,
      show (2 * (i : ℝ) - (a : ℝ)) * θ =
        ((1 - (a : ℝ) + 2 * (i : ℝ)) * θ) - θ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hs : 2 * (Real.sin θ *
      (∑ i ∈ Finset.range a, Real.cos (((1 - (a : ℤ) + 2 * (i : ℤ) : ℤ) : ℝ) * θ))) =
      ∑ i ∈ Finset.range a,
        (Real.sin ((2 * ((i : ℝ) + 1) - (a : ℝ)) * θ) -
          Real.sin ((2 * (i : ℝ) - (a : ℝ)) * θ)) := by
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  have ht : (∑ i ∈ Finset.range a,
      (Real.sin ((2 * ((i : ℝ) + 1) - (a : ℝ)) * θ) -
        Real.sin ((2 * (i : ℝ) - (a : ℝ)) * θ))) =
      Real.sin ((a : ℝ) * θ) - Real.sin (-((a : ℝ) * θ)) := by
    convert Finset.sum_range_sub (fun i : ℕ => Real.sin ((2 * (i : ℝ) - (a : ℝ)) * θ)) a using 1
    · simp only [Nat.cast_add, Nat.cast_one]
    · congr 2 <;> ring
  rw [ht, Real.sin_neg] at hs
  linarith

theorem uKernel_fourier {N : ℤ} (a : ℕ) (ha : (a : ℤ) ≤ N)
    {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    kernelFourier N (uKernel a) θ = U (a : ℤ) θ := by
  rw [uKernel_fourier_sum a ha]
  apply (eq_div_iff (sin_pos_of_angle hθ).ne').mpr
  simpa [mul_comm, U] using cos_sum_sine a θ

theorem kernelFourier_add (N : ℤ) (η ξ : ℤ → ℝ) (θ : ℝ) :
    kernelFourier N (fun d => η d + ξ d) θ =
      kernelFourier N η θ + kernelFourier N ξ θ := by
  simp [kernelFourier, add_mul, Finset.sum_add_distrib]

theorem dKernel_fourier {N : ℤ} (b : ℕ) (hb : (b : ℤ) < N)
    {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    kernelFourier N (dKernel b) θ = D (b : ℤ) θ := by
  have he : dKernel b = fun d => uKernel b d + uKernel (b + 1) d := by
    funext d
    exact dKernel_eq_add b d
  rw [he, kernelFourier_add, uKernel_fourier b (by omega) hθ,
    uKernel_fourier (b + 1) (by omega) hθ, D_eq_U_add_U_succ _ hθ]
  simp

/-- Folding coefficients are linear in the kernel. -/
theorem foldingCoeff_add (N n : ℤ) (η ξ : ℤ → ℝ) (l : ℤ) :
    foldingCoeff N n (fun d => η d + ξ d) l =
      foldingCoeff N n η l + foldingCoeff N n ξ l := by
  unfold foldingCoeff
  ring

/-- The exact Chebyshev fusion coefficients, before simplifying them to `0` or `1`. -/
def uFusionCoeff (N : ℤ) (a : ℕ) (n l : ℤ) : ℝ :=
  foldingCoeff N n (uKernel a) l

/-- The exact interval-kernel fusion coefficients for `D_b U_n`. -/
def dFusionCoeff (N : ℤ) (b : ℕ) (n l : ℤ) : ℝ :=
  foldingCoeff N n (dKernel b) l

theorem uFusionCoeff_bounds {N n l : ℤ} (a : ℕ) (ha : (a : ℤ) ≤ N)
    (hn : 0 < n ∧ n < N) (hl : 0 < l ∧ l < N) :
    0 ≤ uFusionCoeff N a n l ∧ uFusionCoeff N a n l ≤ 1 := by
  have h := foldingCoeff_bounds (uKernel_foldable a ha) hn hl
  refine ⟨h.1, h.2.trans ?_⟩
  unfold uKernel
  split_ifs <;> norm_num

theorem dFusionCoeff_bounds {N n l : ℤ} (b : ℕ) (hb : (b : ℤ) < N)
    (hn : 0 < n ∧ n < N) (hl : 0 < l ∧ l < N) :
    0 ≤ dFusionCoeff N b n l ∧ dFusionCoeff N b n l ≤ 1 := by
  have h := foldingCoeff_bounds (dKernel_foldable b hb) hn hl
  refine ⟨h.1, h.2.trans ?_⟩
  unfold dKernel
  split_ifs <;> norm_num

/-- The two neighboring `U` kernels partition the `D` kernel. -/
theorem dFusionCoeff_eq_add (N : ℤ) (b : ℕ) (n l : ℤ) :
    dFusionCoeff N b n l = uFusionCoeff N b n l + uFusionCoeff N (b + 1) n l := by
  unfold dFusionCoeff uFusionCoeff
  have he : dKernel b = fun d => uKernel b d + uKernel (b + 1) d := by
    funext d
    exact dKernel_eq_add b d
  rw [he, foldingCoeff_add]

/-- Coefficient dominance needed for the paired fusion comparison. -/
theorem paired_fusion_coefficients {N n l : ℤ} (b : ℕ) (hb : (b : ℤ) < N)
    (hn : 0 < n ∧ n < N) (hl : 0 < l ∧ l < N) :
    0 ≤ uFusionCoeff N b n l ∧
      uFusionCoeff N b n l ≤ dFusionCoeff N b n l ∧
      0 ≤ uFusionCoeff N (b + 1) n l ∧
      uFusionCoeff N (b + 1) n l ≤ dFusionCoeff N b n l := by
  have h₁ := (uFusionCoeff_bounds b (by omega : (b : ℤ) ≤ N) hn hl).1
  have h₂ := (uFusionCoeff_bounds (b + 1) (by omega : ((b + 1 : ℕ) : ℤ) ≤ N) hn hl).1
  rw [dFusionCoeff_eq_add]
  exact ⟨h₁, by linarith, h₂, by linarith⟩

/-- The full minus fusion formula for the actual trigonometric functions. -/
theorem U_product_folding {N n : ℤ} (a : ℕ) (ha : (a : ℤ) ≤ N)
    (hn : 0 < n ∧ n < N) {θ : ℝ} (hangle : 0 < θ ∧ θ < Real.pi)
    (hθ : MinusRoot N θ) :
    U (a : ℤ) θ * U n θ =
      ∑ l ∈ Finset.Ioo (0 : ℤ) N, uFusionCoeff N a n l * U l θ := by
  rw [← uKernel_fourier a ha hangle]
  exact kernel_folding hn _ (uKernel_foldable a ha).even (uKernel_foldable a ha).support hθ

/-- The full interval-kernel fusion formula for the actual trigonometric functions. -/
theorem D_product_folding {N n : ℤ} (b : ℕ) (hb : (b : ℤ) < N)
    (hn : 0 < n ∧ n < N) {θ : ℝ} (hangle : 0 < θ ∧ θ < Real.pi)
    (hθ : MinusRoot N θ) :
    D (b : ℤ) θ * U n θ =
      ∑ l ∈ Finset.Ioo (0 : ℤ) N, dFusionCoeff N b n l * U l θ := by
  rw [← dKernel_fourier b hb hangle]
  exact kernel_folding hn _ (dKernel_foldable b hb).even (dKernel_foldable b hb).support hθ

theorem U_product_expansion {N n : ℤ} (a : ℕ) (ha : (a : ℤ) ≤ N)
    (hn : 0 < n ∧ n < N) :
    FoldingExpansion N (fun θ => U (a : ℤ) θ * U n θ) := by
  refine ⟨uFusionCoeff N a n, ?_, ?_⟩
  · intro l hl
    exact (uFusionCoeff_bounds a ha hn (Finset.mem_Ioo.mp hl)).1
  · intro θ hangle hθ
    exact U_product_folding a ha hn hangle hθ

theorem D_product_expansion {N n : ℤ} (b : ℕ) (hb : (b : ℤ) < N)
    (hn : 0 < n ∧ n < N) :
    FoldingExpansion N (fun θ => D (b : ℤ) θ * U n θ) := by
  refine ⟨dFusionCoeff N b n, ?_, ?_⟩
  · intro l hl
    exact (dFusionCoeff_bounds b hb hn (Finset.mem_Ioo.mp hl)).1
  · intro θ hangle hθ
    exact D_product_folding b hb hn hangle hθ

/-- Fusion commutes with the manuscript's actual partial-fraction averages. -/
theorem average_of_folding {N : ℤ} {H : ℝ → ℝ} {c : ℤ → ℝ} (T : Finset ℝ)
    (hT : ∀ θ ∈ T, (0 < θ ∧ θ < Real.pi) ∧ MinusRoot N θ)
    (hH : ∀ θ, (0 < θ ∧ θ < Real.pi) → MinusRoot N θ →
      H θ = ∑ l ∈ Finset.Ioo (0 : ℤ) N, c l * U l θ) :
    average T H = ∑ l ∈ Finset.Ioo (0 : ℤ) N, c l * average T (U l) := by
  unfold average
  calc
    _ = ∑ θ ∈ T, epsilon T θ *
        (∑ l ∈ Finset.Ioo (0 : ℤ) N, c l * U l θ) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      rw [hH θ (hT θ hθ).1 (hT θ hθ).2]
    _ = ∑ l ∈ Finset.Ioo (0 : ℤ) N, ∑ θ ∈ T, epsilon T θ * (c l * U l θ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro θ hθ
      ring

/-- Any positive folding expansion has a nonnegative average whenever the basis does. -/
theorem FoldingExpansion.average_nonneg {N : ℤ} {H : ℝ → ℝ}
    (hH : FoldingExpansion N H) (T : Finset ℝ)
    (hT : ∀ θ ∈ T, (0 < θ ∧ θ < Real.pi) ∧ MinusRoot N θ)
    (hU : ∀ l ∈ Finset.Ioo (0 : ℤ) N, 0 ≤ average T (U l)) :
    0 ≤ average T H := by
  obtain ⟨c, hc, hH⟩ := hH
  rw [average_of_folding T hT hH]
  exact Finset.sum_nonneg fun l hl => mul_nonneg (hc l hl) (hU l hl)

/-- The other new generators are obtained from the interval kernel of radius one. -/
theorem w_sub_one_product_expansion {N n : ℤ} (hN : 1 < N)
    (hn : 0 < n ∧ n < N) :
    FoldingExpansion N (fun θ => (w θ - 1) * U n θ) := by
  refine ⟨dFusionCoeff N 1 n, ?_, ?_⟩
  · intro l hl
    exact (dFusionCoeff_bounds 1 (by simpa using hN) hn (Finset.mem_Ioo.mp hl)).1
  · intro θ hangle hθ
    change (w θ - 1) * U n θ = _
    have hd : D 1 θ = w θ - 1 := by
      rw [D_eq_U_add_U_succ 1 hangle, U_one hangle]
      change 1 + U 2 θ = w θ - 1
      have hr := U_recurrence 1 θ
      norm_num only [Int.reduceAdd, Int.reduceSub, U_zero] at hr
      rw [U_one hangle] at hr
      linarith
    rw [← hd]
    exact D_product_folding 1 (by simpa using hN) hn hangle hθ

/-- Positive folded functions remain positive after multiplication by a basis function. -/
theorem FoldingExpansion.mul_U {N n : ℤ} {H : ℝ → ℝ}
    (hH : FoldingExpansion N H) (hn : 0 < n ∧ n < N) :
    FoldingExpansion N (fun θ => H θ * U n θ) := by
  obtain ⟨c, hc, hH⟩ := hH
  refine ⟨fun l => ∑ a ∈ Finset.Ioo (0 : ℤ) N,
    c a * uFusionCoeff N a.toNat n l, ?_, ?_⟩
  · intro l hl
    apply Finset.sum_nonneg
    intro a ha
    have ha' := Finset.mem_Ioo.mp ha
    exact mul_nonneg (hc a ha)
      (uFusionCoeff_bounds a.toNat (by omega) hn (Finset.mem_Ioo.mp hl)).1
  · intro θ hangle hθ
    change H θ * U n θ = _
    rw [hH θ hangle hθ, Finset.sum_mul]
    calc
      _ = ∑ a ∈ Finset.Ioo (0 : ℤ) N, c a *
          (∑ l ∈ Finset.Ioo (0 : ℤ) N, uFusionCoeff N a.toNat n l * U l θ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' := Finset.mem_Ioo.mp ha
        have he : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
        rw [← U_product_folding a.toNat (by omega) hn hangle hθ, he]
        ring
      _ = _ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro a ha
        ring

/-- The averaged paired fusion inequality, with either neighboring `U` kernel.
Only the averaged basis inequalities are hypotheses; the fusion coefficients
and their dominance are calculated above. -/
theorem paired_fusion_average_le {N n : ℤ} (a b : ℕ) (hb : (b : ℤ) < N)
    (hab : a = b ∨ a = b + 1) (hn : 0 < n ∧ n < N)
    (A T : Finset ℝ)
    (hA : ∀ θ ∈ A, (0 < θ ∧ θ < Real.pi) ∧ MinusRoot N θ)
    (hT : ∀ θ ∈ T, (0 < θ ∧ θ < Real.pi) ∧ MinusRoot N θ)
    (hdom : ∀ l ∈ Finset.Ioo (0 : ℤ) N, average A (U l) ≤ average T (U l))
    (hpos : ∀ l ∈ Finset.Ioo (0 : ℤ) N, 0 ≤ average T (U l)) :
    average A (fun θ => U (a : ℤ) θ * U n θ) ≤
      average T (fun θ => D (b : ℤ) θ * U n θ) := by
  have ha : (a : ℤ) ≤ N := by rcases hab with rfl | rfl <;> omega
  rw [average_of_folding A hA (fun θ hangle hθ => U_product_folding a ha hn hangle hθ),
    average_of_folding T hT (fun θ hangle hθ => D_product_folding b hb hn hangle hθ)]
  apply Finset.sum_le_sum
  intro l hl
  have hcoeff := paired_fusion_coefficients b hb hn (Finset.mem_Ioo.mp hl)
  have hc : 0 ≤ uFusionCoeff N a n l := (uFusionCoeff_bounds a ha hn (Finset.mem_Ioo.mp hl)).1
  have hcd : uFusionCoeff N a n l ≤ dFusionCoeff N b n l := by
    rcases hab with rfl | rfl
    · exact hcoeff.2.1
    · exact hcoeff.2.2.2
  exact (mul_le_mul_of_nonneg_left (hdom l hl) hc).trans
    (mul_le_mul_of_nonneg_right hcd (hpos l hl))

/-- The source's step-two monotonicity is equivalent to parity monotonicity. -/
theorem antitone_parity_of_step (η : ℤ → ℝ)
    (hstep : ∀ d : ℤ, 0 ≤ d → η (d + 2) ≤ η d)
    {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hp : Even (b - a)) : η b ≤ η a := by
  rcases hp with ⟨k, hk⟩
  have hk0 : 0 ≤ k := by omega
  have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hb : b = a + 2 * (k.toNat : ℤ) := by omega
  rw [hb]
  generalize k.toNat = m
  induction m with
  | zero => simp
  | succ m ih =>
      have hs := hstep (a + 2 * (m : ℤ)) (by omega)
      apply le_trans _ ih
      convert hs using 1
      push_cast
      congr 1
      ring

/-- Build a foldable kernel from exactly the even-period hypotheses of the source. -/
theorem FoldableKernel.of_step {N : ℤ} {η : ℤ → ℝ}
    (heven : ∀ d, η (-d) = η d)
    (hnonneg : ∀ d : ℤ, 0 ≤ d → 0 ≤ η d)
    (hstep : ∀ d : ℤ, 0 ≤ d → η (d + 2) ≤ η d)
    (hsupport : ∀ d : ℤ, N ≤ |d| → η d = 0) : FoldableKernel N η := by
  refine ⟨heven, ?_, ?_, hsupport⟩
  · intro d
    by_cases hd : 0 ≤ d
    · exact hnonneg d hd
    · rw [← heven d]
      exact hnonneg (-d) (by omega)
  · intro a b ha hab hp
    exact antitone_parity_of_step η hstep ha hab hp

/-- The explicit zero-or-one fusion rule in the manuscript's remark. -/
theorem uFusionCoeff_eq_indicator {N n l : ℤ} (a : ℕ)
    (ha : 1 ≤ a ∧ (a : ℤ) < N) (hn : 0 < n ∧ n < N) (hl : 0 < l ∧ l < N) :
    uFusionCoeff N a n l =
      if (l - (a : ℤ) - n + 1) % 2 = 0 ∧ |(a : ℤ) - n| < l ∧
        l ≤ min ((a : ℤ) + n - 1) (2 * N - 1 - (a : ℤ) - n) then 1 else 0 := by
  unfold uFusionCoeff foldingCoeff uKernel
  have h₁ : 0 ≤ l + n := by omega
  have h₂ : 0 ≤ 2 * N - l - n := by omega
  simp only [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_lt, le_min_iff]
  split_ifs <;> norm_num <;> omega

/-- The cone generated by the positive-index `U` functions is invariant under
multiplication by every foldable kernel's Fourier transform. -/
theorem FoldingExpansion.mul_kernel {N : ℤ} {H : ℝ → ℝ} {η : ℤ → ℝ}
    (hH : FoldingExpansion N H) (hη : FoldableKernel N η) :
    FoldingExpansion N (fun θ => kernelFourier N η θ * H θ) := by
  obtain ⟨c, hc, hH⟩ := hH
  refine ⟨fun l => ∑ n ∈ Finset.Ioo (0 : ℤ) N, c n * foldingCoeff N n η l, ?_, ?_⟩
  · intro l hl
    apply Finset.sum_nonneg
    intro n hn
    exact mul_nonneg (hc n hn)
      (foldingCoeff_bounds hη (Finset.mem_Ioo.mp hn) (Finset.mem_Ioo.mp hl)).1
  · intro θ hangle hθ
    change kernelFourier N η θ * H θ = _
    rw [hH θ hangle hθ, Finset.mul_sum]
    calc
      _ = ∑ n ∈ Finset.Ioo (0 : ℤ) N, c n *
          (∑ l ∈ Finset.Ioo (0 : ℤ) N, foldingCoeff N n η l * U l θ) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← kernel_folding (Finset.mem_Ioo.mp hn) η hη.even hη.support hθ]
        ring
      _ = _ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro n hn
        ring

end HGM.Dwork
