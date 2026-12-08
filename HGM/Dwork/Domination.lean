import HGM.Dwork.OrthogonalLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.Basic

/-!
# Part III, Section 14: Domination on the Dwork grid (Lemmas 14.1–14.3 and Proposition H)

This module specializes `AngleConfig` to the equally spaced Dwork grid
`θ_k = (2k + 1 + ε) π / N` (`0 ≤ k < r ≤ R = ⌊(N - 1)/2⌋`, `N = 2R + 1 + ε ≥ 3`) and proves:
- **Lemma 14.1 (`lem:kernels-unified`)**: Clebsch–Gordan product identity and odd/even folding,
  showing `Kmul = cone{U_1, ..., U_R}` is multiplicatively closed and contains `1`, `U_2`, `w`,
  as well as `U_j` for all `0 ≤ j ≤ N` (odd `N`) and `0 ≤ j < N/2` (all `N`).
- **Lemma 14.3 (`lem:positive-cutoffs`)**: reciprocal `q`-product expansion
  `F(t) = ∏_{n=-m}^m (1 + q^n t)`, shift recurrence, strict unimodality `a_k > a_{k-1}`, and
  strict Chebyshev positivity of every tail cutoff polynomial `π_s = ∏_{k > s} (w - w_k)`.
- **Lemma 14.2 (`lem:domination-reduction`) & Proposition H (`prop:domination`)**:
  full-grid top divided difference `ℓ = [U_R]`, `ℓ(z_{i,s} f) = λ_{[i,s]}(f)`, multiplication
  of symmetric order intervals `[-w, w]`, domination `|λ_i(x)| ≤ λ_1(x)` on `M^u`, and
  strict positivity `0 < λ_1(U_j * 1_s)` packaging directly into `AngleConfig.KernelConeData`.
-/

noncomputable section

namespace HGM.Dwork

open Polynomial BigOperators Real

/-! ### Dwork grid parameters and configurations -/

/-- Parity indicator `ε = 1` for even `N`, `ε = 0` for odd `N`. -/
def dworkEps (N : ℕ) : ℕ := if Even N then 1 else 0

/-- Full real rank `R = ⌊(N - 1) / 2⌋` for `N ≥ 3`. -/
def dworkRank (N : ℕ) : ℕ := (N - 1) / 2

theorem dwork_N_eq (N : ℕ) (hN : 3 ≤ N) :
    N = 2 * dworkRank N + 1 + dworkEps N := by
  unfold dworkRank dworkEps
  split_ifs with hev
  · obtain ⟨k, rfl⟩ := hev; omega
  · have hodd : Odd N := Nat.not_even_iff_odd.mp hev
    obtain ⟨k, rfl⟩ := hodd; omega

theorem dworkRank_pos {N : ℕ} (hN : 3 ≤ N) : 1 ≤ dworkRank N := by
  unfold dworkRank; omega

/-- The `k`-th Dwork angle (0-indexed): `θ_k = (2k + 1 + ε) π / N`. -/
def dworkAngle (N : ℕ) (k : ℕ) : ℝ :=
  ((2 * k + 1 + dworkEps N : ℕ) : ℝ) * π / (N : ℝ)

theorem dworkAngle_bounds {N k : ℕ} (hN : 3 ≤ N) (hk : k < dworkRank N) :
    0 < dworkAngle N k ∧ dworkAngle N k < π := by
  have hNeq := dwork_N_eq N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold dworkAngle
  constructor
  · apply div_pos (mul_pos _ pi_pos) hNpos
    exact_mod_cast (show 0 < 2 * k + 1 + dworkEps N by omega)
  · rw [div_lt_iff₀ hNpos]
    have hlt : ((2 * k + 1 + dworkEps N : ℕ) : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 2 * k + 1 + dworkEps N < N by omega)
    nlinarith [pi_pos]

theorem dworkAngle_strictMono {N : ℕ} (hN : 3 ≤ N) : StrictMono (dworkAngle N) := by
  intro i j hij
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold dworkAngle
  apply div_lt_div_of_pos_right _ hNpos
  apply mul_lt_mul_of_pos_right _ pi_pos
  exact_mod_cast (show 2 * i + 1 + dworkEps N < 2 * j + 1 + dworkEps N by omega)

/-- The `r`-point truncated Dwork grid configuration `Θ_{N, r}` (`1 ≤ r ≤ R`). -/
def dworkConfig (N r : ℕ) (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) : AngleConfig r where
  hr := hr1
  θ := fun k => dworkAngle N k.val
  bounds := fun k => dworkAngle_bounds hN (lt_of_lt_of_le k.isLt hrR)
  strictMono := fun _ _ hij => dworkAngle_strictMono hN hij

/-- The full `R`-point Dwork grid configuration `Θ_{N, R}`. -/
def dworkFullConfig (N : ℕ) (hN : 3 ≤ N) : AngleConfig (dworkRank N) :=
  dworkConfig N (dworkRank N) hN (dworkRank_pos hN) le_rfl

/-- Restriction from the full `R`-point grid `A_R` to the `r`-point grid `A_r`. -/
def restrictGrid {N r : ℕ} (hrR : r ≤ dworkRank N) (f : Fin (dworkRank N) → ℝ) : Fin r → ℝ :=
  fun i => f ⟨i.val, lt_of_lt_of_le i.isLt hrR⟩

theorem restrictGrid_w {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).w = restrictGrid hrR (dworkFullConfig N hN).w := rfl

theorem restrictGrid_Uk {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) (j : ℤ) :
    (dworkConfig N r hN hr1 hrR).Uk j = restrictGrid hrR ((dworkFullConfig N hN).Uk j) := rfl

theorem restrictGrid_intervalState {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    (i s : Fin r) (f : Fin (dworkRank N) → ℝ) :
    (dworkConfig N r hN hr1 hrR).intervalState i s (restrictGrid hrR f) =
      (dworkFullConfig N hN).intervalState ⟨i.val, lt_of_lt_of_le i.isLt hrR⟩
        ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩ f := by
  let Cr := dworkConfig N r hN hr1 hrR
  let CR := dworkFullConfig N hN
  change Cr.subState (Cr.intervalSet i s) (restrictGrid hrR f) =
    CR.subState (CR.intervalSet ⟨i.val, lt_of_lt_of_le i.isLt hrR⟩ ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩) f
  rw [AngleConfig.subState_apply, AngleConfig.subState_apply]
  let emb : Fin r ↪ Fin (dworkRank N) :=
    ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hrR⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : (Cr.intervalSet i s).map emb =
      CR.intervalSet ⟨i.val, lt_of_lt_of_le i.isLt hrR⟩ ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩ := by
    ext k
    simp only [Finset.mem_map, AngleConfig.intervalSet, Finset.mem_filter, Finset.mem_univ,
      true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hk
      exact ⟨⟨k.val, lt_of_le_of_lt hk.2 s.isLt⟩, hk, Fin.ext rfl⟩
  rw [← hmap, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro k hk
  unfold AngleConfig.subWeight
  have hk' : emb k ∈ (Cr.intervalSet i s).map emb := Finset.mem_map_of_mem emb hk
  rw [if_pos hk, if_pos hk', Finset.card_map]
  have her : ((Cr.intervalSet i s).map emb).erase (emb k) = ((Cr.intervalSet i s).erase k).map emb := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_map]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h => hne (congrArg emb h), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨fun h => hne (emb.injective h), a, ha, rfl⟩
  rw [her, Finset.prod_map]
  rfl

/-! ### Section 14.1: Clebsch–Gordan identity and multiplicative closure (Lemma 14.1) -/

/-- **Trigonometric Clebsch–Gordan identity** on any `AngleConfig r`:
for `a ≤ b`, `U_a * U_b = ∑_{t=0}^{a-1} U_{b - a + 1 + 2t}`. -/
theorem AngleConfig.Uk_mul_eq_sum {r : ℕ} (C : AngleConfig r) {a b : ℕ} (hab : a ≤ b) (i : Fin r) :
    C.Uk a i * C.Uk b i = ∑ t ∈ Finset.range a, C.Uk ((b - a + 1 + 2 * t : ℕ) : ℤ) i := by
  have hsin_pos : 0 < sin (C.θ i) := sin_pos_of_pos_of_lt_pi (C.bounds i).1 (C.bounds i).2
  have hsin_ne : sin (C.θ i) ≠ 0 := hsin_pos.ne'
  have h2sin_ne : 2 * sin (C.θ i) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h2sin_ne
  unfold AngleConfig.Uk
  simp only [Int.cast_natCast]
  have hlhs : 2 * sin (C.θ i) ^ 2 * (sin ((a : ℝ) * C.θ i) / sin (C.θ i) *
      (sin ((b : ℝ) * C.θ i) / sin (C.θ i))) =
      cos (((b - a : ℕ) : ℝ) * C.θ i) - cos (((b + a : ℕ) : ℝ) * C.θ i) := by
    have hsub : ((b - a : ℕ) : ℝ) * C.θ i = (b : ℝ) * C.θ i - (a : ℝ) * C.θ i := by
      rw [Nat.cast_sub hab]; ring
    have hadd : ((b + a : ℕ) : ℝ) * C.θ i = (b : ℝ) * C.θ i + (a : ℝ) * C.θ i := by
      push_cast; ring
    rw [hsub, hadd, cos_sub, cos_add]
    field_simp [hsin_ne]; ring
  rw [hlhs, Finset.mul_sum]
  have hterm : ∀ t : ℕ,
      2 * sin (C.θ i) ^ 2 * (sin (((b - a + 1 + 2 * t : ℕ) : ℝ) * C.θ i) / sin (C.θ i)) =
      cos (((b - a + 2 * t : ℕ) : ℝ) * C.θ i) - cos (((b - a + 2 * (t + 1) : ℕ) : ℝ) * C.θ i) := by
    intro t
    have h1 : ((b - a + 2 * t : ℕ) : ℝ) * C.θ i =
        ((b - a + 1 + 2 * t : ℕ) : ℝ) * C.θ i - C.θ i := by push_cast; ring
    have h2 : ((b - a + 2 * (t + 1) : ℕ) : ℝ) * C.θ i =
        ((b - a + 1 + 2 * t : ℕ) : ℝ) * C.θ i + C.θ i := by push_cast; ring
    rw [h1, h2, cos_sub, cos_add]
    field_simp [hsin_ne]; ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun t => cos (((b - a + 2 * t : ℕ) : ℝ) * C.θ i)) a]
  simp only [mul_zero, add_zero, show b - a + 2 * a = b + a by omega]

/-- Reflection symmetries of `Uk` on the Dwork grid. -/
theorem dwork_Uk_odd_symm {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    (j : ℤ) :
    (dworkConfig N r hN hr1 hrR).Uk ((N : ℤ) - j) = (dworkConfig N r hN hr1 hrR).Uk j := by
  have heps : dworkEps N = 0 := by
    unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
  ext k
  unfold AngleConfig.Uk dworkConfig dworkAngle
  dsimp only
  rw [heps, add_zero]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have harg : (((N : ℤ) - j : ℤ) : ℝ) * (((2 * k.val + 1 : ℕ) : ℝ) * π / (N : ℝ)) =
      (((2 * k.val + 1 : ℕ) : ℝ) * π) - (j : ℝ) * (((2 * k.val + 1 : ℕ) : ℝ) * π / (N : ℝ)) := by
    push_cast; field_simp [hNne]
  rw [harg, sin_sub]
  have h1 : sin (((2 * k.val + 1 : ℕ) : ℝ) * π) = 0 := sin_nat_mul_pi (2 * k.val + 1)
  have h2 : cos (((2 * k.val + 1 : ℕ) : ℝ) * π) = -1 := by
    rw [cos_nat_mul_pi, Odd.neg_one_pow ⟨k.val, rfl⟩]
  rw [h1, h2]; ring

theorem dwork_Uk_even_symm {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    (j : ℤ) :
    (dworkConfig N r hN hr1 hrR).Uk ((N : ℤ) - j) = -(dworkConfig N r hN hr1 hrR).Uk j := by
  have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
  ext k
  unfold AngleConfig.Uk dworkConfig dworkAngle
  dsimp only
  rw [heps]
  change _ = -(_ / _)
  rw [← neg_div]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have harg : (((N : ℤ) - j : ℤ) : ℝ) * (((2 * k.val + 1 + 1 : ℕ) : ℝ) * π / (N : ℝ)) =
      (((2 * (k.val + 1) : ℕ) : ℝ) * π) - (j : ℝ) * (((2 * k.val + 1 + 1 : ℕ) : ℝ) * π / (N : ℝ)) := by
    push_cast; field_simp [hNne]; ring
  rw [harg, sin_sub]
  have h1 : sin (((2 * (k.val + 1) : ℕ) : ℝ) * π) = 0 := sin_nat_mul_pi (2 * (k.val + 1))
  have h2 : cos (((2 * (k.val + 1) : ℕ) : ℝ) * π) = 1 := by
    rw [cos_nat_mul_pi, Even.neg_one_pow ⟨k.val + 1, by ring⟩]
  rw [h1, h2]; ring

theorem dwork_Uk_half_even_zero {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).Uk (N / 2 : ℕ) = 0 := by
  have hsym := dwork_Uk_even_symm hN hev hr1 hrR (N / 2 : ℕ)
  have heq : (N : ℤ) - ((N / 2 : ℕ) : ℤ) = ((N / 2 : ℕ) : ℤ) := by
    obtain ⟨m, rfl⟩ := hev; omega
  rw [heq] at hsym
  ext k
  have hk := congrFun hsym k
  simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
  linarith

/-- Generators `{U_1, ..., U_R}` of the kernel cone `Kmul` on `Θ_{N, r}`. -/
def dworkKmulGens (N r : ℕ) (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    Finset (Fin r → ℝ) :=
  (Finset.univ : Finset (Fin (dworkRank N))).image fun j =>
    (dworkConfig N r hN hr1 hrR).Uk (j.val + 1 : ℕ)

/-- The Chebyshev kernel cone `Kmul = cone{U_1, ..., U_R}` on `Θ_{N, r}`. -/
def dworkKmul (N r : ℕ) (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    PointedCone ℝ (Fin r → ℝ) :=
  HGM.FiniteCertificates.finiteCone (dworkKmulGens N r hN hr1 hrR)

theorem dwork_Uk_mem_Kmul_of_le {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    {j : ℕ} (hj1 : 1 ≤ j) (hjR : j ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).Uk j ∈ dworkKmul N r hN hr1 hrR := by
  apply Submodule.subset_span
  refine Finset.mem_image.mpr ⟨(⟨j - 1, by omega⟩ : Fin (dworkRank N)), Finset.mem_univ _, ?_⟩
  congr 1; dsimp only [Fin.val]; omega

/-- **Lemma 14.1 (`lem:kernels-unified`)**: `Kmul` is closed under pointwise multiplication. -/
theorem dwork_Uk_mul_mem_Kmul {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    {a b : ℕ} (ha1 : 1 ≤ a) (haR : a ≤ dworkRank N) (hb1 : 1 ≤ b) (hbR : b ≤ dworkRank N) :
    (fun i => (dworkConfig N r hN hr1 hrR).Uk a i * (dworkConfig N r hN hr1 hrR).Uk b i) ∈
      dworkKmul N r hN hr1 hrR := by
  let C := dworkConfig N r hN hr1 hrR
  suffices hle : ∀ a b, 1 ≤ a → a ≤ b → b ≤ dworkRank N →
      (fun i => C.Uk a i * C.Uk b i) ∈ dworkKmul N r hN hr1 hrR by
    rcases le_total a b with hab | hba
    · exact hle a b ha1 hab hbR
    · have hcomm : (fun i => C.Uk a i * C.Uk b i) = fun i => C.Uk b i * C.Uk a i := by
        ext i; ring
      rw [hcomm]; exact hle b a hb1 hba haR
  intro a b ha1 hab hbR
  have hcg : (fun i => C.Uk a i * C.Uk b i) =
      ∑ t ∈ Finset.range a, C.Uk ((b - a + 1 + 2 * t : ℕ) : ℤ) := by
    ext i; rw [Finset.sum_apply]; exact C.Uk_mul_eq_sum hab i
  rw [hcg]
  have hNeq := dwork_N_eq N hN
  rcases Nat.even_or_odd N with hev | hodd
  · -- Even N = 2R + 2: split sum at t₀ = R + 1 - b; tail is anti-palindromic and vanishes!
    have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
    by_cases hsum_le : a + b - 1 ≤ dworkRank N
    · refine Submodule.sum_mem _ fun t ht => ?_
      have htlt := Finset.mem_range.mp ht
      exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) (by omega)
    · let t₀ : ℕ := dworkRank N + 1 - b
      let L : ℕ := a - t₀
      have ht₀_le : t₀ ≤ a := by omega
      have hsplit : a = t₀ + L := by omega
      have hrange : (∑ t ∈ Finset.range a, C.Uk ((b - a + 1 + 2 * t : ℕ) : ℤ)) =
          (∑ t ∈ Finset.range t₀, C.Uk ((b - a + 1 + 2 * t : ℕ) : ℤ)) +
          ∑ u ∈ Finset.range L, C.Uk ((b - a + 1 + 2 * (t₀ + u) : ℕ) : ℤ) := by
        simpa only [← hsplit] using
          Finset.sum_range_add (fun t => C.Uk ((b - a + 1 + 2 * t : ℕ) : ℤ)) t₀ L
      rw [hrange]
      have htail0 : (∑ u ∈ Finset.range L, C.Uk ((b - a + 1 + 2 * (t₀ + u) : ℕ) : ℤ)) = 0 := by
        have hrefl := Finset.sum_range_reflect (fun u => C.Uk ((b - a + 1 + 2 * (t₀ + u) : ℕ) : ℤ)) L
        have hneg : (∑ u ∈ Finset.range L, C.Uk ((b - a + 1 + 2 * (t₀ + (L - 1 - u)) : ℕ) : ℤ)) =
            -(∑ u ∈ Finset.range L, C.Uk ((b - a + 1 + 2 * (t₀ + u) : ℕ) : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro u hu
          have hult := Finset.mem_range.mp hu
          have hidx : ((b - a + 1 + 2 * (t₀ + (L - 1 - u)) : ℕ) : ℤ) =
              (N : ℤ) - ((b - a + 1 + 2 * (t₀ + u) : ℕ) : ℤ) := by omega
          rw [hidx]
          exact dwork_Uk_even_symm hN hev hr1 hrR _
        rw [hrefl] at hneg
        ext i
        have hi := congrFun hneg i
        simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
        linarith
      rw [htail0, add_zero]
      refine Submodule.sum_mem _ fun t ht => ?_
      have htlt := Finset.mem_range.mp ht
      exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) (by omega)
  · -- Odd N = 2R + 1: reflect any index > R via Uk (N - j) = Uk j!
    have heps : dworkEps N = 0 := by
      unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    refine Submodule.sum_mem _ fun t ht => ?_
    have htlt := Finset.mem_range.mp ht
    let m := b - a + 1 + 2 * t
    by_cases hmR : m ≤ dworkRank N
    · exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) hmR
    · have hsym := dwork_Uk_odd_symm hN hodd hr1 hrR ((N - m : ℕ) : ℤ)
      have hidx : (N : ℤ) - ((N - m : ℕ) : ℤ) = (m : ℤ) := by omega
      rw [hidx] at hsym
      rw [hsym]
      exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) (by omega)

theorem dwork_oneA_mem_Kmul {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).oneA ∈ dworkKmul N r hN hr1 hrR := by
  rw [← (dworkConfig N r hN hr1 hrR).Uk_one]
  exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR le_rfl (dworkRank_pos hN)

theorem dwork_Uk_two_mem_Kmul {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).Uk 2 ∈ dworkKmul N r hN hr1 hrR := by
  by_cases hR2 : 2 ≤ dworkRank N
  · exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (j := 2) (by omega) hR2
  · have hR1 : dworkRank N = 1 := by have := dworkRank_pos hN; omega
    have hNeq := dwork_N_eq N hN
    rcases Nat.even_or_odd N with hev | hodd
    · have hN4 : N = 4 := by unfold dworkEps at hNeq; rw [if_pos hev] at hNeq; omega
      have hz := dwork_Uk_half_even_zero hN hev hr1 hrR
      have hdiv : (N / 2 : ℕ) = 2 := by omega
      rw [hdiv] at hz
      change (dworkConfig N r hN hr1 hrR).Uk ((2 : ℕ) : ℤ) ∈ dworkKmul N r hN hr1 hrR
      rw [hz]; exact (dworkKmul N r hN hr1 hrR).zero_mem
    · have hN3 : N = 3 := by
        unfold dworkEps at hNeq; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)] at hNeq; omega
      have hsym := dwork_Uk_odd_symm hN hodd hr1 hrR 1
      have h31 : (N : ℤ) - 1 = 2 := by omega
      rw [h31] at hsym
      rw [hsym]
      exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (j := 1) le_rfl (dworkRank_pos hN)

theorem dwork_w_mem_Kmul {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).w ∈ dworkKmul N r hN hr1 hrR := by
  rw [(dworkConfig N r hN hr1 hrR).w_eq_two_one_add_Uk_two]
  exact (dworkKmul N r hN hr1 hrR).add_mem
    ((dworkKmul N r hN hr1 hrR).smul_mem (by norm_num : (0 : ℝ) ≤ 2) (dwork_oneA_mem_Kmul hN hr1 hrR))
    (dwork_Uk_two_mem_Kmul hN hr1 hrR)

theorem dwork_Uk_mem_Kmul_odd {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) {j : ℕ} (hjN : j ≤ N) :
    (dworkConfig N r hN hr1 hrR).Uk j ∈ dworkKmul N r hN hr1 hrR := by
  have hNeq := dwork_N_eq N hN
  have heps : dworkEps N = 0 := by unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
  by_cases hj0 : j = 0
  · subst hj0; simp [(dworkConfig N r hN hr1 hrR).Uk_zero]
  · by_cases hjN' : j = N
    · rw [hjN']
      have hsym := dwork_Uk_odd_symm hN hodd hr1 hrR 0
      simp only [sub_zero, (dworkConfig N r hN hr1 hrR).Uk_zero] at hsym
      rw [hsym]; exact (dworkKmul N r hN hr1 hrR).zero_mem
    · by_cases hjR : j ≤ dworkRank N
      · exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) hjR
      · have hsym := dwork_Uk_odd_symm hN hodd hr1 hrR ((N - j : ℕ) : ℤ)
        have hidx : (N : ℤ) - ((N - j : ℕ) : ℤ) = (j : ℤ) := by omega
        rw [hidx] at hsym
        rw [hsym]
        exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) (by omega)

theorem dwork_Uk_mem_Kmul_half {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    {j : ℕ} (hj : 2 * j < N) :
    (dworkConfig N r hN hr1 hrR).Uk j ∈ dworkKmul N r hN hr1 hrR := by
  by_cases hj0 : j = 0
  · subst hj0; simp [(dworkConfig N r hN hr1 hrR).Uk_zero]
  · have hNeq := dwork_N_eq N hN
    unfold dworkEps at hNeq
    split_ifs at hNeq <;> exact dwork_Uk_mem_Kmul_of_le hN hr1 hrR (by omega) (by omega)

/-! ### Section 14.3: Reciprocal `q`-product and positivity of tail cutoffs (Lemma 14.3) -/

/-- The `q`-binomial coefficient sequence `a_k` for `F(t) = ∏_{n=-m}^m (1 + q^n t)`
defined directly in `ℝ` by the shift recurrence `a_0 = 1`,
`a_{k+1} = (sin((2m + 1 - k) α) / sin((k + 1) α)) a_k`. -/
def qProdCoeff (m : ℕ) (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (sin (((2 * m + 1 - k : ℕ) : ℝ) * α) / sin (((k + 1 : ℕ) : ℝ) * α)) * qProdCoeff m α k

private theorem cexp_sub_cexp (x y : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      2 * Complex.I * (sin ((x - y) / 2) : ℂ) * Complex.exp ((((x + y) / 2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : (x : ℂ) * Complex.I = (((x + y) / 2 : ℝ) : ℂ) * Complex.I + (((x - y) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (y : ℂ) * Complex.I = (((x + y) / 2 : ℝ) : ℂ) * Complex.I + (-((((x - y) / 2 : ℝ) : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
  have hsin : Complex.exp ((((x - y) / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-((((x - y) / 2 : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (sin ((x - y) / 2) : ℂ) := by
    rw [Complex.exp_mul_I, show -((((x - y) / 2 : ℝ) : ℂ) * Complex.I) =
        (((-((x - y) / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hsin]; ring

theorem qProdCoeff_pos {m : ℕ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : ((m + 1 : ℕ) : ℝ) * α < π / 2)
    {k : ℕ} (hk : k ≤ 2 * m + 1) :
    0 < qProdCoeff m α k := by
  induction k with
  | zero => simp [qProdCoeff]
  | succ k ih =>
    unfold qProdCoeff
    refine mul_pos (div_pos ?_ ?_) (ih (by omega))
    · apply sin_pos_of_pos_of_lt_pi
      · exact mul_pos (by exact_mod_cast (show 0 < 2 * m + 1 - k by omega)) hα_pos
      · have hle : ((2 * m + 1 - k : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * m + 1 - k ≤ 2 * (m + 1) by omega)
        nlinarith
    · apply sin_pos_of_pos_of_lt_pi
      · exact mul_pos (by exact_mod_cast (show 0 < k + 1 by omega)) hα_pos
      · have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 1 ≤ 2 * (m + 1) by omega)
        nlinarith

theorem qProdCoeff_strict_inc {m : ℕ} {α : ℝ} (hα_pos : 0 < α)
    (hα_lt : ((m + 1 : ℕ) : ℝ) * α < π / 2) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    qProdCoeff m α (k - 1) < qProdCoeff m α k := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_rhs => rw [hk_eq, qProdCoeff]
  have hprev_pos : 0 < qProdCoeff m α (k - 1) := qProdCoeff_pos hα_pos hα_lt (by omega)
  have hden_pos : 0 < sin (((k - 1 + 1 : ℕ) : ℝ) * α) := by
    apply sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by exact_mod_cast (show 0 < k - 1 + 1 by omega)) hα_pos
    · have hle : ((k - 1 + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 ≤ m + 1)
      nlinarith
  have hdiff_pos : 0 < sin (((2 * m + 1 - (k - 1) : ℕ) : ℝ) * α) -
      sin (((k - 1 + 1 : ℕ) : ℝ) * α) := by
    have htrig : sin (((2 * m + 1 - (k - 1) : ℕ) : ℝ) * α) - sin (((k - 1 + 1 : ℕ) : ℝ) * α) =
        2 * cos (((m + 1 : ℕ) : ℝ) * α) * sin (((m + 1 - k : ℕ) : ℝ) * α) := by
      have hA : ((2 * m + 1 - (k - 1) : ℕ) : ℝ) * α =
          ((m + 1 : ℕ) : ℝ) * α + ((m + 1 - k : ℕ) : ℝ) * α := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hB : ((k - 1 + 1 : ℕ) : ℝ) * α =
          ((m + 1 : ℕ) : ℝ) * α - ((m + 1 - k : ℕ) : ℝ) * α := by
        rw [show k - 1 + 1 = k by omega, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hA, hB, sin_add, sin_sub]; ring
    rw [htrig]
    have hcos_pos : 0 < cos (((m + 1 : ℕ) : ℝ) * α) :=
      cos_pos_of_mem_Ioo ⟨by linarith [mul_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hα_pos], hα_lt⟩
    have hsin_pos : 0 < sin (((m + 1 - k : ℕ) : ℝ) * α) := by
      apply sin_pos_of_pos_of_lt_pi
      · exact mul_pos (by exact_mod_cast (show 0 < m + 1 - k by omega)) hα_pos
      · have hle : ((m + 1 - k : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 - k ≤ m + 1)
        nlinarith
    positivity
  have hratio : 1 < sin (((2 * m + 1 - (k - 1) : ℕ) : ℝ) * α) / sin (((k - 1 + 1 : ℕ) : ℝ) * α) :=
    (one_lt_div hden_pos).mpr (by linarith)
  exact lt_mul_of_one_lt_left hprev_pos hratio

/-- Reciprocal `q`-product polynomial identity (heart of Lemma 14.3):
for any `m ≥ 1`, `α > 0` with `(m + 1) α < π / 2`, and any `θ ∈ (0, π)`:
`∏_{n=1}^m (2 cos θ + 2 cos(2 n α)) = ∑_{j=0}^m (a_j - a_{j-1}) * sin((m + 1 - j) θ) / sin θ`
(with `a_{-1} = 0`). -/
theorem reciprocal_q_product_cheby {m : ℕ} {α θ : ℝ} (hα_pos : 0 < α)
    (hα_lt : ((m + 1 : ℕ) : ℝ) * α < π / 2) (hθ0 : 0 < θ) (hθpi : θ < π) :
    (∏ n ∈ Finset.range m, (2 * cos θ + 2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α))) =
      ∑ j ∈ Finset.range (m + 1),
        (qProdCoeff m α j - (if j = 0 then 0 else qProdCoeff m α (j - 1))) *
          (sin (((m + 1 - j : ℕ) : ℝ) * θ) / sin θ) := by
  let q : ℂ := Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)
  have hq_pow : ∀ n : ℤ, q ^ n = Complex.exp ((((2 * (n : ℝ) * α : ℝ) : ℂ)) * Complex.I) := by
    intro n
    dsimp only [q]
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring
  let F : ℂ[X] := ∏ j ∈ Finset.range (2 * m + 1),
    (1 + Polynomial.C (q ^ ((j : ℤ) - m)) * X)
  have hF_deg : F.natDegree ≤ 2 * m + 1 := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ j ∈ Finset.range (2 * m + 1),
        (1 + Polynomial.C (q ^ ((j : ℤ) - m)) * X : ℂ[X]).natDegree ≤ 1 := fun j _ =>
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
    calc ∑ j ∈ Finset.range (2 * m + 1), (1 + Polynomial.C (q ^ ((j : ℤ) - m)) * X : ℂ[X]).natDegree
        ≤ ∑ _ ∈ Finset.range (2 * m + 1), 1 := Finset.sum_le_sum h1
      _ = 2 * m + 1 := by simp
  -- Step 1: Shift identity (1 + q^{-m} X) F(q X) = (1 + q^{m+1} X) F(X)
  have hshift : (1 + Polynomial.C (q ^ (-(m : ℤ))) * X) * F.comp (Polynomial.C q * X) =
      (1 + Polynomial.C (q ^ ((m + 1 : ℤ))) * X) * F := by
    have hcomp : F.comp (Polynomial.C q * X) =
        ∏ j ∈ Finset.range (2 * m + 1), (1 + Polynomial.C (q ^ ((j + 1 : ℤ) - m)) * X) := by
      dsimp only [F]
      rw [Polynomial.prod_comp]
      apply Finset.prod_congr rfl
      intro j _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      congr 1
      rw [← mul_assoc, ← Polynomial.C_mul, ← zpow_add_one₀ (Complex.exp_ne_zero _)]
      congr 3; ring
    rw [hcomp]
    have hlhs : (1 + Polynomial.C (q ^ (-(m : ℤ))) * X) *
        ∏ j ∈ Finset.range (2 * m + 1), (1 + Polynomial.C (q ^ ((j + 1 : ℤ) - m)) * X) =
        ∏ j ∈ Finset.range (2 * m + 2), (1 + Polynomial.C (q ^ ((j : ℤ) - m)) * X) := by
      conv_rhs => rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_sub]
      rw [mul_comm]
      congr 1
    have hrhs : (1 + Polynomial.C (q ^ ((m + 1 : ℤ))) * X) * F =
        ∏ j ∈ Finset.range (2 * m + 2), (1 + Polynomial.C (q ^ ((j : ℤ) - m)) * X) := by
      dsimp only [F]
      conv_rhs => rw [Finset.prod_range_succ]
      rw [mul_comm]
      congr 2
      have : ((2 * m + 1 : ℕ) : ℤ) - m = (m + 1 : ℤ) := by omega
      rw [this]
    rw [hlhs, hrhs]
  -- Step 2: Identify F.coeff k = (qProdCoeff m α k : ℂ) for 0 ≤ k ≤ 2m + 1!
  have hF_coeff : ∀ k ≤ 2 * m + 1, F.coeff k = (qProdCoeff m α k : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [qProdCoeff, Complex.ofReal_one, F]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp
    | succ k ih =>
      intro hk
      have hck := congrArg (fun P : ℂ[X] => P.coeff (k + 1)) hshift
      dsimp only at hck
      have hcoeff_comp : ∀ (P : ℂ[X]) (j : ℕ), (P.comp (Polynomial.C q * X)).coeff j = q ^ j * P.coeff j := by
        intro P j
        induction P using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, mul_add]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
            ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with h
          · subst h; ring
          · ring
      have hmul_lin : ∀ (c : ℂ) (P : ℂ[X]),
          ((1 + Polynomial.C c * X) * P).coeff (k + 1) = P.coeff (k + 1) + c * P.coeff k := by
        intro c P
        rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      rw [hmul_lin, hmul_lin, hcoeff_comp, hcoeff_comp] at hck
      have hdiff : (q ^ (k + 1) - 1) * F.coeff (k + 1) =
          (q ^ ((m + 1 : ℤ)) - q ^ (-(m : ℤ)) * q ^ k) * F.coeff k := by linear_combination hck
      have hq_lhs : q ^ (k + 1) - 1 =
          2 * Complex.I * (sin (((k + 1 : ℕ) : ℝ) * α) : ℂ) *
            Complex.exp ((((k + 1 : ℕ) : ℝ) * α : ℂ) * Complex.I) := by
        have h1 : q ^ (k + 1) = Complex.exp ((((2 * ((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ)) * Complex.I) := by
          simpa [zpow_natCast] using hq_pow (k + 1 : ℕ)
        have h2 : (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp
        rw [h1, h2, cexp_sub_cexp]
        congr 2 <;> push_cast <;> ring
      have hq_rhs : q ^ ((m + 1 : ℤ)) - q ^ (-(m : ℤ)) * q ^ k =
          2 * Complex.I * (sin (((2 * m + 1 - k : ℕ) : ℝ) * α) : ℂ) *
            Complex.exp ((((k + 1 : ℕ) : ℝ) * α : ℂ) * Complex.I) := by
        have hmul_q : q ^ (-(m : ℤ)) * q ^ k = q ^ ((k : ℤ) - m) := by
          rw [← zpow_natCast q k, ← zpow_add₀ (Complex.exp_ne_zero _)]; congr 1; ring
        rw [hmul_q, hq_pow, hq_pow, cexp_sub_cexp]
        have hsub : (2 * ((m + 1 : ℤ) : ℝ) * α - 2 * (((k : ℤ) - m : ℤ) : ℝ) * α) / 2 =
            ((2 * m + 1 - k : ℕ) : ℝ) * α := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hadd : (2 * ((m + 1 : ℤ) : ℝ) * α + 2 * (((k : ℤ) - m : ℤ) : ℝ) * α) / 2 =
            ((k + 1 : ℕ) : ℝ) * α := by push_cast; ring
        rw [hsub, hadd]; push_cast; rfl
      rw [hq_lhs, hq_rhs, ih (by omega)] at hdiff
      have hsin_ne : (sin (((k + 1 : ℕ) : ℝ) * α) : ℂ) ≠ 0 := by
        exact_mod_cast (sin_pos_of_pos_of_lt_pi
          (mul_pos (by exact_mod_cast (show 0 < k + 1 by omega)) hα_pos)
          (by have : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * (m + 1))
              nlinarith)).ne'
      have hfac_ne : 2 * Complex.I * Complex.exp ((((k + 1 : ℕ) : ℝ) * α : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)
      have hcancel : (sin (((k + 1 : ℕ) : ℝ) * α) : ℂ) * F.coeff (k + 1) =
          (sin (((2 * m + 1 - k : ℕ) : ℝ) * α) : ℂ) * (qProdCoeff m α k : ℂ) := by
        apply mul_left_cancel₀ hfac_ne
        linear_combination hdiff
      unfold qProdCoeff
      rw [Complex.ofReal_mul, Complex.ofReal_div]
      apply mul_left_cancel₀ hsin_ne
      rw [hcancel, ← mul_assoc, mul_div_cancel₀ _ hsin_ne]
  -- Step 3: Reciprocity a_{2m + 1 - k} = a_k directly from the recurrence!
  have ha_recip : ∀ k ≤ 2 * m + 1, qProdCoeff m α (2 * m + 1 - k) = qProdCoeff m α k := by
    have hsin_pos' : ∀ j, 1 ≤ j → j ≤ 2 * m + 1 → 0 < sin ((j : ℝ) * α) := fun j hj1 hjm =>
      sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hj1) hα_pos)
        (by have hle : (j : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * (m + 1))
            nlinarith)
    have hscale : ∀ k ≤ 2 * m + 1,
        qProdCoeff m α (2 * m + 1 - k) = qProdCoeff m α (2 * m + 1) * qProdCoeff m α k := by
      intro k
      induction k with
      | zero => intro _; simp [qProdCoeff]
      | succ k ih =>
        intro hk
        have hstep := ih (by omega)
        have hsub : 2 * m + 1 - k = (2 * m - k) + 1 := by omega
        have hrec : qProdCoeff m α (2 * m + 1 - k) =
            (sin (((k + 1 : ℕ) : ℝ) * α) / sin (((2 * m + 1 - k : ℕ) : ℝ) * α)) *
              qProdCoeff m α (2 * m - k) := by
          conv_lhs => rw [hsub, qProdCoeff]
          have h1 : 2 * m + 1 - (2 * m - k) = k + 1 := by omega
          have h2 : (2 * m - k) + 1 = 2 * m + 1 - k := by omega
          rw [h1, h2]
        have hs1 : sin (((k + 1 : ℕ) : ℝ) * α) ≠ 0 := (hsin_pos' (k + 1) (by omega) (by omega)).ne'
        have hs2 : sin (((2 * m + 1 - k : ℕ) : ℝ) * α) ≠ 0 := (hsin_pos' (2 * m + 1 - k) (by omega) (by omega)).ne'
        have hsub2 : 2 * m + 1 - (k + 1) = 2 * m - k := by omega
        rw [hsub2]
        have hstep_k : qProdCoeff m α (k + 1) =
            (sin (((2 * m + 1 - k : ℕ) : ℝ) * α) / sin (((k + 1 : ℕ) : ℝ) * α)) *
              qProdCoeff m α k := rfl
        rw [hstep_k]
        rw [hstep] at hrec
        have h1 : qProdCoeff m α (2 * m - k) =
            (sin (((2 * m + 1 - k : ℕ) : ℝ) * α) / sin (((k + 1 : ℕ) : ℝ) * α)) *
              (qProdCoeff m α (2 * m + 1) * qProdCoeff m α k) := by
          rw [hrec, ← mul_assoc, div_mul_div_comm,
            mul_comm (sin (((2 * m + 1 - k : ℕ) : ℝ) * α)),
            div_self (mul_ne_zero hs1 hs2), one_mul]
        rw [h1]; ring
    have hsq : qProdCoeff m α (2 * m + 1) * qProdCoeff m α (2 * m + 1) = 1 := by
      have h := hscale (2 * m + 1) le_rfl
      rw [Nat.sub_self] at h
      simpa [qProdCoeff] using h.symm
    have hlast_pos : 0 < qProdCoeff m α (2 * m + 1) := qProdCoeff_pos hα_pos hα_lt le_rfl
    have hlast_one : qProdCoeff m α (2 * m + 1) = 1 := by nlinarith
    intro k hk
    rw [hscale k hk, hlast_one, one_mul]
  -- Step 4: Evaluate at t = e^{i θ}!
  let t : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have ht_ne : t ≠ 0 := Complex.exp_ne_zero _
  have ht_pow : ∀ n : ℤ, t ^ n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    intro n; dsimp only [t]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have ht_add_inv : t + t⁻¹ = (2 * cos θ : ℂ) := by
    have hinv : t⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [t]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hinv]; dsimp only [t]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have ht_sub_inv : t - t⁻¹ = 2 * Complex.I * (sin θ : ℂ) := by
    have hinv : t⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [t]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hinv]; dsimp only [t]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hF_fact : F.eval t = t ^ m * (t + 1) *
      ∏ n ∈ Finset.range m, ((2 * cos θ + 2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α) : ℝ) : ℂ) := by
    dsimp only [F]
    rw [Polynomial.eval_prod]
    -- Split range (2m + 1) into j = m, j = m + 1 + n (0 ≤ n < m), and j = m - 1 - n (0 ≤ n < m)
    have hsplit : Finset.range (2 * m + 1) =
        insert m ((Finset.range m).image (fun n => m + 1 + n) ∪
          (Finset.range m).image (fun n => m - 1 - n)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        rcases lt_trichotomy j m with hlt | rfl | hgt
        · right; right; exact ⟨m - 1 - j, by omega, by omega⟩
        · left; rfl
        · right; left; exact ⟨j - m - 1, by omega, by omega⟩
      · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
    have hm_not : m ∉ (Finset.range m).image (fun n => m + 1 + n) ∪
        (Finset.range m).image (fun n => m - 1 - n) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
      exact ⟨fun n _ => by omega, fun n _ => by omega⟩
    have hdisj : Disjoint ((Finset.range m).image (fun n => m + 1 + n))
        ((Finset.range m).image (fun n => m - 1 - n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp hx2
      have := Finset.mem_range.mp hn₁; have := Finset.mem_range.mp hn₂; omega
    rw [hsplit, Finset.prod_insert hm_not, Finset.prod_union hdisj,
      Finset.prod_image (fun a ha b hb h => by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega),
      Finset.prod_image (fun a ha b hb h => by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)]
    have hmid : Polynomial.eval t (1 + Polynomial.C (q ^ ((m : ℤ) - m)) * X) = t + 1 := by
      simp [add_comm]
    rw [hmid, mul_assoc, ← Finset.prod_mul_distrib]
    have hpair : ∀ n ∈ Finset.range m,
        Polynomial.eval t (1 + Polynomial.C (q ^ (((m + 1 + n : ℕ) : ℤ) - m)) * X) *
        Polynomial.eval t (1 + Polynomial.C (q ^ (((m - 1 - n : ℕ) : ℤ) - m)) * X) =
        t * ((2 * cos θ + 2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α) : ℝ) : ℂ) := by
      intro n hn
      have hnlt := Finset.mem_range.mp hn
      have he1 : (((m + 1 + n : ℕ) : ℤ) - m) = ((n + 1 : ℕ) : ℤ) := by omega
      have he2 : (((m - 1 - n : ℕ) : ℤ) - m) = -((n + 1 : ℕ) : ℤ) := by omega
      rw [he1, he2]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have hq_inv : q ^ ((n + 1 : ℕ) : ℤ) * q ^ (-((n + 1 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_add₀ (Complex.exp_ne_zero _), add_neg_cancel, zpow_zero]
      have hq_sum : q ^ ((n + 1 : ℕ) : ℤ) + q ^ (-((n + 1 : ℕ) : ℤ)) =
          (2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α) : ℂ) := by
        rw [hq_pow, hq_pow, Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        have hneg : (2 : ℂ) * -((n : ℂ) + 1) * ↑α = -(2 * ((n : ℂ) + 1) * ↑α) := by ring
        rw [hneg, Complex.cos_neg, Complex.sin_neg]; ring
      have h1 : (1 + q ^ ((n + 1 : ℕ) : ℤ) * t) * (1 + q ^ (-((n + 1 : ℕ) : ℤ)) * t) =
          t * ((t + t⁻¹) + (q ^ ((n + 1 : ℕ) : ℤ) + q ^ (-((n + 1 : ℕ) : ℤ)))) := by
        calc (1 + q ^ ((n + 1 : ℕ) : ℤ) * t) * (1 + q ^ (-((n + 1 : ℕ) : ℤ)) * t)
            = 1 + (q ^ ((n + 1 : ℕ) : ℤ) + q ^ (-((n + 1 : ℕ) : ℤ))) * t +
                (q ^ ((n + 1 : ℕ) : ℤ) * q ^ (-((n + 1 : ℕ) : ℤ))) * t ^ 2 := by ring
          _ = t * t⁻¹ + (q ^ ((n + 1 : ℕ) : ℤ) + q ^ (-((n + 1 : ℕ) : ℤ))) * t + t ^ 2 := by
                rw [hq_inv, one_mul, mul_inv_cancel₀ ht_ne]
          _ = t * ((t + t⁻¹) + (q ^ ((n + 1 : ℕ) : ℤ) + q ^ (-((n + 1 : ℕ) : ℤ)))) := by ring
      rw [h1, ht_add_inv, hq_sum]; push_cast; ring
    rw [Finset.prod_congr rfl hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    ring
  -- Combine F.eval t = ∑_{k=0}^{2m+1} a_k t^k with reciprocity!
  have hF_sum : F.eval t = ∑ k ∈ Finset.range (2 * m + 2), (qProdCoeff m α k : ℂ) * t ^ k := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hF_deg (by omega : 2 * m + 1 < 2 * m + 2))]
    apply Finset.sum_congr rfl; intro k hk
    rw [hF_coeff k (by have := Finset.mem_range.mp hk; omega)]
  have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hsin_ne : (sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have h2isin_ne : 2 * Complex.I * (sin θ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ h2isin_ne
  -- LHS * 2 i sin θ = (t - t⁻¹) P_m(2 cos θ) = t^{-(m+1)} (t - 1) F(t)
  have hlhs_eq :
      2 * Complex.I * (sin θ : ℂ) *
        ((∏ n ∈ Finset.range m, (2 * cos θ + 2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) =
      t ^ (-(m + 1 : ℤ)) * (t - 1) * F.eval t := by
    rw [← ht_sub_inv, hF_fact, Complex.ofReal_prod]
    have hpow : t ^ (-(m + 1 : ℤ)) * t ^ m = t⁻¹ := by
      rw [← zpow_natCast t m, ← zpow_add₀ ht_ne, show -(m + 1 : ℤ) + (m : ℤ) = -1 by ring, zpow_neg_one]
    let P : ℂ := ∏ n ∈ Finset.range m, ((2 * cos θ + 2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α) : ℝ) : ℂ)
    change (t - t⁻¹) * P = t ^ (-(m + 1 : ℤ)) * (t - 1) * (t ^ m * (t + 1) * P)
    calc (t - t⁻¹) * P
        = (t⁻¹ * (t - 1) * (t + 1)) * P := by congr 1; field_simp [ht_ne]; ring
      _ = ((t ^ (-(m + 1 : ℤ)) * t ^ m) * (t - 1) * (t + 1)) * P := by rw [hpow]
      _ = t ^ (-(m + 1 : ℤ)) * (t - 1) * (t ^ m * (t + 1) * P) := by ring
  rw [hlhs_eq, hF_sum]
  -- Expand (t - 1) * ∑_{k=0}^{2m+1} a_k t^k and pair j with 2m + 1 - j using ha_recip!
  have hrhs_eq :
      2 * Complex.I * (sin θ : ℂ) *
        ((∑ j ∈ Finset.range (m + 1),
          (qProdCoeff m α j - (if j = 0 then 0 else qProdCoeff m α (j - 1))) *
            (sin (((m + 1 - j : ℕ) : ℝ) * θ) / sin θ) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (m + 1),
        ((qProdCoeff m α j - (if j = 0 then 0 else qProdCoeff m α (j - 1)) : ℝ) : ℂ) *
          (t ^ ((m + 1 - j : ℕ) : ℤ) - t ^ (-((m + 1 - j : ℕ) : ℤ))) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsin_j : t ^ ((m + 1 - j : ℕ) : ℤ) - t ^ (-((m + 1 - j : ℕ) : ℤ)) =
        2 * Complex.I * (sin (((m + 1 - j : ℕ) : ℝ) * θ) : ℂ) := by
      rw [ht_pow, ht_pow, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      have hneg : -(↑(m + 1 - j) : ℂ) * ↑θ = -(↑(m + 1 - j) * ↑θ) := by ring
      rw [hneg, Complex.cos_neg, Complex.sin_neg]; ring
    rw [Complex.ofReal_mul, Complex.ofReal_div, hsin_j]
    field_simp [hsin_ne]
  rw [hrhs_eq]
  -- Now pure algebraic identity using ha_recip!
  -- Split ∑_{k=0}^{2m+1} a_k t^k = ∑_{j=0}^m a_j (t^j + t^{2m+1-j})!
  have hF_pair : (∑ k ∈ Finset.range (2 * m + 2), (qProdCoeff m α k : ℂ) * t ^ k) =
      ∑ j ∈ Finset.range (m + 1), (qProdCoeff m α j : ℂ) * (t ^ j + t ^ (2 * m + 1 - j)) := by
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add,
      ← Finset.sum_range_reflect (fun j => (qProdCoeff m α (m + 1 + j) : ℂ) * t ^ (m + 1 + j)) (m + 1),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hidx : m + 1 + (m + 1 - 1 - j) = 2 * m + 1 - j := by omega
    rw [hidx, ha_recip j (by omega)]; ring
  rw [hF_pair, Finset.mul_sum]
  -- Telescoping summation by parts: for each `j ∈ 0..m`,
  -- `t^{-(m+1)} (t - 1) (t^j + t^{2m+1-j}) = (t^{m+1-j} - t^{-(m+1-j)}) - (t^{m-j} - t^{-(m-j)})`.
  let D (j : ℕ) : ℂ := t ^ ((m + 1 - j : ℕ) : ℤ) - t ^ (-((m + 1 - j : ℕ) : ℤ))
  have hD_last : D (m + 1) = 0 := by simp [D]
  have hterm_id : ∀ j ∈ Finset.range (m + 1),
      t ^ (-(m + 1 : ℤ)) * (t - 1) * ((qProdCoeff m α j : ℂ) * (t ^ j + t ^ (2 * m + 1 - j))) =
      (qProdCoeff m α j : ℂ) * (D j - D (j + 1)) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    dsimp only [D]
    have hp1 : t ^ (-(m + 1 : ℤ)) * t * t ^ j = t ^ (-((m + 1 - (j + 1) : ℕ) : ℤ)) := by
      rw [← zpow_add_one₀ ht_ne, ← zpow_natCast t j, ← zpow_add₀ ht_ne]
      congr 1; omega
    have hp2 : t ^ (-(m + 1 : ℤ)) * t ^ j = t ^ (-((m + 1 - j : ℕ) : ℤ)) := by
      rw [← zpow_natCast t j, ← zpow_add₀ ht_ne]
      congr 1; omega
    have hp3 : t ^ (-(m + 1 : ℤ)) * t * t ^ (2 * m + 1 - j) = t ^ ((m + 1 - j : ℕ) : ℤ) := by
      rw [← zpow_add_one₀ ht_ne, ← zpow_natCast t (2 * m + 1 - j), ← zpow_add₀ ht_ne]
      congr 1; omega
    have hp4 : t ^ (-(m + 1 : ℤ)) * t ^ (2 * m + 1 - j) = t ^ ((m + 1 - (j + 1) : ℕ) : ℤ) := by
      rw [← zpow_natCast t (2 * m + 1 - j), ← zpow_add₀ ht_ne]
      congr 1; omega
    linear_combination (qProdCoeff m α j : ℂ) * (hp1 - hp2 + hp3 - hp4)
  rw [Finset.sum_congr rfl hterm_id]
  -- Summation by parts: ∑_{j=0}^m a_j (D j - D (j+1)) = ∑_{j=0}^m (a_j - a_{j-1}) D j!
  have hsbp : ∀ K : ℕ,
      (∑ j ∈ Finset.range K, (qProdCoeff m α j : ℂ) * (D j - D (j + 1))) =
      (∑ j ∈ Finset.range K,
        ((qProdCoeff m α j - (if j = 0 then 0 else qProdCoeff m α (j - 1)) : ℝ) : ℂ) * D j) -
      (if K = 0 then 0 else (qProdCoeff m α (K - 1) : ℂ) * D K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      cases K with
      | zero => simp; ring
      | succ K => simp; ring
  rw [hsbp (m + 1), if_neg (Nat.succ_ne_zero m), hD_last, mul_zero, sub_zero]

/-- Tail cutoff polynomial `π_s(k) = ∏_{j > s} (w_k - w_j)` on the full `R`-point grid `A_R`. -/
def cutoffPoly {N : ℕ} (hN : 3 ≤ N) (s : Fin (dworkRank N)) (k : Fin (dworkRank N)) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin (dworkRank N) => s.val < j.val),
    ((dworkFullConfig N hN).w k - (dworkFullConfig N hN).w j)

/-- **Lemma 14.3 (`lem:positive-cutoffs`)**: on the full `R`-point Dwork grid, every tail
cutoff polynomial `π_s` is a STRICTLY POSITIVE linear combination of `U_1, ..., U_{R - s}`! -/
theorem cutoffPoly_strict_pos_expansion {N : ℕ} (hN : 3 ≤ N) (s : Fin (dworkRank N)) :
    ∃ coeff : Fin (dworkRank N - s.val) → ℝ,
      (∀ t, 0 < coeff t) ∧
      cutoffPoly hN s = ∑ t : Fin (dworkRank N - s.val),
        coeff t • (dworkFullConfig N hN).Uk (t.val + 1 : ℕ) := by
  let R := dworkRank N
  let C := dworkFullConfig N hN
  let m : ℕ := R - 1 - s.val
  have hm_eq : R - s.val = m + 1 := by omega
  by_cases hm0 : m = 0
  · -- s = R - 1 ⇒ π_s = 1 = 1 • U_1
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    ext k
    have hemp : Finset.univ.filter (fun j : Fin R => s.val < j.val) = ∅ := by
      ext j; simp; omega
    have hcard : R - s.val = 1 := by omega
    rw [cutoffPoly, hemp, Finset.prod_empty, Finset.sum_apply]
    have hsing : (Finset.univ : Finset (Fin (R - s.val))) = {⟨0, by omega⟩} := by
      ext t; simp [Fin.ext_iff]; omega
    rw [hsing, Finset.sum_singleton]
    simp [AngleConfig.oneA]
  · -- m ≥ 1: apply reciprocal_q_product_cheby with α = π / N!
    let α : ℝ := π / (N : ℝ)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hα_pos : 0 < α := div_pos pi_pos hNpos
    have hNeq := dwork_N_eq N hN
    have hα_lt : ((m + 1 : ℕ) : ℝ) * α < π / 2 := by
      dsimp only [α]
      rw [← mul_div_assoc, div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
      have hlt : 2 * ((m + 1 : ℕ) : ℝ) < (N : ℝ) := by
        have : 2 * (m + 1) < N := by
          unfold dworkEps at hNeq; split_ifs at hNeq <;> omega
        exact_mod_cast this
      nlinarith [pi_pos]
    let diff (j : ℕ) : ℝ := qProdCoeff m α j - (if j = 0 then 0 else qProdCoeff m α (j - 1))
    have hdiff_pos : ∀ j ≤ m, 0 < diff j := by
      intro j hj
      dsimp only [diff]
      by_cases hj0 : j = 0
      · subst hj0; simp [qProdCoeff]
      · rw [if_neg hj0]
        linarith [qProdCoeff_strict_inc hα_pos hα_lt (by omega) hj]
    refine ⟨fun t => diff (m - t.val), fun t => hdiff_pos (m - t.val) (by omega), ?_⟩
    ext k
    -- Show cutoffPoly hN s k = ∏_{n=0}^{m-1} (2 cos θ_k + 2 cos (2 (n + 1) α))!
    have hprod_eq : cutoffPoly hN s k =
        ∏ n ∈ Finset.range m, (2 * cos (C.θ k) + 2 * cos (2 * ((n + 1 : ℕ) : ℝ) * α)) := by
      unfold cutoffPoly
      have hRpos : 0 < R := dworkRank_pos hN
      have hbij : (Finset.univ.filter (fun j : Fin R => s.val < j.val)) =
          (Finset.range m).image (fun n => (⟨R - 1 - n, by omega⟩ : Fin R)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hj; exact ⟨R - 1 - j.val, by omega, Fin.ext (by dsimp only [Fin.val]; have := j.isLt; omega)⟩
        · rintro ⟨n, hn, rfl⟩; dsimp; omega
      rw [hbij, Finset.prod_image (fun a ha b hb h => by
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        have hv := congrArg Fin.val h; dsimp at hv; omega)]
      apply Finset.prod_congr rfl
      intro n hn
      have hnlt := Finset.mem_range.mp hn
      -- Check θ_{R - 1 - n} = π - 2 (n + 1) α!
      have hangle : C.θ ⟨R - 1 - n, by omega⟩ = π - 2 * ((n + 1 : ℕ) : ℝ) * α := by
        change dworkAngle N (R - 1 - n) = π - 2 * ((n + 1 : ℕ) : ℝ) * (π / (N : ℝ))
        unfold dworkAngle
        have hnum : 2 * (R - 1 - n) + 1 + dworkEps N = N - 2 * (n + 1) := by
          dsimp only [R] at hNeq ⊢; omega
        have hleN : 2 * (n + 1) ≤ N := by dsimp only [R] at hNeq ⊢; omega
        rw [hnum, Nat.cast_sub hleN]
        push_cast; field_simp [hNpos.ne']
      unfold AngleConfig.w
      rw [hangle, cos_pi_sub]
      ring
    rw [hprod_eq, reciprocal_q_product_cheby hα_pos hα_lt (C.bounds k).1 (C.bounds k).2,
      Finset.sum_apply]
    -- Reindex ∑_{j=0}^m diff j * Uk (m + 1 - j) k = ∑_{t : Fin (R - s)} diff (m - t) * Uk (t + 1) k!
    have hsum_fin : (∑ t : Fin (R - s.val), (diff (m - t.val) • C.Uk (t.val + 1 : ℕ)) k) =
        ∑ t ∈ Finset.range (m + 1), diff (m - t) * C.Uk (t + 1 : ℕ) k := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => diff (m - t) * C.Uk (t + 1 : ℕ) k) (m + 1)]
      refine Fintype.sum_equiv (finCongr hm_eq) _ _ fun t => by simp [finCongr]
    rw [hsum_fin, ← Finset.sum_range_reflect (fun j => diff j * (sin (((m + 1 - j : ℕ) : ℝ) * C.θ k) / sin (C.θ k))) (m + 1)]
    apply Finset.sum_congr rfl
    intro t ht
    have htlt := Finset.mem_range.mp ht
    have h1 : m + 1 - 1 - t = m - t := by omega
    have h2 : m + 1 - (m - t) = t + 1 := by omega
    rw [h1, h2]
    rfl

theorem cutoffPoly_mem_Kmul {N : ℕ} (hN : 3 ≤ N) (s : Fin (dworkRank N)) :
    cutoffPoly hN s ∈ dworkKmul N (dworkRank N) hN (dworkRank_pos hN) le_rfl := by
  obtain ⟨coeff, hpos, heq⟩ := cutoffPoly_strict_pos_expansion hN s
  rw [heq]
  refine Submodule.sum_mem _ fun t _ => ?_
  refine (dworkKmul N (dworkRank N) hN (dworkRank_pos hN) le_rfl).smul_mem (hpos t).le ?_
  exact dwork_Uk_mem_Kmul_of_le hN (dworkRank_pos hN) le_rfl (by omega) (by omega)

/-! ### Section 14.2: Top divided difference, symmetric order intervals, and Proposition H -/

/-- Monic Chebyshev polynomials in `w`: `S_0 = 0`, `S_1 = 1`, `S_{k+2} = (X - 2) S_{k+1} - S_k`. -/
def chebyW : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => (X - Polynomial.C 2) * chebyW (k + 1) - chebyW k

theorem chebyW_eval {r : ℕ} (C : AngleConfig r) (k : ℕ) (i : Fin r) :
    (chebyW k).eval (C.w i) = C.Uk k i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebyW, C.Uk_zero]
    | 1 => simp [chebyW, C.Uk_one, AngleConfig.oneA]
    | k + 2 =>
      simp only [chebyW, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hrec := C.Uk_recurrence (k + 1 : ℕ) i
      have h1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [h1, h2] at hrec
      exact hrec.symm

theorem chebyW_monic_and_deg (k : ℕ) :
    (chebyW (k + 1)).Monic ∧ (chebyW (k + 1)).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact ⟨by simp [chebyW], by simp [chebyW]⟩
    | 1 =>
      have h2 : chebyW 2 = X - Polynomial.C 2 := by simp [chebyW]
      rw [h2]
      exact ⟨Polynomial.monic_X_sub_C 2, Polynomial.natDegree_X_sub_C 2⟩
    | k + 2 =>
      obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      have hprod_m : ((X - Polynomial.C 2) * chebyW (k + 2)).Monic :=
        (Polynomial.monic_X_sub_C 2).mul hm1
      have hprod_d : ((X - Polynomial.C 2) * chebyW (k + 2)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C 2).ne_zero hm1.ne_zero,
          Polynomial.natDegree_X_sub_C, hd1]; omega
      have hlt : (chebyW (k + 1)).degree < ((X - Polynomial.C 2) * chebyW (k + 2)).degree := by
        rw [Polynomial.degree_eq_natDegree hm0.ne_zero, Polynomial.degree_eq_natDegree hprod_m.ne_zero,
          hd0, hprod_d]
        exact_mod_cast (by omega : k < k + 2)
      change ((X - Polynomial.C 2) * chebyW (k + 2) - chebyW (k + 1)).Monic ∧
        ((X - Polynomial.C 2) * chebyW (k + 2) - chebyW (k + 1)).natDegree = k + 2
      refine ⟨hprod_m.sub_of_left hlt, ?_⟩
      exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hd0, hprod_d]; omega)).trans hprod_d

/-- The full-grid top divided difference `ℓ(f) = ∑_k f(k) / ∏_{j ≠ k} (w_k - w_j)` on `A_R`. -/
def topDivDiff {N : ℕ} (hN : 3 ≤ N) : (Fin (dworkRank N) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ k : Fin (dworkRank N),
    f k / ∏ j ∈ Finset.univ.erase k, ((dworkFullConfig N hN).w k - (dworkFullConfig N hN).w j)
  map_add' f g := by simp [add_div, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum, mul_div_assoc]

/-- On `A_R`, `topDivDiff (P ∘ w) = P.coeff (R - 1)` for every polynomial `P` of degree `< R`! -/
theorem topDivDiff_eval_poly {N : ℕ} (hN : 3 ≤ N) (P : ℝ[X]) (hdeg : P.degree < dworkRank N) :
    topDivDiff hN (fun k => P.eval ((dworkFullConfig N hN).w k)) = P.coeff (dworkRank N - 1) := by
  let C := dworkFullConfig N hN
  have hlag := C.lagrange_sum_basis Finset.univ P (by simpa [Fintype.card_fin] using hdeg)
  have hcoeff := congrArg (fun Q : ℝ[X] => Q.coeff (dworkRank N - 1)) hlag
  dsimp only at hcoeff
  rw [Polynomial.finset_sum_coeff] at hcoeff
  rw [← hcoeff]
  change ∑ k : Fin (dworkRank N), _ = _
  apply Finset.sum_congr rfl
  intro k _
  unfold Lagrange.basis Lagrange.basisDivisor
  have hprod : ∏ j ∈ Finset.univ.erase k,
      (Polynomial.C ((C.w k - C.w j)⁻¹) * (X - Polynomial.C (C.w j))) =
      Polynomial.C ((∏ j ∈ Finset.univ.erase k, (C.w k - C.w j))⁻¹) *
        ∏ j ∈ Finset.univ.erase k, (X - Polynomial.C (C.w j)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib]
  rw [hprod, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul]
  have hmonic : (∏ j ∈ Finset.univ.erase k, (X - Polynomial.C (C.w j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg' : (∏ j ∈ Finset.univ.erase k, (X - Polynomial.C (C.w j))).natDegree = dworkRank N - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k), Fintype.card_fin]
  rw [← hdeg', Polynomial.coeff_natDegree, hmonic.leadingCoeff, mul_one, div_eq_mul_inv]

/-- `ℓ(U_j) = δ_{j, R}` for `1 ≤ j ≤ R`! -/
theorem topDivDiff_Uk {N : ℕ} (hN : 3 ≤ N) (j : Fin (dworkRank N)) :
    topDivDiff hN ((dworkFullConfig N hN).Uk (j.val + 1 : ℕ)) =
      if j.val + 1 = dworkRank N then 1 else 0 := by
  have hev : (dworkFullConfig N hN).Uk (j.val + 1 : ℕ) =
      fun k => (chebyW (j.val + 1)).eval ((dworkFullConfig N hN).w k) := by
    ext k; exact (chebyW_eval (dworkFullConfig N hN) (j.val + 1) k).symm
  obtain ⟨hm, hd⟩ := chebyW_monic_and_deg j.val
  have hdeg : (chebyW (j.val + 1)).degree < dworkRank N := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast j.isLt
  rw [hev, topDivDiff_eval_poly hN (chebyW (j.val + 1)) hdeg]
  split_ifs with hlast
  · have h1 : dworkRank N - 1 = j.val := by omega
    have hc : (chebyW (j.val + 1)).coeff j.val =
        (chebyW (j.val + 1)).coeff (chebyW (j.val + 1)).natDegree := congrArg _ hd.symm
    rw [h1, hc, Polynomial.coeff_natDegree, hm.leadingCoeff]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem topDivDiff_nonneg_of_mem_Kmul {N : ℕ} (hN : 3 ≤ N) {f : Fin (dworkRank N) → ℝ}
    (hf : f ∈ dworkKmul N (dworkRank N) hN (dworkRank_pos hN) le_rfl) :
    0 ≤ topDivDiff hN f := by
  rw [dworkKmul] at hf
  refine (HGM.FiniteCertificates.nonnegative_finiteCone_iff (topDivDiff hN) _).mpr ?_ f hf
  intro g hg
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
  change 0 ≤ topDivDiff hN ((dworkFullConfig N hN).Uk (j.val + 1 : ℕ))
  rw [topDivDiff_Uk hN j]
  split_ifs <;> norm_num

/-- Restriction multiplier `z_{i, s}(k) = w_k^{s - i} * π_s(k) * ∏_{j < i} (w_k - w_j)` on `A_R`. -/
def zPoly {N : ℕ} (hN : 3 ≤ N) (i s : Fin (dworkRank N)) (k : Fin (dworkRank N)) : ℝ :=
  (dworkFullConfig N hN).w k ^ (s.val - i.val) * cutoffPoly hN s k *
    ∏ j ∈ Finset.univ.filter (fun j : Fin (dworkRank N) => j.val < i.val),
      ((dworkFullConfig N hN).w k - (dworkFullConfig N hN).w j)

/-- **Equation (3.5)**: `ℓ(z_{i, s} * f) = λ_{[i, s]}(f)` for all `i ≤ s` in `Fin R`! -/
theorem topDivDiff_zPoly_mul {N : ℕ} (hN : 3 ≤ N) {i s : Fin (dworkRank N)} (his : i.val ≤ s.val)
    (f : Fin (dworkRank N) → ℝ) :
    topDivDiff hN (fun k => zPoly hN i s k * f k) =
      (dworkFullConfig N hN).intervalState i s f := by
  let C := dworkFullConfig N hN
  change ∑ k : Fin (dworkRank N),
      (zPoly hN i s k * f k) / ∏ j ∈ Finset.univ.erase k, (C.w k - C.w j) =
    ∑ k ∈ C.intervalSet i s, C.subWeight (C.intervalSet i s) k * f k
  rw [← Finset.sum_subset (Finset.subset_univ (C.intervalSet i s))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk_b := (Finset.mem_filter.mp hk).2
    unfold zPoly cutoffPoly AngleConfig.subWeight
    rw [if_pos hk]
    have hcard : (C.intervalSet i s).card - 1 = s.val - i.val := by
      have hbij : (C.intervalSet i s).card = (Finset.Icc i.val s.val).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          have hm' := Finset.mem_Icc.mp hm
          exact ⟨⟨m, lt_of_le_of_lt hm'.2 s.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1, hm'.2⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    rw [hcard]
    -- Partition Finset.univ.erase k = ((intervalSet i s).erase k) ∪ {j < i} ∪ {j > s}!
    let S_lt := Finset.univ.filter (fun j : Fin (dworkRank N) => j.val < i.val)
    let S_gt := Finset.univ.filter (fun j : Fin (dworkRank N) => s.val < j.val)
    have hd1 : Disjoint ((C.intervalSet i s).erase k) S_lt := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2
      have h2 := (Finset.mem_filter.mp hj2).2; omega
    have hd2 : Disjoint (((C.intervalSet i s).erase k) ∪ S_lt) S_gt := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have h2 := (Finset.mem_filter.mp hj2).2
      rcases Finset.mem_union.mp hj1 with hj1 | hj1
      · have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2; omega
      · have h1 := (Finset.mem_filter.mp hj1).2; omega
    have hunion : Finset.univ.erase k = ((C.intervalSet i s).erase k ∪ S_lt) ∪ S_gt := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        AngleConfig.intervalSet, Finset.mem_filter, true_and, S_lt, S_gt]
      omega
    rw [hunion, Finset.prod_union hd2, Finset.prod_union hd1]
    have hne_lt : (∏ j ∈ S_lt, (C.w k - C.w j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => by
        have h1 := (Finset.mem_filter.mp hj).2
        have hkj := congrArg Fin.val (C.w_injective h); omega
    have hne_gt : (∏ j ∈ S_gt, (C.w k - C.w j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => by
        have h1 := (Finset.mem_filter.mp hj).2
        have hkj := congrArg Fin.val (C.w_injective h); omega
    have hne_mid : (∏ j ∈ (C.intervalSet i s).erase k, (C.w k - C.w j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (C.w_injective h).symm
    change (C.w k ^ (s.val - i.val) * (∏ j ∈ S_gt, (C.w k - C.w j)) *
        (∏ j ∈ S_lt, (C.w k - C.w j)) * f k) / _ = _
    field_simp [hne_lt, hne_gt, hne_mid]
  · -- Outside [i, s], zPoly vanishes!
    intro k _ hknot
    have hk_out : k.val < i.val ∨ s.val < k.val := by
      simp only [AngleConfig.intervalSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_le] at hknot
      by_cases h1 : i.val ≤ k.val
      · right; exact hknot h1
      · left; omega
    have hz0 : zPoly hN i s k = 0 := by
      unfold zPoly cutoffPoly
      rcases hk_out with hlt | hgt
      · have h0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (dworkRank N) => j.val < i.val),
            (C.w k - C.w j)) = 0 :=
          Finset.prod_eq_zero (i := k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (sub_self _)
        rw [h0, mul_zero]
      · have h0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (dworkRank N) => s.val < j.val),
            (C.w k - C.w j)) = 0 :=
          Finset.prod_eq_zero (i := k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) (sub_self _)
        rw [h0, mul_zero, zero_mul]
    rw [hz0, zero_mul, zero_div]

/-- Multiplicative closure of `dworkKmul` on arbitrary elements. -/
theorem dworkKmul_mul_mem {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    {a b : Fin r → ℝ} (ha : a ∈ dworkKmul N r hN hr1 hrR) (hb : b ∈ dworkKmul N r hN hr1 hrR) :
    (fun i => a i * b i) ∈ dworkKmul N r hN hr1 hrR := by
  obtain ⟨fa, hfa, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone _ a).mp ha
  obtain ⟨fb, hfb, hb_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone _ b).mp hb
  have heq : (fun i => (fa.sum fun x rx => rx • x) i * (fb.sum fun y ry => ry • y) i) =
      ∑ x ∈ fa.support, ∑ y ∈ fb.support, (fa x * fb y) • (fun i => x i * y i) := by
    ext i
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x hx => Submodule.sum_mem _ fun y hy => ?_
  have hx' : x ∈ dworkKmulGens N r hN hr1 hrR := hfa hx
  have hy' : y ∈ dworkKmulGens N r hN hr1 hrR := hfb hy
  rw [dworkKmulGens] at hx' hy'
  obtain ⟨jx, _, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨jy, _, rfl⟩ := Finset.mem_image.mp hy'
  exact (dworkKmul N r hN hr1 hrR).smul_mem (mul_nonneg (ha_nn _) (hb_nn _))
    (dwork_Uk_mul_mem_Kmul hN hr1 hrR (by omega) (by omega) (by omega) (by omega))

/-- **Lemma 14.2 (`lem:domination-reduction`) & Proposition H (`prop:domination`)** on the full grid:
`|λ_{[i, s]}(f)| ≤ λ_{[0, s]}(f)` for all `f ∈ Kmul_R` and `i ≤ s`. -/
theorem dwork_domination_full {N : ℕ} (hN : 3 ≤ N) {f : Fin (dworkRank N) → ℝ}
    (hf : f ∈ dworkKmul N (dworkRank N) hN (dworkRank_pos hN) le_rfl)
    {i s : Fin (dworkRank N)} (his : i.val ≤ s.val) :
    |(dworkFullConfig N hN).intervalState i s f| ≤
      (dworkFullConfig N hN).intervalState ⟨0, dworkRank_pos hN⟩ s f := by
  let R := dworkRank N
  let C := dworkFullConfig N hN
  let K := dworkKmul N R hN (dworkRank_pos hN) le_rfl
  -- Symmetric order interval multiplication: u ± x ∈ K, v ± y ∈ K ⇒ uv ± xy ∈ K!
  have hsym_mul : ∀ u x v y : Fin R → ℝ,
      u + x ∈ K → u - x ∈ K → v + y ∈ K → v - y ∈ K →
      (fun k => u k * v k + x k * y k) ∈ K ∧ (fun k => u k * v k - x k * y k) ∈ K := by
    intro u x v y hux1 hux2 hvy1 hvy2
    have hplus : (fun k => u k * v k + x k * y k) =
        ((1 / 2 : ℝ) • ((fun k => (u + x) k * (v + y) k) + (fun k => (u - x) k * (v - y) k))) := by
      ext k; simp; ring
    have hminus : (fun k => u k * v k - x k * y k) =
        ((1 / 2 : ℝ) • ((fun k => (u + x) k * (v - y) k) + (fun k => (u - x) k * (v + y) k))) := by
      ext k; simp; ring
    rw [hplus, hminus]
    exact ⟨K.smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (K.add_mem (dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl hux1 hvy1)
        (dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl hux2 hvy2)),
      K.smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) (K.add_mem (dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl hux1 hvy2)
        (dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl hux2 hvy1))⟩
  -- Each head factor w - w_j • 1 lies in [-w, w]!
  have hhead : ∀ j : Fin R,
      C.w + (C.w - C.w j • C.oneA) ∈ K ∧ C.w - (C.w - C.w j • C.oneA) ∈ K := by
    intro j
    have h1 : C.w + (C.w - C.w j • C.oneA) = (4 - C.w j) • C.oneA + (2 : ℝ) • C.Uk 2 := by
      ext k; simp [C.w_eq_two_one_add_Uk_two, AngleConfig.oneA]; ring
    have h2 : C.w - (C.w - C.w j • C.oneA) = C.w j • C.oneA := by ext k; simp
    rw [h1, h2]
    exact ⟨K.add_mem (K.smul_mem (by linarith [C.w_lt_four j]) (dwork_oneA_mem_Kmul hN (dworkRank_pos hN) le_rfl))
        (K.smul_mem (by norm_num : (0 : ℝ) ≤ 2) (dwork_Uk_two_mem_Kmul hN (dworkRank_pos hN) le_rfl)),
      K.smul_mem (C.w_pos j).le (dwork_oneA_mem_Kmul hN (dworkRank_pos hN) le_rfl)⟩
  -- Induct over m ≤ i.val on the product ∏_{j < m} (w - w_j) vs w^m!
  have hprod_bound : ∀ m (hm : m ≤ R),
      let U : Fin R → ℝ := fun k => C.w k ^ m
      let X : Fin R → ℝ := fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < m), (C.w k - C.w j)
      U + X ∈ K ∧ U - X ∈ K := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun j : Fin R => j.val < 0) = ∅ := by ext j; simp
      dsimp only
      simp only [pow_zero, hemp, Finset.prod_empty]
      have h1 : (fun _ : Fin R => (1 : ℝ)) + (fun _ => 1) = (2 : ℝ) • C.oneA := by
        ext k; simp [AngleConfig.oneA]; ring
      have h2 : (fun _ : Fin R => (1 : ℝ)) - (fun _ => 1) = 0 := by ext k; simp
      rw [h1, h2]
      exact ⟨K.smul_mem (by norm_num : (0 : ℝ) ≤ 2) (dwork_oneA_mem_Kmul hN (dworkRank_pos hN) le_rfl), K.zero_mem⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨ha1, ha2⟩ := hhead ⟨m, by omega⟩
      have hstep := hsym_mul _ _ C.w (C.w - C.w ⟨m, by omega⟩ • C.oneA) h1 h2 ha1 ha2
      have hfilt : Finset.univ.filter (fun j : Fin R => j.val < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin R => j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m, by omega⟩ : Fin R) ∉ Finset.univ.filter (fun j : Fin R => j.val < m) := by simp
      have heq1 : (fun k => C.w k ^ (m + 1)) +
          (fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < m + 1), (C.w k - C.w j)) =
          fun k => C.w k ^ m * C.w k +
            (∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < m), (C.w k - C.w j)) *
              (C.w - C.w ⟨m, by omega⟩ • C.oneA) k := by
        ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, AngleConfig.oneA,
          mul_one, pow_succ, hfilt, Finset.prod_insert hnot]; ring
      have heq2 : (fun k => C.w k ^ (m + 1)) -
          (fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < m + 1), (C.w k - C.w j)) =
          fun k => C.w k ^ m * C.w k -
            (∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < m), (C.w k - C.w j)) *
              (C.w - C.w ⟨m, by omega⟩ • C.oneA) k := by
        ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, AngleConfig.oneA,
          mul_one, pow_succ, hfilt, Finset.prod_insert hnot]; ring
      dsimp only
      rw [heq1, heq2]; exact hstep
  -- Multiply by w^{s - i} * π_s * f ∈ K!
  have hbase_mem : (fun k => C.w k ^ (s.val - i.val) * cutoffPoly hN s k * f k) ∈ K := by
    have hw_pow : ∀ d : ℕ, (fun k => C.w k ^ d) ∈ K := by
      intro d
      induction d with
      | zero => simpa [AngleConfig.oneA] using dwork_oneA_mem_Kmul hN (dworkRank_pos hN) le_rfl
      | succ d ih =>
        have : (fun k => C.w k ^ (d + 1)) = fun k => C.w k ^ d * C.w k := by ext k; rw [pow_succ]
        rw [this]
        exact dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl ih (dwork_w_mem_Kmul hN (dworkRank_pos hN) le_rfl)
    exact dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl
      (dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl (hw_pow (s.val - i.val)) (cutoffPoly_mem_Kmul hN s)) hf
  obtain ⟨hp1, hp2⟩ := hprod_bound i.val i.isLt.le
  have hplus_K : (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k + zPoly hN i s k * f k) ∈ K := by
    have heq : (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k + zPoly hN i s k * f k) =
        fun k => ((fun k => C.w k ^ i.val) + (fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < i.val), (C.w k - C.w j))) k *
          (C.w k ^ (s.val - i.val) * cutoffPoly hN s k * f k) := by
      ext k
      have hemp0 : Finset.univ.filter (fun j : Fin (dworkRank N) => j.val < 0) = ∅ := by ext j; simp
      dsimp only [C, R]
      simp only [zPoly, hemp0, Finset.prod_empty, mul_one, Nat.sub_zero, Pi.add_apply]
      have hpow : (dworkFullConfig N hN).w k ^ s.val =
          (dworkFullConfig N hN).w k ^ i.val * (dworkFullConfig N hN).w k ^ (s.val - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le his]
      rw [hpow]; ring
    rw [heq]
    exact dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl hp1 hbase_mem
  have hminus_K : (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k - zPoly hN i s k * f k) ∈ K := by
    have heq : (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k - zPoly hN i s k * f k) =
        fun k => ((fun k => C.w k ^ i.val) - (fun k => ∏ j ∈ Finset.univ.filter (fun j : Fin R => j.val < i.val), (C.w k - C.w j))) k *
          (C.w k ^ (s.val - i.val) * cutoffPoly hN s k * f k) := by
      ext k
      have hemp0 : Finset.univ.filter (fun j : Fin (dworkRank N) => j.val < 0) = ∅ := by ext j; simp
      dsimp only [C, R]
      simp only [zPoly, hemp0, Finset.prod_empty, mul_one, Nat.sub_zero, Pi.sub_apply]
      have hpow : (dworkFullConfig N hN).w k ^ s.val =
          (dworkFullConfig N hN).w k ^ i.val * (dworkFullConfig N hN).w k ^ (s.val - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le his]
      rw [hpow]; ring
    rw [heq]
    exact dworkKmul_mul_mem hN (dworkRank_pos hN) le_rfl hp2 hbase_mem
  have hge1 := topDivDiff_nonneg_of_mem_Kmul hN hplus_K
  have hge2 := topDivDiff_nonneg_of_mem_Kmul hN hminus_K
  have hadd : (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k + zPoly hN i s k * f k) =
      (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k) + (fun k => zPoly hN i s k * f k) := rfl
  have hsub : (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k - zPoly hN i s k * f k) =
      (fun k => zPoly hN ⟨0, dworkRank_pos hN⟩ s k * f k) - (fun k => zPoly hN i s k * f k) := rfl
  rw [hadd, map_add, topDivDiff_zPoly_mul hN (Nat.zero_le _) f, topDivDiff_zPoly_mul hN his f] at hge1
  rw [hsub, map_sub, topDivDiff_zPoly_mul hN (Nat.zero_le _) f, topDivDiff_zPoly_mul hN his f] at hge2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Strict positivity on generators**: for every `1 ≤ j ≤ R` and `s : Fin R`,
`0 < λ_{[0, s]}(U_j)`!
*Proof:* By Lemma 14.3, `π_s` has strictly positive coefficients on `U_1, ..., U_{R - s}`;
multiplying `s` times by `w = 2 U_1 + U_2` gives `z_{0, s} = w^s * π_s = ∑_{t=1}^R c_t U_t`
with ALL `c_t > 0`. Choosing `t = R + 1 - j` gives `U_j * U_t` with top index `R` (no overflow
or folding!), so `ℓ(U_j * U_t) = 1`, hence `λ_{[0, s]}(U_j) = ℓ(z_{0, s} * U_j) ≥ c_t > 0`! -/
theorem dwork_intervalState_Uk_pos {N : ℕ} (hN : 3 ≤ N) (s j : Fin (dworkRank N)) :
    0 < (dworkFullConfig N hN).intervalState ⟨0, dworkRank_pos hN⟩ s
      ((dworkFullConfig N hN).Uk (j.val + 1 : ℕ)) := by
  let R := dworkRank N
  let C := dworkFullConfig N hN
  let K := dworkKmul N R hN (dworkRank_pos hN) le_rfl
  -- Induct on d = 0..s.val: w^d * π_s has strictly positive coeffs on U_1..U_{R - s + d}!
  have hstep : ∀ d (hd : d ≤ s.val),
      ∃ coeff : Fin (R - s.val + d) → ℝ,
        (∀ t, 0 < coeff t) ∧
        (fun k => C.w k ^ d * cutoffPoly hN s k) =
          ∑ t : Fin (R - s.val + d), coeff t • C.Uk (t.val + 1 : ℕ) := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨coeff, hpos, heq⟩ := cutoffPoly_strict_pos_expansion hN s
      refine ⟨fun t => coeff ⟨t.val, by omega⟩, fun t => hpos _, ?_⟩
      ext k; simp only [pow_zero, one_mul, heq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    | succ d ih =>
      intro hd
      obtain ⟨c, hc_pos, hceq⟩ := ih (by omega)
      -- Multiply by w = 2 U_1 + U_2:
      -- For t = 0: w * U_1 = 2 U_1 + U_2.
      -- For t ≥ 1: w * U_{t+1} = 2 U_{t+1} + U_t + U_{t+2}.
      -- Notice every new coefficient on 0..(R - s + d) is strictly positive!
      let m := R - s.val + d
      let c_new (u : Fin (R - s.val + (d + 1))) : ℝ :=
        (if hu : u.val < m then 2 * c ⟨u.val, hu⟩ else 0) +
        (if hu1 : u.val + 1 < m then c ⟨u.val + 1, hu1⟩ else 0) +
        (if hu2 : 0 < u.val then c ⟨u.val - 1, by omega⟩ else 0)
      have hc_new_pos : ∀ u, 0 < c_new u := by
        intro u
        dsimp only [c_new]
        by_cases hu : u.val < m
        · have h1 : 0 < 2 * c ⟨u.val, hu⟩ := by linarith [hc_pos ⟨u.val, hu⟩]
          have h2 : 0 ≤ (if hu1 : u.val + 1 < m then c ⟨u.val + 1, hu1⟩ else 0) := by
            split_ifs with h; exact (hc_pos _).le; exact le_rfl
          have h3 : 0 ≤ (if hu2 : 0 < u.val then c ⟨u.val - 1, by omega⟩ else 0) := by
            split_ifs with h; exact (hc_pos _).le; exact le_rfl
          rw [dif_pos hu]; linarith
        · have hu_eq : u.val = m := by omega
          have hm_pos : 0 < m := by omega
          have h1 : 0 < c ⟨u.val - 1, by omega⟩ := hc_pos _
          rw [dif_neg hu, dif_neg (by omega), dif_pos (by omega)]
          linarith
      refine ⟨c_new, hc_new_pos, ?_⟩
      ext k
      have hmul : C.w k ^ (d + 1) * cutoffPoly hN s k = C.w k * (C.w k ^ d * cutoffPoly hN s k) := by
        rw [pow_succ]; ring
      have hceqk := congrFun hceq k
      rw [hmul, hceqk, Finset.sum_apply, Finset.mul_sum, Finset.sum_apply]
      -- Expand C.w k * U_{t+1} k = 2 U_{t+1} k + U_t k + U_{t+2} k!
      have hwUk : ∀ t : Fin m,
          C.w k * (c t * C.Uk (t.val + 1 : ℕ) k) =
          (2 * c t) * C.Uk (t.val + 1 : ℕ) k +
          c t * C.Uk (t.val + 2 : ℕ) k +
          (if h0 : 0 < t.val then c t * C.Uk t.val k else 0) := by
        intro t
        have hrec := C.Uk_recurrence (t.val + 1 : ℕ) k
        have h1 : ((t.val + 1 : ℕ) : ℤ) + 1 = ((t.val + 2 : ℕ) : ℤ) := by push_cast; ring
        have h2 : ((t.val + 1 : ℕ) : ℤ) - 1 = (t.val : ℤ) := by push_cast; ring
        rw [h1, h2] at hrec
        split_ifs with h0
        · linear_combination -c t * hrec
        · have ht0 : t.val = 0 := by omega
          rw [ht0, Nat.cast_zero, C.Uk_zero, Pi.zero_apply] at hrec
          rw [ht0]
          linear_combination -c t * hrec
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [hwUk, Finset.sum_add_distrib]
      -- Split RHS sum into 3 sums matching the 3 pieces of c_new!
      have hrhs_split :
          (∑ u : Fin (R - s.val + (d + 1)), c_new u * C.Uk (u.val + 1 : ℕ) k) =
          (∑ u : Fin (R - s.val + (d + 1)), (if hu : u.val < m then 2 * c ⟨u.val, hu⟩ * C.Uk (u.val + 1 : ℕ) k else 0)) +
          (∑ u : Fin (R - s.val + (d + 1)), (if hu1 : u.val + 1 < m then c ⟨u.val + 1, hu1⟩ * C.Uk (u.val + 1 : ℕ) k else 0)) +
          (∑ u : Fin (R - s.val + (d + 1)), (if hu2 : 0 < u.val then c ⟨u.val - 1, by omega⟩ * C.Uk (u.val + 1 : ℕ) k else 0)) := by
        simp only [c_new, add_mul, Finset.sum_add_distrib]
        congr 1; congr 1
        · apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
        · apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
        · apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      rw [hrhs_split]
      -- Match each of the 3 sums by bijecting Fin m into Fin (m + 1)!
      have hs1 : (∑ t : Fin m, 2 * c t * C.Uk (t.val + 1 : ℕ) k) =
          ∑ u : Fin (R - s.val + (d + 1)), if hu : u.val < m then 2 * c ⟨u.val, hu⟩ * C.Uk (u.val + 1 : ℕ) k else 0 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun u : Fin (R - s.val + (d + 1)) => u.val < m) Finset.univ)
          (fun u _ hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact dif_neg hu)]
        refine Finset.sum_bij (fun t _ => (⟨t.val, by omega⟩ : Fin (R - s.val + (d + 1))))
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun u hu => ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun t _ => by simp [t.isLt])
      have hs2 : (∑ t : Fin m, c t * C.Uk (t.val + 2 : ℕ) k) =
          ∑ u : Fin (R - s.val + (d + 1)), if hu2 : 0 < u.val then c ⟨u.val - 1, by omega⟩ * C.Uk (u.val + 1 : ℕ) k else 0 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun u : Fin (R - s.val + (d + 1)) => 0 < u.val) Finset.univ)
          (fun u _ hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact dif_neg hu)]
        refine Finset.sum_bij (fun t _ => (⟨t.val + 1, by omega⟩ : Fin (R - s.val + (d + 1))))
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun u hu => by
            have hu0 := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun t _ => by
            simp only [dif_pos (Nat.succ_pos t.val), Nat.add_sub_cancel, Fin.eta])
      have hs3 : (∑ t : Fin m, if h0 : 0 < t.val then c t * C.Uk t.val k else 0) =
          ∑ u : Fin (R - s.val + (d + 1)), if hu1 : u.val + 1 < m then c ⟨u.val + 1, hu1⟩ * C.Uk (u.val + 1 : ℕ) k else 0 := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin m => 0 < t.val) Finset.univ)
          (fun t _ ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact dif_neg ht)]
        rw [← Finset.sum_subset (Finset.filter_subset (fun u : Fin (R - s.val + (d + 1)) => u.val + 1 < m) Finset.univ)
          (fun u _ hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact dif_neg hu)]
        refine Finset.sum_bij (fun t _ => (⟨t.val - 1, by omega⟩ : Fin (R - s.val + (d + 1))))
          (fun t ht => by
            have := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a ha b hb h => by
            have ha0 := (Finset.mem_filter.mp ha).2
            have hb0 := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun u hu => by
            have hu1 := (Finset.mem_filter.mp hu).2
            exact ⟨⟨u.val + 1, hu1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos u.val⟩,
              Fin.ext (Nat.add_sub_cancel u.val 1)⟩)
          (fun t ht => by
            have ht0 := (Finset.mem_filter.mp ht).2
            have h1 : t.val - 1 + 1 = t.val := by omega
            simp only [dif_pos ht0, h1, dif_pos t.isLt, Fin.eta])
      linarith
  obtain ⟨c, hc_pos, hceq⟩ := hstep s.val le_rfl
  -- Note zPoly hN ⟨0, _⟩ s = w^s * cutoffPoly hN s = ∑_{t : Fin R} c t • U_{t+1}!
  have hz0_eq : zPoly hN ⟨0, dworkRank_pos hN⟩ s = fun k => C.w k ^ s.val * cutoffPoly hN s k := by
    ext k
    dsimp only [C]
    simp [zPoly]
  rw [← topDivDiff_zPoly_mul hN (Nat.zero_le _) _, hz0_eq, hceq]
  have hmul_sum : (fun k => (∑ t : Fin (R - s.val + s.val), c t • C.Uk (t.val + 1 : ℕ)) k * C.Uk (j.val + 1 : ℕ) k) =
      ∑ t : Fin (R - s.val + s.val), c t • (fun k => C.Uk (t.val + 1 : ℕ) k * C.Uk (j.val + 1 : ℕ) k) := by
    ext k; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hmul_sum, map_sum]
  -- Every term has nonneg topDivDiff, and the matching index t₀ = R - 1 - j has topDivDiff = 1!
  let t₀ : Fin (R - s.val + s.val) := ⟨R - 1 - j.val, by omega⟩
  have ht₀_val : topDivDiff hN (fun k => C.Uk (t₀.val + 1 : ℕ) k * C.Uk (j.val + 1 : ℕ) k) = 1 := by
    let a := min (t₀.val + 1) (j.val + 1)
    let b := max (t₀.val + 1) (j.val + 1)
    have hprod_eq : (fun k => C.Uk (t₀.val + 1 : ℕ) k * C.Uk (j.val + 1 : ℕ) k) =
        ∑ u ∈ Finset.range a, C.Uk ((b - a + 1 + 2 * u : ℕ) : ℤ) := by
      ext k
      rw [Finset.sum_apply]
      rcases le_total (t₀.val + 1) (j.val + 1) with hle | hle
      · rw [show a = t₀.val + 1 from min_eq_left hle, show b = j.val + 1 from max_eq_right hle]
        exact C.Uk_mul_eq_sum hle k
      · rw [mul_comm, show a = j.val + 1 from min_eq_right hle, show b = t₀.val + 1 from max_eq_left hle]
        exact C.Uk_mul_eq_sum hle k
    rw [hprod_eq, map_sum]
    -- Top term u = a - 1 has index b - a + 1 + 2(a - 1) = a + b - 1 = (t₀ + 1) + (j + 1) - 1 = R!
    have ha_pos : 1 ≤ a := by dsimp [a]; omega
    have hab_le : a ≤ b := by dsimp [a, b]; omega
    have hab_sum : a + b = R + 1 := by
      dsimp only [a, b, t₀]
      rcases le_total (R - 1 - j.val + 1) (j.val + 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; omega
      · rw [min_eq_right hle, max_eq_left hle]; omega
    have hsplit_a : (∑ u ∈ Finset.range a, topDivDiff hN (C.Uk ((b - a + 1 + 2 * u : ℕ) : ℤ))) =
        (∑ u ∈ Finset.range (a - 1), topDivDiff hN (C.Uk ((b - a + 1 + 2 * u : ℕ) : ℤ))) +
        topDivDiff hN (C.Uk ((b - a + 1 + 2 * (a - 1) : ℕ) : ℤ)) := by
      have ha1 : a = (a - 1) + 1 := by omega
      simpa only [← ha1] using
        Finset.sum_range_succ (fun u => topDivDiff hN (C.Uk ((b - a + 1 + 2 * u : ℕ) : ℤ))) (a - 1)
    rw [hsplit_a]
    have hprev0 : (∑ u ∈ Finset.range (a - 1), topDivDiff hN (C.Uk ((b - a + 1 + 2 * u : ℕ) : ℤ))) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      have hult := Finset.mem_range.mp hu
      have hidx : b - a + 1 + 2 * u = (b - a + 2 * u) + 1 := by omega
      have hltR : b - a + 2 * u < R := by omega
      have h := topDivDiff_Uk hN ⟨b - a + 2 * u, hltR⟩
      rw [if_neg (by dsimp only [Fin.val]; omega)] at h
      simpa [hidx] using h
    rw [hprev0, zero_add]
    have htop : b - a + 1 + 2 * (a - 1) = (R - 1) + 1 := by omega
    have h := topDivDiff_Uk hN ⟨R - 1, by have := dworkRank_pos hN; omega⟩
    rw [if_pos (by dsimp only [Fin.val]; have := dworkRank_pos hN; omega)] at h
    simpa [htop] using h
  have hterm_nn : ∀ t : Fin (R - s.val + s.val),
      0 ≤ topDivDiff hN (c t • fun k => C.Uk (t.val + 1 : ℕ) k * C.Uk (j.val + 1 : ℕ) k) := by
    intro t
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hc_pos t).le
      (topDivDiff_nonneg_of_mem_Kmul hN
        (dwork_Uk_mul_mem_Kmul hN (dworkRank_pos hN) le_rfl (by omega) (by omega) (by omega) (by omega)))
  have hsingle := Finset.single_le_sum (fun t _ => hterm_nn t) (Finset.mem_univ t₀)
  rw [map_smul, smul_eq_mul, ht₀_val, mul_one] at hsingle
  linarith [hc_pos t₀]

/-- **Complete packaging of Section 14 into `AngleConfig.KernelConeData`** for every `N ≥ 3` and `1 ≤ r ≤ R`! -/
def dworkKernelConeData (N r : ℕ) (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).KernelConeData where
  K_gens := dworkKmulGens N r hN hr1 hrR
  K_mul_closed := by
    intro a ha b hb
    obtain ⟨ja, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨jb, _, rfl⟩ := Finset.mem_image.mp hb
    exact dwork_Uk_mul_mem_Kmul hN hr1 hrR (by omega) (by omega) (by omega) (by omega)
  one_mem := dwork_oneA_mem_Kmul hN hr1 hrR
  w_mem := dwork_w_mem_Kmul hN hr1 hrR
  domination_gens := by
    intro f hf s
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    let Cr := dworkConfig N r hN hr1 hrR
    let CR := dworkFullConfig N hN
    have hcomm : ∀ x : Fin r → ℝ, (fun i => Cr.Uk (j.val + 1 : ℕ) i * x i) =
        fun i => x i * Cr.Uk (j.val + 1 : ℕ) i := fun x => by ext i; ring
    have hdom_all : ∀ k : Fin r,
        |Cr.tailState k (fun i => Cr.Uk (j.val + 1 : ℕ) i * Cr.partialUnit s i)| ≤
          Cr.lambdaTheta (fun i => Cr.Uk (j.val + 1 : ℕ) i * Cr.partialUnit s i) := by
      intro k
      rw [hcomm, Cr.tailState_mul_partialUnit, ← Cr.tailState_zero, Cr.tailState_mul_partialUnit]
      simp only [Nat.zero_le, ↓reduceIte]
      have htop : Cr.intervalState ⟨0, hr1⟩ s (Cr.Uk (j.val + 1 : ℕ)) =
          CR.intervalState ⟨0, dworkRank_pos hN⟩ ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩
            (CR.Uk (j.val + 1 : ℕ)) := by
        rw [restrictGrid_Uk hN hr1 hrR]
        exact restrictGrid_intervalState hN hr1 hrR ⟨0, hr1⟩ s _
      rw [htop]
      split_ifs with hks
      · rw [restrictGrid_Uk hN hr1 hrR, restrictGrid_intervalState hN hr1 hrR k s _]
        exact dwork_domination_full hN
          (dwork_Uk_mem_Kmul_of_le hN (dworkRank_pos hN) le_rfl (by omega) (by omega)) hks
      · rw [abs_zero]
        exact (dwork_intervalState_Uk_pos hN ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩ j).le
    have h0_nn : 0 ≤ Cr.lambdaTheta (fun i => Cr.Uk (j.val + 1 : ℕ) i * Cr.partialUnit s i) :=
      le_trans (abs_nonneg _) (hdom_all ⟨0, hr1⟩)
    exact ⟨h0_nn, fun k => le_trans (le_abs_self _) (hdom_all k)⟩
  K_gens_pos := by
    intro f hf s _
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    let Cr := dworkConfig N r hN hr1 hrR
    let CR := dworkFullConfig N hN
    have hcomm : (fun i => Cr.Uk (j.val + 1 : ℕ) i * Cr.partialUnit s i) =
        fun i => Cr.partialUnit s i * Cr.Uk (j.val + 1 : ℕ) i := by ext i; ring
    rw [hcomm, ← Cr.tailState_zero, Cr.tailState_mul_partialUnit]
    simp only [Nat.zero_le, ↓reduceIte]
    rw [restrictGrid_Uk hN hr1 hrR, restrictGrid_intervalState hN hr1 hrR ⟨0, hr1⟩ s _]
    exact dwork_intervalState_Uk_pos hN ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩ j

/-- **Proposition H (`prop:domination`)**: for every `N ≥ 3`, `1 ≤ r ≤ R`, and every
`x ∈ M^u = Kmul * M_0^u`, we have `|λ_i(x)| ≤ λ_1(x)` (and in particular `0 ≤ λ_1(x)`). -/
theorem proposition_H_domination {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r) (hrR : r ≤ dworkRank N)
    (x : Fin r → ℝ) (hx : x ∈ (dworkKernelConeData N r hN hr1 hrR).Mu) (k : Fin r) :
    |(dworkConfig N r hN hr1 hrR).tailState k x| ≤
      (dworkConfig N r hN hr1 hrR).lambdaTheta x := by
  let KD := dworkKernelConeData N r hN hr1 hrR
  let Cr := dworkConfig N r hN hr1 hrR
  let CR := dworkFullConfig N hN
  obtain ⟨a, hsupp, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone KD.MuGens x).mp hx
  rw [Finsupp.sum, map_sum, map_sum]
  calc |∑ y ∈ a.support, Cr.tailState k (a y • y)|
      ≤ ∑ y ∈ a.support, |Cr.tailState k (a y • y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ a.support, Cr.lambdaTheta (a y • y) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg (ha_nn y)]
        apply mul_le_mul_of_nonneg_left _ (ha_nn y)
        have hy' := Finset.mem_filter.mp (hsupp hy)
        obtain ⟨⟨g, s⟩, hgs, rfl⟩ := Finset.mem_image.mp hy'.1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hgs).1
        have hcomm : (fun i => Cr.Uk (j.val + 1 : ℕ) i * Cr.partialUnit s i) =
            fun i => Cr.partialUnit s i * Cr.Uk (j.val + 1 : ℕ) i := by ext i; ring
        rw [hcomm, Cr.tailState_mul_partialUnit, ← Cr.tailState_zero, Cr.tailState_mul_partialUnit]
        simp only [Nat.zero_le, ↓reduceIte]
        rw [restrictGrid_Uk hN hr1 hrR, restrictGrid_intervalState hN hr1 hrR ⟨0, hr1⟩ s _]
        split_ifs with hks
        · rw [restrictGrid_intervalState hN hr1 hrR k s _]
          exact dwork_domination_full hN
            (dwork_Uk_mem_Kmul_of_le hN (dworkRank_pos hN) le_rfl (by omega) (by omega)) hks
        · rw [abs_zero]
          exact (dwork_intervalState_Uk_pos hN ⟨s.val, lt_of_lt_of_le s.isLt hrR⟩ j).le

end HGM.Dwork
