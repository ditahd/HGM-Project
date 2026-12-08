import HGM.Lorentzian.CuspData.CuspReflection
import HGM.Lorentzian.CuspData.RemainingCuspData
import HGM.Lorentzian.CuspData.CompatibleCuspData
import HGM.Lorentzian.UniversalADE.Cases

/-!
# Part II, §10: Explicit Cusp-Quotient, Cartan-Path, and Table 6 Certificates

This module certifies all remaining §5 cases via fast `List`-based kernel checks (`decide +kernel`,
zero `native_decide`, zero `sorry`, zero global `axiom`), bridging cleanly through
`HGM.Lorentzian.CuspReflection`:

1. **Proposition 5.2 (`doubled_E8_cusp`)**: all 30 doubled-`E_8` degree-17 cusp-quotient
   classes, using exact compatible-cusp horoball certificates.
2. **Corollary 5.6(ii) (`deg9_cusp_quotients_thin`)**: all 6 degree-9 cusp-quotient classes
   (`A1.1.1.4.12_B2.24`, `A1.1.1.4.12_B2.20`, `A1.1.1.6.8_B2.20`, `A1.1.1.4.8_B2.24`, `A1.1.1.4.8_B2.20`, `A1.1.1.3.4.6_B2.24`). The three cases `A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.24`, `A1.1.1.4.8_B2.20`
   reuse the ADE proofs; `A1.1.1.4.12_B2.24`, `A1.1.1.6.8_B2.20`, `A1.1.1.3.4.6_B2.24` use exact compatible-cusp horoball certificates.
3. **Corollary 5.6(i) (`cartan_path_25_thin`)**: all 23 additional norm-2 graph classes +
   `A1.1.1.7_B2.2.2.6.10` (in `L_0`) + `A1.1.1.5_B2.3.12` (2-step Cartan path in the index-3 overlattice `L^+`),
   unconditionally proved using the 25 finite horoball certificates in `RemainingCuspData`.
4. **Table 6 (`table_6_reflective_isometries`)** (unconditional): all 12 exact unimodular
   reflective orbit-lattice isometries `Uᵀ (-G_{L_0}) U = G_ref`.
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.OrbitBridge
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.SeparatorCert
open HGM.Lorentzian.CuspReflection
open scoped BigOperators Matrix

namespace HGM.Lorentzian.CuspReflectionData

/-! ### 1. Algebraic orbit-matrix lemmas & fast `List`-based kernel bridges -/

/-- Exact inverse of the companion matrix `orbXMat d` when `d 0 = 1` and `d n = -1`. -/
def orbXInvMat {n : ℕ} (d : Fin (n + 1) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val = 0 then (if i.val + 1 < n then -d ⟨i.val + 1, by omega⟩ else 1)
    else if i.val + 1 = j.val then 1 else 0

theorem orbUMat_sq_entry {n : ℕ} (q : Fin n → ℤ) (hn : 0 < n) (hq0 : q ⟨0, hn⟩ = 2)
    (i j : Fin n) :
    intMatMul (orbUMat q) (orbUMat q) i j = if i = j then 1 else 0 := by
  rw [intMatMul_eq_mul, Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    subst hi_eq
    simp only [orbUMat, Matrix.of_apply, ↓reduceIte]
    have hsplit : (∑ k : Fin n, ((if (⟨0, hn⟩ : Fin n) = k then (1 : ℤ) else 0) - q k) *
        ((if k = j then (1 : ℤ) else 0) - if k.val = 0 then q j else 0)) =
        (if (⟨0, hn⟩ : Fin n) = j then (1 : ℤ) else 0) - q j - q j + q ⟨0, hn⟩ * q j := by
      have h1 : ∀ k : Fin n,
          ((if (⟨0, hn⟩ : Fin n) = k then (1 : ℤ) else 0) - q k) *
            ((if k = j then (1 : ℤ) else 0) - if k.val = 0 then q j else 0) =
          (if (⟨0, hn⟩ : Fin n) = k then (if k = j then (1 : ℤ) else 0) - if k.val = 0 then q j else 0 else 0) -
          (if k = j then q k else 0) +
          (if k.val = 0 then q k * q j else 0) := fun k => by split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : (∑ k : Fin n, if (⟨0, hn⟩ : Fin n) = k then
          (if k = j then (1 : ℤ) else 0) - if k.val = 0 then q j else 0 else 0) =
          (if (⟨0, hn⟩ : Fin n) = j then (1 : ℤ) else 0) - q j := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : (∑ k : Fin n, if k = j then q k else 0) = q j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s3 : (∑ k : Fin n, if k.val = 0 then q k * q j else 0) = q ⟨0, hn⟩ * q j := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2, s3]
    rw [hsplit, hq0]; ring
  · simp only [orbUMat, Matrix.of_apply, hi0, ↓reduceIte, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp [hi0]
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem orbUMat_orth_entry {n : ℕ} (q : Fin n → ℤ) (hn : 0 < n) (hq0 : q ⟨0, hn⟩ = 2) (i j : Fin n) :
    intMatMul (intMatMul (orbUMat q).transpose (orbGramMat q)) (orbUMat q) i j = orbGramMat q i j := by
  rw [intMatMul_eq_mul, intMatMul_eq_mul]
  have hL : ∀ k : Fin n, ((orbUMat q).transpose * orbGramMat q) i k =
      orbGramMat q i k - q i * q k := fun k => by
    rw [Matrix.mul_apply]
    have hterm : ∀ t : Fin n, (orbUMat q).transpose i t * orbGramMat q t k =
        (if t = i then orbGramMat q t k else 0) - (if t.val = 0 then q i * orbGramMat q t k else 0) := fun t => by
      simp only [Matrix.transpose_apply, orbUMat, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have s1 : (∑ t : Fin n, if t = i then orbGramMat q t k else 0) = orbGramMat q i k := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : (∑ t : Fin n, if t.val = 0 then q i * orbGramMat q t k else 0) = q i * q k := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [orbGramMat]
      · intro t _ ht; have : t.val ≠ 0 := fun h => ht (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1, s2]
  rw [Matrix.mul_apply]
  simp_rw [hL]
  have hterm : ∀ k : Fin n, (orbGramMat q i k - q i * q k) * orbUMat q k j =
      (if k = j then orbGramMat q i k - q i * q k else 0) -
      (if k.val = 0 then (orbGramMat q i k - q i * q k) * q j else 0) := fun k => by
    simp only [orbUMat, Matrix.of_apply]; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have s1 : (∑ k : Fin n, if k = j then orbGramMat q i k - q i * q k else 0) =
      orbGramMat q i j - q i * q j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : (∑ k : Fin n, if k.val = 0 then (orbGramMat q i k - q i * q k) * q j else 0) =
      (q i - q i * q ⟨0, hn⟩) * q j := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [orbGramMat]
    · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [s1, s2, hq0]; ring

theorem orbXInvMat_mul_left {n : ℕ} (hn : 0 < n) (d : Fin (n + 1) → ℤ)
    (hd0 : d ⟨0, by omega⟩ = 1) (i j : Fin n) :
    intMatMul (orbXInvMat d) (orbXMat d) i j = if i = j then 1 else 0 := by
  rw [intMatMul_eq_mul, Matrix.mul_apply]
  by_cases hj : j.val + 1 < n
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp only [orbXInvMat, orbXMat, Matrix.of_apply, hj, ↓reduceIte,
        show j.val + 1 ≠ 0 by omega, mul_one]
      by_cases hij : i = j
      · subst hij; simp
      · have hv : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
        simp only [hij, hv, ↓reduceIte]
    · intro k _ hk
      have hv : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
      simp [orbXMat, hj, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hjn : j.val = n - 1 := by omega
    by_cases hi : i.val + 1 < n
    · have hij : i ≠ j := fun h => by subst h; omega
      rw [if_neg hij]
      have hterm : ∀ k : Fin n, orbXInvMat d i k * orbXMat d k j =
          (if k.val = 0 then -d ⟨i.val + 1, by omega⟩ * d ⟨0, by omega⟩ else 0) +
          (if k.val = i.val + 1 then d ⟨i.val + 1, by omega⟩ else 0) := fun k => by
        simp only [orbXInvMat, orbXMat, Matrix.of_apply, hj, hi, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte, zero_add]
          by_cases hki : i.val + 1 = k.val
          · have hkeq : (⟨k.val, by omega⟩ : Fin (n + 1)) = ⟨i.val + 1, by omega⟩ := Fin.ext hki.symm
            rw [if_pos hki, if_pos hki.symm, hkeq]; ring
          · rw [if_neg hki, if_neg (Ne.symm hki)]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : (∑ k : Fin n, if k.val = 0 then -d ⟨i.val + 1, by omega⟩ * d ⟨0, by omega⟩ else 0) =
          -d ⟨i.val + 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp only [↓reduceIte]; rw [hd0]; ring
        · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : (∑ k : Fin n, if k.val = i.val + 1 then d ⟨i.val + 1, by omega⟩ else 0) =
          d ⟨i.val + 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · simp
        · intro k _ hk; have : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2]; ring
    · have hij : i = j := Fin.ext (by omega)
      rw [if_pos hij, Finset.sum_eq_single ⟨0, hn⟩]
      · simp only [orbXInvMat, orbXMat, Matrix.of_apply, hj, hi, ↓reduceIte, one_mul]; exact hd0
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have hki : i.val + 1 ≠ k.val := by omega
        simp [orbXInvMat, hk0, hki]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem orbXInvMat_mul_right {n : ℕ} (hn : 0 < n) (d : Fin (n + 1) → ℤ)
    (hd0 : d ⟨0, by omega⟩ = 1) (i j : Fin n) :
    intMatMul (orbXMat d) (orbXInvMat d) i j = if i = j then 1 else 0 := by
  rw [intMatMul_eq_mul, Matrix.mul_apply]
  by_cases hj0 : j.val = 0
  · by_cases hi0 : i.val = 0
    · have hij : i = j := Fin.ext (by omega)
      rw [if_pos hij, Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp only [orbXMat, orbXInvMat, Matrix.of_apply, hj0, hi0,
          show ¬(n - 1 + 1 < n) by omega, ↓reduceIte, mul_one]
        exact hd0
      · intro k _ hk
        have hkne : k.val ≠ n - 1 := fun h => hk (Fin.ext h)
        have hkn : k.val + 1 < n := by omega
        simp [orbXMat, hkn, hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hij : i ≠ j := fun h => by subst h; exact hi0 hj0
      rw [if_neg hij]
      have hterm : ∀ k : Fin n, orbXMat d i k * orbXInvMat d k j =
          (if k.val = i.val - 1 then -d ⟨i.val, by omega⟩ else 0) +
          (if k.val = n - 1 then d ⟨i.val, by omega⟩ else 0) := fun k => by
        simp only [orbXMat, orbXInvMat, Matrix.of_apply, hj0, ↓reduceIte]
        by_cases hkn : k.val + 1 < n
        · simp only [hkn, ↓reduceIte, show k.val ≠ n - 1 by omega, add_zero]
          by_cases hik : i.val = k.val + 1
          · have hkeq : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = ⟨i.val, by omega⟩ := Fin.ext hik.symm
            rw [if_pos hik, if_pos (show k.val = i.val - 1 by omega), hkeq]; ring
          · rw [if_neg hik, if_neg (show k.val ≠ i.val - 1 by omega)]; ring
        · have hkeq : k.val = n - 1 := by omega
          have hne : k.val ≠ i.val - 1 := by omega
          rw [if_neg hkn, if_neg hkn, if_neg hne, if_pos hkeq]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : (∑ k : Fin n, if k.val = i.val - 1 then -d ⟨i.val, by omega⟩ else 0) =
          -d ⟨i.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp
        · intro k _ hk; have : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : (∑ k : Fin n, if k.val = n - 1 then d ⟨i.val, by omega⟩ else 0) =
          d ⟨i.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp
        · intro k _ hk; have : k.val ≠ n - 1 := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2]; ring
  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · simp only [orbXMat, orbXInvMat, Matrix.of_apply, hj0, show j.val - 1 + 1 = j.val by omega,
        ↓reduceIte, mul_one]
      by_cases hij : i = j
      · subst hij; simp
      · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij
        simp [hij, hv]
    · intro k _ hk
      have hne : k.val + 1 ≠ j.val := fun h => hk (Fin.ext (by dsimp only; omega))
      simp [orbXInvMat, hj0, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `orbXMat d` preserves `orbGramMat q` as soon as the single last-column pairing holds! -/
theorem orbXMat_orth_of_last_col {n : ℕ} (d : Fin (n + 1) → ℤ) (q : Fin n → ℤ)
    (hlast : ∀ i : Fin n,
      (if hi : i.val + 1 < n then ∑ k : Fin n, q ⟨Int.natAbs ((i.val + 1 : ℤ) - (k.val : ℤ)), by omega⟩ * d ⟨k.val, by omega⟩
       else ∑ a : Fin n, ∑ b : Fin n, d ⟨a.val, by omega⟩ * q ⟨Int.natAbs ((a.val : ℤ) - (b.val : ℤ)), by omega⟩ * d ⟨b.val, by omega⟩) =
      q ⟨n - 1 - i.val, by omega⟩)
    (i j : Fin n) :
    intMatMul (intMatMul (orbXMat d).transpose (orbGramMat q)) (orbXMat d) i j = orbGramMat q i j := by
  rw [intMatMul_eq_mul, intMatMul_eq_mul]
  have hcol : ∀ (a : Fin n) (v : Fin n → ℤ),
      (∑ k : Fin n, orbXMat d k a * v k) =
      if ha : a.val + 1 < n then v ⟨a.val + 1, ha⟩
      else ∑ k : Fin n, d ⟨k.val, by omega⟩ * v k := fun a v => by
    by_cases ha : a.val + 1 < n
    · rw [dif_pos ha, Finset.sum_eq_single ⟨a.val + 1, ha⟩]
      · simp [orbXMat, ha]
      · intro k _ hk; have : k.val ≠ a.val + 1 := fun h => hk (Fin.ext h); simp [orbXMat, ha, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg ha]
      refine Finset.sum_congr rfl fun k _ => by simp [orbXMat, ha]
  have hexp : ((orbXMat d).transpose * orbGramMat q * orbXMat d) i j =
      ∑ a : Fin n, orbXMat d a i * ∑ b : Fin n, orbGramMat q a b * orbXMat d b j := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hexp]
  have hinner : ∀ a : Fin n, (∑ b : Fin n, orbGramMat q a b * orbXMat d b j) =
      if hj : j.val + 1 < n then orbGramMat q a ⟨j.val + 1, hj⟩
      else ∑ b : Fin n, d ⟨b.val, by omega⟩ * orbGramMat q a b := fun a => by
    have := hcol j (fun b => orbGramMat q a b)
    simpa only [mul_comm] using this
  simp_rw [hinner]
  by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
  · simp only [hj, ↓reduceDIte]
    rw [hcol i (fun a => orbGramMat q a ⟨j.val + 1, hj⟩), dif_pos hi]
    simp only [orbGramMat, Matrix.of_apply]; congr 1; exact Fin.ext (by dsimp only; omega)
  · have hjn : j.val = n - 1 := by omega
    simp only [hj, ↓reduceDIte]
    rw [hcol i (fun a => ∑ b : Fin n, d ⟨b.val, by omega⟩ * orbGramMat q a b), dif_pos hi]
    have hli := hlast i; rw [dif_pos hi] at hli
    have heq : (∑ b : Fin n, d ⟨b.val, by omega⟩ * orbGramMat q ⟨i.val + 1, hi⟩ b) =
        ∑ k : Fin n, q ⟨Int.natAbs ((i.val + 1 : ℤ) - (k.val : ℤ)), by omega⟩ * d ⟨k.val, by omega⟩ :=
      Finset.sum_congr rfl fun b _ => by
        simp only [orbGramMat, Matrix.of_apply, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, hli]
    simp only [orbGramMat, Matrix.of_apply]; congr 1; exact Fin.ext (by dsimp only; omega)
  · have hin : i.val = n - 1 := by omega
    simp only [hj, ↓reduceDIte]
    rw [hcol i (fun a => orbGramMat q a ⟨j.val + 1, hj⟩), dif_neg hi]
    have hlj := hlast j; rw [dif_pos hj] at hlj
    have heq : (∑ k : Fin n, d ⟨k.val, by omega⟩ * orbGramMat q k ⟨j.val + 1, hj⟩) =
        ∑ k : Fin n, q ⟨Int.natAbs ((j.val + 1 : ℤ) - (k.val : ℤ)), by omega⟩ * d ⟨k.val, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        simp only [orbGramMat, Matrix.of_apply, Nat.cast_add, Nat.cast_one]
        have hidx : (⟨Int.natAbs ((k.val : ℤ) - ((j.val : ℤ) + 1)), by omega⟩ : Fin n) =
            ⟨Int.natAbs (((j.val : ℤ) + 1) - (k.val : ℤ)), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; ring
    rw [heq, hlj]
    simp only [orbGramMat, Matrix.of_apply]; congr 1; exact Fin.ext (by dsimp only; omega)
  · have hin : i.val = n - 1 := by omega
    have hjn : j.val = n - 1 := by omega
    simp only [hj, ↓reduceDIte]
    rw [hcol i (fun a => ∑ b : Fin n, d ⟨b.val, by omega⟩ * orbGramMat q a b), dif_neg hi]
    have hli := hlast i; rw [dif_neg hi] at hli
    have heq : (∑ a : Fin n, d ⟨a.val, by omega⟩ * ∑ b : Fin n, d ⟨b.val, by omega⟩ * orbGramMat q a b) =
        ∑ a : Fin n, ∑ b : Fin n, d ⟨a.val, by omega⟩ * q ⟨Int.natAbs ((a.val : ℤ) - (b.val : ℤ)), by omega⟩ * d ⟨b.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp only [orbGramMat, Matrix.of_apply]; ring
    rw [heq, hli]
    simp only [orbGramMat, Matrix.of_apply]; congr 1; exact Fin.ext (by dsimp only; omega)

/-- Convert a `List ℤ` into `Fin n → ℤ`. -/
def vecOfL (n : ℕ) (v : List ℤ) : Fin n → ℤ := fun i => v.getD i.val 0

/-- Convert a `List (List ℤ)` into `Matrix (Fin n) (Fin n) ℤ`. -/
def matOfLL (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (M.getD i.val []).getD j.val 0

private theorem list_range_sum_eq_fin {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]; rfl

private theorem list_prod_eq_fin {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ih, Fin.prod_univ_castSucc]; rfl

private theorem listCoeff_eq_getD_loc : ∀ (L : List ℤ) (k : ℕ), listCoeff L k = L.getD k 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, k + 1 => listCoeff_eq_getD_loc as k

private theorem vecOfList_eq_vecOfL (L : List ℤ) (n : ℕ) (i : Fin n) :
    vecOfList L n i = vecOfL n L i := listCoeff_eq_getD_loc L i.val

/-- Fast list-based dot product of length `n`. -/
def dotL (n : ℕ) (u v : List ℤ) : ℤ :=
  ((List.range n).map fun i => u.getD i 0 * v.getD i 0).sum

/-- Fast entry lookup of the symmetric Toeplitz matrix `orbGramMat q_l`. -/
def gramEntryL (q_l : List ℤ) (i j : ℕ) : ℤ :=
  q_l.getD (Int.natAbs ((i : ℤ) - (j : ℤ))) 0

/-- Fast matrix-vector product `G * v` on `List ℤ` given an entry oracle `gEntry`. -/
def genMulVecL (n : ℕ) (gEntry : ℕ → ℕ → ℤ) (v : List ℤ) : List ℤ :=
  (List.range n).map fun i => ((List.range n).map fun j => gEntry i j * v.getD j 0).sum

/-- Fast matrix-vector product `orbGramMat q_l * v` on `List ℤ`. -/
def gramMulVecL (n : ℕ) (q_l v : List ℤ) : List ℤ :=
  genMulVecL n (gramEntryL q_l) v

/-- Fast upper-triangular Sylvester check `Sᵀ G S = diag(d)` for any symmetric entry oracle `gEntry`. -/
def checkSylGenL (n : ℕ) (gEntry : ℕ → ℕ → ℤ) (S : List (List ℤ)) (d : List ℤ) : Bool :=
  ((List.range n).all fun i =>
    (List.range n).all fun j =>
      if j < i then (S.getD i []).getD j 0 == 0 else true) &&
  ((List.range n).all fun i => (S.getD i []).getD i 0 != 0) &&
  decide (0 < d.getD 0 0) &&
  ((List.range (n - 1)).all fun j => decide (d.getD (j + 1) 0 < 0)) &&
  (let GS := (List.range n).map fun a =>
     (List.range n).map fun j =>
       ((List.range (j + 1)).map fun b => gEntry a b * (S.getD b []).getD j 0).sum
   (List.range n).all fun i =>
     (List.range n).all fun j =>
       let val := ((List.range (i + 1)).map fun a =>
         (S.getD a []).getD i 0 * (GS.getD a []).getD j 0).sum
       val == if i == j then d.getD i 0 else 0)

private theorem checkSylGenL_sound {m : ℕ} (gEntry : ℕ → ℕ → ℤ)
    (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hG_entry : ∀ a b : Fin (m + 1), G a b = gEntry a.val b.val)
    (S_l : List (List ℤ)) (d_l : List ℤ)
    (hok : checkSylGenL (m + 1) gEntry S_l d_l = true) :
    (∀ i j : Fin (m + 1), j < i → matOfLL (m + 1) S_l i j = 0) ∧
    (∀ i : Fin (m + 1), matOfLL (m + 1) S_l i i ≠ 0) ∧
    0 < vecOfL (m + 1) d_l 0 ∧
    (∀ j : Fin m, vecOfL (m + 1) d_l j.succ < 0) ∧
    (∀ i j : Fin (m + 1),
      intMatMul (intMatMul (matOfLL (m + 1) S_l).transpose G)
        (matOfLL (m + 1) S_l) i j = if i = j then vecOfL (m + 1) d_l i else 0) := by
  simp only [checkSylGenL, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hup, hdiag⟩, hd0⟩, hdneg⟩, hsyl⟩
  have hup' : ∀ i j : Fin (m + 1), j < i → matOfLL (m + 1) S_l i j = 0 := fun i j hji => by
    have h := hup i.val i.isLt j.val j.isLt
    simp only [show j.val < i.val from hji, ↓reduceIte, beq_iff_eq] at h
    exact h
  refine ⟨hup', fun i => hdiag i.val i.isLt, hd0, fun j => hdneg j.val j.isLt, fun i j => ?_⟩
  rw [intMatMul_eq_mul, intMatMul_eq_mul]
  have hval := hsyl i.val i.isLt j.val j.isLt
  have hGS_get : ∀ a : Fin (m + 1),
      (((List.range (m + 1)).map fun a => (List.range (m + 1)).map fun j =>
          ((List.range (j + 1)).map fun b => gEntry a b * (S_l.getD b []).getD j 0).sum).getD a.val []).getD j.val 0 =
      (G * matOfLL (m + 1) S_l) a j := fun a => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some, list_range_sum_eq_fin]
    simp only [← List.getD_eq_getElem?_getD]
    rw [Matrix.mul_apply]
    let f : ℕ → ℤ := fun b => gEntry a.val b * (S_l.getD b []).getD j.val 0
    have hL : (∑ b : Fin (j.val + 1), f b.val) = ∑ b ∈ Finset.range (j.val + 1), f b :=
      Fin.sum_univ_eq_sum_range f (j.val + 1)
    have hR : (∑ b : Fin (m + 1), G a b * matOfLL (m + 1) S_l b j) =
        ∑ b ∈ Finset.range (m + 1), f b := by
      rw [← Fin.sum_univ_eq_sum_range f (m + 1)]
      refine Finset.sum_congr rfl fun b _ => by simp only [f, hG_entry a b, matOfLL, Matrix.of_apply]
    rw [hL, hR]
    refine Finset.sum_subset (Finset.range_mono (by omega : j.val + 1 ≤ m + 1)) fun b hb hnot => ?_
    have hblt : b < m + 1 := Finset.mem_range.mp hb
    have hjb : j.val < b := by rw [Finset.mem_range] at hnot; omega
    have h0 : (S_l.getD b []).getD j.val 0 = 0 := hup' ⟨b, hblt⟩ j hjb
    simp only [f, h0, mul_zero]
  have houter : ((List.range (i.val + 1)).map fun a =>
      (S_l.getD a []).getD i.val 0 *
        (((List.range (m + 1)).map fun a => (List.range (m + 1)).map fun j =>
          ((List.range (j + 1)).map fun b => gEntry a b * (S_l.getD b []).getD j 0).sum).getD a []).getD j.val 0).sum =
      ((matOfLL (m + 1) S_l).transpose * G * matOfLL (m + 1) S_l) i j := by
    rw [list_range_sum_eq_fin, Matrix.mul_assoc, Matrix.mul_apply]
    let g : ℕ → ℤ := fun a => (S_l.getD a []).getD i.val 0 *
      (((List.range (m + 1)).map fun a => (List.range (m + 1)).map fun j =>
        ((List.range (j + 1)).map fun b => gEntry a b * (S_l.getD b []).getD j 0).sum).getD a []).getD j.val 0
    have hL : (∑ a : Fin (i.val + 1), g a.val) = ∑ a ∈ Finset.range (i.val + 1), g a :=
      Fin.sum_univ_eq_sum_range g (i.val + 1)
    have hR : (∑ a : Fin (m + 1), (matOfLL (m + 1) S_l).transpose i a * (G * matOfLL (m + 1) S_l) a j) =
        ∑ a ∈ Finset.range (m + 1), g a := by
      rw [← Fin.sum_univ_eq_sum_range g (m + 1)]
      refine Finset.sum_congr rfl fun a _ => by
        simp only [g, hGS_get a, Matrix.transpose_apply, matOfLL, Matrix.of_apply]
    rw [hL, hR]
    refine Finset.sum_subset (Finset.range_mono (by omega : i.val + 1 ≤ m + 1)) fun a ha hnot => ?_
    have halt : a < m + 1 := Finset.mem_range.mp ha
    have hia : i.val < a := by rw [Finset.mem_range] at hnot; omega
    have h0 : (S_l.getD a []).getD i.val 0 = 0 := hup' ⟨a, halt⟩ i hia
    simp only [g, h0, zero_mul]
  rw [← houter]
  have heq_if : (if i.val = j.val then d_l.getD i.val 0 else 0) =
      if i = j then vecOfL (m + 1) d_l i else 0 := by
    by_cases hij : i = j
    · subst hij; simp [vecOfL]
    · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij
      simp [hij, hv]
  rw [← heq_if]
  exact hval

private theorem genMulVecL_get {n : ℕ} (gEntry : ℕ → ℕ → ℤ) (G : Matrix (Fin n) (Fin n) ℤ)
    (hG_entry : ∀ a b : Fin n, G a b = gEntry a.val b.val) (v : List ℤ) (i : Fin n) :
    (genMulVecL n gEntry v).getD i.val 0 = G.mulVec (vecOfL n v) i := by
  simp only [genMulVecL, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, list_range_sum_eq_fin,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => by simp only [hG_entry i j, vecOfL, List.getD_eq_getElem?_getD]

private theorem dotL_eq_dotProduct {n : ℕ} (u v : List ℤ) :
    dotL n u v = dotProduct (vecOfL n u) (vecOfL n v) := by
  simp only [dotL, list_range_sum_eq_fin, dotProduct, vecOfL]

private theorem dotL_genMulVecL {n : ℕ} (gEntry : ℕ → ℕ → ℤ) (G : Matrix (Fin n) (Fin n) ℤ)
    (hG_entry : ∀ a b : Fin n, G a b = gEntry a.val b.val) (u v : List ℤ) :
    dotL n u (genMulVecL n gEntry v) = dotProduct (vecOfL n u) (G.mulVec (vecOfL n v)) := by
  simp only [dotL, list_range_sum_eq_fin, dotProduct]
  refine Finset.sum_congr rfl fun i _ => by rw [genMulVecL_get gEntry G hG_entry v i]; rfl

private theorem hasDiscOrderGt_of_check {n : ℕ} (gEntry : ℕ → ℕ → ℤ) (G : Matrix (Fin n) (Fin n) ℤ)
    (hG_entry : ∀ a b : Fin n, G a b = gEntry a.val b.val) (bound : ℕ)
    (D_wit : ℤ) (v_wit : List ℤ)
    (hD_pos : 0 < D_wit)
    (hdiv : ∀ i < n, (genMulVecL n gEntry v_wit).getD i 0 % D_wit = 0)
    (hord : ∀ m0 < bound, ∃ i < n, (((m0 + 1 : ℕ) : ℤ) * v_wit.getD i 0) % D_wit ≠ 0) :
    HasDiscOrderGt G bound := by
  refine hasDiscOrderGt_of_witness G bound D_wit hD_pos (vecOfL n v_wit) ?_ ?_
  · intro i
    rw [← genMulVecL_get gEntry G hG_entry v_wit i]
    exact hdiv i.val i.isLt
  · intro m hm_pos hm_le
    obtain ⟨i, hi, hne⟩ := hord (m - 1) (by omega)
    refine ⟨⟨i, hi⟩, ?_⟩
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at hne
    exact hne

/-- Fast decidable certificate checker for **Lemma 5.5(a)** (cusp quotient on `L_0` of dual triple). -/
def checkCuspCaseL (n : ℕ) (mp mq : List ℕ) (delta_l negF_l q_l : List ℤ)
    (S : List (List ℤ)) (d r0 : List ℤ) (D_wit : ℤ) (v_wit : List ℤ)
    (bound : ℕ) (checkDet64 : Bool) : Bool :=
  (delta_l.length ≤ n + 1) && (negF_l.length ≤ n + 1) &&
  listEq delta_l (mkDeltaList mq n) &&
  listEq negF_l (mkNegFList mp n) &&
  (delta_l.getD 0 0 == 1) && (delta_l.getD n 0 == -1) &&
  (q_l.getD 0 0 == 2) && decide (2 < |q_l.getD 1 0|) &&
  ((List.range n).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j => delta_l.getD j 0 * q_l.getD (k - j) 0).sum
    lhs == delta_l.getD k 0 + negF_l.getD k 0) &&
  ((List.range n).all fun i =>
    let lhs :=
      if i + 1 < n then
        ((List.range n).map fun k => gramEntryL q_l (i + 1) k * delta_l.getD k 0).sum
      else
        ((List.range n).map fun a =>
          ((List.range n).map fun b => delta_l.getD a 0 * gramEntryL q_l a b * delta_l.getD b 0).sum).sum
    lhs == q_l.getD (n - 1 - i) 0) &&
  checkSylGenL n (gramEntryL q_l) S d &&
  (let Gr0 := gramMulVecL n q_l r0
   let c := (List.range n).map fun i => (if i == 0 then (1 : ℤ) else 0) - r0.getD i 0
   let Gc := gramMulVecL n q_l c
   let cr0 := dotL n c Gr0
   let sr_c := (List.range n).map fun i => c.getD i 0 + cr0 * r0.getD i 0
   let c_last := c.getD (n - 1) 0
   let q_dot_src := ((List.range n).map fun j => q_l.getD j 0 * sr_c.getD j 0).sum
   (dotL n r0 Gr0 == -2) &&
   (c.any (· != 0)) &&
   (dotL n c Gc == 0) &&
   ((List.range n).all fun i =>
     let xc_i := (if i == 0 then 0 else c.getD (i - 1) 0) + delta_l.getD i 0 * c_last
     xc_i == c.getD i 0) &&
   ((List.range n).all fun i =>
     let zc_i := -(sr_c.getD i 0 - if i == 0 then q_dot_src else 0)
     zc_i == c.getD i 0)) &&
  decide (0 < D_wit) &&
  (let Gv := gramMulVecL n q_l v_wit
   (List.range n).all fun i => Gv.getD i 0 % D_wit == 0) &&
  ((List.range bound).all fun m0 =>
    (List.range n).any fun i => (((m0 + 1 : ℕ) : ℤ) * v_wit.getD i 0) % D_wit != 0) &&
  (if checkDet64 then
     let prodS := ((List.range n).map fun i => (S.getD i []).getD i 0).prod
     let prodD := ((List.range n).map fun i => d.getD i 0).prod
     decide (64 * (prodS * prodS) < |prodD|)
   else true)

theorem cusp_dual_case_of_check {m : ℕ}
    (mp mq mp_d mq_d : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (hpd : ∀ k ∈ mp_d, 3 ≤ k) (hqd : ∀ k ∈ mq_d, 3 ≤ k) (hdisjd : ∀ k ∈ mp_d, k ∉ mq_d)
    (hdpd : (mp_d.map Nat.totient).sum < m + 1) (hdqd : (mq_d.map Nat.totient).sum < m + 1)
    (htpd : ∀ k ∈ mp_d, isTableOrder k = true) (htqd : ∀ k ∈ mq_d, isTableOrder k = true)
    (hodd : Odd (m + 1)) (hm5 : 5 ≤ m + 1)
    (hp_dual_eq : listEq (listProd (mp.map cycList)) (listCompNeg (listProd (mq_d.map cycList))) = true)
    (hq_dual_eq : listEq (listProd (mq.map cycList)) (listCompNeg (listProd (mp_d.map cycList))) = true)
    (delta_l negF_l q_l : List ℤ) (S : List (List ℤ)) (d r0 : List ℤ)
    (D_wit : ℤ) (v_wit : List ℤ) (bound : ℕ) (checkDet64 : Bool)
    (_hmode : (m + 1 = 17 ∧ 4 ≤ bound) ∨
             (m + 1 = 9 ∧ 30 ≤ bound) ∨
             (m + 1 = 9 ∧ 12 ≤ bound ∧ checkDet64 = true))
    (hok : checkCuspCaseL (m + 1) mp_d mq_d delta_l negF_l q_l S d r0 D_wit v_wit bound checkDet64 = true)
    (hcusp : ∀ hG : (orbGramMat (vecOfL (m + 1) q_l)).transpose = orbGramMat (vecOfL (m + 1) q_l),
      (CuspStab (orbGramMat (vecOfL (m + 1) q_l))
        (fun i : Fin (m + 1) => (if i.val = 0 then (1 : ℤ) else 0) - vecOfL (m + 1) r0 i) ⊔
        reflSubgroup hG).index = 0) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq) := by
  simp only [checkCuspCaseL, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hnl⟩, hΔ⟩, hN⟩, hd0⟩, hdn⟩, hq0⟩, hδ⟩, hrec⟩, hlast⟩, hsyl⟩,
      ⟨⟨⟨⟨hr0_2, hc_ne⟩, hc_iso⟩, hXc⟩, hZc⟩⟩, hDpos⟩, hGdiv⟩, hord⟩, hdet64⟩
  clear _hmode hDpos hGdiv hord hdet64
  let q_vec : Fin (m + 1) → ℤ := vecOfL (m + 1) q_l
  let G := orbGramMat q_vec
  have hG_entry : ∀ a b : Fin (m + 1), G a b = gramEntryL q_l a.val b.val := fun a b => rfl
  obtain ⟨hup, hdiag, hd_pos, hd_neg, hSyl⟩ := checkSylGenL_sound (gramEntryL q_l) G hG_entry S d hsyl
  have hq0' : q_vec ⟨0, by omega⟩ = 2 := hq0
  have hd0' : vecOfList delta_l (m + 2) ⟨0, by omega⟩ = 1 := by rw [vecOfList_eq_vecOfL]; exact hd0
  let c_vec : Fin (m + 1) → ℤ := fun i => (if i.val = 0 then (1 : ℤ) else 0) - vecOfL (m + 1) r0 i
  let c_l : List ℤ := (List.range (m + 1)).map fun i => (if i = 0 then (1 : ℤ) else 0) - r0.getD i 0
  have hc_get : ∀ i : Fin (m + 1), vecOfL (m + 1) c_l i = c_vec i := fun i => by
    simp only [vecOfL, c_l, c_vec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  have hc_ne' : c_vec ≠ 0 := by
    obtain ⟨x, hx_mem, hx_ne⟩ := hc_ne
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx_mem
    have hilt : i < m + 1 := List.mem_range.mp hi
    intro h0
    have := congrFun h0 ⟨i, hilt⟩
    simp only [c_vec, Pi.zero_apply, vecOfL] at this
    exact hx_ne this
  have hc_iso' : dotProduct c_vec (G.mulVec c_vec) = 0 := by
    have heq : c_vec = vecOfL (m + 1) c_l := funext fun i => (hc_get i).symm
    rw [heq, ← dotL_genMulVecL (gramEntryL q_l) G hG_entry c_l c_l]
    exact hc_iso
  have hr0_2' : dotProduct (vecOfL (m + 1) r0) (G.mulVec (vecOfL (m + 1) r0)) = -2 := by
    rw [← dotL_genMulVecL (gramEntryL q_l) G hG_entry r0 r0]; exact hr0_2
  have hXc' : ∀ i : Fin (m + 1), (orbXMat (vecOfList delta_l (m + 2))).mulVec c_vec i = c_vec i := fun i => by
    have h := hXc i.val i.isLt
    rw [Matrix.mulVec, dotProduct]
    have hsplit : (∑ k : Fin (m + 1), orbXMat (vecOfList delta_l (m + 2)) i k * c_vec k) =
        (if i.val = 0 then (0 : ℤ) else c_vec ⟨i.val - 1, by omega⟩) +
        delta_l.getD i.val 0 * c_vec ⟨m, by omega⟩ := by
      have hterm : ∀ k : Fin (m + 1), orbXMat (vecOfList delta_l (m + 2)) i k * c_vec k =
          (if k.val + 1 < m + 1 ∧ i.val = k.val + 1 then c_vec k else 0) +
          (if k.val = m then delta_l.getD i.val 0 * c_vec k else 0) := fun k => by
        simp only [orbXMat, Matrix.of_apply, vecOfList_eq_vecOfL, vecOfL]
        by_cases hkn : k.val + 1 < m + 1
        · simp only [hkn, true_and, show k.val ≠ m by omega, ↓reduceIte, add_zero]
          by_cases hik : i.val = k.val + 1 <;> simp [hik]
        · have hkm : k.val = m := by omega
          simp [hkm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : (∑ k : Fin (m + 1), if k.val + 1 < m + 1 ∧ i.val = k.val + 1 then c_vec k else 0) =
          if i.val = 0 then 0 else c_vec ⟨i.val - 1, by omega⟩ := by
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]; refine Finset.sum_eq_zero fun k _ => ?_; rw [if_neg (by omega)]
        · rw [if_neg hi0, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · rw [if_pos (by dsimp only; omega)]
          · intro k _ hk; rw [if_neg]; intro ⟨_, h2⟩; exact hk (Fin.ext (by dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : (∑ k : Fin (m + 1), if k.val = m then delta_l.getD i.val 0 * c_vec k else 0) =
          delta_l.getD i.val 0 * c_vec ⟨m, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · simp
        · intro k _ hk; have : k.val ≠ m := fun h => hk (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2]
    rw [hsplit]
    have hc_last : c_l.getD m 0 = c_vec ⟨m, by omega⟩ := hc_get ⟨m, by omega⟩
    have hc_i : c_l.getD i.val 0 = c_vec i := hc_get i
    have hc_prev : ∀ (hi : i.val ≠ 0), c_l.getD (i.val - 1) 0 = c_vec ⟨i.val - 1, by omega⟩ :=
      fun hi => hc_get ⟨i.val - 1, by omega⟩
    rw [← hc_i, ← hc_last]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte] at h ⊢; exact h
    · simp only [hi0, ↓reduceIte, ← hc_prev hi0] at h ⊢; exact h
  have hZc' : let sr_c := fun i => c_vec i + dotProduct c_vec (G.mulVec (vecOfL (m + 1) r0)) * vecOfL (m + 1) r0 i
      ∀ i : Fin (m + 1), -((orbUMat q_vec).mulVec sr_c i) = c_vec i := by
    intro sr_c i
    have h := hZc i.val i.isLt
    have hcr0 : dotL (m + 1) c_l (gramMulVecL (m + 1) q_l r0) =
        dotProduct c_vec (G.mulVec (vecOfL (m + 1) r0)) := by
      have heq : c_vec = vecOfL (m + 1) c_l := funext fun j => (hc_get j).symm
      rw [heq]; exact dotL_genMulVecL (gramEntryL q_l) G hG_entry c_l r0
    let sr_l : List ℤ := (List.range (m + 1)).map fun j =>
      c_l.getD j 0 + dotL (m + 1) c_l (gramMulVecL (m + 1) q_l r0) * r0.getD j 0
    have hsr_get : ∀ j : Fin (m + 1), sr_l.getD j.val 0 = sr_c j := fun j => by
      dsimp only [sr_l, sr_c]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt,
        Option.map_some, Option.getD_some, hcr0]
      exact congrArg (· + dotProduct c_vec (G.mulVec (vecOfL (m + 1) r0)) * r0.getD j.val 0) (hc_get j)
    have hU_apply : (orbUMat q_vec).mulVec sr_c i =
        sr_c i - if i.val = 0 then ∑ j : Fin (m + 1), q_vec j * sr_c j else 0 := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin (m + 1), orbUMat q_vec i j * sr_c j =
          (if i = j then sr_c j else 0) - (if i.val = 0 then q_vec j * sr_c j else 0) := fun j => by
        simp only [orbUMat, Matrix.of_apply]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have s1 : (∑ j : Fin (m + 1), if i = j then sr_c j else 0) = sr_c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : (∑ j : Fin (m + 1), if i.val = 0 then q_vec j * sr_c j else 0) =
          if i.val = 0 then ∑ j : Fin (m + 1), q_vec j * sr_c j else 0 := by
        by_cases hi0 : i.val = 0 <;> simp [hi0]
      rw [s1, s2]
    rw [hU_apply, ← hc_get i, ← hsr_get i]
    have hqdot : ((List.range (m + 1)).map fun j => q_l.getD j 0 * sr_l.getD j 0).sum =
        ∑ j : Fin (m + 1), q_vec j * sr_c j := by
      rw [list_range_sum_eq_fin]
      refine Finset.sum_congr rfl fun j _ => by rw [hsr_get j]; rfl
    rw [← hqdot]; exact h
  have hDual := cusp_cert mp_d mq_d hpd hqd hdisjd hdpd hdqd htpd htqd hodd hm5
    delta_l negF_l hdl hnl hΔ hN q_vec (by rw [listCoeff_eq_getD_loc]; exact hd0)
    (by rw [listCoeff_eq_getD_loc]; exact hdn)
    (fun k => by
      have hk := hrec k.val k.isLt
      rw [list_range_sum_eq_fin] at hk
      simpa only [listCoeff_eq_getD_loc, q_vec, vecOfL] using hk)
    hδ
    (fun i => by simp only [orbGramMat, Matrix.of_apply, sub_self, Int.natAbs_zero]; rw [hq0']; exact ⟨1, by ring⟩)
    (matOfLL (m + 1) S) hup hdiag (vecOfL (m + 1) d) hd_pos hd_neg hSyl
    (orbXInvMat (vecOfList delta_l (m + 2)))
    (orbXInvMat_mul_left (by omega) _ hd0')
    (orbXInvMat_mul_right (by omega) _ hd0')
    (orbXMat_orth_of_last_col (vecOfList delta_l (m + 2)) q_vec fun i => by
      have hi := hlast i.val i.isLt
      by_cases hilt : i.val + 1 < m + 1
      · rw [if_pos hilt] at hi; rw [dif_pos hilt]
        rw [list_range_sum_eq_fin] at hi
        simpa only [vecOfList_eq_vecOfL, vecOfL, q_vec, gramEntryL] using hi
      · rw [if_neg hilt] at hi; rw [dif_neg hilt]
        rw [list_range_sum_eq_fin] at hi
        simp_rw [list_range_sum_eq_fin] at hi
        simpa only [vecOfList_eq_vecOfL, vecOfL, q_vec, gramEntryL] using hi)
    (orbUMat_orth_entry q_vec (by omega) hq0')
    (orbUMat_sq_entry q_vec (by omega) hq0')
    (vecOfL (m + 1) r0) hr0_2' hc_ne' hc_iso' hXc' hZc' hcusp
  have hδ_dual : 2 < |(mkCycTriple mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd).traceDifference| := by
    let T2 := mkCycTriple mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd
    have hΔ2 : (polyOfList delta_l).map (Int.castRingHom ℝ) = T2.delta := by
      rw [polyOfList_eq_of_listEq hΔ]
      exact mkCycTriple_delta_eq_polyOfList mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd htqd
    have hN2 : (polyOfList negF_l).map (Int.castRingHom ℝ) = -(T2.f.comp (-X)) := by
      rw [polyOfList_eq_of_listEq hN]
      exact mkCycTriple_negF_eq_polyOfList mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd hodd htpd
    have hq_val := orbit_moments_eq T2 hodd rfl (vecOfList delta_l (m + 2))
      (vecOfList negF_l (m + 2)) q_vec
      (by rw [polyOfVec_vecOfList hdl]; exact hΔ2)
      (by rw [polyOfVec_vecOfList hnl]; exact hN2)
      hd0'
      (fun k => by
        have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin] at hk
        simpa only [vecOfList_eq_vecOfL, q_vec, vecOfL] using hk)
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e T2 hodd]
    have h1 := hq_val 1 (by show 1 < m + 1; omega); rw [pow_one] at h1; rw [h1]; exact_mod_cast hδ
  have htr := dual_transfer_cyc mp mq mp_d mq_d (m + 1) hp hq hdisj hdp hdq hpd hqd hdisjd hdpd hdqd
    hodd htp htq htpd htqd hp_dual_eq hq_dual_eq
  exact ⟨htr.1 hDual.1, htr.2.1 hδ_dual, htr.2.2 hDual.2.2⟩

/-- Fast decidable certificate checker for **Lemma 5.5(b)** on the orbit lattice `L_0`. -/
def checkCartanOrbL (n : ℕ) (mp mq : List ℕ) (delta_l negF_l q_l : List ℤ)
    (S : List (List ℤ)) (d : List ℤ) (path : List (List ℤ))
    (D_wit : ℤ) (v_wit : List ℤ) : Bool :=
  (delta_l.length ≤ n + 1) && (negF_l.length ≤ n + 1) &&
  listEq delta_l (mkDeltaList mq n) &&
  listEq negF_l (mkNegFList mp n) &&
  (delta_l.getD 0 0 == 1) && (delta_l.getD n 0 == -1) &&
  (q_l.getD 0 0 == 2) && decide (2 < |q_l.getD 1 0|) &&
  ((List.range n).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j => delta_l.getD j 0 * q_l.getD (k - j) 0).sum
    lhs == delta_l.getD k 0 + negF_l.getD k 0) &&
  ((List.range n).all fun i =>
    let lhs :=
      if i + 1 < n then
        ((List.range n).map fun k => gramEntryL q_l (i + 1) k * delta_l.getD k 0).sum
      else
        ((List.range n).map fun a =>
          ((List.range n).map fun b => delta_l.getD a 0 * gramEntryL q_l a b * delta_l.getD b 0).sum).sum
    lhs == q_l.getD (n - 1 - i) 0) &&
  checkSylGenL n (gramEntryL q_l) S d &&
  decide (2 ≤ path.length) &&
  ((List.range n).all fun i => (path.getD 0 []).getD i 0 == if i == 0 then 1 else 0) &&
  ((List.range n).all fun i => (path.getD (path.length - 1) []).getD i 0 == if i == 1 then 1 else 0) &&
  ((List.range path.length).all fun k =>
    let v := path.getD k []
    dotL n v (gramMulVecL n q_l v) == 2) &&
  ((List.range (path.length - 1)).all fun k =>
    let u := path.getD k []
    let w := path.getD (k + 1) []
    dotL n u (gramMulVecL n q_l w) == 3) &&
  decide (0 < D_wit) &&
  (let Gv := gramMulVecL n q_l v_wit
   (List.range n).all fun i => Gv.getD i 0 % D_wit == 0) &&
  ((List.range 12).all fun m0 =>
    (List.range n).any fun i => (((m0 + 1 : ℕ) : ℤ) * v_wit.getD i 0) % D_wit != 0)

theorem cartan_orb_case_of_check {m : ℕ}
    (hm79 : m + 1 = 7 ∨ m + 1 = 9)
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (delta_l negF_l q_l : List ℤ) (S : List (List ℤ)) (d : List ℤ)
    (path_l : List (List ℤ)) (D_wit : ℤ) (v_wit : List ℤ)
    (hok : checkCartanOrbL (m + 1) mp mq delta_l negF_l q_l S d path_l D_wit v_wit = true)
    (hnonrefl : ∀ hG : (orbGramMat (vecOfL (m + 1) q_l)).transpose =
        orbGramMat (vecOfL (m + 1) q_l), (reflSubgroup hG).index = 0) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq) := by
  simp only [checkCartanOrbL, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hnl⟩, hΔ⟩, hN⟩, hd0⟩, hdn⟩, hq0⟩, hδ⟩, hrec⟩, hlast⟩, hsyl⟩,
      hplen⟩, hp0⟩, hpend⟩, hpnorm⟩, hpstep⟩, hDpos⟩, hGdiv⟩, hord⟩
  let q_vec : Fin (m + 1) → ℤ := vecOfL (m + 1) q_l
  let G := orbGramMat q_vec
  have hG_entry : ∀ a b : Fin (m + 1), G a b = gramEntryL q_l a.val b.val := fun a b => rfl
  have hG_symm : G.transpose = G := by
    ext i j; simp only [G, orbGramMat, Matrix.transpose_apply, Matrix.of_apply]
    congr 1; exact Fin.ext (by dsimp only; omega)
  obtain ⟨hup, hdiag, hd_pos, hd_neg, hSyl⟩ := checkSylGenL_sound (gramEntryL q_l) G hG_entry S d hsyl
  have hq0' : q_vec ⟨0, by omega⟩ = 2 := hq0
  have hd0' : vecOfList delta_l (m + 2) ⟨0, by omega⟩ = 1 := by rw [vecOfList_eq_vecOfL]; exact hd0
  let e₀ : Fin (m + 1) → ℤ := fun i => if i.val = 0 then 1 else 0
  let e₁ : Fin (m + 1) → ℤ := fun i => if i.val = 1 then 1 else 0
  let path : List (Fin (m + 1) → ℤ) := path_l.map (vecOfL (m + 1))
  have hpath_get : ∀ k < path_l.length, path.getD k 0 = vecOfL (m + 1) (path_l.getD k []) := fun k hk => by
    simp only [path, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hget : path_l[k]? with _ | v
    · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
    · simp
  exact cartan_path_cert hm79 mp mq hp hq hdisj hdp hdq htp htq
    delta_l negF_l hdl hnl hΔ hN q_vec
    (by rw [listCoeff_eq_getD_loc]; exact hd0)
    (by rw [listCoeff_eq_getD_loc]; exact hdn)
    (fun k => by
      have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin] at hk
      simpa only [listCoeff_eq_getD_loc, q_vec, vecOfL] using hk)
    hδ (matOfLL (m + 1) S) hup hdiag (vecOfL (m + 1) d) hd_pos hd_neg hSyl
    1 one_pos 1 G hG_symm
    (fun i => by simp only [G, orbGramMat, Matrix.of_apply, sub_self, Int.natAbs_zero]; rw [hq0']; exact ⟨1, by ring⟩)
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp only [Matrix.transpose_one, one_mul, mul_one, Nat.cast_one]; rfl)
    (matOfLL (m + 1) S) hup hdiag (vecOfL (m + 1) d) hd_pos hd_neg hSyl
    (orbXMat (vecOfList delta_l (m + 2))) (orbXInvMat (vecOfList delta_l (m + 2))) (orbUMat q_vec)
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp)
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp)
    (orbXInvMat_mul_left (by omega) _ hd0')
    (orbXInvMat_mul_right (by omega) _ hd0')
    (orbXMat_orth_of_last_col (vecOfList delta_l (m + 2)) q_vec fun i => by
      have hi := hlast i.val i.isLt
      by_cases hilt : i.val + 1 < m + 1
      · rw [if_pos hilt] at hi; rw [dif_pos hilt]; rw [list_range_sum_eq_fin] at hi
        simpa only [vecOfList_eq_vecOfL, vecOfL, q_vec, gramEntryL] using hi
      · rw [if_neg hilt] at hi; rw [dif_neg hilt]; rw [list_range_sum_eq_fin] at hi; simp_rw [list_range_sum_eq_fin] at hi
        simpa only [vecOfList_eq_vecOfL, vecOfL, q_vec, gramEntryL] using hi)
    (orbUMat_orth_entry q_vec (by omega) hq0')
    (orbUMat_sq_entry q_vec (by omega) hq0')
    e₀ e₁
    (by
      rw [dotProduct, Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
      · simp only [e₀, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
        · simp only [G, orbGramMat, Matrix.of_apply, sub_self, Int.natAbs_zero, ↓reduceIte, mul_one]
          rw [hq0']; norm_num
        · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp only [this, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp only [e₀, this, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (fun i => by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
      · simp only [orbUMat, Matrix.of_apply, e₀, ↓reduceIte, mul_one]
        by_cases hi0 : i.val = 0
        · have hieq : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext hi0
          rw [hieq]; simp only [↓reduceIte, hq0']; norm_num
        · have hine : i ≠ ⟨0, Nat.succ_pos m⟩ := fun h => hi0 (congrArg Fin.val h)
          simp only [hi0, hine, ↓reduceIte, sub_zero, neg_zero]
      · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp only [e₀, this, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (fun i => by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, Nat.succ_pos m⟩]
      · have h0lt : 0 + 1 < m + 1 := by rcases hm79 with h | h <;> omega
        simp only [orbXMat, Matrix.of_apply, e₀, e₁, h0lt, ↓reduceIte, mul_one]
      · intro k _ hk; have : k.val ≠ 0 := fun h => hk (Fin.ext h); simp only [e₀, this, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h)
    path (by simpa [path] using hplen)
    (by
      rw [hpath_get 0 (by omega)]; ext i; exact hp0 i.val i.isLt)
    (by
      simp only [path, List.length_map]
      rw [hpath_get (path_l.length - 1) (by omega)]; ext i; exact hpend i.val i.isLt)
    (fun k hk => by
      simp only [path, List.length_map] at hk
      rw [hpath_get k hk, ← dotL_genMulVecL (gramEntryL q_l) G hG_entry]
      exact hpnorm k hk)
    (fun k hk => by
      simp only [path, List.length_map] at hk
      rw [hpath_get k (by omega), hpath_get (k + 1) (by omega), ← dotL_genMulVecL (gramEntryL q_l) G hG_entry]
      exact hpstep k hk)
    (hasDiscOrderGt_of_check (gramEntryL q_l) G hG_entry 12 D_wit v_wit hDpos hGdiv hord)
    (hnonrefl hG_symm)

/-- Fast decidable matrix multiplication on `List (List ℤ)`. -/
def matMulLL (n : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      ((List.range n).map fun k => (A.getD i []).getD k 0 * (B.getD k []).getD j 0).sum

/-- Fast decidable transpose on `List (List ℤ)`. -/
def matTransLL (n : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun i => (List.range n).map fun j => (A.getD j []).getD i 0

private theorem matMulLL_get {n : ℕ} (A B : List (List ℤ)) (i j : Fin n) :
    ((matMulLL n A B).getD i.val []).getD j.val 0 =
      intMatMul (matOfLL n A) (matOfLL n B) i j := by
  simp only [matMulLL, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    list_range_sum_eq_fin, intMatMul_eq_mul, Matrix.mul_apply, matOfLL, Matrix.of_apply]

private theorem matTransLL_get {n : ℕ} (A : List (List ℤ)) (i j : Fin n) :
    ((matTransLL n A).getD i.val []).getD j.val 0 = (matOfLL n A).transpose i j := by
  simp only [matTransLL, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    Matrix.transpose_apply, matOfLL, Matrix.of_apply]

private theorem matOfLL_matTransLL {n : ℕ} (A : List (List ℤ)) :
    matOfLL n (matTransLL n A) = (matOfLL n A).transpose := by
  ext i j; exact matTransLL_get A i j

private theorem matOfLL_matMulLL {n : ℕ} (A B : List (List ℤ)) :
    matOfLL n (matMulLL n A B) = matOfLL n A * matOfLL n B := by
  ext i j; rw [← intMatMul_eq_mul]; exact matMulLL_get A B i j

/-- Fast decidable checker for **Lemma 5.5(b)** in an overlattice `L^+` (used for `A1.1.1.5_B2.3.12`). -/
def checkCartanOverL (n : ℕ) (mp mq : List ℕ) (delta_l negF_l q_l : List ℤ)
    (S_orb : List (List ℤ)) (d_orb : List ℤ)
    (B_den : ℕ) (B_col G_l S_G : List (List ℤ)) (d_G : List ℤ)
    (X_l Xinv_l U_l : List (List ℤ)) (e0 e1 : List ℤ)
    (path : List (List ℤ)) (D_wit : ℤ) (v_wit : List ℤ) : Bool :=
  let gOrb := (List.range n).map fun i => (List.range n).map fun j => gramEntryL q_l i j
  let xOrb := (List.range n).map fun i => (List.range n).map fun j =>
    if j + 1 < n then (if i == j + 1 then (1 : ℤ) else 0) else delta_l.getD i 0
  let uOrb := (List.range n).map fun i => (List.range n).map fun j =>
    (if i == j then (1 : ℤ) else 0) - (if i == 0 then q_l.getD j 0 else 0)
  let gEnt : ℕ → ℕ → ℤ := fun a b => (G_l.getD a []).getD b 0
  (delta_l.length ≤ n + 1) && (negF_l.length ≤ n + 1) &&
  listEq delta_l (mkDeltaList mq n) &&
  listEq negF_l (mkNegFList mp n) &&
  (delta_l.getD 0 0 == 1) && (delta_l.getD n 0 == -1) &&
  decide (2 < |q_l.getD 1 0|) &&
  ((List.range n).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j => delta_l.getD j 0 * q_l.getD (k - j) 0).sum
    lhs == delta_l.getD k 0 + negF_l.getD k 0) &&
  checkSylGenL n (gramEntryL q_l) S_orb d_orb &&
  ((List.range n).all fun i => (List.range n).all fun j => gEnt j i == gEnt i j) &&
  ((List.range n).all fun i => gEnt i i % 2 == 0) &&
  (let lhsG := matMulLL n (matMulLL n (matTransLL n B_col) gOrb) B_col
   (List.range n).all fun i => (List.range n).all fun j =>
     (lhsG.getD i []).getD j 0 == ((B_den * B_den : ℕ) : ℤ) * gEnt i j) &&
  checkSylGenL n gEnt S_G d_G &&
  (let xL := matMulLL n xOrb B_col; let xR := matMulLL n B_col X_l
   (List.range n).all fun i => (List.range n).all fun j => (xL.getD i []).getD j 0 == (xR.getD i []).getD j 0) &&
  (let uL := matMulLL n uOrb B_col; let uR := matMulLL n B_col U_l
   (List.range n).all fun i => (List.range n).all fun j => (uL.getD i []).getD j 0 == (uR.getD i []).getD j 0) &&
  (let xl := matMulLL n Xinv_l X_l
   (List.range n).all fun i => (List.range n).all fun j => (xl.getD i []).getD j 0 == if i == j then 1 else 0) &&
  (let xr := matMulLL n X_l Xinv_l
   (List.range n).all fun i => (List.range n).all fun j => (xr.getD i []).getD j 0 == if i == j then 1 else 0) &&
  (let xo := matMulLL n (matMulLL n (matTransLL n X_l) G_l) X_l
   (List.range n).all fun i => (List.range n).all fun j => (xo.getD i []).getD j 0 == gEnt i j) &&
  (let uo := matMulLL n (matMulLL n (matTransLL n U_l) G_l) U_l
   (List.range n).all fun i => (List.range n).all fun j => (uo.getD i []).getD j 0 == gEnt i j) &&
  (let usq := matMulLL n U_l U_l
   (List.range n).all fun i => (List.range n).all fun j => (usq.getD i []).getD j 0 == if i == j then 1 else 0) &&
  decide (0 < dotL n e0 (genMulVecL n gEnt e0)) &&
  (let Ue0 := genMulVecL n (fun i j => (U_l.getD i []).getD j 0) e0
   (List.range n).all fun i => Ue0.getD i 0 == -(e0.getD i 0)) &&
  (let Xe0 := genMulVecL n (fun i j => (X_l.getD i []).getD j 0) e0
   (List.range n).all fun i => Xe0.getD i 0 == e1.getD i 0) &&
  decide (2 ≤ path.length) &&
  ((List.range n).all fun i => (path.getD 0 []).getD i 0 == e0.getD i 0) &&
  ((List.range n).all fun i => (path.getD (path.length - 1) []).getD i 0 == e1.getD i 0) &&
  ((List.range path.length).all fun k =>
    let v := path.getD k []
    dotL n v (genMulVecL n gEnt v) == 2) &&
  ((List.range (path.length - 1)).all fun k =>
    let u := path.getD k []
    let w := path.getD (k + 1) []
    dotL n u (genMulVecL n gEnt w) == 3) &&
  decide (0 < D_wit) &&
  (let Gv := genMulVecL n gEnt v_wit
   (List.range n).all fun i => Gv.getD i 0 % D_wit == 0) &&
  ((List.range 12).all fun m0 =>
    (List.range n).any fun i => (((m0 + 1 : ℕ) : ℤ) * v_wit.getD i 0) % D_wit != 0)

theorem cartan_overlattice_dual_of_check {m : ℕ}
    (hm79 : m + 1 = 7 ∨ m + 1 = 9)
    (mp mq mp_d mq_d : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (hpd : ∀ k ∈ mp_d, 3 ≤ k) (hqd : ∀ k ∈ mq_d, 3 ≤ k) (hdisjd : ∀ k ∈ mp_d, k ∉ mq_d)
    (hdpd : (mp_d.map Nat.totient).sum < m + 1) (hdqd : (mq_d.map Nat.totient).sum < m + 1)
    (htpd : ∀ k ∈ mp_d, isTableOrder k = true) (htqd : ∀ k ∈ mq_d, isTableOrder k = true)
    (hp_dual_eq : listEq (listProd (mp.map cycList)) (listCompNeg (listProd (mq_d.map cycList))) = true)
    (hq_dual_eq : listEq (listProd (mq.map cycList)) (listCompNeg (listProd (mp_d.map cycList))) = true)
    (delta_l negF_l q_l : List ℤ) (S_orb : List (List ℤ)) (d_orb : List ℤ)
    (B_den : ℕ) (hB_den : 0 < B_den)
    (B_col G_l S_G : List (List ℤ)) (d_G : List ℤ)
    (X_l Xinv_l U_l : List (List ℤ)) (e0 e1 : List ℤ)
    (path_l : List (List ℤ)) (D_wit : ℤ) (v_wit : List ℤ)
    (hok : checkCartanOverL (m + 1) mp_d mq_d delta_l negF_l q_l S_orb d_orb
      B_den B_col G_l S_G d_G X_l Xinv_l U_l e0 e1 path_l D_wit v_wit = true)
    (hnonrefl : ∀ hG : (matOfLL (m + 1) G_l).transpose = matOfLL (m + 1) G_l,
      (reflSubgroup hG).index = 0) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq) := by
  have hodd : Odd (m + 1) := by rcases hm79 with h | h <;> rw [h] <;> decide
  simp only [checkCartanOverL, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hnl⟩, hΔ⟩, hN⟩, hd0⟩, hdn⟩, hδ⟩, hrec⟩, hsyl_orb⟩,
      hGsymm⟩, hGeven⟩, hGeq⟩, hsyl_G⟩, hXeq⟩, hUeq⟩, hXL⟩, hXR⟩, hXorth⟩, hUorth⟩, hUsq⟩,
      he0pos⟩, hUe0⟩, hXe0⟩, hplen⟩, hp0⟩, hpend⟩, hpnorm⟩, hpstep⟩, hDpos⟩, hGdiv⟩, hord⟩
  let q_vec : Fin (m + 1) → ℤ := vecOfL (m + 1) q_l
  let G := matOfLL (m + 1) G_l
  let gEnt : ℕ → ℕ → ℤ := fun a b => (G_l.getD a []).getD b 0
  have hG_entry : ∀ a b : Fin (m + 1), G a b = gEnt a.val b.val := fun a b => rfl
  have hOrb_entry : ∀ a b : Fin (m + 1), orbGramMat q_vec a b = gramEntryL q_l a.val b.val := fun a b => rfl
  obtain ⟨hup_o, hdiag_o, hd_o_pos, hd_o_neg, hSyl_o⟩ :=
    checkSylGenL_sound (gramEntryL q_l) (orbGramMat q_vec) hOrb_entry S_orb d_orb hsyl_orb
  obtain ⟨hup_G, hdiag_G, hd_G_pos, hd_G_neg, hSyl_G⟩ :=
    checkSylGenL_sound gEnt G hG_entry S_G d_G hsyl_G
  have hmgOrb : matOfLL (m + 1) ((List.range (m + 1)).map fun i => (List.range (m + 1)).map fun j => gramEntryL q_l i j) =
      orbGramMat q_vec := by
    ext i j; simp [matOfLL, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, orbGramMat, gramEntryL, q_vec, vecOfL]
  have hmxOrb : matOfLL (m + 1) ((List.range (m + 1)).map fun i => (List.range (m + 1)).map fun j =>
      if j + 1 < m + 1 then (if i = j + 1 then (1 : ℤ) else 0) else delta_l.getD i 0) =
      orbXMat (vecOfList delta_l (m + 2)) := by
    ext i j; simp only [matOfLL, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
      orbXMat, vecOfList_eq_vecOfL, vecOfL]
  have hmuOrb : matOfLL (m + 1) ((List.range (m + 1)).map fun i => (List.range (m + 1)).map fun j =>
      (if i = j then (1 : ℤ) else 0) - (if i = 0 then q_l.getD j 0 else 0)) =
      orbUMat q_vec := by
    ext i j; simp only [matOfLL, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
      orbUMat, q_vec, vecOfL]
    by_cases hij : i = j
    · subst hij; simp
    · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simp [hij, hv]
  let path : List (Fin (m + 1) → ℤ) := path_l.map (vecOfL (m + 1))
  have hpath_get : ∀ k < path_l.length, path.getD k 0 = vecOfL (m + 1) (path_l.getD k []) := fun k hk => by
    simp only [path, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hget : path_l[k]? with _ | v
    · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
    · simp
  have hDual := cartan_path_cert hm79 mp_d mq_d hpd hqd hdisjd hdpd hdqd htpd htqd
    delta_l negF_l hdl hnl hΔ hN q_vec
    (by rw [listCoeff_eq_getD_loc]; exact hd0)
    (by rw [listCoeff_eq_getD_loc]; exact hdn)
    (fun k => by
      have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin] at hk
      simpa only [listCoeff_eq_getD_loc, q_vec, vecOfL] using hk)
    hδ (matOfLL (m + 1) S_orb) hup_o hdiag_o (vecOfL (m + 1) d_orb) hd_o_pos hd_o_neg hSyl_o
    B_den hB_den (matOfLL (m + 1) B_col) G
    (by ext i j; exact hGsymm i.val i.isLt j.val j.isLt)
    (fun i => Int.even_iff.mpr (hGeven i.val i.isLt))
    (fun i j => by
      have h := hGeq i.val i.isLt j.val j.isLt
      rw [matMulLL_get, intMatMul_eq_mul, matOfLL_matMulLL, matOfLL_matTransLL, hmgOrb] at h
      rw [intMatMul_eq_mul, intMatMul_eq_mul]; exact h)
    (matOfLL (m + 1) S_G) hup_G hdiag_G (vecOfL (m + 1) d_G) hd_G_pos hd_G_neg hSyl_G
    (matOfLL (m + 1) X_l) (matOfLL (m + 1) Xinv_l) (matOfLL (m + 1) U_l)
    (fun i j => by
      have h := hXeq i.val i.isLt j.val j.isLt
      rw [matMulLL_get, matMulLL_get, hmxOrb] at h; exact h)
    (fun i j => by
      have h := hUeq i.val i.isLt j.val j.isLt
      rw [matMulLL_get, matMulLL_get, hmuOrb] at h; exact h)
    (fun i j => by
      have h := hXL i.val i.isLt j.val j.isLt; rw [matMulLL_get] at h
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simpa [hij, hv] using h)
    (fun i j => by
      have h := hXR i.val i.isLt j.val j.isLt; rw [matMulLL_get] at h
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simpa [hij, hv] using h)
    (fun i j => by
      have h := hXorth i.val i.isLt j.val j.isLt
      rw [matMulLL_get, intMatMul_eq_mul, matOfLL_matMulLL, matOfLL_matTransLL] at h
      rw [intMatMul_eq_mul, intMatMul_eq_mul]; exact h)
    (fun i j => by
      have h := hUorth i.val i.isLt j.val j.isLt
      rw [matMulLL_get, intMatMul_eq_mul, matOfLL_matMulLL, matOfLL_matTransLL] at h
      rw [intMatMul_eq_mul, intMatMul_eq_mul]; exact h)
    (fun i j => by
      have h := hUsq i.val i.isLt j.val j.isLt; rw [matMulLL_get] at h
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simpa [hij, hv] using h)
    (vecOfL (m + 1) e0) (vecOfL (m + 1) e1)
    (by rw [← dotL_genMulVecL gEnt G hG_entry]; exact he0pos)
    (fun i => by
      rw [← genMulVecL_get (fun a b => (U_l.getD a []).getD b 0) (matOfLL (m + 1) U_l) (fun _ _ => rfl) e0 i]
      exact hUe0 i.val i.isLt)
    (fun i => by
      rw [← genMulVecL_get (fun a b => (X_l.getD a []).getD b 0) (matOfLL (m + 1) X_l) (fun _ _ => rfl) e0 i]
      exact hXe0 i.val i.isLt)
    path (by simpa [path] using hplen)
    (by rw [hpath_get 0 (by omega)]; ext i; exact hp0 i.val i.isLt)
    (by simp only [path, List.length_map]; rw [hpath_get (path_l.length - 1) (by omega)]; ext i; exact hpend i.val i.isLt)
    (fun k hk => by
      simp only [path, List.length_map] at hk
      rw [hpath_get k hk, ← dotL_genMulVecL gEnt G hG_entry]; exact hpnorm k hk)
    (fun k hk => by
      simp only [path, List.length_map] at hk
      rw [hpath_get k (by omega), hpath_get (k + 1) (by omega), ← dotL_genMulVecL gEnt G hG_entry]
      exact hpstep k hk)
    (hasDiscOrderGt_of_check gEnt G hG_entry 12 D_wit v_wit hDpos hGdiv hord)
    (hnonrefl (by ext i j; exact hGsymm i.val i.isLt j.val j.isLt))
  have hδ_dual : 2 < |(mkCycTriple mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd).traceDifference| := by
    let T2 := mkCycTriple mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd
    have hΔ2 : (polyOfList delta_l).map (Int.castRingHom ℝ) = T2.delta := by
      rw [polyOfList_eq_of_listEq hΔ]
      exact mkCycTriple_delta_eq_polyOfList mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd htqd
    have hN2 : (polyOfList negF_l).map (Int.castRingHom ℝ) = -(T2.f.comp (-X)) := by
      rw [polyOfList_eq_of_listEq hN]
      exact mkCycTriple_negF_eq_polyOfList mp_d mq_d (m + 1) hpd hqd hdisjd hdpd hdqd hodd htpd
    have hq_val := orbit_moments_eq T2 hodd rfl (vecOfList delta_l (m + 2))
      (vecOfList negF_l (m + 2)) q_vec
      (by rw [polyOfVec_vecOfList hdl]; exact hΔ2)
      (by rw [polyOfVec_vecOfList hnl]; exact hN2)
      (by rw [vecOfList_eq_vecOfL]; exact hd0)
      (fun k => by
        have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin] at hk
        simpa only [vecOfList_eq_vecOfL, q_vec, vecOfL] using hk)
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e T2 hodd]
    have h1 := hq_val 1 (by show 1 < m + 1; rcases hm79 with h | h <;> omega)
    rw [pow_one] at h1; rw [h1]; exact_mod_cast hδ
  have htr := dual_transfer_cyc mp mq mp_d mq_d (m + 1) hp hq hdisj hdp hdq hpd hqd hdisjd hdpd hdqd
    hodd htp htq htpd htqd hp_dual_eq hq_dual_eq
  exact ⟨htr.1 hDual.1, htr.2.1 hδ_dual, htr.2.2 hDual.2.2⟩

/-- Fast decidable checker for **Table 6** (12 unimodular reflective orbit-lattice isometries). -/
def checkTable6L (n : ℕ) (mp mq : List ℕ) (delta_l negF_l q_l : List ℤ)
    (G_ref U Uinv : List (List ℤ)) : Bool :=
  let negG := (List.range n).map fun i => (List.range n).map fun j => -(gramEntryL q_l i j)
  let uu := matMulLL n U Uinv
  let iso := matMulLL n (matMulLL n (matTransLL n U) negG) U
  (delta_l.length ≤ n + 1) && (negF_l.length ≤ n + 1) &&
  listEq delta_l (mkDeltaList mq n) &&
  listEq negF_l (mkNegFList mp n) &&
  (delta_l.getD 0 0 == 1) &&
  ((List.range n).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j => delta_l.getD j 0 * q_l.getD (k - j) 0).sum
    lhs == delta_l.getD k 0 + negF_l.getD k 0) &&
  ((List.range n).all fun i => (List.range n).all fun j =>
    (uu.getD i []).getD j 0 == if i == j then 1 else 0) &&
  ((List.range n).all fun i => (List.range n).all fun j =>
    (iso.getD i []).getD j 0 == (G_ref.getD i []).getD j 0)

theorem table6_case_of_check {m : ℕ}
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (hodd : Odd (m + 1))
    (delta_l negF_l q_l : List ℤ) (G_ref U Uinv : List (List ℤ))
    (hok : checkTable6L (m + 1) mp mq delta_l negF_l q_l G_ref U Uinv = true) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    (∀ i j : Fin (m + 1),
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL (m + 1) q_l) i j : ℝ)) ∧
    matOfLL (m + 1) U * matOfLL (m + 1) Uinv = 1 ∧
    (matOfLL (m + 1) U).transpose * (-(orbGramMat (vecOfL (m + 1) q_l))) * matOfLL (m + 1) U =
      matOfLL (m + 1) G_ref := by
  simp only [checkTable6L, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hdl, hnl⟩, hΔ⟩, hN⟩, hd0⟩, hrec⟩, huu⟩, hiso⟩
  have hnegG : matOfLL (m + 1) ((List.range (m + 1)).map fun i => (List.range (m + 1)).map fun j => -(gramEntryL q_l i j)) =
      -(orbGramMat (vecOfL (m + 1) q_l)) := by
    ext i j; simp [matOfLL, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, orbGramMat, gramEntryL, vecOfL]
  exact table_6_isometry_cert mp mq hp hq hdisj hdp hdq htp htq hodd
    delta_l negF_l hdl hnl hΔ hN (vecOfL (m + 1) q_l)
    (by rw [listCoeff_eq_getD_loc]; exact hd0)
    (fun k => by
      have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin] at hk
      simpa only [listCoeff_eq_getD_loc, vecOfL] using hk)
    (matOfLL (m + 1) G_ref) (matOfLL (m + 1) U) (matOfLL (m + 1) Uinv)
    (fun i j => by
      have h := huu i.val i.isLt j.val j.isLt; rw [matMulLL_get] at h
      by_cases hij : i = j
      · subst hij; simpa using h
      · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simpa [hij, hv] using h)
    (fun i j => by
      have h := hiso i.val i.isLt j.val j.isLt
      rw [matMulLL_get, intMatMul_eq_mul, matOfLL_matMulLL, matOfLL_matTransLL, hnegG] at h
      rw [intMatMul_eq_mul, intMatMul_eq_mul]; exact h)


/-! ### 2. Proposition 5.2 (30 doubled `E_8` degree-17) & Corollary 5.6(ii) (6 degree-9) -/

theorem thin_A1_1_1_4_36_B2_60 :
    let T := mkCycTriple [4, 36] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 36]) (cycProdZ [60])
      (mkCycTriple_p_map [4, 36] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 36] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 36] [60] [60] [4, 36]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, -1, 3, -4, 4, -3, 1, 1, -3, 4, -4, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 9, 16, 25, 36, 49, 64, 81, 100, 120, 140, 160, 180, 200, 220, 240]
    [[1, -2, 1, -52, -13, -58, -19, -136, -47, -790, -1486, -106, -241, -164, 144, -172, 625], [0, 1, -14, 133, -104, 131, -70, 287, -124, 1597, 2734, -354, 390, 5, -460, 488, -1268], [0, 0, 6, -172, 323, -170, 221, -376, 393, -2110, -1825, 876, -621, 226, 223, -804, 1272], [0, 0, 0, 70, -440, 243, -310, 527, -564, 2917, 982, -573, 924, -539, 86, 481, -1276], [0, 0, 0, 0, 183, -282, 461, -616, 833, -3430, -73, 292, -611, 1006, -553, 0, 639], [0, 0, 0, 0, 0, 119, -550, 767, -1004, 4237, -770, 11, 308, -693, 1178, -639, 0], [0, 0, 0, 0, 0, 0, 236, -856, 1273, -4750, 1679, -292, 5, 390, -855, 1436, -641], [0, 0, 0, 0, 0, 0, 0, 372, -1444, 5557, -2522, 595, -308, -77, 546, -1113, 1284], [0, 0, 0, 0, 0, 0, 0, 0, 635, -6070, 3431, -876, 621, -226, -223, 804, -1272], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2695, -4274, 1179, -924, 539, -86, -481, 1276], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2091, -1566, 996, -1006, 553, 0, -639], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 803, -1150, 1160, -1178, 639, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 606, -1396, 1408, -1436, 641], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770, -1724, 1752, -1284], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934, -2068, 1288], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1106, -1292], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 639]] [2, -6, -210, -12810, -87108, -28084, -109740, -236220, -684530, -11270490, -3358146, -486618, -233310, -359590, -516502, -706734, -10224] [0, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1]
    16 [-639, 1292, -1288, 1284, -641, 0, 639, -1276, 1272, -1284, 641, 0, -639, 1276, -1272, 1268, -625] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_36_B2_60

theorem thin_A1_1_1_4_36_B2_48 :
    let T := mkCycTriple [4, 36] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 36]) (cycProdZ [48])
      (mkCycTriple_p_map [4, 36] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 36] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 36] [48] [48] [4, 36]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, -1, 3, -4, 4, -3, 1, 1, -3, 4, -4, 3, -1] [1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1] [2, 4, 8, 12, 17, 24, 33, 44, 56, 68, 81, 96, 112, 128, 144, 160, 177]
    [[1, -2, 0, -2, 9, -92, 172, -436, -465, -270, -421, -168, -401, -126, -409, -172, 625], [0, 1, -2, 4, -38, 257, -820, 1220, 616, 21, 654, -127, 684, -191, 718, -151, -1268], [0, 0, 1, -6, 52, -390, 1569, -1872, 115, 130, -949, 360, -1001, 474, -1041, 460, 1256], [0, 0, 0, 3, -66, 432, -2130, 2485, -768, 817, 1182, -655, 1284, -791, 1350, -783, -1260], [0, 0, 0, 0, 30, -428, 2194, -2672, 1715, -1470, -33, 1056, -1200, 1200, -1264, 1264, 623], [0, 0, 0, 0, 0, 182, -2020, 2330, -2368, 2417, -930, 93, 1200, -1200, 1264, -1264, 16], [0, 0, 0, 0, 0, 0, 822, -1836, 2335, -3070, 2079, -1056, 51, 1326, -855, 1436, -641], [0, 0, 0, 0, 0, 0, 0, 710, -2184, 2821, -3042, 2205, -1200, -75, 546, -1113, 1284], [0, 0, 0, 0, 0, 0, 0, 0, 955, -2670, 2747, -3336, 2050, -1200, 330, 804, -1272], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1225, -2514, 3041, -2916, 2134, -1264, 158, 1276], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1196, -2808, 2599, -3126, 1817, -1264, -623], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1364, -2316, 2809, -2442, 1903, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1149, -2526, 2119, -2700, 657], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1275, -1810, 2377, -1300], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934, -2068, 1288], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1106, -1292], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 639]] [2, -6, -6, -30, -2730, -74802, -1459050, -678050, -935900, -1465100, -1223508, -1567236, -976650, -1190850, -516502, -706734, -10224] [0, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1]
    16 [-639, 1292, -1288, 1300, -657, 16, 623, -1276, 1272, -1284, 641, -16, -623, 1260, -1256, 1268, -625] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_36_B2_48

theorem thin_A1_1_1_4_36_B2_40 :
    let T := mkCycTriple [4, 36] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 36]) (cycProdZ [40])
      (mkCycTriple_p_map [4, 36] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 36] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 36] [40] [40] [4, 36]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, -1, 3, -4, 4, -3, 1, 1, -3, 4, -4, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88, 100, 113, 128, 145]
    [[1, -2, 0, -2, 0, -2, 25, -44, 132, -3084, -1324, -2412, -3235, -742, -2971, -344, 1121], [0, 1, -2, 4, -2, 4, -78, 135, -484, 8884, -4676, 5524, 5464, -2069, 5766, -2541, -2276], [0, 0, 1, -6, 4, -6, 96, -210, 867, -13728, 18912, -9136, -4783, 4298, -8651, 5336, 2232], [0, 0, 0, 3, -6, 8, -114, 228, -1158, 18213, -30912, 15360, 3872, -3193, 11446, -8221, -2236], [0, 0, 0, 0, 3, -10, 132, -246, 1212, -21210, 42305, -20172, 725, 2282, -10295, 11360, 1071], [0, 0, 0, 0, 0, 5, -150, 264, -1266, 21480, -50190, 24139, -4776, 2739, 9174, -10209, 80], [0, 0, 0, 0, 0, 0, 70, -260, 1254, -20208, 51622, -25716, 9797, -6790, -3987, 9432, -1185], [0, 0, 0, 0, 0, 0, 0, 114, -1132, 17578, -49392, 24314, -13848, 11811, -1050, -4245, 2340], [0, 0, 0, 0, 0, 0, 0, 0, 474, -13884, 43706, -21456, 15377, -15862, 6237, -792, -2264], [0, 0, 0, 0, 0, 0, 0, 0, 0, 5454, -35476, 16942, -16288, 16967, -11274, 5979, 2268], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14230, -12884, 13901, -17878, 12425, -11360, -1071], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5258, -11672, 15067, -13546, 12511, -80], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5369, -12838, 10661, -13976, 1217], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6111, -7866, 11091, -2372], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3916, -8296, 2328], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4260, -2332], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1151]] [2, -6, -6, -30, -30, -70, -11970, -27018, -430866, -38805210, -261874690, -28230202, -18748548, -23930676, -4170540, -4903260, -18416] [0, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1]
    16 [-1151, 2332, -2328, 2372, -1217, 80, 1071, -2268, 2264, -2340, 1185, -80, -1071, 2236, -2232, 2276, -1121] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_36_B2_40

theorem thin_A1_1_1_4_28_B2_48 :
    let T := mkCycTriple [4, 28] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 28]) (cycProdZ [48])
      (mkCycTriple_p_map [4, 28] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 28] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 28] [48] [48] [4, 28]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 3, -1] [1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1] [2, 4, 9, 16, 25, 36, 49, 64, 80, 96, 112, 128, 144, 160, 175, 188, 200]
    [[1, -2, 1, -52, -13, -58, -19, -136, -419, -130, -121, -152, 17, -6, -289, -124, 433], [0, 1, -14, 133, -104, 131, -70, 287, 732, -237, 114, 145, -40, 31, 502, -103, -884], [0, 0, 6, -172, 323, -170, 221, -376, -374, 680, -386, -76, 31, -54, -55, 440, 439], [0, 0, 0, 70, -440, 243, -310, 527, 52, -322, 744, -310, -20, 41, -378, 7, 8], [0, 0, 0, 0, 183, -282, 461, -616, 306, 0, -358, 820, -10, -24, 440, -440, 8], [0, 0, 0, 0, 0, 119, -550, 767, -628, 358, 0, -434, 44, -14, -440, 440, -8], [0, 0, 0, 0, 0, 0, 236, -856, 986, -680, 386, 76, -31, 54, 55, -440, 8], [0, 0, 0, 0, 0, 0, 0, 372, -1308, 1038, -744, 310, 20, -41, 378, -7, -8], [0, 0, 0, 0, 0, 0, 0, 0, 635, -1490, 1009, -820, 10, 24, -440, 440, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 765, -1374, 1199, -44, 14, 440, -440, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 716, -1640, 65, -54, -55, 440, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 868, -88, 79, -378, 7, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, -102, 825, -440, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, -1258, 887, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 646, -1444, 457], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770, -908], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447]] [2, -6, -210, -12810, -87108, -28084, -109740, -236220, -388620, -547740, -466116, -664020, -1530, -1938, -248710, -344190, -7152] [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1]
    16 [-447, 908, -457, 8, -8, -8, 8, -8, 8, 8, -8, 8, -8, -8, -439, 884, -433] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_28_B2_48

theorem thin_A1_1_1_4_28_B2_40 :
    let T := mkCycTriple [4, 28] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 28]) (cycProdZ [40])
      (mkCycTriple_p_map [4, 28] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 28] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 28] [40] [40] [4, 28]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 9, 16, 24, 32, 40, 48, 57, 68, 81, 96, 112, 128, 143, 156, 168]
    [[1, -2, 1, -52, -83, -34, 37, -328, 751, -258, -313, -152, -17, -6, -289, -124, 433], [0, 1, -14, 133, 68, 29, -134, 923, -2096, 821, 450, -47, 28, -7, 502, -103, -884], [0, 0, 6, -172, 190, 0, 86, -1244, 2363, -1090, 315, 336, -24, 24, -440, 440, 439], [0, 0, 0, 70, -388, 86, 0, 594, -2088, 937, -894, 429, 24, -24, 440, -440, 8], [0, 0, 0, 0, 183, -186, 167, -164, 1323, -882, 695, -1160, 10, 24, -440, 440, -8], [0, 0, 0, 0, 0, 95, -350, 1409, -1048, 729, -558, 961, -44, 14, 440, -440, 8], [0, 0, 0, 0, 0, 0, 172, -2488, 2831, -674, 359, -824, 31, -54, -55, 440, -8], [0, 0, 0, 0, 0, 0, 0, 1188, -4176, 1237, -222, 625, -20, 41, -378, 7, 8], [0, 0, 0, 0, 0, 0, 0, 0, 1895, -1506, 987, -336, 24, -24, 440, -440, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 637, -1566, 1101, -24, 24, -440, 440, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 716, -1832, 58, -24, 440, -440, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 868, -92, 62, -440, 440, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, -102, 825, -440, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, -1258, 887, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 646, -1444, 457], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770, -908], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447]] [2, -6, -210, -12810, -69540, -16340, -51084, -2251260, -4828460, -456092, -466116, -664020, -1530, -1938, -248710, -344190, -7152] [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1]
    16 [-447, 908, -457, 8, -8, 8, -8, 8, -8, -8, 8, -8, 8, -8, -439, 884, -433] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_28_B2_40

theorem thin_A1_1_1_4_28_B2_15_30 :
    let T := mkCycTriple [4, 28] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 28]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 28] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 28] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 28] [15, 30] [15, 30] [4, 28]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 8, 12, 16, 20, 25, 32, 40, 48, 57, 68, 81, 96, 111, 124, 137]
    [[1, -2, 0, -2, 0, -2, 25, -44, -32, -52, 324, -3396, 2829, -6762, -9235, -592, 1345], [0, 1, -2, 4, -2, 4, -78, 135, 12, 72, -892, 10676, -19344, 18147, 17962, -8569, -2756], [0, 0, 1, -6, 4, -6, 96, -210, 113, -92, 936, -15780, 46770, -28212, -15222, 17888, 1303], [0, 0, 0, 3, -6, 8, -114, 228, -222, 243, -980, 16000, -65360, 40910, 12532, -15074, 104], [0, 0, 0, 0, 3, -10, 132, -246, 252, -378, 1539, -17352, 67023, -51390, -8385, 12384, -72], [0, 0, 0, 0, 0, 5, -150, 264, -282, 408, -1998, 22977, -73248, 55329, 4350, -8163, 72], [0, 0, 0, 0, 0, 0, 70, -260, 328, -412, 1902, -25272, 92943, -56574, -129, 4128, -24], [0, 0, 0, 0, 0, 0, 0, 114, -348, 432, -1684, 21962, -99168, 60513, -3906, 93, 24], [0, 0, 0, 0, 0, 0, 0, 0, 158, -452, 1728, -19740, 86535, -61758, 8127, -4128, 24], [0, 0, 0, 0, 0, 0, 0, 0, 0, 210, -1772, 19960, -78320, 55625, -12162, 8349, -24], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 786, -17916, 77154, -47220, 15050, -12384, 72], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7326, -66864, 39774, -17740, 15198, -72], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26805, -30954, 19221, -17888, 104], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12123, -20566, 19295, -104], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10072, -21232, 1465], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10664, -2876], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1407]] [2, -6, -6, -30, -30, -70, -11970, -27018, -49770, -82530, -959706, -65457810, -866552040, -122102856, -13425976, -15004248, -22512] [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1]
    16 [-1407, 2876, -1465, 104, -104, 72, -72, 24, -24, -24, 24, -72, 72, -104, -1303, 2756, -1345] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_28_B2_15_30

theorem thin_A1_1_1_4_12_24_B2_40 :
    let T := mkCycTriple [4, 12, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 24]) (cycProdZ [40])
      (mkCycTriple_p_map [4, 12, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 12, 24] [40] [40] [4, 12, 24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, -1, 3, -2, -2, 4, -4, 2, 2, -3, 1, 1, -3, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 9, 16, 25, 36, 48, 60, 72, 84, 96, 108, 120, 132, 144, 156, 168]
    [[1, -2, 1, -52, -13, -58, -69, -36, 8, -44, 250, -440, -755, -94, -249, -108, 369], [0, 1, -14, 133, -104, 131, 106, -15, -60, 96, -596, 1850, 1220, -95, 430, -87, -756], [0, 0, 6, -172, 323, -170, -11, 88, -9, -126, 539, -2888, 430, 344, -376, 376, 375], [0, 0, 0, 70, -440, 243, -70, 7, 104, 13, -434, 2387, -1876, 206, 376, -376, 8], [0, 0, 0, 0, 183, -282, 165, -88, 9, 126, 17, -1632, 2064, -688, 202, 484, -377], [0, 0, 0, 0, 0, 119, -246, 183, -104, -13, 434, -279, -2064, 688, -752, 94, 764], [0, 0, 0, 0, 0, 0, 118, -300, 225, -126, -17, 1632, -153, -782, 503, -860, 2], [0, 0, 0, 0, 0, 0, 0, 154, -372, 291, -434, 279, 2064, 43, -322, 665, -772], [0, 0, 0, 0, 0, 0, 0, 0, 190, -460, 794, -2072, -602, 688, -202, -484, 760], [0, 0, 0, 0, 0, 0, 0, 0, 0, 234, -1140, 3482, -844, -138, 752, -94, -764], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 556, -4520, 2494, -344, -174, 860, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2108, -3940, 894, -376, -282, 772], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1911, -1470, 705, -376, -375], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 731, -1074, 759, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550, -1236, 393], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 658, -780], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -210, -12810, -87108, -28084, -18172, -29260, -44460, -65052, -293012, -4028388, -2793882, -402050, -180950, -252014, -6128] [0, 2, -1, 0, 1, -2, 0, 2, -2, 2, 0, -2, 1, 0, -1, 2, -1]
    8 [1, -20, 39, -24, -9, 60, -94, 60, -8, -28, 38, 4, -47, 56, -47, 20, -1] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_12_24_B2_40

theorem thin_A1_1_1_4_12_24_B2_15_30 :
    let T := mkCycTriple [4, 12, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 24]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 12, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 12, 24] [15, 30] [15, 30] [4, 12, 24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, -1, 3, -2, -2, 4, -4, 2, 2, -3, 1, 1, -3, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 8, 12, 17, 24, 32, 40, 48, 56, 65, 76, 88, 100, 113, 128, 144]
    [[1, -2, 0, -2, 9, -92, -64, -116, -291, -186, 2931, -6200, -1945, -706, -299, -40, 545], [0, 1, -2, 4, -38, 257, 12, 168, 404, 19, -6678, 23889, -400, 1235, 570, -249, -1124], [0, 0, 1, -6, 52, -390, 235, -220, -264, 156, 5252, -35732, 14579, -1570, -455, 560, 535], [0, 0, 0, 3, -66, 432, -450, 525, 124, -16, -3980, 28788, -24792, 3999, 346, -445, 40], [0, 0, 0, 0, 30, -428, 560, -740, 630, 0, 2262, -19620, 20843, -5458, 173, 376, -569], [0, 0, 0, 0, 0, 182, -612, 792, -1276, 754, 0, 8378, -15320, 4087, -662, 143, 1148], [0, 0, 0, 0, 0, 0, 274, -844, 1416, -1524, 3560, -3100, 5723, -3298, 373, -712, 18], [0, 0, 0, 0, 0, 0, 0, 390, -1556, 1664, -6812, 18640, -200, 1927, -102, 423, -1172], [0, 0, 0, 0, 0, 0, 0, 0, 759, -1866, 8025, -32428, 11555, -1138, -187, -152, 1128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 945, -9510, 38875, -21768, 3567, 458, -137, -1132], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4524, -39240, 28295, -5026, 61, 488, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16756, -30640, 5555, -550, 31, 1156], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13391, -5890, 665, -560, -535], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2619, -774, 675, -40], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 380, -824, 601], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 420, -1180], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 575]] [2, -6, -6, -30, -2730, -74802, -160290, -296010, -956340, -1425060, -18951036, -224379596, -140284116, -4976100, -39900, -48300, -9200] [0, 2, -1, 0, 1, -2, 0, 2, -2, 2, 0, -2, 1, 0, -1, 2, -1]
    8 [1, -36, 63, -24, -33, 124, -190, 140, -72, 20, 6, 68, -143, 152, -135, 68, -9] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_12_24_B2_15_30

theorem thin_A1_1_1_4_8_24_B2_60 :
    let T := mkCycTriple [4, 8, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 24]) (cycProdZ [60])
      (mkCycTriple_p_map [4, 8, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 8, 24] [60] [60] [4, 8, 24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, 0, 0, 0, 0, 0, 0, 1, -3, 4, -4, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 9, 16, 25, 36, 48, 60, 72, 84, 95, 104, 111, 116, 119, 120, 120]
    [[1, -2, 1, -52, -13, -58, -69, -36, 8, -44, -218, -568, -211, -278, 497, -92, 481], [0, 1, -14, 133, -104, 131, 106, -15, -60, 96, 324, 198, -156, 393, -1102, 727, -996], [0, 0, 6, -172, 323, -170, -11, 88, -9, -126, -43, 688, -11, -330, 807, -1332, 1032], [0, 0, 0, 70, -440, 243, -70, 7, 104, 13, -182, 13, 712, 89, -450, 945, -1036], [0, 0, 0, 0, 183, -282, 165, -88, 9, 126, 43, -688, 11, 330, 31, -496, 527], [0, 0, 0, 0, 0, 119, -246, 183, -104, -13, 182, -13, -712, -89, 450, -15, -16], [0, 0, 0, 0, 0, 0, 118, -300, 225, -126, -43, 688, -11, -330, -31, 496, -16], [0, 0, 0, 0, 0, 0, 0, 154, -372, 291, -182, 13, 712, 89, -450, 15, 16], [0, 0, 0, 0, 0, 0, 0, 0, 190, -460, 602, -688, 11, 330, 31, -496, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 234, -1052, 2090, -712, -89, 450, -15, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 556, -4008, 1947, -330, -31, 496, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2236, -3716, 927, -450, 15, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2103, -1702, 993, -588, 497], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 979, -1598, 1223, -1012], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 838, -1828, 1048], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 930, -1052], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 511]] [2, -6, -210, -12810, -87108, -28084, -18172, -29260, -44460, -65052, -310804, -4702308, -4117674, -820402, -389670, -475230, -16352] [0, 2, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, -1, 2, -2, 2, -1]
    8 [263, -556, 568, -540, 265, 8, -16, -8, 16, 8, -16, -8, 279, -548, 552, -524, 249] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_8_24_B2_60

theorem thin_A1_1_1_4_8_24_B2_15_30 :
    let T := mkCycTriple [4, 8, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 24]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 8, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 8, 24] [15, 30] [15, 30] [4, 8, 24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, 0, 0, 0, 0, 0, 0, 1, -3, 4, -4, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47, 52, 57, 64, 72]
    [[1, -2, -1, -52, 83, -34, 29, -52, -8, -12, 170, -328, -465, -150, -433, -92, 481], [0, 1, -10, 75, -264, 107, -90, 159, 4, 16, -516, 990, 748, -215, 790, -295, -996], [0, 0, 6, -108, 285, -190, 157, -272, 21, -26, 637, -1664, -375, 498, -1177, 652, 968], [0, 0, 0, 70, -344, 197, -230, 391, -48, 63, -846, 2031, -16, -25, 1534, -1039, -972], [0, 0, 0, 0, 183, -194, 211, -464, 85, -90, 1213, -2240, 489, -366, -1023, 1488, 463], [0, 0, 0, 0, 0, 95, -186, 393, -112, 127, -1422, 2607, -880, 839, 542, -977, 48], [0, 0, 0, 0, 0, 0, 86, -316, 99, -154, 1789, -2816, 1353, -1230, -31, 496, -16], [0, 0, 0, 0, 0, 0, 0, 138, -84, 129, -1998, 3183, -1744, 1703, -450, 15, 16], [0, 0, 0, 0, 0, 0, 0, 0, 38, -108, 1654, -3392, 2217, -2094, 961, -496, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 50, -1380, 2802, -2608, 2567, -1442, 1007, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, -2200, 2343, -2958, 1953, -1488, 48], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 948, -2060, 2593, -2434, 1999, -48], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 957, -2310, 2047, -2572, 561], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1107, -1690, 2185, -1076], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 838, -1828, 1048], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 930, -1052], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 511]] [2, -6, -210, -12810, -69540, -16340, -11868, -26220, -1900, -3100, -440820, -907236, -706266, -927666, -389670, -475230, -16352] [0, 2, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, -1, 2, -2, 2, -1]
    8 [263, -556, 568, -588, 329, -56, 48, -24, 16, 8, -16, 40, 215, -484, 488, -508, 249] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_8_24_B2_15_30

theorem thin_A1_1_1_3_4_6_24_B2_60 :
    let T := mkCycTriple [3, 4, 6, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 24]) (cycProdZ [60])
      (mkCycTriple_p_map [3, 4, 6, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 6, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [3, 4, 6, 24] [60] [60] [3, 4, 6, 24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 7, -5, 2, 2, -4, 4, -2, -2, 5, -7, 7, -5, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 8, 12, 17, 24, 32, 40, 48, 56, 63, 68, 72, 76, 79, 80, 80]
    [[1, -2, 0, -2, 9, -92, -64, -116, -291, -186, -2739, -7736, 1933, -174, 1407, -232, 481], [0, 1, -2, 4, -38, 257, 12, 168, 404, 19, 4518, 3279, -5232, 649, -2938, 2045, -1060], [0, 0, 1, -6, 52, -390, 235, -220, -264, 156, -4732, 4740, 3471, -1170, 3573, -3808, 1689], [0, 0, 0, 3, -66, 432, -450, 525, 124, -16, 5164, -5884, -1144, 819, -4230, 4559, -2272], [0, 0, 0, 0, 30, -428, 560, -740, 630, 0, -2262, 14628, -999, -238, 2023, -4984, 1847], [0, 0, 0, 0, 0, 182, -612, 792, -1276, 754, 0, -9146, 4456, -267, 294, 2197, -1276], [0, 0, 0, 0, 0, 0, 274, -844, 1416, -1524, 3656, 3868, -3497, 910, -1759, 584, 78], [0, 0, 0, 0, 0, 0, 0, 390, -1556, 1664, -7748, 5952, 2616, -773, 3290, -2397, 1076], [0, 0, 0, 0, 0, 0, 0, 0, 759, -1866, 7911, -23236, 1025, 498, -2001, 3928, -1224], [0, 0, 0, 0, 0, 0, 0, 0, 0, 945, -8394, 24261, -5928, 221, 646, -2291, 1228], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4524, -29256, 7059, -1170, 1737, 472, -126], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18292, -8912, 1431, -4230, 2491, -1028], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5061, -1646, 3947, -5216, 1753], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 897, -3642, 4817, -2336], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1836, -4280, 1815], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2068, -1244], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 575]] [2, -6, -6, -30, -2730, -74802, -160290, -296010, -956340, -1425060, -20688252, -277727436, -18158868, -548964, -949212, -1189100, -27600] [0, 2, -3, 4, -3, 2, 0, -2, 2, -2, 0, 2, -3, 4, -3, 2, -1]
    8 [21, -52, 53, -32, -21, 84, -106, 100, -56, -4, 50, -84, 69, -32, 3, 20, -13] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_3_4_6_24_B2_60

theorem thin_A1_1_1_3_4_6_24_B2_40 :
    let T := mkCycTriple [3, 4, 6, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 24]) (cycProdZ [40])
      (mkCycTriple_p_map [3, 4, 6, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 6, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [3, 4, 6, 24] [40] [40] [3, 4, 6, 24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 7, -5, 2, 2, -4, 4, -2, -2, 5, -7, 7, -5, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56]
    [[1, -2, -1, -52, 83, -34, 29, -52, -8, -12, -330, -344, -467, -142, 329, -76, 337], [0, 1, -10, 75, -264, 107, -90, 159, 4, 16, 564, -474, 612, 81, -726, 519, -724], [0, 0, 6, -108, 285, -190, 157, -272, 21, -26, -653, 1176, -1470, -80, 808, -992, 1113], [0, 0, 0, 70, -344, 197, -230, 391, -48, 63, 694, -1357, 2252, -206, -928, 1112, -1504], [0, 0, 0, 0, 183, -194, 211, -464, 85, -90, -57, 1824, -1968, 656, 374, -1156, 1175], [0, 0, 0, 0, 0, 95, -186, 393, -112, 127, -522, 87, 1968, -656, 240, 450, -796], [0, 0, 0, 0, 0, 0, 86, -316, 99, -154, 1159, -1824, 57, 798, -569, 316, 30], [0, 0, 0, 0, 0, 0, 0, 138, -84, 129, -1738, 3735, -1968, -123, 966, -759, 740], [0, 0, 0, 0, 0, 0, 0, 0, 38, -108, 1494, -5816, 3526, -656, -374, 1156, -792], [0, 0, 0, 0, 0, 0, 0, 0, 0, 50, -1260, 4998, -5292, 1270, -240, -450, 796], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, -4296, 4434, -2048, 914, -316, -30], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2204, -3652, 1762, -1648, 1142, -740], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1911, -1454, 1423, -1952, 1177], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 779, -1206, 1689, -1568], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 614, -1396, 1191], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690, -812], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -210, -12810, -69540, -16340, -11868, -26220, -1900, -3100, -341620, -4211844, -2977338, -478306, -211830, -264270, -18384] [0, 2, -3, 4, -3, 2, 0, -2, 2, -2, 0, 2, -3, 4, -3, 2, -1]
    8 [5, -4, -19, 64, -125, 180, -202, 180, -120, 44, 18, -52, 53, -32, 11, 4, -5] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_3_4_6_24_B2_40

theorem thin_A1_1_1_4_12_20_B2_15_30 :
    let T := mkCycTriple [4, 12, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 20]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 12, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 12, 20] [15, 30] [15, 30] [4, 12, 20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 2, 2, -2, -2, 3, -1, 0, 0, 1, -3, 2, 2, -2, -2, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89, 100, 113, 128, 144]
    [[1, -2, 1, -52, -83, -34, 37, -328, -437, -98, 21, -204, 4595, -698, -389, -56, 417], [0, 1, -14, 133, 68, 29, -134, 923, 392, 89, -70, 589, -10776, 2551, 734, -319, -868], [0, 0, 6, -172, 190, 0, 86, -1244, 954, 0, 46, -796, 9003, -3434, -61, 776, -10], [0, 0, 0, 70, -388, 86, 0, 594, -1924, 230, 0, 390, -5720, 2383, -562, -103, 908], [0, 0, 0, 0, 183, -186, 167, -164, 729, -522, 79, -136, 5735, -1914, 187, -632, 2], [0, 0, 0, 0, 0, 95, -350, 1409, 196, 283, -174, 927, -7184, 2315, 158, 257, -900], [0, 0, 0, 0, 0, 0, 172, -2488, 1908, 0, 92, -1592, 9991, -2522, -9, 144, 439], [0, 0, 0, 0, 0, 0, 0, 1188, -3848, 460, 0, 780, -11440, 2923, -130, 5, 8], [0, 0, 0, 0, 0, 0, 0, 0, 1895, -946, 137, -68, 6875, -3130, 279, -144, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 477, -278, 1265, -3592, 2079, -418, 293, -8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, -2388, 10979, -1610, 43, -488, 441], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1170, -17160, 3463, 302, 113, -892], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8015, -4346, 371, 344, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1843, -994, 329, 884], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 484, -1064, 26], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 540, -924], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447]] [2, -6, -210, -12810, -69540, -16340, -51084, -2251260, -5423490, -329130, -26910, -1875510, -59086580, -2676036, -65340, -80460, -7152] [0, 2, 0, -2, 0, 2, -1, 0, 0, 0, -1, 2, 0, -2, 0, 2, -1]
    8 [-13, 84, -142, 68, 14, 20, -67, 56, -32, 8, 3, 44, -78, -4, 86, -52, 5] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_12_20_B2_15_30

theorem thin_A1_1_1_4_8_20_B2_48 :
    let T := mkCycTriple [4, 8, 20] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 20]) (cycProdZ [48])
      (mkCycTriple_p_map [4, 8, 20] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 20] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 8, 20] [48] [48] [4, 8, 20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 1, -3, 3, -1, 0, 0, 1, -3, 3, -1, 1, -3, 3, -1] [1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1] [2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79, 80, 80, 80, 81]
    [[1, -2, 1, -52, -83, -34, 37, -328, -437, -98, -186, -186, 289, -68, 16, -76, 353], [0, 1, -14, 133, 68, 29, -134, 923, 392, 89, 298, 62, -654, 459, -108, 168, -740], [0, 0, 6, -172, 190, 0, 86, -1244, 954, 0, -115, 298, 218, -790, 529, -184, 391], [0, 0, 0, 70, -388, 86, 0, 594, -1924, 230, 0, -177, 302, 218, -882, 567, -8], [0, 0, 0, 0, 183, -186, 167, -164, 729, -522, 56, -62, -63, 336, 246, -996, 393], [0, 0, 0, 0, 0, 95, -350, 1409, 196, 283, -174, 180, -218, -29, 368, 322, -780], [0, 0, 0, 0, 0, 0, 172, -2488, 1908, 0, 115, -298, 260, -286, -23, 368, 367], [0, 0, 0, 0, 0, 0, 0, 1188, -3848, 460, 0, 177, -302, 328, -330, 15, 16], [0, 0, 0, 0, 0, 0, 0, 0, 1895, -946, 298, 62, 63, -336, 368, -368, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 477, -646, 298, 218, 29, -368, 368, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 345, -894, 302, 218, 39, -444, 369], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 531, -906, 438, 222, 153, -756], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 478, -1076, 506, 184, 375], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 546, -1212, 582, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 614, -1364, 409], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690, -796], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -210, -12810, -69540, -16340, -51084, -2251260, -5423490, -329130, -122130, -253818, -130494, -167622, -211830, -264270, -12256] [0, 2, -1, 0, -1, 2, -1, 0, 0, 0, -1, 2, -1, 0, -1, 2, -1]
    8 [199, -428, 241, -8, 191, -396, 201, -16, 16, 8, 183, -412, 225, -16, 207, -388, 185] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_8_20_B2_48

theorem thin_A1_1_1_4_8_20_B2_15_30 :
    let T := mkCycTriple [4, 8, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 20]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 8, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 8, 20] [15, 30] [15, 30] [4, 8, 20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 1, -3, 3, -1, 0, 0, 1, -3, 3, -1, 1, -3, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48, 52, 57, 64, 72]
    [[1, -2, 0, -2, -9, -92, 556, -644, -11, -166, -221, -344, 467, -142, -329, -76, 353], [0, 1, -2, 4, -2, 111, -1332, 2644, -684, 363, 318, -61, -1256, 487, 590, -215, -740], [0, 0, 1, -6, 28, -98, 1039, -4152, 2887, -502, -67, 524, 733, -750, -207, 552, 359], [0, 0, 0, 3, -54, 176, -742, 3127, -4552, 1009, -146, 229, -172, 481, -146, -169, 24], [0, 0, 0, 0, 30, -300, 1134, -2632, 3422, -1508, 562, -1040, 923, -294, -145, -260, 361], [0, 0, 0, 0, 0, 182, -1636, 3822, -2872, 1282, -988, 2546, -1712, 639, 406, -31, -748], [0, 0, 0, 0, 0, 0, 822, -4444, 4189, -1006, 939, -3824, 2747, -902, -23, 368, 367], [0, 0, 0, 0, 0, 0, 0, 2014, -4884, 1203, -842, 3419, -3536, 1247, -330, 15, 16], [0, 0, 0, 0, 0, 0, 0, 0, 2215, -1342, 1093, -2956, 3013, -1510, 713, -368, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 609, -1306, 3709, -2452, 1241, -1066, 751, -16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, -4520, 3203, -1054, 775, -1180, 401], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2204, -3992, 1399, -514, 889, -788], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1911, -1662, 897, -552, 407], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 779, -1250, 935, -24], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 614, -1364, 409], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690, -796], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -6, -30, -2730, -74802, -827754, -4461010, -5395740, -377580, -341620, -4211844, -2977338, -478306, -211830, -264270, -12256] [0, 2, -1, 0, -1, 2, -1, 0, 0, 0, -1, 2, -1, 0, -1, 2, -1]
    8 [199, -428, 241, -32, 223, -428, 233, -24, 16, 8, 183, -388, 193, 16, 175, -380, 185] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_8_20_B2_15_30

theorem thin_A1_1_1_4_9_18_B2_48 :
    let T := mkCycTriple [4, 9, 18] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 9, 18]) (cycProdZ [48])
      (mkCycTriple_p_map [4, 9, 18] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 9, 18] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 9, 18] [48] [48] [4, 9, 18]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, 1, -3, 4, -4, 3, -1, 1, -3, 4, -4, 3, -1] [1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1] [2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48, 48, 48, 48, 49]
    [[1, -2, 0, -2, 9, -92, -556, -644, 11, -166, 221, -344, -467, -142, 329, -76, 337], [0, 1, -2, 4, -38, 257, 892, -68, -728, 301, -566, 1437, 612, 81, -726, 519, -724], [0, 0, 1, -6, 52, -390, -159, 1272, -63, -378, 563, -2472, 555, 62, 479, -916, 776], [0, 0, 0, 3, -66, 432, -570, 57, 1392, 87, -522, 2291, -1684, 327, -202, 593, -780], [0, 0, 0, 0, 30, -428, 1166, -1272, 63, 378, 57, -1824, 1968, -656, 240, -240, 399], [0, 0, 0, 0, 0, 182, -1652, 2158, -1392, -87, 522, -87, -1968, 656, -240, 240, -16], [0, 0, 0, 0, 0, 0, 822, -3612, 2373, -378, -57, 1824, -57, -798, 569, -316, 353], [0, 0, 0, 0, 0, 0, 0, 2014, -3976, 707, -522, 87, 1968, 123, -966, 759, -740], [0, 0, 0, 0, 0, 0, 0, 0, 2215, -1094, 829, -2168, -410, 656, 374, -1156, 792], [0, 0, 0, 0, 0, 0, 0, 0, 0, 609, -1174, 3261, -1356, -42, 240, 450, -796], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, -4296, 2523, -594, 105, 240, 367], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2204, -3652, 983, -442, 143, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1911, -1454, 809, -556, 369], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 779, -1206, 999, -756], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 614, -1396, 808], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690, -812], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -6, -30, -2730, -74802, -827754, -4461010, -5395740, -377580, -341620, -4211844, -2977338, -478306, -211830, -264270, -18384] [0, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1]
    6 [-101, 236, -268, 252, -129, 8, -91, 220, -252, 236, -113, 16, -117, 228, -242, 220, -97] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_9_18_B2_48

theorem thin_A1_1_1_4_9_18_B2_40 :
    let T := mkCycTriple [4, 9, 18] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 9, 18]) (cycProdZ [40])
      (mkCycTriple_p_map [4, 9, 18] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 9, 18] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 9, 18] [40] [40] [4, 9, 18]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, 1, -3, 4, -4, 3, -1, 1, -3, 4, -4, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40, 44, 47, 48, 49]
    [[1, -2, 0, -2, 0, -2, -25, -44, 324, -156, -580, -1780, -3061, -326, 827, -216, 289], [0, 1, -2, 4, -2, 4, 22, 41, -740, 740, 924, -1212, 4584, 75, -1750, 1421, -676], [0, 0, 1, -6, 4, -6, 16, -22, 557, -1208, 480, 5400, -4631, 422, 981, -2344, 824], [0, 0, 0, 3, -6, 8, -54, 60, -370, 895, -1768, 4784, 5904, -615, -170, 1251, -828], [0, 0, 0, 0, 3, -10, 92, -98, 420, -630, 1235, -15580, 1843, 890, -105, -224, 399], [0, 0, 0, 0, 0, 5, -130, 136, -470, 680, -730, 11315, -10504, 403, 394, -159, -16], [0, 0, 0, 0, 0, 0, 70, -196, 682, -808, 590, -7780, 6045, -2106, 1037, 232, 257], [0, 0, 0, 0, 0, 0, 0, 114, -940, 1150, -568, 7334, -1976, 1469, -2538, 1739, -644], [0, 0, 0, 0, 0, 0, 0, 0, 474, -1356, 1710, -5400, 4631, -422, 1219, -3240, 888], [0, 0, 0, 0, 0, 0, 0, 0, 0, 630, -2676, 13038, -5904, 615, 170, 1381, -892], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1310, -21580, 10949, -890, 105, 224, 367], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10950, -17064, 1797, -394, 159, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8911, -2950, 1275, -664, 321], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1599, -2198, 1869, -708], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1100, -2792, 856], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1316, -860], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -6, -30, -30, -70, -11970, -27018, -248850, -412650, -1434450, -97575450, -56994756, -1758900, -361900, -504028, -18384] [0, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1]
    6 [-107, 284, -352, 300, -135, 8, -97, 292, -378, 284, -83, -8, -117, 276, -326, 268, -103] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_9_18_B2_40

theorem thin_A1_1_1_4_9_18_B2_15_30 :
    let T := mkCycTriple [4, 9, 18] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 9, 18]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 9, 18] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 9, 18] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 9, 18] [15, 30] [15, 30] [4, 9, 18]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 3, -1, 1, -3, 4, -4, 3, -1, 1, -3, 4, -4, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32, 36, 40, 44, 48]
    [[1, -2, -1, -52, 83, -34, -37, -328, 437, -98, 186, -186, -289, -68, -16, -76, 337], [0, 1, -10, 75, -264, 107, 14, 389, -1356, 303, -446, 682, 502, -187, -44, 136, -724], [0, 0, 6, -108, 285, -190, 117, -504, 1411, -526, 597, -1128, -203, 434, -241, -196, 728], [0, 0, 0, 70, -344, 197, -270, 1323, -1572, 537, -754, 1403, -88, -101, 518, -127, -732], [0, 0, 0, 0, 183, -194, 315, -2088, 2597, -530, 675, -1560, 421, -190, -135, 480, 351], [0, 0, 0, 0, 0, 95, -338, 2149, -3516, 735, -590, 1357, -712, 523, -202, -97, 32], [0, 0, 0, 0, 0, 0, 172, -2264, 3571, -958, 741, -1272, 483, -882, 569, -316, 353], [0, 0, 0, 0, 0, 0, 0, 1188, -3732, 969, -898, 1547, -296, 653, -966, 759, -740], [0, 0, 0, 0, 0, 0, 0, 0, 1895, -962, 819, -1704, 629, -398, 719, -1156, 792], [0, 0, 0, 0, 0, 0, 0, 0, 0, 477, -734, 1501, -920, 731, -442, 833, -796], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 345, -1230, 980, -1022, 825, -480, 415], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 531, -1006, 1048, -1162, 863, -32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 478, -1108, 1184, -1276, 417], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 546, -1244, 1336, -804], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 614, -1396, 808], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690, -812], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -210, -12810, -69540, -16340, -51084, -2251260, -5423490, -329130, -122130, -253818, -130494, -167622, -211830, -264270, -18384] [0, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1]
    6 [-101, 236, -268, 276, -171, 56, -139, 244, -258, 236, -113, -8, -75, 180, -194, 196, -91] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_9_18_B2_15_30

theorem thin_A1_1_1_4_12_16_B2_40 :
    let T := mkCycTriple [4, 12, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 16]) (cycProdZ [40])
      (mkCycTriple_p_map [4, 12, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 12, 16] [40] [40] [4, 12, 16]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 0, 0, 1, -3, 4, -4, 3, -1, 0, 0, 1, -3, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49, 52, 57, 64, 73]
    [[1, -2, 1, -52, -83, -34, -29, -52, 8, -12, 330, -344, 467, -142, -329, -76, 353], [0, 1, -14, 133, 68, 29, 26, 49, -28, 32, -756, 1850, -1256, 487, 590, -215, -740], [0, 0, 6, -172, 190, 0, 0, 0, 19, -46, 707, -3128, 2291, -750, -207, 552, 359], [0, 0, 0, 70, -388, 86, 0, 0, 0, 25, -610, 2723, -3080, 1095, -146, -169, 24], [0, 0, 0, 0, 183, -186, 69, 0, 0, 0, 310, -2260, 2557, -1358, 529, -184, 8], [0, 0, 0, 0, 0, 95, -158, 95, 0, 0, 0, 1102, -1996, 1089, -882, 567, -8], [0, 0, 0, 0, 0, 0, 86, -236, 29, -6, 165, -172, 1189, -902, 591, -996, 393], [0, 0, 0, 0, 0, 0, 0, 138, -68, 47, -378, 925, -628, 633, -330, 705, -780], [0, 0, 0, 0, 0, 0, 0, 0, 38, -92, 794, -1736, 1379, -446, 39, -444, 752], [0, 0, 0, 0, 0, 0, 0, 0, 0, 50, -1220, 3242, -2168, 791, 222, 153, -756], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, -4520, 3203, -1054, 161, 184, 375], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2204, -3992, 1399, -514, 199, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1911, -1662, 897, -552, 24], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 779, -1250, 935, -24], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 614, -1364, 409], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 690, -796], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -210, -12810, -69540, -16340, -11868, -26220, -1900, -3100, -341620, -4211844, -2977338, -478306, -211830, -264270, -12256] [0, 2, -1, 0, 0, 0, -1, 2, -2, 2, -1, 0, 0, 0, -1, 2, -1]
    8 [199, -428, 241, -32, 24, 0, 191, -396, 400, -420, 225, -16, 8, 16, 175, -380, 185] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_12_16_B2_40

theorem thin_A1_1_1_4_12_16_B2_15_30 :
    let T := mkCycTriple [4, 12, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 16]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 12, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 12, 16] [15, 30] [15, 30] [4, 12, 16]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 0, 0, 1, -3, 4, -4, 3, -1, 0, 0, 1, -3, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41, 48, 56, 64, 73]
    [[1, -2, 0, -2, 0, -2, 0, -2, -49, -172, 1484, -916, 5128, -2308, -3012, -372, 673], [0, 1, -2, 4, -2, 4, -2, 4, 62, 111, -3300, 4916, -12708, 7488, 5524, -2516, -1444], [0, 0, 1, -6, 4, -6, 4, -6, -12, 14, 2423, -8248, 19004, -11312, -2580, 5400, 647], [0, 0, 0, 3, -6, 8, -6, 8, -38, 136, -1526, 6023, -23064, 13956, -112, -2332, 120], [0, 0, 0, 0, 3, -10, 8, -10, 88, -286, 1712, -4070, 17735, -14768, 3180, -360, 8], [0, 0, 0, 0, 0, 5, -10, 12, -138, 436, -1898, 4380, -13470, 11625, -5872, 3428, -8], [0, 0, 0, 0, 0, 0, 5, -14, 188, -586, 2084, -4690, 13740, -9618, 3813, -6492, 809], [0, 0, 0, 0, 0, 0, 0, 7, -238, 736, -2270, 5000, -14010, 9672, -1974, 4371, -1580], [0, 0, 0, 0, 0, 0, 0, 0, 126, -972, 3198, -5768, 16844, -10880, 558, -2532, 1488], [0, 0, 0, 0, 0, 0, 0, 0, 0, 550, -4292, 8078, -20904, 13524, 608, 1178, -1492], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2166, -9596, 21758, -14336, 2460, 360, 759], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4526, -20268, 13122, -5152, 2708, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9070, -10516, 6810, -5400, 120], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4122, -8156, 6934, -120], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3858, -8652, 857], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4230, -1628], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 767]] [2, -6, -6, -30, -30, -70, -70, -126, -34650, -595650, -4901658, -20525410, -56079810, -7951338, -2719890, -3244410, -24544] [0, 2, -1, 0, 0, 0, -1, 2, -2, 2, -1, 0, 0, 0, -1, 2, -1]
    8 [407, -908, 545, -136, 120, -24, 399, -804, 816, -884, 497, -40, 8, 88, 287, -740, 361] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_12_16_B2_15_30

theorem thin_A1_1_1_4_8_16_B2_60 :
    let T := mkCycTriple [4, 8, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 16]) (cycProdZ [60])
      (mkCycTriple_p_map [4, 8, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 8, 16] [60] [60] [4, 8, 16]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40, 36, 33, 32, 34]
    [[1, -2, 1, -52, -83, -34, -29, -52, 8, -12, -170, -328, 465, -150, 433, -92, 449], [0, 1, -14, 133, 68, 29, 26, 49, -28, 32, 164, 322, -1112, 815, -942, 663, -964], [0, 0, 6, -172, 190, 0, 0, 0, 19, -46, 237, 0, 638, -1412, 1048, -1172, 1032], [0, 0, 0, 70, -388, 86, 0, 0, 0, 25, -550, 319, 0, 738, -1108, 1232, -1036], [0, 0, 0, 0, 183, -186, 69, 0, 0, 0, 310, -796, 401, -50, 703, -1292, 1040], [0, 0, 0, 0, 0, 95, -158, 95, 0, 0, 0, 474, -884, 551, -314, 841, -1044], [0, 0, 0, 0, 0, 0, 86, -236, 29, -6, -85, -164, 711, -1134, 793, -452, 984], [0, 0, 0, 0, 0, 0, 0, 138, -68, 47, 82, 161, -556, 961, -1302, 1023, -988], [0, 0, 0, 0, 0, 0, 0, 0, 38, -92, 474, 0, 319, -706, 943, -1532, 1056], [0, 0, 0, 0, 0, 0, 0, 0, 0, 50, -1100, 638, 0, 369, -554, 1081, -1060], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, -1592, 802, -100, 568, -692, 1000], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 948, -1768, 1102, -628, 752, -1004], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 957, -2118, 1153, -812, 1008], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1107, -1662, 1383, -1012], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 838, -1892, 1080], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 930, -1084], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 511]] [2, -6, -210, -12810, -69540, -16340, -11868, -26220, -1900, -3100, -440820, -907236, -706266, -927666, -389670, -475230, -32704] [0, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -1]
    8 [-135, 316, -360, 340, -312, 300, -296, 324, -344, 316, -288, 308, -328, 332, -328, 292, -129] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_8_16_B2_60

theorem thin_A1_1_1_4_8_16_B2_15_30 :
    let T := mkCycTriple [4, 8, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 16]) (cycProdZ [15, 30])
      (mkCycTriple_p_map [4, 8, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 8, 16] [15, 30] [15, 30] [4, 8, 16]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 3, -1] [1, 1, -1, -1, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -1, -1, 1, 1] [2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24, 28, 31, 32, 34]
    [[1, -2, -1, -52, 13, -58, 69, -36, -8, -44, 218, -568, 211, -278, -497, -92, 449], [0, 1, -10, 75, -156, 101, -170, 159, -28, 80, -548, 2074, -1000, 719, 886, -359, -964], [0, 0, 6, -108, 210, -168, 208, -296, 177, -138, 709, -3632, 2534, -1260, -872, 748, 904], [0, 0, 0, 70, -292, 186, -264, 352, -344, 331, -926, 4541, -4112, 2142, 812, -688, -908], [0, 0, 0, 0, 183, -194, 243, -408, 416, -520, 1338, -5476, 5011, -2946, -287, 628, 912], [0, 0, 0, 0, 0, 119, -226, 369, -488, 592, -1720, 7138, -5932, 3431, -222, -57, -916], [0, 0, 0, 0, 0, 0, 118, -316, 447, -642, 1715, -8284, 7387, -3738, 793, -452, 984], [0, 0, 0, 0, 0, 0, 0, 154, -388, 557, -1654, 7843, -8308, 4223, -1302, 1023, -988], [0, 0, 0, 0, 0, 0, 0, 0, 190, -476, 1398, -7376, 7805, -4530, 1873, -1532, 1056], [0, 0, 0, 0, 0, 0, 0, 0, 0, 234, -1172, 6182, -7280, 4177, -2382, 2103, -1060], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 556, -4936, 6010, -3724, 2488, -2612, 1128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2236, -4696, 2930, -2548, 2672, -1132], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2103, -2214, 2143, -2732, 1136], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 979, -1754, 2281, -1140], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 838, -1892, 1080], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 930, -1084], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 511]] [2, -6, -210, -12810, -87108, -28084, -18172, -29260, -44460, -65052, -310804, -4702308, -4117674, -820402, -389670, -475230, -32704] [0, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -1]
    8 [-135, 316, -360, 404, -424, 428, -424, 388, -360, 316, -288, 244, -216, 204, -200, 228, -113] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_8_16_B2_15_30

theorem thin_A1_1_1_3_4_6_16_B2_60 :
    let T := mkCycTriple [3, 4, 6, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 16]) (cycProdZ [60])
      (mkCycTriple_p_map [3, 4, 6, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 6, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [3, 4, 6, 16] [60] [60] [3, 4, 6, 16]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 8, -8, 7, -5, 4, -4, 5, -7, 8, -8, 7, -5, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25, 24, 24, 24, 25]
    [[1, -2, 0, -2, 0, -2, 0, -2, -49, -172, -716, -3988, 16584, -1292, 380, -68, 481], [0, 1, -2, 4, -2, 4, -2, 4, 62, 111, 588, 4124, -34852, 13568, -836, 308, -1252], [0, 0, 1, -6, 4, -6, 4, -6, -12, 14, -521, -3008, 29204, -25304, 1364, -528, 2121], [0, 0, 0, 3, -6, 8, -6, 8, -38, 136, 818, 2455, -23360, 21140, -1832, 772, -2896], [0, 0, 0, 0, 3, -10, 8, -10, 88, -286, -32, 34, 14743, -16600, 1420, -928, 3288], [0, 0, 0, 0, 0, 5, -10, 12, -138, 436, -754, 1276, -5558, 10267, -1000, 700, -3296], [0, 0, 0, 0, 0, 0, 5, -14, 188, -586, 1540, -2586, 6028, -4110, 651, -492, 2439], [0, 0, 0, 0, 0, 0, 0, 7, -238, 736, -2326, 3896, -6498, 4392, -330, 319, -1676], [0, 0, 0, 0, 0, 0, 0, 0, 126, -972, 2754, -7200, 15260, -5320, 526, -212, 1392], [0, 0, 0, 0, 0, 0, 0, 0, 0, 550, -3604, 8578, -24864, 11740, -760, 334, -1396], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2166, -11324, 30802, -18536, 1220, -480, 2073], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7598, -37484, 22874, -1688, 724, -2848], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19310, -26108, 1562, -880, 3240], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12878, -1364, 770, -3248], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 654, -636, 2583], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 286, -1820], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 767]] [2, -6, -6, -30, -30, -70, -70, -126, -34650, -595650, -8228634, -73358690, -124337090, -54744378, -93522, -16874, -73632] [0, 2, -3, 4, -4, 4, -3, 2, -2, 2, -3, 4, -4, 4, -3, 2, -1]
    6 [203, -560, 915, -1208, 1272, -1132, 813, -544, 480, -566, 843, -1166, 1272, -1168, 861, -508, 181] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_3_4_6_16_B2_60

theorem thin_A1_1_1_3_4_6_16_B2_40 :
    let T := mkCycTriple [3, 4, 6, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 16]) (cycProdZ [40])
      (mkCycTriple_p_map [3, 4, 6, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 6, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [3, 4, 6, 16] [40] [40] [3, 4, 6, 16]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 8, -8, 7, -5, 4, -4, 5, -7, 8, -8, 7, -5, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 23, 24, 25]
    [[1, -2, -1, -52, 13, -58, 69, -36, -8, -44, -250, -440, 755, -94, 249, -108, 289], [0, 1, -10, 75, -156, 101, -170, 159, -28, 80, 404, -90, -1800, 471, -566, 519, -676], [0, 0, 6, -108, 210, -168, 208, -296, 177, -138, -405, 552, 1485, -882, 897, -944, 1065], [0, 0, 0, 70, -292, 186, -264, 352, -344, 331, 358, -445, -1256, 777, -1242, 1383, -1456], [0, 0, 0, 0, 183, -194, 243, -408, 416, -520, 154, 524, 925, -638, 1023, -1728, 1560], [0, 0, 0, 0, 0, 119, -226, 369, -488, 592, -680, 1122, -492, 465, -790, 1401, -1568], [0, 0, 0, 0, 0, 0, 118, -316, 447, -642, 1053, -2700, 1419, -258, 543, -1060, 1191], [0, 0, 0, 0, 0, 0, 0, 154, -388, 557, -1378, 3709, -2260, 567, -282, 705, -812], [0, 0, 0, 0, 0, 0, 0, 0, 190, -476, 1238, -4904, 3203, -910, 585, -444, 720], [0, 0, 0, 0, 0, 0, 0, 0, 0, 234, -1084, 4374, -4248, 1287, -902, 855, -724], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 556, -3912, 3933, -1698, 1233, -1280, 1113], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2108, -3704, 1593, -1578, 1719, -1504], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1911, -1454, 1359, -2064, 1608], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 731, -1126, 1737, -1616], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 550, -1396, 1239], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 658, -860], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 383]] [2, -6, -210, -12810, -87108, -28084, -18172, -29260, -44460, -65052, -293012, -4028388, -2793882, -402050, -180950, -252014, -36768] [0, 2, -3, 4, -4, 4, -3, 2, -2, 2, -3, 4, -4, 4, -3, 2, -1]
    6 [101, -254, 405, -548, 576, -544, 411, -274, 240, -260, 381, -506, 528, -496, 363, -226, 91] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_3_4_6_16_B2_40

theorem thin_A1_1_1_4_7_14_B2_60 :
    let T := mkCycTriple [4, 7, 14] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 7, 14]) (cycProdZ [60])
      (mkCycTriple_p_map [4, 7, 14] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 7, 14] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 7, 14] [60] [60] [4, 7, 14]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -5, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17, 16, 17, 20, 25]
    [[1, -2, 0, -2, 0, -2, -25, -44, 32, -52, -324, -3396, 19149, -642, 2923, -1808, 449], [0, 1, -2, 4, -2, 4, 22, 41, -116, 136, 404, 2908, -42192, 5499, -6114, 8121, -1348], [0, 0, 1, -6, 4, -6, 16, -22, 95, -220, 40, -244, 28686, -10236, 7322, -13120, 2585], [0, 0, 0, 3, -6, 8, -54, 60, -58, 173, -484, 2464, -13136, 6850, -8316, 15006, -3488], [0, 0, 0, 0, 3, -10, 92, -98, 100, -110, 413, -5816, 21839, -3526, 6857, -16000, 3720], [0, 0, 0, 0, 0, 5, -130, 136, -142, 152, -242, 4895, -31840, 5609, -5606, 13411, -3728], [0, 0, 0, 0, 0, 0, 70, -196, 200, -220, 302, -4040, 30705, -7866, 7031, -12160, 3400], [0, 0, 0, 0, 0, 0, 0, 114, -284, 304, -484, 4906, -29984, 7639, -8474, 14941, -3408], [0, 0, 0, 0, 0, 0, 0, 0, 158, -388, 928, -4684, 24391, -7238, 7241, -16384, 3752], [0, 0, 0, 0, 0, 0, 0, 0, 0, 210, -1372, 6904, -17776, 5777, -5990, 13795, -3760], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 786, -11388, 32862, -4668, 6746, -12544, 3432], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7326, -50544, 8370, -7740, 14430, -3440], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26805, -11778, 7619, -15424, 3672], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6003, -7266, 14625, -3680], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3544, -12464, 3127], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5352, -2236], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 895]] [2, -6, -6, -30, -30, -70, -11970, -27018, -49770, -82530, -959706, -65457810, -429094440, -21274632, -2370936, -4790040, -100240] [0, 2, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -3, 2, -1]
    7 [230, -689, 1146, -1426, 1460, -1375, 1304, -1401, 1484, -1392, 1300, -1376, 1452, -1409, 1122, -662, 218] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_7_14_B2_60

theorem thin_A1_1_1_4_7_14_B2_48 :
    let T := mkCycTriple [4, 7, 14] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 7, 14]) (cycProdZ [48])
      (mkCycTriple_p_map [4, 7, 14] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 7, 14] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 7, 14] [48] [48] [4, 7, 14]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -5, 3, -1] [1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1] [2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16, 16, 17, 20, 24]
    [[1, -2, -1, -52, 83, -34, -37, -328, -751, -258, 313, -152, 17, -6, 289, -124, 337], [0, 1, -10, 75, -264, 107, 14, 389, 908, 211, -802, 655, -40, 31, -654, 599, -788], [0, 0, 6, -108, 285, -190, 117, -504, -738, -128, 702, -1220, 65, -58, 1033, -1088, 1241], [0, 0, 0, 70, -344, 197, -270, 1323, 516, 162, -592, 1082, -92, 87, -1426, 1591, -1696], [0, 0, 0, 0, 183, -194, 315, -2088, 1274, 0, 358, -820, 70, -112, 1544, -1984, 1816], [0, 0, 0, 0, 0, 95, -338, 2149, -3012, 358, 0, 434, -44, 82, -1600, 2040, -1824], [0, 0, 0, 0, 0, 0, 172, -2264, 3182, -912, 482, -76, 31, -54, 1271, -2096, 1832], [0, 0, 0, 0, 0, 0, 0, 1188, -3404, 946, -1088, 710, -20, 41, -990, 1705, -1840], [0, 0, 0, 0, 0, 0, 0, 0, 1895, -1042, 1167, -1468, 58, -32, 984, -1424, 1736], [0, 0, 0, 0, 0, 0, 0, 0, 0, 637, -1298, 1585, -100, 78, -1040, 1480, -1744], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 716, -1640, 95, -122, 1481, -1536, 1752], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 868, -88, 113, -1874, 2039, -1760], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, -102, 1607, -2432, 1880], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, -1326, 2041, -1888], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 646, -1636, 1447], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770, -1004], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447]] [2, -6, -210, -12810, -69540, -16340, -51084, -2251260, -4828460, -456092, -466116, -664020, -1530, -1938, -248710, -344190, -50064] [0, 2, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -3, 2, -1]
    7 [118, -297, 474, -642, 676, -640, 604, -575, 560, -601, 628, -641, 640, -583, 422, -263, 106] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_7_14_B2_48

theorem thin_A1_1_1_4_7_14_B2_40 :
    let T := mkCycTriple [4, 7, 14] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 7, 14]) (cycProdZ [40])
      (mkCycTriple_p_map [4, 7, 14] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 7, 14] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 7, 14] [40] [40] [4, 7, 14]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 8, -8, 8, -8, 8, -8, 8, -8, 8, -8, 7, -5, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 24]
    [[1, -2, -1, -52, 13, -58, 19, -136, 419, -130, 121, -152, -17, -6, 289, -124, 337], [0, 1, -10, 75, -156, 101, -146, 257, -944, 757, -370, 463, 28, -7, -654, 599, -788], [0, 0, 6, -108, 210, -168, 230, -452, 1217, -1438, 1019, -864, -24, 16, 648, -1088, 1241], [0, 0, 0, 70, -292, 186, -360, 570, -1560, 1815, -1710, 1741, 16, -8, -704, 1144, -1696], [0, 0, 0, 0, 183, -194, 385, -700, 1615, -2210, 2057, -2584, 26, 0, 760, -1200, 1704], [0, 0, 0, 0, 0, 119, -394, 691, -1704, 2265, -2418, 3007, -68, 46, -816, 1256, -1712], [0, 0, 0, 0, 0, 0, 236, -632, 1469, -2302, 2407, -3368, 97, -90, 1257, -1312, 1720], [0, 0, 0, 0, 0, 0, 0, 372, -1232, 1963, -2382, 3281, -124, 119, -1650, 1815, -1728], [0, 0, 0, 0, 0, 0, 0, 0, 635, -1570, 1957, -3104, 136, -144, 1768, -2208, 1848], [0, 0, 0, 0, 0, 0, 0, 0, 0, 765, -1490, 2451, -144, 152, -1824, 2264, -1856], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 716, -1832, 118, -160, 1880, -2320, 1864], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 868, -92, 130, -1936, 2376, -1872], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45, -102, 1607, -2432, 1880], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, -1326, 2041, -1888], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 646, -1636, 1447], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770, -1004], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 447]] [2, -6, -210, -12810, -87108, -28084, -109740, -236220, -388620, -547740, -466116, -664020, -1530, -1938, -248710, -344190, -50064] [0, 2, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -3, 2, -1]
    7 [118, -297, 474, -642, 676, -689, 688, -680, 672, -615, 572, -543, 528, -520, 394, -256, 106] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_7_14_B2_40

theorem thin_A1_1_1_4_5_8_10_B2_60 :
    let T := mkCycTriple [4, 5, 8, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 8, 10]) (cycProdZ [60])
      (mkCycTriple_p_map [4, 5, 8, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 5, 8, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 5, 8, 10] [60] [60] [4, 5, 8, 10]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 9, -11, 13, -15, 16, -16, 15, -13, 11, -9, 7, -5, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16, 20, 23, 24, 24]
    [[1, -2, 0, -2, -9, -92, -172, -436, 465, -270, 421, -168, 401, -126, 409, -172, 481], [0, 1, -2, 4, -2, 111, -132, 524, -1244, 1059, -1030, 799, -920, 695, -918, 839, -1124], [0, 0, 1, -6, 28, -98, 335, -480, 1141, -1946, 1701, -1492, 1473, -1298, 1441, -1520, 1769], [0, 0, 0, 3, -54, 176, -350, 475, -960, 1735, -2434, 2247, -2060, 1935, -1978, 2215, -2416], [0, 0, 0, 0, 30, -300, 690, -480, 950, -1500, 2206, -3064, 2681, -2606, 2529, -2924, 3065], [0, 0, 0, 0, 0, 182, -1268, 666, -960, 1490, -1980, 2794, -3336, 3311, -3094, 3647, -3716], [0, 0, 0, 0, 0, 0, 822, -1004, 1239, -1554, 2051, -2568, 3175, -4050, 3673, -4384, 4369], [0, 0, 0, 0, 0, 0, 0, 710, -1636, 1941, -2186, 2681, -3064, 3889, -4266, 5135, -5024], [0, 0, 0, 0, 0, 0, 0, 0, 955, -2230, 2259, -2732, 2919, -3694, 3911, -5728, 5200], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1225, -2270, 2721, -2740, 3465, -3542, 5201, -5216], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1196, -2648, 2527, -3202, 3159, -4660, 4591], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1364, -2280, 2905, -2762, 4105, -3964], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1149, -2574, 2351, -3536, 3335], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1275, -1926, 2953, -2704], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934, -2356, 2071], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1106, -1436], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 639]] [2, -6, -6, -30, -2730, -74802, -1459050, -678050, -935900, -1465100, -1223508, -1567236, -976650, -1190850, -516502, -706734, -102240] [0, 2, -3, 4, -5, 6, -7, 8, -8, 8, -7, 6, -5, 4, -3, 2, -1]
    5 [163, -407, 647, -883, 1115, -1343, 1567, -1782, 1820, -1768, 1553, -1332, 1105, -872, 633, -393, 157] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_5_8_10_B2_60

theorem thin_A1_1_1_4_5_8_10_B2_48 :
    let T := mkCycTriple [4, 5, 8, 10] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 8, 10]) (cycProdZ [48])
      (mkCycTriple_p_map [4, 5, 8, 10] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 5, 8, 10] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [4, 5, 8, 10] [48] [48] [4, 5, 8, 10]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 9, -11, 13, -15, 16, -16, 15, -13, 11, -9, 7, -5, 3, -1] [1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1] [2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17]
    [[1, -2, -1, -52, 13, -58, 19, -136, 47, -790, 1486, -106, 241, -164, -144, -172, 481], [0, 1, -10, 75, -156, 101, -146, 257, -312, 1563, -3210, 778, -574, 651, 116, 200, -1124], [0, 0, 6, -108, 210, -168, 230, -452, 526, -2832, 4263, -1494, 1230, -1230, 321, -400, 1609], [0, 0, 0, 70, -292, 186, -360, 570, -860, 3790, -5488, 1951, -1906, 2214, -858, 1095, -2256], [0, 0, 0, 0, 183, -194, 385, -700, 1045, -4950, 5976, -2430, 2289, -3136, 1962, -1804, 2905], [0, 0, 0, 0, 0, 119, -394, 691, -1252, 5505, -6570, 2628, -2682, 3683, -3008, 3166, -3556], [0, 0, 0, 0, 0, 0, 236, -632, 1212, -5968, 6361, -2826, 2772, -4158, 3673, -4384, 4369], [0, 0, 0, 0, 0, 0, 0, 372, -1096, 5532, -6192, 2721, -2862, 4248, -4266, 5135, -5024], [0, 0, 0, 0, 0, 0, 0, 0, 635, -4710, 5154, -2594, 2639, -4256, 4464, -5728, 5200], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2695, -4090, 2142, -2406, 3869, -4576, 5840, -5216], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2091, -1646, 1850, -3390, 4279, -5780, 4751], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 803, -1274, 2506, -3882, 5225, -4124], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 606, -1684, 2918, -4656, 3495], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770, -2012, 3434, -2864], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 934, -2356, 2071], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1106, -1436], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 639]] [2, -6, -210, -12810, -87108, -28084, -109740, -236220, -684530, -11270490, -3358146, -486618, -233310, -359590, -516502, -706734, -102240] [0, 2, -3, 4, -5, 6, -7, 8, -8, 8, -7, 6, -5, 4, -3, 2, -1]
    5 [163, -412, 667, -1003, 1335, -1658, 1967, -2182, 2220, -2163, 1933, -1612, 1285, -957, 633, -393, 157] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_5_8_10_B2_48

theorem thin_A1_1_1_3_4_5_6_10_B2_60 :
    let T := mkCycTriple [3, 4, 5, 6, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 5, 6, 10]) (cycProdZ [60])
      (mkCycTriple_p_map [3, 4, 5, 6, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 5, 6, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 16)
    [3, 4, 5, 6, 10] [60] [60] [3, 4, 5, 6, 10]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 6, -10, 14, -18, 21, -23, 24, -24, 23, -21, 18, -14, 10, -6, 3, -1] [1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1] [2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16]
    [[1, -2, -1, -52, 13, -58, 19, -136, 47, -790, 277, -452, 2005, -322, 1207, -968, 481], [0, 1, -10, 75, -156, 101, -146, 257, -312, 1563, -1710, 921, -4232, 2879, -2674, 3869, -1444], [0, 0, 6, -108, 210, -168, 230, -452, 526, -2832, 2994, -1700, 5731, -5566, 5121, -7272, 3130], [0, 0, 0, 70, -292, 186, -360, 570, -860, 3790, -5008, 2354, -7400, 7433, -7598, 12139, -5060], [0, 0, 0, 0, 183, -194, 385, -700, 1045, -4950, 6447, -3176, 8289, -9378, 9143, -16552, 7234], [0, 0, 0, 0, 0, 119, -394, 691, -1252, 5505, -8190, 3731, -9296, 10451, -10706, 19549, -9172], [0, 0, 0, 0, 0, 0, 236, -632, 1212, -5968, 8932, -4312, 9471, -11550, 11325, -22080, 10393], [0, 0, 0, 0, 0, 0, 0, 372, -1096, 5532, -9552, 4484, -9712, 11725, -11950, 23183, -11376], [0, 0, 0, 0, 0, 0, 0, 0, 635, -4710, 8745, -4540, 9069, -11874, 11619, -23808, 11640], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2695, -7390, 4045, -8440, 11047, -11282, 22993, -11664], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4182, -3292, 6875, -10142, 9977, -21688, 10967], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1846, -5272, 8209, -8654, 18931, -10028], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2681, -6146, 6351, -15672, 8366], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3003, -4018, 10949, -6460], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1900, -6680, 4310], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2868, -2396], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 959]] [2, -6, -210, -12810, -87108, -28084, -109740, -236220, -684530, -11270490, -27019902, -4949126, -4600596, -5705700, -1362300, -2750412, -230160] [0, 2, -4, 6, -8, 10, -11, 12, -12, 12, -11, 10, -8, 6, -4, 2, -1]
    5 [243, -727, 1450, -2290, 3122, -3826, 4279, -4598, 4660, -4587, 4261, -3804, 3098, -2265, 1430, -713, 237] 4 false
    (Or.inl ⟨rfl, le_rfl⟩)
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_3_4_5_6_10_B2_60

theorem thin_A1_1_1_4_12_B2_24 :
    let T := mkCycTriple [4, 12] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [24])
      (mkCycTriple_p_map [4, 12] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 8)
    [4, 12] [24] [24] [4, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 3, -1, 0, 0, 1, -3, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 9, 16, 24, 32, 39, 44, 48]
    [[1, -2, 1, -52, -83, -34, -29, -52, 89], [0, 1, -14, 133, 68, 29, 26, 49, -188], [0, 0, 6, -172, 190, 0, 0, 0, 95], [0, 0, 0, 70, -388, 86, 0, 0, 0], [0, 0, 0, 0, 183, -186, 69, 0, 0], [0, 0, 0, 0, 0, 95, -158, 95, 0], [0, 0, 0, 0, 0, 0, 86, -236, 97], [0, 0, 0, 0, 0, 0, 0, 138, -196], [0, 0, 0, 0, 0, 0, 0, 0, 95]] [2, -6, -210, -12810, -69540, -16340, -11868, -26220, -1520] [0, 2, -1, 0, 0, 0, -1, 2, -1]
    16 [-95, 196, -97, 0, 0, 0, -95, 188, -89] 12 true
    (Or.inr (Or.inr ⟨rfl, le_rfl, rfl⟩))
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_4_12_B2_24

theorem thin_A1_1_1_4_12_B2_20 :
    let T := mkCycTriple [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [20])
      (mkCycTriple_p_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  UniversalADECases.ade_thin_A1_1_1_4_12_B2_20

theorem thin_A1_1_1_6_8_B2_20 :
    let T := mkCycTriple [6, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [6, 8]) (cycProdZ [20])
      (mkCycTriple_p_map [6, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [6, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 8)
    [6, 8] [20] [20] [3, 8]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -4, 7, -7, 5, -5, 7, -7, 4, -1] [1, 1, -1, -1, 1, 1, -1, -1, 1, 1] [2, 5, 12, 19, 23, 24, 25, 29, 37]
    [[1, -5, -1, -103, 12, 62, 145, -355, 241], [0, 2, -50, 240, -161, -119, -271, 995, -821], [0, 0, 21, -257, 336, -266, 167, -1037, 1164], [0, 0, 0, 110, -343, 791, -437, 529, -883], [0, 0, 0, 0, 142, -874, 937, -619, 552], [0, 0, 0, 0, 0, 364, -1063, 1259, -845], [0, 0, 0, 0, 0, 0, 453, -1301, 1188], [0, 0, 0, 0, 0, 0, 0, 506, -907], [0, 0, 0, 0, 0, 0, 0, 0, 287]] [2, -42, -4620, -15620, -25844, -164892, -229218, -145222, -13776] [0, 3, -4, 3, -2, 3, -4, 3, -1]
    48 [-287, 907, -1188, 845, -552, 883, -1164, 821, -241] 30 false
    (Or.inr (Or.inl ⟨rfl, le_rfl⟩))
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_6_8_B2_20

theorem thin_A1_1_1_4_8_B2_24 :
    let T := mkCycTriple [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [24])
      (mkCycTriple_p_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  UniversalADECases.ade_thin_A1_1_1_4_8_B2_24

theorem thin_A1_1_1_4_8_B2_20 :
    let T := mkCycTriple [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [20])
      (mkCycTriple_p_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  UniversalADECases.ade_thin_A1_1_1_4_8_B2_20

theorem thin_A1_1_1_3_4_6_B2_24 :
    let T := mkCycTriple [3, 4, 6] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6]) (cycProdZ [24])
      (mkCycTriple_p_map [3, 4, 6] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 6] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cusp_dual_case_of_check (m := 8)
    [3, 4, 6] [24] [24] [3, 4, 6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -7, 8, -8, 7, -5, 3, -1] [1, 1, 0, 0, -1, -1, 0, 0, 1, 1] [2, 4, 7, 8, 8, 8, 9, 12, 16]
    [[1, -2, -1, -52, 13, -58, 69, -36, 73], [0, 1, -10, 75, -156, 101, -170, 159, -172], [0, 0, 6, -108, 210, -168, 208, -296, 273], [0, 0, 0, 70, -292, 186, -264, 352, -376], [0, 0, 0, 0, 183, -194, 243, -408, 384], [0, 0, 0, 0, 0, 119, -226, 369, -392], [0, 0, 0, 0, 0, 0, 118, -316, 303], [0, 0, 0, 0, 0, 0, 0, 154, -212], [0, 0, 0, 0, 0, 0, 0, 0, 95]] [2, -6, -210, -12810, -87108, -28084, -18172, -29260, -4560] [0, 2, -3, 4, -4, 4, -3, 2, -1]
    48 [-95, 212, -303, 392, -384, 376, -273, 172, -73] 30 false
    (Or.inr (Or.inl ⟨rfl, le_rfl⟩))
    (by decide +kernel)
    CompatibleCuspData.lattice_cusp_index_A1_1_1_3_4_6_B2_24

/-- **Proposition 5.2**: all 30 doubled-`E_8` degree-17 cusp-quotient classes are Lorentzian, Zariski-dense, and thin. -/
theorem doubled_E8_cusp :

    (let T := mkCycTriple [4, 36] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 36]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 36] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 36]) (cycProdZ [48]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 36] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 36]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 28] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 28]) (cycProdZ [48]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 28] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 28]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 28] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 28]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 24]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 24]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 24]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8, 24] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 24]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4, 6, 24] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 24]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4, 6, 24] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 24]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 20]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8, 20] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 20]) (cycProdZ [48]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8, 20] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 20]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 9, 18] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 9, 18]) (cycProdZ [48]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 9, 18] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 9, 18]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 9, 18] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 9, 18]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 16]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12, 16]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 16]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8, 16] [15, 30] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 16]) (cycProdZ [15, 30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4, 6, 16] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 16]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4, 6, 16] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 16]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 7, 14] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 7, 14]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 7, 14] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 7, 14]) (cycProdZ [48]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 7, 14] [40] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 7, 14]) (cycProdZ [40]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 5, 8, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 8, 10]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 5, 8, 10] [48] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 8, 10]) (cycProdZ [48]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4, 5, 6, 10] [60] 17 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 5, 6, 10]) (cycProdZ [60]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) :=
  ⟨thin_A1_1_1_4_36_B2_60, thin_A1_1_1_4_36_B2_48, thin_A1_1_1_4_36_B2_40, thin_A1_1_1_4_28_B2_48, thin_A1_1_1_4_28_B2_40, thin_A1_1_1_4_28_B2_15_30, thin_A1_1_1_4_12_24_B2_40, thin_A1_1_1_4_12_24_B2_15_30, thin_A1_1_1_4_8_24_B2_60, thin_A1_1_1_4_8_24_B2_15_30, thin_A1_1_1_3_4_6_24_B2_60, thin_A1_1_1_3_4_6_24_B2_40, thin_A1_1_1_4_12_20_B2_15_30, thin_A1_1_1_4_8_20_B2_48, thin_A1_1_1_4_8_20_B2_15_30, thin_A1_1_1_4_9_18_B2_48, thin_A1_1_1_4_9_18_B2_40, thin_A1_1_1_4_9_18_B2_15_30, thin_A1_1_1_4_12_16_B2_40, thin_A1_1_1_4_12_16_B2_15_30, thin_A1_1_1_4_8_16_B2_60, thin_A1_1_1_4_8_16_B2_15_30, thin_A1_1_1_3_4_6_16_B2_60, thin_A1_1_1_3_4_6_16_B2_40, thin_A1_1_1_4_7_14_B2_60, thin_A1_1_1_4_7_14_B2_48, thin_A1_1_1_4_7_14_B2_40, thin_A1_1_1_4_5_8_10_B2_60, thin_A1_1_1_4_5_8_10_B2_48, thin_A1_1_1_3_4_5_6_10_B2_60⟩

/-- **Corollary 5.6(ii)**: all 6 degree-9 cusp-quotient classes are Lorentzian, Zariski-dense, and thin. -/

theorem deg9_cusp_quotients_thin :

    (let T := mkCycTriple [4, 12] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [6, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [6, 8]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4, 6] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) :=
  ⟨thin_A1_1_1_4_12_B2_24, thin_A1_1_1_4_12_B2_20, thin_A1_1_1_6_8_B2_20, thin_A1_1_1_4_8_B2_24, thin_A1_1_1_4_8_B2_20, thin_A1_1_1_3_4_6_B2_24⟩


/-! ### 3. Corollary 5.6(i): 23 additional norm-2 graph classes + `A1.1.1.7_B2.2.2.6.10` + `A1.1.1.5_B2.3.12` -/

theorem thin_A1_1_1_10_B2_6_12 :
    let T := mkCycTriple [10] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [10]) (cycProdZ [6, 12])
      (mkCycTriple_p_map [10] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [10] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [10] [6, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, 0, -1, -1, 1, 1, 0, -1] [1, 4, 7, 8, 8, 7, 4, 1] [2, 4, 8, 13, 19, 23, 24]
    [[1, -2, 0, -1, -4, -444, -387], [0, 1, -2, 2, -1, 736, 213], [0, 0, 1, -4, 14, -371, 400], [0, 0, 0, 2, -34, 384, -53], [0, 0, 0, 0, 18, -774, -240], [0, 0, 0, 0, 0, 462, -387], [0, 0, 0, 0, 0, 0, 453]] [2, -6, -6, -18, -1386, -69762, -18120] [[1, 0, 0, 0, 0, 0, 0], [3, -2, -1, 0, 2, 1, -2], [0, 1, 0, 0, 0, 0, 0]]
    40 [-453, 387, 240, 53, -400, -213, 387]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_10_B2_6_12

theorem thin_A1_1_1_8_B2_18 :
    let T := mkCycTriple [8] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [8]) (cycProdZ [18])
      (mkCycTriple_p_map [8] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [8] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [8] [18]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, 1, -1, 0, 1, -1] [1, 3, 3, 1, 1, 3, 3, 1] [2, 4, 7, 7, 5, 5, 7]
    [[1, -2, -1, -64, 17, 7, -43], [0, 1, -10, 95, -87, 3, 80], [0, 0, 6, -106, 114, -66, -64], [0, 0, 0, 70, -117, 93, -11], [0, 0, 0, 0, 67, -103, 80], [0, 0, 0, 0, 0, 60, -96], [0, 0, 0, 0, 0, 0, 53]] [2, -6, -210, -4690, -4020, -3180, -848] [[1, 0, 0, 0, 0, 0, 0], [1, -1, 2, -1, 0, 1, -1], [0, 1, 0, 0, 0, 0, 0]]
    16 [-53, 96, -80, 11, 64, -80, 43]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_8_B2_18

theorem thin_A1_1_1_8_B2_6_12 :
    let T := mkCycTriple [8] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [8]) (cycProdZ [6, 12])
      (mkCycTriple_p_map [8] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [8] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [8] [6, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, 0, -1, -1, 1, 1, 0, -1] [1, 3, 3, 1, 1, 3, 3, 1] [2, 3, 4, 5, 7, 8, 8]
    [[1, -3, -1, -1, 4, -46, -43], [0, 2, -6, 0, -7, 73, 21], [0, 0, 5, -7, 0, -30, 48], [0, 0, 0, 6, -17, 23, -5], [0, 0, 0, 0, 14, -86, -32], [0, 0, 0, 0, 0, 60, -43], [0, 0, 0, 0, 0, 0, 53]] [2, -10, -60, -84, -420, -3180, -848] [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]]
    16 [-53, 43, 32, 5, -48, -21, 43]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_8_B2_6_12

theorem thin_A1_1_1_5_B2_9 :
    let T := mkCycTriple [5] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [5]) (cycProdZ [9])
      (mkCycTriple_p_map [5] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [5] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [5] [9]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, -1, 1, 0, 1, -1] [1, 2, 1, 0, 0, 1, 2, 1] [2, 3, 4, 5, 7, 9, 11]
    [[1, -3, -1, -1, 4, -6, -3], [0, 2, -6, 0, -7, 13, 0], [0, 0, 5, -7, 0, -10, 8], [0, 0, 0, 6, -17, 3, -5], [0, 0, 0, 0, 14, -26, 0], [0, 0, 0, 0, 0, 20, -16], [0, 0, 0, 0, 0, 0, 13]] [2, -10, -60, -84, -420, -780, -312] [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]]
    24 [-13, 16, 0, 5, -8, 0, 3]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_5_B2_9

theorem thin_A1_1_1_3_4_B2_18 :
    let T := mkCycTriple [3, 4] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4]) (cycProdZ [18])
      (mkCycTriple_p_map [3, 4] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [3, 4] [18]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, 1, -1, 0, 1, -1] [1, 2, 2, 3, 3, 2, 2, 1] [2, 3, 5, 7, 8, 8, 7]
    [[1, -3, 1, -7, -11, -1, -11], [0, 2, -9, 15, 10, -10, 16], [0, 0, 5, -23, 10, 10, -16], [0, 0, 0, 12, -30, 10, 5], [0, 0, 0, 0, 19, -31, 16], [0, 0, 0, 0, 0, 20, -32], [0, 0, 0, 0, 0, 0, 21]] [2, -10, -60, -228, -380, -420, -336] [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]]
    16 [-21, 32, -16, -5, 16, -16, 11]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_3_4_B2_18

theorem thin_A1_18_B2_7 :
    let T := mkCycTriple [18] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [7])
      (mkCycTriple_p_map [18] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [18] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [18] [7]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 2, -2, 2, -2, 2, -1] [1, 1, 0, 1, 1, 0, 1, 1] [2, 3, 4, 5, 7, 8, 9]
    [[1, -3, -1, -1, 4, -46, 17], [0, 2, -6, 0, -7, 73, -65], [0, 0, 5, -7, 0, -30, 71], [0, 0, 0, 6, -17, 23, -35], [0, 0, 0, 0, 14, -86, 41], [0, 0, 0, 0, 0, 60, -89], [0, 0, 0, 0, 0, 0, 53]] [2, -10, -60, -84, -420, -3180, -2226] [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]]
    42 [-53, 89, -41, 35, -71, 65, -17]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_18_B2_7

theorem thin_A1_18_B2_3_5 :
    let T := mkCycTriple [18] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [3, 5])
      (mkCycTriple_p_map [18] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [18] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [18] [3, 5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -6, 6, -5, 3, -1] [1, 1, 0, 1, 1, 0, 1, 1] [2, 4, 7, 8, 8, 7, 5]
    [[1, -2, -1, -52, 13, -415, 71], [0, 1, -10, 75, -156, 696, -204], [0, 0, 6, -108, 210, -882, 279], [0, 0, 0, 70, -292, 900, -315], [0, 0, 0, 0, 183, -789, 291], [0, 0, 0, 0, 0, 476, -226], [0, 0, 0, 0, 0, 0, 99]] [2, -6, -210, -12810, -87108, -141372, -2970] [[1, 0, 0, 0, 0, 0, 0], [1, -1, 2, -2, 2, -2, 1], [0, 1, 0, 0, 0, 0, 0]]
    15 [113, -282, 372, -405, 363, -268, 102]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_18_B2_3_5

theorem thin_A1_14_B2_3_12 :
    let T := mkCycTriple [14] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [14]) (cycProdZ [3, 12])
      (mkCycTriple_p_map [14] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [14] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [14] [3, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -1, -1, 2, -1] [1, 2, 2, 2, 2, 2, 2, 1] [2, 4, 9, 15, 20, 23, 24]
    [[1, -2, 1, -64, -17, 7, -17], [0, 1, -14, 161, -19, -31, 45], [0, 0, 6, -174, 115, -5, -56], [0, 0, 0, 70, -151, 101, -3], [0, 0, 0, 0, 67, -137, 98], [0, 0, 0, 0, 0, 60, -123], [0, 0, 0, 0, 0, 0, 53]] [2, -6, -210, -4690, -4020, -3180, -2226] [[1, 0, 0, 0, 0, 0, 0], [0, 1, 1, -2, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0]]
    14 [41, -111, 112, -29, -42, 43, -15]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_14_B2_3_12

theorem thin_A1_14_B2_3_5 :
    let T := mkCycTriple [14] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [14]) (cycProdZ [3, 5])
      (mkCycTriple_p_map [14] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [14] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 6) (Or.inl rfl)
    [14] [3, 5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -3, 5, -6, 6, -5, 3, -1] [1, 2, 2, 2, 2, 2, 2, 1] [2, 5, 12, 19, 23, 23, 20]
    [[1, -5, -1, -103, 12, -222, 97], [0, 2, -50, 240, -161, 567, -418], [0, 0, 21, -257, 336, -938, 753], [0, 0, 0, 110, -343, 1113, -1005], [0, 0, 0, 0, 142, -898, 1047], [0, 0, 0, 0, 0, 364, -782], [0, 0, 0, 0, 0, 0, 293]] [2, -42, -4620, -15620, -25844, -106652, -61530] [[1, 0, 0, 0, 0, 0, 0], [1, -1, 2, -2, 2, -2, 1], [0, 2, -3, 4, -3, 1, 0], [0, 1, 0, 0, 0, 0, 0]]
    14 [67, -232, 397, -467, 397, -232, 67]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_14_B2_3_5

theorem thin_A1_1_1_18_B2_30 :
    let T := mkCycTriple [18] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [30])
      (mkCycTriple_p_map [18] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [18] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [18] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 3, 3, 2, 3, 3, 2, 3, 3, 1] [2, 5, 12, 20, 28, 35, 39, 40, 40]
    [[1, -5, -1, -37, 19, -880, 373, -100, -457], [0, 2, -50, 86, -158, 2307, -1620, 723, 1345], [0, 0, 21, -103, 301, -3150, 2933, -2270, -1704], [0, 0, 0, 44, -332, 3293, -3510, 3783, 1055], [0, 0, 0, 0, 135, -2620, 3307, -4360, 97], [0, 0, 0, 0, 0, 1015, -2280, 3957, -1225], [0, 0, 0, 0, 0, 0, 758, -2630, 1824], [0, 0, 0, 0, 0, 0, 0, 858, -1415], [0, 0, 0, 0, 0, 0, 0, 0, 479]] [2, -42, -4620, -5940, -54810, -769370, -325182, -410982, -11496] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [3, -7, 10, -7, 1, 5, -9, 8, -3], [-1, 5, -7, 8, -7, 4, -1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    24 [-479, 1415, -1824, 1225, -97, -1055, 1704, -1345, 457]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_18_B2_30

theorem thin_A1_1_1_18_B2_24 :
    let T := mkCycTriple [18] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [24])
      (mkCycTriple_p_map [18] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [18] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [18] [24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 3, 3, 2, 3, 3, 2, 3, 3, 1] [2, 4, 7, 9, 13, 19, 24, 29, 35]
    [[1, -2, -1, -8, 29, -205, 59, -579, -457], [0, 1, -10, 11, -77, 521, -355, 1603, 864], [0, 0, 6, -22, 66, -610, 695, -2671, -744], [0, 0, 0, 14, -103, 599, -793, 3783, 576], [0, 0, 0, 0, 55, -595, 761, -3881, 97], [0, 0, 0, 0, 0, 260, -685, 3077, -744], [0, 0, 0, 0, 0, 0, 279, -2229, 864], [0, 0, 0, 0, 0, 0, 0, 858, -936], [0, 0, 0, 0, 0, 0, 0, 0, 479]] [2, -6, -210, -770, -8580, -72540, -79794, -410982, -11496] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [4, -7, 8, -8, 4, 1, -3, 5, -3], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    24 [-479, 936, -864, 744, -97, -576, 744, -864, 457]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_18_B2_24

theorem thin_A1_1_1_18_B2_20 :
    let T := mkCycTriple [18] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [20])
      (mkCycTriple_p_map [18] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [18] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [18] [20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 3, 3, 2, 3, 3, 2, 3, 3, 1] [2, 4, 8, 13, 19, 24, 29, 35, 40]
    [[1, -2, 0, -1, -4, -48, 261, -2821, -817], [0, 1, -2, 2, -1, 76, -741, 8321, 1512], [0, 0, 1, -4, 14, -41, 673, -10413, -383], [0, 0, 0, 2, -34, 54, -410, 8330, -744], [0, 0, 0, 0, 18, -114, 627, -8067, 119], [0, 0, 0, 0, 0, 66, -879, 10299, 480], [0, 0, 0, 0, 0, 0, 399, -8939, 649], [0, 0, 0, 0, 0, 0, 0, 3220, -1680], [0, 0, 0, 0, 0, 0, 0, 0, 863]] [2, -6, -6, -18, -1386, -8778, -183540, -2778860, -20712] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [4, -7, 4, 1, 1, -4, 0, 5, -3], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    24 [-863, 1680, -649, -480, -119, 744, 383, -1512, 817]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_18_B2_20

theorem thin_A1_1_1_4_12_B2_30 :
    let T := mkCycTriple [4, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [30])
      (mkCycTriple_p_map [4, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 12] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 3, 3, 1, 0, 0, 1, 3, 3, 1] [2, 5, 12, 19, 23, 23, 20, 17, 17]
    [[1, -5, -1, -103, 12, -222, 97, 83, -113], [0, 2, -50, 240, -161, 567, -418, -152, 337], [0, 0, 21, -257, 336, -938, 753, -3, -432], [0, 0, 0, 110, -343, 1113, -1005, 255, 271], [0, 0, 0, 0, 142, -898, 1047, -507, 17], [0, 0, 0, 0, 0, 364, -782, 632, -305], [0, 0, 0, 0, 0, 0, 293, -533, 464], [0, 0, 0, 0, 0, 0, 0, 210, -367], [0, 0, 0, 0, 0, 0, 0, 0, 127]] [2, -42, -4620, -15620, -25844, -106652, -61530, -26670, -2032] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, -1, 2, -2, 2, -2, 1, 0, 0], [0, 2, -3, 4, -3, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-127, 367, -464, 305, -17, -271, 432, -337, 113]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_12_B2_30

theorem thin_A1_1_1_4_12_B2_15 :
    let T := mkCycTriple [4, 12] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [15])
      (mkCycTriple_p_map [4, 12] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 12] [15]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, 0, -1, -1, 0, 0, 1, 1, 0, -1] [1, 3, 3, 1, 0, 0, 1, 3, 3, 1] [2, 3, 4, 5, 7, 9, 12, 15, 17]
    [[1, -3, -1, -1, 4, -6, 11, -171, -113], [0, 2, -6, 0, -7, 13, -26, 296, 79], [0, 0, 5, -7, 0, -10, 27, -197, 80], [0, 0, 0, 6, -17, 3, -25, 255, 17], [0, 0, 0, 0, 14, -26, 13, -253, 17], [0, 0, 0, 0, 0, 20, -54, 184, -47], [0, 0, 0, 0, 0, 0, 39, -339, -48], [0, 0, 0, 0, 0, 0, 0, 210, -113], [0, 0, 0, 0, 0, 0, 0, 0, 127]] [2, -10, -60, -84, -420, -780, -2730, -26670, -2032] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-127, 113, 48, 47, -17, -17, -80, -79, 113]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_12_B2_15

theorem thin_A1_1_1_4_10_B2_24 :
    let T := mkCycTriple [4, 10] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 10]) (cycProdZ [24])
      (mkCycTriple_p_map [4, 10] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 10] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 10] [24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 4, 8, 12, 15, 15, 12, 8, 4, 1] [2, 5, 13, 25, 41, 60, 80, 100, 119]
    [[1, -5, 1, -37, -19, -880, -373, -100, -401], [0, 2, -55, 99, -63, 2093, 245, -223, 720], [0, 0, 21, -117, 261, -2175, 691, 145, -640], [0, 0, 0, 44, -343, 2373, -825, 891, 560], [0, 0, 0, 0, 135, -2455, 1003, -1025, 81], [0, 0, 0, 0, 0, 1015, -1510, 1103, -640], [0, 0, 0, 0, 0, 0, 758, -1660, 720], [0, 0, 0, 0, 0, 0, 0, 858, -880], [0, 0, 0, 0, 0, 0, 0, 0, 479]] [2, -42, -4620, -5940, -54810, -769370, -325182, -410982, -38320] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 1, -3, 3, -2, 2, -1, 0], [2, -3, 4, -4, 2, 1, -2, 2, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    80 [-479, 880, -720, 640, -81, -560, 640, -720, 401]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_10_B2_24

theorem thin_A1_1_1_4_10_B2_15 :
    let T := mkCycTriple [4, 10] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 10]) (cycProdZ [15])
      (mkCycTriple_p_map [4, 10] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 10] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 10] [15]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, 0, -1, -1, 0, 0, 1, 1, 0, -1] [1, 4, 8, 12, 15, 15, 12, 8, 4, 1] [2, 4, 9, 17, 28, 41, 56, 72, 88]
    [[1, -2, 1, -8, -29, -205, -59, -579, -401], [0, 1, -14, 21, 39, 299, -119, 713, 239], [0, 0, 6, -34, 39, 39, 312, -312, 320], [0, 0, 0, 14, -117, 39, 33, 891, 81], [0, 0, 0, 0, 55, -445, -26, -546, 81], [0, 0, 0, 0, 0, 260, -431, 167, -159], [0, 0, 0, 0, 0, 0, 279, -1203, -240], [0, 0, 0, 0, 0, 0, 0, 858, -401], [0, 0, 0, 0, 0, 0, 0, 0, 479]] [2, -6, -210, -770, -8580, -72540, -79794, -410982, -38320] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [2, -1, -1, 0, 1, 0, 0, 1, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    80 [-479, 401, 240, 159, -81, -81, -320, -239, 401]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_10_B2_15

theorem thin_A1_1_1_6_8_B2_15 :
    let T := mkCycTriple [6, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [6, 8]) (cycProdZ [15])
      (mkCycTriple_p_map [6, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [6, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [6, 8] [15]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, 0, -1, -1, 0, 0, 1, 1, 0, -1] [1, 4, 7, 7, 5, 5, 7, 7, 4, 1] [2, 4, 8, 12, 17, 25, 35, 44, 52]
    [[1, -2, 0, -2, 9, -32, -776, -2768, -433], [0, 1, -2, 4, -38, 125, 1560, 3720, 95], [0, 0, 1, -6, 52, -286, -783, 312, 672], [0, 0, 0, 3, -66, 356, -462, -987, -47], [0, 0, 0, 0, 30, -410, 1560, 738, -47], [0, 0, 0, 0, 0, 182, -2274, 312, 97], [0, 0, 0, 0, 0, 0, 1070, -4330, -480], [0, 0, 0, 0, 0, 0, 0, 2982, -433], [0, 0, 0, 0, 0, 0, 0, 0, 575]] [2, -6, -6, -30, -2730, -97370, -1595370, -1714650, -27600] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [2, -2, 1, 0, -1, 1, 1, -1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    48 [-575, 433, 480, -97, 47, 47, -672, -95, 433]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_6_8_B2_15

theorem thin_A1_1_1_4_8_B2_30 :
    let T := mkCycTriple [4, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [30])
      (mkCycTriple_p_map [4, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 8] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 3, 4, 4, 4, 4, 4, 4, 3, 1] [2, 5, 13, 24, 36, 47, 55, 59, 59]
    [[1, -5, 1, -103, -12, -222, -97, 83, -97], [0, 2, -55, 275, -101, 543, 67, -263, 289], [0, 0, 21, -293, 325, -767, 173, 233, -384], [0, 0, 0, 110, -367, 991, -413, 7, 255], [0, 0, 0, 0, 142, -922, 653, -247, 1], [0, 0, 0, 0, 0, 364, -683, 487, -257], [0, 0, 0, 0, 0, 0, 293, -517, 416], [0, 0, 0, 0, 0, 0, 0, 210, -351], [0, 0, 0, 0, 0, 0, 0, 0, 127]] [2, -42, -4620, -15620, -25844, -106652, -61530, -26670, -4064] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, 3, -4, 3, -1, 0, 0], [2, -4, 5, -2, -1, 3, -4, 3, -1], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    32 [-127, 351, -416, 257, -1, -255, 384, -289, 97]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_8_B2_30

theorem thin_A1_1_1_4_8_B2_15 :
    let T := mkCycTriple [4, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [15])
      (mkCycTriple_p_map [4, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 8] [15]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, 0, -1, -1, 0, 0, 1, 1, 0, -1] [1, 3, 4, 4, 4, 4, 4, 4, 3, 1] [2, 3, 5, 8, 12, 17, 23, 29, 35]
    [[1, -3, 1, -1, -4, -6, -11, -171, -97], [0, 2, -9, 3, 5, 5, 7, 217, 31], [0, 0, 5, -11, 5, 5, 7, 7, 128], [0, 0, 0, 6, -25, 5, 7, 7, 1], [0, 0, 0, 0, 14, -34, 7, 7, 1], [0, 0, 0, 0, 0, 20, -63, 7, 1], [0, 0, 0, 0, 0, 0, 39, -291, -96], [0, 0, 0, 0, 0, 0, 0, 210, -97], [0, 0, 0, 0, 0, 0, 0, 0, 127]] [2, -10, -60, -84, -420, -780, -2730, -26670, -4064] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    32 [-127, 97, 96, -1, -1, -1, -128, -31, 97]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_8_B2_15

theorem thin_A1_1_1_3_8_B2_30 :
    let T := mkCycTriple [3, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 8]) (cycProdZ [30])
      (mkCycTriple_p_map [3, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [3, 8] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 2, 1, 1, 3, 3, 1, 1, 2, 1] [2, 4, 8, 12, 17, 23, 27, 28, 28]
    [[1, -2, 0, -2, 9, -152, -264, 104, -17], [0, 1, -2, 4, -38, 389, 368, -368, 65], [0, 0, 1, -6, 52, -494, -23, 368, -128], [0, 0, 0, 3, -66, 508, -190, -75, 111], [0, 0, 0, 0, 30, -446, 368, -138, -15], [0, 0, 0, 0, 0, 182, -598, 368, -65], [0, 0, 0, 0, 0, 0, 334, -494, 128], [0, 0, 0, 0, 0, 0, 0, 230, -143], [0, 0, 0, 0, 0, 0, 0, 0, 63]] [2, -6, -6, -30, -2730, -30394, -38410, -14490, -1008] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, 2, -2, 2, -1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-63, 143, -128, 65, 15, -111, 128, -65, 17]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_3_8_B2_30

theorem thin_A1_1_1_3_8_B2_20 :
    let T := mkCycTriple [3, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 8]) (cycProdZ [20])
      (mkCycTriple_p_map [3, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [3, 8] [20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 2, 1, 1, 3, 3, 1, 1, 2, 1] [2, 3, 5, 8, 12, 16, 20, 24, 27]
    [[1, -3, 1, -1, -4, -46, -17, 11, -17], [0, 2, -9, 3, 5, 65, -14, -28, 32], [0, 0, 5, -11, 5, 5, 56, -14, -15], [0, 0, 0, 6, -25, 5, 3, 45, -16], [0, 0, 0, 0, 14, -94, -14, 14, 15], [0, 0, 0, 0, 0, 60, -70, -14, 16], [0, 0, 0, 0, 0, 0, 53, -59, 1], [0, 0, 0, 0, 0, 0, 0, 42, -48], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -10, -60, -84, -420, -3180, -2226, -1302, -496] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-31, 48, -1, -16, -15, 16, 15, -32, 17]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_3_8_B2_20

theorem thin_A1_1_1_4_5_B2_30 :
    let T := mkCycTriple [4, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5]) (cycProdZ [30])
      (mkCycTriple_p_map [4, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 5] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 2, 2, 2, 1, 1, 2, 2, 2, 1] [2, 4, 9, 15, 20, 23, 24, 24, 24]
    [[1, -2, 1, -64, -17, 7, -17, 11, -17], [0, 1, -14, 161, -19, -31, 45, -39, 49], [0, 0, 6, -174, 115, -5, -56, 56, -64], [0, 0, 0, 70, -151, 101, -3, -45, 47], [0, 0, 0, 0, 67, -137, 98, -14, -15], [0, 0, 0, 0, 0, 60, -123, 87, -33], [0, 0, 0, 0, 0, 0, 53, -101, 80], [0, 0, 0, 0, 0, 0, 0, 42, -79], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -6, -210, -4690, -4020, -3180, -2226, -1302, -496] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, -2, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-31, 79, -80, 33, 15, -47, 64, -49, 17]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_5_B2_30

theorem thin_A1_1_1_4_5_B2_24 :
    let T := mkCycTriple [4, 5] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5]) (cycProdZ [24])
      (mkCycTriple_p_map [4, 5] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 5] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [4, 5] [24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 2, 2, 2, 1, 1, 2, 2, 2, 1] [2, 3, 5, 7, 9, 12, 16, 20, 23]
    [[1, -3, 1, -7, 1, 4, -13, -20, -17], [0, 2, -9, 15, -13, -7, 31, 17, 16], [0, 0, 5, -23, 25, -5, -25, 31, 0], [0, 0, 0, 12, -37, 17, -3, -45, 16], [0, 0, 0, 0, 19, -29, 31, 17, -15], [0, 0, 0, 0, 0, 15, -46, 31, 0], [0, 0, 0, 0, 0, 0, 22, -76, 16], [0, 0, 0, 0, 0, 0, 0, 42, -48], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -10, -60, -228, -570, -330, -462, -1302, -496] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-31, 48, -16, 0, 15, -16, 0, -16, 17]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_4_5_B2_24

theorem thin_A1_1_1_7_B2_2_2_6_10 :
    let T := mkCycTriple [7] [6, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [6, 10])
      (mkCycTriple_p_map [7] [6, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7] [6, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_orb_case_of_check (m := 8) (Or.inr rfl)
    [7] [6, 10]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, -1, 1, -1, 1, 0, 1, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 3, 4, 5, 7, 9, 12, 16, 20]
    [[1, -3, -1, -1, 4, -6, 11, -27, -4], [0, 2, -6, 0, -7, 13, -26, 67, 3], [0, 0, 5, -7, 0, -10, 27, -79, 5], [0, 0, 0, 6, -17, 3, -25, 90, -5], [0, 0, 0, 0, 14, -26, 13, -86, 6], [0, 0, 0, 0, 0, 20, -54, 53, -6], [0, 0, 0, 0, 0, 0, 39, -153, 3], [0, 0, 0, 0, 0, 0, 0, 105, -15], [0, 0, 0, 0, 0, 0, 0, 0, 11]] [2, -10, -60, -84, -420, -780, -2730, -18480, -176] [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]]
    16 [-11, 15, -3, 6, -6, 5, -5, -3, 4]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_7_B2_2_2_6_10

theorem thin_A1_1_1_5_B2_3_12 :
    let T := mkCycTriple [5] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [5]) (cycProdZ [3, 12])
      (mkCycTriple_p_map [5] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [5] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  cartan_overlattice_dual_of_check (m := 6) (Or.inl rfl)
    [5] [3, 12] [6, 12] [10]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    [1, -2, 1, 0, 0, -1, 2, -1] [1, 2, 1, -1, -1, 1, 2, 1] [2, 4, 8, 11, 13, 17, 25]
    [[1, -2, 0, -5, 36, 28, -31], [0, 1, -2, 10, -127, 24, 85], [0, 0, 1, -12, 170, -255, -60], [0, 0, 0, 6, -162, 384, -60], [0, 0, 0, 0, 66, -402, 156], [0, 0, 0, 0, 0, 170, -173], [0, 0, 0, 0, 0, 0, 71]] [2, -6, -6, -66, -5610, -36210, -5112]
    3 (by decide)
    [[3, 0, 0, 0, 0, 0, 2], [0, 3, 0, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 0, 3, 1], [0, 0, 0, 0, 0, 0, -1]] [[2, 4, 8, 11, 13, 17, 0], [4, 2, 4, 8, 11, 13, 2], [8, 4, 2, 4, 8, 11, 6], [11, 8, 4, 2, 4, 8, 9], [13, 11, 8, 4, 2, 4, 11], [17, 13, 11, 8, 4, 2, 15], [0, 2, 6, 9, 11, 15, -2]] [[1, -2, 0, -5, 36, 28, -37], [0, 1, -2, 10, -127, 24, -52], [0, 0, 1, -12, 170, -255, 20], [0, 0, 0, 6, -162, 384, 20], [0, 0, 0, 0, 66, -402, -52], [0, 0, 0, 0, 0, 170, 34], [0, 0, 0, 0, 0, 0, 71]] [2, -6, -6, -66, -5610, -36210, -568]
    [[0, 0, 0, 0, 0, 2, -1], [1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, -3, 1]] [[4, 1, 0, 0, 0, 0, 3], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 1, 1], [-1, 0, 0, 0, 0, 0, -1], [-3, 0, 0, 0, 0, 0, -2]] [[-1, -4, -8, -11, -13, -17, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]]
    [1, 0, 0, 0, 0, 0, 0] [0, 1, 0, 0, 0, 0, 0] [[1, 0, 0, 0, 0, 0, 0], [0, -1, 2, -2, 1, 0, 1], [0, 1, 0, 0, 0, 0, 0]]
    24 [-77, -36, -12, 60, -84, 50, 111]
    (by decide +kernel)
    RemainingCuspData.lattice_nonreflective_A1_1_1_5_B2_3_12

/-- **Corollary 5.6(i)**: all 23 additional norm-2 graph classes + `A1.1.1.7_B2.2.2.6.10` + `A1.1.1.5_B2.3.12` are Lorentzian, Zariski-dense, and thin. -/

theorem cartan_path_25_thin :

    (let T := mkCycTriple [10] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [10]) (cycProdZ [6, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [8] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [8]) (cycProdZ [18]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [8] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [8]) (cycProdZ [6, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [5] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [5]) (cycProdZ [9]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 4] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4]) (cycProdZ [18]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [18] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [7]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [18] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [3, 5]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [14] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [14]) (cycProdZ [3, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [14] [3, 5] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [14]) (cycProdZ [3, 5]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [18] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [18] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [18] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [18]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 12] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 10] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 10]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 10] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 10]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [6, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [6, 8]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 8] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 8] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 8]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 8]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [4, 5] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [7] [6, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [6, 10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [5] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [5]) (cycProdZ [3, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) :=
  ⟨thin_A1_1_1_10_B2_6_12, thin_A1_1_1_8_B2_18, thin_A1_1_1_8_B2_6_12, thin_A1_1_1_5_B2_9, thin_A1_1_1_3_4_B2_18, thin_A1_18_B2_7, thin_A1_18_B2_3_5, thin_A1_14_B2_3_12, thin_A1_14_B2_3_5, thin_A1_1_1_18_B2_30, thin_A1_1_1_18_B2_24, thin_A1_1_1_18_B2_20, thin_A1_1_1_4_12_B2_30, thin_A1_1_1_4_12_B2_15, thin_A1_1_1_4_10_B2_24, thin_A1_1_1_4_10_B2_15, thin_A1_1_1_6_8_B2_15, thin_A1_1_1_4_8_B2_30, thin_A1_1_1_4_8_B2_15, thin_A1_1_1_3_8_B2_30, thin_A1_1_1_3_8_B2_20, thin_A1_1_1_4_5_B2_30, thin_A1_1_1_4_5_B2_24, thin_A1_1_1_7_B2_2_2_6_10, thin_A1_1_1_5_B2_3_12⟩


/-! ### 4. Table 6: 12 Exact Unimodular Reflective Orbit-Lattice Isometries (unconditional) -/

theorem table6_iso_A1_1_1_3_B2_12 :
    let T := mkCycTriple [3] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 5,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 5 [2, 3, 5, 8, 11]) i j : ℝ)) ∧
    matOfLL 5 [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]] * matOfLL 5 [[-2, -1, -1, -1, -2], [1, 0, -1, -1, -2], [3, 1, 0, 0, 1], [-1, -1, -1, 0, 0], [-2, -1, -2, -2, -4]] = 1 ∧
    (matOfLL 5 [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]]).transpose * (-(orbGramMat (vecOfL 5 [2, 3, 5, 8, 11]))) * matOfLL 5 [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]] =
      matOfLL 5 [[-8, 0, 0, 0, 0], [0, 2, -1, -1, -1], [0, -1, 2, 0, 0], [0, -1, 0, 2, 0], [0, -1, 0, 0, 2]] :=
  table6_case_of_check (m := 4)
    [3] [12]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, -1, 1, 1, -1] [1, 2, 1, 1, 2, 1] [2, 3, 5, 8, 11]
    [[-8, 0, 0, 0, 0], [0, 2, -1, -1, -1], [0, -1, 2, 0, 0], [0, -1, 0, 2, 0], [0, -1, 0, 0, 2]] [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]] [[-2, -1, -1, -1, -2], [1, 0, -1, -1, -2], [3, 1, 0, 0, 1], [-1, -1, -1, 0, 0], [-2, -1, -2, -2, -4]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_3_B2_8 :
    let T := mkCycTriple [3] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 5,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 5 [2, 3, 4, 5, 6]) i j : ℝ)) ∧
    matOfLL 5 [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]] * matOfLL 5 [[2, 1, 1, 1, 1], [-6, -3, -2, -1, -2], [-1, -1, 0, 1, 1], [0, 0, 1, 1, 0], [0, 0, 0, 1, 0]] = 1 ∧
    (matOfLL 5 [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]]).transpose * (-(orbGramMat (vecOfL 5 [2, 3, 4, 5, 6]))) * matOfLL 5 [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]] =
      matOfLL 5 [[-16, 0, 0, 0, 0], [0, 2, -1, -1, -1], [0, -1, 2, 0, 0], [0, -1, 0, 2, 0], [0, -1, 0, 0, 2]] :=
  table6_case_of_check (m := 4)
    [3] [8]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, 0, 0, 1, -1] [1, 2, 1, 1, 2, 1] [2, 3, 4, 5, 6]
    [[-16, 0, 0, 0, 0], [0, 2, -1, -1, -1], [0, -1, 2, 0, 0], [0, -1, 0, 2, 0], [0, -1, 0, 0, 2]] [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]] [[2, 1, 1, 1, 1], [-6, -3, -2, -1, -2], [-1, -1, 0, 1, 1], [0, 0, 1, 1, 0], [0, 0, 0, 1, 0]]
    (by decide +kernel)

theorem table6_iso_A1_18_B2_3_12 :
    let T := mkCycTriple [18] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 7,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 7 [2, 3, 5, 7, 8, 8, 8]) i j : ℝ)) ∧
    matOfLL 7 [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]] * matOfLL 7 [[-105, -76, -52, -32, -26, -30, -41], [9, 7, 5, 3, 2, 2, 3], [-4, -3, -2, -1, -1, -1, -2], [-24, -18, -13, -8, -6, -6, -8], [-4, -3, -2, -1, -1, -1, -1], [-24, -18, -12, -7, -5, -6, -9], [-12, -9, -6, -4, -3, -3, -4]] = 1 ∧
    (matOfLL 7 [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]]).transpose * (-(orbGramMat (vecOfL 7 [2, 3, 5, 7, 8, 8, 8]))) * matOfLL 7 [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]] =
      matOfLL 7 [[0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 2, -1, 0, 0], [0, 0, 0, -1, 2, 0, 0], [0, 0, 0, 0, 0, 2, -1], [0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 6)
    [18] [3, 12]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -2, 1, 1, -1, -1, 2, -1] [1, 1, 0, 1, 1, 0, 1, 1] [2, 3, 5, 7, 8, 8, 8]
    [[0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 2, -1, 0, 0], [0, 0, 0, -1, 2, 0, 0], [0, 0, 0, 0, 0, 2, -1], [0, 0, 0, 0, 0, -1, 2]] [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]] [[-105, -76, -52, -32, -26, -30, -41], [9, 7, 5, 3, 2, 2, 3], [-4, -3, -2, -1, -1, -1, -2], [-24, -18, -13, -8, -6, -6, -8], [-4, -3, -2, -1, -1, -1, -1], [-24, -18, -12, -7, -5, -6, -9], [-12, -9, -6, -4, -3, -3, -4]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_3_12_B2_30 :
    let T := mkCycTriple [3, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 4, 7, 8, 9, 11, 11, 9, 9]) i j : ℝ)) ∧
    matOfLL 9 [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]] * matOfLL 9 [[9, 17, 15, 9, 14, 21, 17, 14, 22], [-6, -9, -7, -3, -5, -9, -8, -7, -11], [1, 2, 2, 1, 2, 4, 4, 3, 4], [3, 5, 4, 2, 4, 7, 6, 5, 8], [1, 1, 0, 0, 1, 1, 0, 0, 1], [3, 4, 2, 1, 3, 4, 3, 4, 7], [-6, -11, -10, -5, -7, -12, -10, -7, -11], [-4, -7, -6, -3, -5, -9, -8, -6, -8], [-2, -3, -2, -1, -3, -5, -4, -3, -4]] = 1 ∧
    (matOfLL 9 [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 7, 8, 9, 11, 11, 9, 9]))) * matOfLL 9 [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [3, 12] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 2, 0, -1, 2, 2, -1, 0, 2, 1] [2, 4, 7, 8, 9, 11, 11, 9, 9]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]] [[9, 17, 15, 9, 14, 21, 17, 14, 22], [-6, -9, -7, -3, -5, -9, -8, -7, -11], [1, 2, 2, 1, 2, 4, 4, 3, 4], [3, 5, 4, 2, 4, 7, 6, 5, 8], [1, 1, 0, 0, 1, 1, 0, 0, 1], [3, 4, 2, 1, 3, 4, 3, 4, 7], [-6, -11, -10, -5, -7, -12, -10, -7, -11], [-4, -7, -6, -3, -5, -9, -8, -6, -8], [-2, -3, -2, -1, -3, -5, -4, -3, -4]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_3_12_B2_20 :
    let T := mkCycTriple [3, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 3, 4, 5, 7, 8, 9, 11, 12]) i j : ℝ)) ∧
    matOfLL 9 [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]] * matOfLL 9 [[6, 6, 7, 4, 4, 5, 4, 7, 9], [-7, -7, -6, -3, -3, -3, -3, -6, -7], [-2, -2, -2, -1, -1, -1, -1, -2, -3], [-6, -6, -6, -3, -3, -3, -2, -4, -5], [-2, -2, -2, -1, -1, -1, -1, -1, -1], [2, 2, 2, 1, 1, 2, 2, 4, 5], [-1, -1, -1, -1, 0, 1, 1, 2, 2], [-3, -2, -2, -1, 0, 0, 0, 0, -1], [-4, -4, -4, -2, -2, -2, -2, -4, -5]] = 1 ∧
    (matOfLL 9 [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 4, 5, 7, 8, 9, 11, 12]))) * matOfLL 9 [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [3, 12] [20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 2, 0, -1, 2, 2, -1, 0, 2, 1] [2, 3, 4, 5, 7, 8, 9, 11, 12]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]] [[6, 6, 7, 4, 4, 5, 4, 7, 9], [-7, -7, -6, -3, -3, -3, -3, -6, -7], [-2, -2, -2, -1, -1, -1, -1, -2, -3], [-6, -6, -6, -3, -3, -3, -2, -4, -5], [-2, -2, -2, -1, -1, -1, -1, -1, -1], [2, 2, 2, 1, 1, 2, 2, 4, 5], [-1, -1, -1, -1, 0, 1, 1, 2, 2], [-3, -2, -2, -1, 0, 0, 0, 0, -1], [-4, -4, -4, -2, -2, -2, -2, -4, -5]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_9_B2_24 :
    let T := mkCycTriple [9] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 4, 7, 7, 5, 5, 8, 11, 11]) i j : ℝ)) ∧
    matOfLL 9 [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]] * matOfLL 9 [[26, 8, 17, 42, 50, 36, 29, 47, 72], [-8, -3, -6, -14, -17, -13, -11, -17, -25], [-3, -1, -2, -5, -6, -4, -3, -5, -8], [3, 1, 2, 5, 6, 4, 3, 6, 9], [9, 3, 5, 13, 17, 13, 10, 16, 25], [9, 3, 7, 16, 19, 14, 12, 20, 30], [-6, -2, -4, -10, -12, -9, -7, -10, -15], [0, 0, 0, 0, 0, 0, 0, 1, 2], [6, 2, 4, 10, 12, 9, 8, 13, 19]] = 1 ∧
    (matOfLL 9 [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 7, 7, 5, 5, 8, 11, 11]))) * matOfLL 9 [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [9] [24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 3, 3, 0, -3, -3, 0, 3, 3, 1] [2, 4, 7, 7, 5, 5, 8, 11, 11]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]] [[26, 8, 17, 42, 50, 36, 29, 47, 72], [-8, -3, -6, -14, -17, -13, -11, -17, -25], [-3, -1, -2, -5, -6, -4, -3, -5, -8], [3, 1, 2, 5, 6, 4, 3, 6, 9], [9, 3, 5, 13, 17, 13, 10, 16, 25], [9, 3, 7, 16, 19, 14, 12, 20, 30], [-6, -2, -4, -10, -12, -9, -7, -10, -15], [0, 0, 0, 0, 0, 0, 0, 1, 2], [6, 2, 4, 10, 12, 9, 8, 13, 19]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_9_B2_20 :
    let T := mkCycTriple [9] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 4, 8, 11, 11, 8, 5, 5, 8]) i j : ℝ)) ∧
    matOfLL 9 [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]] * matOfLL 9 [[29, 79, 163, 213, 184, 106, 47, 55, 133], [-3, -9, -19, -25, -22, -13, -6, -7, -16], [1, 3, 6, 8, 7, 4, 2, 2, 5], [-6, -17, -36, -47, -41, -24, -10, -12, -29], [-2, -6, -12, -15, -13, -7, -2, -3, -8], [-1, -3, -6, -8, -7, -4, -1, -1, -3], [3, 8, 18, 25, 23, 14, 7, 7, 16], [9, 26, 54, 71, 62, 36, 17, 20, 46], [2, 6, 12, 16, 14, 8, 4, 5, 11]] = 1 ∧
    (matOfLL 9 [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 8, 11, 11, 8, 5, 5, 8]))) * matOfLL 9 [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [9] [20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 3, 3, 0, -3, -3, 0, 3, 3, 1] [2, 4, 8, 11, 11, 8, 5, 5, 8]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]] [[29, 79, 163, 213, 184, 106, 47, 55, 133], [-3, -9, -19, -25, -22, -13, -6, -7, -16], [1, 3, 6, 8, 7, 4, 2, 2, 5], [-6, -17, -36, -47, -41, -24, -10, -12, -29], [-2, -6, -12, -15, -13, -7, -2, -3, -8], [-1, -3, -6, -8, -7, -4, -1, -1, -3], [3, 8, 18, 25, 23, 14, 7, 7, 16], [9, 26, 54, 71, 62, 36, 17, 20, 46], [2, 6, 12, 16, 14, 8, 4, 5, 11]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_9_B2_15 :
    let T := mkCycTriple [9] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 3, 4, 4, 4, 5, 7, 8, 8]) i j : ℝ)) ∧
    matOfLL 9 [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]] * matOfLL 9 [[-9, -4, -4, -6, -7, -6, -5, -9, -13], [5, 3, 2, 2, 3, 3, 2, 3, 5], [2, 1, 1, 1, 1, 1, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 1, 1], [-2, -1, -1, -1, -1, 0, 0, 0, 0], [-8, -4, -3, -4, -5, -4, -3, -5, -8], [-4, -2, -2, -2, -2, -2, -2, -3, -4], [-2, -1, -1, -1, 0, 0, 0, 0, 0], [-4, -2, -2, -2, -2, -2, -1, -2, -3]] = 1 ∧
    (matOfLL 9 [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 4, 4, 4, 5, 7, 8, 8]))) * matOfLL 9 [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [9] [15]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, 0, -1, -1, 0, 0, 1, 1, 0, -1] [1, 3, 3, 0, -3, -3, 0, 3, 3, 1] [2, 3, 4, 4, 4, 5, 7, 8, 8]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]] [[-9, -4, -4, -6, -7, -6, -5, -9, -13], [5, 3, 2, 2, 3, 3, 2, 3, 5], [2, 1, 1, 1, 1, 1, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 1, 1], [-2, -1, -1, -1, -1, 0, 0, 0, 0], [-8, -4, -3, -4, -5, -4, -3, -5, -8], [-4, -2, -2, -2, -2, -2, -2, -3, -4], [-2, -1, -1, -1, 0, 0, 0, 0, 0], [-4, -2, -2, -2, -2, -2, -1, -2, -3]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_7_B2_30 :
    let T := mkCycTriple [7] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 4, 8, 11, 12, 11, 8, 5, 5]) i j : ℝ)) ∧
    matOfLL 9 [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]] * matOfLL 9 [[226, 309, 296, 181, 84, 77, 114, 180, 281], [-10, -13, -12, -7, -3, -3, -5, -8, -12], [6, 8, 7, 4, 2, 2, 3, 5, 8], [12, 16, 15, 9, 4, 4, 6, 9, 14], [-12, -16, -15, -9, -4, -3, -5, -9, -14], [-6, -8, -7, -4, -2, -2, -3, -5, -7], [-9, -12, -11, -6, -3, -4, -6, -8, -11], [36, 48, 45, 27, 12, 11, 17, 28, 44], [42, 56, 53, 32, 14, 13, 21, 34, 52]] = 1 ∧
    (matOfLL 9 [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 8, 11, 12, 11, 8, 5, 5]))) * matOfLL 9 [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [7] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 4, 8, 11, 12, 11, 8, 5, 5]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]] [[226, 309, 296, 181, 84, 77, 114, 180, 281], [-10, -13, -12, -7, -3, -3, -5, -8, -12], [6, 8, 7, 4, 2, 2, 3, 5, 8], [12, 16, 15, 9, 4, 4, 6, 9, 14], [-12, -16, -15, -9, -4, -3, -5, -9, -14], [-6, -8, -7, -4, -2, -2, -3, -5, -7], [-9, -12, -11, -6, -3, -4, -6, -8, -11], [36, 48, 45, 27, 12, 11, 17, 28, 44], [42, 56, 53, 32, 14, 13, 21, 34, 52]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_7_B2_24 :
    let T := mkCycTriple [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 3, 4, 4, 5, 7, 8, 9, 11]) i j : ℝ)) ∧
    matOfLL 9 [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] * matOfLL 9 [[-9, -4, -4, -6, -5, -5, -9, -11, -12], [5, 3, 2, 2, 2, 2, 3, 4, 5], [2, 1, 1, 1, 1, 1, 2, 3, 4], [0, 0, 0, 0, 0, 0, 0, 1, 2], [-2, -1, -1, -1, -1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 1, 2, 3, 4], [-6, -3, -2, -3, -3, -2, -3, -4, -4], [-2, -1, -1, -1, -1, -1, -1, -1, -1], [-4, -2, -2, -2, -1, -1, -2, -2, -2]] = 1 ∧
    (matOfLL 9 [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 4, 4, 5, 7, 8, 9, 11]))) * matOfLL 9 [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [7] [24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 3, 4, 4, 5, 7, 8, 9, 11]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] [[-9, -4, -4, -6, -5, -5, -9, -11, -12], [5, 3, 2, 2, 2, 2, 3, 4, 5], [2, 1, 1, 1, 1, 1, 2, 3, 4], [0, 0, 0, 0, 0, 0, 0, 1, 2], [-2, -1, -1, -1, -1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 1, 2, 3, 4], [-6, -3, -2, -3, -3, -2, -3, -4, -4], [-2, -1, -1, -1, -1, -1, -1, -1, -1], [-4, -2, -2, -2, -1, -1, -2, -2, -2]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_7_B2_20 :
    let T := mkCycTriple [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 3, 5, 7, 8, 8, 8, 9, 11]) i j : ℝ)) ∧
    matOfLL 9 [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] * matOfLL 9 [[-105, -76, -52, -32, -26, -30, -41, -49, -58], [9, 7, 5, 3, 2, 2, 3, 4, 5], [-4, -3, -2, -1, -1, -1, -2, -2, -2], [0, 0, 0, 0, 0, 0, 0, 1, 2], [-4, -3, -2, -1, -1, -1, -1, 0, 1], [-16, -12, -8, -5, -4, -4, -5, -5, -5], [-28, -21, -14, -8, -6, -7, -10, -12, -13], [-4, -3, -2, -1, -1, -1, -1, -1, 0], [-24, -18, -13, -8, -6, -6, -8, -10, -12]] = 1 ∧
    (matOfLL 9 [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 5, 7, 8, 8, 8, 9, 11]))) * matOfLL 9 [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [7] [20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 3, 5, 7, 8, 8, 8, 9, 11]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] [[-105, -76, -52, -32, -26, -30, -41, -49, -58], [9, 7, 5, 3, 2, 2, 3, 4, 5], [-4, -3, -2, -1, -1, -1, -2, -2, -2], [0, 0, 0, 0, 0, 0, 0, 1, 2], [-4, -3, -2, -1, -1, -1, -1, 0, 1], [-16, -12, -8, -5, -4, -4, -5, -5, -5], [-28, -21, -14, -8, -6, -7, -10, -12, -13], [-4, -3, -2, -1, -1, -1, -1, -1, 0], [-24, -18, -13, -8, -6, -6, -8, -10, -12]]
    (by decide +kernel)

theorem table6_iso_A1_1_1_3_5_B2_30 :
    let T := mkCycTriple [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (∀ i j : Fin 9,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat (vecOfL 9 [2, 3, 5, 7, 9, 11, 12, 12, 12]) i j : ℝ)) ∧
    matOfLL 9 [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]] * matOfLL 9 [[-385, -316, -254, -198, -142, -86, -64, -70, -99], [13, 11, 9, 7, 5, 3, 2, 2, 3], [-6, -5, -4, -3, -2, -1, -1, -1, -1], [-24, -20, -16, -13, -10, -6, -4, -4, -5], [-42, -35, -28, -22, -16, -10, -7, -7, -9], [-72, -60, -49, -39, -28, -17, -12, -12, -16], [-102, -85, -69, -54, -39, -24, -17, -17, -24], [-120, -100, -81, -63, -45, -27, -19, -20, -29], [-60, -50, -41, -32, -23, -14, -10, -10, -14]] = 1 ∧
    (matOfLL 9 [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 5, 7, 9, 11, 12, 12, 12]))) * matOfLL 9 [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]] =
      matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] :=
  table6_case_of_check (m := 8)
    [3, 5] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 1, 0, 1, 1, 1, 1, 0, 1, 1] [2, 3, 5, 7, 9, 11, 12, 12, 12]
    [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]] [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]] [[-385, -316, -254, -198, -142, -86, -64, -70, -99], [13, 11, 9, 7, 5, 3, 2, 2, 3], [-6, -5, -4, -3, -2, -1, -1, -1, -1], [-24, -20, -16, -13, -10, -6, -4, -4, -5], [-42, -35, -28, -22, -16, -10, -7, -7, -9], [-72, -60, -49, -39, -28, -17, -12, -12, -16], [-102, -85, -69, -54, -39, -24, -17, -17, -24], [-120, -100, -81, -63, -45, -27, -19, -20, -29], [-60, -50, -41, -32, -23, -14, -10, -10, -14]]
    (by decide +kernel)

/-- **Table 6** (unconditional): all 12 exact unimodular reflective orbit-lattice isometries `Uᵀ (-G_{L_0}) U = G_ref`. -/

theorem table_6_reflective_isometries :

    (let T := mkCycTriple [3] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 5, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 5 [2, 3, 5, 8, 11]) i j : ℝ)) ∧ matOfLL 5 [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]] * matOfLL 5 [[-2, -1, -1, -1, -2], [1, 0, -1, -1, -2], [3, 1, 0, 0, 1], [-1, -1, -1, 0, 0], [-2, -1, -2, -2, -4]] = 1 ∧ (matOfLL 5 [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]]).transpose * (-(orbGramMat (vecOfL 5 [2, 3, 5, 8, 11]))) * matOfLL 5 [[1, 1, 0, 0, -1], [-4, -2, 0, 0, 3], [3, 1, 0, -1, -2], [-4, 1, -2, 1, 1], [1, -1, 1, 0, 0]] = matOfLL 5 [[-8, 0, 0, 0, 0], [0, 2, -1, -1, -1], [0, -1, 2, 0, 0], [0, -1, 0, 2, 0], [0, -1, 0, 0, 2]]) ∧
    (let T := mkCycTriple [3] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 5, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 5 [2, 3, 4, 5, 6]) i j : ℝ)) ∧ matOfLL 5 [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]] * matOfLL 5 [[2, 1, 1, 1, 1], [-6, -3, -2, -1, -2], [-1, -1, 0, 1, 1], [0, 0, 1, 1, 0], [0, 0, 0, 1, 0]] = 1 ∧ (matOfLL 5 [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]]).transpose * (-(orbGramMat (vecOfL 5 [2, 3, 4, 5, 6]))) * matOfLL 5 [[-5, -2, 1, 1, 1], [8, 3, -2, -2, -1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1], [3, 1, 0, -1, -1]] = matOfLL 5 [[-16, 0, 0, 0, 0], [0, 2, -1, -1, -1], [0, -1, 2, 0, 0], [0, -1, 0, 2, 0], [0, -1, 0, 0, 2]]) ∧
    (let T := mkCycTriple [18] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 7, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 7 [2, 3, 5, 7, 8, 8, 8]) i j : ℝ)) ∧ matOfLL 7 [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]] * matOfLL 7 [[-105, -76, -52, -32, -26, -30, -41], [9, 7, 5, 3, 2, 2, 3], [-4, -3, -2, -1, -1, -1, -2], [-24, -18, -13, -8, -6, -6, -8], [-4, -3, -2, -1, -1, -1, -1], [-24, -18, -12, -7, -5, -6, -9], [-12, -9, -6, -4, -3, -3, -4]] = 1 ∧ (matOfLL 7 [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]]).transpose * (-(orbGramMat (vecOfL 7 [2, 3, 5, 7, 8, 8, 8]))) * matOfLL 7 [[1, -14, -1, -6, 3, -4, 0], [-1, 15, 1, 7, -4, 4, -1], [0, 0, 0, -1, 0, 0, 2], [0, 0, 1, 0, 2, 0, -1], [0, 0, -2, 0, -1, 1, -1], [-1, 11, 3, 5, -3, 3, 1], [0, 0, -1, 0, 1, 0, 0]] = matOfLL 7 [[0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 2, -1, 0, 0], [0, 0, 0, -1, 2, 0, 0], [0, 0, 0, 0, 0, 2, -1], [0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [3, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 4, 7, 8, 9, 11, 11, 9, 9]) i j : ℝ)) ∧ matOfLL 9 [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]] * matOfLL 9 [[9, 17, 15, 9, 14, 21, 17, 14, 22], [-6, -9, -7, -3, -5, -9, -8, -7, -11], [1, 2, 2, 1, 2, 4, 4, 3, 4], [3, 5, 4, 2, 4, 7, 6, 5, 8], [1, 1, 0, 0, 1, 1, 0, 0, 1], [3, 4, 2, 1, 3, 4, 3, 4, 7], [-6, -11, -10, -5, -7, -12, -10, -7, -11], [-4, -7, -6, -3, -5, -9, -8, -6, -8], [-2, -3, -2, -1, -3, -5, -4, -3, -4]] = 1 ∧ (matOfLL 9 [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 7, 8, 9, 11, 11, 9, 9]))) * matOfLL 9 [[1, -3, -1, 0, 0, -3, 2, 2, -2], [-1, 3, 2, -1, 3, 3, -1, -5, 5], [0, -1, -1, 0, -5, 0, -2, 6, -6], [1, -1, -2, 2, 4, -3, 4, -5, 5], [0, 0, 5, -5, 0, 2, -2, 3, -2], [0, 0, -7, 6, -3, -2, 1, 0, -2], [0, 0, 7, -5, 5, 1, 0, -2, 4], [0, 0, -4, 2, -4, 0, 0, 1, -3], [0, 0, 1, 0, 1, 0, 0, 0, 1]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [3, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 3, 4, 5, 7, 8, 9, 11, 12]) i j : ℝ)) ∧ matOfLL 9 [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]] * matOfLL 9 [[6, 6, 7, 4, 4, 5, 4, 7, 9], [-7, -7, -6, -3, -3, -3, -3, -6, -7], [-2, -2, -2, -1, -1, -1, -1, -2, -3], [-6, -6, -6, -3, -3, -3, -2, -4, -5], [-2, -2, -2, -1, -1, -1, -1, -1, -1], [2, 2, 2, 1, 1, 2, 2, 4, 5], [-1, -1, -1, -1, 0, 1, 1, 2, 2], [-3, -2, -2, -1, 0, 0, 0, 0, -1], [-4, -4, -4, -2, -2, -2, -2, -4, -5]] = 1 ∧ (matOfLL 9 [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 4, 5, 7, 8, 9, 11, 12]))) * matOfLL 9 [[1, -1, 1, 1, 1, -2, 1, -1, 0], [-1, 0, -2, -1, -1, 2, -1, 1, 2], [-1, 2, 1, -1, -1, 1, 0, 0, -3], [1, -1, 1, 1, 1, 0, -1, 0, 1], [1, -1, -1, 1, 1, -3, 1, 0, 0], [0, 0, 0, -1, 0, 1, 0, 0, 2], [0, 0, -1, 1, -2, 0, 0, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, -2], [0, 0, -2, 0, 0, 0, 0, 0, 1]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [9] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 4, 7, 7, 5, 5, 8, 11, 11]) i j : ℝ)) ∧ matOfLL 9 [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]] * matOfLL 9 [[26, 8, 17, 42, 50, 36, 29, 47, 72], [-8, -3, -6, -14, -17, -13, -11, -17, -25], [-3, -1, -2, -5, -6, -4, -3, -5, -8], [3, 1, 2, 5, 6, 4, 3, 6, 9], [9, 3, 5, 13, 17, 13, 10, 16, 25], [9, 3, 7, 16, 19, 14, 12, 20, 30], [-6, -2, -4, -10, -12, -9, -7, -10, -15], [0, 0, 0, 0, 0, 0, 0, 1, 2], [6, 2, 4, 10, 12, 9, 8, 13, 19]] = 1 ∧ (matOfLL 9 [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 7, 7, 5, 5, 8, 11, 11]))) * matOfLL 9 [[1, -1, 2, 0, 0, -1, 2, -1, -1], [1, -5, -1, 0, -1, -4, 3, 2, -1], [1, -2, 2, 0, 0, 0, 3, -2, -3], [0, 0, 0, 0, -1, -1, -2, 3, 1], [-1, 2, -3, 0, 1, 2, 0, -3, 1], [0, 0, 3, 1, 0, 0, -2, 2, -1], [0, 0, -2, -2, 0, 0, 1, -1, 1], [0, 0, 2, 2, 0, 0, 0, -1, 0], [0, 0, -1, -1, 0, 0, 0, 1, 0]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [9] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 4, 8, 11, 11, 8, 5, 5, 8]) i j : ℝ)) ∧ matOfLL 9 [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]] * matOfLL 9 [[29, 79, 163, 213, 184, 106, 47, 55, 133], [-3, -9, -19, -25, -22, -13, -6, -7, -16], [1, 3, 6, 8, 7, 4, 2, 2, 5], [-6, -17, -36, -47, -41, -24, -10, -12, -29], [-2, -6, -12, -15, -13, -7, -2, -3, -8], [-1, -3, -6, -8, -7, -4, -1, -1, -3], [3, 8, 18, 25, 23, 14, 7, 7, 16], [9, 26, 54, 71, 62, 36, 17, 20, 46], [2, 6, 12, 16, 14, 8, 4, 5, 11]] = 1 ∧ (matOfLL 9 [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 8, 11, 11, 8, 5, 5, 8]))) * matOfLL 9 [[1, -5, -4, 3, -1, 1, 1, -3, 1], [1, -11, 1, 3, -1, 1, 0, -6, 4], [0, -1, -1, 1, -1, 1, 0, 1, -3], [-1, 11, 1, -4, 3, -3, -1, 5, -1], [0, 0, 0, 1, -2, 1, 1, 0, 0], [1, -11, -1, 2, 0, 1, 0, -6, 3], [0, 0, 1, 1, 0, 0, 0, 1, -2], [0, 0, -4, 1, 0, -1, 0, 1, 0], [0, 0, 2, -1, 0, 1, 0, -1, 1]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [9] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 3, 4, 4, 4, 5, 7, 8, 8]) i j : ℝ)) ∧ matOfLL 9 [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]] * matOfLL 9 [[-9, -4, -4, -6, -7, -6, -5, -9, -13], [5, 3, 2, 2, 3, 3, 2, 3, 5], [2, 1, 1, 1, 1, 1, 1, 2, 3], [0, 0, 0, 0, 0, 0, 0, 1, 1], [-2, -1, -1, -1, -1, 0, 0, 0, 0], [-8, -4, -3, -4, -5, -4, -3, -5, -8], [-4, -2, -2, -2, -2, -2, -2, -3, -4], [-2, -1, -1, -1, 0, 0, 0, 0, 0], [-4, -2, -2, -2, -2, -2, -1, -2, -3]] = 1 ∧ (matOfLL 9 [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 4, 4, 4, 5, 7, 8, 8]))) * matOfLL 9 [[1, -2, 0, 0, 1, -2, -1, 1, -1], [-1, 3, -1, 1, -1, 2, 1, -2, 2], [0, 0, 2, -1, -1, 1, 0, 1, -1], [-1, 1, -1, 0, 0, 1, 1, -2, 1], [0, 0, 0, 0, -1, 0, 0, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 0, -1, 0, 1], [0, 0, -2, 2, 0, 0, -1, 0, 0], [0, 0, 2, -1, 0, 0, 1, 0, 0]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [7] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 4, 8, 11, 12, 11, 8, 5, 5]) i j : ℝ)) ∧ matOfLL 9 [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]] * matOfLL 9 [[226, 309, 296, 181, 84, 77, 114, 180, 281], [-10, -13, -12, -7, -3, -3, -5, -8, -12], [6, 8, 7, 4, 2, 2, 3, 5, 8], [12, 16, 15, 9, 4, 4, 6, 9, 14], [-12, -16, -15, -9, -4, -3, -5, -9, -14], [-6, -8, -7, -4, -2, -2, -3, -5, -7], [-9, -12, -11, -6, -3, -4, -6, -8, -11], [36, 48, 45, 27, 12, 11, 17, 28, 44], [42, 56, 53, 32, 14, 13, 21, 34, 52]] = 1 ∧ (matOfLL 9 [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 4, 8, 11, 12, 11, 8, 5, 5]))) * matOfLL 9 [[1, -27, -1, -4, 3, 0, 5, -3, -6], [-1, 26, 2, 6, -3, -1, -4, 2, 6], [0, 0, -2, -3, -1, 2, -2, 2, -1], [0, 0, 0, 2, 2, -2, 2, -1, 1], [1, -23, 2, -3, 0, 1, 4, -5, -5], [0, 0, -3, -2, 3, -2, 0, 3, -1], [0, 0, 3, 3, -2, 2, 0, -3, 1], [0, 0, -2, -2, 1, -2, 0, 1, 0], [0, 0, 1, 0, 0, 1, 0, 0, 0]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 3, 4, 4, 5, 7, 8, 9, 11]) i j : ℝ)) ∧ matOfLL 9 [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] * matOfLL 9 [[-9, -4, -4, -6, -5, -5, -9, -11, -12], [5, 3, 2, 2, 2, 2, 3, 4, 5], [2, 1, 1, 1, 1, 1, 2, 3, 4], [0, 0, 0, 0, 0, 0, 0, 1, 2], [-2, -1, -1, -1, -1, -1, -1, 0, 0], [0, 0, 0, 0, 0, 1, 2, 3, 4], [-6, -3, -2, -3, -3, -2, -3, -4, -4], [-2, -1, -1, -1, -1, -1, -1, -1, -1], [-4, -2, -2, -2, -1, -1, -2, -2, -2]] = 1 ∧ (matOfLL 9 [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 4, 4, 5, 7, 8, 9, 11]))) * matOfLL 9 [[1, -2, 1, 0, -1, 2, -2, 0, -1], [-1, 3, -2, 0, 1, -2, 2, 1, 1], [0, 0, 2, -1, 1, -1, 1, -2, 0], [-1, 1, -3, 2, 0, -1, 1, 1, 0], [0, 0, 2, -1, 0, -1, 0, 0, 1], [0, 0, -2, 1, 0, 1, 0, -2, 0], [0, 0, 1, -1, -1, 0, 0, 2, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 3, 5, 7, 8, 8, 8, 9, 11]) i j : ℝ)) ∧ matOfLL 9 [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] * matOfLL 9 [[-105, -76, -52, -32, -26, -30, -41, -49, -58], [9, 7, 5, 3, 2, 2, 3, 4, 5], [-4, -3, -2, -1, -1, -1, -2, -2, -2], [0, 0, 0, 0, 0, 0, 0, 1, 2], [-4, -3, -2, -1, -1, -1, -1, 0, 1], [-16, -12, -8, -5, -4, -4, -5, -5, -5], [-28, -21, -14, -8, -6, -7, -10, -12, -13], [-4, -3, -2, -1, -1, -1, -1, -1, 0], [-24, -18, -13, -8, -6, -6, -8, -10, -12]] = 1 ∧ (matOfLL 9 [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 5, 7, 8, 8, 8, 9, 11]))) * matOfLL 9 [[1, -14, -1, 0, 2, 0, -4, 5, -6], [-1, 15, 1, 1, -2, -1, 4, -5, 7], [0, 0, 0, 0, -2, 2, 0, 0, -1], [0, 0, 1, -3, 3, -1, 0, 0, 0], [0, 0, -2, 2, 0, -1, 1, -1, 0], [-1, 11, 3, 0, -3, 1, 3, -4, 5], [0, 0, -1, -1, 0, 0, 0, 1, 0], [0, 0, 0, -1, 2, 0, 0, -2, 0], [0, 0, 0, 1, -1, 0, 0, 1, 0]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) ∧
    (let T := mkCycTriple [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∀ i j : Fin 9, T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) = (orbGramMat (vecOfL 9 [2, 3, 5, 7, 9, 11, 12, 12, 12]) i j : ℝ)) ∧ matOfLL 9 [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]] * matOfLL 9 [[-385, -316, -254, -198, -142, -86, -64, -70, -99], [13, 11, 9, 7, 5, 3, 2, 2, 3], [-6, -5, -4, -3, -2, -1, -1, -1, -1], [-24, -20, -16, -13, -10, -6, -4, -4, -5], [-42, -35, -28, -22, -16, -10, -7, -7, -9], [-72, -60, -49, -39, -28, -17, -12, -12, -16], [-102, -85, -69, -54, -39, -24, -17, -17, -24], [-120, -100, -81, -63, -45, -27, -19, -20, -29], [-60, -50, -41, -32, -23, -14, -10, -10, -14]] = 1 ∧ (matOfLL 9 [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]]).transpose * (-(orbGramMat (vecOfL 9 [2, 3, 5, 7, 9, 11, 12, 12, 12]))) * matOfLL 9 [[1, -34, 2, 0, 1, 0, -1, -6, -1], [-1, 35, -3, 0, -1, 0, 0, 6, 3], [0, 0, 1, 0, -1, 1, 2, 0, -4], [0, 0, 0, 1, 1, -2, -1, 0, 3], [0, 0, -1, -2, 1, 1, 0, 0, -1], [0, 0, 3, 1, -2, 0, 1, 0, -1], [0, 0, -3, 0, 2, 0, -3, 1, 2], [-1, 29, 0, 0, -3, 0, 4, 5, -2], [0, 0, 0, 0, 1, 0, -1, 0, 1]] = matOfLL 9 [[0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, -1, 0, 0, 0, 0, 0], [0, 0, -1, 2, -1, 0, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, 0, -1, 2]]) :=
  ⟨table6_iso_A1_1_1_3_B2_12, table6_iso_A1_1_1_3_B2_8, table6_iso_A1_18_B2_3_12, table6_iso_A1_1_1_3_12_B2_30, table6_iso_A1_1_1_3_12_B2_20, table6_iso_A1_1_1_9_B2_24, table6_iso_A1_1_1_9_B2_20, table6_iso_A1_1_1_9_B2_15, table6_iso_A1_1_1_7_B2_30, table6_iso_A1_1_1_7_B2_24, table6_iso_A1_1_1_7_B2_20, table6_iso_A1_1_1_3_5_B2_30⟩


end HGM.Lorentzian.CuspReflectionData
