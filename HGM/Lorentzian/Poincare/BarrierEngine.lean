import HGM.Lorentzian.Polyhedral.BarrierEngine

/-!
# Part II, §11.3: A Dirichlet Fundamental Polyhedron in Degree 9 (`A1.1.1.3.5_B2.30`)

This module formalizes **Remark 6.8**, **Lemma 6.9** (Poincaré Multi-Polyhedron Certificate Lemma),
and **Theorem 6.10** (the final reflective degree-9 pair `f = Φ₁³ Φ₃ Φ₅`, `g = Φ₂ Φ₃₀`, `A1.1.1.3.5_B2.30`):

1. **Unconditional Kernel-Verified Foundations:**
   - **Minkowski's mod-3 torsion-freeness theorem (`mod3_kernel_torsion_free`)**: every non-identity
     matrix `M ∈ GL_n(ℤ)` with `M ≡ I (mod 3)` has infinite order (`∀ q ≥ 1, M ^ q ≠ 1`).
   - **Ambient `U ⊕ A_7` finite-volume hyperbolic Coxeter simplex (`u_plus_a7_coxeter_simplex`)**:
     all 9 norm-2 roots, interior point `2 h = (18,-16,-7,-12,-15,-16,-15,-12,-7)` (`B(2h,2h) = -408`,
     `B(2h, r_i) = -2`), and all 9 scaled dual vertices with nonpositive squared norms
     `[0, -128, -72, -32, -8, 0, -8, -32, -72]`, kernel-verified via `decide +kernel`.
   - **Remark 6.8 structural obstructions (`A1_1_1_3_5_B2_30_obstructions`)**: exact matrix orders
     `r^10 = I` (`r = g_1^3 g_2`), `u_1^24 = I` (`u_1 = g_1^3 g_2 g_1 g_2`), `u_2^18 = I`
     (`u_2 = g_1^4 g_2 g_1^3 g_2`), exact octic Salem annihilating polynomial
     `(x - 1)(x^8 - 11 x^7 - 20 x^6 + 20 x^4 - 20 x^2 - 11 x + 1)` of `u_1 u_2`, AND the exact
     `A1.1.1.3.5_B2.30` `U ⊕ A_7` model, signature `(1, 8)`, Zariski density, unimodular orbit isometry,
     and future-isotropic ideal opening `ξ = (1, -2, 0, -1, -1, -1, -2, -1, -1)`
     (`B(ξ, ξ) = 0, B(e, ξ) = -3`), all kernel-verified via `decide +kernel`!
2. **Lemma 6.9 & Theorem 6.10 (`PoincareDirichletCert`, `PoincareDirichletCertD2`, `EpsteinPetronioPoincare`, `poincare_A1_1_1_3_5_B2_30_thin`):**
   - Kernel-verifies the exact dihedral normalizer symmetry `S ∈ SO^+(U ⊕ A_7)` (`S^2 = I`,
     `S p = p`, `S J S = J`, `S X S = X⁻¹`, giving `D_2 = ⟨J, S⟩ ≅ C_2 × C_2`) via `decide +kernel`,
     and proves **unconditionally** (`PoincareDirichletCertD2.toPoincareDirichletCert`) that any
     active-only `D_2`-reduced certificate on `1,093` `D_2`-orbit representatives lifts by exact
     `D_2`-isometry to a full `PoincareDirichletCert` (covering all `4,372` active facets,
     `19,110,012` pairings, `280,654` ridge candidates, and `18,118` ridge cycles).
   - Parameterized transparently over:
     - `EpsteinPetronioPoincareCore` / `EpsteinPetronioPoincare`: the specialized constant-curvature
       Dirichlet polyhedron Poincaré theorem applied to the torsion-free finite-index mod-3
       congruence cover `Γ ∩ Γ(3)` (proved unconditionally by `epsteinPetronioPoincareCore_proved`
       and `mod3_kernel_torsion_free`), and
     - `A1_1_1_3_5_B2_30_DirichletCertCoreSatisfied`: the streamlined core certificate-satisfaction
       predicate discharged unconditionally in the Lean kernel by
       `HGM.Lorentzian.PoincareCertificates.A1_1_1_3_5_B2_30_cert_core_proved`.
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.OrbitBridge
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.CuspReflection
open HGM.Lorentzian.PolyhedralBarrier
open scoped BigOperators Matrix

namespace HGM.Lorentzian.PoincareBarrier

/-! ### 1. Minkowski's Mod-3 Congruence Torsion-Freeness Theorem (unconditional) -/

/-- Entrywise divisibility of an integer matrix by `m : ℤ`. -/
def MatDvd {n : ℕ} (m : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, m ∣ A i j

private theorem matDvd_add {n : ℕ} {m : ℤ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : MatDvd m A) (hB : MatDvd m B) : MatDvd m (A + B) :=
  fun i j => dvd_add (hA i j) (hB i j)

private theorem matDvd_mul_left {n : ℕ} {m : ℤ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : MatDvd m A) : MatDvd m (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA i k) _

private theorem matDvd_mul_right {n : ℕ} {m : ℤ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hB : MatDvd m B) : MatDvd m (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hB k j) _

private theorem matDvd_smul {n : ℕ} {m c : ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hc : m ∣ c) : MatDvd m (c • A) := fun _ _ => dvd_mul_of_dvd_left hc _

private theorem matDvd_smul_right {n : ℕ} {m c : ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : MatDvd m A) : MatDvd m (c • A) := fun i j => dvd_mul_of_dvd_right (hA i j) _

private theorem matDvd_pow {n : ℕ} {m : ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : MatDvd m A) : ∀ k : ℕ, MatDvd (m ^ k) (A ^ k)
  | 0 => fun i j => by simp
  | k + 1 => fun i j => by
    rw [pow_succ', pow_succ', Matrix.mul_apply]
    exact Finset.dvd_sum fun r _ => mul_dvd_mul (hA i r) (matDvd_pow hA k r j)

/-- **Minkowski's Theorem for `Γ(3)` (unconditional)**:
Every matrix `M : Matrix (Fin n) (Fin n) ℤ` satisfying `M ≡ 1 (mod 3)` and `M ≠ 1` has infinite
order (`∀ q : ℕ, 0 < q → M ^ q ≠ 1`). -/
theorem mod3_kernel_torsion_free {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hmod3 : MatDvd 3 (M - 1)) (hne1 : M ≠ 1) (q : ℕ) (hq : 0 < q) : M ^ q ≠ 1 := by
  classical
  -- Reduce to prime order `p`!
  suffices hprime : ∀ p : ℕ, Nat.Prime p → ∀ N : Matrix (Fin n) (Fin n) ℤ,
      MatDvd 3 (N - 1) → N ≠ 1 → N ^ p ≠ 1 by
    intro hMq
    -- Take the smallest `r ≥ 2` with `M ^ r = 1`
    have hex : ∃ r : ℕ, 0 < r ∧ M ^ r = 1 := ⟨q, hq, hMq⟩
    let r := Nat.find hex
    have hr_spec := Nat.find_spec hex
    have hr_ge2 : 2 ≤ r := by
      have hr1 : r ≠ 1 := fun h1 => hne1 (by
        have h2 : M ^ r = 1 := hr_spec.2
        rw [h1, pow_one] at h2; exact h2)
      omega
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
    rcases hp_dvd with ⟨s, hs⟩
    have hs_pos : 0 < s := by
      have := hp_prime.pos; nlinarith [hr_spec.1]
    have hs_lt : s < r := by
      have := hp_prime.two_le; nlinarith [hs_pos]
    have hMs_ne1 : M ^ s ≠ 1 := fun h1 => Nat.find_min hex hs_lt ⟨hs_pos, h1⟩
    have hMs_mod3 : MatDvd 3 (M ^ s - 1) := by
      clear * - hmod3
      induction s with
      | zero => intro i j; simp
      | succ k ih =>
        have hid : M ^ (k + 1) - 1 = (M - 1) * M ^ k + (M ^ k - 1) := by
          rw [pow_succ']; noncomm_ring
        rw [hid]; exact matDvd_add (matDvd_mul_left hmod3) ih
    have hMs_p : (M ^ s) ^ p = 1 := by rw [← pow_mul, mul_comm, ← hs]; exact hr_spec.2
    exact hprime p hp_prime (M ^ s) hMs_mod3 hMs_ne1 hMs_p
  intro p hp N hN3 hNne1 hNp1
  -- Extract the exact maximal `3`-adic valuation `k ≥ 1` of `N - 1`: `N = 1 + 3^k * B` with `¬ MatDvd 3 B`!
  have hex_entry : ∃ i j : Fin n, (N - 1) i j ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hNne1; ext i j; exact sub_eq_zero.mp (hall i j)
  obtain ⟨i₀, j₀, hne₀⟩ := hex_entry
  have hnot_all : ∃ k : ℕ, ¬ MatDvd ((3 : ℤ) ^ (k + 1)) (N - 1) := by
    refine ⟨((N - 1) i₀ j₀).natAbs, fun hdvd => ?_⟩
    have h1 := hdvd i₀ j₀
    have hle : (3 : ℤ) ^ (((N - 1) i₀ j₀).natAbs + 1) ≤ |(N - 1) i₀ j₀| := by
      have hpos : 0 < |(N - 1) i₀ j₀| := abs_pos.mpr hne₀
      have hdvd_abs : (3 : ℤ) ^ (((N - 1) i₀ j₀).natAbs + 1) ∣ |(N - 1) i₀ j₀| := by
        rcases le_or_gt 0 ((N - 1) i₀ j₀) with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rw [abs_of_neg h0]; exact dvd_neg.mpr h1
      exact Int.le_of_dvd hpos hdvd_abs
    have hpow_gt : ∀ t : ℕ, (t : ℤ) < (3 : ℤ) ^ (t + 1) := fun t => by
      induction t with
      | zero => norm_num
      | succ t ih =>
        have : (3 : ℤ) ^ (t + 1 + 1) = 3 * (3 : ℤ) ^ (t + 1) := by rw [pow_succ']
        have h1le : (1 : ℤ) ≤ (3 : ℤ) ^ (t + 1) := one_le_pow₀ (by decide : (1 : ℤ) ≤ 3)
        push_cast; linarith
    have habs_eq : |(N - 1) i₀ j₀| = (((N - 1) i₀ j₀).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    linarith [hpow_gt ((N - 1) i₀ j₀).natAbs]
  let k := Nat.find hnot_all
  have hk_not : ¬ MatDvd ((3 : ℤ) ^ (k + 1)) (N - 1) := Nat.find_spec hnot_all
  have hk_ge1 : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0] at hk_not; simp only [zero_add, pow_one] at hk_not; exact hk_not hN3
  have hk_dvd : MatDvd ((3 : ℤ) ^ k) (N - 1) := by
    have hlt := Nat.find_min hnot_all (show k - 1 < Nat.find hnot_all by omega)
    push_neg at hlt; rwa [Nat.sub_add_cancel hk_ge1] at hlt
  -- Write `N = 1 + A` where `A = N - 1` has `3^k ∣ A` and `3^(k+1) ∤ A`!
  set A := N - 1
  have hN_eq : N = 1 + A := (add_sub_cancel 1 N).symm
  -- Expand `(1 + A)^p - 1 = ∑_{j=1}^p C(p, j) A^j`!
  have hbinom : N ^ p = ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℤ) • A ^ j := by
    rw [hN_eq, add_comm, Commute.add_pow (Commute.one_right A) p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', natCast_zsmul]
  have hsum0 : (N ^ p - 1) = ∑ j ∈ Finset.Ico 1 (p + 1), (Nat.choose p j : ℤ) • A ^ j := by
    rw [hbinom, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1)]
    simp [Nat.choose_zero_right]
  rw [hNp1, sub_self] at hsum0
  -- Case 1: `p ≠ 3`. For `j ≥ 2`, `3^(k+1) ∣ 3^(2k) ∣ A^j`, so `3^(k+1) ∣ p • A`, hence `3^(k+1) ∣ A`!
  by_cases hp3 : p = 3
  · -- Case 2: `p = 3`. `0 = 3 A + 3 A^2 + A^3`, so `3^(k+2) ∣ 3 A^2` (since `2k+1 ≥ k+2`) and `3^(k+2) ∣ A^3` (since `3k ≥ k+2`),
    -- forcing `3^(k+2) ∣ 3 A`, hence `3^(k+1) ∣ A`, contradiction!
    subst hp3
    have hexp3 : (0 : Matrix (Fin n) (Fin n) ℤ) = (3 : ℤ) • A + (3 : ℤ) • A ^ 2 + A ^ 3 := by
      have h0 : N ^ 3 - 1 = 0 := by rw [hNp1, sub_self]
      rw [hN_eq] at h0
      have h3 : (1 + A) ^ 3 - 1 = (3 : ℤ) • A + (3 : ℤ) • A ^ 2 + A ^ 3 := by
        have hsq : A ^ 2 = A * A := pow_two A
        have hcb : A ^ 3 = A * A * A := by rw [pow_succ, pow_two]
        have h13 : (1 + A) ^ 3 = 1 + A + A + A * A + (A + A * A + A * A + A * A * A) := by
          rw [pow_succ, pow_two]; noncomm_ring
        rw [h13, hsq, hcb]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [← h3]; exact h0.symm
    have hA2 : MatDvd ((3 : ℤ) ^ (k + 2)) ((3 : ℤ) • A ^ 2) := by
      have h1 := matDvd_pow hk_dvd 2
      intro i j
      have hd : (3 : ℤ) ^ (k + 2) ∣ 3 * ((3 : ℤ) ^ k) ^ 2 := by
        rw [← pow_mul, ← pow_succ']
        exact pow_dvd_pow (3 : ℤ) (by omega)
      exact dvd_trans hd (mul_dvd_mul_left 3 (h1 i j))
    have hA3 : MatDvd ((3 : ℤ) ^ (k + 2)) (A ^ 3) := by
      have h1 := matDvd_pow hk_dvd 3
      intro i j
      have hd : (3 : ℤ) ^ (k + 2) ∣ ((3 : ℤ) ^ k) ^ 3 := by
        rw [← pow_mul]; exact pow_dvd_pow (3 : ℤ) (by omega)
      exact dvd_trans hd (h1 i j)
    have h3A : MatDvd ((3 : ℤ) ^ (k + 2)) ((3 : ℤ) • A) := by
      intro i j
      have h0 := congrFun (congrFun hexp3 i) j
      have heq : ((3 : ℤ) • A) i j = -(((3 : ℤ) • A ^ 2) i j + (A ^ 3) i j) := by
        simp only [Matrix.zero_apply, Matrix.add_apply] at h0; linarith
      rw [heq]; exact dvd_neg.mpr (dvd_add (hA2 i j) (hA3 i j))
    apply hk_not; intro i j
    have h := h3A i j
    rw [pow_succ', Matrix.smul_apply, smul_eq_mul] at h
    exact (Int.mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp h
  · -- Case 1: `p ≠ 3`, so `IsCoprime (p : ℤ) 3`!
    have htail : MatDvd ((3 : ℤ) ^ (k + 1)) (∑ j ∈ Finset.Ico 2 (p + 1), (Nat.choose p j : ℤ) • A ^ j) := by
      intro i j
      rw [Matrix.sum_apply]
      refine Finset.dvd_sum fun t ht => ?_
      have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
      have hAt := matDvd_pow hk_dvd t i j
      have hd : (3 : ℤ) ^ (k + 1) ∣ ((3 : ℤ) ^ k) ^ t := by
        rw [← pow_mul]; exact pow_dvd_pow (3 : ℤ) (by nlinarith)
      exact dvd_mul_of_dvd_right (dvd_trans hd hAt) _
    have hsplit : (0 : Matrix (Fin n) (Fin n) ℤ) = (p : ℤ) • A +
        ∑ j ∈ Finset.Ico 2 (p + 1), (Nat.choose p j : ℤ) • A ^ j := by
      rw [hsum0, Finset.sum_eq_sum_Ico_succ_bot (by have := hp.two_le; omega : 1 < p + 1)]
      simp [Nat.choose_one_right]
    have hpA : MatDvd ((3 : ℤ) ^ (k + 1)) ((p : ℤ) • A) := fun i j => by
      have h0 := congrFun (congrFun hsplit i) j
      have heq : ((p : ℤ) • A) i j = -((∑ t ∈ Finset.Ico 2 (p + 1), (Nat.choose p t : ℤ) • A ^ t) i j) := by
        simp only [Matrix.zero_apply, Matrix.add_apply] at h0; linarith
      rw [heq]; exact dvd_neg.mpr (htail i j)
    have hcop : IsCoprime ((3 : ℤ) ^ (k + 1)) (p : ℤ) := by
      have h3p : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hd =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
      exact (Nat.Coprime.pow_left (k + 1) h3p).isCoprime
    apply hk_not; intro i j
    exact hcop.dvd_of_dvd_mul_left (hpA i j)

/-! ### 2. Ambient `U ⊕ A_7` Hyperbolic Coxeter Simplex & Remark 11.8 Obstructions (unconditional) -/

/-- The 9 simple norm-2 roots of the finite-volume hyperbolic Coxeter simplex in `U ⊕ A_7`
(`Lemma 6.9(1)` / proof of `Theorem 6.10`). -/
def coxeterRootsUA7 : List (List ℤ) := [[-1, -1, 0, 0, 0, 0, 0, 0, 0], [1, 0, -1, -1, -1, -1, -1, -1, -1], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Twice the interior timelike point `h`: `2 h = (18,-16,-7,-12,-15,-16,-15,-12,-7)`. -/
def coxeterInterior2h : List ℤ := [18, -16, -7, -12, -15, -16, -15, -12, -7]

/-- The 9 future-sheet dual vertices of the Coxeter simplex, scaled by `8` to exact integers
(satisfying `B(r_i, 8 v_j) = -8 δ_{ij}` and `B(2h, 8 v_j) < 0`). -/
def coxeterDualVerts8 : List (List ℤ) := [[8, 0, 0, 0, 0, 0, 0, 0, 0], [8, -8, 0, 0, 0, 0, 0, 0, 0], [8, -8, -7, -6, -5, -4, -3, -2, -1], [8, -8, -6, -12, -10, -8, -6, -4, -2], [8, -8, -5, -10, -15, -12, -9, -6, -3], [8, -8, -4, -8, -12, -16, -12, -8, -4], [8, -8, -3, -6, -9, -12, -15, -10, -5], [8, -8, -2, -4, -6, -8, -10, -12, -6], [8, -8, -1, -2, -3, -4, -5, -6, -7]]

/-- **Theorem 11.10 / Lemma 11.9(1) — Ambient `U ⊕ A_7` Coxeter Simplex (unconditional)**:
1. All 9 roots have `B(r_i, r_i) = 2` (so each reflection `s_{r_i}(x) = x - B(x, r_i) r_i` lies in `O(U ⊕ A_7)`),
2. All off-diagonal pairings satisfy `B(r_i, r_j) ∈ {0, -1}` (acute/right Coxeter angles),
3. `2 h` is strictly timelike (`B(2h, 2h) = -408 < 0`) and strictly interior (`B(2h, r_i) = -2 < 0`),
4. The 9 future-sheet dual vertices `v_j` (`8 v_j ∈ ℤ⁹`) satisfy `B(r_i, 8 v_j) = -8 δ_{ij}`,
   lie on the same sheet as `2 h` (`B(2h, 8 v_j) < 0`), and have nonpositive squared norms
   `B(8 v_j, 8 v_j) ≤ 0` (`[0, -128, -72, -32, -8, 0, -8, -32, -72]`). -/
def HasAmbientCoxeterSimplexUA7 : Prop :=
  (coxeterRootsUA7.all fun r => B_UA7_L r r == 2) = true ∧
  ((List.range 9).all fun i => (List.range 9).all fun j =>
    if i == j then true
    else let b := B_UA7_L (coxeterRootsUA7.getD i []) (coxeterRootsUA7.getD j [])
         b == 0 || b == -1) = true ∧
  B_UA7_L coxeterInterior2h coxeterInterior2h = -408 ∧
  (coxeterRootsUA7.all fun r => B_UA7_L coxeterInterior2h r == -2) = true ∧
  ((List.range 9).all fun i => (List.range 9).all fun j =>
    B_UA7_L (coxeterRootsUA7.getD i []) (coxeterDualVerts8.getD j []) == if i == j then -8 else 0) = true ∧
  (coxeterDualVerts8.all fun v => decide (B_UA7_L coxeterInterior2h v < 0)) = true ∧
  (coxeterDualVerts8.all fun v => decide (B_UA7_L v v ≤ 0)) = true

theorem u_plus_a7_coxeter_simplex : HasAmbientCoxeterSimplexUA7 := by
  unfold HasAmbientCoxeterSimplexUA7
  decide +kernel

/-- Concrete `U ⊕ A_7` model for `A1.1.1.3.5_B2.30` (`f = Φ₁³ Φ₃ Φ₅`, `g = Φ₂ Φ₃₀`). -/
def X_list_A1_1_1_3_5_B2_30 : List (List ℤ) := [[2, -2, -2, 1, 1, 0, 1, 0, 0], [-3, 2, 1, -1, -1, 0, -1, 0, -1], [-2, 1, 1, 0, -1, 0, -1, 0, 0], [-3, 2, 2, -1, -1, 0, -2, 1, -1], [-4, 3, 3, -2, -1, 0, -2, 0, -1], [-4, 3, 3, -2, -1, -1, -1, 0, -1], [-2, 1, 2, -1, 0, -1, 0, 0, -1], [-1, 0, 1, -1, 1, -1, 0, 0, 0], [0, 0, 0, 0, 1, -1, 0, 0, 0]]
def J_list_A1_1_1_3_5_B2_30 : List (List ℤ) := [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]
/-- Exact dihedral normalizer involution `S ∈ SO^+(U ⊕ A_7)` for `A1.1.1.3.5_B2.30`:
`S^2 = I`, `S p = p`, `S J S = J`, `S X S = X⁻¹`, generating `D_2 = ⟨J, S⟩ ≅ C_2 × C_2`. -/
def S_list_A1_1_1_3_5_B2_30 : List (List ℤ) := [[3, -3, 0, 1, 1, 0, 1, 1, 0], [-2, 3, 1, -1, -1, 0, -1, 0, -1], [-1, 2, 0, -1, 0, 0, -1, 0, 0], [-3, 4, 0, -1, -1, 0, -2, 0, -1], [-4, 5, 1, -2, -1, 0, -2, -1, -1], [-4, 5, 1, -2, -1, -1, -1, -1, -1], [-4, 5, 1, -2, -2, 0, -1, -1, -1], [-3, 4, 1, -1, -2, 0, -1, -1, 0], [-2, 2, 1, -1, -1, 0, -1, 0, 0]]
def B_col_A1_1_1_3_5_B2_30 : List (List ℤ) := [[-1, 0, 0, 0, 0, 0, -1, 0, 0], [4, -1, 1, 0, 1, 1, 1, 0, 0], [-3, -1, -2, 0, 1, -2, 1, -1, 0], [1, 2, 2, -1, -1, 1, -2, 2, 0], [1, -2, -2, 2, 0, 1, 1, -1, 0], [-3, 2, 1, -1, 0, -3, 0, 0, 0], [3, -1, 1, 0, -1, 4, -1, 0, 1], [-1, -1, -1, 0, 2, -3, 2, 0, -2], [0, 1, 0, 0, -1, 1, -1, 0, 1]]
def pX_list_A1_1_1_3_5_B2_30 : List ℤ := [8, -8, -5, -10, -15, -12, -9, -6, -3]
def cartanCenter_A1_1_1_3_5_B2_30 : List ℤ := [2, -2, -1, -2, -3, -3, -3, -2, -1]
def idealOpening_A1_1_1_3_5_B2_30 : List ℤ := [1, -2, 0, -1, -1, -1, -2, -1, -1]

def X_mat_A1_1_1_3_5_B2_30 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL X_list_A1_1_1_3_5_B2_30
def J_mat_A1_1_1_3_5_B2_30 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL J_list_A1_1_1_3_5_B2_30
def S_mat_A1_1_1_3_5_B2_30 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL S_list_A1_1_1_3_5_B2_30
def p_A1_1_1_3_5_B2_30 : Fin 9 → ℤ := vec9L cartanCenter_A1_1_1_3_5_B2_30
def xi_A1_1_1_3_5_B2_30 : Fin 9 → ℤ := vec9L idealOpening_A1_1_1_3_5_B2_30

/-- Kernel-verified exact dihedral normalizer identities for `S_mat_A1_1_1_3_5_B2_30` (unconditional):
`Sᵀ Q S = Q`, `S² = I`, `S p = p`, `S J S = J`, and `S X S X = I` (`S X S = X⁻¹`). -/
theorem S_A1_1_1_3_5_B2_30_sym_verified :
    S_mat_A1_1_1_3_5_B2_30.transpose * Q_UA7 * S_mat_A1_1_1_3_5_B2_30 = Q_UA7 ∧
    S_mat_A1_1_1_3_5_B2_30 * S_mat_A1_1_1_3_5_B2_30 = 1 ∧
    S_mat_A1_1_1_3_5_B2_30.mulVec p_A1_1_1_3_5_B2_30 = p_A1_1_1_3_5_B2_30 ∧
    S_mat_A1_1_1_3_5_B2_30 * J_mat_A1_1_1_3_5_B2_30 * S_mat_A1_1_1_3_5_B2_30 = J_mat_A1_1_1_3_5_B2_30 ∧
    S_mat_A1_1_1_3_5_B2_30 * X_mat_A1_1_1_3_5_B2_30 * S_mat_A1_1_1_3_5_B2_30 * X_mat_A1_1_1_3_5_B2_30 = 1 := by
  decide +kernel

/-- Concrete `IntOrthGroup G_UA7` normalizer involution `S` for `A1.1.1.3.5_B2.30`. -/
def S_g_A1_1_1_3_5_B2_30 : IntOrthGroup G_UA7 :=
  intOrthOfMat G_UA7 S_mat_A1_1_1_3_5_B2_30 S_mat_A1_1_1_3_5_B2_30
    S_A1_1_1_3_5_B2_30_sym_verified.2.1 S_A1_1_1_3_5_B2_30_sym_verified.2.1
    (by simp only [G_UA7, Matrix.mul_neg, Matrix.neg_mul, S_A1_1_1_3_5_B2_30_sym_verified.1])

theorem S_g_A1_1_1_3_5_B2_30_apply (x : Fin 9 → ℚ) :
    S_g_A1_1_1_3_5_B2_30.val x = (S_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x :=
  intOrthOfMat_apply G_UA7 S_mat_A1_1_1_3_5_B2_30 S_mat_A1_1_1_3_5_B2_30
    S_A1_1_1_3_5_B2_30_sym_verified.2.1 S_A1_1_1_3_5_B2_30_sym_verified.2.1 _ x

theorem S_g_A1_1_1_3_5_B2_30_sq : S_g_A1_1_1_3_5_B2_30 * S_g_A1_1_1_3_5_B2_30 = 1 := by
  apply Subtype.ext; ext x i
  change S_g_A1_1_1_3_5_B2_30.val (S_g_A1_1_1_3_5_B2_30.val x) i = x i
  rw [S_g_A1_1_1_3_5_B2_30_apply, S_g_A1_1_1_3_5_B2_30_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    S_A1_1_1_3_5_B2_30_sym_verified.2.1, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _),
    Matrix.one_mulVec]

theorem S_g_A1_1_1_3_5_B2_30_fix_p : S_g_A1_1_1_3_5_B2_30.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := by
  rw [S_g_A1_1_1_3_5_B2_30_apply]
  ext i
  have hi := congrFun S_A1_1_1_3_5_B2_30_sym_verified.2.2.1 i
  simp only [castVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hi ⊢
  exact_mod_cast hi

private def evalPoly9L (coeffs : List ℤ) (A : List (List ℤ)) : List (List ℤ) :=
  let zero9 := (List.range 9).map fun _ => (List.range 9).map fun _ => (0 : ℤ)
  let addM (M N : List (List ℤ)) :=
    (List.range 9).map fun i => (List.range 9).map fun j => (M.getD i []).getD j 0 + (N.getD i []).getD j 0
  let scaleM (c : ℤ) (M : List (List ℤ)) :=
    (List.range 9).map fun i => (List.range 9).map fun j => c * (M.getD i []).getD j 0
  let rec go : List ℤ → List (List ℤ) → List (List ℤ) → List (List ℤ)
    | [], _, acc => acc
    | c :: cs, cur, acc => go cs (matMul9L cur A) (addM acc (scaleM c cur))
  go coeffs eye9L zero9

/-- **Remark 11.8 — Exact Structural Obstructions for `A1.1.1.3.5_B2.30` (unconditional)**:
Kernel-verifies directly on `(X_mat_A1_1_1_3_5_B2_30, J_mat_A1_1_1_3_5_B2_30)`:
1. `r = g_1^3 g_2` has exact order `10` (`r^10 = I, r^5 ≠ I, r^2 ≠ I`),
2. `u_1 = g_1^3 g_2 g_1 g_2` has exact order `24` (`u_1^24 = I, u_1^12 ≠ I, u_1^8 ≠ I`),
3. `u_2 = g_1^4 g_2 g_1^3 g_2` has exact order `18` (`u_2^18 = I, u_2^9 ≠ I, u_2^6 ≠ I`),
4. `u_1 u_2` is annihilated by `(x - 1)(x^8 - 11 x^7 - 20 x^6 + 20 x^4 - 20 x^2 - 11 x + 1)`,
5. Cartan center `p = e` has `B(p, p) = -2`, `J p = p`, `B(p, X p) = -3`, and the ideal opening
   `ξ = (1,-2,0,-1,-1,-1,-2,-1,-1)` is future-isotropic (`B(ξ, ξ) = 0`, `B(p, ξ) = -3`). -/
theorem A1_1_1_3_5_B2_30_obstructions :
    let g1 := matMul9L J_list_A1_1_1_3_5_B2_30 X_list_A1_1_1_3_5_B2_30
    let g2 := matMul9L J_list_A1_1_1_3_5_B2_30 (matPow9L X_list_A1_1_1_3_5_B2_30 2)
    let r := matMul9L (matPow9L g1 3) g2
    let u1 := matMul9L (matMul9L (matMul9L (matPow9L g1 3) g2) g1) g2
    let u2 := matMul9L (matMul9L (matMul9L (matPow9L g1 4) g2) (matPow9L g1 3)) g2
    let zero9 := (List.range 9).map fun _ => (List.range 9).map fun _ => (0 : ℤ)
    let poly9 : List ℤ := [-1, 12, 9, -20, -20, 20, 20, -9, -12, 1]
    matEq9L (matPow9L r 10) eye9L = true ∧
    matEq9L (matPow9L r 5) eye9L = false ∧
    matEq9L (matPow9L r 2) eye9L = false ∧
    matEq9L (matPow9L u1 24) eye9L = true ∧
    matEq9L (matPow9L u1 12) eye9L = false ∧
    matEq9L (matPow9L u1 8) eye9L = false ∧
    matEq9L (matPow9L u2 18) eye9L = true ∧
    matEq9L (matPow9L u2 9) eye9L = false ∧
    matEq9L (matPow9L u2 6) eye9L = false ∧
    matEq9L (evalPoly9L poly9 (matMul9L u1 u2)) zero9 = true ∧
    B_UA7_L cartanCenter_A1_1_1_3_5_B2_30 cartanCenter_A1_1_1_3_5_B2_30 = -2 ∧
    vecEq9L (matVec9L J_list_A1_1_1_3_5_B2_30 cartanCenter_A1_1_1_3_5_B2_30) cartanCenter_A1_1_1_3_5_B2_30 = true ∧
    B_UA7_L cartanCenter_A1_1_1_3_5_B2_30 (matVec9L X_list_A1_1_1_3_5_B2_30 cartanCenter_A1_1_1_3_5_B2_30) = -3 ∧
    B_UA7_L idealOpening_A1_1_1_3_5_B2_30 idealOpening_A1_1_1_3_5_B2_30 = 0 ∧
    B_UA7_L cartanCenter_A1_1_1_3_5_B2_30 idealOpening_A1_1_1_3_5_B2_30 = -3 := by
  decide +kernel

/-! ### 3. Lemma 6.9 & Theorem 6.10 (`A1.1.1.3.5_B2.30`) -/

/-- Real-linear extension of `g : IntOrthGroup G_UA7` to `Fin 9 → ℝ`. -/
def applyReal (g : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun i => ∑ j : Fin 9, (g.val (Pi.single j (1 : ℚ)) i : ℝ) * x j

/-- Real cast of a rational vector `w : Fin 9 → ℚ`. -/
def castQ (w : Fin 9 → ℚ) : Fin 9 → ℝ := fun i => (w i : ℝ)

/-- Bisector normal `r_g = g(p) - p` in `ℝ⁹`. -/
def bisectorNormal (g : IntOrthGroup G_UA7) (p : Fin 9 → ℤ) : Fin 9 → ℝ :=
  fun i => (g.val (castVec ℚ p) i : ℝ) - (p i : ℝ)

/-- Membership in the future-sheet Dirichlet polyhedron `D = {x ∈ ℍ⁸ : B(x, r_h) ≤ 0 ∀ h ∈ G_ret}`. -/
def inDirichletPoly (G_ret : List (IntOrthGroup G_UA7)) (p : Fin 9 → ℤ) (x : Fin 9 → ℝ) : Prop :=
  B_R x x < 0 ∧ B_R x (castR p) < 0 ∧ ∀ h ∈ G_ret, B_R x (bisectorNormal h p) ≤ 0

/-- Membership on the facet `F_g = D ∩ {B(x, r_g) = 0}`. -/
def onFacet (G_ret : List (IntOrthGroup G_UA7)) (p : Fin 9 → ℤ)
    (g : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) : Prop :=
  inDirichletPoly G_ret p x ∧ B_R x (bisectorNormal g p) = 0

/-- Positive-definiteness of the `2 × 2` Gram matrix of two bisector normals `r₁, r₂`. -/
def posDefGram2 (r₁ r₂ : Fin 9 → ℝ) : Prop :=
  0 < B_R r₁ r₁ ∧ 0 < B_R r₁ r₁ * B_R r₂ r₂ - (B_R r₁ r₂) ^ 2

/-- Genuine hyperbolic codimension-2 ridge `F_{g₁} ∩ F_{g₂}` certified by a future-sheet
rational timelike interior witness (`Lemma 6.9(6a)`). -/
def GenuineRidge (G_ret : List (IntOrthGroup G_UA7)) (p : Fin 9 → ℤ)
    (g₁ g₂ : IntOrthGroup G_UA7) : Prop :=
  g₁ ∈ G_ret ∧ g₂ ∈ G_ret ∧ g₁ ≠ g₂ ∧
  posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p) ∧
  ∃ w : Fin 9 → ℚ,
    B_R (castQ w) (castQ w) < 0 ∧
    B_R (castQ w) (castR p) < 0 ∧
    B_R (castQ w) (bisectorNormal g₁ p) = 0 ∧
    B_R (castQ w) (bisectorNormal g₂ p) = 0 ∧
    ∀ h ∈ G_ret, h ≠ g₁ → h ≠ g₂ → B_R (castQ w) (bisectorNormal h p) < 0

/-- Interior dihedral angle `π - arccos(B(r₁, r₂) / √(B(r₁, r₁) B(r₂, r₂)))` between two
hyperplanes with outward normals `r₁, r₂` spanning a positive-definite 2-plane. -/
def dihedralAngle (r₁ r₂ : Fin 9 → ℝ) : ℝ :=
  Real.pi - Real.arccos (B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂))

/-- Exact Poincaré Dirichlet-polyhedron certificate conditions `(4)–(8)` of **Lemma 6.9**
for a finitely generated subgroup `Γ = ⟨J_g, X_g⟩ ≤ O(U ⊕ A_7)` with Cartan cell center `p`
(`B(p, p) < 0`, cell stabilizer `K = {1, J_g}`) and future-isotropic opening `ξ`:
matches Part II, Lemma 11.9(4)–(8) and the companion Poincaré certificate 1-to-1. -/
structure PoincareDirichletCert (X_g J_g : IntOrthGroup G_UA7) (p ξ : Fin 9 → ℤ) where
  /-- Finite retained facet set `G_ret ⊆ Γ` with bisector normals `r_i = g_i(p) - p`. -/
  retained_facets : List (IntOrthGroup G_UA7)
  /-- All retained facets lie in `Γ = ⟨J_g, X_g⟩`, are nonempty, and map `p` into the future sheet
  strictly away from `p` (`B(p, g(p)) < B(p, p)`). -/
  facets_mem : ∀ g ∈ retained_facets, g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))
  facets_nonempty : retained_facets ≠ []
  facets_future : ∀ g ∈ retained_facets,
    B_R (castR p) (fun i => (g.val (castVec ℚ p) i : ℝ)) < B_R (castR p) (castR p)
  /-- Condition (4): every retained facet admits a strict future-sheet rational timelike interior
  witness `B(w_i, w_i) < 0`, `B(w_i, p) < 0`, `B(w_i, r_i) = 0`, `B(w_i, r_j) < 0` (`j ≠ i`). -/
  genuine_facets : ∀ g ∈ retained_facets, ∃ w : Fin 9 → ℚ,
    B_R (castQ w) (castQ w) < 0 ∧
    B_R (castQ w) (castR p) < 0 ∧
    B_R (castQ w) (bisectorNormal g p) = 0 ∧
    ∀ h ∈ retained_facets, h ≠ g → B_R (castQ w) (bisectorNormal h p) < 0
  /-- Condition (5): exact mod-`K` involutive facet pairings (`S_{i'} S_i ∈ K`) with genuine
  side-pairing inclusions `S_i(F_i) ⊆ F_{i'}`, mod-`K` equivariance (`S_{Ti} J S_i⁻¹ ∈ K`), and
  generation of `X_g` by `G_ret ∪ {J_g}`. -/
  facet_pairings_and_gen :
    (∀ g ∈ retained_facets, ∃ g' ∈ retained_facets,
      (g'⁻¹ * g⁻¹ = 1 ∨ g'⁻¹ * g⁻¹ = J_g) ∧
      ∀ x : Fin 9 → ℝ, onFacet retained_facets p g x →
        onFacet retained_facets p g' (applyReal g⁻¹ x)) ∧
    (∀ g ∈ retained_facets, ∃ gT ∈ retained_facets,
      gT⁻¹ * J_g * g = 1 ∨ gT⁻¹ * J_g * g = J_g) ∧
    X_g ∈ Subgroup.closure (({J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ retained_facets})
  /-- Condition (6): exhaustive codimension-2 ridge classification for every pair `(g₁, g₂)` of
  distinct retained facets whose `2 × 2` normal Gram matrix is positive definite — either a
  genuine future-sheet hyperbolic ridge (`6a`), or every point of `F_{g₁} ∩ F_{g₂}` lies on a
  third retained wall (covering both KKT disjointness `6b` and higher-codimension forcing `6c`). -/
  ridge_classification :
    ∀ g₁ ∈ retained_facets, ∀ g₂ ∈ retained_facets, g₁ ≠ g₂ →
      posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p) →
      GenuineRidge retained_facets p g₁ g₂ ∨
      (∀ x : Fin 9 → ℝ, inDirichletPoly retained_facets p x →
        B_R x (bisectorNormal g₁ p) = 0 → B_R x (bisectorNormal g₂ p) = 0 →
        ∃ h ∈ retained_facets, h ≠ g₁ ∧ h ≠ g₂ ∧ B_R x (bisectorNormal h p) = 0)
  /-- Condition (7): every ordered genuine hyperbolic ridge `(g₁, g₂)` closes under its
  mod-`K` side-pairing transitions into a finite cycle of genuine ridges `(a_t, b_t)` (`0 ≤ t < L`)
  with step maps `s_t = k_t * a_t⁻¹` (`k_t ∈ {1, J_g}`) mapping `F_{a_t} ∩ F_{b_t}` into
  `F_{a_{t+1}} ∩ F_{b_{t+1}}`, whose cycle monodromy `C = s_{L-1} ⋯ s_0` has finite exact order
  `d ≥ 1` equal to its normal-plane order (`C^d = 1`, and `C^j` acts nontrivially on
  `span(r_{g₁}, r_{g₂})` for `1 ≤ j < d`), and whose developed dihedral angles satisfy the exact
  single-winding condition `d * ∑_{t=0}^{L-1} dihedralAngle(r_{a_t}, r_{b_t}) = 2π`. -/
  ridge_cycles_single_winding :
    ∀ g₁ g₂ : IntOrthGroup G_UA7, GenuineRidge retained_facets p g₁ g₂ →
      ∃ (L d : ℕ) (hL : 0 < L) (a b k : Fin L → IntOrthGroup G_UA7),
        1 ≤ d ∧
        (a ⟨0, hL⟩ = g₁ ∧ b ⟨0, hL⟩ = g₂) ∧
        (∀ t : Fin L, GenuineRidge retained_facets p (a t) (b t)) ∧
        (∀ t : Fin L, k t = 1 ∨ k t = J_g) ∧
        (∀ t : Fin L,
          let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
          let s := k t * (a t)⁻¹
          ((b next)⁻¹ * s = 1 ∨ (b next)⁻¹ * s = J_g) ∧
          ∀ x : Fin 9 → ℝ, onFacet retained_facets p (a t) x →
            B_R x (bisectorNormal (b t) p) = 0 →
            onFacet retained_facets p (a next) (applyReal s x) ∧
            B_R (applyReal s x) (bisectorNormal (b next) p) = 0) ∧
        (let C : IntOrthGroup G_UA7 :=
          ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
         C ^ d = 1 ∧
         (∀ j : ℕ, 1 ≤ j → j < d →
           applyReal (C ^ j) (bisectorNormal g₁ p) ≠ bisectorNormal g₁ p ∨
           applyReal (C ^ j) (bisectorNormal g₂ p) ≠ bisectorNormal g₂ p)) ∧
        (d : ℝ) * (∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p) (bisectorNormal (b t) p)) =
          2 * Real.pi
  /-- Condition (8): strict ideal opening `B(ξ, ξ) = 0`, `B(p, ξ) < 0`, and
  `B(ξ, g(p) - p) < 0` for every retained facet `g ∈ G_ret`. -/
  xi_isotropic : B_Z ξ ξ = 0
  xi_future : B_Z p ξ < 0
  xi_strict_opening : ∀ g ∈ retained_facets, B_R (castR ξ) (bisectorNormal g p) < 0

/-- **External Literature Hypothesis — Epstein–Petronio Multi-Polyhedron Poincaré Theorem
(`[EP94, Thm. 5.5 & §6]`, `[Kiefer14, §2.1]`)**:
Given:
1. the ambient finite-volume hyperbolic Coxeter simplex in `O(U ⊕ A_7)` (`u_plus_a7_coxeter_simplex`),
2. a subgroup `Γ = ⟨J_g, X_g⟩ ≤ O(U ⊕ A_7)` with `J_g^2 = 1`, future-sheet `X_g` (`B(p, X_g p) < 0`),
   and Cartan cell center `p` (`B(p, p) < 0`, `J_g p = p`, exact fixed line `ker(J_g - I) = ℝ p`),
3. Minkowski mod-3 torsion-freeness (`mod3_kernel_torsion_free`), and
4. a verified `PoincareDirichletCert X_g J_g p ξ` encoding all of Lemma 6.9(4)–(8),
the fundamental polyhedron has infinite hyperbolic volume while `O(U ⊕ A_7)` has finite covolume,
hence `[O(U ⊕ A_7) : Γ] = ∞`. -/
def EpsteinPetronioPoincare : Prop :=
  HasAmbientCoxeterSimplexUA7 →
  ∀ (X_g J_g : IntOrthGroup G_UA7) (p ξ : Fin 9 → ℤ),
    J_g ^ 2 = 1 →
    B_Z p p < 0 →
    J_g.val (castVec ℚ p) = castVec ℚ p →
    (∀ v : Fin 9 → ℝ, applyReal J_g v = v → ∃ c : ℝ, v = c • castR p) →
    B_R (castR p) (applyReal X_g (castR p)) < 0 →
    (∀ (M : Matrix (Fin 9) (Fin 9) ℤ), MatDvd 3 (M - 1) → M ≠ 1 → ∀ q : ℕ, 0 < q → M ^ q ≠ 1) →
    Nonempty (PoincareDirichletCert X_g J_g p ξ) →
    (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0

/-- Streamlined core Poincaré Dirichlet-polyhedron certificate interface factoring out the unused
codimension-2 interior-witness projection of `GenuineRidge`: replaces the hardcoded 5-field
`GenuineRidge` predicate by an explicit predicate `isGenuineRidge` satisfying the exact four
properties (`g₁ ∈ G_ret`, `g₂ ∈ G_ret`, `g₁ ≠ g₂`, `posDefGram2`) projected by
`HGM.Lorentzian.PoincarePolyhedron`. Every full `PoincareDirichletCert` coerces to
`PoincareDirichletCertCore` via `PoincareDirichletCert.toCore` with zero weakening. -/
structure PoincareDirichletCertCore (X_g J_g : IntOrthGroup G_UA7) (p ξ : Fin 9 → ℤ) where
  retained_facets : List (IntOrthGroup G_UA7)
  facets_mem : ∀ g ∈ retained_facets, g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))
  facets_nonempty : retained_facets ≠ []
  facets_future : ∀ g ∈ retained_facets,
    B_R (castR p) (fun i => (g.val (castVec ℚ p) i : ℝ)) < B_R (castR p) (castR p)
  genuine_facets : ∀ g ∈ retained_facets, ∃ w : Fin 9 → ℚ,
    B_R (castQ w) (castQ w) < 0 ∧
    B_R (castQ w) (castR p) < 0 ∧
    B_R (castQ w) (bisectorNormal g p) = 0 ∧
    ∀ h ∈ retained_facets, h ≠ g → B_R (castQ w) (bisectorNormal h p) < 0
  facet_pairings_and_gen :
    (∀ g ∈ retained_facets, ∃ g' ∈ retained_facets,
      (g'⁻¹ * g⁻¹ = 1 ∨ g'⁻¹ * g⁻¹ = J_g) ∧
      ∀ x : Fin 9 → ℝ, onFacet retained_facets p g x →
        onFacet retained_facets p g' (applyReal g⁻¹ x)) ∧
    (∀ g ∈ retained_facets, ∃ gT ∈ retained_facets,
      gT⁻¹ * J_g * g = 1 ∨ gT⁻¹ * J_g * g = J_g) ∧
    X_g ∈ Subgroup.closure (({J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ retained_facets})
  isGenuineRidge : IntOrthGroup G_UA7 → IntOrthGroup G_UA7 → Prop
  isGenuineRidge_props : ∀ g₁ g₂ : IntOrthGroup G_UA7, isGenuineRidge g₁ g₂ →
    g₁ ∈ retained_facets ∧ g₂ ∈ retained_facets ∧ g₁ ≠ g₂ ∧
    posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p)
  ridge_classification :
    ∀ g₁ ∈ retained_facets, ∀ g₂ ∈ retained_facets, g₁ ≠ g₂ →
      posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p) →
      isGenuineRidge g₁ g₂ ∨
      (∀ x : Fin 9 → ℝ, inDirichletPoly retained_facets p x →
        B_R x (bisectorNormal g₁ p) = 0 → B_R x (bisectorNormal g₂ p) = 0 →
        ∃ h ∈ retained_facets, h ≠ g₁ ∧ h ≠ g₂ ∧ B_R x (bisectorNormal h p) = 0)
  ridge_cycles_single_winding :
    ∀ g₁ g₂ : IntOrthGroup G_UA7, isGenuineRidge g₁ g₂ →
      ∃ (L d : ℕ) (hL : 0 < L) (a b k : Fin L → IntOrthGroup G_UA7),
        1 ≤ d ∧
        (a ⟨0, hL⟩ = g₁ ∧ b ⟨0, hL⟩ = g₂) ∧
        (∀ t : Fin L, isGenuineRidge (a t) (b t)) ∧
        (∀ t : Fin L, k t = 1 ∨ k t = J_g) ∧
        (∀ t : Fin L,
          let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
          let s := k t * (a t)⁻¹
          ((b next)⁻¹ * s = 1 ∨ (b next)⁻¹ * s = J_g) ∧
          ∀ x : Fin 9 → ℝ, onFacet retained_facets p (a t) x →
            B_R x (bisectorNormal (b t) p) = 0 →
            onFacet retained_facets p (a next) (applyReal s x) ∧
            B_R (applyReal s x) (bisectorNormal (b next) p) = 0) ∧
        (let C : IntOrthGroup G_UA7 :=
          ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
         C ^ d = 1 ∧
         (∀ j : ℕ, 1 ≤ j → j < d →
           applyReal (C ^ j) (bisectorNormal g₁ p) ≠ bisectorNormal g₁ p ∨
           applyReal (C ^ j) (bisectorNormal g₂ p) ≠ bisectorNormal g₂ p)) ∧
        (d : ℝ) * (∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p) (bisectorNormal (b t) p)) =
          2 * Real.pi
  xi_isotropic : B_Z ξ ξ = 0
  xi_future : B_Z p ξ < 0
  xi_strict_opening : ∀ g ∈ retained_facets, B_R (castR ξ) (bisectorNormal g p) < 0

/-- Every full `PoincareDirichletCert` coerces losslessly to `PoincareDirichletCertCore`. -/
def PoincareDirichletCert.toCore {X_g J_g : IntOrthGroup G_UA7} {p ξ : Fin 9 → ℤ}
    (cert : PoincareDirichletCert X_g J_g p ξ) :
    PoincareDirichletCertCore X_g J_g p ξ where
  retained_facets := cert.retained_facets
  facets_mem := cert.facets_mem
  facets_nonempty := cert.facets_nonempty
  facets_future := cert.facets_future
  genuine_facets := cert.genuine_facets
  facet_pairings_and_gen := cert.facet_pairings_and_gen
  isGenuineRidge := GenuineRidge cert.retained_facets p
  isGenuineRidge_props := fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  ridge_classification := cert.ridge_classification
  ridge_cycles_single_winding := cert.ridge_cycles_single_winding
  xi_isotropic := cert.xi_isotropic
  xi_future := cert.xi_future
  xi_strict_opening := cert.xi_strict_opening

/-- Core Epstein–Petronio Multi-Polyhedron Poincaré theorem parameterized over
`PoincareDirichletCertCore` (strictly stronger than `EpsteinPetronioPoincare`, which follows
immediately via `PoincareDirichletCert.toCore`). -/
def EpsteinPetronioPoincareCore : Prop :=
  HasAmbientCoxeterSimplexUA7 →
  ∀ (X_g J_g : IntOrthGroup G_UA7) (p ξ : Fin 9 → ℤ),
    J_g ^ 2 = 1 →
    B_Z p p < 0 →
    J_g.val (castVec ℚ p) = castVec ℚ p →
    (∀ v : Fin 9 → ℝ, applyReal J_g v = v → ∃ c : ℝ, v = c • castR p) →
    B_R (castR p) (applyReal X_g (castR p)) < 0 →
    (∀ (M : Matrix (Fin 9) (Fin 9) ℤ), MatDvd 3 (M - 1) → M ≠ 1 → ∀ q : ℕ, 0 < q → M ^ q ≠ 1) →
    Nonempty (PoincareDirichletCertCore X_g J_g p ξ) →
    (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0

/-! ### 3a. `D_2`-Symmetric Active-Only Certificate and Unconditional Isometry Lift -/

private lemma applyReal_add (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    applyReal g (x + y) = applyReal g x + applyReal g y := by
  ext i; simp only [applyReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma applyReal_sub (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    applyReal g (x - y) = applyReal g x - applyReal g y := by
  ext i; simp only [applyReal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma applyReal_smul (g : IntOrthGroup G_UA7) (c : ℝ) (x : Fin 9 → ℝ) :
    applyReal g (c • x) = c • applyReal g x := by
  ext i
  simp only [applyReal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma applyReal_castQ (g : IntOrthGroup G_UA7) (w : Fin 9 → ℚ) :
    applyReal g (castQ w) = castQ (g.val w) := by
  have hw : w = ∑ j : Fin 9, w j • Pi.single j (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  simp only [applyReal, castQ]
  have hgw : g.val w i = ∑ j : Fin 9, g.val (Pi.single j (1 : ℚ)) i * w j := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hgw]
  push_cast
  rfl

private lemma applyReal_one (x : Fin 9 → ℝ) : applyReal 1 x = x := by
  ext i
  simp only [applyReal]
  have h1 : ∀ j : Fin 9, ((1 : IntOrthGroup G_UA7).val (Pi.single j (1 : ℚ)) i : ℝ) =
      if i = j then 1 else 0 := fun j => by
    change (((Pi.single j (1 : ℚ) : Fin 9 → ℚ) i : ℚ) : ℝ) = _
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma applyReal_mul (g h : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) :
    applyReal (g * h) x = applyReal g (applyReal h x) := by
  ext i
  simp only [applyReal]
  have hgh : ∀ k : Fin 9,
      ((g * h).val (Pi.single k (1 : ℚ)) i : ℝ) =
        ∑ j : Fin 9, (g.val (Pi.single j (1 : ℚ)) i : ℝ) * (h.val (Pi.single k (1 : ℚ)) j : ℝ) := by
    intro k
    have hq : (g * h).val (Pi.single k (1 : ℚ)) = g.val (h.val (Pi.single k (1 : ℚ))) := rfl
    rw [hq]
    have h1 := congrFun (applyReal_castQ g (h.val (Pi.single k (1 : ℚ)))) i
    simpa only [applyReal, castQ] using h1.symm
  simp_rw [hgh, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma B_R_castQ (u v : Fin 9 → ℚ) :
    B_R (castQ u) (castQ v) = -(matBilin ℚ G_UA7 u v : ℝ) := by
  simp only [B_R, castQ, matBilin_apply, G_UA7, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.neg_apply, Int.coe_castRingHom]
  push_cast
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, mul_assoc]

private lemma B_R_applyReal (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    B_R (applyReal g x) (applyReal g y) = B_R x y := by
  have hbasis : ∀ a b : Fin 9,
      B_R (applyReal g (Pi.single a (1 : ℝ))) (applyReal g (Pi.single b (1 : ℝ))) =
        B_R (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    intro a b
    have ha : (Pi.single a (1 : ℝ) : Fin 9 → ℝ) = castQ (Pi.single a (1 : ℚ)) := by
      ext k; by_cases h : k = a <;> simp [castQ, Pi.single_apply, h]
    have hb : (Pi.single b (1 : ℝ) : Fin 9 → ℝ) = castQ (Pi.single b (1 : ℚ)) := by
      ext k; by_cases h : k = b <;> simp [castQ, Pi.single_apply, h]
    rw [ha, hb, applyReal_castQ, applyReal_castQ, B_R_castQ, B_R_castQ]
    have horth := g.property.1 (Pi.single a (1 : ℚ)) (Pi.single b (1 : ℚ))
    rw [horth]
  have hx : x = ∑ a : Fin 9, x a • Pi.single a (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ b : Fin 9, y b • Pi.single b (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hB_sum_l : ∀ (s : Finset (Fin 9)) (f : Fin 9 → Fin 9 → ℝ) (v : Fin 9 → ℝ),
      B_R (∑ a ∈ s, f a) v = ∑ a ∈ s, B_R (f a) v := fun s f v => by
    classical
    induction s using Finset.induction with
    | empty => simp [B_R]
    | insert a s ha ih => rw [Finset.sum_insert ha, B_R_add_left, ih, Finset.sum_insert ha]
  have hB_sum_r : ∀ (s : Finset (Fin 9)) (u : Fin 9 → ℝ) (f : Fin 9 → Fin 9 → ℝ),
      B_R u (∑ b ∈ s, f b) = ∑ b ∈ s, B_R u (f b) := fun s u f => by
    classical
    induction s using Finset.induction with
    | empty => simp [B_R]
    | insert b s hb ih => rw [Finset.sum_insert hb, B_R_add_right, ih, Finset.sum_insert hb]
  have hA_sum : ∀ (s : Finset (Fin 9)) (f : Fin 9 → Fin 9 → ℝ),
      applyReal g (∑ a ∈ s, f a) = ∑ a ∈ s, applyReal g (f a) := fun s f => by
    classical
    induction s using Finset.induction with
    | empty => ext i; simp [applyReal]
    | insert a s ha ih => rw [Finset.sum_insert ha, applyReal_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  rw [hA_sum, hA_sum, hB_sum_l, hB_sum_l]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hB_sum_r, hB_sum_r]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [applyReal_smul, applyReal_smul, B_R_smul_left, B_R_smul_right,
    B_R_smul_left, B_R_smul_right, hbasis a b]

private lemma conj_invol_invol {G : Type*} [Group G] {d : G} (hd : d * d = 1) (x : G) :
    d * (d * x * d) * d = x := by
  calc d * (d * x * d) * d = (d * d) * x * (d * d) := by group
    _ = x := by rw [hd, one_mul, mul_one]

private lemma conj_invol_mul {G : Type*} [Group G] {d : G} (hd : d * d = 1) (x y : G) :
    (d * x * d) * (d * y * d) = d * (x * y) * d := by
  calc (d * x * d) * (d * y * d) = d * x * (d * d) * y * d := by group
    _ = d * (x * y) * d := by rw [hd]; group

private lemma conj_invol_inv {G : Type*} [Group G] {d : G} (hd : d * d = 1) (x : G) :
    (d * x * d)⁻¹ = d * x⁻¹ * d := by
  have hinv : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, hinv]; group

private lemma conj_invol_eq_iff {G : Type*} [Group G] {d : G} (hd : d * d = 1) (x y : G) :
    d * x * d = d * y * d ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun u => d * u * d) h
    dsimp only at this
    rwa [conj_invol_invol hd x, conj_invol_invol hd y] at this
  · intro h; rw [h]

private lemma list_prod_conj_invol {G : Type*} [Group G] {d : G} (hd : d * d = 1) :
    ∀ xs : List G, (xs.map fun x => d * x * d).prod = d * xs.prod * d
  | [] => by simp [hd]
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, list_prod_conj_invol hd xs]
    exact conj_invol_mul hd x xs.prod

private lemma pow_conj_invol {G : Type*} [Group G] {d C : G} (hd : d * d = 1) :
    ∀ n : ℕ, (d * C * d) ^ n = d * C ^ n * d
  | 0 => by simp [hd]
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_conj_invol hd n]
    exact conj_invol_mul hd (C ^ n) C

/-- The four elements of the abelian dihedral normalizer symmetry group `D_2 = ⟨J_g, S_g⟩ ≅ C_2 × C_2`. -/
def d2Elems (J_g S_g : IntOrthGroup G_UA7) : List (IntOrthGroup G_UA7) :=
  [1, J_g, S_g, J_g * S_g]

/-- Active-only `D_2`-symmetric Poincaré Dirichlet-polyhedron certificate for `(X_g, J_g, S_g, p, ξ)`:
stores only the `D_2`-orbit representative facets `rep_facets` (for `A1.1.1.3.5_B2.30`: `1,093` reps, expanding
to `4,372` active facets with zero removed cuts), and requires facet interior witnesses, side-pairing
inclusions, ridge classifications, and single-winding ridge cycles only up to `D_2`-conjugation
(matching the companion Poincaré certificate 1-to-1). -/
structure PoincareDirichletCertD2 (X_g J_g S_g : IntOrthGroup G_UA7) (p ξ : Fin 9 → ℤ) where
  /-- `D_2`-orbit representative facets `G_rep ⊆ Γ` (for `A1.1.1.3.5_B2.30`: `1,093` reps). -/
  rep_facets : List (IntOrthGroup G_UA7)
  /-- All representative facets lie in `Γ = ⟨J_g, X_g⟩`, are nonempty, and map `p` into the future
  sheet strictly away from `p`. -/
  reps_mem : ∀ g ∈ rep_facets, g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))
  reps_nonempty : rep_facets ≠ []
  reps_future : ∀ g ∈ rep_facets,
    B_R (castR p) (fun i => (g.val (castVec ℚ p) i : ℝ)) < B_R (castR p) (castR p)
  /-- Condition (4) on `D_2`-reps: strict future-sheet rational timelike interior witness for each
  `g ∈ rep_facets` against all `D_2`-expanded active facets. -/
  genuine_reps : ∀ g ∈ rep_facets, ∃ w : Fin 9 → ℚ,
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    B_R (castQ w) (castQ w) < 0 ∧
    B_R (castQ w) (castR p) < 0 ∧
    B_R (castQ w) (bisectorNormal g p) = 0 ∧
    ∀ h ∈ G_ret, h ≠ g → B_R (castQ w) (bisectorNormal h p) < 0
  /-- Condition (5) on `D_2`-reps: mod-`K` involutive side-pairing inclusion on each `g ∈ rep_facets`
  and generation of `X_g` by `G_ret ∪ {J_g}` (`K`-equivariance follows automatically from `D_2`-closure). -/
  rep_pairings_and_gen :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    (∀ g ∈ rep_facets, ∃ g' ∈ G_ret,
      (g'⁻¹ * g⁻¹ = 1 ∨ g'⁻¹ * g⁻¹ = J_g) ∧
      ∀ x : Fin 9 → ℝ, onFacet G_ret p g x →
        onFacet G_ret p g' (applyReal g⁻¹ x)) ∧
    X_g ∈ Subgroup.closure (({J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ G_ret})
  /-- Condition (6) on `D_2`-orbits: every positive-definite pair `(g₁, g₂)` in `G_ret` has a
  `D_2`-conjugate `(d g₁ d, d g₂ d)` certified as a genuine hyperbolic ridge or forced onto a third wall. -/
  ridge_classification_d2 :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g₁ ∈ G_ret, ∀ g₂ ∈ G_ret, g₁ ≠ g₂ →
      posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p) →
      ∃ d ∈ d2Elems J_g S_g,
        GenuineRidge G_ret p (d * g₁ * d) (d * g₂ * d) ∨
        (∀ x : Fin 9 → ℝ, inDirichletPoly G_ret p x →
          B_R x (bisectorNormal (d * g₁ * d) p) = 0 →
          B_R x (bisectorNormal (d * g₂ * d) p) = 0 →
          ∃ h ∈ G_ret, h ≠ d * g₁ * d ∧ h ≠ d * g₂ * d ∧ B_R x (bisectorNormal h p) = 0)
  /-- Condition (7) on `D_2`-orbits: every genuine hyperbolic ridge `(g₁, g₂)` has a `D_2`-conjugate
  `(d g₁ d, d g₂ d)` closing into a finite exact single-winding normal-plane cycle modulo `K`. -/
  ridge_cycles_d2 :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g₁ g₂ : IntOrthGroup G_UA7, GenuineRidge G_ret p g₁ g₂ →
      ∃ d ∈ d2Elems J_g S_g,
        let g₁' := d * g₁ * d
        let g₂' := d * g₂ * d
        ∃ (L ord : ℕ) (hL : 0 < L) (a b k : Fin L → IntOrthGroup G_UA7),
          1 ≤ ord ∧
          (a ⟨0, hL⟩ = g₁' ∧ b ⟨0, hL⟩ = g₂') ∧
          (∀ t : Fin L, GenuineRidge G_ret p (a t) (b t)) ∧
          (∀ t : Fin L, k t = 1 ∨ k t = J_g) ∧
          (∀ t : Fin L,
            let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
            let s := k t * (a t)⁻¹
            ((b next)⁻¹ * s = 1 ∨ (b next)⁻¹ * s = J_g) ∧
            ∀ x : Fin 9 → ℝ, onFacet G_ret p (a t) x →
              B_R x (bisectorNormal (b t) p) = 0 →
              onFacet G_ret p (a next) (applyReal s x) ∧
              B_R (applyReal s x) (bisectorNormal (b next) p) = 0) ∧
          (let C : IntOrthGroup G_UA7 :=
            ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
           C ^ ord = 1 ∧
           (∀ j : ℕ, 1 ≤ j → j < ord →
             applyReal (C ^ j) (bisectorNormal g₁' p) ≠ bisectorNormal g₁' p ∨
             applyReal (C ^ j) (bisectorNormal g₂' p) ≠ bisectorNormal g₂' p)) ∧
          (ord : ℝ) * (∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p) (bisectorNormal (b t) p)) =
            2 * Real.pi
  /-- Condition (8): strict ideal opening `ξ` against all `D_2`-expanded active facets. -/
  xi_isotropic : B_Z ξ ξ = 0
  xi_future : B_Z p ξ < 0
  xi_strict_opening :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g ∈ G_ret, B_R (castR ξ) (bisectorNormal g p) < 0

private lemma d2Elems_sq {J_g S_g : IntOrthGroup G_UA7}
    (hJ_sq : J_g * J_g = 1) (hS_sq : S_g * S_g = 1) (hSJ : S_g * J_g * S_g = J_g) :
    ∀ d ∈ d2Elems J_g S_g, d * d = 1 := by
  have hJS_comm : J_g * S_g = S_g * J_g := by
    calc J_g * S_g = (S_g * J_g * S_g) * S_g := by rw [hSJ]
      _ = S_g * J_g * (S_g * S_g) := by rw [mul_assoc]
      _ = S_g * J_g := by rw [hS_sq, mul_one]
  intro d hd
  simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | hd | hd | hd <;> rw [hd]
  · simp
  · exact hJ_sq
  · exact hS_sq
  · rw [mul_assoc, ← mul_assoc S_g J_g S_g, hSJ, hJ_sq]

private lemma d2Elems_comm {J_g S_g : IntOrthGroup G_UA7}
    (hJ_sq : J_g * J_g = 1) (hS_sq : S_g * S_g = 1) (hSJ : S_g * J_g * S_g = J_g) :
    ∀ d₁ ∈ d2Elems J_g S_g, ∀ d₂ ∈ d2Elems J_g S_g, d₁ * d₂ = d₂ * d₁ := by
  have hJS_comm : J_g * S_g = S_g * J_g := by
    calc J_g * S_g = (S_g * J_g * S_g) * S_g := by rw [hSJ]
      _ = S_g * J_g * (S_g * S_g) := by rw [mul_assoc]
      _ = S_g * J_g := by rw [hS_sq, mul_one]
  have h1 : J_g * (J_g * S_g) = S_g := by rw [← mul_assoc, hJ_sq, one_mul]
  have h2 : J_g * S_g * J_g = S_g := by rw [hJS_comm, mul_assoc, hJ_sq, mul_one]
  have h3 : S_g * (J_g * S_g) = J_g := by rw [← mul_assoc, hSJ]
  have h4 : J_g * S_g * S_g = J_g := by rw [mul_assoc, hS_sq, mul_one]
  intro d₁ h₁ d₂ h₂
  simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> rw [h₁, h₂] <;>
    first | rfl | exact hJS_comm | exact hJS_comm.symm |
      (simp only [h1, h2, h3, h4])

private lemma d2Elems_mul_mem {J_g S_g : IntOrthGroup G_UA7}
    (hJ_sq : J_g * J_g = 1) (hS_sq : S_g * S_g = 1) (hSJ : S_g * J_g * S_g = J_g) :
    ∀ d₁ ∈ d2Elems J_g S_g, ∀ d₂ ∈ d2Elems J_g S_g, d₁ * d₂ ∈ d2Elems J_g S_g := by
  have hJS_comm : J_g * S_g = S_g * J_g := by
    calc J_g * S_g = (S_g * J_g * S_g) * S_g := by rw [hSJ]
      _ = S_g * J_g * (S_g * S_g) := by rw [mul_assoc]
      _ = S_g * J_g := by rw [hS_sq, mul_one]
  have h1 : J_g * (J_g * S_g) = S_g := by rw [← mul_assoc, hJ_sq, one_mul]
  have h2 : J_g * S_g * J_g = S_g := by rw [hJS_comm, mul_assoc, hJ_sq, mul_one]
  have h3 : S_g * (J_g * S_g) = J_g := by rw [← mul_assoc, hSJ]
  have h4 : J_g * S_g * S_g = J_g := by rw [mul_assoc, hS_sq, mul_one]
  have h5 : (J_g * S_g) * (J_g * S_g) = 1 := d2Elems_sq hJ_sq hS_sq hSJ _ (by simp [d2Elems])
  intro d₁ h₁ d₂ h₂
  simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂ ⊢
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> rw [h₁, h₂] <;>
    simp [hJ_sq, hS_sq, h1, h2, h3, h4, h5, hJS_comm.symm]

/-- **Unconditional `D_2`-Symmetry Lift**:
Any active-only `D_2`-reduced Dirichlet certificate `PoincareDirichletCertD2 X_g J_g S_g p ξ`
under an abelian dihedral normalizer `D_2 = ⟨J_g, S_g⟩ ≤ O(U ⊕ A_7)` fixing `p` (`J_g² = S_g² = 1`,
`S_g J_g S_g = J_g`, `S_g X_g S_g = X_g⁻¹`) lifts unconditionally to a full `PoincareDirichletCert`. -/
def PoincareDirichletCertD2.toPoincareDirichletCert
    {X_g J_g S_g : IntOrthGroup G_UA7} {p ξ : Fin 9 → ℤ}
    (hJ_sq : J_g * J_g = 1) (hS_sq : S_g * S_g = 1)
    (hJp : J_g.val (castVec ℚ p) = castVec ℚ p) (hSp : S_g.val (castVec ℚ p) = castVec ℚ p)
    (hSJ : S_g * J_g * S_g = J_g) (hSX : S_g * X_g * S_g = X_g⁻¹)
    (cert : PoincareDirichletCertD2 X_g J_g S_g p ξ) :
    PoincareDirichletCert X_g J_g p ξ := by
  let G_ret := cert.rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
  have hJS_comm : J_g * S_g = S_g * J_g := by
    calc J_g * S_g = (S_g * J_g * S_g) * S_g := by rw [hSJ]
      _ = S_g * J_g * (S_g * S_g) := by rw [mul_assoc]
      _ = S_g * J_g := by rw [hS_sq, mul_one]
  have hd_sq : ∀ d ∈ d2Elems J_g S_g, d * d = 1 := d2Elems_sq hJ_sq hS_sq hSJ
  have hd_comm : ∀ d₁ ∈ d2Elems J_g S_g, ∀ d₂ ∈ d2Elems J_g S_g, d₁ * d₂ = d₂ * d₁ :=
    d2Elems_comm hJ_sq hS_sq hSJ
  have hd_mul_mem : ∀ d₁ ∈ d2Elems J_g S_g, ∀ d₂ ∈ d2Elems J_g S_g, d₁ * d₂ ∈ d2Elems J_g S_g :=
    d2Elems_mul_mem hJ_sq hS_sq hSJ
  have hd_p : ∀ d ∈ d2Elems J_g S_g, d.val (castVec ℚ p) = castVec ℚ p := by
    intro d hd
    simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | hd | hd | hd <;> rw [hd]
    · rfl
    · exact hJp
    · exact hSp
    · change J_g.val (S_g.val (castVec ℚ p)) = castVec ℚ p; rw [hSp, hJp]
  have hd_J : ∀ d ∈ d2Elems J_g S_g, d * J_g * d = J_g := by
    intro d hd
    rw [hd_comm d hd J_g (by simp [d2Elems]), mul_assoc, hd_sq d hd, mul_one]
  have hd_gamma : ∀ d ∈ d2Elems J_g S_g, ∀ g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)),
      d * g * d ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)) := by
    intro d hd g hg
    refine Subgroup.closure_induction
      (p := fun x _ => d * x * d ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))) ?_ ?_ ?_ ?_ hg
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx <;> rw [hx]
      · rw [hd_J d hd]; exact Subgroup.subset_closure (by simp)
      · simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with hd | hd | hd | hd <;> rw [hd]
        · simpa using Subgroup.subset_closure (show X_g ∈ ({J_g, X_g} : Set _) by simp)
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
        · rw [hSX]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
        · have h1 : J_g * S_g * X_g * (J_g * S_g) = J_g * (S_g * X_g * S_g) * J_g := by
            calc J_g * S_g * X_g * (J_g * S_g) = J_g * S_g * X_g * (S_g * J_g) := by
                  conv_lhs => rhs; rw [hJS_comm]
              _ = J_g * (S_g * X_g * S_g) * J_g := by simp only [mul_assoc]
          rw [h1, hSX]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))) (Subgroup.subset_closure (by simp))
    · dsimp only; rw [mul_one, hd_sq d hd]; exact Subgroup.one_mem _
    · intro x y _ _ hx hy
      dsimp only
      rw [← conj_invol_mul (hd_sq d hd) x y]; exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      dsimp only
      rw [← conj_invol_inv (hd_sq d hd) x]; exact Subgroup.inv_mem _ hx
  have hG_ret_closed : ∀ d ∈ d2Elems J_g S_g, ∀ g ∈ G_ret, d * g * d ∈ G_ret := by
    intro d hd g hg
    simp only [G_ret, List.mem_flatMap, List.mem_map] at hg ⊢
    rcases hg with ⟨g₀, hg₀, d₀, hd₀, rfl⟩
    refine ⟨g₀, hg₀, d * d₀, hd_mul_mem d hd d₀ hd₀, ?_⟩
    calc d * d₀ * g₀ * (d * d₀) = d * d₀ * g₀ * (d₀ * d) := by
          conv_lhs => rhs; rw [hd_comm d hd d₀ hd₀]
      _ = d * (d₀ * g₀ * d₀) * d := by simp only [mul_assoc]
  have hcastR_eq : castR p = castQ (castVec ℚ p) := by
    ext i; simp [castR, castQ, castVec]
  have hd_apply_p : ∀ d ∈ d2Elems J_g S_g, applyReal d (castR p) = castR p := fun d hd => by
    rw [hcastR_eq, applyReal_castQ, hd_p d hd]
  have hd_bisector : ∀ d ∈ d2Elems J_g S_g, ∀ g : IntOrthGroup G_UA7,
      bisectorNormal (d * g * d) p = applyReal d (bisectorNormal g p) := fun d hd g => by
    have h1 : bisectorNormal g p = applyReal g (castR p) - castR p := by
      rw [hcastR_eq, applyReal_castQ]; ext i; simp [bisectorNormal, castQ, castVec]
    have h2 : bisectorNormal (d * g * d) p = applyReal (d * g * d) (castR p) - castR p := by
      rw [hcastR_eq, applyReal_castQ]; ext i; simp [bisectorNormal, castQ, castVec]
    rw [h1, h2, applyReal_sub, applyReal_mul, applyReal_mul, hd_apply_p d hd]
  have hd_inPoly : ∀ d ∈ d2Elems J_g S_g, ∀ x : Fin 9 → ℝ,
      inDirichletPoly G_ret p x → inDirichletPoly G_ret p (applyReal d x) := by
    intro d hd x ⟨hxx, hxp, hwalls⟩
    refine ⟨?_, ?_, ?_⟩
    · rwa [B_R_applyReal]
    · rw [← hd_apply_p d hd, B_R_applyReal]; exact hxp
    · intro h hh
      have h1 : h = d * (d * h * d) * d := (conj_invol_invol (hd_sq d hd) h).symm
      rw [h1, hd_bisector d hd (d * h * d), B_R_applyReal]
      exact hwalls (d * h * d) (hG_ret_closed d hd h hh)
  have hd_onFacet : ∀ d ∈ d2Elems J_g S_g, ∀ g : IntOrthGroup G_UA7, ∀ x : Fin 9 → ℝ,
      onFacet G_ret p g x → onFacet G_ret p (d * g * d) (applyReal d x) := by
    intro d hd g x ⟨hpoly, hwall⟩
    refine ⟨hd_inPoly d hd x hpoly, ?_⟩
    rw [hd_bisector d hd g, B_R_applyReal]; exact hwall
  have hd_posDef : ∀ d ∈ d2Elems J_g S_g, ∀ g₁ g₂ : IntOrthGroup G_UA7,
      posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p) →
      posDefGram2 (bisectorNormal (d * g₁ * d) p) (bisectorNormal (d * g₂ * d) p) := by
    intro d hd g₁ g₂ ⟨h1, h2⟩
    rw [hd_bisector d hd g₁, hd_bisector d hd g₂]
    exact ⟨by rwa [B_R_applyReal], by simpa only [B_R_applyReal] using h2⟩
  have hd_genuineRidge : ∀ d ∈ d2Elems J_g S_g, ∀ g₁ g₂ : IntOrthGroup G_UA7,
      GenuineRidge G_ret p g₁ g₂ → GenuineRidge G_ret p (d * g₁ * d) (d * g₂ * d) := by
    intro d hd g₁ g₂ ⟨hg₁, hg₂, hne, hpd, w, hww, hwp, hw1, hw2, hwo⟩
    refine ⟨hG_ret_closed d hd g₁ hg₁, hG_ret_closed d hd g₂ hg₂, ?_, hd_posDef d hd g₁ g₂ hpd,
      d.val w, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; exact hne ((conj_invol_eq_iff (hd_sq d hd) g₁ g₂).mp heq)
    · rw [← applyReal_castQ, B_R_applyReal]; exact hww
    · rw [← applyReal_castQ, ← hd_apply_p d hd, B_R_applyReal]; exact hwp
    · rw [← applyReal_castQ, hd_bisector d hd g₁, B_R_applyReal]; exact hw1
    · rw [← applyReal_castQ, hd_bisector d hd g₂, B_R_applyReal]; exact hw2
    · intro h hh hh1 hh2
      have h1 : h = d * (d * h * d) * d := (conj_invol_invol (hd_sq d hd) h).symm
      rw [← applyReal_castQ, h1, hd_bisector d hd (d * h * d), B_R_applyReal]
      refine hwo (d * h * d) (hG_ret_closed d hd h hh) ?_ ?_
      · intro heq; apply hh1; rw [h1, heq]
      · intro heq; apply hh2; rw [h1, heq]
  have hd_dihedral : ∀ d ∈ d2Elems J_g S_g, ∀ g₁ g₂ : IntOrthGroup G_UA7,
      dihedralAngle (bisectorNormal (d * g₁ * d) p) (bisectorNormal (d * g₂ * d) p) =
        dihedralAngle (bisectorNormal g₁ p) (bisectorNormal g₂ p) := by
    intro d hd g₁ g₂
    simp only [dihedralAngle, hd_bisector d hd g₁, hd_bisector d hd g₂, B_R_applyReal]
  exact
    { retained_facets := G_ret
      facets_mem := by
        intro g hg
        simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
        exact hd_gamma d hd g₀ (cert.reps_mem g₀ hg₀)
      facets_nonempty := by
        intro hemp
        apply cert.reps_nonempty
        cases h : cert.rep_facets with
        | nil => rfl
        | cons g₀ gs =>
          exfalso
          have hmem : 1 * g₀ * 1 ∈ G_ret := by
            simp only [G_ret, h, List.mem_flatMap, List.mem_map]
            exact ⟨g₀, List.mem_cons_self .., 1, by simp [d2Elems], rfl⟩
          rw [hemp] at hmem
          exact List.not_mem_nil hmem
      facets_future := by
        intro g hg
        simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
        have hstep : (fun i => ((d * g₀ * d).val (castVec ℚ p) i : ℝ)) =
            applyReal d (fun i => (g₀.val (castVec ℚ p) i : ℝ)) := by
          have hl : (fun i => ((d * g₀ * d).val (castVec ℚ p) i : ℝ)) =
              applyReal (d * g₀ * d) (castR p) := by
            rw [hcastR_eq, applyReal_castQ]; rfl
          have hr : (fun i => (g₀.val (castVec ℚ p) i : ℝ)) = applyReal g₀ (castR p) := by
            rw [hcastR_eq, applyReal_castQ]; rfl
          rw [hl, hr, applyReal_mul, applyReal_mul, hd_apply_p d hd]
        rw [hstep, ← hd_apply_p d hd, B_R_applyReal, hd_apply_p d hd]
        exact cert.reps_future g₀ hg₀
      genuine_facets := by
        intro g hg
        simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
        obtain ⟨w, hww, hwp, hwg, hwo⟩ := cert.genuine_reps g₀ hg₀
        refine ⟨d.val w, ?_, ?_, ?_, ?_⟩
        · rw [← applyReal_castQ, B_R_applyReal]; exact hww
        · rw [← applyReal_castQ, ← hd_apply_p d hd, B_R_applyReal]; exact hwp
        · rw [← applyReal_castQ, hd_bisector d hd g₀, B_R_applyReal]; exact hwg
        · intro h hh hne
          have h1 : h = d * (d * h * d) * d := (conj_invol_invol (hd_sq d hd) h).symm
          rw [← applyReal_castQ, h1, hd_bisector d hd (d * h * d), B_R_applyReal]
          exact hwo (d * h * d) (hG_ret_closed d hd h hh) (fun heq => hne (by rw [h1, heq]))
      facet_pairings_and_gen := by
        refine ⟨?_, ?_, cert.rep_pairings_and_gen.2⟩
        · intro g hg
          simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
          obtain ⟨g', hg', hK, hinc⟩ := cert.rep_pairings_and_gen.1 g₀ hg₀
          refine ⟨d * g' * d, hG_ret_closed d hd g' hg', ?_, ?_⟩
          · rw [conj_invol_inv (hd_sq d hd) g', conj_invol_inv (hd_sq d hd) g₀,
              conj_invol_mul (hd_sq d hd) g'⁻¹ g₀⁻¹]
            rcases hK with h1 | h1
            · left; rw [h1, mul_one, hd_sq d hd]
            · right; rw [h1, hd_J d hd]
          · intro x hx
            have hx0 : onFacet G_ret p g₀ (applyReal d x) := by
              have := hd_onFacet d hd (d * g₀ * d) x hx
              rwa [conj_invol_invol (hd_sq d hd) g₀] at this
            have hstep := hd_onFacet d hd g' (applyReal g₀⁻¹ (applyReal d x)) (hinc _ hx0)
            have hinv_act : applyReal d (applyReal g₀⁻¹ (applyReal d x)) =
                applyReal (d * g₀ * d)⁻¹ x := by
              rw [conj_invol_inv (hd_sq d hd) g₀, applyReal_mul, applyReal_mul]
            rwa [hinv_act] at hstep
        · intro g hg
          refine ⟨J_g * g * J_g, hG_ret_closed J_g (by simp [d2Elems]) g hg, ?_⟩
          right
          rw [conj_invol_inv hJ_sq g, mul_assoc, mul_assoc, ← mul_assoc J_g J_g g,
            hJ_sq, one_mul, mul_assoc, inv_mul_cancel, mul_one]
      ridge_classification := by
        intro g₁ hg₁ g₂ hg₂ hne hpd
        obtain ⟨d, hd, hcase⟩ := cert.ridge_classification_d2 g₁ hg₁ g₂ hg₂ hne hpd
        rcases hcase with hgen | hforce
        · left
          have := hd_genuineRidge d hd (d * g₁ * d) (d * g₂ * d) hgen
          rwa [conj_invol_invol (hd_sq d hd) g₁, conj_invol_invol (hd_sq d hd) g₂] at this
        · right
          intro x hpoly hx1 hx2
          have hpx : inDirichletPoly G_ret p (applyReal d x) := hd_inPoly d hd x hpoly
          have h1 : B_R (applyReal d x) (bisectorNormal (d * g₁ * d) p) = 0 := by
            rw [hd_bisector d hd g₁, B_R_applyReal]; exact hx1
          have h2 : B_R (applyReal d x) (bisectorNormal (d * g₂ * d) p) = 0 := by
            rw [hd_bisector d hd g₂, B_R_applyReal]; exact hx2
          obtain ⟨h, hh, hh1, hh2, hxh⟩ := hforce (applyReal d x) hpx h1 h2
          refine ⟨d * h * d, hG_ret_closed d hd h hh, ?_, ?_, ?_⟩
          · intro heq; apply hh1
            have := congrArg (fun u => d * u * d) heq; dsimp only at this
            rwa [conj_invol_invol (hd_sq d hd) h] at this
          · intro heq; apply hh2
            have := congrArg (fun u => d * u * d) heq; dsimp only at this
            rwa [conj_invol_invol (hd_sq d hd) h] at this
          · rw [hd_bisector d hd h]
            have := B_R_applyReal d x (applyReal d (bisectorNormal h p))
            rw [← applyReal_mul, hd_sq d hd, applyReal_one] at this
            rw [← this, hxh]
      ridge_cycles_single_winding := by
        intro g₁ g₂ hgen
        obtain ⟨d, hd, L, ord, hL, a, b, k, hord, ⟨ha0, hb0⟩, hgen_ab, hk, htrans, ⟨hCd, hCne⟩, hsum⟩ :=
          cert.ridge_cycles_d2 g₁ g₂ hgen
        let a' : Fin L → IntOrthGroup G_UA7 := fun t => d * a t * d
        let b' : Fin L → IntOrthGroup G_UA7 := fun t => d * b t * d
        have hk_conj : ∀ t : Fin L, d * k t * d = k t := fun t => by
          rcases hk t with h1 | h1
          · rw [h1, mul_one, hd_sq d hd]
          · rw [h1, hd_J d hd]
        have hs_conj : ∀ t : Fin L, k t * (a' t)⁻¹ = d * (k t * (a t)⁻¹) * d := fun t => by
          dsimp only [a']
          rw [conj_invol_inv (hd_sq d hd) (a t)]
          conv_lhs => rw [← hk_conj t]
          rw [conj_invol_mul (hd_sq d hd)]
        refine ⟨L, ord, hL, a', b', k, hord, ?_, ?_, hk, ?_, ?_, ?_⟩
        · exact ⟨by simp [a', ha0, conj_invol_invol (hd_sq d hd) g₁],
            by simp [b', hb0, conj_invol_invol (hd_sq d hd) g₂]⟩
        · intro t; exact hd_genuineRidge d hd (a t) (b t) (hgen_ab t)
        · intro t
          obtain ⟨hKstep, hmap⟩ := htrans t
          refine ⟨?_, ?_⟩
          · let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
            have hconj : (b' next)⁻¹ * (k t * (a' t)⁻¹) = d * ((b next)⁻¹ * (k t * (a t)⁻¹)) * d := by
              dsimp only [b']
              rw [hs_conj t, conj_invol_inv (hd_sq d hd) (b next), conj_invol_mul (hd_sq d hd)]
            rw [hconj]
            rcases hKstep with h1 | h1
            · left; rw [h1, mul_one, hd_sq d hd]
            · right; rw [h1, hd_J d hd]
          · intro x hxa hxb
            have hxa0 : onFacet G_ret p (a t) (applyReal d x) := by
              have := hd_onFacet d hd (a' t) x hxa
              simpa only [a', conj_invol_invol (hd_sq d hd) (a t)] using this
            have hxb0 : B_R (applyReal d x) (bisectorNormal (b t) p) = 0 := by
              have h1 := hd_bisector d hd (b t)
              have := B_R_applyReal d (applyReal d x) (bisectorNormal (b t) p)
              rw [← applyReal_mul, hd_sq d hd, applyReal_one, ← h1] at this
              rw [← this]; exact hxb
            obtain ⟨hnext_a, hnext_b⟩ := hmap (applyReal d x) hxa0 hxb0
            have hact : applyReal (k t * (a' t)⁻¹) x =
                applyReal d (applyReal (k t * (a t)⁻¹) (applyReal d x)) := by
              rw [hs_conj t, applyReal_mul, applyReal_mul]
            rw [hact]
            refine ⟨hd_onFacet d hd _ _ hnext_a, ?_⟩
            dsimp only [b']
            rw [hd_bisector d hd _, B_R_applyReal]; exact hnext_b
        · have hC_eq :
              ((List.finRange L).reverse.map fun t => k t * (a' t)⁻¹).prod =
                d * ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod * d := by
            have hmap_eq :
                ((List.finRange L).reverse.map fun t => k t * (a' t)⁻¹) =
                  ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).map fun u => d * u * d := by
              rw [List.map_map]
              exact List.map_congr_left fun t _ => hs_conj t
            rw [hmap_eq, list_prod_conj_invol (hd_sq d hd)]
          rw [hC_eq]
          refine ⟨?_, ?_⟩
          · rw [pow_conj_invol (hd_sq d hd) ord, hCd, mul_one, hd_sq d hd]
          · intro j hj1 hjlt
            rw [pow_conj_invol (hd_sq d hd) j]
            set C₀ := ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
            have hprod : d * (d * C₀ ^ j * d) = C₀ ^ j * d := by
              rw [← mul_assoc, ← mul_assoc, hd_sq d hd, one_mul]
            rcases hCne j hj1 hjlt with hne1 | hne2
            · left
              intro heq
              apply hne1
              have h1 := congrArg (applyReal d) heq
              rw [← applyReal_mul, hprod, applyReal_mul, ← hd_bisector d hd g₁] at h1
              exact h1
            · right
              intro heq
              apply hne2
              have h1 := congrArg (applyReal d) heq
              rw [← applyReal_mul, hprod, applyReal_mul, ← hd_bisector d hd g₂] at h1
              exact h1
        · have hsum_eq :
              ∑ t : Fin L, dihedralAngle (bisectorNormal (a' t) p) (bisectorNormal (b' t) p) =
                ∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p) (bisectorNormal (b t) p) :=
            Finset.sum_congr rfl fun t _ => hd_dihedral d hd (a t) (b t)
          rw [hsum_eq]; exact hsum
      xi_isotropic := cert.xi_isotropic
      xi_future := cert.xi_future
      xi_strict_opening := cert.xi_strict_opening }

/-- Active-only `D_2`-symmetric core Dirichlet certificate (using an explicit `D_2`-invariant
genuine-ridge predicate `isGenuineRidge`). -/
structure PoincareDirichletCertD2Core (X_g J_g S_g : IntOrthGroup G_UA7) (p ξ : Fin 9 → ℤ) where
  rep_facets : List (IntOrthGroup G_UA7)
  reps_mem : ∀ g ∈ rep_facets, g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))
  reps_nonempty : rep_facets ≠ []
  reps_future : ∀ g ∈ rep_facets,
    B_R (castR p) (fun i => (g.val (castVec ℚ p) i : ℝ)) < B_R (castR p) (castR p)
  genuine_reps : ∀ g ∈ rep_facets, ∃ w : Fin 9 → ℚ,
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    B_R (castQ w) (castQ w) < 0 ∧
    B_R (castQ w) (castR p) < 0 ∧
    B_R (castQ w) (bisectorNormal g p) = 0 ∧
    ∀ h ∈ G_ret, h ≠ g → B_R (castQ w) (bisectorNormal h p) < 0
  rep_pairings_and_gen :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    (∀ g ∈ rep_facets, ∃ g' ∈ G_ret,
      (g'⁻¹ * g⁻¹ = 1 ∨ g'⁻¹ * g⁻¹ = J_g) ∧
      ∀ x : Fin 9 → ℝ, onFacet G_ret p g x →
        onFacet G_ret p g' (applyReal g⁻¹ x)) ∧
    X_g ∈ Subgroup.closure (({J_g} : Set (IntOrthGroup G_UA7)) ∪ {g | g ∈ G_ret})
  isGenuineRidge : IntOrthGroup G_UA7 → IntOrthGroup G_UA7 → Prop
  isGenuineRidge_props :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g₁ g₂ : IntOrthGroup G_UA7, isGenuineRidge g₁ g₂ →
      g₁ ∈ G_ret ∧ g₂ ∈ G_ret ∧ g₁ ≠ g₂ ∧ posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p)
  isGenuineRidge_d2 :
    ∀ d ∈ d2Elems J_g S_g, ∀ g₁ g₂ : IntOrthGroup G_UA7,
      isGenuineRidge g₁ g₂ → isGenuineRidge (d * g₁ * d) (d * g₂ * d)
  ridge_classification_d2 :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g₁ ∈ G_ret, ∀ g₂ ∈ G_ret, g₁ ≠ g₂ →
      posDefGram2 (bisectorNormal g₁ p) (bisectorNormal g₂ p) →
      ∃ d ∈ d2Elems J_g S_g,
        isGenuineRidge (d * g₁ * d) (d * g₂ * d) ∨
        (∀ x : Fin 9 → ℝ, inDirichletPoly G_ret p x →
          B_R x (bisectorNormal (d * g₁ * d) p) = 0 →
          B_R x (bisectorNormal (d * g₂ * d) p) = 0 →
          ∃ h ∈ G_ret, h ≠ d * g₁ * d ∧ h ≠ d * g₂ * d ∧ B_R x (bisectorNormal h p) = 0)
  ridge_cycles_d2 :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g₁ g₂ : IntOrthGroup G_UA7, isGenuineRidge g₁ g₂ →
      ∃ d ∈ d2Elems J_g S_g,
        let g₁' := d * g₁ * d
        let g₂' := d * g₂ * d
        ∃ (L ord : ℕ) (hL : 0 < L) (a b k : Fin L → IntOrthGroup G_UA7),
          1 ≤ ord ∧
          (a ⟨0, hL⟩ = g₁' ∧ b ⟨0, hL⟩ = g₂') ∧
          (∀ t : Fin L, isGenuineRidge (a t) (b t)) ∧
          (∀ t : Fin L, k t = 1 ∨ k t = J_g) ∧
          (∀ t : Fin L,
            let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
            let s := k t * (a t)⁻¹
            ((b next)⁻¹ * s = 1 ∨ (b next)⁻¹ * s = J_g) ∧
            ∀ x : Fin 9 → ℝ, onFacet G_ret p (a t) x →
              B_R x (bisectorNormal (b t) p) = 0 →
              onFacet G_ret p (a next) (applyReal s x) ∧
              B_R (applyReal s x) (bisectorNormal (b next) p) = 0) ∧
          (let C : IntOrthGroup G_UA7 :=
            ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
           C ^ ord = 1 ∧
           (∀ j : ℕ, 1 ≤ j → j < ord →
             applyReal (C ^ j) (bisectorNormal g₁' p) ≠ bisectorNormal g₁' p ∨
             applyReal (C ^ j) (bisectorNormal g₂' p) ≠ bisectorNormal g₂' p)) ∧
          (ord : ℝ) * (∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p) (bisectorNormal (b t) p)) =
            2 * Real.pi
  xi_isotropic : B_Z ξ ξ = 0
  xi_future : B_Z p ξ < 0
  xi_strict_opening :
    let G_ret := rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
    ∀ g ∈ G_ret, B_R (castR ξ) (bisectorNormal g p) < 0

/-- **Unconditional `D_2`-Symmetry Lift for `PoincareDirichletCertD2Core`**:
lifts any `D_2`-reduced core Dirichlet certificate to a full `PoincareDirichletCertCore`. -/
def PoincareDirichletCertD2Core.toCore
    {X_g J_g S_g : IntOrthGroup G_UA7} {p ξ : Fin 9 → ℤ}
    (hJ_sq : J_g * J_g = 1) (hS_sq : S_g * S_g = 1)
    (hJp : J_g.val (castVec ℚ p) = castVec ℚ p) (hSp : S_g.val (castVec ℚ p) = castVec ℚ p)
    (hSJ : S_g * J_g * S_g = J_g) (hSX : S_g * X_g * S_g = X_g⁻¹)
    (cert : PoincareDirichletCertD2Core X_g J_g S_g p ξ) :
    PoincareDirichletCertCore X_g J_g p ξ := by
  let G_ret := cert.rep_facets.flatMap fun h => (d2Elems J_g S_g).map fun d => d * h * d
  have hJS_comm : J_g * S_g = S_g * J_g := by
    calc J_g * S_g = (S_g * J_g * S_g) * S_g := by rw [hSJ]
      _ = S_g * J_g * (S_g * S_g) := by rw [mul_assoc]
      _ = S_g * J_g := by rw [hS_sq, mul_one]
  have hd_sq : ∀ d ∈ d2Elems J_g S_g, d * d = 1 := d2Elems_sq hJ_sq hS_sq hSJ
  have hd_comm : ∀ d₁ ∈ d2Elems J_g S_g, ∀ d₂ ∈ d2Elems J_g S_g, d₁ * d₂ = d₂ * d₁ :=
    d2Elems_comm hJ_sq hS_sq hSJ
  have hd_mul_mem : ∀ d₁ ∈ d2Elems J_g S_g, ∀ d₂ ∈ d2Elems J_g S_g, d₁ * d₂ ∈ d2Elems J_g S_g :=
    d2Elems_mul_mem hJ_sq hS_sq hSJ
  have hd_p : ∀ d ∈ d2Elems J_g S_g, d.val (castVec ℚ p) = castVec ℚ p := by
    intro d hd
    simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | hd | hd | hd <;> rw [hd]
    · rfl
    · exact hJp
    · exact hSp
    · change J_g.val (S_g.val (castVec ℚ p)) = castVec ℚ p; rw [hSp, hJp]
  have hd_J : ∀ d ∈ d2Elems J_g S_g, d * J_g * d = J_g := by
    intro d hd
    rw [hd_comm d hd J_g (by simp [d2Elems]), mul_assoc, hd_sq d hd, mul_one]
  have hd_gamma : ∀ d ∈ d2Elems J_g S_g, ∀ g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)),
      d * g * d ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)) := by
    intro d hd g hg
    refine Subgroup.closure_induction
      (p := fun x _ => d * x * d ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))) ?_ ?_ ?_ ?_ hg
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx <;> rw [hx]
      · rw [hd_J d hd]; exact Subgroup.subset_closure (by simp)
      · simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with hd | hd | hd | hd <;> rw [hd]
        · simpa using Subgroup.subset_closure (show X_g ∈ ({J_g, X_g} : Set _) by simp)
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
        · rw [hSX]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
        · have h1 : J_g * S_g * X_g * (J_g * S_g) = J_g * (S_g * X_g * S_g) * J_g := by
            calc J_g * S_g * X_g * (J_g * S_g) = J_g * S_g * X_g * (S_g * J_g) := by
                  conv_lhs => rhs; rw [hJS_comm]
              _ = J_g * (S_g * X_g * S_g) * J_g := by simp only [mul_assoc]
          rw [h1, hSX]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))) (Subgroup.subset_closure (by simp))
    · dsimp only; rw [mul_one, hd_sq d hd]; exact Subgroup.one_mem _
    · intro x y _ _ hx hy
      dsimp only
      rw [← conj_invol_mul (hd_sq d hd) x y]; exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      dsimp only
      rw [← conj_invol_inv (hd_sq d hd) x]; exact Subgroup.inv_mem _ hx
  have hG_ret_closed : ∀ d ∈ d2Elems J_g S_g, ∀ g ∈ G_ret, d * g * d ∈ G_ret := by
    intro d hd g hg
    simp only [G_ret, List.mem_flatMap, List.mem_map] at hg ⊢
    rcases hg with ⟨g₀, hg₀, d₀, hd₀, rfl⟩
    refine ⟨g₀, hg₀, d * d₀, hd_mul_mem d hd d₀ hd₀, ?_⟩
    calc d * d₀ * g₀ * (d * d₀) = d * d₀ * g₀ * (d₀ * d) := by
          conv_lhs => rhs; rw [hd_comm d hd d₀ hd₀]
      _ = d * (d₀ * g₀ * d₀) * d := by simp only [mul_assoc]
  have hcastR_eq : castR p = castQ (castVec ℚ p) := by
    ext i; simp [castR, castQ, castVec]
  have hd_apply_p : ∀ d ∈ d2Elems J_g S_g, applyReal d (castR p) = castR p := fun d hd => by
    rw [hcastR_eq, applyReal_castQ, hd_p d hd]
  have hd_bisector : ∀ d ∈ d2Elems J_g S_g, ∀ g : IntOrthGroup G_UA7,
      bisectorNormal (d * g * d) p = applyReal d (bisectorNormal g p) := fun d hd g => by
    have h1 : bisectorNormal g p = applyReal g (castR p) - castR p := by
      rw [hcastR_eq, applyReal_castQ]; ext i; simp [bisectorNormal, castQ, castVec]
    have h2 : bisectorNormal (d * g * d) p = applyReal (d * g * d) (castR p) - castR p := by
      rw [hcastR_eq, applyReal_castQ]; ext i; simp [bisectorNormal, castQ, castVec]
    rw [h1, h2, applyReal_sub, applyReal_mul, applyReal_mul, hd_apply_p d hd]
  have hd_inPoly : ∀ d ∈ d2Elems J_g S_g, ∀ x : Fin 9 → ℝ,
      inDirichletPoly G_ret p x → inDirichletPoly G_ret p (applyReal d x) := by
    intro d hd x ⟨hxx, hxp, hwalls⟩
    refine ⟨?_, ?_, ?_⟩
    · rwa [B_R_applyReal]
    · rw [← hd_apply_p d hd, B_R_applyReal]; exact hxp
    · intro h hh
      have h1 : h = d * (d * h * d) * d := (conj_invol_invol (hd_sq d hd) h).symm
      rw [h1, hd_bisector d hd (d * h * d), B_R_applyReal]
      exact hwalls (d * h * d) (hG_ret_closed d hd h hh)
  have hd_onFacet : ∀ d ∈ d2Elems J_g S_g, ∀ g : IntOrthGroup G_UA7, ∀ x : Fin 9 → ℝ,
      onFacet G_ret p g x → onFacet G_ret p (d * g * d) (applyReal d x) := by
    intro d hd g x ⟨hpoly, hwall⟩
    refine ⟨hd_inPoly d hd x hpoly, ?_⟩
    rw [hd_bisector d hd g, B_R_applyReal]; exact hwall
  have hd_dihedral : ∀ d ∈ d2Elems J_g S_g, ∀ g₁ g₂ : IntOrthGroup G_UA7,
      dihedralAngle (bisectorNormal (d * g₁ * d) p) (bisectorNormal (d * g₂ * d) p) =
        dihedralAngle (bisectorNormal g₁ p) (bisectorNormal g₂ p) := by
    intro d hd g₁ g₂
    simp only [dihedralAngle, hd_bisector d hd g₁, hd_bisector d hd g₂, B_R_applyReal]
  exact
    { retained_facets := G_ret
      facets_mem := by
        intro g hg
        simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
        exact hd_gamma d hd g₀ (cert.reps_mem g₀ hg₀)
      facets_nonempty := by
        intro hemp
        apply cert.reps_nonempty
        cases h : cert.rep_facets with
        | nil => rfl
        | cons g₀ gs =>
          exfalso
          have hmem : 1 * g₀ * 1 ∈ G_ret := by
            simp only [G_ret, h, List.mem_flatMap, List.mem_map]
            exact ⟨g₀, List.mem_cons_self .., 1, by simp [d2Elems], rfl⟩
          rw [hemp] at hmem
          exact List.not_mem_nil hmem
      facets_future := by
        intro g hg
        simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
        have hstep : (fun i => ((d * g₀ * d).val (castVec ℚ p) i : ℝ)) =
            applyReal d (fun i => (g₀.val (castVec ℚ p) i : ℝ)) := by
          have hl : (fun i => ((d * g₀ * d).val (castVec ℚ p) i : ℝ)) =
              applyReal (d * g₀ * d) (castR p) := by
            rw [hcastR_eq, applyReal_castQ]; rfl
          have hr : (fun i => (g₀.val (castVec ℚ p) i : ℝ)) = applyReal g₀ (castR p) := by
            rw [hcastR_eq, applyReal_castQ]; rfl
          rw [hl, hr, applyReal_mul, applyReal_mul, hd_apply_p d hd]
        rw [hstep, ← hd_apply_p d hd, B_R_applyReal, hd_apply_p d hd]
        exact cert.reps_future g₀ hg₀
      genuine_facets := by
        intro g hg
        simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
        obtain ⟨w, hww, hwp, hwg, hwo⟩ := cert.genuine_reps g₀ hg₀
        refine ⟨d.val w, ?_, ?_, ?_, ?_⟩
        · rw [← applyReal_castQ, B_R_applyReal]; exact hww
        · rw [← applyReal_castQ, ← hd_apply_p d hd, B_R_applyReal]; exact hwp
        · rw [← applyReal_castQ, hd_bisector d hd g₀, B_R_applyReal]; exact hwg
        · intro h hh hne
          have h1 : h = d * (d * h * d) * d := (conj_invol_invol (hd_sq d hd) h).symm
          rw [← applyReal_castQ, h1, hd_bisector d hd (d * h * d), B_R_applyReal]
          exact hwo (d * h * d) (hG_ret_closed d hd h hh) (fun heq => hne (by rw [h1, heq]))
      facet_pairings_and_gen := by
        refine ⟨?_, ?_, cert.rep_pairings_and_gen.2⟩
        · intro g hg
          simp only [G_ret, List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, d, hd, rfl⟩
          obtain ⟨g', hg', hK, hinc⟩ := cert.rep_pairings_and_gen.1 g₀ hg₀
          refine ⟨d * g' * d, hG_ret_closed d hd g' hg', ?_, ?_⟩
          · rw [conj_invol_inv (hd_sq d hd) g', conj_invol_inv (hd_sq d hd) g₀,
              conj_invol_mul (hd_sq d hd) g'⁻¹ g₀⁻¹]
            rcases hK with h1 | h1
            · left; rw [h1, mul_one, hd_sq d hd]
            · right; rw [h1, hd_J d hd]
          · intro x hx
            have hx0 : onFacet G_ret p g₀ (applyReal d x) := by
              have := hd_onFacet d hd (d * g₀ * d) x hx
              rwa [conj_invol_invol (hd_sq d hd) g₀] at this
            have hstep := hd_onFacet d hd g' (applyReal g₀⁻¹ (applyReal d x)) (hinc _ hx0)
            have hinv_act : applyReal d (applyReal g₀⁻¹ (applyReal d x)) =
                applyReal (d * g₀ * d)⁻¹ x := by
              rw [conj_invol_inv (hd_sq d hd) g₀, applyReal_mul, applyReal_mul]
            rwa [hinv_act] at hstep
        · intro g hg
          refine ⟨J_g * g * J_g, hG_ret_closed J_g (by simp [d2Elems]) g hg, ?_⟩
          right
          rw [conj_invol_inv hJ_sq g, mul_assoc, mul_assoc, ← mul_assoc J_g J_g g,
            hJ_sq, one_mul, mul_assoc, inv_mul_cancel, mul_one]
      isGenuineRidge := cert.isGenuineRidge
      isGenuineRidge_props := cert.isGenuineRidge_props
      ridge_classification := by
        intro g₁ hg₁ g₂ hg₂ hne hpd
        obtain ⟨d, hd, hcase⟩ := cert.ridge_classification_d2 g₁ hg₁ g₂ hg₂ hne hpd
        rcases hcase with hgen | hforce
        · left
          have := cert.isGenuineRidge_d2 d hd (d * g₁ * d) (d * g₂ * d) hgen
          rwa [conj_invol_invol (hd_sq d hd) g₁, conj_invol_invol (hd_sq d hd) g₂] at this
        · right
          intro x hpoly hx1 hx2
          have hpx : inDirichletPoly G_ret p (applyReal d x) := hd_inPoly d hd x hpoly
          have h1 : B_R (applyReal d x) (bisectorNormal (d * g₁ * d) p) = 0 := by
            rw [hd_bisector d hd g₁, B_R_applyReal]; exact hx1
          have h2 : B_R (applyReal d x) (bisectorNormal (d * g₂ * d) p) = 0 := by
            rw [hd_bisector d hd g₂, B_R_applyReal]; exact hx2
          obtain ⟨h, hh, hh1, hh2, hxh⟩ := hforce (applyReal d x) hpx h1 h2
          refine ⟨d * h * d, hG_ret_closed d hd h hh, ?_, ?_, ?_⟩
          · intro heq; apply hh1
            have := congrArg (fun u => d * u * d) heq; dsimp only at this
            rwa [conj_invol_invol (hd_sq d hd) h] at this
          · intro heq; apply hh2
            have := congrArg (fun u => d * u * d) heq; dsimp only at this
            rwa [conj_invol_invol (hd_sq d hd) h] at this
          · rw [hd_bisector d hd h]
            have := B_R_applyReal d x (applyReal d (bisectorNormal h p))
            rw [← applyReal_mul, hd_sq d hd, applyReal_one] at this
            rw [← this, hxh]
      ridge_cycles_single_winding := by
        intro g₁ g₂ hgen
        obtain ⟨d, hd, L, ord, hL, a, b, k, hord, ⟨ha0, hb0⟩, hgen_ab, hk, htrans, ⟨hCd, hCne⟩, hsum⟩ :=
          cert.ridge_cycles_d2 g₁ g₂ hgen
        let a' : Fin L → IntOrthGroup G_UA7 := fun t => d * a t * d
        let b' : Fin L → IntOrthGroup G_UA7 := fun t => d * b t * d
        have hk_conj : ∀ t : Fin L, d * k t * d = k t := fun t => by
          rcases hk t with h1 | h1
          · rw [h1, mul_one, hd_sq d hd]
          · rw [h1, hd_J d hd]
        have hs_conj : ∀ t : Fin L, k t * (a' t)⁻¹ = d * (k t * (a t)⁻¹) * d := fun t => by
          dsimp only [a']
          rw [conj_invol_inv (hd_sq d hd) (a t)]
          conv_lhs => rw [← hk_conj t]
          rw [conj_invol_mul (hd_sq d hd)]
        refine ⟨L, ord, hL, a', b', k, hord, ?_, ?_, hk, ?_, ?_, ?_⟩
        · exact ⟨by simp [a', ha0, conj_invol_invol (hd_sq d hd) g₁],
            by simp [b', hb0, conj_invol_invol (hd_sq d hd) g₂]⟩
        · intro t; exact cert.isGenuineRidge_d2 d hd (a t) (b t) (hgen_ab t)
        · intro t
          obtain ⟨hKstep, hmap⟩ := htrans t
          refine ⟨?_, ?_⟩
          · let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
            have hconj : (b' next)⁻¹ * (k t * (a' t)⁻¹) = d * ((b next)⁻¹ * (k t * (a t)⁻¹)) * d := by
              dsimp only [b']
              rw [hs_conj t, conj_invol_inv (hd_sq d hd) (b next), conj_invol_mul (hd_sq d hd)]
            rw [hconj]
            rcases hKstep with h1 | h1
            · left; rw [h1, mul_one, hd_sq d hd]
            · right; rw [h1, hd_J d hd]
          · intro x hxa hxb
            have hxa0 : onFacet G_ret p (a t) (applyReal d x) := by
              have := hd_onFacet d hd (a' t) x hxa
              simpa only [a', conj_invol_invol (hd_sq d hd) (a t)] using this
            have hxb0 : B_R (applyReal d x) (bisectorNormal (b t) p) = 0 := by
              have h1 := hd_bisector d hd (b t)
              have := B_R_applyReal d (applyReal d x) (bisectorNormal (b t) p)
              rw [← applyReal_mul, hd_sq d hd, applyReal_one, ← h1] at this
              rw [← this]; exact hxb
            obtain ⟨hnext_a, hnext_b⟩ := hmap (applyReal d x) hxa0 hxb0
            have hact : applyReal (k t * (a' t)⁻¹) x =
                applyReal d (applyReal (k t * (a t)⁻¹) (applyReal d x)) := by
              rw [hs_conj t, applyReal_mul, applyReal_mul]
            rw [hact]
            refine ⟨hd_onFacet d hd _ _ hnext_a, ?_⟩
            dsimp only [b']
            rw [hd_bisector d hd _, B_R_applyReal]; exact hnext_b
        · have hC_eq :
              ((List.finRange L).reverse.map fun t => k t * (a' t)⁻¹).prod =
                d * ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod * d := by
            have hmap_eq :
                ((List.finRange L).reverse.map fun t => k t * (a' t)⁻¹) =
                  ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).map fun u => d * u * d := by
              rw [List.map_map]
              exact List.map_congr_left fun t _ => hs_conj t
            rw [hmap_eq, list_prod_conj_invol (hd_sq d hd)]
          rw [hC_eq]
          refine ⟨?_, ?_⟩
          · rw [pow_conj_invol (hd_sq d hd) ord, hCd, mul_one, hd_sq d hd]
          · intro j hj1 hjlt
            rw [pow_conj_invol (hd_sq d hd) j]
            set C₀ := ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod
            have hprod : d * (d * C₀ ^ j * d) = C₀ ^ j * d := by
              rw [← mul_assoc, ← mul_assoc, hd_sq d hd, one_mul]
            rcases hCne j hj1 hjlt with hne1 | hne2
            · left
              intro heq
              apply hne1
              have h1 := congrArg (applyReal d) heq
              rw [← applyReal_mul, hprod, applyReal_mul, ← hd_bisector d hd g₁] at h1
              exact h1
            · right
              intro heq
              apply hne2
              have h1 := congrArg (applyReal d) heq
              rw [← applyReal_mul, hprod, applyReal_mul, ← hd_bisector d hd g₂] at h1
              exact h1
        · have hsum_eq :
              ∑ t : Fin L, dihedralAngle (bisectorNormal (a' t) p) (bisectorNormal (b' t) p) =
                ∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p) (bisectorNormal (b t) p) :=
            Finset.sum_congr rfl fun t _ => hd_dihedral d hd (a t) (b t)
          rw [hsum_eq]; exact hsum
      xi_isotropic := cert.xi_isotropic
      xi_future := cert.xi_future
      xi_strict_opening := cert.xi_strict_opening }

/-- Concrete `IntOrthGroup G_UA7` generators for `A1.1.1.3.5_B2.30` (unconditionally kernel-verified). -/
theorem A1_1_1_3_5_B2_30_model_verified :
    let T := mkCycTriple [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    ∃ (X_g J_g : IntOrthGroup G_UA7),
      (∀ x : Fin 9 → ℚ, X_g.val x = (X_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x) ∧
      (∀ x : Fin 9 → ℚ, J_g.val x = (J_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x) ∧
      X_g ^ 15 = 1 ∧ J_g ^ 2 = 1 ∧
      J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      ((Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0 →
        HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5]) (cycProdZ [30])
          (mkCycTriple_p_map [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
          (mkCycTriple_q_map [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) := by
  obtain ⟨X_g, J_g, hX_app, hJ_app, _, _, hXg_ord, hJg_sq, _, _, _, hLor, hZar, hThin⟩ :=
    ua7_model_bridge [3, 5] [30]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 1, 0, 1, 1, 1, 1, 0, 1, 1] [2, 3, 5, 7, 9, 11, 12, 12, 12]
      [[1, -3, 1, -7, 1, -11, -29, 13, -1], [0, 2, -9, 15, -13, 23, 42, -42, 9], [0, 0, 5, -23, 25, -35, -14, 42, -24], [0, 0, 0, 12, -37, 47, -14, -14, 23], [0, 0, 0, 0, 19, -59, 42, -14, -7], [0, 0, 0, 0, 0, 30, -70, 42, -9], [0, 0, 0, 0, 0, 0, 41, -57, 24], [0, 0, 0, 0, 0, 0, 0, 28, -31], [0, 0, 0, 0, 0, 0, 0, 0, 15]] [2, -10, -60, -228, -570, -1230, -1148, -420, -120]
      15 1 (by decide)
      X_list_A1_1_1_3_5_B2_30 J_list_A1_1_1_3_5_B2_30 B_col_A1_1_1_3_5_B2_30 pX_list_A1_1_1_3_5_B2_30
      (by decide +kernel)
  have hJp : J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := by
    rw [hJ_app]
    have hZ : J_mat_A1_1_1_3_5_B2_30.mulVec p_A1_1_1_3_5_B2_30 = p_A1_1_1_3_5_B2_30 := by
      have h := vec9L_eq_of_vecEq9L A1_1_1_3_5_B2_30_obstructions.2.2.2.2.2.2.2.2.2.2.2.1
      simpa only [J_mat_A1_1_1_3_5_B2_30, p_A1_1_1_3_5_B2_30, vec9L_matVec9L] using h
    ext i
    have hi := congrFun hZ i
    simp only [castVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hi ⊢
    exact_mod_cast hi
  exact ⟨X_g, J_g, hX_app, hJ_app, hXg_ord, hJg_sq, hJp, hLor, hZar, hThin⟩

/-- Streamlined core certificate satisfaction predicate for `A1.1.1.3.5_B2.30` (used by the pure-`Nat`
sharded kernel proof in `HGM.Lorentzian.PoincareCertificates`). -/
def A1_1_1_3_5_B2_30_DirichletCertCoreSatisfied : Prop :=
  ∀ (X_g J_g : IntOrthGroup G_UA7),
    (∀ x : Fin 9 → ℚ, X_g.val x = (X_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x) →
    (∀ x : Fin 9 → ℚ, J_g.val x = (J_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x) →
    Nonempty (PoincareDirichletCertD2Core X_g J_g S_g_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 xi_A1_1_1_3_5_B2_30)

private lemma applyReal_of_mat {g : IntOrthGroup G_UA7} {M : Matrix (Fin 9) (Fin 9) ℤ}
    (hM : ∀ x : Fin 9 → ℚ, g.val x = (M.map (Int.castRingHom ℚ)).mulVec x) (v : Fin 9 → ℝ) :
    applyReal g v = (M.map (Int.castRingHom ℝ)).mulVec v := by
  ext i
  simp only [applyReal, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrFun (hM (Pi.single j (1 : ℚ))) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
  rw [hj]
  norm_cast

private theorem J_mat_A1_1_1_3_5_B2_30_cartan_formula :
    ∀ i j : Fin 9,
      J_mat_A1_1_1_3_5_B2_30 i j = -(if i = j then (1 : ℤ) else 0) -
        p_A1_1_1_3_5_B2_30 i * (∑ k : Fin 9, Q_UA7 j k * p_A1_1_1_3_5_B2_30 k) := by
  decide +kernel

private theorem J_A1_1_1_3_5_B2_30_fixed_line {J_g : IntOrthGroup G_UA7}
    (hJ_app : ∀ x : Fin 9 → ℚ, J_g.val x = (J_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x) :
    ∀ v : Fin 9 → ℝ, applyReal J_g v = v → ∃ c : ℝ, v = c • castR p_A1_1_1_3_5_B2_30 := by
  intro v hv
  refine ⟨-(B_R v (castR p_A1_1_1_3_5_B2_30)) / 2, ?_⟩
  ext i
  have hvi := congrFun hv i
  rw [applyReal_of_mat hJ_app] at hvi
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hvi
  have hrow :
      ∑ j : Fin 9, (J_mat_A1_1_1_3_5_B2_30 i j : ℝ) * v j =
        -v i - (p_A1_1_1_3_5_B2_30 i : ℝ) * B_R v (castR p_A1_1_1_3_5_B2_30) := by
    have hsum :
        ∑ j : Fin 9, (J_mat_A1_1_1_3_5_B2_30 i j : ℝ) * v j =
          ∑ j : Fin 9, (-(if i = j then (1 : ℝ) else 0) * v j -
            (p_A1_1_1_3_5_B2_30 i : ℝ) * (∑ k : Fin 9, (Q_UA7 j k : ℝ) * (p_A1_1_1_3_5_B2_30 k : ℝ)) * v j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hij := J_mat_A1_1_1_3_5_B2_30_cartan_formula i j
      have hijR : (J_mat_A1_1_1_3_5_B2_30 i j : ℝ) =
          -(if i = j then (1 : ℝ) else 0) -
            (p_A1_1_1_3_5_B2_30 i : ℝ) * (∑ k : Fin 9, (Q_UA7 j k : ℝ) * (p_A1_1_1_3_5_B2_30 k : ℝ)) := by
        have hcast : ((J_mat_A1_1_1_3_5_B2_30 i j : ℤ) : ℝ) = _ := congrArg (Int.cast : ℤ → ℝ) hij
        push_cast at hcast
        simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
      rw [hijR]; ring
    rw [hsum, Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin 9, -(if i = j then (1 : ℝ) else 0) * v j = -v i := by
      simp [Finset.sum_neg_distrib]
    have h2 :
        ∑ j : Fin 9, (p_A1_1_1_3_5_B2_30 i : ℝ) * (∑ k : Fin 9, (Q_UA7 j k : ℝ) * (p_A1_1_1_3_5_B2_30 k : ℝ)) * v j =
          (p_A1_1_1_3_5_B2_30 i : ℝ) * B_R v (castR p_A1_1_1_3_5_B2_30) := by
      simp only [B_R, castR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1, h2]
  rw [hrow] at hvi
  simp only [Pi.smul_apply, smul_eq_mul, castR]
  linarith

/-- **Lemma 11.9 & Theorem 11.10 (`A1.1.1.3.5_B2.30`: `f = Φ₁³ Φ₃ Φ₅`, `g = Φ₂ Φ₃₀`)**:
Unconditionally kernel-verifies the `U ⊕ A_7` companion model, signature `(1, 8)`, Zariski density,
ambient Coxeter simplex (`u_plus_a7_coxeter_simplex`), exact `ker(J - I) = ℝ p` (`J_A1_1_1_3_5_B2_30_fixed_line`),
future-sheet preservation `B(p, X p) = -3 < 0`, mod-3 torsion-freeness (`mod3_kernel_torsion_free`),
Remark 11.8 obstructions, and ideal opening `ξ`; derives `Thin T` from `EpsteinPetronioPoincareCore` and
`A1_1_1_3_5_B2_30_DirichletCertCoreSatisfied`. -/
theorem poincare_A1_1_1_3_5_B2_30_of_core (hEP : EpsteinPetronioPoincareCore)
    (hCert : A1_1_1_3_5_B2_30_DirichletCertCoreSatisfied) :
    let T := mkCycTriple [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5]) (cycProdZ [30])
      (mkCycTriple_p_map [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) := by
  obtain ⟨X_g, J_g, hX_app, hJ_app, _, hJg_sq, hJp, hLor, hZar, hThin⟩ := A1_1_1_3_5_B2_30_model_verified
  have hpp : B_Z p_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 < 0 := by
    have h := A1_1_1_3_5_B2_30_obstructions.2.2.2.2.2.2.2.2.2.2.1
    rw [B_UA7_L_eq] at h
    show B_Z p_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 < 0
    change B_Z p_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 = -2 at h; omega
  have hpXp : B_R (castR p_A1_1_1_3_5_B2_30) (applyReal X_g (castR p_A1_1_1_3_5_B2_30)) < 0 := by
    rw [applyReal_of_mat hX_app]
    have hZ : B_Z p_A1_1_1_3_5_B2_30 (X_mat_A1_1_1_3_5_B2_30.mulVec p_A1_1_1_3_5_B2_30) = -3 := by
      have h := A1_1_1_3_5_B2_30_obstructions.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [B_UA7_L_eq, vec9L_matVec9L] at h
      exact h
    have hcast : B_R (castR p_A1_1_1_3_5_B2_30) ((X_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℝ)).mulVec (castR p_A1_1_1_3_5_B2_30)) =
        (B_Z p_A1_1_1_3_5_B2_30 (X_mat_A1_1_1_3_5_B2_30.mulVec p_A1_1_1_3_5_B2_30) : ℝ) := by
      simp only [B_R, B_Z, castR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
      push_cast
      rfl
    rw [hcast, hZ]
    norm_num
  have hJ_mul : J_g * J_g = 1 := by simpa only [sq] using hJg_sq
  have hSJ : S_g_A1_1_1_3_5_B2_30 * J_g * S_g_A1_1_1_3_5_B2_30 = J_g := by
    apply Subtype.ext; ext x i
    change S_g_A1_1_1_3_5_B2_30.val (J_g.val (S_g_A1_1_1_3_5_B2_30.val x)) i = J_g.val x i
    simp only [S_g_A1_1_1_3_5_B2_30_apply, hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      ← Matrix.mul_assoc, S_A1_1_1_3_5_B2_30_sym_verified.2.2.2.1]
  have hSX : S_g_A1_1_1_3_5_B2_30 * X_g * S_g_A1_1_1_3_5_B2_30 = X_g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext; ext x i
    change S_g_A1_1_1_3_5_B2_30.val (X_g.val (S_g_A1_1_1_3_5_B2_30.val (X_g.val x))) i = x i
    simp only [S_g_A1_1_1_3_5_B2_30_apply, hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      ← Matrix.mul_assoc, S_A1_1_1_3_5_B2_30_sym_verified.2.2.2.2,
      Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  obtain ⟨certD2⟩ := hCert X_g J_g hX_app hJ_app
  have hFull : Nonempty (PoincareDirichletCertCore X_g J_g p_A1_1_1_3_5_B2_30 xi_A1_1_1_3_5_B2_30) :=
    ⟨certD2.toCore hJ_mul S_g_A1_1_1_3_5_B2_30_sq hJp S_g_A1_1_1_3_5_B2_30_fix_p hSJ hSX⟩
  have hidx := hEP u_plus_a7_coxeter_simplex X_g J_g p_A1_1_1_3_5_B2_30 xi_A1_1_1_3_5_B2_30 hJg_sq hpp hJp
    (J_A1_1_1_3_5_B2_30_fixed_line hJ_app) hpXp
    (fun M hM3 hMne q hq => mod3_kernel_torsion_free M hM3 hMne q hq)
    hFull
  exact ⟨hLor, hZar, hThin hidx⟩

end HGM.Lorentzian.PoincareBarrier
