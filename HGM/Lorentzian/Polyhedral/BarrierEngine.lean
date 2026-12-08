import HGM.Lorentzian.CuspData.CuspReflection

/-!
# Part II, §11.2: Polyhedral Ping-Pong & Automaton Orbit-Barrier Certificates in `U ⊕ A_7`

This module formalizes **Lemma 6.6** (Polyhedral Ping-Pong and Automaton Orbit-Barrier Certificate
Lemma) and **Theorem 6.7** (the eight reflective degree-9 groups in `U ⊕ A_7`):

1. **Ambient `U ⊕ A_7` Geometry (unconditional):**
   - Exact Gram matrix `Q_UA7` (signature `(8, 1)`) and `G_UA7 = -Q_UA7` (signature `(1, 8)`),
   - Unconditional **reverse Cauchy–Schwarz** (`reverse_cauchy_schwarz`) on the future light cone
     via the explicit sum-of-squares decomposition of `U ⊕ A_7`,
   - Unconditional soundness of exact-integer Farkas / causal-cone implications
     (`farkas_implication_sound`) and cone disjointness (`farkas_disjoint_sound`),
   - Unconditional integral Eichler transvections `E_{u,v} ∈ IntOrthGroup G_UA7`, quadratic orbit
     formula `T^n(pX) = pX + n w_1 + n^2 w_2`, and the explicit ambient parabolic `ℤ²`
     (`ambient_parabolic_Z2`: `⟨E_{e_0, e_2}, E_{e_0, e_4}⟩ ≅ ℤ²`).
2. **Lemma 11.6 Soundness (unconditional):**
   - **Klein ping-pong & free-product obstruction (`pingpong_index_eq_zero`)**: proves
     `⟨J, X⟩ ≅ ℤ/2ℤ * ℤ/ordX ℤ` (injectivity of reduced alternating words) and derives
     `[O(U ⊕ A_7) : ⟨J, X⟩] = ∞` directly via an elementary centralizer-length pigeonhole proof
     against `ambient_parabolic_Z2` (zero external group theory).
   - **Single-cone and minimal-`J`-count DFA orbit barriers (`dfa_barrier_index_eq_zero`)**:
     proves `Γ · pX ⊆ {pX} ∪ ⋃_{k_0, q} X^{k_0}(D(A_q))` by strong induction on `J`-count using
     exact relator replacements, and derives `[O(U ⊕ A_7) : Γ] = ∞` from the quadratic Eichler
     escape via `OrbitBridge.index_eq_zero_of_tail_escape`.
3. **Theorem 6.7 (`polyhedral_deg9_eight_thin`):**
   - **Unconditionally kernel-verified** (`decide +kernel`, zero `native_decide`): all 8
     `U ⊕ A_7` companion models, unimodular orbit isometries `O_orig⁻¹ ∈ GL_9(ℤ)`, signatures
     `(1, 8)`, Zariski density, the exact relators `(g_1 g_3)^9 = (g_{17} g_{19})^9 = I` for
     `A1.1.1.3.12_B2.20`, AND the complete polyhedral ping-pong thinness proofs for the four compact cases
     **`A1.1.1.3.12_B2.30` (25 walls)**, **`A1.1.1.9_B2.24` (29 walls)**, **`A1.1.1.9_B2.20` (39 walls)**, and
     **`A1.1.1.7_B2.30` (57 walls)**.
   - **Explicit 1-to-1 external certificate hypotheses** (matching
     `certificates/polyhedral_barrier/data/*.json.gz`) for the four large-data certificates:
     `A1.1.1.7_B2.24` (383 walls), `A1.1.1.7_B2.20` (492 walls), `A1.1.1.9_B2.15` (1,469 walls), and `A1.1.1.3.12_B2.20`
     (19-state automaton, 3,828 walls).
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.OrbitBridge
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.SeparatorCert
open HGM.Lorentzian.CuspReflection
open scoped BigOperators Matrix

namespace HGM.Lorentzian.PolyhedralBarrier

/-! ### 1. Ambient `U ⊕ A_7` lattice, reverse Cauchy–Schwarz, and Farkas soundness -/

/-- The Gram matrix `Q_9 = U ⊕ A_7` of signature `(8, 1)`. -/
def Q_UA7 : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
    else if 2 ≤ i.val ∧ i.val = j.val then 2
    else if (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val) then -1
    else 0

/-- The negated Gram matrix `G_UA7 = -Q_UA7` of signature `(1, 8)`, matching `T.orthogonalForm`. -/
def G_UA7 : Matrix (Fin 9) (Fin 9) ℤ := -Q_UA7

theorem Q_UA7_symm : Q_UA7.transpose = Q_UA7 := by decide

theorem G_UA7_symm : G_UA7.transpose = G_UA7 := by
  simp only [G_UA7, Matrix.transpose_neg, Q_UA7_symm]

/-- Integer bilinear form `B(x, y) = xᵀ Q_UA7 y` of signature `(8, 1)`. -/
def B_Z (x y : Fin 9 → ℤ) : ℤ := dotProduct x (Q_UA7.mulVec y)

/-- Real bilinear form `B_R(x, y) = xᵀ Q_UA7 y` on `ℝ⁹`. -/
def B_R (x y : Fin 9 → ℝ) : ℝ := dotProduct x ((Q_UA7.map (Int.castRingHom ℝ)).mulVec y)

/-- Cast an integer vector in `ℤ⁹` to `ℝ⁹`. -/
def castR (x : Fin 9 → ℤ) : Fin 9 → ℝ := fun i => (x i : ℝ)

private theorem sum_fin9 {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i =
      f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ +
      (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ + f ⟨8, by decide⟩))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

theorem B_Z_symm (x y : Fin 9 → ℤ) : B_Z x y = B_Z y x := by
  simp only [B_Z, Matrix.dotProduct_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Q_UA7_symm]

theorem B_R_symm (x y : Fin 9 → ℝ) : B_R x y = B_R y x := by
  have hQ : (Q_UA7.map (Int.castRingHom ℝ)).transpose = Q_UA7.map (Int.castRingHom ℝ) := by
    rw [← Matrix.transpose_map, Q_UA7_symm]
  simp only [B_R, Matrix.dotProduct_mulVec]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ]

theorem B_R_cast (x y : Fin 9 → ℤ) : B_R (castR x) (castR y) = (B_Z x y : ℝ) := by
  simp [B_R, B_Z, castR, dotProduct, Matrix.mulVec]

theorem B_R_add_left (x y z : Fin 9 → ℝ) : B_R (x + y) z = B_R x z + B_R y z := by
  simp [B_R, add_dotProduct]

theorem B_R_add_right (x y z : Fin 9 → ℝ) : B_R x (y + z) = B_R x y + B_R x z := by
  simp [B_R, Matrix.mulVec_add, dotProduct_add]

theorem B_R_smul_left (c : ℝ) (x y : Fin 9 → ℝ) : B_R (c • x) y = c * B_R x y := by
  simp [B_R, smul_dotProduct, smul_eq_mul]

theorem B_R_smul_right (c : ℝ) (x y : Fin 9 → ℝ) : B_R x (c • y) = c * B_R x y := by
  simp [B_R, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem B_R_neg_right (x y : Fin 9 → ℝ) : B_R x (-y) = -B_R x y := by
  simp [B_R, Matrix.mulVec_neg, dotProduct_neg]

theorem B_R_zero_right (x : Fin 9 → ℝ) : B_R x 0 = 0 := by
  simp [B_R]

theorem B_R_orth {M : Matrix (Fin 9) (Fin 9) ℤ} (hM : M.transpose * Q_UA7 * M = Q_UA7)
    (x y : Fin 9 → ℝ) :
    B_R ((M.map (Int.castRingHom ℝ)).mulVec x) ((M.map (Int.castRingHom ℝ)).mulVec y) = B_R x y := by
  have hMR : (M.map (Int.castRingHom ℝ)).transpose * Q_UA7.map (Int.castRingHom ℝ) *
      M.map (Int.castRingHom ℝ) = Q_UA7.map (Int.castRingHom ℝ) := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hM]
  calc B_R ((M.map (Int.castRingHom ℝ)).mulVec x) ((M.map (Int.castRingHom ℝ)).mulVec y)
      = (x ᵥ* (M.map (Int.castRingHom ℝ)).transpose) ⬝ᵥ
          ((Q_UA7.map (Int.castRingHom ℝ) * M.map (Int.castRingHom ℝ)).mulVec y) := by
        rw [B_R, ← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = (x ᵥ* ((M.map (Int.castRingHom ℝ)).transpose *
          (Q_UA7.map (Int.castRingHom ℝ) * M.map (Int.castRingHom ℝ)))) ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = (x ᵥ* Q_UA7.map (Int.castRingHom ℝ)) ⬝ᵥ y := by rw [← Matrix.mul_assoc, hMR]
    _ = B_R x y := by rw [← Matrix.dotProduct_mulVec]; rfl

private theorem Q_UA7_map_mulVec_coord {R : Type*} [CommRing R] (y : Fin 9 → R) :
    (Q_UA7.map (Int.castRingHom R)).mulVec y 0 = y 1 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 1 = y 0 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 2 = 2 * y 2 - y 3 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 3 = -y 2 + 2 * y 3 - y 4 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 4 = -y 3 + 2 * y 4 - y 5 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 5 = -y 4 + 2 * y 5 - y 6 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 6 = -y 5 + 2 * y 6 - y 7 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 7 = -y 6 + 2 * y 7 - y 8 ∧
    (Q_UA7.map (Int.castRingHom R)).mulVec y 8 = -y 7 + 2 * y 8 := by
  have hf0 : (⟨0, by decide⟩ : Fin 9) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 9) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 9) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 9) = 3 := rfl
  have hf4 : (⟨4, by decide⟩ : Fin 9) = 4 := rfl
  have hf5 : (⟨5, by decide⟩ : Fin 9) = 5 := rfl
  have hf6 : (⟨6, by decide⟩ : Fin 9) = 6 := rfl
  have hf7 : (⟨7, by decide⟩ : Fin 9) = 7 := rfl
  have hf8 : (⟨8, by decide⟩ : Fin 9) = 8 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    simp only [Matrix.mulVec, dotProduct, sum_fin9, Matrix.map_apply, Q_UA7, Matrix.of_apply,
      Int.coe_castRingHom, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8]
    norm_num
    try ring)

theorem G_UA7_nondegenerate : (matBilin ℚ G_UA7).Nondegenerate := by
  have hleft : (matBilin ℚ G_UA7).SeparatingLeft := by
    intro x hx
    have hmapNeg : (-Q_UA7).map (Int.castRingHom ℚ) = -(Q_UA7.map (Int.castRingHom ℚ)) := by
      ext a b; simp
    have hev : ∀ j : Fin 9, (Q_UA7.map (Int.castRingHom ℚ)).mulVec x j = 0 := fun j => by
      have h0 := hx (Pi.single j 1)
      rw [(matBilin_isSymm ℚ G_UA7_symm).eq, matBilin_eq_dotProduct_mulVec] at h0
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G_UA7, hmapNeg,
        Matrix.neg_mulVec, Pi.neg_apply, neg_eq_zero] at h0
      exact h0
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := Q_UA7_map_mulVec_coord x
    have h0 := hev 0; rw [c0] at h0
    have h1 := hev 1; rw [c1] at h1
    have h2 := hev 2; rw [c2] at h2
    have h3 := hev 3; rw [c3] at h3
    have h4 := hev 4; rw [c4] at h4
    have h5 := hev 5; rw [c5] at h5
    have h6 := hev 6; rw [c6] at h6
    have h7 := hev 7; rw [c7] at h7
    have h8 := hev 8; rw [c8] at h8
    ext i; fin_cases i <;> simp <;> linarith
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  rw [(matBilin_isSymm ℚ G_UA7_symm).eq y x]; exact hy x

private def posWt (i : Fin 9) : ℝ := if i.val = 0 then 1 else 2

private def posCoord (x : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  match i.val with
  | 0 => x 0 + x 1
  | 1 => x 2
  | 2 => x 2 - x 3
  | 3 => x 3 - x 4
  | 4 => x 4 - x 5
  | 5 => x 5 - x 6
  | 6 => x 6 - x 7
  | 7 => x 7 - x 8
  | _ => x 8

private theorem B_R_eq_diag (x y : Fin 9 → ℝ) :
    2 * B_R x y = -(x 0 - x 1) * (y 0 - y 1) +
      ∑ i : Fin 9, posWt i * posCoord x i * posCoord y i := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := Q_UA7_map_mulVec_coord y
  simp only [B_R, dotProduct, sum_fin9, posWt, posCoord]
  change 2 * (x 0 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 0 +
      (x 1 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 1 +
      (x 2 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 2 +
      (x 3 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 3 +
      (x 4 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 4 +
      (x 5 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 5 +
      (x 6 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 6 +
      (x 7 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 7 +
      x 8 * (Q_UA7.map (Int.castRingHom ℝ)).mulVec y 8)))))))) = _
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]
  norm_num; ring

/-- **Unconditional Reverse Cauchy–Schwarz on `U ⊕ A_7`**:
If `p, x ∈ Int(C^+)` (`B(p,p) < 0, B(x,x) < 0, B(x,p) < 0`) and `c ∈ C^+` (`B(c,c) ≤ 0, B(c,p) < 0`),
then `B(x, c) < 0`. -/
theorem reverse_cauchy_schwarz {p x c : Fin 9 → ℝ}
    (hpp : B_R p p < 0) (hxx : B_R x x < 0) (hxp : B_R x p < 0)
    (hcc : B_R c c ≤ 0) (hcp : B_R c p < 0) :
    B_R x c < 0 := by
  let s : (Fin 9 → ℝ) → (Fin 9 → ℝ) → ℝ := fun u v =>
    ∑ i : Fin 9, (Real.sqrt (posWt i) * posCoord u i) * (Real.sqrt (posWt i) * posCoord v i)
  have hs_eq : ∀ u v, s u v = ∑ i : Fin 9, posWt i * posCoord u i * posCoord v i := fun u v => by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : 0 ≤ posWt i := by fin_cases i <;> simp [posWt]
    calc (Real.sqrt (posWt i) * posCoord u i) * (Real.sqrt (posWt i) * posCoord v i)
        = (Real.sqrt (posWt i) * Real.sqrt (posWt i)) * posCoord u i * posCoord v i := by ring
      _ = posWt i * posCoord u i * posCoord v i := by rw [Real.mul_self_sqrt hw]
  have hB : ∀ u v, 2 * B_R u v = -(u 0 - u 1) * (v 0 - v 1) + s u v := fun u v => by
    rw [hs_eq, B_R_eq_diag]
  have hs_nonneg : ∀ u, 0 ≤ s u u := fun u =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hCS : ∀ u v, (s u v) ^ 2 ≤ s u u * s v v := fun u v => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 9 => Real.sqrt (posWt i) * posCoord u i)
      (fun i : Fin 9 => Real.sqrt (posWt i) * posCoord v i)
    simpa only [s, sq] using h
  set tp := p 0 - p 1
  set tx := x 0 - x 1
  set tc := c 0 - c 1
  have hsp : s p p < tp ^ 2 := by have := hB p p; nlinarith
  have hsx : s x x < tx ^ 2 := by have := hB x x; nlinarith
  have hsc : s c c ≤ tc ^ 2 := by have := hB c c; nlinarith
  have htp_ne : tp ≠ 0 := by intro h; rw [h] at hsp; linarith [hs_nonneg p]
  have htx_ne : tx ≠ 0 := by intro h; rw [h] at hsx; linarith [hs_nonneg x]
  have htc_ne : tc ≠ 0 := by
    intro h; rw [h] at hsc
    have hsc0 : s c c = 0 := le_antisymm (by linarith) (hs_nonneg c)
    have hscp0 : s c p = 0 := by
      have := hCS c p; rw [hsc0, zero_mul] at this
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have h1 := hB c p; change 2 * B_R c p = -tc * tp + s c p at h1; rw [h, hscp0] at h1; linarith
  have hxp_pos : 0 < tx * tp := by
    have h1 := hB x p
    have h2 := hCS x p
    have h3 : s x x * s p p < (tx * tp) ^ 2 := by
      have hsp_nn := hs_nonneg p; have hsx_nn := hs_nonneg x
      have : s x x * s p p < tx ^ 2 * tp ^ 2 := by nlinarith
      linarith [show tx ^ 2 * tp ^ 2 = (tx * tp) ^ 2 by ring]
    nlinarith
  have hcp_pos : 0 < tc * tp := by
    have h1 := hB c p
    have h2 := hCS c p
    have h3 : s c c * s p p < (tc * tp) ^ 2 := by
      have hsp_nn := hs_nonneg p; have hsc_nn := hs_nonneg c
      have htc2_pos : 0 < tc ^ 2 := sq_pos_of_ne_zero htc_ne
      have htp2_pos : 0 < tp ^ 2 := sq_pos_of_ne_zero htp_ne
      rcases eq_or_lt_of_le hsc_nn with h0 | hpos
      · rw [← h0, zero_mul]; positivity
      · have : s c c * s p p < s c c * tp ^ 2 := mul_lt_mul_of_pos_left hsp hpos
        have : s c c * tp ^ 2 ≤ tc ^ 2 * tp ^ 2 := mul_le_mul_of_nonneg_right hsc htp2_pos.le
        nlinarith [show tc ^ 2 * tp ^ 2 = (tc * tp) ^ 2 by ring]
    nlinarith
  have hxc_pos : 0 < tx * tc := by
    have hmul : 0 < (tx * tp) * (tc * tp) := mul_pos hxp_pos hcp_pos
    have htp2 : 0 < tp ^ 2 := sq_pos_of_ne_zero htp_ne
    have heq : (tx * tp) * (tc * tp) = (tx * tc) * tp ^ 2 := by ring
    rw [heq] at hmul; exact (mul_pos_iff_of_pos_right htp2).mp hmul
  have hxc_cs : (s x c) ^ 2 < (tx * tc) ^ 2 := by
    have h2 := hCS x c
    have hsc_nn := hs_nonneg c; have hsx_nn := hs_nonneg x
    have htc2_pos : 0 < tc ^ 2 := sq_pos_of_ne_zero htc_ne
    have htx2_pos : 0 < tx ^ 2 := sq_pos_of_ne_zero htx_ne
    rcases eq_or_lt_of_le hsc_nn with h0 | hpos
    · rw [← h0, mul_zero] at h2; linarith [sq_pos_of_ne_zero (mul_ne_zero htx_ne htc_ne)]
    · have : s x x * s c c < tx ^ 2 * s c c := mul_lt_mul_of_pos_right hsx hpos
      have : tx ^ 2 * s c c ≤ tx ^ 2 * tc ^ 2 := mul_le_mul_of_nonneg_left hsc htx2_pos.le
      nlinarith [show tx ^ 2 * tc ^ 2 = (tx * tc) ^ 2 by ring]
  have h1 := hB x c
  nlinarith

theorem reverse_cauchy_schwarz_nonpos {p x c : Fin 9 → ℝ}
    (hpp : B_R p p < 0) (hxx : B_R x x < 0) (hxp : B_R x p < 0)
    (hc : c = 0 ∨ (B_R c c ≤ 0 ∧ B_R c p < 0)) :
    B_R x c ≤ 0 := by
  rcases hc with rfl | ⟨hcc, hcp⟩
  · rw [B_R_zero_right]
  · exact (reverse_cauchy_schwarz hpp hxx hxp hcc hcp).le

/-- Open polyhedral cone `D(A) = {x ∈ Int(C^+) : B(x, a) < 0 ∀ a ∈ A}` in `ℝ⁹`. -/
def D_cone (pX : Fin 9 → ℤ) (A : List (Fin 9 → ℤ)) : Set (Fin 9 → ℝ) :=
  { x | B_R x x < 0 ∧ B_R x (castR pX) < 0 ∧ ∀ a ∈ A, B_R x (castR a) < 0 }

/-- An orthogonal integer matrix preserving the future sheet (`B(M pX, pX) < 0`) preserves `Int(C^+)`. -/
theorem orth_preserves_future {M : Matrix (Fin 9) (Fin 9) ℤ} {pX : Fin 9 → ℤ}
    (hM : M.transpose * Q_UA7 * M = Q_UA7)
    (hpp : B_Z pX pX < 0) (hsheet : B_Z pX (M.mulVec pX) < 0)
    {x : Fin 9 → ℝ} (hxx : B_R x x < 0) (hxp : B_R x (castR pX) < 0) :
    B_R ((M.map (Int.castRingHom ℝ)).mulVec x) ((M.map (Int.castRingHom ℝ)).mulVec x) < 0 ∧
    B_R ((M.map (Int.castRingHom ℝ)).mulVec x) (castR pX) < 0 := by
  refine ⟨by rw [B_R_orth hM]; exact hxx, ?_⟩
  have hMR : (M.map (Int.castRingHom ℝ)).mulVec (castR pX) = castR (M.mulVec pX) := by
    ext i; simp [castR, Matrix.mulVec, dotProduct]
  have hppR : B_R (castR pX) (castR pX) < 0 := by rw [B_R_cast]; exact_mod_cast hpp
  have hshR : B_R (castR pX) ((M.map (Int.castRingHom ℝ)).mulVec (castR pX)) < 0 := by
    rw [hMR, B_R_cast]; exact_mod_cast hsheet
  have hMx_Mp : B_R ((M.map (Int.castRingHom ℝ)).mulVec x)
      ((M.map (Int.castRingHom ℝ)).mulVec (castR pX)) < 0 := by
    rw [B_R_orth hM]; exact hxp
  have hMp_Mp : B_R ((M.map (Int.castRingHom ℝ)).mulVec (castR pX))
      ((M.map (Int.castRingHom ℝ)).mulVec (castR pX)) < 0 := by
    rw [B_R_orth hM]; exact hppR
  exact reverse_cauchy_schwarz hMp_Mp (by rw [B_R_orth hM]; exact hxx) hMx_Mp hppR.le hshR

/-- **Unconditional Soundness of Integer Farkas / Causal-Cone Implication (`eq:integer-farkas`)**. -/
theorem farkas_implication_sound {pX b : Fin 9 → ℤ} {A : List (Fin 9 → ℤ)}
    (hpp : B_Z pX pX < 0) (D : ℤ) (hD : 0 < D) (terms : List (ℕ × ℤ))
    (hterms : ∀ t ∈ terms, t.1 < A.length ∧ 0 < t.2)
    (c : Fin 9 → ℤ)
    (hc_eq : ∀ i : Fin 9, c i = D * b i - (terms.map fun t => t.2 * (A.getD t.1 0) i).sum)
    (hc_ok : (c = 0 ∧ terms ≠ []) ∨ (B_Z c c ≤ 0 ∧ B_Z c pX < 0))
    {x : Fin 9 → ℝ} (hx : x ∈ D_cone pX A) :
    B_R x (castR b) < 0 := by
  have hsum_vec : ∀ L : List (ℕ × ℤ), (∀ t ∈ L, t.1 < A.length ∧ 0 < t.2) →
      B_R x (castR fun i => (L.map fun t => t.2 * (A.getD t.1 0) i).sum) ≤ 0 ∧
      (L ≠ [] → B_R x (castR fun i => (L.map fun t => t.2 * (A.getD t.1 0) i).sum) < 0) := by
    intro L
    induction L with
    | nil =>
      intro _
      have h0 : castR (fun _ => (0 : ℤ)) = 0 := by ext i; simp [castR]
      refine ⟨by simp only [List.map_nil, List.sum_nil]; rw [h0, B_R_zero_right], fun h => absurd rfl h⟩
    | cons t ts ih =>
      intro hL
      have ht := hL t (List.mem_cons_self ..)
      have hts := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
      have hmem : A.getD t.1 0 ∈ A := by
        rw [List.getD_eq_getElem?_getD]
        rcases hget : A[t.1]? with _ | v
        · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
        · simp [List.mem_of_getElem? hget]
      have hsplit : castR (fun i => ((t :: ts).map fun u => u.2 * (A.getD u.1 0) i).sum) =
          (t.2 : ℝ) • castR (A.getD t.1 0) +
          castR (fun i => (ts.map fun u => u.2 * (A.getD u.1 0) i).sum) := by
        ext i; simp [castR]
      rw [hsplit, B_R_add_right, B_R_smul_right]
      have hterm_neg : (t.2 : ℝ) * B_R x (castR (A.getD t.1 0)) < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast ht.2) (hx.2.2 _ hmem)
      exact ⟨by linarith [hts.1], fun _ => by linarith [hts.1]⟩
  have hlin : (D : ℝ) * B_R x (castR b) =
      B_R x (castR fun i => (terms.map fun t => t.2 * (A.getD t.1 0) i).sum) + B_R x (castR c) := by
    have hvec : (D : ℝ) • castR b =
        castR (fun i => (terms.map fun t => t.2 * (A.getD t.1 0) i).sum) + castR c := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, castR, hc_eq i]; push_cast; ring
    rw [← B_R_smul_right, hvec, B_R_add_right]
  have hsum := hsum_vec terms hterms
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDB_neg : (D : ℝ) * B_R x (castR b) < 0 := by
    rcases hc_ok with ⟨rfl, hne⟩ | ⟨hcc, hcp⟩
    · have hc0 : castR (0 : Fin 9 → ℤ) = 0 := by ext i; simp [castR]
      rw [hlin, hc0, B_R_zero_right, add_zero]; exact hsum.2 hne
    · have hppR : B_R (castR pX) (castR pX) < 0 := by rw [B_R_cast]; exact_mod_cast hpp
      have hccR : B_R (castR c) (castR c) ≤ 0 := by rw [B_R_cast]; exact_mod_cast hcc
      have hcpR : B_R (castR c) (castR pX) < 0 := by rw [B_R_cast]; exact_mod_cast hcp
      have hxc := reverse_cauchy_schwarz hppR hx.1 hx.2.1 hccR hcpR
      linarith [hsum.1]
  nlinarith

/-- **Unconditional Soundness of Integer Disjointness Certificates**:
certifies `D_cone pX A ∩ Xk(D_cone pX A) = ∅`. -/
theorem farkas_disjoint_sound {pX : Fin 9 → ℤ} {A : List (Fin 9 → ℤ)}
    {Xk : Matrix (Fin 9) (Fin 9) ℤ}
    (hpp : B_Z pX pX < 0) (hXk_orth : Xk.transpose * Q_UA7 * Xk = Q_UA7)
    (D1 D2 : ℤ) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (lams mus : List (ℕ × ℤ)) (hne : lams ≠ [] ∨ mus ≠ [])
    (hlams : ∀ t ∈ lams, t.1 < A.length ∧ 0 < t.2)
    (hmus : ∀ t ∈ mus, t.1 < A.length ∧ 0 < t.2)
    (c : Fin 9 → ℤ)
    (hc_eq : ∀ i : Fin 9, c i =
      -(D2 * (lams.map fun t => t.2 * (A.getD t.1 0) i).sum +
        D1 * (mus.map fun t => t.2 * (Xk.mulVec (A.getD t.1 0)) i).sum))
    (hc_ok : c = 0 ∨ (B_Z c c ≤ 0 ∧ B_Z c pX < 0))
    {x y : Fin 9 → ℝ} (hx : x ∈ D_cone pX A) (hy : y ∈ D_cone pX A)
    (hxy : x = (Xk.map (Int.castRingHom ℝ)).mulVec y) : False := by
  have hBx_Xka : ∀ a ∈ A, B_R x (castR (Xk.mulVec a)) < 0 := fun a ha => by
    have hM : castR (Xk.mulVec a) = (Xk.map (Int.castRingHom ℝ)).mulVec (castR a) := by
      ext i; simp [castR, Matrix.mulVec, dotProduct]
    rw [hxy, hM, B_R_orth hXk_orth]; exact hy.2.2 a ha
  have hsum_neg : ∀ (f : (Fin 9 → ℤ) → (Fin 9 → ℤ)), (∀ a ∈ A, B_R x (castR (f a)) < 0) →
      ∀ L : List (ℕ × ℤ), (∀ t ∈ L, t.1 < A.length ∧ 0 < t.2) →
        B_R x (castR fun i => (L.map fun t => t.2 * (f (A.getD t.1 0)) i).sum) ≤ 0 ∧
        (L ≠ [] → B_R x (castR fun i => (L.map fun t => t.2 * (f (A.getD t.1 0)) i).sum) < 0) := by
    intro f hf L
    induction L with
    | nil =>
      intro _
      have h0 : castR (fun _ => (0 : ℤ)) = 0 := by ext i; simp [castR]
      exact ⟨by simp only [List.map_nil, List.sum_nil]; rw [h0, B_R_zero_right], fun h => absurd rfl h⟩
    | cons t ts ih =>
      intro hL
      have ht := hL t (List.mem_cons_self ..)
      have hts := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
      have hmem : A.getD t.1 0 ∈ A := by
        rw [List.getD_eq_getElem?_getD]
        rcases hget : A[t.1]? with _ | v
        · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
        · simp [List.mem_of_getElem? hget]
      have hsplit : castR (fun i => ((t :: ts).map fun u => u.2 * (f (A.getD u.1 0)) i).sum) =
          (t.2 : ℝ) • castR (f (A.getD t.1 0)) +
          castR (fun i => (ts.map fun u => u.2 * (f (A.getD u.1 0)) i).sum) := by
        ext i; simp [castR]
      rw [hsplit, B_R_add_right, B_R_smul_right]
      have hterm : (t.2 : ℝ) * B_R x (castR (f (A.getD t.1 0))) < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast ht.2) (hf _ hmem)
      exact ⟨by linarith [hts.1], fun _ => by linarith [hts.1]⟩
  have hL := hsum_neg (fun v => v) hx.2.2 lams hlams
  have hM := hsum_neg (Xk.mulVec) hBx_Xka mus hmus
  have hBxc_pos : 0 < B_R x (castR c) := by
    have hvec : castR c =
        -((D2 : ℝ) • castR (fun i => (lams.map fun t => t.2 * (A.getD t.1 0) i).sum) +
          (D1 : ℝ) • castR (fun i => (mus.map fun t => t.2 * (Xk.mulVec (A.getD t.1 0)) i).sum)) := by
      ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, castR, hc_eq i]
      push_cast; ring
    rw [hvec, B_R_neg_right, B_R_add_right, B_R_smul_right, B_R_smul_right]
    have hD1R : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
    have hD2R : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2
    rcases hne with h1 | h2
    · have := mul_neg_of_pos_of_neg hD2R (hL.2 h1)
      have := mul_nonpos_of_nonneg_of_nonpos hD1R.le hM.1
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hD2R.le hL.1
      have := mul_neg_of_pos_of_neg hD1R (hM.2 h2)
      linarith
  have hBxc_nonpos : B_R x (castR c) ≤ 0 := by
    have hppR : B_R (castR pX) (castR pX) < 0 := by rw [B_R_cast]; exact_mod_cast hpp
    refine reverse_cauchy_schwarz_nonpos hppR hx.1 hx.2.1 ?_
    rcases hc_ok with rfl | ⟨hcc, hcp⟩
    · left; ext i; simp [castR]
    · right; rw [B_R_cast, B_R_cast]; exact ⟨by exact_mod_cast hcc, by exact_mod_cast hcp⟩
  linarith

/-! ### 2. Integral Eichler transvections & explicit ambient parabolic `ℤ²` -/

/-- Exact integer Eichler transvection matrix `E_{u, v}(x) = x + B(x,v)u - B(x,u)v - h B(x,u) u`
for `B(u,u) = 0`, `B(u,v) = 0`, `B(v,v) = 2 h`. -/
def eichlerMat (u v : Fin 9 → ℤ) (h : ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
    B_Z (Pi.single j 1) v * u i -
    B_Z (Pi.single j 1) u * v i -
    h * B_Z (Pi.single j 1) u * u i

theorem eichlerMat_mulVec (u v : Fin 9 → ℤ) (h : ℤ) (x : Fin 9 → ℤ) :
    (eichlerMat u v h).mulVec x =
      fun i => x i + B_Z x v * u i - B_Z x u * v i - h * B_Z x u * u i := by
  ext i
  have hlin : ∀ w : Fin 9 → ℤ, (∑ j : Fin 9, B_Z (Pi.single j 1) w * x j) = B_Z x w := fun w => by
    simp only [B_Z, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [eichlerMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hexp : (∑ j : Fin 9, ((if i = j then (1 : ℤ) else 0) + B_Z (Pi.single j 1) v * u i -
      B_Z (Pi.single j 1) u * v i - h * B_Z (Pi.single j 1) u * u i) * x j) =
      (∑ j : Fin 9, if i = j then x j else 0) +
      (∑ j : Fin 9, B_Z (Pi.single j 1) v * x j) * u i -
      (∑ j : Fin 9, B_Z (Pi.single j 1) u * x j) * v i -
      h * (∑ j : Fin 9, B_Z (Pi.single j 1) u * x j) * u i := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by by_cases hij : i = j <;> simp [hij] <;> ring
  rw [hexp, hlin v, hlin u, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem eichlerMat_orth (u v : Fin 9 → ℤ) (h : ℤ)
    (huu : B_Z u u = 0) (huv : B_Z u v = 0) (hvv : B_Z v v = 2 * h) :
    (eichlerMat u v h).transpose * Q_UA7 * (eichlerMat u v h) = Q_UA7 := by
  have hB_pres : ∀ x y : Fin 9 → ℤ,
      B_Z ((eichlerMat u v h).mulVec x) ((eichlerMat u v h).mulVec y) = B_Z x y := fun x y => by
    rw [eichlerMat_mulVec, eichlerMat_mulVec]
    have hB_add : ∀ a b c : Fin 9 → ℤ, B_Z (a + b) c = B_Z a c + B_Z b c := fun a b c => by simp [B_Z, add_dotProduct]
    have hB_sub : ∀ a b c : Fin 9 → ℤ, B_Z (a - b) c = B_Z a c - B_Z b c := fun a b c => by simp [B_Z, sub_dotProduct]
    have hB_smul : ∀ (k : ℤ) (a c : Fin 9 → ℤ), B_Z (k • a) c = k * B_Z a c := fun k a c => by
      simp only [B_Z, smul_dotProduct, smul_eq_mul]
    have hB_addR : ∀ a b c : Fin 9 → ℤ, B_Z a (b + c) = B_Z a b + B_Z a c := fun a b c => by rw [B_Z_symm, hB_add, B_Z_symm b, B_Z_symm c]
    have hB_subR : ∀ a b c : Fin 9 → ℤ, B_Z a (b - c) = B_Z a b - B_Z a c := fun a b c => by rw [B_Z_symm, hB_sub, B_Z_symm b, B_Z_symm c]
    have hB_smulR : ∀ (k : ℤ) (a c : Fin 9 → ℤ), B_Z a (k • c) = k * B_Z a c := fun k a c => by rw [B_Z_symm, hB_smul, B_Z_symm c]
    have hx' : (fun i => x i + B_Z x v * u i - B_Z x u * v i - h * B_Z x u * u i) =
        x + (B_Z x v - h * B_Z x u) • u - (B_Z x u) • v := by ext i; simp; ring
    have hy' : (fun i => y i + B_Z y v * u i - B_Z y u * v i - h * B_Z y u * u i) =
        y + (B_Z y v - h * B_Z y u) • u - (B_Z y u) • v := by ext i; simp; ring
    rw [hx', hy', hB_sub, hB_add, hB_smul, hB_smul,
      hB_subR, hB_addR, hB_smulR, hB_smulR,
      hB_subR, hB_addR, hB_smulR, hB_smulR,
      hB_subR, hB_addR, hB_smulR, hB_smulR,
      huu, huv, hvv, B_Z_symm v u, huv, B_Z_symm u y, B_Z_symm v y]
    ring
  ext i j
  have hij := hB_pres (Pi.single i 1) (Pi.single j 1)
  have hL : B_Z ((eichlerMat u v h).mulVec (Pi.single i 1)) ((eichlerMat u v h).mulVec (Pi.single j 1)) =
      ((eichlerMat u v h).transpose * Q_UA7 * eichlerMat u v h) i j := by
    simp only [B_Z, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR : B_Z (Pi.single i 1) (Pi.single j 1) = Q_UA7 i j := by
    simp [B_Z, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hL, ← hR]; exact hij

theorem eichlerMat_mul_inv (u v : Fin 9 → ℤ) (h : ℤ)
    (huu : B_Z u u = 0) (huv : B_Z u v = 0) (hvv : B_Z v v = 2 * h) :
    eichlerMat u (-v) h * eichlerMat u v h = 1 ∧
    eichlerMat u v h * eichlerMat u (-v) h = 1 := by
  have hstep : ∀ w : Fin 9 → ℤ, B_Z u w = 0 → B_Z w w = 2 * h →
      ∀ x : Fin 9 → ℤ, (eichlerMat u (-w) h).mulVec ((eichlerMat u w h).mulVec x) = x := by
    intro w huw hww x
    rw [eichlerMat_mulVec, eichlerMat_mulVec]
    set y := fun i => x i + B_Z x w * u i - B_Z x u * w i - h * B_Z x u * u i
    have hy_eq : y = x + (B_Z x w - h * B_Z x u) • u - (B_Z x u) • w := by ext i; simp [y]; ring
    have hB_add : ∀ a b c : Fin 9 → ℤ, B_Z (a + b) c = B_Z a c + B_Z b c := fun a b c => by simp [B_Z, add_dotProduct]
    have hB_sub : ∀ a b c : Fin 9 → ℤ, B_Z (a - b) c = B_Z a c - B_Z b c := fun a b c => by simp [B_Z, sub_dotProduct]
    have hB_smul : ∀ (k : ℤ) (a c : Fin 9 → ℤ), B_Z (k • a) c = k * B_Z a c := fun k a c => by
      simp only [B_Z, smul_dotProduct, smul_eq_mul]
    have hyu : B_Z y u = B_Z x u := by
      rw [hy_eq, hB_sub, hB_add, hB_smul, hB_smul, huu, B_Z_symm w u, huw]; ring
    have hyw : B_Z y (-w) = -B_Z x w + 2 * h * B_Z x u := by
      have hneg : ∀ a : Fin 9 → ℤ, B_Z a (-w) = -B_Z a w := fun a => by simp [B_Z, Matrix.mulVec_neg, dotProduct_neg]
      rw [hneg, hy_eq, hB_sub, hB_add, hB_smul, hB_smul, huw, hww]; ring
    ext i; simp only [y, hyu, hyw, Pi.neg_apply]; ring
  constructor <;> (
    ext i j
    have hv' : B_Z u (-v) = 0 := by simp [B_Z, Matrix.mulVec_neg, dotProduct_neg]; exact huv
    have hvv' : B_Z (-v) (-v) = 2 * h := by
      simp [B_Z, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]; exact hvv
    have h1 := congrFun (hstep v huv hvv (Pi.single j 1)) i
    have h2 := congrFun (hstep (-v) hv' hvv' (Pi.single j 1)) i
    simp only [neg_neg] at h2
    rw [Matrix.mulVec_mulVec] at h1 h2
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at h1 h2 ⊢
    first | exact h1 | exact h2)

/-- Integral Eichler transvection as an element of `IntOrthGroup G_UA7`. -/
def eichlerElem (u v : Fin 9 → ℤ) (h : ℤ)
    (huu : B_Z u u = 0) (huv : B_Z u v = 0) (hvv : B_Z v v = 2 * h) :
    IntOrthGroup G_UA7 :=
  intOrthOfMat G_UA7 (eichlerMat u v h) (eichlerMat u (-v) h)
    (eichlerMat_mul_inv u v h huu huv hvv).1
    (eichlerMat_mul_inv u v h huu huv hvv).2
    (by
      have := eichlerMat_orth u v h huu huv hvv
      simp only [G_UA7, Matrix.mul_neg, Matrix.neg_mul, this])

/-- Exact quadratic orbit formula for powers of an Eichler transvection:
`(E_{u,v})^n (x) = x + n w_1 + n^2 w_2`. -/
theorem eichler_pow_apply (u v : Fin 9 → ℤ) (h : ℤ)
    (huu : B_Z u u = 0) (huv : B_Z u v = 0) (hvv : B_Z v v = 2 * h)
    (x : Fin 9 → ℤ) (n : ℕ) :
    ((eichlerElem u v h huu huv hvv ^ n).val (castVec ℚ x)) =
      castVec ℚ (fun i => x i + (n : ℤ) * (B_Z x v * u i - B_Z x u * v i) +
        ((n : ℤ) * (n : ℤ)) * (h * (-B_Z x u) * u i)) := by
  have hB_add : ∀ a b c : Fin 9 → ℤ, B_Z (a + b) c = B_Z a c + B_Z b c := fun a b c => by simp [B_Z, add_dotProduct]
  have hB_smul : ∀ (k : ℤ) (a c : Fin 9 → ℤ), B_Z (k • a) c = k * B_Z a c := fun k a c => by
    simp only [B_Z, smul_dotProduct, smul_eq_mul]
  induction n with
  | zero => ext i; simp [castVec]
  | succ n ih =>
    rw [pow_succ']
    change (eichlerElem u v h huu huv hvv).val ((eichlerElem u v h huu huv hvv ^ n).val (castVec ℚ x)) = _
    rw [ih, eichlerElem, intOrthOfMat_apply]
    set y : Fin 9 → ℤ := fun i => x i + (n : ℤ) * (B_Z x v * u i - B_Z x u * v i) +
      ((n : ℤ) * (n : ℤ)) * (h * (-B_Z x u) * u i)
    have hmul : ((eichlerMat u v h).map (Int.castRingHom ℚ)).mulVec (castVec ℚ y) =
        castVec ℚ ((eichlerMat u v h).mulVec y) := by
      ext i; simp [castVec, Matrix.mulVec, dotProduct]
    rw [hmul, eichlerMat_mulVec]
    have hy_eq : y = x + ((n : ℤ) * B_Z x v - (n : ℤ) * (n : ℤ) * h * B_Z x u) • u +
        (-((n : ℤ) * B_Z x u)) • v := by ext i; simp [y]; ring
    have hyu : B_Z y u = B_Z x u := by
      rw [hy_eq, hB_add, hB_add, hB_smul, hB_smul, huu, B_Z_symm v u, huv]; ring
    have hyv : B_Z y v = B_Z x v - 2 * (n : ℤ) * h * B_Z x u := by
      rw [hy_eq, hB_add, hB_add, hB_smul, hB_smul, huv, hvv]; ring
    ext i; simp only [castVec, y, hyu, hyv]; push_cast; ring

/-- **Unconditional Ambient Parabolic `ℤ²` in `IntOrthGroup G_UA7`**:
`T_1 = E_{e_0, e_2}` and `T_2 = E_{e_0, e_4}` commute and generate a free abelian `ℤ²`. -/
theorem ambient_parabolic_Z2 :
    ∃ T₁ T₂ : IntOrthGroup G_UA7,
      T₁ * T₂ = T₂ * T₁ ∧
      ∀ a b : ℤ, T₁ ^ a * T₂ ^ b = 1 → a = 0 ∧ b = 0 := by
  let e0 : Fin 9 → ℤ := Pi.single 0 1
  let e1 : Fin 9 → ℤ := Pi.single 1 1
  let e2 : Fin 9 → ℤ := Pi.single 2 1
  let e4 : Fin 9 → ℤ := Pi.single 4 1
  have h00 : B_Z e0 e0 = 0 := by decide
  have h02 : B_Z e0 e2 = 0 := by decide
  have h04 : B_Z e0 e4 = 0 := by decide
  have h22 : B_Z e2 e2 = 2 * 1 := by decide
  have h44 : B_Z e4 e4 = 2 * 1 := by decide
  let T₁ := eichlerElem e0 e2 1 h00 h02 h22
  let T₂ := eichlerElem e0 e4 1 h00 h04 h44
  have hcomm_mat : eichlerMat e0 e2 1 * eichlerMat e0 e4 1 = eichlerMat e0 e4 1 * eichlerMat e0 e2 1 := by
    decide
  have hcomm : T₁ * T₂ = T₂ * T₁ := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    change T₁.val (T₂.val x) = T₂.val (T₁.val x)
    simp only [T₁, T₂, eichlerElem, intOrthOfMat_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul,
      hcomm_mat]
  have hpow_z : ∀ (v : Fin 9 → ℤ) (h0v : B_Z e0 v = 0) (hvv : B_Z v v = 2 * 1) (k : ℤ),
      ((eichlerElem e0 v 1 h00 h0v hvv ^ k).val (castVec ℚ e1)) =
        castVec ℚ (fun i => e1 i + k * (B_Z e1 v * e0 i - B_Z e1 e0 * v i) +
          (k * k) * (1 * (-B_Z e1 e0) * e0 i)) := by
    intro v h0v hvv k
    cases k with
    | ofNat n => simpa using eichler_pow_apply e0 v 1 h00 h0v hvv e1 n
    | negSucc n =>
      have h0mv : B_Z e0 (-v) = 0 := by simp [B_Z, Matrix.mulVec_neg, dotProduct_neg]; exact h0v
      have hmvmv : B_Z (-v) (-v) = 2 * 1 := by
        unfold B_Z; rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]; exact hvv
      have hinv : (eichlerElem e0 v 1 h00 h0v hvv)⁻¹ = eichlerElem e0 (-v) 1 h00 h0mv hmvmv := by
        symm
        apply eq_inv_of_mul_eq_one_left
        apply Subtype.ext; apply LinearEquiv.ext; intro x
        change (eichlerElem e0 (-v) 1 h00 h0mv hmvmv).val ((eichlerElem e0 v 1 h00 h0v hvv).val x) = x
        simp only [eichlerElem, intOrthOfMat_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul,
          (eichlerMat_mul_inv e0 v 1 h00 h0v hvv).1,
          Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
      rw [zpow_negSucc, ← inv_pow, hinv, eichler_pow_apply]
      have hnegB : B_Z e1 (-v) = -B_Z e1 v := by simp [B_Z, Matrix.mulVec_neg, dotProduct_neg]
      ext i; simp only [castVec, hnegB, Pi.neg_apply, Int.negSucc_eq]; push_cast; ring
  have h10 : B_Z e1 e0 = 1 := by decide
  have h12 : B_Z e1 e2 = 0 := by decide
  have h14 : B_Z e1 e4 = 0 := by decide
  refine ⟨T₁, T₂, hcomm, fun a b hab => ?_⟩
  have hev := congrArg (fun g : IntOrthGroup G_UA7 => g.val (castVec ℚ e1)) hab
  change (T₁ ^ a).val ((T₂ ^ b).val (castVec ℚ e1)) = castVec ℚ e1 at hev
  rw [hpow_z e4 h04 h44 b] at hev
  have h24 : B_Z e4 e2 = 0 := by decide
  have hev2 : (T₁ ^ a).val (castVec ℚ (fun i => e1 i + b * (0 * e0 i - 1 * e4 i) + b * b * (1 * -1 * e0 i))) =
      castVec ℚ (fun i => e1 i - a * e2 i - b * e4 i - (a * a + b * b) * e0 i) := by
    have hsplit : castVec ℚ (fun i => e1 i + b * (0 * e0 i - 1 * e4 i) + b * b * (1 * -1 * e0 i)) =
        castVec ℚ e1 + (-b : ℚ) • castVec ℚ e4 + (-(b * b) : ℚ) • castVec ℚ e0 := by
      ext i; simp [castVec]
    have hT1_fix : ∀ (w : Fin 9 → ℤ), T₁.val (castVec ℚ w) = castVec ℚ w →
        ∀ k : ℤ, (T₁ ^ k).val (castVec ℚ w) = castVec ℚ w := fun w hw k => by
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast]
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ']; exact (congrArg T₁.val ih).trans hw
      | negSucc n =>
        have hinv1 : T₁⁻¹.val (castVec ℚ w) = castVec ℚ w := by
          have := congrArg (T₁⁻¹).val hw
          simpa [← LinearEquiv.mul_apply] using this.symm
        rw [zpow_negSucc, ← inv_pow]
        induction (n + 1) with
        | zero => rfl
        | succ n ih => rw [pow_succ']; exact (congrArg T₁⁻¹.val ih).trans hinv1
    have hT1_e0 : (T₁ ^ a).val (castVec ℚ e0) = castVec ℚ e0 := hT1_fix e0 (by
      simp only [T₁, eichlerElem, intOrthOfMat_apply]
      have hm : ((eichlerMat e0 e2 1).map (Int.castRingHom ℚ)).mulVec (castVec ℚ e0) =
          castVec ℚ ((eichlerMat e0 e2 1).mulVec e0) := by ext i; simp [castVec, Matrix.mulVec, dotProduct]
      rw [hm, eichlerMat_mulVec]; ext i; simp [castVec, h00, h02]) a
    have hT1_e4 : (T₁ ^ a).val (castVec ℚ e4) = castVec ℚ e4 := hT1_fix e4 (by
      simp only [T₁, eichlerElem, intOrthOfMat_apply]
      have hm : ((eichlerMat e0 e2 1).map (Int.castRingHom ℚ)).mulVec (castVec ℚ e4) =
          castVec ℚ ((eichlerMat e0 e2 1).mulVec e4) := by ext i; simp [castVec, Matrix.mulVec, dotProduct]
      rw [hm, eichlerMat_mulVec]; ext i; simp [castVec, B_Z_symm e4 e0, h04, h24]) a
    rw [hsplit, map_add, map_add, map_smul, map_smul, hpow_z e2 h02 h22 a, hT1_e4, hT1_e0]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, castVec, h10, h12]; push_cast; ring
  rw [h14, h10] at hev
  rw [hev2] at hev
  have hc2 := congrFun hev 2
  have hc4 := congrFun hev 4
  simp only [castVec, e0, e1, e2, e4, Pi.single_apply,
    show (2 : Fin 9) ≠ 0 by decide, show (2 : Fin 9) ≠ 1 by decide, show (2 : Fin 9) ≠ 4 by decide,
    show (4 : Fin 9) ≠ 0 by decide, show (4 : Fin 9) ≠ 1 by decide, show (4 : Fin 9) ≠ 2 by decide,
    ↓reduceIte] at hc2 hc4
  norm_num at hc2 hc4
  exact ⟨hc2, hc4⟩

/-! ### 3. Unconditional Klein Ping-Pong & Free-Product-vs-`ℤ²` Obstruction -/

/-- Letters of reduced alternating words in `ℤ/2ℤ * ℤ/ordX ℤ`. -/
inductive AltLetter (ordX : ℕ) : Type
  | J : AltLetter ordX
  | X (k : Fin ordX) (hk : k.val ≠ 0) : AltLetter ordX
  deriving DecidableEq

/-- Finiteness of the alphabet `AltLetter ordX`. -/
instance instFiniteAltLetter (ordX : ℕ) : Finite (AltLetter ordX) := by
  let f : AltLetter ordX → Option (Fin ordX) := fun
    | .J => none
    | .X k _ => some k
  refine Finite.of_injective f fun a b hab => ?_
  cases a <;> cases b <;> simp [f] at hab
  · rfl
  · cases hab; rfl

/-- Whether two adjacent letters have different types (alternating / reduced). -/
def AltLetter.diffType {ordX : ℕ} : AltLetter ordX → AltLetter ordX → Prop
  | .J, .X _ _ => True
  | .X _ _, .J => True
  | _, _ => False

/-- A word is reduced if adjacent letters alternate between `J` and `X^k` (`1 ≤ k < ordX`). -/
def IsReduced {ordX : ℕ} : List (AltLetter ordX) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.diffType b ∧ IsReduced (b :: rest)

def AltLetter.inv {ordX : ℕ} (_hord : 0 < ordX) : AltLetter ordX → AltLetter ordX
  | .J => .J
  | .X k hk => .X ⟨ordX - k.val, by omega⟩ (by dsimp only; omega)

def invWord {ordX : ℕ} (hord : 0 < ordX) (w : List (AltLetter ordX)) : List (AltLetter ordX) :=
  w.reverse.map (AltLetter.inv hord)

def evalLetter {G : Type*} [Group G] {ordX : ℕ} (Jg Xg : G) : AltLetter ordX → G
  | .J => Jg
  | .X k _ => Xg ^ k.val

def evalWord {G : Type*} [Group G] {ordX : ℕ} (Jg Xg : G) : List (AltLetter ordX) → G
  | [] => 1
  | a :: rest => evalLetter Jg Xg a * evalWord Jg Xg rest

/-- Prepend a single letter while maintaining `IsReduced`. -/
def mulLetter {ordX : ℕ} (hord : 0 < ordX) : AltLetter ordX → List (AltLetter ordX) → List (AltLetter ordX)
  | a, [] => [a]
  | .J, .J :: rest => rest
  | .J, .X k hk :: rest => .J :: .X k hk :: rest
  | .X k hk, .J :: rest => .X k hk :: .J :: rest
  | .X k1 _, .X k2 _ :: rest =>
    let s := (k1.val + k2.val) % ordX
    if hs : s = 0 then rest else .X ⟨s, Nat.mod_lt _ hord⟩ hs :: rest

def reduceAppend {ordX : ℕ} (hord : 0 < ordX) (w1 w2 : List (AltLetter ordX)) : List (AltLetter ordX) :=
  w1.foldr (mulLetter hord) w2

private theorem isReduced_tail {ordX : ℕ} {a : AltLetter ordX} {w : List (AltLetter ordX)}
    (h : IsReduced (a :: w)) : IsReduced w := by
  cases w with | nil => trivial | cons _ _ => exact h.2

private theorem isReduced_mulLetter {ordX : ℕ} (hord : 0 < ordX)
    (a : AltLetter ordX) (w : List (AltLetter ordX)) (hw : IsReduced w) :
    IsReduced (mulLetter hord a w) := by
  cases a with
  | J => cases w with | nil => trivial | cons b rest => cases b with | J => exact isReduced_tail hw | X _ _ => exact ⟨trivial, hw⟩
  | X k hk =>
    cases w with
    | nil => trivial
    | cons b rest =>
      cases b with
      | J => exact ⟨trivial, hw⟩
      | X k2 hk2 =>
        dsimp only [mulLetter]
        split_ifs with hs
        · exact isReduced_tail hw
        · cases rest with | nil => trivial | cons c cs => cases c with | J => exact ⟨trivial, isReduced_tail hw⟩ | X _ _ => exact False.elim hw.1

private theorem isReduced_reduceAppend {ordX : ℕ} (hord : 0 < ordX)
    (w1 w2 : List (AltLetter ordX)) (hw2 : IsReduced w2) :
    IsReduced (reduceAppend hord w1 w2) := by
  induction w1 with | nil => exact hw2 | cons a _ ih => exact isReduced_mulLetter hord a _ ih

private theorem evalWord_mulLetter {G : Type*} [Group G] {ordX : ℕ} (hord : 0 < ordX)
    (Jg Xg : G) (hJ2 : Jg ^ 2 = 1) (hXord : Xg ^ ordX = 1)
    (a : AltLetter ordX) (w : List (AltLetter ordX)) :
    evalWord Jg Xg (mulLetter hord a w) = evalLetter Jg Xg a * evalWord Jg Xg w := by
  have hJJ : Jg * Jg = 1 := by simpa [sq] using hJ2
  have hXmod : ∀ t : ℕ, Xg ^ (t % ordX) = Xg ^ t := fun t => by
    conv_rhs => rw [← Nat.div_add_mod t ordX, pow_add, pow_mul, hXord, one_pow, one_mul]
  cases a with
  | J =>
    cases w with | nil => rfl | cons b rest => cases b with | J => simp [mulLetter, evalWord, evalLetter, ← mul_assoc, hJJ] | X _ _ => rfl
  | X k hk =>
    cases w with
    | nil => rfl
    | cons b rest =>
      cases b with
      | J => rfl
      | X k2 hk2 =>
        dsimp only [mulLetter]
        split_ifs with hs
        · simp only [evalWord, evalLetter, ← mul_assoc, ← pow_add]; rw [← hXmod, hs, pow_zero, one_mul]
        · simp only [evalWord, evalLetter, ← mul_assoc, ← pow_add, hXmod]

private theorem evalWord_reduceAppend {G : Type*} [Group G] {ordX : ℕ} (hord : 0 < ordX)
    (Jg Xg : G) (hJ2 : Jg ^ 2 = 1) (hXord : Xg ^ ordX = 1)
    (w1 w2 : List (AltLetter ordX)) :
    evalWord Jg Xg (reduceAppend hord w1 w2) = evalWord Jg Xg w1 * evalWord Jg Xg w2 := by
  induction w1 with
  | nil => simp [reduceAppend, evalWord]
  | cons a rest ih =>
    change evalWord Jg Xg (mulLetter hord a (reduceAppend hord rest w2)) = evalLetter Jg Xg a * evalWord Jg Xg rest * evalWord Jg Xg w2
    rw [evalWord_mulLetter hord Jg Xg hJ2 hXord, ih, mul_assoc]

private theorem evalWord_append {G : Type*} [Group G] {ordX : ℕ} (Jg Xg : G)
    (w1 w2 : List (AltLetter ordX)) :
    evalWord Jg Xg (w1 ++ w2) = evalWord Jg Xg w1 * evalWord Jg Xg w2 := by
  induction w1 with | nil => simp [evalWord] | cons a rest ih => simp [evalWord, ih, mul_assoc]

private theorem isReduced_invWord {ordX : ℕ} (hord : 0 < ordX) (w : List (AltLetter ordX))
    (hw : IsReduced w) : IsReduced (invWord hord w) := by
  have hdiff_inv : ∀ a b : AltLetter ordX, a.diffType b → (b.inv hord).diffType (a.inv hord) := by
    intro a b h; cases a <;> cases b <;> simp [AltLetter.diffType, AltLetter.inv] at h ⊢
  have happ : ∀ (u : List (AltLetter ordX)) (a : AltLetter ordX),
      IsReduced u → (∀ last, u.getLast? = some last → last.diffType a) → IsReduced (u ++ [a]) := by
    intro u a; induction u with
    | nil => intros; trivial
    | cons x xs ih =>
      intro hred hlast; cases xs with | nil => exact ⟨hlast x rfl, trivial⟩ | cons y ys => exact ⟨hred.1, ih hred.2 fun last hl => hlast last (by simpa using hl)⟩
  induction w with
  | nil => trivial
  | cons a rest ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_singleton]
    refine happ _ _ (ih (isReduced_tail hw)) fun last hl => ?_
    cases rest with
    | nil => simp at hl
    | cons b bs =>
      have hgl : (List.map (AltLetter.inv hord) (b :: bs).reverse).getLast? = some (b.inv hord) := by
        simp [List.reverse_cons, List.getLast?_append]
      rw [hgl] at hl; injection hl with hEq; subst hEq; exact hdiff_inv a b hw.1

private theorem evalWord_invWord {G : Type*} [Group G] {ordX : ℕ} (hord : 0 < ordX)
    (Jg Xg : G) (hJ2 : Jg ^ 2 = 1) (hXord : Xg ^ ordX = 1) (w : List (AltLetter ordX)) :
    evalWord Jg Xg (invWord hord w) = (evalWord Jg Xg w)⁻¹ := by
  have hinvL : ∀ a : AltLetter ordX, evalLetter Jg Xg (a.inv hord) = (evalLetter Jg Xg a)⁻¹ := by
    intro a; cases a with
    | J => simp [AltLetter.inv, evalLetter]; exact eq_inv_of_mul_eq_one_left (by simpa [sq] using hJ2)
    | X k hk =>
      simp only [AltLetter.inv, evalLetter]; refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, Nat.sub_add_cancel k.isLt.le, hXord]
  induction w with
  | nil => simp [invWord, evalWord]
  | cons a rest ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_singleton, evalWord_append, evalWord, mul_one, hinvL]
    change evalWord Jg Xg (invWord hord rest) * (evalLetter Jg Xg a)⁻¹ = _
    rw [ih, _root_.mul_inv_rev]

private theorem length_mulLetter_le {ordX : ℕ} (hord : 0 < ordX) (a : AltLetter ordX) (w : List (AltLetter ordX)) :
    (mulLetter hord a w).length ≤ w.length + 1 := by
  cases a with
  | J =>
    cases w with
    | nil => simp [mulLetter]
    | cons b rest =>
      cases b with
      | J => simp [mulLetter]; omega
      | X _ _ => simp [mulLetter]
  | X k hk =>
    cases w with
    | nil => simp [mulLetter]
    | cons b rest =>
      cases b with
      | J => simp [mulLetter]
      | X k' hk' => dsimp only [mulLetter]; split_ifs <;> (simp; try omega)

private theorem length_mulLetter_eq_iff {ordX : ℕ} (hord : 0 < ordX) (a : AltLetter ordX) (w : List (AltLetter ordX)) :
    (mulLetter hord a w).length = w.length + 1 ↔
      (match w with | [] => True | b :: _ => a.diffType b) ∧ mulLetter hord a w = a :: w := by
  cases a with
  | J =>
    cases w with
    | nil => simp [mulLetter]
    | cons b rest =>
      cases b with
      | J => simp only [mulLetter, AltLetter.diffType, List.length_cons, false_and, iff_false]; omega
      | X k hk => simp [mulLetter, AltLetter.diffType]
  | X k hk =>
    cases w with
    | nil => simp [mulLetter]
    | cons b rest =>
      cases b with
      | J => simp [mulLetter, AltLetter.diffType]
      | X k' hk' =>
        simp only [mulLetter, AltLetter.diffType, false_and, iff_false]
        split_ifs <;> simp only [List.length_cons] <;> omega

private theorem length_reduceAppend_le {ordX : ℕ} (hord : 0 < ordX) (w1 w2 : List (AltLetter ordX)) :
    (reduceAppend hord w1 w2).length ≤ w1.length + w2.length := by
  induction w1 with
  | nil => simp [reduceAppend]
  | cons a rest ih =>
    change (mulLetter hord a (reduceAppend hord rest w2)).length ≤ rest.length + 1 + w2.length
    have := length_mulLetter_le hord a (reduceAppend hord rest w2); omega

private theorem reduceAppend_eq_append_of_isReduced {ordX : ℕ} (hord : 0 < ordX) (w1 w2 : List (AltLetter ordX))
    (hred : IsReduced (w1 ++ w2)) : reduceAppend hord w1 w2 = w1 ++ w2 := by
  induction w1 with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append] at hred ⊢
    change mulLetter hord a (reduceAppend hord rest w2) = a :: (rest ++ w2)
    rw [ih (isReduced_tail hred)]
    cases h : rest ++ w2 with
    | nil => rfl
    | cons b bs => rw [h] at hred; cases a <;> cases b <;> first | rfl | exact False.elim hred.1

private theorem reduceAppend_eq_append_of_length_eq {ordX : ℕ} (hord : 0 < ordX) (w1 w2 : List (AltLetter ordX))
    (hlen : (reduceAppend hord w1 w2).length = w1.length + w2.length) : reduceAppend hord w1 w2 = w1 ++ w2 := by
  induction w1 with
  | nil => rfl
  | cons a rest ih =>
    change (mulLetter hord a (reduceAppend hord rest w2)).length = rest.length + 1 + w2.length at hlen
    change mulLetter hord a (reduceAppend hord rest w2) = a :: (rest ++ w2)
    have h1 := length_mulLetter_le hord a (reduceAppend hord rest w2)
    have h2 := length_reduceAppend_le hord rest w2
    have hrest : (reduceAppend hord rest w2).length = rest.length + w2.length := by omega
    have ha : (mulLetter hord a (reduceAppend hord rest w2)).length = (reduceAppend hord rest w2).length + 1 := by omega
    rw [((length_mulLetter_eq_iff hord a _).mp ha).2, ih hrest]

private theorem exists_reduced_word {G : Type*} [Group G] {ordX : ℕ} (hord : 3 ≤ ordX)
    (Jg Xg : G) (hJ2 : Jg ^ 2 = 1) (hXord : Xg ^ ordX = 1)
    {g : G} (hg : g ∈ Subgroup.closure ({Jg, Xg} : Set G)) :
    ∃ w : List (AltLetter ordX), IsReduced w ∧ evalWord Jg Xg w = g := by
  have hord0 : 0 < ordX := by omega
  refine Subgroup.closure_induction (p := fun x _ => ∃ w : List (AltLetter ordX), IsReduced w ∧ evalWord Jg Xg w = x)
    ?_ ?_ ?_ ?_ hg
  · intro x hx; rcases hx with rfl | rfl
    · exact ⟨[.J], trivial, by simp [evalWord, evalLetter]⟩
    · exact ⟨[.X ⟨1, by omega⟩ (by show (1 : ℕ) ≠ 0; decide)], trivial, by simp [evalWord, evalLetter]⟩
  · exact ⟨[], trivial, rfl⟩
  · rintro x y _ _ ⟨wx, _, rfl⟩ ⟨wy, hry, rfl⟩
    exact ⟨reduceAppend hord0 wx wy, isReduced_reduceAppend hord0 wx wy hry, evalWord_reduceAppend hord0 Jg Xg hJ2 hXord wx wy⟩
  · rintro x _ ⟨wx, hrx, rfl⟩
    exact ⟨invWord hord0 wx, isReduced_invWord hord0 wx hrx, evalWord_invWord hord0 Jg Xg hJ2 hXord wx⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Klein Ping-Pong + Free-Product-vs-`ℤ²` Index-Zero Theorem (`Lemma 6.6`)**:
proves both `⟨J, X⟩ ≅ ℤ/2ℤ * ℤ/ordX ℤ` and `[O(U ⊕ A_7) : ⟨J, X⟩] = ∞`. -/
theorem pingpong_index_eq_zero {ordX : ℕ} (hord : 3 ≤ ordX)
    (X_mat J_mat : Matrix (Fin 9) (Fin 9) ℤ)
    (X_g J_g : IntOrthGroup G_UA7)
    (hX_app : ∀ x : Fin 9 → ℚ, X_g.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ_app : ∀ x : Fin 9 → ℚ, J_g.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (_hX_orth : X_mat.transpose * Q_UA7 * X_mat = Q_UA7)
    (_hJ_orth : J_mat.transpose * Q_UA7 * J_mat = Q_UA7)
    (hX_ord : X_g ^ ordX = 1) (hJ_sq : J_g ^ 2 = 1)
    (pX : Fin 9 → ℤ) (_hpp : B_Z pX pX < 0)
    (_hXpX : X_mat.mulVec pX = pX) (_hJpX_sheet : B_Z pX (J_mat.mulVec pX) < 0)
    (A : List (Fin 9 → ℤ))
    (hv0_in : castR (J_mat.mulVec pX) ∈ D_cone pX A)
    (hpX_out : castR pX ∉ D_cone pX A)
    (hdisj : ∀ k : ℕ, 1 ≤ k → k ≤ ordX / 2 →
      ∀ x ∈ D_cone pX A, ∀ y ∈ D_cone pX A,
        x ≠ (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec y))
    (hpb : ∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ x ∈ D_cone pX A,
        ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone pX A) :
    (∀ w : List (AltLetter ordX), IsReduced w → w ≠ [] → evalWord J_g X_g w ≠ 1) ∧
    (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0 := by
  have hord0 : 0 < ordX := by omega
  let XR : Matrix (Fin 9) (Fin 9) ℝ := X_mat.map (Int.castRingHom ℝ)
  let JR : Matrix (Fin 9) (Fin 9) ℝ := J_mat.map (Int.castRingHom ℝ)
  have hXpow_mat : ∀ k : ℕ, (X_g ^ k).val = fun x => ((X_mat ^ k).map (Int.castRingHom ℚ)).mulVec x := by
    intro k; induction k with
    | zero => ext x i; simp
    | succ k ih => ext x i; rw [pow_succ']; change X_g.val ((X_g ^ k).val x) i = _; rw [ih, hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
  have hXpow_id : X_mat ^ ordX = 1 := by
    ext i j
    have h1 := congrArg (fun g : IntOrthGroup G_UA7 => g.val (Pi.single j 1) i) hX_ord
    dsimp only at h1
    rw [hXpow_mat ordX] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom,
      OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply] at h1 ⊢
    exact_mod_cast h1
  have hdisj_all : ∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ x ∈ D_cone pX A, ∀ y ∈ D_cone pX A,
        x ≠ (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec y) := by
    intro k hk1 hk2 x hx y hy hxy
    by_cases hle : k ≤ ordX / 2
    · exact hdisj k hk1 hle x hx y hy hxy
    · have hk' : 1 ≤ ordX - k ∧ ordX - k ≤ ordX / 2 := by omega
      apply hdisj (ordX - k) hk'.1 hk'.2 y hy x hx
      rw [hxy, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_add,
        Nat.sub_add_cancel hk2.le, hXpow_id,
        Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec]
  let actL : AltLetter ordX → (Fin 9 → ℝ) → (Fin 9 → ℝ) := fun
    | .J => fun x => JR.mulVec x
    | .X k _ => fun x => (XR ^ k.val).mulVec x
  let actW : List (AltLetter ordX) → (Fin 9 → ℝ) → (Fin 9 → ℝ) := fun w x => w.foldr actL x
  have hXR_pow : ∀ k : ℕ, XR ^ k = (X_mat ^ k).map (Int.castRingHom ℝ) := fun k => by
    induction k with | zero => simp [XR] | succ k ih => rw [pow_succ', pow_succ', ih, ← Matrix.map_mul]
  have hactW_eq : ∀ w : List (AltLetter ordX), ∀ v : Fin 9 → ℤ,
      ∃ v' : Fin 9 → ℤ, (evalWord J_g X_g w).val (castVec ℚ v) = castVec ℚ v' ∧ actW w (castR v) = castR v' := by
    intro w; induction w with
    | nil => intro v; exact ⟨v, rfl, rfl⟩
    | cons a rest ih =>
      intro v; obtain ⟨v1, hv1Q, hv1R⟩ := ih v
      cases a with
      | J =>
        refine ⟨J_mat.mulVec v1, ?_, ?_⟩
        · change J_g.val ((evalWord J_g X_g rest).val (castVec ℚ v)) = _; rw [hv1Q, hJ_app]; ext i; simp [castVec, Matrix.mulVec, dotProduct]
        · simp only [actW, List.foldr_cons, actL] at hv1R ⊢; rw [hv1R]; ext i; simp [JR, castR, Matrix.mulVec, dotProduct]
      | X k hk =>
        refine ⟨(X_mat ^ k.val).mulVec v1, ?_, ?_⟩
        · change (X_g ^ k.val).val ((evalWord J_g X_g rest).val (castVec ℚ v)) = _; rw [hv1Q, hXpow_mat]; ext i; simp [castVec, Matrix.mulVec, dotProduct]
        · simp only [actW, List.foldr_cons, actL] at hv1R ⊢; rw [hv1R, hXR_pow]; ext i; simp [castR, Matrix.mulVec, dotProduct]
  let UJ : Set (Fin 9 → ℝ) := D_cone pX A
  let UX : Set (Fin 9 → ℝ) := { z | ∃ (k : ℕ), 1 ≤ k ∧ k < ordX ∧ ∃ y ∈ UJ, z = (XR ^ k).mulVec y }
  have hdisj_UJ_UX : ∀ z, z ∈ UJ → z ∉ UX := by
    rintro z hz ⟨k, hk1, hk2, y, hy, rfl⟩; rw [hXR_pow] at hz; exact hdisj_all k hk1 hk2 _ hz y hy rfl
  have hX_maps : ∀ (k : Fin ordX), k.val ≠ 0 → ∀ z ∈ UJ, (XR ^ k.val).mulVec z ∈ UX :=
    fun k hk z hz => ⟨k.val, by omega, k.isLt, z, hz, rfl⟩
  have hJ_maps : ∀ z ∈ UX, JR.mulVec z ∈ UJ := by
    rintro z ⟨k, hk1, hk2, y, hy, rfl⟩
    have hmul : JR.mulVec ((XR ^ k).mulVec y) = ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec y := by
      rw [hXR_pow, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    rw [hmul]; exact hpb k hk1 hk2 y hy
  have hact_UX_start : ∀ w : List (AltLetter ordX), IsReduced w →
      ∀ (k : Fin ordX) (hk : k.val ≠ 0),
        (match w with | [] => True | a :: _ => (AltLetter.X k hk).diffType a) →
        ∀ z ∈ UJ, (match w.getLast? with | none => True | some (.X _ _) => True | some .J => False) →
        actW (.X k hk :: w) z ∈ UX := by
    have haux : ∀ (n : ℕ) (w : List (AltLetter ordX)), w.length ≤ n → IsReduced w →
        ∀ (k : Fin ordX) (hk : k.val ≠ 0),
          (match w with | [] => True | a :: _ => (AltLetter.X k hk).diffType a) →
          ∀ z ∈ UJ, (match w.getLast? with | none => True | some (.X _ _) => True | some .J => False) →
          actW (.X k hk :: w) z ∈ UX := by
      intro n; induction n with
      | zero =>
        intro w hw _ k hk _ z hz _
        have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; exact hX_maps k hk z hz
      | succ n ih =>
        intro w hw hred k hk hdiff z hz hlast
        cases w with
        | nil => exact hX_maps k hk z hz
        | cons a rest =>
          cases a with
          | X _ _ => exact False.elim hdiff
          | J =>
            cases rest with
            | nil => simp at hlast
            | cons b bs =>
              cases b with
              | J => exact False.elim hred.1
              | X k2 hk2 =>
                exact hX_maps k hk _ (hJ_maps _ (ih bs (by simp at hw; omega) (isReduced_tail (isReduced_tail hred)) k2 hk2
                  (by cases bs with | nil => trivial | cons _ _ => exact (isReduced_tail hred).1) z hz
                  (by cases bs with | nil => trivial | cons c cs => simp only [List.getLast?_cons_cons] at hlast; exact hlast)))
    intro w; exact haux w.length w le_rfl
  have hact_UJ_start : ∀ w : List (AltLetter ordX), IsReduced w →
      (match w with | [] => True | a :: _ => AltLetter.J.diffType a) →
      ∀ z ∈ UX, (match w.getLast? with | none => True | some .J => True | some (.X _ _) => False) →
      actW (.J :: w) z ∈ UJ := by
    have haux : ∀ (n : ℕ) (w : List (AltLetter ordX)), w.length ≤ n → IsReduced w →
        (match w with | [] => True | a :: _ => AltLetter.J.diffType a) →
        ∀ z ∈ UX, (match w.getLast? with | none => True | some .J => True | some (.X _ _) => False) →
        actW (.J :: w) z ∈ UJ := by
      intro n; induction n with
      | zero =>
        intro w hw _ _ z hz _
        have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; exact hJ_maps z hz
      | succ n ih =>
        intro w hw hred hdiff z hz hlast
        cases w with
        | nil => exact hJ_maps z hz
        | cons a rest =>
          cases a with
          | J => exact False.elim hdiff
          | X k hk =>
            cases rest with
            | nil => simp at hlast
            | cons b bs =>
              cases b with
              | X _ _ => exact False.elim hred.1
              | J =>
                exact hJ_maps _ (hX_maps k hk _ (ih bs (by simp at hw; omega) (isReduced_tail (isReduced_tail hred))
                  (by cases bs with | nil => trivial | cons _ _ => exact (isReduced_tail hred).1) z hz
                  (by cases bs with | nil => trivial | cons c cs => simp only [List.getLast?_cons_cons] at hlast; exact hlast)))
    intro w; exact haux w.length w le_rfl
  have hne_one : ∀ w : List (AltLetter ordX), IsReduced w → w ≠ [] → evalWord J_g X_g w ≠ 1 := by
    intro w hred hne heval1
    have hact_id : ∀ v : Fin 9 → ℤ, actW w (castR v) = castR v := fun v => by
      obtain ⟨v', hvQ, hvR⟩ := hactW_eq w v; rw [heval1] at hvQ
      have hv_eq : v = v' := by ext i; have := congrFun hvQ i; simp only [OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, castVec] at this; exact_mod_cast this
      rw [hvR, ← hv_eq]
    cases w with
    | nil => exact hne rfl
    | cons a rest =>
      have hv0_int := hact_id (J_mat.mulVec pX)
      cases a with
      | X k hk =>
        cases hlast : (AltLetter.X k hk :: rest).getLast? with
        | none => simp at hlast
        | some b =>
          cases b with
          | X _ _ =>
            have hUX := hact_UX_start rest (isReduced_tail hred) k hk
              (by cases rest with | nil => trivial | cons _ _ => exact hred.1)
              (castR (J_mat.mulVec pX)) hv0_in
              (by cases rest with | nil => trivial | cons _ _ => simp at hlast; rw [hlast]; trivial)
            rw [hv0_int] at hUX; exact hdisj_UJ_UX _ hv0_in hUX
          | J =>
            let c : ℕ := if k.val = 1 then 1 else ordX - 1
            have hc1 : 0 < c := by dsimp [c]; split_ifs <;> omega
            have hc2 : c < ordX := by dsimp [c]; split_ifs <;> omega
            have hck_nz : (c + k.val) % ordX ≠ 0 := by
              dsimp [c]; split_ifs with hk1
              · rw [hk1, Nat.mod_eq_of_lt (by omega)]; omega
              · have : ordX - 1 + k.val = ordX + (k.val - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            have hck_fin : (c + k.val) % ordX < ordX := Nat.mod_lt _ hord0
            have hcinv_nz : ordX - c ≠ 0 := by omega
            have hcinv_lt : ordX - c < ordX := by omega
            let w_conj : List (AltLetter ordX) :=
              .X ⟨(c + k.val) % ordX, hck_fin⟩ hck_nz :: (rest ++ [.X ⟨ordX - c, hcinv_lt⟩ hcinv_nz])
            have heval_conj : evalWord J_g X_g w_conj = 1 := by
              have hXmod : X_g ^ ((c + k.val) % ordX) = X_g ^ c * X_g ^ k.val := by
                have h1 : X_g ^ ((c + k.val) % ordX) = X_g ^ (c + k.val) := by
                  conv_rhs => rw [← Nat.div_add_mod (c + k.val) ordX, pow_add, pow_mul, hX_ord, one_pow, one_mul]
                rw [h1, pow_add]
              simp only [w_conj, evalWord, evalWord_append, evalLetter, mul_one, hXmod]
              have horig : X_g ^ k.val * evalWord J_g X_g rest = 1 := by simpa [evalWord, evalLetter] using heval1
              rw [mul_assoc, ← mul_assoc (X_g ^ k.val), horig, one_mul, ← pow_add, Nat.add_sub_cancel' hc2.le, hX_ord]
            have hred_conj : IsReduced w_conj := by
              have happ_J : ∀ u : List (AltLetter ordX), IsReduced u → u.getLast? = some .J →
                  IsReduced (u ++ [.X ⟨ordX - c, hcinv_lt⟩ hcinv_nz]) := by
                intro u; induction u with
                | nil => intro _ h; simp at h
                | cons x xs ih =>
                  intro hu hl; cases xs with
                  | nil => simp at hl; subst hl; exact ⟨trivial, trivial⟩
                  | cons y ys => exact ⟨hu.1, ih hu.2 (by simpa using hl)⟩
              cases rest with
              | nil => simp at hlast
              | cons r rs =>
                cases r with
                | X _ _ => exact False.elim hred.1
                | J => exact ⟨trivial, happ_J (.J :: rs) (isReduced_tail hred) (by simpa using hlast)⟩
            have hact_conj_id : actW w_conj (castR (J_mat.mulVec pX)) = castR (J_mat.mulVec pX) := by
              obtain ⟨v', hvQ, hvR⟩ := hactW_eq w_conj (J_mat.mulVec pX); rw [heval_conj] at hvQ
              have hv_eq : J_mat.mulVec pX = v' := by ext i; have := congrFun hvQ i; simp only [OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, castVec] at this; exact_mod_cast this
              rw [hvR, ← hv_eq]
            have hUX : actW w_conj (castR (J_mat.mulVec pX)) ∈ UX := by
              refine hact_UX_start (rest ++ [.X ⟨ordX - c, hcinv_lt⟩ hcinv_nz]) (isReduced_tail hred_conj)
                ⟨(c + k.val) % ordX, hck_fin⟩ hck_nz
                (by cases rest with | nil => simp at hlast | cons _ _ => exact hred_conj.1)
                (castR (J_mat.mulVec pX)) hv0_in ?_
              simp [List.getLast?_append]
            rw [hact_conj_id] at hUX; exact hdisj_UJ_UX _ hv0_in hUX
      | J =>
        cases rest with
        | nil =>
          have hJ_pX := hact_id pX
          simp only [actW, List.foldr_cons, List.foldr_nil, actL] at hJ_pX
          have hJR_pX : JR.mulVec (castR pX) = castR (J_mat.mulVec pX) := by ext i; simp [JR, castR, Matrix.mulVec, dotProduct]
          rw [hJR_pX] at hJ_pX; exact hpX_out (hJ_pX ▸ hv0_in)
        | cons r rs =>
          cases r with
          | J => exact False.elim hred.1
          | X k hk =>
            cases hlast : (AltLetter.X k hk :: rs).getLast? with
            | none => simp at hlast
            | some b =>
              cases b with
              | J =>
                have hUX0 : (XR ^ 1).mulVec (castR (J_mat.mulVec pX)) ∈ UX := hX_maps ⟨1, by omega⟩ (by show (1 : ℕ) ≠ 0; decide) _ hv0_in
                have hv1_int := hact_id (X_mat.mulVec (J_mat.mulVec pX))
                have hXR1 : (XR ^ 1).mulVec (castR (J_mat.mulVec pX)) = castR (X_mat.mulVec (J_mat.mulVec pX)) := by
                  rw [pow_one]; ext i; simp [XR, castR, Matrix.mulVec, dotProduct]
                have hUJ := hact_UJ_start (.X k hk :: rs) (isReduced_tail hred) trivial _ (hXR1 ▸ hUX0) (by rw [hlast]; trivial)
                rw [hv1_int, ← hXR1] at hUJ; exact hdisj_UJ_UX _ hUJ hUX0
              | X k_last hkl =>
                let c : ℕ := if k.val = 1 then 1 else ordX - 1
                have hc1 : 0 < c := by dsimp [c]; split_ifs <;> omega
                have hc2 : c < ordX := by dsimp [c]; split_ifs <;> omega
                have hck_nz : (c + k.val) % ordX ≠ 0 := by
                  dsimp [c]; split_ifs with hk1
                  · rw [hk1, Nat.mod_eq_of_lt (by omega)]; omega
                  · have : ordX - 1 + k.val = ordX + (k.val - 1) := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                have hck_fin : (c + k.val) % ordX < ordX := Nat.mod_lt _ hord0
                have hcinv_nz : ordX - c ≠ 0 := by omega
                have hcinv_lt : ordX - c < ordX := by omega
                let w_conj2 : List (AltLetter ordX) :=
                  .X ⟨(c + k.val) % ordX, hck_fin⟩ hck_nz :: (rs ++ [.J, .X ⟨ordX - c, hcinv_lt⟩ hcinv_nz])
                have heval_conj2 : evalWord J_g X_g w_conj2 = 1 := by
                  have hJJ : J_g * J_g = 1 := by simpa [sq] using hJ_sq
                  have hXmod : X_g ^ ((c + k.val) % ordX) = X_g ^ c * X_g ^ k.val := by
                    have h1 : X_g ^ ((c + k.val) % ordX) = X_g ^ (c + k.val) := by
                      conv_rhs => rw [← Nat.div_add_mod (c + k.val) ordX, pow_add, pow_mul, hX_ord, one_pow, one_mul]
                    rw [h1, pow_add]
                  have h1 : J_g * (X_g ^ k.val * evalWord J_g X_g rs) = 1 := by simpa [evalWord, evalLetter] using heval1
                  have hconj1 : X_g ^ k.val * evalWord J_g X_g rs * J_g = 1 := by
                    calc X_g ^ k.val * evalWord J_g X_g rs * J_g
                        = J_g * (J_g * (X_g ^ k.val * evalWord J_g X_g rs)) * J_g := by rw [← mul_assoc, ← mul_assoc, hJJ, one_mul]
                      _ = J_g * 1 * J_g := by rw [h1]
                      _ = 1 := by rw [mul_one, hJJ]
                  simp only [w_conj2, evalWord, evalWord_append, evalLetter, mul_one, hXmod]
                  calc X_g ^ c * X_g ^ k.val * (evalWord J_g X_g rs * (J_g * X_g ^ (ordX - c)))
                      = X_g ^ c * (X_g ^ k.val * evalWord J_g X_g rs * J_g) * X_g ^ (ordX - c) := by group
                    _ = X_g ^ c * 1 * X_g ^ (ordX - c) := by rw [hconj1]
                    _ = 1 := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hc2.le, hX_ord]
                have hred_conj2 : IsReduced w_conj2 := by
                  have happ_X : ∀ u : List (AltLetter ordX), IsReduced u →
                      (match u.getLast? with | none => True | some (.X _ _) => True | some .J => False) →
                      IsReduced (u ++ [.J, .X ⟨ordX - c, hcinv_lt⟩ hcinv_nz]) := by
                    intro u; induction u with
                    | nil => intro _ _; exact ⟨trivial, trivial⟩
                    | cons x xs ih =>
                      intro hu hl; cases xs with
                      | nil => cases x with | J => simp at hl | X _ _ => exact ⟨trivial, ⟨trivial, trivial⟩⟩
                      | cons y ys => exact ⟨hu.1, ih hu.2 (by simpa using hl)⟩
                  cases rs with
                  | nil => exact ⟨trivial, ⟨trivial, trivial⟩⟩
                  | cons r2 rs2 =>
                    cases r2 with
                    | X _ _ => exact False.elim (isReduced_tail hred).1
                    | J =>
                      have hl' : (AltLetter.J :: rs2).getLast? = some (.X k_last hkl) := by simpa using hlast
                      exact ⟨trivial, happ_X (.J :: rs2) (isReduced_tail (isReduced_tail hred)) (by rw [hl']; trivial)⟩
                have hact_conj2_id : actW w_conj2 (castR (J_mat.mulVec pX)) = castR (J_mat.mulVec pX) := by
                  obtain ⟨v', hvQ, hvR⟩ := hactW_eq w_conj2 (J_mat.mulVec pX); rw [heval_conj2] at hvQ
                  have hv_eq : J_mat.mulVec pX = v' := by ext i; have := congrFun hvQ i; simp only [OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, castVec] at this; exact_mod_cast this
                  rw [hvR, ← hv_eq]
                have hUX : actW w_conj2 (castR (J_mat.mulVec pX)) ∈ UX := by
                  refine hact_UX_start (rs ++ [.J, .X ⟨ordX - c, hcinv_lt⟩ hcinv_nz]) (isReduced_tail hred_conj2)
                    ⟨(c + k.val) % ordX, hck_fin⟩ hck_nz
                    (by cases rs with | nil => trivial | cons _ _ => exact hred_conj2.1)
                    (castR (J_mat.mulVec pX)) hv0_in ?_
                  simp [List.getLast?_append]
                rw [hact_conj2_id] at hUX; exact hdisj_UJ_UX _ hv0_in hUX
  have heval_inj : ∀ w1 w2 : List (AltLetter ordX), IsReduced w1 → IsReduced w2 →
      evalWord J_g X_g w1 = evalWord J_g X_g w2 → w1 = w2 := by
    intro w1 w2 hr1 hr2 heq
    have h1 : evalWord J_g X_g (reduceAppend hord0 (invWord hord0 w1) w2) = 1 := by
      rw [evalWord_reduceAppend hord0 J_g X_g hJ_sq hX_ord, evalWord_invWord hord0 J_g X_g hJ_sq hX_ord, heq, inv_mul_cancel]
    have hnil : reduceAppend hord0 (invWord hord0 w1) w2 = [] := by
      by_contra hne; exact hne_one _ (isReduced_reduceAppend hord0 _ _ hr2) hne h1
    have hcancel : ∀ u v : List (AltLetter ordX), IsReduced u → IsReduced v →
        reduceAppend hord0 (invWord hord0 u) v = [] → u = v := by
      intro u; induction u with
      | nil => intro v _ _ hv; exact hv.symm
      | cons a rest ih =>
        intro v hu hv hred0
        have hstep : reduceAppend hord0 (invWord hord0 rest) (mulLetter hord0 (a.inv hord0) v) = [] := by
          simpa [invWord, List.reverse_cons, reduceAppend, List.foldr_append] using hred0
        have hrest_eq : rest = mulLetter hord0 (a.inv hord0) v :=
          ih _ (isReduced_tail hu) (isReduced_mulLetter hord0 _ _ hv) hstep
        have hm_inv : mulLetter hord0 a (mulLetter hord0 (a.inv hord0) v) = v := by
          cases a with
          | J =>
            cases v with
            | nil => simp [AltLetter.inv, mulLetter]
            | cons b bs =>
              cases b with
              | X _ _ => simp [AltLetter.inv, mulLetter]
              | J => cases bs with | nil => rfl | cons c cs => cases c with | J => exact False.elim hv.1 | X _ _ => rfl
          | X k hk =>
            cases v with
            | nil => simp [AltLetter.inv, mulLetter, Nat.add_sub_cancel' k.isLt.le]
            | cons b bs =>
              cases b with
              | J => simp [AltLetter.inv, mulLetter, Nat.add_sub_cancel' k.isLt.le]
              | X k2 hk2 =>
                dsimp only [AltLetter.inv, mulLetter]
                by_cases hsum : (ordX - k.val + k2.val) % ordX = 0
                · rw [dif_pos hsum]
                  have hk_eq : k2 = k := by
                    have hlt1 : k.val < ordX := k.isLt; have hlt2 : k2.val < ordX := k2.isLt
                    have hpos1 : 0 < k.val := Nat.pos_of_ne_zero hk
                    have hpos2 : 0 < k2.val := Nat.pos_of_ne_zero hk2
                    have ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum
                    have hq1 : 1 ≤ q := by
                      rcases Nat.eq_zero_or_pos q with rfl | hqpos
                      · omega
                      · exact hqpos
                    have hq2 : q < 2 := by
                      by_contra h2; push_neg at h2
                      have : 2 * ordX ≤ ordX * q := by nlinarith
                      omega
                    have hq_eq : q = 1 := by omega
                    rw [hq_eq, mul_one] at hq
                    exact Fin.ext (by omega)
                  subst hk_eq
                  cases bs with | nil => rfl | cons c cs => cases c with | J => rfl | X _ _ => exact False.elim hv.1
                · rw [dif_neg hsum]; dsimp only [mulLetter]
                  have hback : (k.val + (ordX - k.val + k2.val) % ordX) % ordX = k2.val := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← add_assoc,
                      Nat.add_sub_cancel' k.isLt.le, Nat.add_mod_left, Nat.mod_eq_of_lt k2.isLt]
                  rw [dif_neg (by rw [hback]; exact hk2)]
                  have hsub_eq : (⟨⟨(k.val + (ordX - k.val + k2.val) % ordX) % ordX, Nat.mod_lt _ hord0⟩,
                      by dsimp only; rw [hback]; exact hk2⟩ : {x : Fin ordX // x.val ≠ 0}) = ⟨k2, hk2⟩ :=
                    Subtype.ext (Fin.ext hback)
                  congr 1
                  exact congrArg (fun p : {x : Fin ordX // x.val ≠ 0} => AltLetter.X p.1 p.2) hsub_eq
        have hm_a : mulLetter hord0 a rest = a :: rest := by
          cases a <;> cases rest with
          | nil => rfl
          | cons b bs => cases b <;> first | exact False.elim hu.1 | rfl
        rw [← hm_inv, ← hrest_eq, hm_a]
    exact hcancel w1 w2 hr1 hr2 hnil
  refine ⟨hne_one, ?_⟩
  let Γ := Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))
  by_contra hfin
  haveI : Γ.FiniteIndex := ⟨hfin⟩
  haveI : Finite (IntOrthGroup G_UA7 ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨T₁, T₂, hTcomm, hTindep⟩ := ambient_parabolic_Z2
  have hex_pow : ∀ T : IntOrthGroup G_UA7, ∃ n : ℕ, 0 < n ∧ T ^ n ∈ Γ := fun T => by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => QuotientGroup.mk (s := Γ) (T ^ k))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hmem : (T ^ i)⁻¹ * T ^ j ∈ Γ := QuotientGroup.eq.mp heq
    have hpow : (T ^ i)⁻¹ * T ^ j = T ^ (j - i) := by
      have hadd : i + (j - i) = j := Nat.add_sub_of_le hlt.le
      conv_lhs => rw [← hadd, pow_add, inv_mul_cancel_left]
    exact ⟨j - i, by omega, hpow ▸ hmem⟩
  obtain ⟨n1, hn1_pos, ha_mem⟩ := hex_pow T₁
  obtain ⟨n2, hn2_pos, hb_mem⟩ := hex_pow T₂
  let a := T₁ ^ n1
  let b := T₂ ^ n2
  have hab_comm : a * b = b * a := Commute.pow_pow hTcomm n1 n2
  have ha_inf : ∀ k : ℤ, k ≠ 0 → a ^ k ≠ 1 := fun k hk h1 => by
    have h1' : T₁ ^ ((n1 : ℤ) * k) = 1 := by
      dsimp only [a] at h1
      rw [← _root_.zpow_natCast, ← _root_.zpow_mul] at h1; exact h1
    have : T₁ ^ ((n1 : ℤ) * k) * T₂ ^ (0 : ℤ) = 1 := by rw [h1', zpow_zero, mul_one]
    exact hk ((mul_eq_zero.mp (hTindep _ 0 this).1).resolve_left (by omega))
  have hex_conj : ∃ (a' b' : IntOrthGroup G_UA7) (u : List (AltLetter ordX)),
      a' ∈ Γ ∧ b' ∈ Γ ∧ a' * b' = b' * a' ∧
      (∀ k : ℤ, k ≠ 0 → a' ^ k ≠ 1) ∧
      (∀ r s : ℤ, a' ^ r = b' ^ s → a ^ r = b ^ s) ∧
      IsReduced u ∧ evalWord J_g X_g u = a' ∧
      (∃ u0, u = .J :: u0) ∧ (∃ k hk, u.getLast? = some (.X k hk)) := by
    classical
    obtain ⟨wa, hwa_red, hwa_eq⟩ := exists_reduced_word hord J_g X_g hJ_sq hX_ord ha_mem
    have hconj_nonempty : ∃ n : ℕ, ∃ h ∈ Γ, ∃ w : List (AltLetter ordX),
        IsReduced w ∧ evalWord J_g X_g w = h * a * h⁻¹ ∧ w.length = n :=
      ⟨wa.length, 1, Γ.one_mem, wa, hwa_red, by rw [hwa_eq, one_mul, inv_one, mul_one], rfl⟩
    obtain ⟨h, hh_mem, u0, hu0_red, hu0_eq, hu0_len⟩ := Nat.find_spec hconj_nonempty
    have hmin : ∀ h' ∈ Γ, ∀ w : List (AltLetter ordX), IsReduced w →
        evalWord J_g X_g w = h' * a * h'⁻¹ → u0.length ≤ w.length := fun h' hh' w hw heq => by
      rw [hu0_len]; exact Nat.find_min' hconj_nonempty ⟨h', hh', w, hw, heq, rfl⟩
    have ha'_inf : ∀ k : ℤ, k ≠ 0 → (h * a * h⁻¹) ^ k ≠ 1 := fun k hk h1 => by
      rw [conj_zpow] at h1
      exact ha_inf k hk (by have := congrArg (fun z => h⁻¹ * z * h) h1; simpa [mul_assoc] using this)
    have hu0_ge2 : 2 ≤ u0.length := by
      cases u0 with
      | nil => exact absurd (by rw [zpow_one]; exact hu0_eq.symm) (ha'_inf 1 one_ne_zero)
      | cons l1 rest =>
        cases rest with
        | nil =>
          cases l1 with
          | J => exact absurd (by rw [← hu0_eq]; simpa [evalWord, evalLetter] using hJ_sq) (ha'_inf 2 (by decide))
          | X k hk =>
            exact absurd (by
              rw [← hu0_eq, evalWord, evalWord, mul_one, evalLetter, _root_.zpow_natCast,
                ← pow_mul, mul_comm k.val ordX, pow_mul, hX_ord, one_pow]) (ha'_inf ordX (by omega))
        | cons _ _ => simp
    have hdiff_ends : ∀ (first last : AltLetter ordX), u0.head? = some first → u0.getLast? = some last →
        last.diffType first := by
      intro first last hhead hlast
      cases u0 with
      | nil => simp at hhead
      | cons f fs =>
        simp at hhead; subst hhead
        cases fs with
        | nil => simp at hu0_ge2
        | cons f2 fs2 =>
          have hne : f2 :: fs2 ≠ [] := List.cons_ne_nil _ _
          have hmid : f2 :: fs2 = (f2 :: fs2).dropLast ++ [last] := by
            rw [List.getLast?_cons_cons] at hlast
            have hgl : (f2 :: fs2).getLast hne = last := by rw [List.getLast?_eq_some_getLast hne] at hlast; injection hlast
            rw [← hgl]; exact (List.dropLast_append_getLast hne).symm
          set mid := (f2 :: fs2).dropLast
          by_contra hsame
          let gf := evalLetter J_g X_g f
          have hgf_mem : gf ∈ Γ := by
            cases f with | J => exact Subgroup.subset_closure (Or.inl rfl) | X k _ => exact Γ.pow_mem (Subgroup.subset_closure (Or.inr rfl)) k.val
          have hconj_eq : evalWord J_g X_g (reduceAppend hord0 mid (mulLetter hord0 last [f])) =
              (gf⁻¹ * h) * a * (gf⁻¹ * h)⁻¹ := by
            rw [evalWord_reduceAppend hord0 J_g X_g hJ_sq hX_ord, evalWord_mulLetter hord0 J_g X_g hJ_sq hX_ord,
              evalWord, evalWord, mul_one]
            have hu_eval : gf * (evalWord J_g X_g mid * evalLetter J_g X_g last) = h * a * h⁻¹ := by
              have := hu0_eq
              rw [hmid, ← List.cons_append, evalWord_append] at this
              simpa only [gf, evalWord, mul_one, mul_assoc] using this
            calc evalWord J_g X_g mid * (evalLetter J_g X_g last * gf)
                = gf⁻¹ * (gf * (evalWord J_g X_g mid * evalLetter J_g X_g last)) * gf := by group
              _ = gf⁻¹ * (h * a * h⁻¹) * gf := by rw [hu_eval]
              _ = (gf⁻¹ * h) * a * (gf⁻¹ * h)⁻¹ := by group
          have hlen_lt : (reduceAppend hord0 mid (mulLetter hord0 last [f])).length < (f :: f2 :: fs2).length := by
            have h1 := length_reduceAppend_le hord0 mid (mulLetter hord0 last [f])
            have h2 : (mulLetter hord0 last [f]).length ≤ 1 := by
              cases last <;> cases f <;> simp [AltLetter.diffType] at hsame <;> simp only [mulLetter]
              · simp
              · split_ifs <;> simp
            have h3 : mid.length + 1 = (f2 :: fs2).length := by rw [hmid, List.length_append]; simp
            simp only [List.length_cons] at h3 ⊢; omega
          have hge := hmin (gf⁻¹ * h) (Γ.mul_mem (Γ.inv_mem hgf_mem) hh_mem) _
            (isReduced_reduceAppend hord0 mid _ (isReduced_mulLetter hord0 last [f] trivial)) hconj_eq
          omega
    cases hu0 : u0 with
    | nil => simp [hu0] at hu0_ge2
    | cons first rest =>
      have hne_u0 : first :: rest ≠ [] := List.cons_ne_nil _ _
      obtain ⟨last, hlast⟩ : ∃ last, (first :: rest).getLast? = some last :=
        ⟨(first :: rest).getLast hne_u0, List.getLast?_eq_some_getLast hne_u0⟩
      have hd := hdiff_ends first last (by simp [hu0]) (by simpa [hu0] using hlast)
      cases first with
      | J =>
        cases last with
        | J => exact False.elim hd
        | X kl hkl =>
          refine ⟨h * a * h⁻¹, h * b * h⁻¹, .J :: rest,
            Γ.mul_mem (Γ.mul_mem hh_mem ha_mem) (Γ.inv_mem hh_mem),
            Γ.mul_mem (Γ.mul_mem hh_mem hb_mem) (Γ.inv_mem hh_mem),
            by calc (h * a * h⁻¹) * (h * b * h⁻¹) = h * (a * b) * h⁻¹ := by group
              _ = h * (b * a) * h⁻¹ := by rw [hab_comm]
              _ = (h * b * h⁻¹) * (h * a * h⁻¹) := by group,
            ha'_inf,
            fun r s hrs => by rw [conj_zpow, conj_zpow] at hrs; have := congrArg (fun z => h⁻¹ * z * h) hrs; simpa [mul_assoc] using this,
            hu0 ▸ hu0_red, hu0 ▸ hu0_eq, ⟨rest, rfl⟩, ⟨kl, hkl, hlast⟩⟩
      | X k hk =>
        cases last with
        | X _ _ => exact False.elim hd
        | J =>
          let u_inv := invWord hord0 (.X k hk :: rest)
          have hu_inv_red : IsReduced u_inv := isReduced_invWord hord0 _ (hu0 ▸ hu0_red)
          have hu_inv_eval : evalWord J_g X_g u_inv = (h * a * h⁻¹)⁻¹ := by
            rw [evalWord_invWord hord0 J_g X_g hJ_sq hX_ord, ← hu0, hu0_eq]
          have hfirst_J : ∃ u1, u_inv = .J :: u1 := by
            have hne_r : rest ≠ [] := by intro hr; subst hr; simp at hlast
            have hsplit : ∃ mid, rest = mid ++ [.J] := by
              have hgl : rest.getLast hne_r = .J := by
                have hrl : rest.getLast? = some .J := by
                  cases rest with
                  | nil => exact (hne_r rfl).elim
                  | cons _ _ => simpa only [List.getLast?_cons_cons] using hlast
                rw [List.getLast?_eq_some_getLast hne_r] at hrl; injection hrl
              exact ⟨rest.dropLast, by rw [← hgl]; exact (List.dropLast_append_getLast hne_r).symm⟩
            obtain ⟨mid, rfl⟩ := hsplit
            refine ⟨(mid.reverse.map (AltLetter.inv hord0)) ++ [(AltLetter.X k hk).inv hord0], ?_⟩
            simp [u_inv, invWord, List.reverse_cons, List.reverse_append, AltLetter.inv]
          have hlast_X : ∃ kl hkl, u_inv.getLast? = some (.X kl hkl) := by
            refine ⟨⟨ordX - k.val, by omega⟩, by dsimp only; omega, ?_⟩
            simp [u_inv, invWord, List.reverse_cons, List.getLast?_append, AltLetter.inv]
          refine ⟨(h * a * h⁻¹)⁻¹, (h * b * h⁻¹)⁻¹, u_inv,
            Γ.inv_mem (Γ.mul_mem (Γ.mul_mem hh_mem ha_mem) (Γ.inv_mem hh_mem)),
            Γ.inv_mem (Γ.mul_mem (Γ.mul_mem hh_mem hb_mem) (Γ.inv_mem hh_mem)),
            by calc (h * a * h⁻¹)⁻¹ * (h * b * h⁻¹)⁻¹ = ((h * b * h⁻¹) * (h * a * h⁻¹))⁻¹ := (_root_.mul_inv_rev _ _).symm
              _ = ((h * a * h⁻¹) * (h * b * h⁻¹))⁻¹ := by
                congr 1; calc h * b * h⁻¹ * (h * a * h⁻¹) = h * (b * a) * h⁻¹ := by group
                  _ = h * (a * b) * h⁻¹ := by rw [hab_comm]
                  _ = h * a * h⁻¹ * (h * b * h⁻¹) := by group
              _ = (h * b * h⁻¹)⁻¹ * (h * a * h⁻¹)⁻¹ := _root_.mul_inv_rev _ _,
            fun k hk h1 => by rw [_root_.inv_zpow, inv_eq_one] at h1; exact ha'_inf k hk h1,
            fun r s hrs => by
              rw [_root_.inv_zpow, _root_.inv_zpow, _root_.inv_inj, conj_zpow, conj_zpow] at hrs
              have := congrArg (fun z => h⁻¹ * z * h) hrs; simpa [mul_assoc] using this,
            hu_inv_red, hu_inv_eval, hfirst_J, hlast_X⟩
  -- Step B: Centralizer-length pigeonhole!
  obtain ⟨a', b', u, ha'_mem, hb'_mem, hab'_comm, ha'_inf, hab_back, hu_red, hu_eval, ⟨u0, hu_head⟩, ⟨kl, hkl, hu_last⟩⟩ := hex_conj
  have hu_pos : 0 < u.length := by rw [hu_head]; simp
  have hcent_short : ∀ x ∈ Γ, x * a' = a' * x →
      ∃ (q : ℤ) (v : List (AltLetter ordX)),
        IsReduced v ∧ evalWord J_g X_g v = a' ^ q * x ∧ v.length < u.length := by
    intro x hx hxa
    classical
    have hne : ∃ n : ℕ, ∃ (q : ℤ) (v : List (AltLetter ordX)),
        IsReduced v ∧ evalWord J_g X_g v = a' ^ q * x ∧ v.length = n := by
      obtain ⟨vx, hvx_red, hvx_eq⟩ := exists_reduced_word hord J_g X_g hJ_sq hX_ord hx
      exact ⟨vx.length, 0, vx, hvx_red, by simp [hvx_eq], rfl⟩
    obtain ⟨q, v, hv_red, hv_eq, hv_len⟩ := Nat.find_spec hne
    have hv_min : ∀ (q' : ℤ) (v' : List (AltLetter ordX)),
        IsReduced v' → evalWord J_g X_g v' = a' ^ q' * x → v.length ≤ v'.length := fun q' v' hv' heq' => by
      rw [hv_len]; exact Nat.find_min' hne ⟨q', v', hv', heq', rfl⟩
    let y := a' ^ q * x
    have hya : y * a' = a' * y := by
      calc (a' ^ q * x) * a' = a' ^ q * (x * a') := by rw [mul_assoc]
        _ = a' ^ q * (a' * x) := by rw [hxa]
        _ = a' * (a' ^ q * x) := by rw [← mul_assoc, ← _root_.zpow_add_one, add_comm q 1, _root_.zpow_one_add, mul_assoc]
    have hred_uv : ∀ w1 w2 : List (AltLetter ordX), IsReduced w1 → IsReduced w2 →
        (∀ l1 l2, w1.getLast? = some l1 → w2.head? = some l2 → l1.diffType l2) →
        IsReduced (w1 ++ w2) := by
      intro w1 w2 h1 h2 hjoin; induction w1 with
      | nil => exact h2
      | cons c cs ih =>
        cases cs with
        | nil => cases w2 with | nil => exact h1 | cons d ds => exact ⟨hjoin c d rfl rfl, h2⟩
        | cons c2 cs2 => exact ⟨h1.1, ih h1.2 fun l1 l2 hl1 hl2 => hjoin l1 l2 (by simpa using hl1) hl2⟩
    have hcomm_words : reduceAppend hord0 u v = reduceAppend hord0 v u := by
      refine heval_inj _ _ (isReduced_reduceAppend hord0 u v hv_red) (isReduced_reduceAppend hord0 v u hu_red) ?_
      rw [evalWord_reduceAppend hord0 J_g X_g hJ_sq hX_ord, evalWord_reduceAppend hord0 J_g X_g hJ_sq hX_ord, hu_eval, hv_eq, hya]
    have hcase_J : ∀ w : List (AltLetter ordX), IsReduced w → (∃ w0, w = .J :: w0) → u.length ≤ w.length →
        reduceAppend hord0 u w = reduceAppend hord0 w u → ∃ w', w = u ++ w' ∧ IsReduced w' := by
      intro w hw ⟨w0, hwJ⟩ hlen hcw
      have huv_red : IsReduced (u ++ w) := hred_uv u w hu_red hw fun l1 l2 hl1 hl2 => by
        rw [hu_last] at hl1; injection hl1 with h1; subst h1
        rw [hwJ] at hl2; injection hl2 with h2; subst h2; trivial
      rw [reduceAppend_eq_append_of_isReduced hord0 u w huv_red] at hcw
      have hwu_eq := reduceAppend_eq_append_of_length_eq hord0 w u (by rw [← hcw, List.length_append, add_comm])
      rw [hwu_eq] at hcw
      have htake := congrArg (List.take u.length) hcw
      rw [List.take_left, List.take_append_of_le_length hlen] at htake
      refine ⟨w.drop u.length, by conv_lhs => rw [← List.take_append_drop u.length w, ← htake], ?_⟩
      have hdrop_red : ∀ (k : ℕ) (L : List (AltLetter ordX)), IsReduced L → IsReduced (L.drop k) := by
        intro k; induction k with | zero => intro L hL; exact hL | succ k ih => intro L hL; cases L with | nil => trivial | cons _ xs => exact ih xs (isReduced_tail hL)
      exact hdrop_red u.length w hw
    refine ⟨q, v, hv_red, hv_eq, ?_⟩
    by_contra hge; push_neg at hge
    cases hv_cases : v with
    | nil => rw [hv_cases] at hge; simp only [List.length_nil] at hge; omega
    | cons first rest =>
      cases first with
      | J =>
        obtain ⟨w', hw'eq, hw'red⟩ := hcase_J v hv_red ⟨rest, hv_cases⟩ hge hcomm_words
        have hw'_eval : evalWord J_g X_g w' = a' ^ (q - 1) * x := by
          have h1 : a' * evalWord J_g X_g w' = a' ^ q * x := by
            calc a' * evalWord J_g X_g w' = evalWord J_g X_g u * evalWord J_g X_g w' := by rw [hu_eval]
              _ = evalWord J_g X_g (u ++ w') := (evalWord_append J_g X_g u w').symm
              _ = evalWord J_g X_g v := by rw [hw'eq]
              _ = a' ^ q * x := hv_eq
          calc evalWord J_g X_g w' = a'⁻¹ * (a' * evalWord J_g X_g w') := by group
            _ = a'⁻¹ * (a' ^ q * x) := by rw [h1]
            _ = a' ^ (q - 1) * x := by rw [← mul_assoc, ← _root_.zpow_neg_one, ← _root_.zpow_add, add_comm (-1) q, sub_eq_add_neg]
        have hle := hv_min (q - 1) w' hw'red hw'_eval
        have hlen_sum : v.length = u.length + w'.length := by rw [hw'eq, List.length_append]
        omega
      | X kx hkx =>
        have hne_v : v ≠ [] := by rw [hv_cases]; exact List.cons_ne_nil _ _
        obtain ⟨vlast, hvlast⟩ : ∃ vl, v.getLast? = some vl := ⟨v.getLast hne_v, List.getLast?_eq_some_getLast hne_v⟩
        cases vlast with
        | X _ _ =>
          have hvu_red : IsReduced (v ++ u) := hred_uv v u hv_red hu_red fun l1 l2 hl1 hl2 => by
            rw [hvlast] at hl1; injection hl1 with h1; subst h1
            rw [hu_head] at hl2; injection hl2 with h2; subst h2; trivial
          have hvu_len : (reduceAppend hord0 v u).length = v.length + u.length := by
            rw [reduceAppend_eq_append_of_isReduced hord0 v u hvu_red, List.length_append]
          have hne_u : u ≠ [] := by rw [hu_head]; exact List.cons_ne_nil _ _
          have hu_pre : u = u.dropLast ++ [.X kl hkl] := by
            have hgl : u.getLast hne_u = .X kl hkl := by rw [List.getLast?_eq_some_getLast hne_u] at hu_last; injection hu_last
            rw [← hgl]; exact (List.dropLast_append_getLast hne_u).symm
          have huv_lt : (reduceAppend hord0 u v).length < u.length + v.length := by
            have hstep : reduceAppend hord0 u v = reduceAppend hord0 u.dropLast (mulLetter hord0 (.X kl hkl) v) := by
              conv_lhs => rw [hu_pre]
              simp only [reduceAppend, List.foldr_append, List.foldr_cons, List.foldr_nil]
            rw [hstep]
            have h1 := length_reduceAppend_le hord0 u.dropLast (mulLetter hord0 (.X kl hkl) v)
            have h2 : (mulLetter hord0 (.X kl hkl) v).length < v.length + 1 := by
              rw [hv_cases]; dsimp only [mulLetter]; split_ifs <;> (simp; try omega)
            have h3 : u.length = u.dropLast.length + 1 := by
              conv_lhs => rw [hu_pre]; simp only [List.length_append, List.length_singleton]
            omega
          rw [hcomm_words, hvu_len] at huv_lt; omega
        | J =>
          let vi := invWord hord0 v
          have hvi_red : IsReduced vi := isReduced_invWord hord0 v hv_red
          have hvi_len : vi.length = v.length := by simp [vi, invWord]
          have hvi_head : ∃ w0, vi = .J :: w0 := by
            have hpre : v = v.dropLast ++ [.J] := by
              have hgl : v.getLast hne_v = .J := by rw [List.getLast?_eq_some_getLast hne_v] at hvlast; injection hvlast
              rw [← hgl]; exact (List.dropLast_append_getLast hne_v).symm
            refine ⟨v.dropLast.reverse.map (AltLetter.inv hord0), ?_⟩
            conv_lhs => dsimp only [vi]; rw [hpre]
            simp [invWord, List.reverse_append, AltLetter.inv]
          have hvi_comm : reduceAppend hord0 u vi = reduceAppend hord0 vi u := by
            refine heval_inj _ _ (isReduced_reduceAppend hord0 u vi hvi_red) (isReduced_reduceAppend hord0 vi u hu_red) ?_
            rw [evalWord_reduceAppend hord0 J_g X_g hJ_sq hX_ord, evalWord_reduceAppend hord0 J_g X_g hJ_sq hX_ord,
              evalWord_invWord hord0 J_g X_g hJ_sq hX_ord, hu_eval, hv_eq]
            change a' * y⁻¹ = y⁻¹ * a'
            calc a' * y⁻¹ = y⁻¹ * (y * a') * y⁻¹ := by group
              _ = y⁻¹ * (a' * y) * y⁻¹ := by rw [hya]
              _ = y⁻¹ * a' := by group
          obtain ⟨w', hw'eq, hw'red⟩ := hcase_J vi hvi_red hvi_head (by omega) hvi_comm
          have hw'i_eval : evalWord J_g X_g (invWord hord0 w') = a' ^ (q + 1) * x := by
            rw [evalWord_invWord hord0 J_g X_g hJ_sq hX_ord]
            have h1 : a' * evalWord J_g X_g w' = y⁻¹ := by
              rw [← hu_eval, ← evalWord_append, ← hw'eq, evalWord_invWord hord0 J_g X_g hJ_sq hX_ord, hv_eq]
            have h2 : evalWord J_g X_g w' = a'⁻¹ * y⁻¹ := by
              calc evalWord J_g X_g w' = a'⁻¹ * (a' * evalWord J_g X_g w') := by group
                _ = a'⁻¹ * y⁻¹ := by rw [h1]
            rw [h2, _root_.mul_inv_rev, inv_inv, inv_inv, hya]; simp only [y, ← mul_assoc, ← _root_.zpow_one_add, add_comm 1 q]
          have hle := hv_min (q + 1) (invWord hord0 w') (isReduced_invWord hord0 w' hw'red) hw'i_eval
          have hlen_sum : v.length = u.length + w'.length := by rw [← hvi_len, hw'eq, List.length_append]
          have hlen_i : (invWord hord0 w').length = w'.length := by simp [invWord]
          omega
  have hb_short : ∀ k : ℕ, ∃ (q : ℤ) (v : List (AltLetter ordX)),
      v.length < u.length ∧ evalWord J_g X_g v = a' ^ q * b' ^ k := fun k => by
    obtain ⟨q, v, _, heq, hlt⟩ := hcent_short (b' ^ k) (Γ.pow_mem hb'_mem k) (Commute.pow_left hab'_comm.symm k)
    exact ⟨q, v, hlt, heq⟩
  choose q_of v_of hv_lt hv_eq using hb_short
  let enc : {v : List (AltLetter ordX) // v.length < u.length} → (Fin u.length → Option (AltLetter ordX)) :=
    fun ⟨v, _⟩ i => v[i.val]?
  have henc_inj : Function.Injective enc := by
    rintro ⟨v1, h1⟩ ⟨v2, h2⟩ heq; apply Subtype.ext; refine List.ext_getElem? fun i => ?_
    by_cases hi : i < u.length
    · exact congrFun heq ⟨i, hi⟩
    · have hle1 : v1.length ≤ i := le_of_lt (lt_of_lt_of_le h1 (not_lt.mp hi))
      have hle2 : v2.length ≤ i := le_of_lt (lt_of_lt_of_le h2 (not_lt.mp hi))
      rw [List.getElem?_eq_none hle1, List.getElem?_eq_none hle2]
  haveI : Finite {v : List (AltLetter ordX) // v.length < u.length} := Finite.of_injective enc henc_inj
  obtain ⟨k1, k2, hkne, hv12⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨v_of k, hv_lt k⟩ : {v : List (AltLetter ordX) // v.length < u.length}))
  wlog hklt : k1 < k2 generalizing k1 k2
  · exact this k2 k1 hkne.symm hv12.symm (lt_of_le_of_ne (not_lt.mp hklt) hkne.symm)
  have hv12' : v_of k1 = v_of k2 := congrArg Subtype.val hv12
  have hval_eq : a' ^ q_of k1 * b' ^ k1 = a' ^ q_of k2 * b' ^ k2 := by
    rw [← hv_eq k1, ← hv_eq k2, hv12']
  have hpow_eq : a' ^ (q_of k1 - q_of k2) = b' ^ ((k2 : ℤ) - (k1 : ℤ)) := by
    calc a' ^ (q_of k1 - q_of k2)
        = (a' ^ q_of k2)⁻¹ * a' ^ q_of k1 := by rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg]
      _ = (a' ^ q_of k2)⁻¹ * (a' ^ q_of k1 * b' ^ k1) * (b' ^ k1)⁻¹ := by group
      _ = (a' ^ q_of k2)⁻¹ * (a' ^ q_of k2 * b' ^ k2) * (b' ^ k1)⁻¹ := by rw [hval_eq]
      _ = b' ^ k2 * (b' ^ k1)⁻¹ := by group
      _ = b' ^ ((k2 : ℤ) - (k1 : ℤ)) := by rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg, _root_.zpow_natCast, _root_.zpow_natCast]
  have hab_eq := hab_back (q_of k1 - q_of k2) ((k2 : ℤ) - (k1 : ℤ)) hpow_eq
  have hT_eq : T₁ ^ ((n1 : ℤ) * (q_of k1 - q_of k2)) * T₂ ^ (-((n2 : ℤ) * ((k2 : ℤ) - (k1 : ℤ)))) = 1 := by
    have h1 : T₁ ^ ((n1 : ℤ) * (q_of k1 - q_of k2)) = T₂ ^ ((n2 : ℤ) * ((k2 : ℤ) - (k1 : ℤ))) := by
      dsimp only [a, b] at hab_eq
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul] at hab_eq
      exact hab_eq
    rw [h1, _root_.zpow_neg, mul_inv_cancel]
  exact absurd (neg_eq_zero.mp (hTindep _ _ hT_eq).2) (mul_ne_zero (by omega) (by omega))

/-! ### 4. Unconditional Single-Cone & Minimal-`J`-Count DFA Orbit-Barrier Soundness (`Lemma 6.6`) -/

/-- Evaluate a right-to-left sequence `[k_1, ..., k_L]` as `g_{k_L} * ... * g_{k_1}` where `g_k = J X^k`. -/
def evalGSeq {G : Type*} [Group G] (Jg Xg : G) : List ℕ → G
  | [] => 1
  | k :: rest => evalGSeq Jg Xg rest * (Jg * Xg ^ k)

/-- A word `ks` avoids a forbidden list `F` if no `fw ∈ F` occurs as a contiguous sublist of `ks`. -/
def AvoidsForbid (F : List (List ℕ)) (ks : List ℕ) : Prop :=
  ∀ fw ∈ F, ∀ pre suf : List ℕ, ks ≠ pre ++ fw ++ suf

/-- A raw word in `J` (represented by `none`) and `X^a` (represented by `some a`). -/
def rawJCount : List (Option ℕ) → ℕ
  | [] => 0
  | none :: rest => rawJCount rest + 1
  | some _ :: rest => rawJCount rest

def evalRaw {G : Type*} [Group G] (Jg Xg : G) : List (Option ℕ) → G
  | [] => 1
  | none :: rest => Jg * evalRaw Jg Xg rest
  | some a :: rest => Xg ^ a * evalRaw Jg Xg rest

private theorem evalRaw_append {G : Type*} [Group G] (Jg Xg : G) (w1 w2 : List (Option ℕ)) :
    evalRaw Jg Xg (w1 ++ w2) = evalRaw Jg Xg w1 * evalRaw Jg Xg w2 := by
  induction w1 with
  | nil => simp [evalRaw]
  | cons x xs ih => cases x <;> simp [evalRaw, ih, mul_assoc]

private theorem rawJCount_append (w1 w2 : List (Option ℕ)) :
    rawJCount (w1 ++ w2) = rawJCount w1 + rawJCount w2 := by
  induction w1 with
  | nil => simp [rawJCount]
  | cons x xs ih =>
    cases x with
    | none => simp [rawJCount, ih]; omega
    | some _ => simp [rawJCount, ih]

private theorem evalGSeq_append {G : Type*} [Group G] (Jg Xg : G) (w1 w2 : List ℕ) :
    evalGSeq Jg Xg (w1 ++ w2) = evalGSeq Jg Xg w2 * evalGSeq Jg Xg w1 := by
  induction w1 with
  | nil => simp [evalGSeq]
  | cons k ks ih => simp [evalGSeq, ih, mul_assoc]

private def rawOfGSeq : List ℕ → List (Option ℕ)
  | [] => []
  | k :: rest => rawOfGSeq rest ++ [none, some k]

private theorem evalRaw_rawOfGSeq {G : Type*} [Group G] (Jg Xg : G) (ks : List ℕ) :
    evalRaw Jg Xg (rawOfGSeq ks) = evalGSeq Jg Xg ks := by
  induction ks with
  | nil => rfl
  | cons k rest ih => simp [rawOfGSeq, evalRaw_append, evalRaw, evalGSeq, ih]

private theorem rawJCount_rawOfGSeq (ks : List ℕ) : rawJCount (rawOfGSeq ks) = ks.length := by
  induction ks with
  | nil => rfl
  | cons k rest ih => simp [rawOfGSeq, rawJCount_append, rawJCount, ih]

set_option maxHeartbeats 800000 in
/-- **Unconditional Minimal-`J`-Count Automaton Orbit-Barrier Theorem (`Lemma 6.6`)**:
Covers BOTH the single-cone orbit barrier (`Q = Fin 1`, `F = []`, e.g. `A1.1.1.9_B2.15`) and the
multi-state minimal-`J`-count DFA orbit barrier (e.g. `A1.1.1.3.12_B2.20`). -/
theorem dfa_barrier_index_eq_zero {ordX numStates : ℕ} (hord : 2 ≤ ordX)
    (X_mat J_mat : Matrix (Fin 9) (Fin 9) ℤ)
    (X_g J_g : IntOrthGroup G_UA7)
    (hX_app : ∀ x : Fin 9 → ℚ, X_g.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ_app : ∀ x : Fin 9 → ℚ, J_g.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hX_ord : X_g ^ ordX = 1) (hJ_sq : J_g ^ 2 = 1)
    (pX : Fin 9 → ℤ) (hXpX : X_mat.mulVec pX = pX)
    (F : List (List ℕ))
    (hF_rep : ∀ fw ∈ F, ∃ rep : List (Option ℕ),
      rawJCount rep < fw.length ∧ evalRaw J_g X_g rep = evalGSeq J_g X_g fw)
    (q₀ : Fin numStates)
    (delta : Fin numStates → ℕ → Option (Fin numStates))
    (A_q : Fin numStates → List (Fin 9 → ℤ))
    (hv0_in : castR (J_mat.mulVec pX) ∈ D_cone pX (A_q q₀))
    -- Any forbid-free word `ks` (`1 ≤ k < ordX`) is accepted by `delta` starting from `q₀`
    (hdfa_accept : ∀ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) → AvoidsForbid F ks →
      ∃ q : Fin numStates,
        ks.foldl (fun oq k => oq.bind (fun s => delta s k)) (some q₀) = some q)
    -- Every defined DFA transition maps `D(A_q)` into `D(A_{q'})` under `J * X^k`
    (hdfa_pb : ∀ (q q' : Fin numStates) (k : ℕ), 1 ≤ k → k < ordX →
      delta q k = some q' →
      ∀ x ∈ D_cone pX (A_q q),
        ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone pX (A_q q'))
    -- Integral Eichler transvection `T = E_{u, v}` escaping `{pX} ∪ ⋃_{k0, q} X^{k0}(D(A_q))` for all `n ≥ N₀`
    (u v : Fin 9 → ℤ) (h : ℤ)
    (huu : B_Z u u = 0) (huv : B_Z u v = 0) (hvv : B_Z v v = 2 * h)
    (hw1_orth : B_Z pX (fun i => B_Z pX v * u i - B_Z pX u * v i) = 0)
    (hw2_neg : B_Z pX (fun i => h * (-B_Z pX u) * u i) < 0)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (hesc : ∀ (q : Fin numStates) (k₀ : ℕ), k₀ < ordX →
      ∃ a ∈ A_q q,
        let w1 : Fin 9 → ℤ := fun i => B_Z pX v * u i - B_Z pX u * v i
        let w2 : Fin 9 → ℤ := fun i => h * (-B_Z pX u) * u i
        let Xinv := X_mat ^ ((ordX - k₀) % ordX)
        let c2 := B_Z (Xinv.mulVec w2) a
        let c1 := B_Z (Xinv.mulVec w1) a
        let c0 := B_Z (Xinv.mulVec pX) a
        0 < c2 ∧ 0 < c2 * (N₀ : ℤ) * (N₀ : ℤ) + c1 * (N₀ : ℤ) + c0 ∧
        0 ≤ 2 * c2 * (N₀ : ℤ) + c1) :
    (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0 := by
  have hord0 : 0 < ordX := by omega
  have hXpow_mat : ∀ k : ℕ, (X_g ^ k).val = fun x => ((X_mat ^ k).map (Int.castRingHom ℚ)).mulVec x := by
    intro k; induction k with
    | zero => ext x i; simp
    | succ k ih =>
      ext x i; rw [pow_succ']; change X_g.val ((X_g ^ k).val x) i = _
      rw [ih, hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
  have hXpow_id : X_mat ^ ordX = 1 := by
    ext i j
    have h1 := congrArg (fun g : IntOrthGroup G_UA7 => g.val (Pi.single j 1) i) hX_ord
    dsimp only at h1
    rw [hXpow_mat ordX] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom,
      OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply] at h1 ⊢
    exact_mod_cast h1
  have hXg_pX : X_g.val (castVec ℚ pX) = castVec ℚ pX := by
    rw [hX_app]; ext i; simp [castVec, Matrix.mulVec, dotProduct]
    have := congrFun hXpX i; simp only [Matrix.mulVec, dotProduct] at this; exact_mod_cast this
  have hXpow_pX : ∀ a : ℕ, (X_g ^ a).val (castVec ℚ pX) = castVec ℚ pX := fun a => by
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ']; change X_g.val ((X_g ^ a).val (castVec ℚ pX)) = _; rw [ih, hXg_pX]
  -- Step 1: Every `g ∈ closure {J_g, X_g}` equals `evalRaw J_g X_g w` for some raw word `w`.
  have hex_raw : ∀ g ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)),
      ∃ w : List (Option ℕ), evalRaw J_g X_g w = g := by
    intro g hg
    refine Subgroup.closure_induction (p := fun x _ => ∃ w, evalRaw J_g X_g w = x) ?_ ?_ ?_ ?_ hg
    · intro x hx; rcases hx with rfl | rfl
      · exact ⟨[none], by simp [evalRaw]⟩
      · exact ⟨[some 1], by simp [evalRaw]⟩
    · exact ⟨[], rfl⟩
    · rintro x y _ _ ⟨wx, rfl⟩ ⟨wy, rfl⟩; exact ⟨wx ++ wy, evalRaw_append J_g X_g wx wy⟩
    · rintro x _ ⟨wx, rfl⟩
      have hinv : ∀ w : List (Option ℕ), ∃ w', evalRaw J_g X_g w' = (evalRaw J_g X_g w)⁻¹ := by
        intro w; induction w with
        | nil => exact ⟨[], by simp [evalRaw]⟩
        | cons a rest ih =>
          obtain ⟨w', hw'⟩ := ih
          cases a with
          | none =>
            refine ⟨w' ++ [none], ?_⟩
            simp only [evalRaw_append, hw', evalRaw, mul_one, _root_.mul_inv_rev]
            congr 1; exact eq_inv_of_mul_eq_one_left (by simpa [sq] using hJ_sq)
          | some k =>
            refine ⟨w' ++ [some ((ordX - k % ordX) % ordX)], ?_⟩
            simp only [evalRaw_append, hw', evalRaw, mul_one, _root_.mul_inv_rev]
            congr 1; refine eq_inv_of_mul_eq_one_left ?_
            have hXmod : ∀ t : ℕ, X_g ^ (t % ordX) = X_g ^ t := fun t => by
              conv_rhs => rw [← Nat.div_add_mod t ordX, pow_add, pow_mul, hX_ord, one_pow, one_mul]
            rw [hXmod, ← hXmod k, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt k hord0).le, hX_ord]
      exact hinv wx
  -- Step 2: By strong induction on `rawJCount w`, every `evalRaw J_g X_g w · pX` is either `pX` or
  -- `(X_g ^ k₀ * evalGSeq J_g X_g ks * J_g) · pX` with `k₀ < ordX`, `ks` entries in `1..ordX-1`, and `AvoidsForbid F ks`!
  have hnorm_orbit : ∀ (n : ℕ) (w : List (Option ℕ)), rawJCount w ≤ n →
      (evalRaw J_g X_g w).val (castVec ℚ pX) = castVec ℚ pX ∨
      ∃ (k₀ : ℕ) (ks : List ℕ), k₀ < ordX ∧ (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) ∧ AvoidsForbid F ks ∧
        (evalRaw J_g X_g w).val (castVec ℚ pX) =
          (X_g ^ k₀ * evalGSeq J_g X_g ks * J_g).val (castVec ℚ pX) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw_le
      -- First normalize `w` without increasing `rawJCount` into either `pX` or `X^{k0} * evalGSeq ks * J` (with `ks.length + 1 ≤ rawJCount w`)!
      have hdecomp : ∀ u : List (Option ℕ),
          (evalRaw J_g X_g u).val (castVec ℚ pX) = castVec ℚ pX ∨
          ∃ (k₀ : ℕ) (ks : List ℕ), k₀ < ordX ∧ (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) ∧
            ks.length + 1 ≤ rawJCount u ∧
            (evalRaw J_g X_g u).val (castVec ℚ pX) =
              (X_g ^ k₀ * evalGSeq J_g X_g ks * J_g).val (castVec ℚ pX) := by
        intro u
        -- Induction on `u.length`!
        have hlen_ind : ∀ (L : ℕ) (u : List (Option ℕ)), u.length ≤ L →
            (evalRaw J_g X_g u).val (castVec ℚ pX) = castVec ℚ pX ∨
            ∃ (k₀ : ℕ) (ks : List ℕ), k₀ < ordX ∧ (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) ∧
              ks.length + 1 ≤ rawJCount u ∧
              (evalRaw J_g X_g u).val (castVec ℚ pX) =
                (X_g ^ k₀ * evalGSeq J_g X_g ks * J_g).val (castVec ℚ pX) := by
          intro L; induction L with
          | zero =>
            intro u hu; have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; left; rfl
          | succ L ihL =>
            intro u hu
            cases u with
            | nil => left; rfl
            | cons a rest =>
              have hrest := ihL rest (by simp at hu; omega)
              have hXmod : ∀ t : ℕ, X_g ^ (t % ordX) = X_g ^ t := fun t => by
                conv_rhs => rw [← Nat.div_add_mod t ordX, pow_add, pow_mul, hX_ord, one_pow, one_mul]
              cases a with
              | some m =>
                rcases hrest with hfix | ⟨k₀, ks, hk₀, hks_bd, hks_len, heq⟩
                · left
                  change (X_g ^ m).val ((evalRaw J_g X_g rest).val (castVec ℚ pX)) = _
                  rw [hfix, hXpow_pX]
                · right
                  refine ⟨(m + k₀) % ordX, ks, Nat.mod_lt _ hord0, hks_bd, by simpa [rawJCount] using hks_len, ?_⟩
                  change (X_g ^ m).val ((evalRaw J_g X_g rest).val (castVec ℚ pX)) = _
                  rw [heq]; change (X_g ^ m * (X_g ^ k₀ * evalGSeq J_g X_g ks * J_g)).val _ = _
                  rw [← mul_assoc, ← mul_assoc, ← pow_add, hXmod]
              | none =>
                rcases hrest with hfix | ⟨k₀, ks, hk₀, hks_bd, hks_len, heq⟩
                · right
                  refine ⟨0, [], hord0, by simp, by simp [rawJCount], ?_⟩
                  change J_g.val ((evalRaw J_g X_g rest).val (castVec ℚ pX)) = _
                  rw [hfix]; simp [evalGSeq]
                · by_cases hk0 : k₀ = 0
                  · -- `J * (1 * evalGSeq ks * J) = J * evalGSeq ks * J`: cancels `J` if `ks = []`, or cancels leading `J` of `ks`!
                    subst hk0
                    have hJJ : J_g * J_g = 1 := by simpa [sq] using hJ_sq
                    -- Look at the LAST element of `ks` (which is the leftmost `J X^k` in `evalGSeq ks`)!
                    cases hrev : ks.reverse with
                    | nil =>
                      have hks_nil : ks = [] := by simpa using congrArg List.reverse hrev
                      subst hks_nil; left
                      change J_g.val ((evalRaw J_g X_g rest).val (castVec ℚ pX)) = _
                      rw [heq]; change (J_g * (1 * 1 * J_g)).val _ = _
                      simp [hJJ]
                    | cons klast prev_rev =>
                      let prev := prev_rev.reverse
                      have hks_eq : ks = prev ++ [klast] := by
                        have := congrArg List.reverse hrev; simpa [prev] using this
                      right
                      refine ⟨klast, prev, (hks_bd klast (by rw [hks_eq]; simp)).2,
                        fun k hk => hks_bd k (by rw [hks_eq]; simp [hk]),
                        by rw [hks_eq, List.length_append] at hks_len; simp [rawJCount] at hks_len ⊢; omega, ?_⟩
                      change J_g.val ((evalRaw J_g X_g rest).val (castVec ℚ pX)) = _
                      rw [heq, hks_eq, evalGSeq_append]
                      change (J_g * (X_g ^ 0 * (evalGSeq J_g X_g [klast] * evalGSeq J_g X_g prev) * J_g)).val _ = _
                      simp only [pow_zero, one_mul, evalGSeq, ← mul_assoc, hJJ]
                  · right
                    refine ⟨0, ks ++ [k₀], hord0, fun k hk => by
                        simp only [List.mem_append, List.mem_singleton] at hk
                        rcases hk with h | rfl
                        · exact hks_bd k h
                        · exact ⟨by omega, hk₀⟩,
                      by simp [rawJCount]; omega, ?_⟩
                    change J_g.val ((evalRaw J_g X_g rest).val (castVec ℚ pX)) = _
                    rw [heq, evalGSeq_append]
                    change (J_g * (X_g ^ k₀ * evalGSeq J_g X_g ks * J_g)).val _ = _
                    simp only [pow_zero, one_mul, evalGSeq, mul_assoc]
        exact hlen_ind u.length u le_rfl
      rcases hdecomp w with hfix | ⟨k₀, ks, hk₀, hks_bd, hks_len, heq⟩
      · exact Or.inl hfix
      · by_cases hav : AvoidsForbid F ks
        · exact Or.inr ⟨k₀, ks, hk₀, hks_bd, hav, heq⟩
        · -- `ks` contains a forbidden subword `fw ∈ F`! Replace `fw` by `rep` with strictly fewer `J`-letters!
          simp only [AvoidsForbid, not_forall, Classical.not_not] at hav
          obtain ⟨fw, hfw_mem, pre, suf, hks_eq⟩ := hav
          obtain ⟨rep, hrep_lt, hrep_eq⟩ := hF_rep fw hfw_mem
          let w_new : List (Option ℕ) := [some k₀] ++ rawOfGSeq suf ++ rep ++ rawOfGSeq pre ++ [none]
          have hcount_lt : rawJCount w_new < n := by
            simp only [w_new, rawJCount_append, rawJCount, rawJCount_rawOfGSeq]
            have hlen_ks : ks.length = pre.length + fw.length + suf.length := by
              rw [hks_eq, List.length_append, List.length_append]
            omega
          have heval_eq : evalRaw J_g X_g w_new = X_g ^ k₀ * evalGSeq J_g X_g ks * J_g := by
            simp only [w_new, evalRaw_append, evalRaw, mul_one, evalRaw_rawOfGSeq, hrep_eq,
              hks_eq, evalGSeq_append, mul_assoc]
          have hind := ih (rawJCount w_new) hcount_lt w_new le_rfl
          rw [heval_eq] at hind
          rcases hind with hfix2 | ⟨k₀', ks', hk₀', hks'bd, hks'av, heq2⟩
          · left; rw [heq, hfix2]
          · right; exact ⟨k₀', ks', hk₀', hks'bd, hks'av, heq.trans heq2⟩
  -- Step 3: Any forbid-free `ks` places `(evalGSeq ks * J_g) · pX` inside `D_cone pX (A_q q)`!
  have hwalk : ∀ (ks : List ℕ) (q : Fin numStates),
      (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) →
      ks.foldl (fun oq k => oq.bind (fun s => delta s k)) (some q₀) = some q →
      ∃ v_int : Fin 9 → ℤ,
        (evalGSeq J_g X_g ks * J_g).val (castVec ℚ pX) = castVec ℚ v_int ∧
        castR v_int ∈ D_cone pX (A_q q) := by
    -- Prove for arbitrary starting state `q_start` and vector `v_start` by induction on `ks`!
    have hgen : ∀ (ks : List ℕ) (q_start q_end : Fin numStates) (v_start : Fin 9 → ℤ),
        (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) →
        castR v_start ∈ D_cone pX (A_q q_start) →
        ks.foldl (fun oq k => oq.bind (fun s => delta s k)) (some q_start) = some q_end →
        ∃ v_end : Fin 9 → ℤ,
          (evalGSeq J_g X_g ks).val (castVec ℚ v_start) = castVec ℚ v_end ∧
          castR v_end ∈ D_cone pX (A_q q_end) := by
      intro ks
      induction ks with
      | nil =>
        intro qs qe vs _ hvs hfold
        simp at hfold; subst hfold; exact ⟨vs, rfl, hvs⟩
      | cons k rest ih =>
        intro qs qe vs hbd hvs hfold
        simp only [List.foldl_cons, Option.bind_some] at hfold
        cases hstep : delta qs k with
        | none =>
          rw [hstep] at hfold
          have hnone : ∀ L : List ℕ, L.foldl (fun oq k => oq.bind (fun s => delta s k)) none = none := by
            intro L; induction L with | nil => rfl | cons _ _ ihL => exact ihL
          rw [hnone] at hfold; cases hfold
        | some qmid =>
          rw [hstep] at hfold
          have hk := hbd k (List.mem_cons_self ..)
          let v_mid : Fin 9 → ℤ := (J_mat * X_mat ^ k).mulVec vs
          have hmid_in : castR v_mid ∈ D_cone pX (A_q qmid) := by
            have hMR : castR v_mid = ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec (castR vs) := by
              ext i; simp [v_mid, castR, Matrix.mulVec, dotProduct]
            rw [hMR]; exact hdfa_pb qs qmid k hk.1 hk.2 hstep (castR vs) hvs
          obtain ⟨v_end, hv_endQ, hv_end_in⟩ :=
            ih qmid qe v_mid (fun x hx => hbd x (List.mem_cons_of_mem _ hx)) hmid_in hfold
          refine ⟨v_end, ?_, hv_end_in⟩
          change (evalGSeq J_g X_g rest).val ((J_g * X_g ^ k).val (castVec ℚ vs)) = _
          have hJX : (J_g * X_g ^ k).val (castVec ℚ vs) = castVec ℚ v_mid := by
            change J_g.val ((X_g ^ k).val (castVec ℚ vs)) = _
            rw [hXpow_mat, hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul]
            ext i; simp [v_mid, castVec, Matrix.mulVec, dotProduct]
          rw [hJX, hv_endQ]
    intro ks q hbd hfold
    obtain ⟨v_end, hvQ, hv_in⟩ := hgen ks q₀ q (J_mat.mulVec pX) hbd hv0_in hfold
    refine ⟨v_end, ?_, hv_in⟩
    change (evalGSeq J_g X_g ks).val (J_g.val (castVec ℚ pX)) = _
    have hJpX : J_g.val (castVec ℚ pX) = castVec ℚ (J_mat.mulVec pX) := by
      rw [hJ_app]; ext i; simp [castVec, Matrix.mulVec, dotProduct]
    rw [hJpX, hvQ]
  -- Step 4: Eichler transvection `T = eichlerElem u v h` escapes `Γ` for all `n ≥ N₀`!
  let T_g := eichlerElem u v h huu huv hvv
  refine OrbitBridge.index_eq_zero_of_tail_escape _ T_g N₀ hN₀ fun n hn hTn_mem => ?_
  obtain ⟨w, hw_eq⟩ := hex_raw (T_g ^ n) hTn_mem
  have hTn_val : (evalRaw J_g X_g w).val (castVec ℚ pX) =
      castVec ℚ (fun i => pX i + (n : ℤ) * (B_Z pX v * u i - B_Z pX u * v i) +
        ((n : ℤ) * (n : ℤ)) * (h * (-B_Z pX u) * u i)) := by
    rw [hw_eq]; exact eichler_pow_apply u v h huu huv hvv pX n
  let w1 : Fin 9 → ℤ := fun i => B_Z pX v * u i - B_Z pX u * v i
  let w2 : Fin 9 → ℤ := fun i => h * (-B_Z pX u) * u i
  let yn : Fin 9 → ℤ := fun i => pX i + (n : ℤ) * w1 i + ((n : ℤ) * (n : ℤ)) * w2 i
  have hyn_eq : (evalRaw J_g X_g w).val (castVec ℚ pX) = castVec ℚ yn := hTn_val
  rcases hnorm_orbit (rawJCount w) w le_rfl with hfix | ⟨k₀, ks, hk₀, hks_bd, hks_av, horb⟩
  · -- Contradiction: `yn = pX` contradicts `B(pX, w1) = 0` and `B(pX, w2) < 0` with `n ≥ 1`!
    rw [hyn_eq] at hfix
    have hyn_pX : yn = pX := by
      ext i; have := congrFun hfix i; simp only [castVec] at this; exact_mod_cast this
    have hB : B_Z pX yn = B_Z pX pX + (n : ℤ) * B_Z pX w1 + ((n : ℤ) * (n : ℤ)) * B_Z pX w2 := by
      have hvec : yn = pX + (n : ℤ) • w1 + ((n : ℤ) * (n : ℤ)) • w2 := by ext i; simp [yn]
      have hB_add : ∀ a b c : Fin 9 → ℤ, B_Z a (b + c) = B_Z a b + B_Z a c := fun a b c => by
        simp [B_Z, Matrix.mulVec_add, dotProduct_add]
      have hB_smul : ∀ (c : ℤ) (a b : Fin 9 → ℤ), B_Z a (c • b) = c * B_Z a b := fun c a b => by
        simp only [B_Z, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [hvec, hB_add, hB_add, hB_smul, hB_smul]
    rw [hyn_pX, hw1_orth, mul_zero, add_zero] at hB
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    nlinarith
  · -- Contradiction: `yn = X^{k0} v_end` with `v_end ∈ D(A_q)`, so `B(X^{-k0} yn, a) < 0`, while `c2 n^2 + c1 n + c0 > 0`!
    obtain ⟨q, hq_fold⟩ := hdfa_accept ks hks_bd hks_av
    obtain ⟨v_end, hvQ, hv_in⟩ := hwalk ks q hks_bd hq_fold
    obtain ⟨a, ha_mem, hc2_pos, hN0_pos, hslope⟩ := hesc q k₀ hk₀
    have hquad_pos : 0 < B_Z ((X_mat ^ ((ordX - k₀) % ordX)).mulVec yn) a := by
      let Xinv := X_mat ^ ((ordX - k₀) % ordX)
      have hmul : Xinv.mulVec yn =
          Xinv.mulVec pX + (n : ℤ) • Xinv.mulVec w1 + ((n : ℤ) * (n : ℤ)) • Xinv.mulVec w2 := by
        have hvec : yn = pX + (n : ℤ) • w1 + ((n : ℤ) * (n : ℤ)) • w2 := by ext i; simp [yn]
        rw [hvec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hB_add : ∀ x y z : Fin 9 → ℤ, B_Z (x + y) z = B_Z x z + B_Z y z := fun x y z => by
        simp [B_Z, add_dotProduct]
      have hB_smul : ∀ (c : ℤ) (x z : Fin 9 → ℤ), B_Z (c • x) z = c * B_Z x z := fun c x z => by
        simp only [B_Z, smul_dotProduct, smul_eq_mul]
      rw [hmul, hB_add, hB_add, hB_smul, hB_smul]
      set c2 := B_Z (Xinv.mulVec w2) a
      set c1 := B_Z (Xinv.mulVec w1) a
      set c0 := B_Z (Xinv.mulVec pX) a
      have hnZ : (N₀ : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hdiff : c2 * (n : ℤ) * (n : ℤ) + c1 * (n : ℤ) + c0 -
          (c2 * (N₀ : ℤ) * (N₀ : ℤ) + c1 * (N₀ : ℤ) + c0) =
          ((n : ℤ) - (N₀ : ℤ)) * (c2 * ((n : ℤ) - (N₀ : ℤ)) + (2 * c2 * (N₀ : ℤ) + c1)) := by ring
      have hd_nn : 0 ≤ (n : ℤ) - (N₀ : ℤ) := by omega
      have hfac_nn : 0 ≤ c2 * ((n : ℤ) - (N₀ : ℤ)) + (2 * c2 * (N₀ : ℤ) + c1) := by
        have := mul_nonneg hc2_pos.le hd_nn; linarith
      have hprod_nn : 0 ≤ ((n : ℤ) - (N₀ : ℤ)) * (c2 * ((n : ℤ) - (N₀ : ℤ)) + (2 * c2 * (N₀ : ℤ) + c1)) :=
        mul_nonneg hd_nn hfac_nn
      linarith
    have hXinv_yn : (X_mat ^ ((ordX - k₀) % ordX)).mulVec yn = v_end := by
      have h1 : (X_g ^ ((ordX - k₀) % ordX) * (X_g ^ k₀ * evalGSeq J_g X_g ks * J_g)).val (castVec ℚ pX) =
          castVec ℚ v_end := by
        have hXmod : X_g ^ ((ordX - k₀) % ordX) = X_g ^ (ordX - k₀) := by
          conv_rhs => rw [← Nat.div_add_mod (ordX - k₀) ordX, pow_add, pow_mul, hX_ord, one_pow, one_mul]
        rw [← mul_assoc, ← mul_assoc, hXmod, ← pow_add, Nat.sub_add_cancel hk₀.le, hX_ord, one_mul]
        exact hvQ
      have h2 : (X_g ^ ((ordX - k₀) % ordX)).val (castVec ℚ yn) = castVec ℚ v_end := by
        rw [← hyn_eq, horb]
        exact h1
      rw [hXpow_mat] at h2
      ext i
      have hi := congrFun h2 i
      simp only [castVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hi ⊢
      exact_mod_cast hi
    rw [hXinv_yn] at hquad_pos
    have hneg := hv_in.2.2 a ha_mem
    rw [B_R_cast] at hneg
    have : (0 : ℝ) < (B_Z v_end a : ℝ) := by exact_mod_cast hquad_pos
    linarith

/-! ### 5. Fast `List`-based Kernel Bridges & Theorem 6.7 (`A1.1.1.3.12_B2.30` through `A1.1.1.3.12_B2.20`) -/

/-- Convert a `List ℤ` of length 9 into `Fin 9 → ℤ`. -/
def vec9L (v : List ℤ) : Fin 9 → ℤ := fun i => v.getD i.val 0

/-- Convert a `9 × 9` `List (List ℤ)` into `Matrix (Fin 9) (Fin 9) ℤ`. -/
def mat9LL (M : List (List ℤ)) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (M.getD i.val []).getD j.val 0

/-- Sparse 16-multiplication bilinear form `B(u, v) = uᵀ Q_UA7 v` on `List ℤ`. -/
def B_UA7_L (u v : List ℤ) : ℤ :=
  let u0 := u.getD 0 0; let u1 := u.getD 1 0; let u2 := u.getD 2 0
  let u3 := u.getD 3 0; let u4 := u.getD 4 0; let u5 := u.getD 5 0
  let u6 := u.getD 6 0; let u7 := u.getD 7 0; let u8 := u.getD 8 0
  let v0 := v.getD 0 0; let v1 := v.getD 1 0; let v2 := v.getD 2 0
  let v3 := v.getD 3 0; let v4 := v.getD 4 0; let v5 := v.getD 5 0
  let v6 := v.getD 6 0; let v7 := v.getD 7 0; let v8 := v.getD 8 0
  u0 * v1 + u1 * v0 +
  u2 * (2 * v2 - v3) + u3 * (-v2 + 2 * v3 - v4) + u4 * (-v3 + 2 * v4 - v5) +
  u5 * (-v4 + 2 * v5 - v6) + u6 * (-v5 + 2 * v6 - v7) + u7 * (-v6 + 2 * v7 - v8) +
  u8 * (-v7 + 2 * v8)

theorem B_UA7_L_eq (u v : List ℤ) : B_UA7_L u v = B_Z (vec9L u) (vec9L v) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := Q_UA7_map_mulVec_coord (R := ℤ) (vec9L v)
  have hmap : Q_UA7.map (Int.castRingHom ℤ) = Q_UA7 := by ext i j; simp
  rw [hmap] at c0 c1 c2 c3 c4 c5 c6 c7 c8
  have hf0 : (⟨0, by decide⟩ : Fin 9) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 9) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 9) = 2 := rfl
  have hf3 : (⟨3, by decide⟩ : Fin 9) = 3 := rfl
  have hf4 : (⟨4, by decide⟩ : Fin 9) = 4 := rfl
  have hf5 : (⟨5, by decide⟩ : Fin 9) = 5 := rfl
  have hf6 : (⟨6, by decide⟩ : Fin 9) = 6 := rfl
  have hf7 : (⟨7, by decide⟩ : Fin 9) = 7 := rfl
  have hf8 : (⟨8, by decide⟩ : Fin 9) = 8 := rfl
  simp only [B_UA7_L, B_Z, dotProduct, sum_fin9, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
    c0, c1, c2, c3, c4, c5, c6, c7, c8]
  change _ = u.getD 0 0 * v.getD 1 0 + (u.getD 1 0 * v.getD 0 0 +
    (u.getD 2 0 * (2 * v.getD 2 0 - v.getD 3 0) + (u.getD 3 0 * (-v.getD 2 0 + 2 * v.getD 3 0 - v.getD 4 0) +
    (u.getD 4 0 * (-v.getD 3 0 + 2 * v.getD 4 0 - v.getD 5 0) + (u.getD 5 0 * (-v.getD 4 0 + 2 * v.getD 5 0 - v.getD 6 0) +
    (u.getD 6 0 * (-v.getD 5 0 + 2 * v.getD 6 0 - v.getD 7 0) + (u.getD 7 0 * (-v.getD 6 0 + 2 * v.getD 7 0 - v.getD 8 0) +
    u.getD 8 0 * (-v.getD 7 0 + 2 * v.getD 8 0))))))))
  ring

def matVec9L (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  (List.range 9).map fun i =>
    let row := M.getD i []
    row.getD 0 0 * v.getD 0 0 + row.getD 1 0 * v.getD 1 0 + row.getD 2 0 * v.getD 2 0 +
    row.getD 3 0 * v.getD 3 0 + row.getD 4 0 * v.getD 4 0 + row.getD 5 0 * v.getD 5 0 +
    row.getD 6 0 * v.getD 6 0 + row.getD 7 0 * v.getD 7 0 + row.getD 8 0 * v.getD 8 0

def matMul9L (A B : List (List ℤ)) : List (List ℤ) :=
  (List.range 9).map fun i =>
    let row := A.getD i []
    (List.range 9).map fun j =>
      row.getD 0 0 * (B.getD 0 []).getD j 0 + row.getD 1 0 * (B.getD 1 []).getD j 0 +
      row.getD 2 0 * (B.getD 2 []).getD j 0 + row.getD 3 0 * (B.getD 3 []).getD j 0 +
      row.getD 4 0 * (B.getD 4 []).getD j 0 + row.getD 5 0 * (B.getD 5 []).getD j 0 +
      row.getD 6 0 * (B.getD 6 []).getD j 0 + row.getD 7 0 * (B.getD 7 []).getD j 0 +
      row.getD 8 0 * (B.getD 8 []).getD j 0

def matTrans9L (A : List (List ℤ)) : List (List ℤ) :=
  (List.range 9).map fun i => (List.range 9).map fun j => (A.getD j []).getD i 0

def eye9L : List (List ℤ) :=
  (List.range 9).map fun i => (List.range 9).map fun j => if i == j then 1 else 0

def Q_UA7_L : List (List ℤ) :=
  [[0,1,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0],[0,0,2,-1,0,0,0,0,0],[0,0,-1,2,-1,0,0,0,0],
   [0,0,0,-1,2,-1,0,0,0],[0,0,0,0,-1,2,-1,0,0],[0,0,0,0,0,-1,2,-1,0],[0,0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,0,-1,2]]

def matPow9L (M : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => eye9L
  | k + 1 => matMul9L M (matPow9L M k)

def matEq9L (A B : List (List ℤ)) : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j =>
    (A.getD i []).getD j 0 == (B.getD i []).getD j 0

def vecEq9L (u v : List ℤ) : Bool :=
  (List.range 9).all fun i => u.getD i 0 == v.getD i 0

theorem vec9L_matVec9L (M : List (List ℤ)) (v : List ℤ) :
    vec9L (matVec9L M v) = (mat9LL M).mulVec (vec9L v) := by
  ext i
  simp only [vec9L, matVec9L, mat9LL, Matrix.mulVec, dotProduct, Matrix.of_apply, sum_fin9,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD]; ring

private theorem mat9LL_matMul9L (A B : List (List ℤ)) :
    mat9LL (matMul9L A B) = mat9LL A * mat9LL B := by
  ext i j
  simp only [mat9LL, matMul9L, Matrix.mul_apply, Matrix.of_apply, sum_fin9,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  simp only [← List.getD_eq_getElem?_getD]; ring

private theorem mat9LL_matTrans9L (A : List (List ℤ)) :
    mat9LL (matTrans9L A) = (mat9LL A).transpose := by
  ext i j
  simp only [mat9LL, matTrans9L, Matrix.transpose_apply, Matrix.of_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]

private theorem mat9LL_eye9L : mat9LL eye9L = 1 := by
  ext i j
  simp only [mat9LL, eye9L, Matrix.of_apply, Matrix.one_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  by_cases h : i = j
  · subst h; simp
  · have hv : i.val ≠ j.val := Fin.val_ne_of_ne h; simp [h, hv]

private theorem mat9LL_Q_UA7_L : mat9LL Q_UA7_L = Q_UA7 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat9LL_matPow9L (M : List (List ℤ)) (k : ℕ) :
    mat9LL (matPow9L M k) = (mat9LL M) ^ k := by
  induction k with
  | zero => exact mat9LL_eye9L
  | succ k ih => rw [matPow9L, mat9LL_matMul9L, ih, pow_succ']

private theorem mat9LL_eq_of_matEq9L {A B : List (List ℤ)} (h : matEq9L A B = true) :
    mat9LL A = mat9LL B := by
  simp only [matEq9L, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i j; exact h i.val i.isLt j.val j.isLt

theorem vec9L_eq_of_vecEq9L {u v : List ℤ} (h : vecEq9L u v = true) :
    vec9L u = vec9L v := by
  simp only [vecEq9L, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i; exact h i.val i.isLt

private theorem list_range_sum_eq_fin9 {n : ℕ} (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]; rfl

private theorem listCoeff_eq_getD_9 : ∀ (L : List ℤ) (k : ℕ), listCoeff L k = L.getD k 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, k + 1 => listCoeff_eq_getD_9 as k

/-- Fast checker for a degree-9 `U ⊕ A_7` companion model (all 8 cases in Table 9, unconditional). -/
def checkUA7ModelL (mp mq : List ℕ) (delta_l negF_l q_l : List ℤ)
    (S_orb : List (List ℤ)) (d_orb : List ℤ)
    (ordX r_inv : ℕ) (X_l J_l B_col : List (List ℤ)) (pX_l : List ℤ) : Bool :=
  let gOrb := (List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) => q_l.getD (Int.natAbs ((i : ℤ) - (j : ℤ))) 0
  let xOrb := (List.range 9).map fun i => (List.range 9).map fun j =>
    if j + 1 < 9 then (if i == j + 1 then (1 : ℤ) else 0) else delta_l.getD i 0
  let uOrb := (List.range 9).map fun i => (List.range 9).map fun j =>
    (if i == j then (1 : ℤ) else 0) - (if i == 0 then q_l.getD j 0 else 0)
  let negJ := J_l.map fun r => r.map (· * (-1))
  let X_orig := matPow9L X_l r_inv
  let negQ := Q_UA7_L.map fun r => r.map (· * (-1))
  (delta_l.length ≤ 10) && (negF_l.length ≤ 10) &&
  listEq delta_l (mkDeltaList mq 9) &&
  listEq negF_l (mkNegFList mp 9) &&
  (delta_l.getD 0 0 == 1) && (delta_l.getD 9 0 == -1) &&
  decide (2 < |q_l.getD 1 0|) &&
  ((List.range 9).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j => delta_l.getD j 0 * q_l.getD (k - j) 0).sum
    lhs == delta_l.getD k 0 + negF_l.getD k 0) &&
  -- Upper-triangular Sylvester on `orbGramMat q_l`
  ((List.range 9).all fun i => (List.range 9).all fun j => if j < i then (S_orb.getD i []).getD j 0 == 0 else true) &&
  ((List.range 9).all fun i => (S_orb.getD i []).getD i 0 != 0) &&
  decide (0 < d_orb.getD 0 0) &&
  ((List.range 8).all fun j => decide (d_orb.getD (j + 1) 0 < 0)) &&
  (let syl := matMul9L (matMul9L (matTrans9L S_orb) gOrb) S_orb
   (List.range 9).all fun i => (List.range 9).all fun j =>
     (syl.getD i []).getD j 0 == if i == j then d_orb.getD i 0 else 0) &&
  -- Orthogonality & orders of `X_l, J_l` in `O(U ⊕ A_7)`
  matEq9L (matMul9L (matMul9L (matTrans9L X_l) Q_UA7_L) X_l) Q_UA7_L &&
  matEq9L (matMul9L (matMul9L (matTrans9L J_l) Q_UA7_L) J_l) Q_UA7_L &&
  matEq9L (matPow9L X_l ordX) eye9L &&
  matEq9L (matMul9L J_l J_l) eye9L &&
  -- Basepoint `pX`: `B(pX, pX) < 0`, `X pX = pX`, `B(pX, J pX) < 0`
  decide (B_UA7_L pX_l pX_l < 0) &&
  vecEq9L (matVec9L X_l pX_l) pX_l &&
  decide (B_UA7_L pX_l (matVec9L J_l pX_l) < 0) &&
  -- Unimodular companion orbit intertwining (`B_col = O_orig⁻¹`, `B_den = 1`)
  matEq9L (matMul9L (matMul9L (matTrans9L B_col) gOrb) B_col) negQ &&
  matEq9L (matMul9L xOrb B_col) (matMul9L B_col X_orig) &&
  matEq9L (matMul9L uOrb B_col) (matMul9L B_col negJ)

/-- Unconditional bridge: any kernel-verified `U ⊕ A_7` model certifies `T.Lorentzian ∧ ZariskiDense T`
and transfers `(Subgroup.closure {J_g, X_g}).index = 0` directly to `Thin T`! -/
theorem ua7_model_bridge
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < 9) (hdq : (mq.map Nat.totient).sum < 9)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (delta_l negF_l q_l : List ℤ) (S_orb : List (List ℤ)) (d_orb : List ℤ)
    (ordX r_inv : ℕ) (hord : 2 ≤ ordX)
    (X_l J_l B_col : List (List ℤ)) (pX_l : List ℤ)
    (hok : checkUA7ModelL mp mq delta_l negF_l q_l S_orb d_orb ordX r_inv X_l J_l B_col pX_l = true) :
    let T := mkCycTriple mp mq 9 hp hq hdisj hdp hdq
    let X_mat := mat9LL X_l
    let J_mat := mat9LL J_l
    ∃ (X_g J_g : IntOrthGroup G_UA7),
      (∀ x : Fin 9 → ℚ, X_g.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x) ∧
      (∀ x : Fin 9 → ℚ, J_g.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x) ∧
      X_mat.transpose * Q_UA7 * X_mat = Q_UA7 ∧
      J_mat.transpose * Q_UA7 * J_mat = Q_UA7 ∧
      X_g ^ ordX = 1 ∧ J_g ^ 2 = 1 ∧
      B_Z (vec9L pX_l) (vec9L pX_l) < 0 ∧
      X_mat.mulVec (vec9L pX_l) = vec9L pX_l ∧
      B_Z (vec9L pX_l) (J_mat.mulVec (vec9L pX_l)) < 0 ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      ((Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0 →
        HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
          (mkCycTriple_p_map mp mq 9 hp hq hdisj hdp hdq)
          (mkCycTriple_q_map mp mq 9 hp hq hdisj hdp hdq)) := by
  intro T X_mat J_mat
  have hodd : Odd (9 : ℕ) := by decide
  simp only [checkUA7ModelL, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hnl⟩, hΔ⟩, hN⟩, hd0⟩, hdn⟩, hδ⟩, hrec⟩,
      hup⟩, hdiag⟩, hd0_pos⟩, hd_neg⟩, hsyl⟩,
      hXorth_b⟩, hJorth_b⟩, hXord_b⟩, hJsq_b⟩,
      hpp_b⟩, hXpX_b⟩, hJpX_b⟩,
      hGeq_b⟩, hXeq_b⟩, hUeq_b⟩
  have hX_orth : X_mat.transpose * Q_UA7 * X_mat = Q_UA7 := by
    have := mat9LL_eq_of_matEq9L hXorth_b
    simpa only [mat9LL_matMul9L, mat9LL_matTrans9L, mat9LL_Q_UA7_L] using this
  have hJ_orth : J_mat.transpose * Q_UA7 * J_mat = Q_UA7 := by
    have := mat9LL_eq_of_matEq9L hJorth_b
    simpa only [mat9LL_matMul9L, mat9LL_matTrans9L, mat9LL_Q_UA7_L] using this
  have hX_pow : X_mat ^ ordX = 1 := by
    have := mat9LL_eq_of_matEq9L hXord_b
    simpa only [mat9LL_matPow9L, mat9LL_eye9L] using this
  have hJ_sq : J_mat * J_mat = 1 := by
    have := mat9LL_eq_of_matEq9L hJsq_b
    simpa only [mat9LL_matMul9L, mat9LL_eye9L] using this
  have hXinvL : X_mat ^ (ordX - 1) * X_mat = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hX_pow]
  have hXinvR : X_mat * X_mat ^ (ordX - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hX_pow]
  let X_g : IntOrthGroup G_UA7 := intOrthOfMat G_UA7 X_mat (X_mat ^ (ordX - 1)) hXinvL hXinvR
    (by simp only [G_UA7, Matrix.mul_neg, Matrix.neg_mul, hX_orth])
  let J_g : IntOrthGroup G_UA7 := intOrthOfMat G_UA7 J_mat J_mat hJ_sq hJ_sq
    (by simp only [G_UA7, Matrix.mul_neg, Matrix.neg_mul, hJ_orth])
  have hX_app : ∀ x : Fin 9 → ℚ, X_g.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x :=
    fun x => intOrthOfMat_apply G_UA7 X_mat _ hXinvL hXinvR _ x
  have hJ_app : ∀ x : Fin 9 → ℚ, J_g.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x :=
    fun x => intOrthOfMat_apply G_UA7 J_mat _ hJ_sq hJ_sq _ x
  have hXpow_g : ∀ k : ℕ, (X_g ^ k).val = fun x => ((X_mat ^ k).map (Int.castRingHom ℚ)).mulVec x := fun k => by
    induction k with
    | zero => ext x i; simp
    | succ k ih =>
      ext x i; rw [pow_succ']; change X_g.val ((X_g ^ k).val x) i = _
      rw [ih, hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
  have hXg_ord : X_g ^ ordX = 1 := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    have hx := congrFun (hXpow_g ordX) x
    rw [hx, hX_pow, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]; rfl
  have hJg_sq : J_g ^ 2 = 1 := by
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    rw [pow_two]; change J_g.val (J_g.val x) = x
    rw [hJ_app, hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, hJ_sq,
      Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  -- Lorentzian signature & Zariski density on `T`
  have hΔ_R : (polyOfList delta_l).map (Int.castRingHom ℝ) = T.delta := by
    rw [polyOfList_eq_of_listEq hΔ]; exact mkCycTriple_delta_eq_polyOfList mp mq 9 hp hq hdisj hdp hdq htq
  have hN_R : (polyOfList negF_l).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    rw [polyOfList_eq_of_listEq hN]; exact mkCycTriple_negF_eq_polyOfList mp mq 9 hp hq hdisj hdp hdq hodd htp
  let q_vec : Fin 9 → ℤ := vec9L q_l
  have hmgOrb : mat9LL ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) => q_l.getD (Int.natAbs ((i : ℤ) - (j : ℤ))) 0) =
      OrbitBridge.orbGramMat q_vec := by
    ext i j
    simp only [mat9LL, OrbitBridge.orbGramMat, q_vec, vec9L, Matrix.of_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  have hmxOrb : mat9LL ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) =>
      if j + 1 < 9 then (if i = j + 1 then (1 : ℤ) else 0) else delta_l.getD i 0) =
      OrbitBridge.orbXMat (vecOfList delta_l 10) := by
    ext i j
    simp only [mat9LL, OrbitBridge.orbXMat, vecOfList, Matrix.of_apply, listCoeff_eq_getD_9,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  have hmuOrb : mat9LL ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) =>
      (if i = j then (1 : ℤ) else 0) - (if i = 0 then q_l.getD j 0 else 0)) =
      OrbitBridge.orbUMat q_vec := by
    ext i j
    simp only [mat9LL, OrbitBridge.orbUMat, q_vec, vec9L, Matrix.of_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    have h1 : (i.val = j.val) ↔ (i = j) := ⟨Fin.ext, congrArg Fin.val⟩
    simp only [h1]
  have hnegQ : mat9LL (Q_UA7_L.map fun r => r.map (· * (-1))) = G_UA7 := by
    ext i j
    have hq := congrFun (congrFun mat9LL_Q_UA7_L i) j
    simp only [mat9LL, Matrix.of_apply, G_UA7, Matrix.neg_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map] at hq ⊢
    rw [← hq]
    rcases h1 : Q_UA7_L[i.val]? with _ | row
    · simp
    · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      rcases h2 : row[j.val]? with _ | v
      · simp
      · simp
  have hnegJ : mat9LL (J_l.map fun r => r.map (· * (-1))) = -J_mat := by
    ext i j; simp only [mat9LL, J_mat, Matrix.of_apply, Matrix.neg_apply, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    rcases h1 : J_l[i.val]? with _ | row
    · simp
    · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      rcases h2 : row[j.val]? with _ | v
      · simp
      · simp
  have hrec' : ∀ k : Fin 9, (∑ j : Fin (k.val + 1), listCoeff delta_l j.val * q_vec ⟨k.val - j.val, by omega⟩) =
      listCoeff delta_l k.val + listCoeff negF_l k.val := fun k => by
    have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin9] at hk
    simpa only [listCoeff_eq_getD_9, q_vec, vec9L] using hk
  have hsig_T : T.HasLorentzSignature 1 :=
    hasLorentzSignature_of_upperTriangular T hodd rfl delta_l negF_l hdl hnl hΔ_R hN_R q_vec
      (by rw [listCoeff_eq_getD_9]; exact hd0) hrec' (mat9LL S_orb)
      (fun i j hji => by have := hup i.val i.isLt j.val j.isLt; simp only [show j.val < i.val from hji, ↓reduceIte, beq_iff_eq] at this; exact this)
      (fun i => hdiag i.val i.isLt) (vec9L d_orb) hd0_pos (fun j => hd_neg j.val j.isLt)
      (fun i j => by
        have h := hsyl i.val i.isLt j.val j.isLt
        have hm := mat9LL_matMul9L (matMul9L (matTrans9L S_orb) ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) => q_l.getD (Int.natAbs ((i : ℤ) - (j : ℤ))) 0)) S_orb
        conv_rhs at hm => rw [mat9LL_matMul9L, mat9LL_matTrans9L, hmgOrb]
        have hij := congrFun (congrFun hm i) j
        rw [intMatMul_eq_mul, intMatMul_eq_mul, ← hij]
        by_cases he : i = j
        · subst he; simpa [mat9LL, vec9L] using h
        · have hv : i.val ≠ j.val := Fin.val_ne_of_ne he; simpa [mat9LL, he, hv] using h)
  have hLor : T.Lorentzian := ⟨mkCycTriple_admissible mp mq 9 hp hq hdisj hdp hdq, hodd, hsig_T, show 3 ≤ 9 by omega⟩
  have hq_val := orbit_moments_eq T hodd rfl (vecOfList delta_l 10) (vecOfList negF_l 10) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ_R)
    (by rw [polyOfVec_vecOfList hnl]; exact hN_R)
    (by dsimp only [vecOfList]; rw [listCoeff_eq_getD_9]; exact hd0) hrec'
  have hδ_T : 2 < |T.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e T hodd]
    have h1 := hq_val 1 (show 1 < T.d from by change 1 < 9; omega); rw [pow_one] at h1; rw [h1]; exact_mod_cast hδ
  have hZar := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two T hodd hδ_T
  refine ⟨X_g, J_g, hX_app, hJ_app, hX_orth, hJ_orth, hXg_ord, hJg_sq,
    by rw [← B_UA7_L_eq]; exact hpp_b,
    by rw [← vec9L_matVec9L]; exact vec9L_eq_of_vecEq9L hXpX_b,
    by rw [← vec9L_matVec9L, ← B_UA7_L_eq]; exact hJpX_b,
    hLor, hZar, fun hidx => ?_⟩
  -- Transfer index-zero from `⟨J_g, X_g⟩` to `⟨J_g, X_g ^ r_inv⟩` (`X_g ^ r_inv ∈ ⟨J_g, X_g⟩`!)
  have hle : Subgroup.closure ({J_g, X_g ^ r_inv} : Set (IntOrthGroup G_UA7)) ≤
      Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (Or.inl rfl)
    · exact Subgroup.pow_mem (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)))
        (Subgroup.subset_closure (Or.inr rfl)) r_inv
  have hidx_orig : (Subgroup.closure ({J_g, X_g ^ r_inv} : Set (IntOrthGroup G_UA7))).index = 0 := by
    have hmul := Subgroup.relIndex_mul_index hle; rw [hidx, mul_zero] at hmul; exact hmul.symm
  have hGeq : (mat9LL B_col).transpose * OrbitBridge.orbGramMat q_vec * mat9LL B_col = G_UA7 := by
    have := mat9LL_eq_of_matEq9L hGeq_b
    simpa only [mat9LL_matMul9L, mat9LL_matTrans9L, hmgOrb, hnegQ] using this
  have hXeq : OrbitBridge.orbXMat (vecOfList delta_l 10) * mat9LL B_col = mat9LL B_col * X_mat ^ r_inv := by
    have := mat9LL_eq_of_matEq9L hXeq_b
    simpa only [mat9LL_matMul9L, mat9LL_matPow9L, hmxOrb] using this
  have hUeq : OrbitBridge.orbUMat q_vec * mat9LL B_col = mat9LL B_col * (-J_mat) := by
    have := mat9LL_eq_of_matEq9L hUeq_b
    simpa only [mat9LL_matMul9L, hmuOrb, hnegJ] using this
  exact thin_of_intOrth_JX_index_eq_zero (show 1 ≤ 9 by omega) T hodd rfl (cycProdZ mp) (cycProdZ mq)
    (mkCycTriple_p_map mp mq 9 hp hq hdisj hdp hdq)
    (mkCycTriple_q_map mp mq 9 hp hq hdisj hdp hdq)
    hZar G_UA7 G_UA7_nondegenerate (X_mat ^ r_inv) J_mat (X_g ^ r_inv) J_g
    (fun x => by rw [hXpow_g r_inv]) hJ_app hidx_orig
    1 1 1 one_pos one_pos one_pos (mat9LL B_col)
    (vecOfList delta_l 10) (vecOfList negF_l 10) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ_R)
    (by rw [polyOfVec_vecOfList hnl]; exact hN_R)
    (by dsimp only [vecOfList]; rw [listCoeff_eq_getD_9]; exact hd0)
    (by dsimp only [vecOfList]; rw [listCoeff_eq_getD_9]; exact hdn) hrec'
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul, hGeq])
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul, hXeq])
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp [hUeq])

/-- Fast `List`-based Farkas implication checker matching `verifier.py::check_implication`. -/
def checkImpL (A : List (List ℤ)) (b pX : List ℤ) (cert : ℤ × List (ℕ × ℤ)) : Bool :=
  let D := cert.1
  let terms := cert.2
  decide (0 < D) &&
  (terms.all fun t => decide (t.1 < A.length) && decide (0 < t.2)) &&
  (let c := (List.range 9).map fun i =>
     D * b.getD i 0 - (terms.map fun t => t.2 * (A.getD t.1 []).getD i 0).sum
   if c.all (· == 0) then !terms.isEmpty
   else decide (B_UA7_L c c ≤ 0) && decide (B_UA7_L c pX < 0))

/-- Fast `List`-based disjointness checker matching `verifier.py` polyhedral ping-pong. -/
def checkDisjL (A : List (List ℤ)) (Xk pX : List (List ℤ)) (pX_v : List ℤ)
    (D1 D2 : ℤ) (lams mus : List (ℕ × ℤ)) : Bool :=
  let _ := pX
  decide (0 < D1) && decide (0 < D2) &&
  (!lams.isEmpty || !mus.isEmpty) &&
  (lams.all fun t => decide (t.1 < A.length) && decide (0 < t.2)) &&
  (mus.all fun t => decide (t.1 < A.length) && decide (0 < t.2)) &&
  (let c := (List.range 9).map fun i =>
     -(D2 * (lams.map fun t => t.2 * (A.getD t.1 []).getD i 0).sum +
       D1 * (mus.map fun t => t.2 * (matVec9L Xk (A.getD t.1 [])).getD i 0).sum)
   if c.all (· == 0) then true
   else decide (B_UA7_L c c ≤ 0) && decide (B_UA7_L c pX_v < 0))

/-- Fast `List`-based complete ping-pong checker (basepoint + disjointness + pullbacks). -/
def checkPingPongCertL (ordX : ℕ) (X_l J_l : List (List ℤ)) (pX_l : List ℤ)
    (A : List (List ℤ))
    (disj_certs : List (ℕ × ℤ × ℤ × List (ℕ × ℤ) × List (ℕ × ℤ)))
    (pb_certs : List (ℕ × List (ℤ × List (ℕ × ℤ)))) : Bool :=
  let v0 := matVec9L J_l pX_l
  let Xpows := (List.range ordX).map fun k => matPow9L X_l k
  (!A.isEmpty) &&
  (A.all fun a => decide (B_UA7_L v0 a < 0)) &&
  (A.any fun a => decide (0 < B_UA7_L pX_l a)) &&
  (disj_certs.length == ordX / 2) &&
  ((List.range (ordX / 2)).all fun idx =>
    let k := idx + 1
    let dc := disj_certs.getD idx (0, 0, 0, [], [])
    (dc.1 == k) &&
    checkDisjL A (Xpows.getD k eye9L) X_l pX_l dc.2.1 dc.2.2.1 dc.2.2.2.1 dc.2.2.2.2) &&
  (pb_certs.length == ordX - 1) &&
  ((List.range (ordX - 1)).all fun idx =>
    let k := idx + 1
    let pb := pb_certs.getD idx (0, [])
    let Mpb := matMul9L (Xpows.getD (ordX - k) eye9L) J_l
    (pb.1 == k) && (pb.2.length == A.length) &&
    ((List.range A.length).all fun j =>
      checkImpL A (matVec9L Mpb (A.getD j [])) pX_l (pb.2.getD j (0, []))))

/-- Abstract conjugation of `IsFreePair` along any group isomorphism `e : G₁ ≃* G₂`. -/
private theorem isFreePair_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {u b : G₁} {u1 b1 : G₂} (hu : e u = u1) (hb : e b = b1)
    (hfree : HGM.PingPong.IsFreePair u b) :
    HGM.PingPong.IsFreePair u1 b1 := by
  let mapU : Subgroup.zpowers u1 ≃* Subgroup.zpowers u :=
    (e.symm.subgroupMap (Subgroup.zpowers u1)).trans (MulEquiv.subgroupCongr (by
      apply le_antisymm
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        change e.symm u1 ∈ Subgroup.zpowers u
        rw [← hu, MulEquiv.symm_apply_apply]; exact Subgroup.mem_zpowers u
      · rw [Subgroup.zpowers_le]
        exact ⟨u1, Subgroup.mem_zpowers u1, by change e.symm u1 = u; rw [← hu, MulEquiv.symm_apply_apply]⟩))
  let mapB : Subgroup.zpowers b1 ≃* Subgroup.zpowers b :=
    (e.symm.subgroupMap (Subgroup.zpowers b1)).trans (MulEquiv.subgroupCongr (by
      apply le_antisymm
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        change e.symm b1 ∈ Subgroup.zpowers b
        rw [← hb, MulEquiv.symm_apply_apply]; exact Subgroup.mem_zpowers b
      · rw [Subgroup.zpowers_le]
        exact ⟨b1, Subgroup.mem_zpowers b1, by change e.symm b1 = b; rw [← hb, MulEquiv.symm_apply_apply]⟩))
  let φ := HGM.PingPong.factorsFreeProductEquiv mapU mapB
  have hcomm : e.toMonoidHom.comp ((HGM.PingPong.cyclicLift u b).comp φ.toMonoidHom) =
      HGM.PingPong.cyclicLift u1 b1 := by
    apply Monoid.CoprodI.ext_hom
    intro i
    cases i
    · apply MonoidHom.ext; intro x
      change e (HGM.PingPong.cyclicLift u b (φ (Monoid.CoprodI.of (i := false) x))) =
        HGM.PingPong.cyclicLift u1 b1 (Monoid.CoprodI.of (i := false) x)
      have hφ : φ (Monoid.CoprodI.of (i := false) x) = Monoid.CoprodI.of (i := false) (mapU x) := by
        simp only [φ, HGM.PingPong.factorsFreeProductEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          Monoid.CoprodI.lift_of]; rfl
      rw [hφ, HGM.PingPong.cyclicLift, Monoid.CoprodI.lift_of, HGM.PingPong.cyclicLift,
        Monoid.CoprodI.lift_of]
      exact e.apply_symm_apply x.val
    · apply MonoidHom.ext; intro x
      change e (HGM.PingPong.cyclicLift u b (φ (Monoid.CoprodI.of (i := true) x))) =
        HGM.PingPong.cyclicLift u1 b1 (Monoid.CoprodI.of (i := true) x)
      have hφ : φ (Monoid.CoprodI.of (i := true) x) = Monoid.CoprodI.of (i := true) (mapB x) := by
        simp only [φ, HGM.PingPong.factorsFreeProductEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          Monoid.CoprodI.lift_of]; rfl
      rw [hφ, HGM.PingPong.cyclicLift, Monoid.CoprodI.lift_of, HGM.PingPong.cyclicLift,
        Monoid.CoprodI.lift_of]
      exact e.apply_symm_apply x.val
  rw [HGM.PingPong.IsFreePair, ← hcomm]
  exact e.injective.comp (hfree.comp φ.injective)

/-- A coprime power of a finite-order element generates the same cyclic subgroup. -/
private theorem zpowers_pow_coprime {G : Type*} [Group G] {x : G} {m r : ℕ}
    (hm : 0 < m) (hord : orderOf x = m) (hcop : Nat.Coprime r m) :
    Subgroup.zpowers (x ^ r) = Subgroup.zpowers x := by
  apply le_antisymm
  · rw [Subgroup.zpowers_le]; exact Subgroup.npow_mem_zpowers x r
  · rw [Subgroup.zpowers_le]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
    · have hx1 : x = 1 := orderOf_eq_one_iff.mp hord
      rw [hx1]; exact Subgroup.one_mem _
    · haveI : NeZero m := ⟨hm.ne'⟩
      let a : ℕ := ((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod m)ˣ).val.val
      have hmod : (r * a) % m = 1 := by
        have hz : ((r : ZMod m) * (a : ZMod m)) = 1 := by
          dsimp only [a]
          rw [ZMod.natCast_zmod_val]
          exact Units.mul_inv (ZMod.unitOfCoprime r hcop)
        have hcast : ((r * a : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hz
        have hEq := (ZMod.natCast_eq_natCast_iff' (r * a) 1 m).mp hcast
        rwa [Nat.mod_eq_of_lt hm2] at hEq
      have hpow : (x ^ r) ^ a = x := by
        rw [← pow_mul, ← pow_mod_orderOf, hord, hmod, pow_one]
      exact ⟨(a : ℤ), by simpa only [zpow_natCast] using hpow⟩

/-- Changing the second generator to a coprime power preserves `IsFreePair`. -/
private theorem isFreePair_pow_coprime {G : Type*} [Group G] {u x : G} {m r : ℕ}
    (hm : 0 < m) (hord : orderOf x = m) (hcop : Nat.Coprime r m)
    (hfree : HGM.PingPong.IsFreePair u x) :
    HGM.PingPong.IsFreePair u (x ^ r) := by
  have hzpow : Subgroup.zpowers (x ^ r) = Subgroup.zpowers x :=
    zpowers_pow_coprime hm hord hcop
  let φ := HGM.PingPong.factorsFreeProductEquiv (MulEquiv.refl (Subgroup.zpowers u))
    (MulEquiv.subgroupCongr hzpow)
  have hcomm : (HGM.PingPong.cyclicLift u x).comp φ.toMonoidHom = HGM.PingPong.cyclicLift u (x ^ r) := by
    apply Monoid.CoprodI.ext_hom
    intro i
    cases i
    · apply MonoidHom.ext; intro y
      change HGM.PingPong.cyclicLift u x (φ (Monoid.CoprodI.of (i := false) y)) =
        HGM.PingPong.cyclicLift u (x ^ r) (Monoid.CoprodI.of (i := false) y)
      have hφ : φ (Monoid.CoprodI.of (i := false) y) =
          Monoid.CoprodI.of (M := HGM.PingPong.Factors (Subgroup.zpowers u) (Subgroup.zpowers x))
            (i := false) y := by
        simp only [φ, HGM.PingPong.factorsFreeProductEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          Monoid.CoprodI.lift_of]; rfl
      rw [hφ, HGM.PingPong.cyclicLift, Monoid.CoprodI.lift_of, HGM.PingPong.cyclicLift,
        Monoid.CoprodI.lift_of]; rfl
    · apply MonoidHom.ext; intro y
      change HGM.PingPong.cyclicLift u x (φ (Monoid.CoprodI.of (i := true) y)) =
        HGM.PingPong.cyclicLift u (x ^ r) (Monoid.CoprodI.of (i := true) y)
      have hφ : φ (Monoid.CoprodI.of (i := true) y) =
          Monoid.CoprodI.of (M := HGM.PingPong.Factors (Subgroup.zpowers u) (Subgroup.zpowers x))
            (i := true) (MulEquiv.subgroupCongr hzpow y) := by
        simp only [φ, HGM.PingPong.factorsFreeProductEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          Monoid.CoprodI.lift_of]; rfl
      rw [hφ, HGM.PingPong.cyclicLift, Monoid.CoprodI.lift_of, HGM.PingPong.cyclicLift,
        Monoid.CoprodI.lift_of]; rfl
  rw [HGM.PingPong.IsFreePair, ← hcomm]
  exact hfree.comp φ.injective

/-- Real linear equivalence `ℝ⁹ ≃ₗ[ℝ] T.ModelSpace` conjugating `(X_mat ^ r_inv, -J_mat)` to
`(T.system.X, T.system.U)`, extracted directly from `checkUA7ModelL`. -/
private theorem ua7_real_equiv_of_check
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < 9) (hdq : (mq.map Nat.totient).sum < 9)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (delta_l negF_l q_l : List ℤ) (S_orb : List (List ℤ)) (d_orb : List ℤ)
    (ordX r_inv : ℕ)
    (X_l J_l B_col : List (List ℤ)) (pX_l : List ℤ)
    (hok : checkUA7ModelL mp mq delta_l negF_l q_l S_orb d_orb ordX r_inv X_l J_l B_col pX_l = true) :
    let T := mkCycTriple mp mq 9 hp hq hdisj hdp hdq
    let X_mat := mat9LL X_l
    let J_mat := mat9LL J_l
    ∃ eB : (Fin 9 → ℝ) ≃ₗ[ℝ] T.ModelSpace,
      (∀ v : Fin 9 → ℝ, eB (((X_mat ^ r_inv).map (Int.castRingHom ℝ)).mulVec v) = T.system.X (eB v)) ∧
      (∀ v : Fin 9 → ℝ, eB (((-J_mat).map (Int.castRingHom ℝ)).mulVec v) = T.system.U (eB v)) := by
  intro T X_mat J_mat
  have hodd : Odd (9 : ℕ) := by decide
  simp only [checkUA7ModelL, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hnl⟩, hΔ⟩, hN⟩, hd0⟩, hdn⟩, _⟩, hrec⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩,
      hGeq_b⟩, hXeq_b⟩, hUeq_b⟩
  have hΔ_R : (polyOfList delta_l).map (Int.castRingHom ℝ) = T.delta := by
    rw [polyOfList_eq_of_listEq hΔ]; exact mkCycTriple_delta_eq_polyOfList mp mq 9 hp hq hdisj hdp hdq htq
  have hN_R : (polyOfList negF_l).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    rw [polyOfList_eq_of_listEq hN]; exact mkCycTriple_negF_eq_polyOfList mp mq 9 hp hq hdisj hdp hdq hodd htp
  let q_vec : Fin 9 → ℤ := vec9L q_l
  have hrec' : ∀ k : Fin 9, (∑ j : Fin (k.val + 1), listCoeff delta_l j.val * q_vec ⟨k.val - j.val, by omega⟩) =
      listCoeff delta_l k.val + listCoeff negF_l k.val := fun k => by
    have hk := hrec k.val k.isLt; rw [list_range_sum_eq_fin9] at hk
    simpa only [listCoeff_eq_getD_9, q_vec, vec9L] using hk
  have hq_val := orbit_moments_eq T hodd rfl (vecOfList delta_l 10) (vecOfList negF_l 10) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ_R)
    (by rw [polyOfVec_vecOfList hnl]; exact hN_R)
    (by dsimp only [vecOfList]; rw [listCoeff_eq_getD_9]; exact hd0) hrec'
  have hmgOrb : mat9LL ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) => q_l.getD (Int.natAbs ((i : ℤ) - (j : ℤ))) 0) =
      OrbitBridge.orbGramMat q_vec := by
    ext i j
    simp only [mat9LL, OrbitBridge.orbGramMat, q_vec, vec9L, Matrix.of_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  have hmxOrb : mat9LL ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) =>
      if j + 1 < 9 then (if i = j + 1 then (1 : ℤ) else 0) else delta_l.getD i 0) =
      OrbitBridge.orbXMat (vecOfList delta_l 10) := by
    ext i j
    simp only [mat9LL, OrbitBridge.orbXMat, vecOfList, Matrix.of_apply, listCoeff_eq_getD_9,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  have hmuOrb : mat9LL ((List.range 9).map fun (i : ℕ) => (List.range 9).map fun (j : ℕ) =>
      (if i = j then (1 : ℤ) else 0) - (if i = 0 then q_l.getD j 0 else 0)) =
      OrbitBridge.orbUMat q_vec := by
    ext i j
    simp only [mat9LL, OrbitBridge.orbUMat, q_vec, vec9L, Matrix.of_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    have h1 : (i.val = j.val) ↔ (i = j) := ⟨Fin.ext, congrArg Fin.val⟩
    simp only [h1]
  have hnegQ : mat9LL (Q_UA7_L.map fun r => r.map (· * (-1))) = G_UA7 := by
    ext i j
    have hq := congrFun (congrFun mat9LL_Q_UA7_L i) j
    simp only [mat9LL, Matrix.of_apply, G_UA7, Matrix.neg_apply,
      List.getD_eq_getElem?_getD, List.getElem?_map] at hq ⊢
    rw [← hq]
    rcases h1 : Q_UA7_L[i.val]? with _ | row
    · simp
    · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      rcases h2 : row[j.val]? with _ | v <;> simp
  have hnegJ : mat9LL (J_l.map fun r => r.map (· * (-1))) = -J_mat := by
    ext i j; simp only [mat9LL, J_mat, Matrix.of_apply, Matrix.neg_apply, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    rcases h1 : J_l[i.val]? with _ | row
    · simp
    · simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      rcases h2 : row[j.val]? with _ | v <;> simp
  have hGeq : (mat9LL B_col).transpose * OrbitBridge.orbGramMat q_vec * mat9LL B_col = G_UA7 := by
    have := mat9LL_eq_of_matEq9L hGeq_b
    simpa only [mat9LL_matMul9L, mat9LL_matTrans9L, hmgOrb, hnegQ] using this
  have hXeq : OrbitBridge.orbXMat (vecOfList delta_l 10) * mat9LL B_col = mat9LL B_col * X_mat ^ r_inv := by
    have := mat9LL_eq_of_matEq9L hXeq_b
    simpa only [mat9LL_matMul9L, mat9LL_matPow9L, hmxOrb] using this
  have hUeq : OrbitBridge.orbUMat q_vec * mat9LL B_col = mat9LL B_col * (-J_mat) := by
    have := mat9LL_eq_of_matEq9L hUeq_b
    simpa only [mat9LL_matMul9L, hmuOrb, hnegJ] using this
  let eOrb : Module.Basis (Fin 9) ℝ T.ModelSpace :=
    (HGM.Lorentzian.orbitBasis T).reindex (finCongr rfl)
  have heOrb : ∀ i : Fin 9, eOrb i = (T.system.X ^ i.val) T.e := fun i => by
    simp [eOrb, HGM.Lorentzian.orbitBasis]
  have hX_orb : ∀ j : Fin 9, T.system.X (eOrb j) =
      ∑ i : Fin 9, ((OrbitBridge.orbXMat (vecOfList delta_l 10) i j : ℤ) : ℝ) • eOrb i := by
    intro j
    by_cases hj : j.val + 1 < 9
    · simp only [OrbitBridge.orbXMat, Matrix.of_apply, if_pos hj, Int.cast_ite, Int.cast_one,
        Int.cast_zero, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin 9)]
      · simp [heOrb, pow_succ', LinearEquiv.mul_apply]
      · intro i _ hne; have : i.val ≠ j.val + 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hj8 : j.val = 8 := by omega
      have hX9 : T.system.X (eOrb j) = (T.system.X ^ 9) T.e := by
        rw [heOrb, ← LinearEquiv.mul_apply, ← pow_succ', hj8]
      rw [hX9]
      have hann := congrArg (fun f : T.ModelSpace →ₗ[ℝ] T.ModelSpace => f T.e)
        (HGM.Lorentzian.aeval_X_delta_eq_zero T)
      dsimp only at hann
      rw [← hΔ_R, ← polyOfVec_vecOfList hdl] at hann
      dsimp only [OrbitBridge.polyOfVec] at hann
      rw [Polynomial.map_sum, map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at hann
      have hterm : ∀ i : Fin 10,
          (Polynomial.aeval T.system.X.toLinearMap
            ((C (vecOfList delta_l 10 i) * X ^ i.val).map (Int.castRingHom ℝ))) T.e =
          (vecOfList delta_l 10 i : ℝ) • ((T.system.X ^ i.val) T.e) := fun i => by
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          Int.coe_castRingHom]
        congr 1
        induction i.val with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
      simp_rw [hterm] at hann
      rw [Fin.sum_univ_castSucc] at hann
      have hlast : vecOfList delta_l 10 (Fin.last 9) = -1 := by
        dsimp only [vecOfList]; rw [listCoeff_eq_getD_9]; exact hdn
      simp only [Fin.val_last, hlast, Int.cast_neg, Int.cast_one, neg_one_smul] at hann
      have hsol : (T.system.X ^ 9) T.e =
          ∑ i : Fin 9, (vecOfList delta_l 10 ⟨i.val, by omega⟩ : ℝ) • eOrb i := by
        have h1 : (∑ i : Fin 9, (vecOfList delta_l 10 ⟨i.val, by omega⟩ : ℝ) • ((T.system.X ^ i.val) T.e)) +
            -((T.system.X ^ 9) T.e) = 0 := hann
        have h2 := (add_neg_eq_zero.mp h1).symm
        simpa only [heOrb] using h2
      rw [hsol]
      apply Finset.sum_congr rfl; intro i _; simp [OrbitBridge.orbXMat, if_neg hj]
  have hU_orb : ∀ j : Fin 9, T.system.U (eOrb j) =
      ∑ i : Fin 9, ((OrbitBridge.orbUMat q_vec i j : ℤ) : ℝ) • eOrb i := by
    intro j
    have hUapp : T.system.U (eOrb j) = eOrb j - (q_vec j : ℝ) • eOrb ⟨0, by decide⟩ := by
      have h1 := T.system.U_apply (eOrb j)
      have hφ : T.system.φ (eOrb j) = -T.system.μ (eOrb j) := rfl
      have hmu : T.system.μ (eOrb j) = T.orthogonalForm T.e (eOrb j) := (T.orthogonalForm_e_left (eOrb j)).symm
      rw [h1, hφ, hmu, T.system_e, neg_smul, ← sub_eq_add_neg, heOrb, hq_val j.val j.isLt]
      simp [heOrb]
    rw [hUapp]
    simp only [OrbitBridge.orbUMat, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 9)]
    · simp
    · intro i _ hne; have : i.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let BR : Matrix (Fin 9) (Fin 9) ℝ := (mat9LL B_col).map (Int.castRingHom ℝ)
  let L_B : (Fin 9 → ℝ) →ₗ[ℝ] T.ModelSpace := eOrb.equivFun.symm.toLinearMap.comp (Matrix.mulVecLin BR)
  have hLB_inj : Function.Injective L_B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hBv : BR.mulVec v = 0 := eOrb.equivFun.symm.injective (by simpa [L_B] using hv)
    have hGR : BR.transpose * ((OrbitBridge.orbGramMat q_vec).map (Int.castRingHom ℝ)) * BR =
        -(Q_UA7.map (Int.castRingHom ℝ)) := by
      dsimp only [BR]
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hGeq, G_UA7]
      ext a b; simp
    have hQv : (Q_UA7.map (Int.castRingHom ℝ)).mulVec v = 0 := by
      have h1 : (-(Q_UA7.map (Int.castRingHom ℝ))).mulVec v = 0 := by
        rw [← hGR, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBv,
          Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [Matrix.neg_mulVec, neg_eq_zero] at h1; exact h1
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := Q_UA7_map_mulVec_coord v
    have hev : ∀ j : Fin 9, (Q_UA7.map (Int.castRingHom ℝ)).mulVec v j = 0 := fun j => congrFun hQv j
    have h0 := hev 0; rw [c0] at h0
    have h1 := hev 1; rw [c1] at h1
    have h2 := hev 2; rw [c2] at h2
    have h3 := hev 3; rw [c3] at h3
    have h4 := hev 4; rw [c4] at h4
    have h5 := hev 5; rw [c5] at h5
    have h6 := hev 6; rw [c6] at h6
    have h7 := hev 7; rw [c7] at h7
    have h8 := hev 8; rw [c8] at h8
    ext i; fin_cases i <;> simp <;> linarith
  have hfin : Module.finrank ℝ (Fin 9 → ℝ) = Module.finrank ℝ T.ModelSpace := by
    rw [Module.finrank_fin_fun, T.model_finrank]; rfl
  let eB : (Fin 9 → ℝ) ≃ₗ[ℝ] T.ModelSpace :=
    LinearEquiv.ofBijective L_B ⟨hLB_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hLB_inj⟩
  have hconj : ∀ (op : T.ModelSpace →ₗ[ℝ] T.ModelSpace) (M_orb M_lat : Matrix (Fin 9) (Fin 9) ℤ),
      (∀ j : Fin 9, op (eOrb j) = ∑ i : Fin 9, ((M_orb i j : ℤ) : ℝ) • eOrb i) →
      M_orb * mat9LL B_col = mat9LL B_col * M_lat →
      ∀ v : Fin 9 → ℝ, eB ((M_lat.map (Int.castRingHom ℝ)).mulVec v) = op (eB v) := by
    intro op M_orb M_lat hop hmat v
    have heB_apply : ∀ w : Fin 9 → ℝ, eB w = ∑ i : Fin 9, (BR.mulVec w i) • eOrb i := fun w => by
      change eOrb.equivFun.symm (BR.mulVec w) = _
      rw [Module.Basis.equivFun_symm_apply]
    rw [heB_apply, heB_apply, map_sum]
    simp_rw [map_smul, hop, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_smul]
    congr 1
    have hR : M_orb.map (Int.castRingHom ℝ) * BR = BR * M_lat.map (Int.castRingHom ℝ) := by
      dsimp only [BR]; rw [← Matrix.map_mul, ← Matrix.map_mul, hmat]
    have hv := congrFun (congrArg (fun M : Matrix (Fin 9) (Fin 9) ℝ => M.mulVec v) hR.symm) i
    dsimp only at hv
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hv ⊢
    exact hv.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  exact ⟨eB, hconj T.system.X.toLinearMap _ _ hX_orb hXeq, hconj T.system.U.toLinearMap _ _ hU_orb hUeq⟩

/-- **Projective Free-Product Presentation (`Theorem 6.7`)**: upgrades any polyhedral ping-pong
certificate on `(X_mat, J_mat)` to the literal projective free-product presentation
`IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B)` and
`PΓ(T) ≅ ℤ/2ℤ * ℤ/ordX ℤ`. -/
theorem pingpong_projective_free_product {ordX r_inv : ℕ} (hord : 3 ≤ ordX)
    (hcop : Nat.Coprime r_inv ordX)
    (T : HGM.Triple)
    (X_mat J_mat : Matrix (Fin 9) (Fin 9) ℤ)
    (hX_orth : X_mat.transpose * Q_UA7 * X_mat = Q_UA7)
    (hX_pow : X_mat ^ ordX = 1) (hJ_sq : J_mat * J_mat = 1)
    (eB : (Fin 9 → ℝ) ≃ₗ[ℝ] T.ModelSpace)
    (heX : ∀ v : Fin 9 → ℝ, eB (((X_mat ^ r_inv).map (Int.castRingHom ℝ)).mulVec v) = T.system.X (eB v))
    (heU : ∀ v : Fin 9 → ℝ, eB (((-J_mat).map (Int.castRingHom ℝ)).mulVec v) = T.system.U (eB v))
    (pX : Fin 9 → ℤ) (hXpX : X_mat.mulVec pX = pX)
    (A : List (Fin 9 → ℤ))
    (hv0_in : castR (J_mat.mulVec pX) ∈ D_cone pX A)
    (hdisj : ∀ k : ℕ, 1 ≤ k → k ≤ ordX / 2 →
      ∀ x ∈ D_cone pX A, ∀ y ∈ D_cone pX A,
        x ≠ (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec y))
    (hpb : ∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ x ∈ D_cone pX A,
        ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone pX A) :
    HGM.PingPong.IsFreePair (HGM.PingPong.projectiveAction T.system.U)
      (HGM.PingPong.projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (HGM.PingPong.Factors (Multiplicative (ZMod 2))
      (Multiplicative (ZMod ordX))) ≃*
      ↥(Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.U) ⊔
        Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.B))) := by
  let XR : Matrix (Fin 9) (Fin 9) ℝ := X_mat.map (Int.castRingHom ℝ)
  let JR : Matrix (Fin 9) (Fin 9) ℝ := J_mat.map (Int.castRingHom ℝ)
  have hXR_pow : ∀ k : ℕ, XR ^ k = (X_mat ^ k).map (Int.castRingHom ℝ) := fun k => by
    induction k with | zero => simp [XR] | succ k ih => rw [pow_succ', pow_succ', ih, ← Matrix.map_mul]
  have hXinvL : X_mat ^ (ordX - 1) * X_mat = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hX_pow]
  have hXinvR : X_mat * X_mat ^ (ordX - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hX_pow]
  let X_L : (Fin 9 → ℝ) ≃ₗ[ℝ] (Fin 9 → ℝ) :=
    LinearEquiv.ofLinear (Matrix.mulVecLin XR)
      (Matrix.mulVecLin ((X_mat ^ (ordX - 1)).map (Int.castRingHom ℝ)))
      (LinearMap.ext fun v => by
        change XR.mulVec (((X_mat ^ (ordX - 1)).map (Int.castRingHom ℝ)).mulVec v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hXinvR,
          Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change ((X_mat ^ (ordX - 1)).map (Int.castRingHom ℝ)).mulVec (XR.mulVec v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hXinvL,
          Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec])
  let J_L : (Fin 9 → ℝ) ≃ₗ[ℝ] (Fin 9 → ℝ) :=
    LinearEquiv.ofLinear (Matrix.mulVecLin JR) (Matrix.mulVecLin JR)
      (LinearMap.ext fun v => by
        change JR.mulVec (JR.mulVec v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hJ_sq,
          Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change JR.mulVec (JR.mulVec v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hJ_sq,
          Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec])
  have hXL_pow : ∀ k : ℕ, ∀ v : Fin 9 → ℝ, (X_L ^ k) v = ((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec v := fun k => by
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v; rw [pow_succ', LinearEquiv.mul_apply, ih]
      change XR.mulVec (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec v) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
  have hJL_sq : J_L ^ 2 = 1 := by
    ext v i; rw [pow_two, LinearEquiv.mul_apply]
    change JR.mulVec (JR.mulVec v) i = v i
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hJ_sq,
      Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hXL_ord : X_L ^ ordX = 1 := by
    ext v i; rw [hXL_pow ordX, hX_pow,
      Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec]; rfl
  let u := HGM.PingPong.projectiveAction J_L
  let x := HGM.PingPong.projectiveAction X_L
  have hu_sq : u ^ 2 = 1 := by dsimp only [u]; rw [← map_pow, hJL_sq, map_one]
  have hx_ord : x ^ ordX = 1 := by dsimp only [x]; rw [← map_pow, hXL_ord, map_one]
  have hdisj_all : ∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ v ∈ D_cone pX A, ∀ w ∈ D_cone pX A,
        v ≠ (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec w) := by
    intro k hk1 hk2 v hv w hw hvw
    by_cases hle : k ≤ ordX / 2
    · exact hdisj k hk1 hle v hv w hw hvw
    · have hk' : 1 ≤ ordX - k ∧ ordX - k ≤ ordX / 2 := by omega
      apply hdisj (ordX - k) hk'.1 hk'.2 w hw v hv
      rw [hvw, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_add,
        Nat.sub_add_cancel hk2.le, hX_pow,
        Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec]
  let UJ : Set (Fin 9 → ℝ) := D_cone pX A
  let UX : Set (Fin 9 → ℝ) := { z | ∃ (k : ℕ), 1 ≤ k ∧ k < ordX ∧ ∃ y ∈ UJ, z = (X_L ^ k) y }
  have hXpow_orth : ∀ k : ℕ, (X_mat ^ k).transpose * Q_UA7 * (X_mat ^ k) = Q_UA7 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.transpose_mul]
      calc (X_mat ^ k).transpose * X_mat.transpose * Q_UA7 * (X_mat * X_mat ^ k)
          = (X_mat ^ k).transpose * (X_mat.transpose * Q_UA7 * X_mat) * X_mat ^ k := by simp only [Matrix.mul_assoc]
        _ = (X_mat ^ k).transpose * Q_UA7 * X_mat ^ k := by rw [hX_orth]
        _ = Q_UA7 := ih
  have hXpow_pX : ∀ k : ℕ, (X_mat ^ k).mulVec pX = pX := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hXpX]
  let c_pX : (Fin 9 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => -B_R v (castR pX)
      map_add' := fun v w => by rw [B_R_add_left]; ring
      map_smul' := fun r v => by rw [B_R_smul_left]; simp }
  have hc_UJ : ∀ v ∈ UJ, 0 < c_pX v := fun v hv => by change 0 < -B_R v (castR pX); linarith [hv.2.1]
  have hc_UX : ∀ z ∈ UX, 0 < c_pX z := by
    rintro z ⟨k, _, _, y, hy, rfl⟩
    change 0 < -B_R ((X_L ^ k) y) (castR pX)
    have hpX_eq : castR pX = ((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec (castR pX) := by
      have : castR ((X_mat ^ k).mulVec pX) = ((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec (castR pX) := by
        ext i; simp [castR, Matrix.mulVec, dotProduct]
      rw [← this, hXpow_pX k]
    rw [hXL_pow k, hpX_eq, B_R_orth (hXpow_orth k)]
    linarith [hy.2.1]
  have hscale_UX : ∀ (r : ℝ), 0 < r → ∀ z ∈ UX, r • z ∈ UX := by
    rintro r hr z ⟨k, hk1, hk2, y, hy, rfl⟩
    refine ⟨k, hk1, hk2, r • y, ?_, (map_smul (X_L ^ k) r y).symm⟩
    refine ⟨?_, ?_, fun a ha => ?_⟩
    · rw [B_R_smul_left, B_R_smul_right]; nlinarith [hy.1, sq_pos_of_pos hr]
    · rw [B_R_smul_left]; exact mul_neg_of_pos_of_neg hr hy.2.1
    · rw [B_R_smul_left]; exact mul_neg_of_pos_of_neg hr (hy.2.2 a ha)
  have hdisj_lin : Disjoint UJ UX := by
    rw [Set.disjoint_left]
    rintro z hz ⟨k, hk1, hk2, y, hy, rfl⟩
    rw [hXL_pow k] at hz
    exact hdisj_all k hk1 hk2 _ hz y hy rfl
  have hdisj_proj : Disjoint (HGM.PingPong.projectivize UJ) (HGM.PingPong.projectivize UX) :=
    HGM.PingPong.projectivize_disjoint_of_positive_form c_pX hc_UJ hc_UX hscale_UX hdisj_lin
  have hUJ_ne : (HGM.PingPong.projectivize UJ).Nonempty :=
    HGM.PingPong.projectivize_nonempty ⟨castR (J_mat.mulVec pX), hv0_in,
      HGM.PingPong.ne_zero_of_positive_form c_pX (hc_UJ _ hv0_in)⟩
  have hUX_ne : (HGM.PingPong.projectivize UX).Nonempty := by
    refine HGM.PingPong.projectivize_nonempty ⟨X_L (castR (J_mat.mulVec pX)), ?_, ?_⟩
    · exact ⟨1, le_rfl, by omega, castR (J_mat.mulVec pX), hv0_in, by simp⟩
    · exact HGM.PingPong.ne_zero_of_positive_form c_pX
        (hc_UX _ ⟨1, le_rfl, by omega, castR (J_mat.mulVec pX), hv0_in, by simp⟩)
  have hu_maps : ∀ p ∈ HGM.PingPong.projectivize UX, u • p ∈ HGM.PingPong.projectivize UJ := by
    rintro _ ⟨z, hz0, ⟨k, hk1, hk2, y, hy, rfl⟩, rfl⟩
    have hJz : J_L ((X_L ^ k) y) ∈ UJ := by
      rw [hXL_pow k]
      change JR.mulVec (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec y) ∈ D_cone pX A
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
      exact hpb k hk1 hk2 y hy
    exact ⟨J_L ((X_L ^ k) y), J_L.map_ne_zero_iff.mpr hz0, hJz, rfl⟩
  have hx_maps : ∀ m : ℕ, 1 ≤ m → m < ordX →
      ∀ p ∈ HGM.PingPong.projectivize UJ, (x ^ m) • p ∈ HGM.PingPong.projectivize UX := by
    rintro m hm1 hm2 _ ⟨y, hy0, hy, rfl⟩
    have hpow_smul : (x ^ m) • Projectivization.mk ℝ y hy0 =
        Projectivization.mk ℝ ((X_L ^ m) y) ((X_L ^ m).map_ne_zero_iff.mpr hy0) := by
      dsimp only [x]; rw [← map_pow]; rfl
    rw [hpow_smul]
    exact ⟨(X_L ^ m) y, (X_L ^ m).map_ne_zero_iff.mpr hy0, ⟨m, hm1, hm2, y, hy, rfl⟩, rfl⟩
  have hu_ne : u ≠ 1 := by
    intro h1; obtain ⟨p, hp⟩ := hUX_ne
    have h2 := hu_maps p hp; rw [h1, one_smul] at h2
    exact Set.disjoint_left.mp hdisj_proj h2 hp
  have hx_pow_ne : ∀ m : ℕ, 1 ≤ m → m < ordX → x ^ m ≠ 1 := by
    intro m hm1 hm2 h1; obtain ⟨p, hp⟩ := hUJ_ne
    have h2 := hx_maps m hm1 hm2 p hp; rw [h1, one_smul] at h2
    exact Set.disjoint_left.mp hdisj_proj hp h2
  have hu_ord : orderOf u = 2 := by
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu_sq
    have hpos : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hu_sq⟩)
    have hne1 : orderOf u ≠ 1 := fun h => hu_ne (orderOf_eq_one_iff.mp h)
    have hle : orderOf u ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hx_ord_eq : orderOf x = ordX := by
    have hdvd : orderOf x ∣ ordX := orderOf_dvd_of_pow_eq_one hx_ord
    have hpos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨ordX, by omega, hx_ord⟩)
    have hle : orderOf x ≤ ordX := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    exact hx_pow_ne (orderOf x) hpos (lt_of_le_of_ne hle hne) (pow_orderOf_eq_one x)
  have hcard : 3 ≤ Cardinal.mk (Subgroup.zpowers x) := by
    have hnat : Nat.card (Subgroup.zpowers x) = ordX := by rw [Nat.card_zpowers, hx_ord_eq]
    have hcard_eq : Cardinal.mk (Subgroup.zpowers x) = (ordX : Cardinal) := by
      haveI : Finite (Subgroup.zpowers x) := Nat.finite_of_card_ne_zero (by rw [hnat]; omega)
      haveI : Fintype (Subgroup.zpowers x) := Fintype.ofFinite _
      rw [← hnat, Nat.card_eq_fintype_card, Cardinal.mk_fintype]
    rw [hcard_eq]; exact_mod_cast hord
  have hfree_ux : HGM.PingPong.IsFreePair u x := by
    apply HGM.PingPong.isFreePair_of_zpow_domains u x
      (HGM.PingPong.projectivize UJ) (HGM.PingPong.projectivize UX)
      hUJ_ne hUX_ne hdisj_proj (Or.inr hcard)
    · intro k hk p hp
      rcases HGM.PingPong.zpow_eq_one_or_self_of_square_one u hu_sq k with h | h
      · exact (hk h).elim
      · rw [h]; exact hu_maps p hp
    · intro k hk p hp
      have hm_nn : 0 ≤ k % (ordX : ℤ) := Int.emod_nonneg k (by omega)
      have hm_lt : k % (ordX : ℤ) < (ordX : ℤ) := Int.emod_lt_of_pos k (by omega)
      set m : ℕ := (k % (ordX : ℤ)).toNat
      have hm_eq : (m : ℤ) = k % (ordX : ℤ) := Int.toNat_of_nonneg hm_nn
      have hxk : x ^ k = x ^ m := by
        have hdiv : (ordX : ℤ) * (k / (ordX : ℤ)) + (m : ℤ) = k := by
          rw [hm_eq]; exact Int.mul_ediv_add_emod k (ordX : ℤ)
        rw [← hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, hx_ord, _root_.one_zpow, one_mul, zpow_natCast]
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hxk; exact hk hxk
      rw [hxk]
      exact hx_maps m hm_pos (by omega) p hp
  have hfree_ur : HGM.PingPong.IsFreePair u (x ^ r_inv) :=
    isFreePair_pow_coprime (by omega) hx_ord_eq hcop hfree_ux
  have hord_xr : orderOf (x ^ r_inv) = ordX := by
    rw [← Nat.card_zpowers, zpowers_pow_coprime (by omega) hx_ord_eq hcop,
      Nat.card_zpowers, hx_ord_eq]
  -- Transport via `conjPermOfLinearEquiv eB`:
  let ce := SeparatorCert.conjPermOfLinearEquiv eB
  have hceU : ce u = HGM.PingPong.projectiveAction T.system.U :=
    SeparatorCert.conjPermOfLinearEquiv_apply_projectiveAction eB J_L T.system.U (-1) fun v => by
      have h1 := heU v
      have hneg : ((-J_mat).map (Int.castRingHom ℝ)).mulVec v = -(JR.mulVec v) := by
        ext i; simp [JR, Matrix.mulVec, dotProduct]
      rw [hneg, map_neg] at h1
      change eB (JR.mulVec v) = (-1 : ℝ) • T.system.U (eB v)
      rw [neg_one_smul]; exact neg_eq_iff_eq_neg.mp h1
  have hceB : ce (x ^ r_inv) = HGM.PingPong.projectiveAction T.system.B := by
    have hpow : x ^ r_inv = HGM.PingPong.projectiveAction (X_L ^ r_inv) := by
      dsimp only [x]; rw [map_pow]
    rw [hpow]
    exact SeparatorCert.conjPermOfLinearEquiv_apply_projectiveAction eB (X_L ^ r_inv) T.system.B (-1) fun v => by
      rw [hXL_pow r_inv, heX v, HGM.RankOneSystem.B_apply, neg_one_smul, neg_neg]
  have hfree_T : HGM.PingPong.IsFreePair (HGM.PingPong.projectiveAction T.system.U)
      (HGM.PingPong.projectiveAction T.system.B) :=
    isFreePair_of_mulEquiv ce hceU hceB hfree_ur
  have hordU_T : orderOf (HGM.PingPong.projectiveAction T.system.U) = 2 := by
    rw [← hceU, MulEquiv.orderOf_eq, hu_ord]
  have hordB_T : orderOf (HGM.PingPong.projectiveAction T.system.B) = ordX := by
    rw [← hceB, MulEquiv.orderOf_eq, hord_xr]
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.U) :=
    hordU_T ▸ HGM.PingPong.cyclicFactorZModEquiv (HGM.PingPong.projectiveAction T.system.U)
  let eB_fac : Multiplicative (ZMod ordX) ≃* Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.B) :=
    hordB_T ▸ HGM.PingPong.cyclicFactorZModEquiv (HGM.PingPong.projectiveAction T.system.B)
  exact ⟨hfree_T, ⟨(HGM.PingPong.factorsFreeProductEquiv eU eB_fac).trans
    (HGM.PingPong.freeProductEquiv _ _ hfree_T)⟩⟩

/-- Soundness of `checkPingPongCertL` → full unconditional `Lorentzian ∧ ZariskiDense ∧ Thin`
together with the literal projective free-product presentation `ℤ/2ℤ * ℤ/ordX ℤ`! -/
theorem pingpong_case_of_check
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < 9) (hdq : (mq.map Nat.totient).sum < 9)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (delta_l negF_l q_l : List ℤ) (S_orb : List (List ℤ)) (d_orb : List ℤ)
    (ordX r_inv : ℕ) (hord : 3 ≤ ordX) (hcop : Nat.Coprime r_inv ordX)
    (X_l J_l B_col : List (List ℤ)) (pX_l : List ℤ)
    (A : List (List ℤ))
    (disj_certs : List (ℕ × ℤ × ℤ × List (ℕ × ℤ) × List (ℕ × ℤ)))
    (pb_certs : List (ℕ × List (ℤ × List (ℕ × ℤ))))
    (hmod : checkUA7ModelL mp mq delta_l negF_l q_l S_orb d_orb ordX r_inv X_l J_l B_col pX_l = true)
    (hcert : checkPingPongCertL ordX X_l J_l pX_l A disj_certs pb_certs = true) :
    let T := mkCycTriple mp mq 9 hp hq hdisj hdp hdq
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq 9 hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq 9 hp hq hdisj hdp hdq)) ∧
    HGM.PingPong.IsFreePair (HGM.PingPong.projectiveAction T.system.U)
      (HGM.PingPong.projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (HGM.PingPong.Factors (Multiplicative (ZMod 2))
      (Multiplicative (ZMod ordX))) ≃*
      ↥(Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.U) ⊔
        Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.B))) := by
  obtain ⟨X_g, J_g, hX_app, hJ_app, hX_orth, hJ_orth, hXg_ord, hJg_sq, hpp, hXpX, hJpX, hLor, hZar, hThin⟩ :=
    ua7_model_bridge mp mq hp hq hdisj hdp hdq htp htq delta_l negF_l q_l S_orb d_orb ordX r_inv (by omega)
      X_l J_l B_col pX_l hmod
  simp only [checkPingPongCertL, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨_, hv0_all⟩, ⟨a0, ha0_mem, ha0_pos⟩⟩, _⟩, hdisj_all⟩, _⟩, hpb_all⟩
  let A_vec : List (Fin 9 → ℤ) := A.map vec9L
  have hA_len : A_vec.length = A.length := List.length_map ..
  have hA_get : ∀ j < A.length, A_vec.getD j 0 = vec9L (A.getD j []) := fun j hj => by
    simp only [A_vec, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases hget : A[j]? with _ | v
    · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
    · simp
  have hv0_in : castR ((mat9LL J_l).mulVec (vec9L pX_l)) ∈ D_cone (vec9L pX_l) A_vec := by
    refine ⟨?_, ?_, ?_⟩
    · rw [B_R_cast]; have hJ_R : castR ((mat9LL J_l).mulVec (vec9L pX_l)) =
        ((mat9LL J_l).map (Int.castRingHom ℝ)).mulVec (castR (vec9L pX_l)) := by
        ext i; simp [castR, Matrix.mulVec, dotProduct]
      rw [← B_R_cast, hJ_R, B_R_orth hJ_orth, B_R_cast]; exact_mod_cast hpp
    · rw [B_R_cast, B_Z_symm]; exact_mod_cast hJpX
    · intro av hav
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hav
      rw [B_R_cast, ← vec9L_matVec9L, ← B_UA7_L_eq]
      exact_mod_cast hv0_all a ha
  have hpX_out : castR (vec9L pX_l) ∉ D_cone (vec9L pX_l) A_vec := by
    intro hmem
    have hneg := hmem.2.2 (vec9L a0) (List.mem_map.mpr ⟨a0, ha0_mem, rfl⟩)
    rw [B_R_cast, ← B_UA7_L_eq] at hneg
    have : (0 : ℝ) < (B_UA7_L pX_l a0 : ℝ) := by exact_mod_cast ha0_pos
    linarith
  have hXpows_get : ∀ k < ordX,
      (((List.range ordX).map fun k => matPow9L X_l k).getD k eye9L) = matPow9L X_l k := fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  have hXpow_orth : ∀ k : ℕ, ((mat9LL X_l) ^ k).transpose * Q_UA7 * ((mat9LL X_l) ^ k) = Q_UA7 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.transpose_mul]
      calc ((mat9LL X_l) ^ k).transpose * (mat9LL X_l).transpose * Q_UA7 * (mat9LL X_l * (mat9LL X_l) ^ k)
          = ((mat9LL X_l) ^ k).transpose * ((mat9LL X_l).transpose * Q_UA7 * mat9LL X_l) * (mat9LL X_l) ^ k := by
            simp only [Matrix.mul_assoc]
        _ = ((mat9LL X_l) ^ k).transpose * Q_UA7 * (mat9LL X_l) ^ k := by rw [hX_orth]
        _ = Q_UA7 := ih
  have hdisj_sound : ∀ k : ℕ, 1 ≤ k → k ≤ ordX / 2 →
      ∀ x ∈ D_cone (vec9L pX_l) A_vec, ∀ y ∈ D_cone (vec9L pX_l) A_vec,
        x ≠ (((mat9LL X_l ^ k).map (Int.castRingHom ℝ)).mulVec y) := by
    intro k hk1 hk2 x hx y hy hxy
    have hidx_lt : k - 1 < ordX / 2 := by omega
    have hdc := (hdisj_all (k - 1) hidx_lt).2
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, hXpows_get k (by omega)] at hdc
    set dc := disj_certs.getD (k - 1) (0, 0, 0, [], [])
    simp only [checkDisjL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem] at hdc
    rcases hdc with ⟨⟨⟨⟨⟨hD1_b, hD2_b⟩, hne_b⟩, hlams_b⟩, hmus_b⟩, hc_cond⟩
    have hD1 : 0 < dc.2.1 := of_decide_eq_true hD1_b
    have hD2 : 0 < dc.2.2.1 := of_decide_eq_true hD2_b
    have hlams : ∀ t ∈ dc.2.2.2.1, t.1 < A.length ∧ 0 < t.2 := by
      simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hlams_b
    have hmus : ∀ t ∈ dc.2.2.2.2, t.1 < A.length ∧ 0 < t.2 := by
      simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hmus_b
    let c_l : List ℤ := (List.range 9).map fun i =>
      -(dc.2.2.1 * (dc.2.2.2.1.map fun t => t.2 * (A.getD t.1 []).getD i 0).sum +
        dc.2.1 * (dc.2.2.2.2.map fun t => t.2 * (matVec9L (matPow9L X_l k) (A.getD t.1 [])).getD i 0).sum)
    have hc_vec : ∀ i : Fin 9, vec9L c_l i =
        -(dc.2.2.1 * (dc.2.2.2.1.map fun t => t.2 * (A_vec.getD t.1 0) i).sum +
          dc.2.1 * (dc.2.2.2.2.map fun t => t.2 * ((mat9LL X_l ^ k).mulVec (A_vec.getD t.1 0)) i).sum) := fun i => by
      simp only [vec9L, c_l, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      simp only [← List.getD_eq_getElem?_getD]
      congr 1; congr 1
      · congr 1; refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        rw [hA_get t.1 (hlams t ht).1]; rfl
      · congr 1; refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        rw [hA_get t.1 (hmus t ht).1, ← mat9LL_matPow9L, ← vec9L_matVec9L]; rfl
    have hc_ok : vec9L c_l = 0 ∨ (B_Z (vec9L c_l) (vec9L c_l) ≤ 0 ∧ B_Z (vec9L c_l) (vec9L pX_l) < 0) := by
      have hc_cond' : (if c_l.all (· == 0) then true else decide (B_UA7_L c_l c_l ≤ 0) && decide (B_UA7_L c_l pX_l < 0)) = true := hc_cond
      by_cases hall0 : c_l.all (· == 0) = true
      · left; ext i
        simp only [List.all_eq_true, beq_iff_eq] at hall0
        have hmem : c_l.getD i.val 0 ∈ c_l := by
          rw [List.getD_eq_getElem?_getD]
          have hlen9 : c_l.length = 9 := by simp [c_l]
          rcases hget : c_l[i.val]? with _ | v
          · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
          · simp [List.mem_of_getElem? hget]
        exact hall0 _ hmem
      · rw [if_neg hall0] at hc_cond'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_cond'
        right; rw [← B_UA7_L_eq, ← B_UA7_L_eq]; exact hc_cond'
    have hne_l : dc.2.2.2.1 ≠ [] ∨ dc.2.2.2.2 ≠ [] := by
      rcases hne_b with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; exact List.ne_nil_of_mem ht
      · right; exact List.ne_nil_of_mem ht
    exact farkas_disjoint_sound hpp (hXpow_orth k) dc.2.1 dc.2.2.1 hD1 hD2
      dc.2.2.2.1 dc.2.2.2.2 hne_l
      (fun t ht => ⟨by rw [hA_len]; exact (hlams t ht).1, (hlams t ht).2⟩)
      (fun t ht => ⟨by rw [hA_len]; exact (hmus t ht).1, (hmus t ht).2⟩)
      (vec9L c_l) hc_vec hc_ok hx hy hxy
  have hpb_sound : ∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ x ∈ D_cone (vec9L pX_l) A_vec,
        ((mat9LL J_l * mat9LL X_l ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone (vec9L pX_l) A_vec := by
    intro k hk1 hk2 x hx
    have hJX_orth : (mat9LL J_l * mat9LL X_l ^ k).transpose * Q_UA7 * (mat9LL J_l * mat9LL X_l ^ k) = Q_UA7 := by
      rw [Matrix.transpose_mul]
      calc (mat9LL X_l ^ k).transpose * (mat9LL J_l).transpose * Q_UA7 * (mat9LL J_l * mat9LL X_l ^ k)
          = (mat9LL X_l ^ k).transpose * ((mat9LL J_l).transpose * Q_UA7 * mat9LL J_l) * mat9LL X_l ^ k := by
            simp only [Matrix.mul_assoc]
        _ = (mat9LL X_l ^ k).transpose * Q_UA7 * mat9LL X_l ^ k := by rw [hJ_orth]
        _ = Q_UA7 := hXpow_orth k
    have hXpow_pX : ∀ m : ℕ, (mat9LL X_l ^ m).mulVec (vec9L pX_l) = vec9L pX_l := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hXpX]
    have hJX_sheet : B_Z (vec9L pX_l) ((mat9LL J_l * mat9LL X_l ^ k).mulVec (vec9L pX_l)) < 0 := by
      rw [← Matrix.mulVec_mulVec, hXpow_pX k]; exact hJpX
    have hfut := orth_preserves_future hJX_orth hpp hJX_sheet hx.1 hx.2.1
    refine ⟨hfut.1, hfut.2, fun av hav => ?_⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j < A.length, vec9L (A.getD j []) = av := by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hav
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩
    have hpb_k := (hpb_all (k - 1) (by omega)).2
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, hXpows_get (ordX - k) (by omega)] at hpb_k
    have himp := hpb_k j hj
    set cp := ((pb_certs.getD (k - 1) (0, [])).2).getD j (0, [])
    set Mpb := matMul9L (matPow9L X_l (ordX - k)) J_l
    simp only [checkImpL, Bool.and_eq_true] at himp
    rcases himp with ⟨⟨hD_b, hterms_b⟩, hc_cond⟩
    have hD : 0 < cp.1 := of_decide_eq_true hD_b
    have hterms : ∀ t ∈ cp.2, t.1 < A.length ∧ 0 < t.2 := by
      simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hterms_b
    let b_l := matVec9L Mpb (A.getD j [])
    let c_l : List ℤ := (List.range 9).map fun i =>
      cp.1 * b_l.getD i 0 - (cp.2.map fun t => t.2 * (A.getD t.1 []).getD i 0).sum
    have hc_vec : ∀ i : Fin 9, vec9L c_l i =
        cp.1 * vec9L b_l i - (cp.2.map fun t => t.2 * (A_vec.getD t.1 0) i).sum := fun i => by
      simp only [vec9L, c_l, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
      simp only [← List.getD_eq_getElem?_getD]
      congr 1; congr 1
      exact List.map_congr_left fun t ht => by rw [hA_get t.1 (hterms t ht).1]; rfl
    have hc_ok : (vec9L c_l = 0 ∧ cp.2 ≠ []) ∨
        (B_Z (vec9L c_l) (vec9L c_l) ≤ 0 ∧ B_Z (vec9L c_l) (vec9L pX_l) < 0) := by
      have hc_cond' : (if c_l.all (· == 0) then !cp.2.isEmpty else decide (B_UA7_L c_l c_l ≤ 0) && decide (B_UA7_L c_l pX_l < 0)) = true := hc_cond
      by_cases hall0 : c_l.all (· == 0) = true
      · rw [if_pos hall0, Bool.not_eq_true'] at hc_cond'
        left; refine ⟨?_, ?_⟩
        · ext i
          simp only [List.all_eq_true, beq_iff_eq] at hall0
          have hmem : c_l.getD i.val 0 ∈ c_l := by
            rw [List.getD_eq_getElem?_getD]
            have hlen9 : c_l.length = 9 := by simp [c_l]
            rcases hget : c_l[i.val]? with _ | v
            · exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
            · simp [List.mem_of_getElem? hget]
          exact hall0 _ hmem
        · intro hnil; simp [hnil] at hc_cond'
      · rw [if_neg hall0] at hc_cond'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_cond'
        right; rw [← B_UA7_L_eq, ← B_UA7_L_eq]; exact hc_cond'
    have hBx_b := farkas_implication_sound hpp cp.1 hD cp.2
      (fun t ht => ⟨by rw [hA_len]; exact (hterms t ht).1, (hterms t ht).2⟩)
      (vec9L c_l) hc_vec hc_ok hx
    -- Show `B_R ((J X^k) x) a = B_R x ((X^{ordX - k} J) a) = B_R x (vec9L b_l) < 0`!
    have hX_pow_id : mat9LL X_l ^ ordX = 1 := by
      ext i j
      have h1 := congrArg (fun g : IntOrthGroup G_UA7 => g.val (Pi.single j 1) i) hXg_ord
      dsimp only at h1
      have hXp : ∀ t : ℕ, (X_g ^ t).val = fun v => ((mat9LL X_l ^ t).map (Int.castRingHom ℚ)).mulVec v := fun t => by
        induction t with
        | zero => ext v r; simp
        | succ t ih => ext v r; rw [pow_succ']; change X_g.val ((X_g ^ t).val v) r = _; rw [ih, hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
      rw [hXp ordX] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom,
        OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply] at h1 ⊢
      exact_mod_cast h1
    have hJ_sq_m : mat9LL J_l * mat9LL J_l = 1 := by
      ext i j
      have h1 := congrArg (fun g : IntOrthGroup G_UA7 => g.val (Pi.single j 1) i) hJg_sq
      dsimp only at h1
      rw [pow_two] at h1; change J_g.val (J_g.val (Pi.single j 1)) i = _ at h1
      rw [hJ_app, hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom,
        OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply] at h1 ⊢
      exact_mod_cast h1
    have hinv_prod : (mat9LL J_l * mat9LL X_l ^ k) * (mat9LL X_l ^ (ordX - k) * mat9LL J_l) = 1 := by
      calc (mat9LL J_l * mat9LL X_l ^ k) * (mat9LL X_l ^ (ordX - k) * mat9LL J_l)
          = mat9LL J_l * (mat9LL X_l ^ k * mat9LL X_l ^ (ordX - k)) * mat9LL J_l := by simp only [Matrix.mul_assoc]
        _ = mat9LL J_l * 1 * mat9LL J_l := by rw [← pow_add, Nat.add_sub_cancel' hk2.le, hX_pow_id]
        _ = 1 := by rw [mul_one, hJ_sq_m]
    have hb_eq : castR (vec9L b_l) = ((mat9LL X_l ^ (ordX - k) * mat9LL J_l).map (Int.castRingHom ℝ)).mulVec (castR (vec9L (A.getD j []))) := by
      rw [vec9L_matVec9L, mat9LL_matMul9L, mat9LL_matPow9L]
      ext i; simp [castR, Matrix.mulVec, dotProduct]
    have hB_eq : B_R (((mat9LL J_l * mat9LL X_l ^ k).map (Int.castRingHom ℝ)).mulVec x) (castR (vec9L (A.getD j []))) =
        B_R x (castR (vec9L b_l)) := by
      rw [hb_eq, ← B_R_orth hJX_orth x _, Matrix.mulVec_mulVec, ← Matrix.map_mul, hinv_prod,
        Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _), Matrix.one_mulVec]
    rw [hB_eq]; exact hBx_b
  have ⟨_, hidx⟩ := pingpong_index_eq_zero hord (mat9LL X_l) (mat9LL J_l) X_g J_g hX_app hJ_app
    hX_orth hJ_orth hXg_ord hJg_sq (vec9L pX_l) hpp hXpX hJpX A_vec hv0_in hpX_out hdisj_sound hpb_sound
  obtain ⟨eB, heX, heU⟩ := ua7_real_equiv_of_check mp mq hp hq hdisj hdp hdq htp htq
    delta_l negF_l q_l S_orb d_orb ordX r_inv X_l J_l B_col pX_l hmod
  have hX_pow_m : mat9LL X_l ^ ordX = 1 := by
    ext i j
    have h1 := congrArg (fun g : IntOrthGroup G_UA7 => g.val (Pi.single j 1) i) hXg_ord
    dsimp only at h1
    have hXp : ∀ t : ℕ, (X_g ^ t).val = fun v => ((mat9LL X_l ^ t).map (Int.castRingHom ℚ)).mulVec v := fun t => by
      induction t with
      | zero => ext v r; simp
      | succ t ih => ext v r; rw [pow_succ']; change X_g.val ((X_g ^ t).val v) r = _; rw [ih, hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
    rw [hXp ordX] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom,
      OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply] at h1 ⊢
    exact_mod_cast h1
  have hJ_sq_m : mat9LL J_l * mat9LL J_l = 1 := by
    ext i j
    have h1 := congrArg (fun g : IntOrthGroup G_UA7 => g.val (Pi.single j 1) i) hJg_sq
    dsimp only at h1
    rw [pow_two] at h1; change J_g.val (J_g.val (Pi.single j 1)) i = _ at h1
    rw [hJ_app, hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Int.coe_castRingHom,
      OneMemClass.coe_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply] at h1 ⊢
    exact_mod_cast h1
  have hfree := pingpong_projective_free_product hord hcop
    (mkCycTriple mp mq 9 hp hq hdisj hdp hdq) (mat9LL X_l) (mat9LL J_l)
    hX_orth hX_pow_m hJ_sq_m eB heX heU (vec9L pX_l) hXpX A_vec hv0_in hdisj_sound hpb_sound
  exact ⟨⟨hLor, hZar, hThin hidx⟩, hfree⟩

/-! ### 6. Four Compact Unconditionally Kernel-Verified Ping-Pong Cases (`A1.1.1.3.12_B2.30`, `A1.1.1.9_B2.24`, `A1.1.1.9_B2.20`, `A1.1.1.7_B2.30`) -/
private def walls_A1_1_1_3_12_B2_30 : List (List ℤ) := [[0, 0, 1, 2, -1, 0, 1, 2, 3], [3, -1, -6, -8, -6, -1, 4, 6, 4], [32, -24, -12, -31, -54, -43, -30, -24, -12], [13, -16, -6, -23, -27, -17, -15, -10, -7], [8, -12, -9, -14, -19, -16, -13, -10, -7], [8, -8, -5, -10, -15, -12, -9, -10, -7], [12, -16, -9, -18, -27, -20, -17, -14, -7], [12, -8, -5, -14, -19, -16, -13, -6, -3], [4, -8, -1, -6, -11, -8, -5, -6, -3], [8, -4, -5, -10, -11, -8, -5, -2, -3], [8, -8, -9, -14, -15, -12, -9, -6, -3], [38, -45, -28, -49, -75, -80, -59, -39, -21], [33, -29, -25, -40, -54, -42, -47, -26, -9], [60, -74, -51, -75, -120, -122, -97, -68, -36], [31, -29, -29, -36, -46, -31, -41, -24, -9], [20, -32, -19, -30, -45, -48, -35, -26, -13], [16, -28, -15, -22, -37, -40, -31, -22, -13], [28, -36, -23, -38, -57, -60, -47, -30, -17], [28, -36, -23, -38, -57, -60, -43, -30, -17], [51, -70, -40, -64, -97, -118, -84, -58, -25], [49, -45, -28, -56, -79, -55, -67, -33, -15], [73, -71, -44, -89, -125, -94, -109, -66, -31], [85, -102, -49, -95, -150, -184, -129, -96, -44], [72, -56, -39, -69, -101, -69, -93, -50, -21], [82, -74, -49, -87, -121, -75, -106, -54, -25]]
private def disj_A1_1_1_3_12_B2_30 : List (ℕ × ℤ × ℤ × List (ℕ × ℤ) × List (ℕ × ℤ)) := [(1, 1, 1, [(0, 1)], [(0, 1)]), (2, 1, 1, [(0, 1)], [(4, 1)]), (3, 1, 1, [(0, 1)], [(0, 1)]), (4, 1, 1, [(0, 1)], [(5, 1)]), (5, 1, 1, [(0, 1)], [(0, 1)]), (6, 1, 1, [(0, 1)], [(6, 1)]), (7, 1, 1, [(0, 1)], [(7, 1)])]
private def pb_A1_1_1_3_12_B2_30 : List (ℕ × List (ℤ × List (ℕ × ℤ))) := [(1, [(1, [(0, 1)]), (1, [(11, 1)]), (1, [(0, 4)]), (1, [(13, 1)]), (1, [(15, 1)]), (1, [(16, 1)]), (3, [(0, 5)]), (1, [(0, 1)]), (1, [(0, 1)]), (1, [(17, 1)]), (1, [(18, 1)]), (1, [(19, 1)]), (6, [(0, 25)]), (2, [(0, 7)]), (1, [(0, 5)]), (1, [(0, 1)]), (1, [(0, 1)]), (1, [(0, 1)]), (1, [(0, 1)]), (1, [(22, 1)]), (6, [(0, 47)]), (6, [(0, 55)]), (3, [(0, 7)]), (3, [(0, 35)]), (1, [(0, 15)])]), (2, [(1, [(4, 1)]), (1, [(0, 4)]), (6, [(0, 41)]), (1, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 7)]), (3, [(0, 11)]), (3, [(0, 7)]), (3, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 11)]), (3, [(0, 25)]), (6, [(0, 41)]), (3, [(0, 40)]), (2, [(0, 19)]), (3, [(0, 19)]), (3, [(0, 13)]), (3, [(0, 19)]), (3, [(0, 23)]), (2, [(0, 27)]), (6, [(0, 59)]), (1, [(0, 13)]), (3, [(0, 55)]), (6, [(0, 77)]), (6, [(0, 115)])]), (3, [(1, [(0, 1)]), (3, [(0, 7)]), (6, [(0, 59)]), (3, [(0, 11)]), (3, [(0, 5)]), (3, [(0, 7)]), (3, [(0, 11)]), (3, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 5)]), (3, [(0, 5)]), (6, [(0, 41)]), (3, [(0, 11)]), (3, [(0, 34)]), (1, [(0, 6)]), (3, [(0, 17)]), (3, [(0, 13)]), (3, [(0, 13)]), (3, [(0, 19)]), (3, [(0, 40)]), (6, [(0, 43)]), (2, [(0, 17)]), (6, [(0, 131)]), (6, [(0, 65)]), (3, [(0, 46)])]), (4, [(1, [(5, 1)]), (6, [(0, 23)]), (6, [(0, 49)]), (3, [(0, 17)]), (3, [(0, 7)]), (3, [(0, 7)]), (1, [(0, 3)]), (1, [(0, 3)]), (3, [(0, 5)]), (3, [(0, 11)]), (1, [(0, 3)]), (1, [(0, 7)]), (3, [(0, 16)]), (2, [(0, 19)]), (3, [(0, 22)]), (3, [(0, 13)]), (1, [(0, 3)]), (1, [(0, 5)]), (3, [(0, 19)]), (6, [(0, 59)]), (3, [(0, 31)]), (1, [(0, 12)]), (3, [(0, 47)]), (2, [(0, 27)]), (6, [(0, 119)])]), (5, [(1, [(0, 1)]), (3, [(0, 11)]), (3, [(0, 41)]), (2, [(0, 15)]), (3, [(0, 11)]), (3, [(0, 11)]), (3, [(0, 19)]), (1, [(0, 3)]), (3, [(0, 13)]), (1, [(0, 3)]), (1, [(0, 3)]), (2, [(0, 21)]), (3, [(0, 23)]), (1, [(0, 18)]), (6, [(0, 65)]), (3, [(0, 25)]), (1, [(0, 7)]), (3, [(0, 23)]), (3, [(0, 29)]), (1, [(0, 16)]), (3, [(0, 47)]), (3, [(0, 59)]), (2, [(0, 49)]), (3, [(0, 62)]), (2, [(0, 61)])]), (6, [(1, [(6, 1)]), (2, [(0, 11)]), (3, [(0, 37)]), (2, [(0, 15)]), (3, [(0, 11)]), (1, [(0, 3)]), (1, [(0, 5)]), (3, [(0, 13)]), (1, [(0, 3)]), (3, [(0, 13)]), (3, [(0, 13)]), (2, [(0, 29)]), (6, [(0, 47)]), (1, [(0, 20)]), (1, [(0, 9)]), (3, [(0, 29)]), (1, [(0, 7)]), (3, [(0, 31)]), (3, [(0, 37)]), (1, [(0, 23)]), (3, [(0, 40)]), (6, [(0, 97)]), (2, [(0, 69)]), (3, [(0, 46)]), (6, [(0, 137)])]), (7, [(1, [(7, 1)]), (112, [(1, 115)]), (3, [(0, 29)]), (2, [(0, 11)]), (3, [(0, 7)]), (1, [(0, 3)]), (3, [(0, 13)]), (3, [(0, 5)]), (3, [(0, 11)]), (3, [(0, 5)]), (3, [(0, 5)]), (2, [(0, 15)]), (6, [(0, 13)]), (3, [(0, 34)]), (2, [(0, 7)]), (3, [(0, 19)]), (1, [(0, 5)]), (1, [(0, 5)]), (1, [(0, 7)]), (1, [(0, 13)]), (6, [(0, 37)]), (1, [(0, 9)]), (3, [(0, 68)]), (3, [(0, 22)]), (6, [(0, 73)])]), (8, [(1, [(8, 1)]), (6, [(0, 19)]), (6, [(0, 53)]), (3, [(0, 17)]), (3, [(0, 5)]), (3, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 11)]), (3, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 7)]), (3, [(0, 22)]), (6, [(0, 37)]), (6, [(0, 53)]), (2, [(0, 11)]), (3, [(0, 11)]), (3, [(0, 7)]), (1, [(0, 5)]), (3, [(0, 17)]), (1, [(0, 9)]), (6, [(0, 71)]), (2, [(0, 29)]), (2, [(0, 31)]), (2, [(0, 29)]), (3, [(0, 58)])]), (9, [(28, [(1, 15)]), (3, [(0, 10)]), (2, [(0, 27)]), (6, [(0, 49)]), (3, [(0, 13)]), (3, [(0, 13)]), (1, [(0, 7)]), (1, [(0, 3)]), (3, [(0, 13)]), (1, [(0, 3)]), (3, [(0, 11)]), (3, [(0, 34)]), (3, [(0, 25)]), (2, [(0, 39)]), (6, [(0, 65)]), (1, [(0, 9)]), (1, [(0, 7)]), (3, [(0, 25)]), (3, [(0, 31)]), (6, [(0, 97)]), (6, [(0, 89)]), (2, [(0, 43)]), (6, [(0, 151)]), (6, [(0, 115)]), (1, [(0, 28)])]), (10, [(1, [(0, 1)]), (3, [(0, 14)]), (6, [(0, 85)]), (1, [(0, 6)]), (1, [(0, 3)]), (1, [(0, 3)]), (1, [(0, 5)]), (3, [(0, 13)]), (1, [(0, 3)]), (3, [(0, 11)]), (3, [(0, 11)]), (3, [(0, 43)]), (6, [(0, 49)]), (2, [(0, 41)]), (3, [(0, 25)]), (1, [(0, 9)]), (3, [(0, 19)]), (3, [(0, 29)]), (3, [(0, 35)]), (3, [(0, 67)]), (3, [(0, 38)]), (6, [(0, 97)]), (3, [(0, 106)]), (6, [(0, 97)]), (1, [(0, 21)])]), (11, [(1, [(9, 1)]), (28, [(1, 47)]), (3, [(0, 29)]), (1, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 11)]), (3, [(0, 13)]), (3, [(0, 5)]), (1, [(0, 3)]), (3, [(0, 7)]), (3, [(0, 7)]), (6, [(0, 49)]), (1, [(0, 3)]), (2, [(0, 27)]), (1, [(0, 5)]), (3, [(0, 19)]), (1, [(0, 5)]), (3, [(0, 17)]), (3, [(0, 23)]), (6, [(0, 73)]), (6, [(0, 35)]), (3, [(0, 29)]), (6, [(0, 127)]), (1, [(0, 8)]), (6, [(0, 73)])]), (12, [(1, [(0, 1)]), (2, [(0, 5)]), (2, [(0, 19)]), (2, [(0, 7)]), (3, [(0, 5)]), (3, [(0, 5)]), (1, [(0, 3)]), (1, [(0, 3)]), (3, [(0, 5)]), (3, [(0, 7)]), (3, [(0, 5)]), (6, [(0, 49)]), (1, [(0, 6)]), (3, [(0, 37)]), (1, [(0, 6)]), (3, [(0, 13)]), (3, [(0, 11)]), (3, [(0, 17)]), (3, [(0, 19)]), (2, [(0, 21)]), (1, [(0, 11)]), (1, [(0, 13)]), (1, [(0, 17)]), (6, [(0, 89)]), (3, [(0, 56)])]), (13, [(1, [(10, 1)]), (2, [(0, 5)]), (3, [(0, 22)]), (3, [(0, 14)]), (3, [(0, 11)]), (1, [(0, 3)]), (3, [(0, 13)]), (3, [(0, 5)]), (3, [(0, 7)]), (3, [(0, 7)]), (1, [(0, 3)]), (6, [(0, 59)]), (6, [(0, 31)]), (6, [(0, 101)]), (2, [(0, 15)]), (3, [(0, 23)]), (3, [(0, 19)]), (3, [(0, 23)]), (1, [(0, 9)]), (3, [(0, 44)]), (1, [(0, 8)]), (1, [(0, 12)]), (3, [(0, 62)]), (3, [(0, 29)]), (3, [(0, 46)])]), (14, [(1, [(0, 1)]), (1, [(12, 1)]), (3, [(0, 13)]), (1, [(14, 1)]), (28, [(1, 17)]), (28, [(1, 13)]), (1, [(0, 1)]), (1, [(0, 1)]), (1, [(0, 1)]), (100, [(1, 31), (12, 31)]), (2, [(1, 1)]), (3, [(0, 17)]), (1, [(20, 1)]), (1, [(0, 8)]), (1, [(21, 1)]), (3, [(0, 11)]), (1, [(0, 3)]), (3, [(0, 11)]), (3, [(0, 13)]), (1, [(0, 11)]), (1, [(23, 1)]), (1, [(24, 1)]), (6, [(0, 103)]), (3, [(0, 7)]), (6, [(0, 13)])])]

/-- Projective free-product presentation `PΓ(T) ≅ ℤ/2ℤ * ℤ/mℤ` (Theorem 6.7). -/
abbrev ProjFreeProd (T : HGM.Triple) (m : ℕ) : Prop :=
  HGM.PingPong.IsFreePair (HGM.PingPong.projectiveAction T.system.U)
    (HGM.PingPong.projectiveAction T.system.B) ∧
  Nonempty (Monoid.CoprodI (HGM.PingPong.Factors (Multiplicative (ZMod 2))
    (Multiplicative (ZMod m))) ≃*
    ↥(Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.U) ⊔
      Subgroup.zpowers (HGM.PingPong.projectiveAction T.system.B)))

set_option maxHeartbeats 1600000 in
/-- **Theorem 11.7 (A1.1.1.3.12_B2.30)** — unconditionally kernel-verified (25 walls, `ℤ/2ℤ * ℤ/15ℤ`). -/
theorem thin_A1_1_1_3_12_B2_30 :
    let T := mkCycTriple [3, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 12]) (cycProdZ [30])
      (mkCycTriple_p_map [3, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    ProjFreeProd T 15 :=
  pingpong_case_of_check [3, 12] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 2, 0, -1, 2, 2, -1, 0, 2, 1] [2, 4, 7, 8, 9, 11, 11, 9, 9]
    [[1, -2, -1, -52, 83, -319, -33, 93, -33], [0, 1, -10, 75, -264, 772, -121, -219, 105], [0, 0, 6, -108, 285, -1045, 382, 158, -144], [0, 0, 0, 70, -344, 1052, -550, 10, 95], [0, 0, 0, 0, 183, -859, 578, -178, 1], [0, 0, 0, 0, 0, 380, -499, 299, -97], [0, 0, 0, 0, 0, 0, 233, -313, 152], [0, 0, 0, 0, 0, 0, 0, 140, -127], [0, 0, 0, 0, 0, 0, 0, 0, 47]] [2, -6, -210, -12810, -69540, -88540, -32620, -6580, -376]
    15 1 (by decide) (by decide)
    [[4, -3, 2, -1, 2, 2, 0, -1, 0], [-4, 3, -2, 1, -2, -2, 1, -1, 1], [-3, 2, -1, 0, -1, -2, 1, 0, 0], [-5, 4, -3, 1, -2, -3, 1, 0, 0], [-7, 5, -4, 2, -3, -4, 1, 0, 1], [-4, 3, -3, 1, -1, -3, 1, 0, 1], [-4, 3, -3, 1, -2, -2, 1, 0, 1], [-2, 1, -2, 1, -1, -1, 1, 0, 0], [-1, 0, -1, 0, 0, 0, 0, 0, 0]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[0, -1, -1, 0, 1, 0, 1, -1, -2], [2, 1, 2, 2, -1, -1, -3, 3, 5], [-2, -2, -2, -5, 3, 2, 3, -3, -6], [1, 1, 1, 6, -4, -1, -1, 0, 5], [1, 1, 0, -5, 4, -1, -1, 3, -2], [-2, -3, -1, 3, -3, 3, 3, -5, -2], [2, 4, 1, 0, 1, -4, -4, 6, 4], [-1, -4, 0, -2, 1, 3, 3, -4, -3], [0, 2, 0, 1, -1, -1, -1, 1, 1]] [8, -8, -5, -10, -15, -12, -9, -6, -3]
    walls_A1_1_1_3_12_B2_30 disj_A1_1_1_3_12_B2_30 pb_A1_1_1_3_12_B2_30
    (by decide +kernel) (by decide +kernel)
private def walls_A1_1_1_9_B2_24 : List (List ℤ) := [[-10, -10, -13, -16, -12, 0, 12, 14, 6], [0, -4, -6, -8, -7, -2, 3, 5, 2], [10, -38, -12, -29, -36, -8, -20, -14, -8], [23, -28, -10, -7, -39, -36, -15, -22, -21], [83, -58, -37, -97, -129, -108, -105, -64, -21], [25, -30, -24, -41, -43, -55, -29, -6, 2], [57, -75, -23, -61, -104, -55, -83, -51, -27], [83, -58, -61, -49, -105, -108, -81, -64, -45], [119, -124, -34, -151, -207, -180, -183, -118, -45], [129, -149, -66, -178, -252, -245, -218, -133, -68], [48, -46, -31, -47, -68, -94, -59, -22, -15], [81, -101, -36, -77, -133, -78, -127, -77, -30], [49, -57, -23, -51, -71, -106, -77, -33, -24], [104, -126, -50, -110, -175, -121, -176, -102, -46], [32, -57, -22, -36, -60, -89, -71, -33, -20], [82, -107, -47, -86, -135, -92, -146, -83, -45], [69, -72, -40, -63, -123, -109, -97, -93, -59], [30, -52, -13, -36, -64, -82, -65, -28, -9], [65, -73, -31, -67, -95, -58, -101, -49, -32], [82, -107, -24, -93, -145, -87, -101, -98, -18], [93, -91, -65, -97, -167, -144, -113, -107, -66], [95, -100, -39, -121, -178, -175, -147, -106, -43], [17, -37, -4, -13, -37, -54, -31, -13, 2], [70, -68, -42, -69, -101, -55, -92, -44, -26], [102, -87, -70, -98, -166, -157, -123, -111, -74], [144, -142, -60, -175, -263, -251, -217, -153, -79], [47, -65, -18, -51, -89, -112, -68, -41, -22], [93, -98, -58, -109, -145, -85, -131, -74, -32], [74, -102, -44, -93, -132, -176, -116, -78, -40]]
private def disj_A1_1_1_9_B2_24 : List (ℕ × ℤ × ℤ × List (ℕ × ℤ) × List (ℕ × ℤ)) := [(1, 1, 1, [(0, 1)], [(2, 1)]), (2, 262, 1, [(0, 379)], [(0, 1)]), (3, 262, 1, [(0, 299)], [(0, 1)]), (4, 1, 1, [(0, 1)], [(3, 1)]), (5, 131, 1, [(0, 137)], [(0, 1)]), (6, 131, 1, [(0, 192)], [(0, 1)]), (7, 131, 1, [(0, 247)], [(0, 1)]), (8, 262, 1, [(0, 707)], [(0, 1)]), (9, 262, 1, [(0, 469)], [(0, 1)]), (10, 262, 1, [(0, 389)], [(0, 1)]), (11, 262, 1, [(0, 579)], [(0, 1)]), (12, 131, 1, [(0, 515)], [(0, 1)])]
private def pb_A1_1_1_9_B2_24 : List (ℕ × List (ℤ × List (ℕ × ℤ))) := [(1, [(1, [(2, 1)]), (131, [(0, 54)]), (1, [(6, 1)]), (131, [(0, 167)]), (262, [(0, 309)]), (393, [(0, 1115)]), (1, [(11, 1)]), (262, [(0, 757)]), (131, [(0, 247)]), (393, [(0, 1133)]), (786, [(0, 2885)]), (1, [(13, 1)]), (786, [(0, 2815)]), (1, [(15, 1)]), (786, [(0, 1969)]), (1, [(18, 1)]), (1, [(19, 1)]), (393, [(0, 766)]), (1, [(23, 1)]), (262, [(0, 449)]), (786, [(0, 1387)]), (262, [(0, 539)]), (131, [(0, 287)]), (1, [(27, 1)]), (786, [(0, 1639)]), (786, [(0, 1843)]), (786, [(0, 2729)]), (1, [(0, 1)]), (262, [(0, 1445)])]), (2, [(262, [(0, 379)]), (786, [(0, 671)]), (786, [(0, 2743)]), (131, [(0, 536)]), (262, [(0, 1077)]), (786, [(0, 2891)]), (131, [(0, 625)]), (262, [(0, 1637)]), (131, [(0, 984)]), (262, [(0, 1707)]), (262, [(0, 1107)]), (393, [(0, 1970)]), (786, [(0, 2939)]), (786, [(0, 3503)]), (393, [(0, 731)]), (786, [(0, 2657)]), (262, [(0, 1223)]), (393, [(0, 608)]), (786, [(0, 2587)]), (262, [(0, 3103)]), (786, [(0, 6377)]), (393, [(0, 2354)]), (393, [(0, 1054)]), (393, [(0, 1621)]), (393, [(0, 2948)]), (786, [(0, 6185)]), (786, [(0, 4375)]), (262, [(0, 1635)]), (262, [(0, 2245)])]), (3, [(262, [(0, 299)]), (786, [(0, 569)]), (786, [(0, 3257)]), (131, [(0, 441)]), (262, [(0, 1187)]), (786, [(0, 2131)]), (393, [(0, 2762)]), (262, [(0, 1059)]), (131, [(0, 1193)]), (262, [(0, 1713)]), (262, [(0, 785)]), (393, [(0, 3208)]), (786, [(0, 2183)]), (393, [(0, 3085)]), (786, [(0, 1103)]), (786, [(0, 4693)]), (262, [(0, 901)]), (131, [(0, 258)]), (262, [(0, 1437)]), (786, [(0, 10379)]), (786, [(0, 4571)]), (786, [(0, 4373)]), (393, [(0, 1112)]), (786, [(0, 4741)]), (786, [(0, 3605)]), (262, [(0, 1933)]), (131, [(0, 609)]), (262, [(0, 2165)]), (262, [(0, 1523)])]), (4, [(1, [(3, 1)]), (100, [(0, 13), (3, 37)]), (131, [(0, 183)]), (1, [(7, 1)]), (131, [(0, 515)]), (262, [(0, 309)]), (393, [(0, 1264)]), (1, [(0, 1)]), (262, [(0, 1597)]), (786, [(0, 3745)]), (786, [(0, 797)]), (131, [(0, 534)]), (100, [(0, 79), (16, 73)]), (786, [(0, 3649)]), (1, [(16, 1)]), (786, [(0, 2569)]), (786, [(0, 973)]), (1, [(20, 1)]), (262, [(0, 799)]), (393, [(0, 2254)]), (786, [(0, 1813)]), (262, [(0, 979)]), (1, [(24, 1)]), (786, [(0, 2621)]), (262, [(0, 503)]), (786, [(0, 4033)]), (393, [(0, 496)]), (262, [(0, 1285)]), (131, [(0, 223)])]), (5, [(131, [(0, 137)]), (262, [(0, 129)]), (393, [(0, 584)]), (262, [(0, 459)]), (262, [(0, 739)]), (786, [(0, 2021)]), (131, [(0, 298)]), (262, [(0, 579)]), (262, [(0, 1547)]), (786, [(0, 5555)]), (786, [(0, 2611)]), (786, [(0, 1583)]), (786, [(0, 2915)]), (786, [(0, 2087)]), (786, [(0, 2009)]), (262, [(0, 481)]), (393, [(0, 914)]), (786, [(0, 1957)]), (786, [(0, 1363)]), (262, [(0, 1149)]), (786, [(0, 3047)]), (131, [(0, 662)]), (262, [(0, 581)]), (262, [(0, 411)]), (786, [(0, 2933)]), (786, [(0, 5519)]), (393, [(0, 1757)]), (262, [(0, 659)]), (131, [(0, 840)])]), (6, [(131, [(0, 192)]), (786, [(0, 757)]), (393, [(0, 1339)]), (262, [(0, 1275)]), (262, [(0, 1285)]), (393, [(0, 1565)]), (262, [(0, 1483)]), (262, [(0, 1973)]), (262, [(0, 2251)]), (131, [(0, 1119)]), (2, [(0, 11)]), (786, [(0, 4235)]), (786, [(0, 4045)]), (786, [(0, 4183)]), (786, [(0, 1973)]), (786, [(0, 3277)]), (262, [(0, 1403)]), (786, [(0, 1631)]), (786, [(0, 3581)]), (131, [(0, 1363)]), (786, [(0, 7105)]), (393, [(0, 2614)]), (786, [(0, 2203)]), (786, [(0, 4171)]), (786, [(0, 6953)]), (393, [(0, 3923)]), (786, [(0, 5225)]), (131, [(0, 895)]), (131, [(0, 1217)])]), (7, [(131, [(0, 247)]), (393, [(0, 482)]), (786, [(0, 3559)]), (262, [(0, 1693)]), (262, [(0, 1973)]), (393, [(0, 2122)]), (786, [(0, 6581)]), (262, [(0, 2581)]), (262, [(0, 3357)]), (262, [(0, 3107)]), (131, [(0, 922)]), (786, [(0, 7153)]), (786, [(0, 4765)]), (786, [(0, 6811)]), (786, [(0, 2629)]), (786, [(0, 4739)]), (131, [(0, 925)]), (262, [(0, 999)]), (262, [(0, 1487)]), (393, [(0, 6737)]), (786, [(0, 9415)]), (393, [(0, 4007)]), (786, [(0, 4049)]), (393, [(0, 2827)]), (786, [(0, 8605)]), (131, [(0, 1826)]), (262, [(0, 2437)]), (131, [(0, 1272)]), (262, [(0, 3181)])]), (8, [(262, [(0, 707)]), (262, [(0, 387)]), (262, [(0, 1451)]), (131, [(0, 637)]), (262, [(0, 2243)]), (131, [(0, 665)]), (786, [(0, 7615)]), (262, [(0, 2243)]), (131, [(0, 1789)]), (786, [(0, 10253)]), (393, [(0, 2270)]), (262, [(0, 2889)]), (131, [(0, 614)]), (786, [(0, 9035)]), (786, [(0, 2003)]), (786, [(0, 6899)]), (393, [(0, 2635)]), (786, [(0, 2411)]), (131, [(0, 1022)]), (786, [(0, 13303)]), (393, [(0, 4603)]), (131, [(0, 1302)]), (262, [(0, 921)]), (393, [(0, 3710)]), (262, [(0, 2739)]), (393, [(0, 5512)]), (786, [(0, 5599)]), (131, [(0, 1697)]), (262, [(0, 2555)])]), (9, [(262, [(0, 469)]), (262, [(0, 245)]), (786, [(0, 3473)]), (262, [(0, 1277)]), (131, [(0, 791)]), (786, [(0, 2287)]), (262, [(0, 2103)]), (131, [(0, 871)]), (262, [(0, 2973)]), (786, [(0, 9049)]), (393, [(0, 1543)]), (786, [(0, 6661)]), (393, [(0, 1442)]), (786, [(0, 7069)]), (393, [(0, 884)]), (131, [(0, 898)]), (786, [(0, 5705)]), (786, [(0, 2057)]), (393, [(0, 2266)]), (131, [(0, 1758)]), (393, [(0, 4238)]), (262, [(0, 2321)]), (262, [(0, 743)]), (131, [(0, 847)]), (393, [(0, 3815)]), (393, [(0, 5150)]), (786, [(0, 5009)]), (262, [(0, 2317)]), (262, [(0, 2155)])]), (10, [(262, [(0, 389)]), (393, [(0, 379)]), (786, [(0, 2623)]), (262, [(0, 1355)]), (131, [(0, 680)]), (786, [(0, 2735)]), (262, [(0, 1801)]), (131, [(0, 1128)]), (262, [(0, 2203)]), (262, [(0, 2451)]), (131, [(0, 727)]), (786, [(0, 5575)]), (393, [(0, 1945)]), (393, [(0, 2932)]), (786, [(0, 2239)]), (393, [(0, 2374)]), (131, [(0, 794)]), (786, [(0, 2047)]), (393, [(0, 2273)]), (262, [(0, 2439)]), (393, [(0, 3772)]), (393, [(0, 2564)]), (786, [(0, 2303)]), (786, [(0, 5345)]), (786, [(0, 7393)]), (786, [(0, 8285)]), (393, [(0, 2537)]), (262, [(0, 2075)]), (262, [(0, 2109)])]), (11, [(262, [(0, 579)]), (786, [(0, 1067)]), (393, [(0, 1495)]), (262, [(0, 1963)]), (131, [(0, 969)]), (786, [(0, 4609)]), (786, [(0, 5761)]), (131, [(0, 1721)]), (262, [(0, 2891)]), (131, [(0, 1657)]), (262, [(0, 2179)]), (786, [(0, 6017)]), (393, [(0, 2683)]), (786, [(0, 5825)]), (393, [(0, 1627)]), (393, [(0, 2087)]), (262, [(0, 2357)]), (262, [(0, 1027)]), (131, [(0, 617)]), (786, [(0, 11543)]), (393, [(0, 5830)]), (786, [(0, 8249)]), (786, [(0, 4033)]), (786, [(0, 5329)]), (393, [(0, 5668)]), (262, [(0, 3927)]), (262, [(0, 2627)]), (262, [(0, 2299)]), (131, [(0, 1789)])]), (12, [(131, [(0, 515)]), (131, [(0, 272)]), (262, [(0, 1981)]), (262, [(0, 2365)]), (262, [(0, 2365)]), (262, [(0, 1853)]), (786, [(0, 9791)]), (262, [(0, 3901)]), (262, [(0, 3901)]), (393, [(0, 6134)]), (786, [(0, 7103)]), (262, [(0, 3581)]), (262, [(0, 1917)]), (393, [(0, 5285)]), (393, [(0, 1829)]), (393, [(0, 4229)]), (786, [(0, 8521)]), (393, [(0, 1733)]), (262, [(0, 2429)]), (786, [(0, 17243)]), (786, [(0, 14209)]), (262, [(0, 3161)]), (262, [(0, 1533)]), (786, [(0, 9215)]), (131, [(0, 2174)]), (786, [(0, 13615)]), (786, [(0, 8831)]), (262, [(0, 4029)]), (262, [(0, 4029)])]), (13, [(262, [(0, 579)]), (131, [(0, 170)]), (786, [(0, 4993)]), (131, [(0, 985)]), (262, [(0, 1995)]), (393, [(0, 1381)]), (262, [(0, 3075)]), (262, [(0, 3083)]), (131, [(0, 1673)]), (393, [(0, 4627)]), (786, [(0, 3835)]), (393, [(0, 5179)]), (786, [(0, 2753)]), (393, [(0, 5083)]), (786, [(0, 1487)]), (262, [(0, 2691)]), (786, [(0, 8101)]), (393, [(0, 866)]), (786, [(0, 6721)]), (262, [(0, 5183)]), (786, [(0, 12245)]), (262, [(0, 2533)]), (131, [(0, 449)]), (262, [(0, 2755)]), (786, [(0, 11033)]), (786, [(0, 11405)]), (786, [(0, 5719)]), (131, [(0, 1789)]), (262, [(0, 2395)])]), (14, [(262, [(0, 389)]), (786, [(0, 673)]), (786, [(0, 2633)]), (131, [(0, 616)]), (262, [(0, 1227)]), (786, [(0, 2101)]), (131, [(0, 943)]), (262, [(0, 2203)]), (131, [(0, 936)]), (262, [(0, 2133)]), (262, [(0, 1133)]), (393, [(0, 3310)]), (786, [(0, 2629)]), (786, [(0, 6865)]), (393, [(0, 997)]), (786, [(0, 5599)]), (262, [(0, 1593)]), (393, [(0, 1024)]), (786, [(0, 4517)]), (262, [(0, 2529)]), (786, [(0, 7255)]), (393, [(0, 2254)]), (393, [(0, 1154)]), (393, [(0, 2795)]), (393, [(0, 3388)]), (786, [(0, 7063)]), (786, [(0, 4073)]), (262, [(0, 2205)]), (262, [(0, 1595)])]), (15, [(262, [(0, 469)]), (786, [(0, 775)]), (786, [(0, 2119)]), (131, [(0, 711)]), (262, [(0, 1117)]), (786, [(0, 2861)]), (393, [(0, 1942)]), (262, [(0, 2781)]), (131, [(0, 727)]), (262, [(0, 2127)]), (262, [(0, 1455)]), (393, [(0, 2072)]), (786, [(0, 3385)]), (393, [(0, 2099)]), (786, [(0, 2353)]), (786, [(0, 3563)]), (262, [(0, 1915)]), (131, [(0, 286)]), (262, [(0, 931)]), (786, [(0, 6517)]), (786, [(0, 9061)]), (786, [(0, 4843)]), (393, [(0, 1096)]), (786, [(0, 4091)]), (786, [(0, 9067)]), (262, [(0, 2483)]), (131, [(0, 799)]), (262, [(0, 1675)]), (262, [(0, 2317)])]), (16, [(262, [(0, 707)]), (262, [(0, 381)]), (131, [(0, 713)]), (262, [(0, 2243)]), (131, [(0, 637)]), (262, [(0, 1355)]), (393, [(0, 3440)]), (131, [(0, 1789)]), (262, [(0, 2243)]), (786, [(0, 7775)]), (786, [(0, 5923)]), (131, [(0, 1226)]), (262, [(0, 1617)]), (786, [(0, 6719)]), (786, [(0, 3383)]), (786, [(0, 5687)]), (786, [(0, 7475)]), (786, [(0, 2687)]), (262, [(0, 1569)]), (393, [(0, 6194)]), (786, [(0, 11819)]), (262, [(0, 2093)]), (131, [(0, 674)]), (786, [(0, 6211)]), (262, [(0, 3721)]), (786, [(0, 9215)]), (393, [(0, 3728)]), (262, [(0, 2555)]), (131, [(0, 1697)])]), (17, [(131, [(0, 247)]), (262, [(0, 319)]), (393, [(0, 2104)]), (262, [(0, 1845)]), (262, [(0, 1565)]), (786, [(0, 2971)]), (131, [(0, 1270)]), (262, [(0, 3261)]), (262, [(0, 2293)]), (786, [(0, 5965)]), (786, [(0, 4109)]), (786, [(0, 8977)]), (786, [(0, 2653)]), (786, [(0, 8281)]), (786, [(0, 1447)]), (262, [(0, 2271)]), (393, [(0, 3310)]), (786, [(0, 1307)]), (786, [(0, 5741)]), (262, [(0, 4483)]), (786, [(0, 10585)]), (131, [(0, 874)]), (262, [(0, 891)]), (262, [(0, 2533)]), (786, [(0, 9739)]), (6, [(0, 59)]), (393, [(0, 2467)]), (262, [(0, 3181)]), (131, [(0, 1080)])]), (18, [(131, [(0, 192)]), (786, [(0, 587)]), (393, [(0, 1349)]), (262, [(0, 1029)]), (262, [(0, 1019)]), (393, [(0, 931)]), (262, [(0, 1653)]), (262, [(0, 1867)]), (262, [(0, 1589)]), (131, [(0, 801)]), (262, [(0, 799)]), (786, [(0, 6325)]), (786, [(0, 1523)]), (786, [(0, 6185)]), (786, [(0, 1483)]), (786, [(0, 4979)]), (262, [(0, 1413)]), (786, [(0, 1633)]), (786, [(0, 3523)]), (131, [(0, 1453)]), (786, [(0, 6527)]), (393, [(0, 1994)]), (786, [(0, 2213)]), (786, [(0, 4661)]), (786, [(0, 5719)]), (393, [(0, 2701)]), (786, [(0, 3223)]), (131, [(0, 1025)]), (131, [(0, 703)])]), (19, [(131, [(0, 137)]), (393, [(0, 190)]), (786, [(0, 1817)]), (262, [(0, 611)]), (262, [(0, 331)]), (1, [(9, 1)]), (786, [(0, 2827)]), (262, [(0, 1259)]), (262, [(0, 483)]), (262, [(0, 733)]), (131, [(0, 198)]), (786, [(0, 3407)]), (786, [(0, 803)]), (786, [(0, 3557)]), (786, [(0, 827)]), (786, [(0, 3517)]), (131, [(0, 483)]), (1, [(21, 1)]), (262, [(0, 881)]), (393, [(0, 1711)]), (786, [(0, 4217)]), (393, [(0, 601)]), (1, [(25, 1)]), (393, [(0, 1589)]), (786, [(0, 4067)]), (131, [(0, 382)]), (262, [(0, 379)]), (131, [(0, 648)]), (262, [(0, 659)])]), (20, [(1, [(4, 1)]), (100, [(0, 12), (4, 37)]), (262, [(0, 341)]), (131, [(0, 515)]), (1, [(8, 1)]), (131, [(0, 167)]), (786, [(0, 1793)]), (262, [(0, 1597)]), (1, [(0, 1)]), (786, [(0, 1267)]), (393, [(0, 1090)]), (262, [(0, 631)]), (131, [(0, 314)]), (786, [(0, 1333)]), (786, [(0, 1453)]), (786, [(0, 1357)]), (393, [(0, 1589)]), (786, [(0, 853)]), (131, [(0, 162)]), (786, [(0, 3593)]), (393, [(0, 2213)]), (131, [(0, 234)]), (262, [(0, 551)]), (393, [(0, 706)]), (262, [(0, 1485)]), (393, [(0, 1112)]), (786, [(0, 2849)]), (131, [(0, 223)]), (262, [(0, 1285)])]), (21, [(262, [(0, 299)]), (262, [(0, 203)]), (786, [(0, 1903)]), (262, [(0, 1027)]), (131, [(0, 361)]), (786, [(0, 2705)]), (262, [(0, 1033)]), (131, [(0, 1049)]), (262, [(0, 867)]), (786, [(0, 2471)]), (393, [(0, 1817)]), (786, [(0, 3899)]), (393, [(0, 1342)]), (786, [(0, 3299)]), (393, [(0, 844)]), (131, [(0, 478)]), (786, [(0, 2743)]), (786, [(0, 1207)]), (393, [(0, 1286)]), (131, [(0, 1058)]), (393, [(0, 2578)]), (262, [(0, 751)]), (262, [(0, 729)]), (131, [(0, 625)]), (393, [(0, 2521)]), (393, [(0, 1474)]), (786, [(0, 3439)]), (262, [(0, 1523)]), (262, [(0, 1685)])]), (22, [(262, [(0, 379)]), (393, [(0, 293)]), (786, [(0, 2753)]), (262, [(0, 949)]), (131, [(0, 472)]), (786, [(0, 2257)]), (262, [(0, 1335)]), (131, [(0, 792)]), (262, [(0, 1637)]), (262, [(0, 1389)]), (1, [(0, 3)]), (786, [(0, 4985)]), (393, [(0, 839)]), (393, [(0, 2252)]), (786, [(0, 1217)]), (393, [(0, 1754)]), (131, [(0, 614)]), (786, [(0, 1217)]), (393, [(0, 1279)]), (262, [(0, 3193)]), (393, [(0, 3044)]), (393, [(0, 2044)]), (786, [(0, 2113)]), (786, [(0, 3487)]), (786, [(0, 5279)]), (786, [(0, 4963)]), (393, [(0, 1687)]), (262, [(0, 1765)]), (262, [(0, 1731)])]), (23, [(1, [(5, 1)]), (100, [(0, 13), (5, 28)]), (393, [(0, 1193)]), (262, [(0, 341)]), (131, [(0, 183)]), (1, [(10, 1)]), (786, [(0, 3647)]), (131, [(0, 199)]), (262, [(0, 949)]), (131, [(0, 263)]), (1, [(12, 1)]), (786, [(0, 4543)]), (1, [(14, 1)]), (786, [(0, 4543)]), (1, [(17, 1)]), (393, [(0, 2041)]), (262, [(0, 459)]), (1, [(22, 1)]), (131, [(0, 567)]), (786, [(0, 5353)]), (393, [(0, 986)]), (786, [(0, 967)]), (1, [(26, 1)]), (786, [(0, 3503)]), (393, [(0, 668)]), (262, [(0, 489)]), (1, [(28, 1)]), (262, [(0, 1541)]), (1, [(0, 1)])])]

set_option maxHeartbeats 1600000 in
/-- **Theorem 11.7 (A1.1.1.9_B2.24)** — unconditionally kernel-verified (29 walls, `ℤ/2ℤ * ℤ/24ℤ`). -/
theorem thin_A1_1_1_9_B2_24 :
    let T := mkCycTriple [9] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [9]) (cycProdZ [24])
      (mkCycTriple_p_map [9] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [9] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    ProjFreeProd T 24 :=
  pingpong_case_of_check [9] [24]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 3, 3, 0, -3, -3, 0, 3, 3, 1] [2, 4, 7, 7, 5, 5, 8, 11, 11]
    [[1, -2, -1, -64, 17, 7, 17, 11, -25], [0, 1, -10, 95, -87, 3, -23, -5, 48], [0, 0, 6, -106, 114, -66, 29, -1, -40], [0, 0, 0, 70, -117, 93, -77, 7, 32], [0, 0, 0, 0, 67, -103, 83, -55, 1], [0, 0, 0, 0, 0, 60, -89, 61, -40], [0, 0, 0, 0, 0, 0, 53, -67, 48], [0, 0, 0, 0, 0, 0, 0, 42, -56], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -6, -210, -4690, -4020, -3180, -2226, -1302, -248]
    24 1 (by decide) (by decide)
    [[3, -2, 1, 0, 2, -1, 0, 2, -1], [-3, 1, 0, 0, -2, 1, 0, -1, 0], [-2, 1, 0, -1, -1, 1, 0, -1, 0], [-4, 2, -1, 0, -3, 2, 0, -2, 0], [-5, 2, -1, 0, -3, 2, 0, -3, 1], [-5, 2, -1, 0, -3, 1, 1, -3, 1], [-3, 1, -1, 0, -1, 0, 1, -2, 0], [-2, 1, 0, 0, -1, 0, 1, -2, 0], [0, 0, 0, 0, 0, 0, 1, -1, 0]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[1, 0, 0, 1, 0, 0, 1, -2, 0], [0, -2, -1, 0, 1, 0, -2, 4, 0], [0, 2, 0, -1, 0, 0, 2, -4, 0], [0, -3, 1, 1, 0, 0, -1, 3, 0], [1, 2, -1, -2, 1, 1, -1, 0, 0], [-2, 0, 2, 1, -1, -2, 2, -3, 1], [2, -1, -1, -1, 1, 2, -2, 4, -2], [-1, 2, 1, 1, -1, -2, 2, -4, 2], [0, -1, -1, 0, 0, 1, -1, 2, -1]] [8, -8, -5, -10, -15, -12, -9, -6, -3]
    walls_A1_1_1_9_B2_24 disj_A1_1_1_9_B2_24 pb_A1_1_1_9_B2_24
    (by decide +kernel) (by decide +kernel)
private def walls_A1_1_1_9_B2_20 : List (List ℤ) := [[-3, 1, 1, 4, 7, 4, 1, 0, 0], [-1, -3, 1, 4, 3, -1, -4, -4, -2], [6, -7, -3, -9, -9, -13, -10, -9, -3], [11, -10, -3, -9, -15, -12, -18, -15, -9], [13, -15, -5, -14, -18, -27, -23, -19, -6], [17, -17, -4, -12, -24, -21, -29, -24, -15], [0, -9, 1, -1, -2, -4, -5, -1, -2], [3, -2, -1, -3, -1, -5, -1, 0, -1], [9, -14, -6, -11, -17, -11, -17, -12, -9], [17, -25, -9, -18, -31, -23, -32, -24, -18], [10, -10, -4, -13, -16, -20, -16, -9, -6], [10, -8, -7, -11, -15, -9, -12, -11, -7], [19, -19, -12, -20, -30, -21, -27, -24, -17], [7, -13, -2, -7, -12, -17, -16, -5, -3], [14, -8, -7, -12, -16, -22, -18, -11, -7], [9, -11, -9, -14, -17, -14, -17, -11, -6], [6, -4, -4, -1, -4, -4, -7, -6, 0], [21, -25, -17, -28, -37, -31, -38, -28, -18], [32, -23, -12, -29, -40, -52, -47, -33, -12], [15, -17, -12, -20, -26, -32, -26, -17, -9], [21, -25, -9, -21, -33, -37, -43, -27, -18], [12, -6, -6, -10, -13, -10, -15, -9, -6], [4, -11, -1, -7, -7, -8, -12, -5, -1], [28, -29, -9, -24, -42, -39, -51, -36, -18], [10, -8, -7, -11, -15, -18, -12, -11, -7], [12, -12, -5, -15, -19, -14, -19, -11, -7], [30, -34, -9, -22, -43, -31, -49, -33, -24], [3, -4, 0, 3, -3, -4, -4, -3, -3], [3, -8, -3, -5, -8, -11, -8, -6, -6], [10, -5, -7, -10, -7, -11, -12, -8, -4], [5, -4, -2, -5, -4, 1, -4, -2, -2], [6, -14, -6, -9, -12, -12, -15, -4, 0], [32, -37, -14, -34, -54, -36, -48, -40, -26], [13, -15, -3, -11, -22, -22, -24, -20, -12], [11, -10, -3, -9, -15, -21, -18, -15, -9], [10, -11, -5, -13, -15, -10, -16, -13, -5], [30, -19, -3, -16, -30, -27, -41, -32, -16], [12, -18, -5, -9, -19, -17, -24, -18, -15], [24, -25, -10, -23, -37, -30, -38, -33, -23]]
private def disj_A1_1_1_9_B2_20 : List (ℕ × ℤ × ℤ × List (ℕ × ℤ) × List (ℕ × ℤ)) := [(1, 32, 1, [(0, 55)], [(0, 1)]), (2, 8, 1, [(0, 9)], [(0, 1)]), (3, 1, 1, [(0, 1)], [(2, 1)]), (4, 4, 1, [(0, 11)], [(0, 1)]), (5, 4, 1, [(0, 9)], [(0, 1)]), (6, 4, 1, [(0, 7)], [(0, 1)]), (7, 4, 1, [(0, 17)], [(0, 1)]), (8, 8, 1, [(0, 27)], [(0, 1)]), (9, 32, 1, [(0, 89)], [(0, 1)]), (10, 2, 1, [(0, 11)], [(0, 1)])]
private def pb_A1_1_1_9_B2_20 : List (ℕ × List (ℤ × List (ℕ × ℤ))) := [(1, [(32, [(0, 55)]), (32, [(0, 89)]), (1, [(6, 1)]), (8, [(0, 27)]), (32, [(0, 93)]), (32, [(0, 181)]), (32, [(0, 143)]), (8, [(0, 17)]), (32, [(0, 147)]), (32, [(0, 249)]), (1, [(13, 1)]), (32, [(0, 87)]), (32, [(0, 199)]), (8, [(0, 29)]), (1, [(0, 2)]), (32, [(0, 47)]), (32, [(0, 137)]), (32, [(0, 163)]), (4, [(0, 15)]), (32, [(0, 41)]), (4, [(0, 21)]), (16, [(0, 51)]), (16, [(0, 65)]), (16, [(0, 111)]), (32, [(0, 33)]), (32, [(0, 85)]), (32, [(0, 471)]), (32, [(0, 105)]), (32, [(0, 45)]), (16, [(0, 65)]), (16, [(0, 69)]), (32, [(0, 153)]), (32, [(0, 351)]), (8, [(0, 19)]), (16, [(0, 27)]), (16, [(0, 55)]), (16, [(0, 169)]), (32, [(0, 237)]), (32, [(0, 239)])]), (2, [(8, [(0, 9)]), (32, [(0, 63)]), (32, [(0, 33)]), (2, [(0, 5)]), (32, [(0, 93)]), (32, [(0, 135)]), (16, [(0, 79)]), (32, [(0, 53)]), (32, [(0, 133)]), (32, [(0, 221)]), (8, [(0, 19)]), (32, [(0, 35)]), (32, [(0, 115)]), (32, [(0, 177)]), (16, [(0, 31)]), (8, [(0, 17)]), (2, [(0, 3)]), (32, [(0, 165)]), (8, [(0, 33)]), (16, [(0, 43)]), (32, [(0, 237)]), (16, [(0, 37)]), (4, [(0, 21)]), (32, [(0, 229)]), (1, [(27, 1)]), (16, [(0, 59)]), (32, [(0, 389)]), (16, [(0, 27)]), (32, [(0, 61)]), (32, [(0, 87)]), (32, [(0, 95)]), (8, [(0, 47)]), (16, [(0, 131)]), (16, [(0, 39)]), (32, [(0, 53)]), (16, [(0, 45)]), (32, [(0, 217)]), (32, [(0, 197)]), (8, [(0, 43)])]), (3, [(1, [(2, 1)]), (1, [(4, 1)]), (1, [(7, 1)]), (32, [(0, 113)]), (100, [(0, 43), (2, 48), (7, 98)]), (32, [(0, 171)]), (32, [(0, 39)]), (1, [(10, 1)]), (8, [(0, 29)]), (32, [(0, 203)]), (1, [(14, 1)]), (4, [(0, 11)]), (32, [(0, 183)]), (1, [(18, 1)]), (1, [(19, 1)]), (32, [(0, 47)]), (16, [(0, 23)]), (32, [(0, 151)]), (2, [(0, 3)]), (1, [(24, 1)]), (16, [(0, 59)]), (32, [(0, 75)]), (8, [(0, 13)]), (32, [(0, 211)]), (1, [(28, 1)]), (32, [(0, 93)]), (32, [(0, 343)]), (16, [(0, 17)]), (1, [(34, 1)]), (100, [(0, 71), (2, 79), (10, 9)]), (32, [(0, 83)]), (1, [(0, 1)]), (32, [(0, 347)]), (16, [(0, 49)]), (1, [(0, 1)]), (16, [(0, 53)]), (32, [(0, 265)]), (32, [(0, 153)]), (32, [(0, 235)])]), (4, [(4, [(0, 11)]), (32, [(0, 147)]), (8, [(0, 15)]), (32, [(0, 197)]), (16, [(0, 97)]), (32, [(0, 331)]), (32, [(0, 241)]), (32, [(0, 113)]), (8, [(0, 57)]), (32, [(0, 407)]), (1, [(0, 3)]), (32, [(0, 105)]), (32, [(0, 283)]), (4, [(0, 31)]), (32, [(0, 151)]), (32, [(0, 81)]), (8, [(0, 41)]), (32, [(0, 277)]), (8, [(0, 77)]), (32, [(0, 111)]), (16, [(0, 201)]), (32, [(0, 177)]), (2, [(0, 15)]), (32, [(0, 451)]), (32, [(0, 51)]), (16, [(0, 89)]), (16, [(0, 393)]), (16, [(0, 75)]), (16, [(0, 45)]), (32, [(0, 213)]), (32, [(0, 195)]), (16, [(0, 123)]), (32, [(0, 537)]), (32, [(0, 175)]), (32, [(0, 143)]), (16, [(0, 85)]), (32, [(0, 603)]), (2, [(0, 25)]), (32, [(0, 407)])]), (5, [(4, [(0, 9)]), (8, [(0, 33)]), (32, [(0, 67)]), (32, [(0, 189)]), (16, [(0, 97)]), (4, [(0, 39)]), (8, [(0, 49)]), (8, [(0, 11)]), (8, [(0, 55)]), (16, [(0, 195)]), (4, [(0, 11)]), (8, [(0, 23)]), (16, [(0, 127)]), (32, [(0, 213)]), (16, [(0, 47)]), (32, [(0, 115)]), (4, [(0, 15)]), (16, [(0, 155)]), (4, [(0, 35)]), (32, [(0, 127)]), (32, [(0, 403)]), (8, [(0, 33)]), (8, [(0, 57)]), (32, [(0, 477)]), (1, [(29, 1)]), (2, [(0, 11)]), (32, [(0, 671)]), (32, [(0, 97)]), (16, [(0, 41)]), (16, [(0, 69)]), (8, [(0, 33)]), (4, [(0, 29)]), (32, [(0, 511)]), (8, [(0, 49)]), (16, [(0, 63)]), (8, [(0, 45)]), (32, [(0, 487)]), (32, [(0, 347)]), (16, [(0, 189)])]), (6, [(4, [(0, 7)]), (32, [(0, 109)]), (32, [(0, 79)]), (2, [(0, 13)]), (16, [(0, 105)]), (32, [(0, 335)]), (32, [(0, 153)]), (32, [(0, 69)]), (32, [(0, 175)]), (32, [(0, 333)]), (32, [(0, 87)]), (8, [(0, 25)]), (32, [(0, 253)]), (32, [(0, 159)]), (32, [(0, 115)]), (4, [(0, 7)]), (8, [(0, 31)]), (32, [(0, 225)]), (32, [(0, 341)]), (16, [(0, 37)]), (32, [(0, 337)]), (32, [(0, 145)]), (32, [(0, 183)]), (16, [(0, 229)]), (16, [(0, 23)]), (32, [(0, 165)]), (32, [(0, 653)]), (8, [(0, 25)]), (32, [(0, 49)]), (32, [(0, 153)]), (32, [(0, 147)]), (16, [(0, 67)]), (32, [(0, 521)]), (16, [(0, 103)]), (16, [(0, 77)]), (32, [(0, 181)]), (4, [(0, 77)]), (16, [(0, 155)]), (32, [(0, 399)])]), (7, [(4, [(0, 17)]), (16, [(0, 113)]), (32, [(0, 111)]), (32, [(0, 281)]), (32, [(0, 339)]), (8, [(0, 117)]), (32, [(0, 295)]), (1, [(0, 4)]), (32, [(0, 295)]), (16, [(0, 265)]), (32, [(0, 129)]), (32, [(0, 141)]), (8, [(0, 93)]), (2, [(0, 21)]), (32, [(0, 225)]), (32, [(0, 141)]), (32, [(0, 269)]), (16, [(0, 207)]), (1, [(0, 17)]), (32, [(0, 201)]), (8, [(0, 147)]), (32, [(0, 247)]), (2, [(0, 21)]), (32, [(0, 697)]), (16, [(0, 39)]), (32, [(0, 233)]), (32, [(0, 1025)]), (1, [(0, 6)]), (32, [(0, 109)]), (32, [(0, 315)]), (4, [(0, 29)]), (32, [(0, 357)]), (16, [(0, 345)]), (8, [(0, 65)]), (16, [(0, 109)]), (1, [(0, 8)]), (32, [(0, 861)]), (16, [(0, 261)]), (32, [(0, 543)])]), (8, [(8, [(0, 27)]), (32, [(0, 181)]), (8, [(0, 39)]), (32, [(0, 243)]), (16, [(0, 187)]), (32, [(0, 393)]), (16, [(0, 131)]), (2, [(0, 7)]), (32, [(0, 231)]), (32, [(0, 423)]), (8, [(0, 39)]), (32, [(0, 95)]), (32, [(0, 275)]), (32, [(0, 295)]), (32, [(0, 173)]), (16, [(0, 59)]), (16, [(0, 87)]), (32, [(0, 341)]), (32, [(0, 537)]), (8, [(0, 49)]), (32, [(0, 513)]), (32, [(0, 165)]), (32, [(0, 329)]), (32, [(0, 615)]), (8, [(0, 17)]), (16, [(0, 109)]), (32, [(0, 783)]), (8, [(0, 27)]), (32, [(0, 99)]), (4, [(0, 31)]), (16, [(0, 87)]), (16, [(0, 145)]), (32, [(0, 589)]), (32, [(0, 253)]), (4, [(0, 27)]), (32, [(0, 253)]), (32, [(0, 713)]), (32, [(0, 399)]), (16, [(0, 229)])]), (9, [(32, [(0, 89)]), (16, [(0, 75)]), (32, [(0, 123)]), (32, [(0, 241)]), (16, [(0, 159)]), (16, [(0, 193)]), (32, [(0, 163)]), (32, [(0, 105)]), (8, [(0, 47)]), (16, [(0, 179)]), (32, [(0, 125)]), (16, [(0, 61)]), (16, [(0, 147)]), (32, [(0, 211)]), (16, [(0, 107)]), (16, [(0, 49)]), (16, [(0, 101)]), (8, [(0, 77)]), (4, [(0, 69)]), (16, [(0, 85)]), (32, [(0, 447)]), (2, [(0, 13)]), (16, [(0, 111)]), (32, [(0, 569)]), (32, [(0, 95)]), (32, [(0, 185)]), (16, [(0, 365)]), (4, [(0, 15)]), (16, [(0, 31)]), (16, [(0, 135)]), (32, [(0, 165)]), (8, [(0, 49)]), (32, [(0, 535)]), (16, [(0, 115)]), (16, [(0, 107)]), (4, [(0, 27)]), (32, [(0, 757)]), (32, [(0, 355)]), (32, [(0, 449)])]), (10, [(2, [(0, 11)]), (8, [(0, 69)]), (4, [(0, 25)]), (4, [(0, 37)]), (32, [(0, 505)]), (16, [(0, 247)]), (4, [(0, 45)]), (32, [(0, 199)]), (32, [(0, 295)]), (8, [(0, 135)]), (32, [(0, 185)]), (32, [(0, 137)]), (16, [(0, 191)]), (32, [(0, 399)]), (32, [(0, 291)]), (32, [(0, 147)]), (16, [(0, 155)]), (8, [(0, 111)]), (8, [(0, 183)]), (32, [(0, 291)]), (32, [(0, 653)]), (32, [(0, 243)]), (16, [(0, 205)]), (32, [(0, 739)]), (32, [(0, 137)]), (32, [(0, 233)]), (32, [(0, 1031)]), (4, [(0, 25)]), (32, [(0, 151)]), (32, [(0, 413)]), (32, [(0, 247)]), (16, [(0, 203)]), (32, [(0, 703)]), (1, [(0, 9)]), (4, [(0, 37)]), (4, [(0, 37)]), (32, [(0, 939)]), (8, [(0, 139)]), (16, [(0, 291)])]), (11, [(32, [(0, 89)]), (32, [(0, 151)]), (4, [(0, 21)]), (8, [(0, 45)]), (32, [(0, 387)]), (32, [(0, 299)]), (32, [(0, 193)]), (8, [(0, 31)]), (32, [(0, 141)]), (32, [(0, 279)]), (32, [(0, 177)]), (32, [(0, 57)]), (32, [(0, 185)]), (8, [(0, 67)]), (1, [(0, 7)]), (32, [(0, 97)]), (32, [(0, 151)]), (32, [(0, 269)]), (4, [(0, 75)]), (32, [(0, 247)]), (4, [(0, 57)]), (16, [(0, 69)]), (16, [(0, 127)]), (16, [(0, 249)]), (32, [(0, 111)]), (32, [(0, 155)]), (32, [(0, 537)]), (32, [(0, 87)]), (32, [(0, 99)]), (16, [(0, 127)]), (16, [(0, 51)]), (32, [(0, 231)]), (32, [(0, 369)]), (8, [(0, 53)]), (16, [(0, 117)]), (16, [(0, 89)]), (16, [(0, 287)]), (32, [(0, 291)]), (32, [(0, 337)])]), (12, [(8, [(0, 27)]), (32, [(0, 177)]), (32, [(0, 159)]), (2, [(0, 13)]), (32, [(0, 387)]), (32, [(0, 345)]), (16, [(0, 89)]), (32, [(0, 139)]), (32, [(0, 155)]), (32, [(0, 307)]), (8, [(0, 29)]), (32, [(0, 109)]), (32, [(0, 269)]), (32, [(0, 207)]), (16, [(0, 113)]), (8, [(0, 19)]), (2, [(0, 15)]), (32, [(0, 267)]), (8, [(0, 147)]), (16, [(0, 101)]), (32, [(0, 387)]), (16, [(0, 83)]), (4, [(0, 27)]), (32, [(0, 491)]), (4, [(0, 17)]), (16, [(0, 61)]), (32, [(0, 619)]), (16, [(0, 69)]), (32, [(0, 83)]), (32, [(0, 297)]), (32, [(0, 145)]), (8, [(0, 49)]), (16, [(0, 229)]), (16, [(0, 105)]), (32, [(0, 235)]), (16, [(0, 99)]), (32, [(0, 695)]), (32, [(0, 331)]), (8, [(0, 101)])]), (13, [(4, [(0, 17)]), (32, [(0, 215)]), (32, [(0, 185)]), (32, [(0, 175)]), (16, [(0, 227)]), (32, [(0, 309)]), (32, [(0, 297)]), (32, [(0, 199)]), (8, [(0, 43)]), (32, [(0, 325)]), (32, [(0, 189)]), (4, [(0, 7)]), (32, [(0, 201)]), (8, [(0, 93)]), (32, [(0, 285)]), (32, [(0, 97)]), (16, [(0, 121)]), (32, [(0, 281)]), (1, [(0, 21)]), (32, [(0, 295)]), (16, [(0, 253)]), (32, [(0, 165)]), (8, [(0, 83)]), (32, [(0, 509)]), (32, [(0, 137)]), (32, [(0, 147)]), (32, [(0, 665)]), (16, [(0, 79)]), (4, [(0, 17)]), (32, [(0, 353)]), (32, [(0, 157)]), (1, [(0, 11)]), (32, [(0, 373)]), (16, [(0, 95)]), (1, [(0, 8)]), (16, [(0, 91)]), (32, [(0, 647)]), (32, [(0, 375)]), (32, [(0, 341)])]), (14, [(4, [(0, 7)]), (32, [(0, 93)]), (8, [(0, 33)]), (32, [(0, 91)]), (16, [(0, 143)]), (32, [(0, 149)]), (32, [(0, 95)]), (32, [(0, 79)]), (8, [(0, 15)]), (32, [(0, 121)]), (1, [(0, 3)]), (32, [(0, 39)]), (32, [(0, 101)]), (4, [(0, 17)]), (32, [(0, 137)]), (32, [(0, 63)]), (8, [(0, 31)]), (32, [(0, 155)]), (8, [(0, 103)]), (32, [(0, 177)]), (16, [(0, 111)]), (32, [(0, 63)]), (2, [(0, 9)]), (32, [(0, 269)]), (32, [(0, 93)]), (16, [(0, 31)]), (16, [(0, 111)]), (16, [(0, 21)]), (16, [(0, 27)]), (32, [(0, 171)]), (32, [(0, 45)]), (16, [(0, 69)]), (32, [(0, 183)]), (32, [(0, 113)]), (32, [(0, 145)]), (16, [(0, 59)]), (32, [(0, 309)]), (1, [(0, 4)]), (32, [(0, 169)])]), (15, [(4, [(0, 9)]), (8, [(0, 27)]), (32, [(0, 125)]), (32, [(0, 99)]), (16, [(0, 143)]), (4, [(0, 21)]), (8, [(0, 35)]), (8, [(0, 37)]), (8, [(0, 17)]), (16, [(0, 69)]), (4, [(0, 13)]), (8, [(0, 13)]), (16, [(0, 65)]), (32, [(0, 171)]), (16, [(0, 97)]), (1, [(20, 1)]), (4, [(0, 21)]), (16, [(0, 61)]), (4, [(0, 55)]), (32, [(0, 161)]), (32, [(0, 221)]), (8, [(0, 27)]), (8, [(0, 39)]), (32, [(0, 243)]), (32, [(0, 115)]), (1, [(0, 2)]), (32, [(0, 337)]), (32, [(0, 95)]), (16, [(0, 31)]), (16, [(0, 123)]), (8, [(0, 27)]), (4, [(0, 19)]), (32, [(0, 209)]), (8, [(0, 23)]), (16, [(0, 81)]), (8, [(0, 27)]), (32, [(0, 425)]), (32, [(0, 181)]), (16, [(0, 99)])]), (16, [(4, [(0, 11)]), (32, [(0, 131)]), (32, [(0, 113)]), (2, [(0, 5)]), (16, [(0, 135)]), (32, [(0, 145)]), (32, [(0, 183)]), (32, [(0, 123)]), (32, [(0, 113)]), (32, [(0, 195)]), (32, [(0, 105)]), (8, [(0, 11)]), (32, [(0, 131)]), (32, [(0, 225)]), (32, [(0, 173)]), (4, [(0, 11)]), (8, [(0, 41)]), (32, [(0, 207)]), (32, [(0, 379)]), (16, [(0, 107)]), (32, [(0, 287)]), (32, [(0, 95)]), (32, [(0, 201)]), (16, [(0, 131)]), (16, [(0, 49)]), (32, [(0, 75)]), (32, [(0, 355)]), (8, [(0, 23)]), (32, [(0, 95)]), (32, [(0, 231)]), (32, [(0, 93)]), (16, [(0, 125)]), (32, [(0, 199)]), (16, [(0, 41)]), (16, [(0, 67)]), (32, [(0, 107)]), (4, [(0, 37)]), (16, [(0, 109)]), (32, [(0, 177)])]), (17, [(1, [(3, 1)]), (1, [(5, 1)]), (32, [(0, 81)]), (1, [(8, 1)]), (32, [(0, 141)]), (1, [(9, 1)]), (32, [(0, 41)]), (1, [(0, 2)]), (1, [(11, 1)]), (1, [(12, 1)]), (32, [(0, 63)]), (1, [(15, 1)]), (1, [(17, 1)]), (2, [(0, 3)]), (32, [(0, 63)]), (1, [(21, 1)]), (1, [(23, 1)]), (100, [(0, 46), (3, 15), (11, 19), (15, 13), (21, 99)]), (2, [(0, 11)]), (32, [(0, 87)]), (8, [(0, 9)]), (1, [(25, 1)]), (2, [(0, 3)]), (1, [(26, 1)]), (16, [(0, 33)]), (1, [(30, 1)]), (1, [(32, 1)]), (1, [(33, 1)]), (32, [(0, 35)]), (32, [(0, 69)]), (1, [(35, 1)]), (1, [(36, 1)]), (100, [(0, 85), (8, 47), (11, 78), (15, 42)]), (1, [(37, 1)]), (16, [(0, 35)]), (1, [(0, 1)]), (32, [(0, 51)]), (1, [(38, 1)]), (32, [(0, 33)])]), (18, [(8, [(0, 9)]), (32, [(0, 59)]), (8, [(0, 9)]), (32, [(0, 45)]), (16, [(0, 53)]), (32, [(0, 87)]), (16, [(0, 37)]), (2, [(0, 5)]), (32, [(0, 57)]), (32, [(0, 105)]), (8, [(0, 9)]), (32, [(0, 49)]), (32, [(0, 109)]), (32, [(0, 89)]), (32, [(0, 115)]), (1, [(22, 1)]), (16, [(0, 57)]), (32, [(0, 91)]), (32, [(0, 183)]), (8, [(0, 23)]), (32, [(0, 111)]), (32, [(0, 75)]), (32, [(0, 55)]), (32, [(0, 105)]), (8, [(0, 19)]), (1, [(31, 1)]), (32, [(0, 225)]), (8, [(0, 21)]), (32, [(0, 45)]), (4, [(0, 17)]), (16, [(0, 33)]), (16, [(0, 47)]), (32, [(0, 131)]), (32, [(0, 35)]), (4, [(0, 9)]), (32, [(0, 35)]), (32, [(0, 199)]), (32, [(0, 129)]), (16, [(0, 59)])]), (19, [(32, [(0, 55)]), (16, [(0, 45)]), (32, [(0, 69)]), (32, [(0, 47)]), (16, [(0, 81)]), (16, [(0, 47)]), (32, [(0, 173)]), (32, [(0, 87)]), (8, [(0, 25)]), (16, [(0, 85)]), (32, [(0, 67)]), (1, [(16, 1)]), (16, [(0, 45)]), (32, [(0, 173)]), (16, [(0, 37)]), (16, [(0, 23)]), (16, [(0, 43)]), (8, [(0, 31)]), (4, [(0, 21)]), (16, [(0, 59)]), (32, [(0, 177)]), (1, [(0, 1)]), (16, [(0, 81)]), (32, [(0, 151)]), (32, [(0, 49)]), (32, [(0, 55)]), (16, [(0, 139)]), (4, [(0, 9)]), (16, [(0, 41)]), (16, [(0, 57)]), (32, [(0, 75)]), (8, [(0, 47)]), (32, [(0, 185)]), (16, [(0, 29)]), (16, [(0, 37)]), (4, [(0, 9)]), (32, [(0, 155)]), (32, [(0, 173)]), (32, [(0, 127)])])]

set_option maxHeartbeats 1600000 in
/-- **Theorem 11.7 (A1.1.1.9_B2.20)** — unconditionally kernel-verified (39 walls, `ℤ/2ℤ * ℤ/20ℤ`). -/
theorem thin_A1_1_1_9_B2_20 :
    let T := mkCycTriple [9] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [9]) (cycProdZ [20])
      (mkCycTriple_p_map [9] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [9] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    ProjFreeProd T 20 :=
  pingpong_case_of_check [9] [20]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 3, 3, 0, -3, -3, 0, 3, 3, 1] [2, 4, 8, 11, 11, 8, 5, 5, 8]
    [[1, -2, 0, -5, -36, -104, 67, 53, -17], [0, 1, -2, 10, 17, 68, -165, -39, 40], [0, 0, 1, -12, 50, -35, 95, -59, -15], [0, 0, 0, 6, -102, 102, -42, 42, -24], [0, 0, 0, 0, 66, -206, 109, 11, 7], [0, 0, 0, 0, 0, 170, -207, 3, 16], [0, 0, 0, 0, 0, 0, 137, -101, 9], [0, 0, 0, 0, 0, 0, 0, 84, -48], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -6, -6, -66, -5610, -23290, -11508, -2604, -248]
    20 3 (by decide) (by decide)
    [[3, -2, 2, -1, 0, 1, 2, -1, 0], [-4, 2, -1, 0, 0, -1, -2, 0, 1], [-2, 1, -1, 1, -1, 0, -1, 0, 0], [-2, 1, -1, 1, -1, -1, 0, 0, 0], [-3, 2, -2, 1, -1, -1, -1, 0, 1], [-4, 2, -2, 1, -1, -1, -2, 1, 1], [-6, 3, -3, 1, 0, -2, -3, 1, 1], [-3, 1, -2, 1, 0, -1, -1, 0, 1], [-2, 1, -1, 1, 0, -1, -1, 0, 1]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[0, -1, 0, 1, -1, 0, 0, 0, 2], [0, 0, 0, -3, 2, 0, 1, 0, -3], [1, 0, 1, 2, -1, -1, 1, 0, 0], [0, 1, -1, 0, -1, 2, -2, 0, 2], [-1, -1, 0, 1, 0, -1, 1, -1, 0], [1, 0, 1, -3, 2, 0, 0, 1, -1], [0, 1, -1, 2, -1, -1, 1, 0, -2], [1, -1, 0, 1, -1, 2, -1, -1, 4], [-1, 0, 0, -1, 1, -1, 0, 1, -2]] [8, -8, -3, -6, -9, -12, -15, -10, -5]
    walls_A1_1_1_9_B2_20 disj_A1_1_1_9_B2_20 pb_A1_1_1_9_B2_20
    (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 800000 in
private def walls_A1_1_1_7_B2_30 : List (List ℤ) := [[3, 3, -1, 3, 4, 0, -4, -3, -1], [1, -2, -1, 1, 1, -2, -4, -4, -1], [5, -8, -4, -4, -7, -8, -12, -6, -1], [21, -15, -9, -18, -30, -26, -32, -20, -11], [20, -26, -14, -20, -32, -36, -42, -25, -6], [17, -12, -10, -20, -22, -29, -25, -18, -10], [9, -14, -13, -12, -11, -15, -19, -12, -5], [19, -17, -5, -14, -27, -25, -32, -21, -11], [13, -14, -7, -17, -20, -26, -23, -16, -10], [20, -19, -7, -16, -31, -27, -33, -24, -14], [16, -19, -13, -19, -25, -29, -29, -19, -1], [19, -16, -14, -22, -30, -24, -29, -21, -8], [31, -43, -20, -37, -51, -51, -68, -42, -19], [18, -13, -13, -18, -26, -31, -24, -16, -11], [41, -35, -18, -46, -53, -68, -64, -43, -31], [28, -30, -16, -29, -47, -40, -49, -33, -13], [14, -14, -10, -14, -20, -27, -21, -14, -11], [26, -28, -14, -29, -43, -37, -46, -31, -11], [44, -40, -16, -44, -62, -78, -74, -55, -34], [15, -4, -5, -10, -14, -9, -14, -12, -5], [16, -8, -8, -13, -18, -24, -19, -8, -3], [11, -8, -9, -8, -7, -7, -14, -5, 1], [29, -23, -12, -25, -42, -33, -41, -32, -13], [16, -13, -9, -17, -20, -28, -21, -10, -6], [28, -22, -11, -20, -38, -29, -39, -30, -12], [19, -18, -13, -16, -27, -32, -32, -16, -3], [16, -8, -8, -13, -18, -13, -19, -8, -3], [22, -30, -9, -19, -29, -29, -47, -27, -10], [16, -27, -17, -22, -24, -33, -38, -26, -17], [17, -6, -6, -12, -17, -23, -17, -14, -6], [27, -19, -11, -23, -36, -28, -36, -22, -6], [15, -8, -7, -13, -17, -22, -14, -11, -7], [32, -25, -13, -30, -47, -37, -45, -27, -10], [16, -11, -12, -16, -23, -17, -21, -14, -10], [27, -42, -16, -32, -43, -47, -63, -34, -14], [19, -16, -14, -22, -30, -35, -29, -21, -8], [20, -21, -20, -26, -29, -29, -35, -20, -8], [24, -16, -13, -19, -33, -25, -30, -19, -9], [12, -10, -10, -15, -19, -21, -16, -10, -3], [22, -17, -15, -20, -32, -24, -29, -20, -8], [17, -12, -10, -20, -22, -18, -25, -18, -10], [20, -36, -13, -23, -33, -37, -52, -34, -16], [30, -36, -10, -25, -48, -55, -62, -41, -21], [23, -29, -12, -29, -31, -40, -47, -35, -24], [23, -17, -10, -20, -33, -40, -35, -22, -12], [23, -16, -13, -25, -33, -28, -32, -21, -11], [10, -13, -4, -13, -14, -18, -20, -14, -11], [13, -7, -4, -10, -17, -19, -17, -11, -6], [23, -13, -9, -21, -29, -24, -29, -20, -11], [20, -23, -15, -23, -26, -38, -34, -24, -19], [10, -16, -5, -12, -20, -21, -23, -15, -4], [9, -6, -8, -11, -9, -11, -12, -7, -3], [20, -20, -6, -13, -30, -28, -34, -26, -11], [21, -14, -11, -22, -26, -31, -29, -21, -15], [33, -32, -13, -31, -53, -47, -55, -36, -13], [32, -28, -16, -27, -49, -41, -48, -35, -12], [33, -22, -12, -28, -46, -39, -44, -30, -11]]
private def disj_A1_1_1_7_B2_30 : List (ℕ × ℤ × ℤ × List (ℕ × ℤ) × List (ℕ × ℤ)) := [(1, 1, 1, [(0, 1)], [(4, 1)]), (2, 1, 1, [(0, 1)], [(3, 1)]), (3, 74, 1, [(0, 123)], [(0, 1)]), (4, 74, 1, [(0, 89)], [(0, 1)]), (5, 74, 1, [(0, 229)], [(0, 1)]), (6, 37, 1, [(0, 117)], [(0, 1)]), (7, 74, 1, [(0, 233)], [(0, 1)])]
set_option maxHeartbeats 800000 in
private def pb_A1_1_1_7_B2_30 : List (ℕ × List (ℤ × List (ℕ × ℤ))) := [(1, [(1, [(4, 1)]), (74, [(0, 77)]), (74, [(0, 121)]), (1, [(10, 1)]), (37, [(0, 130)]), (74, [(0, 115)]), (37, [(0, 165)]), (37, [(0, 27)]), (74, [(0, 99)]), (74, [(0, 51)]), (74, [(0, 235)]), (74, [(0, 115)]), (37, [(0, 189)]), (74, [(0, 117)]), (37, [(0, 150)]), (37, [(0, 80)]), (74, [(0, 167)]), (74, [(0, 153)]), (37, [(0, 98)]), (1, [(25, 1)]), (74, [(0, 105)]), (74, [(0, 293)]), (37, [(0, 53)]), (37, [(0, 88)]), (74, [(0, 147)]), (74, [(0, 205)]), (74, [(0, 105)]), (37, [(0, 174)]), (74, [(0, 419)]), (1, [(0, 1)]), (74, [(0, 129)]), (2, [(0, 3)]), (74, [(0, 101)]), (74, [(0, 101)]), (37, [(0, 215)]), (74, [(0, 115)]), (74, [(0, 323)]), (74, [(0, 121)]), (74, [(0, 101)]), (37, [(0, 82)]), (74, [(0, 115)]), (74, [(0, 385)]), (1, [(0, 2)]), (74, [(0, 315)]), (20, [(0, 14), (50, 33)]), (74, [(0, 89)]), (74, [(0, 119)]), (1, [(50, 1)]), (74, [(0, 63)]), (74, [(0, 345)]), (74, [(0, 75)]), (74, [(0, 157)]), (37, [(0, 41)]), (74, [(0, 133)]), (37, [(0, 49)]), (74, [(0, 151)]), (37, [(0, 30)])]), (2, [(1, [(3, 1)]), (1, [(7, 1)]), (1, [(9, 1)]), (1, [(11, 1)]), (74, [(0, 75)]), (74, [(0, 195)]), (74, [(0, 115)]), (1, [(15, 1)]), (37, [(0, 77)]), (1, [(17, 1)]), (74, [(0, 115)]), (1, [(19, 1)]), (37, [(0, 51)]), (37, [(0, 80)]), (37, [(0, 223)]), (1, [(22, 1)]), (74, [(0, 167)]), (1, [(24, 1)]), (74, [(0, 389)]), (1, [(26, 1)]), (37, [(0, 71)]), (100, [(0, 59), (3, 79)]), (1, [(30, 1)]), (74, [(0, 203)]), (1, [(32, 1)]), (37, [(0, 47)]), (1, [(33, 1)]), (100, [(0, 33), (3, 84)]), (37, [(0, 103)]), (74, [(0, 167)]), (1, [(37, 1)]), (74, [(0, 177)]), (1, [(39, 1)]), (1, [(40, 1)]), (74, [(0, 123)]), (37, [(0, 78)]), (37, [(0, 62)]), (1, [(45, 1)]), (74, [(0, 105)]), (1, [(48, 1)]), (1, [(0, 1)]), (74, [(0, 93)]), (37, [(0, 52)]), (37, [(0, 129)]), (74, [(0, 153)]), (74, [(0, 77)]), (74, [(0, 119)]), (74, [(0, 69)]), (74, [(0, 73)]), (74, [(0, 291)]), (1, [(52, 1)]), (37, [(0, 51)]), (1, [(54, 1)]), (37, [(0, 100)]), (1, [(55, 1)]), (1, [(56, 1)]), (74, [(0, 57)])]), (3, [(74, [(0, 123)]), (37, [(0, 77)]), (74, [(0, 173)]), (1, [(12, 1)]), (74, [(0, 433)]), (37, [(0, 129)]), (37, [(0, 218)]), (37, [(0, 80)]), (37, [(0, 121)]), (74, [(0, 151)]), (37, [(0, 189)]), (37, [(0, 51)]), (37, [(0, 282)]), (74, [(0, 233)]), (74, [(0, 685)]), (37, [(0, 115)]), (37, [(0, 168)]), (74, [(0, 221)]), (74, [(0, 693)]), (1, [(27, 1)]), (37, [(0, 101)]), (2, [(0, 9)]), (74, [(0, 191)]), (37, [(0, 163)]), (74, [(0, 251)]), (74, [(0, 335)]), (1, [(34, 1)]), (37, [(0, 271)]), (74, [(0, 661)]), (74, [(0, 243)]), (74, [(0, 151)]), (2, [(0, 7)]), (37, [(0, 54)]), (1, [(41, 1)]), (74, [(0, 655)]), (74, [(0, 245)]), (74, [(0, 355)]), (74, [(0, 119)]), (37, [(0, 75)]), (74, [(0, 161)]), (74, [(0, 115)]), (74, [(0, 645)]), (37, [(0, 241)]), (74, [(0, 615)]), (74, [(0, 233)]), (74, [(0, 83)]), (74, [(0, 249)]), (74, [(0, 73)]), (74, [(0, 87)]), (74, [(0, 635)]), (37, [(0, 87)]), (37, [(0, 96)]), (37, [(0, 127)]), (37, [(0, 139)]), (74, [(0, 217)]), (37, [(0, 130)]), (74, [(0, 133)])]), (4, [(74, [(0, 89)]), (37, [(0, 63)]), (37, [(0, 71)]), (37, [(0, 43)]), (74, [(0, 347)]), (37, [(0, 162)]), (74, [(0, 389)]), (74, [(0, 203)]), (37, [(0, 164)]), (74, [(0, 173)]), (74, [(0, 295)]), (74, [(0, 75)]), (37, [(0, 326)]), (74, [(0, 189)]), (74, [(0, 1005)]), (74, [(0, 205)]), (37, [(0, 163)]), (37, [(0, 125)]), (74, [(0, 909)]), (37, [(0, 50)]), (37, [(0, 96)]), (74, [(0, 311)]), (74, [(0, 193)]), (74, [(0, 377)]), (74, [(0, 215)]), (37, [(0, 110)]), (37, [(0, 41)]), (37, [(0, 315)]), (74, [(0, 697)]), (37, [(0, 121)]), (74, [(0, 171)]), (74, [(0, 277)]), (37, [(0, 83)]), (1, [(42, 1)]), (37, [(0, 389)]), (2, [(0, 5)]), (2, [(0, 9)]), (37, [(0, 33)]), (2, [(0, 3)]), (74, [(0, 81)]), (37, [(0, 107)]), (37, [(0, 354)]), (37, [(0, 258)]), (74, [(0, 853)]), (37, [(0, 114)]), (74, [(0, 141)]), (74, [(0, 387)]), (74, [(0, 87)]), (74, [(0, 177)]), (74, [(0, 713)]), (37, [(0, 84)]), (74, [(0, 215)]), (74, [(0, 213)]), (37, [(0, 189)]), (74, [(0, 235)]), (74, [(0, 163)]), (37, [(0, 78)])]), (5, [(74, [(0, 229)]), (74, [(0, 217)]), (74, [(0, 255)]), (74, [(0, 217)]), (37, [(0, 288)]), (37, [(0, 186)]), (74, [(0, 631)]), (37, [(0, 175)]), (74, [(0, 341)]), (37, [(0, 165)]), (74, [(0, 443)]), (74, [(0, 219)]), (37, [(0, 482)]), (37, [(0, 141)]), (74, [(0, 1139)]), (37, [(0, 209)]), (74, [(0, 433)]), (37, [(0, 208)]), (37, [(0, 531)]), (37, [(0, 130)]), (37, [(0, 131)]), (37, [(0, 288)]), (74, [(0, 429)]), (74, [(0, 429)]), (37, [(0, 265)]), (74, [(0, 405)]), (74, [(0, 229)]), (37, [(0, 486)]), (37, [(0, 490)]), (37, [(0, 169)]), (37, [(0, 187)]), (74, [(0, 349)]), (37, [(0, 166)]), (37, [(0, 102)]), (37, [(0, 534)]), (37, [(0, 126)]), (37, [(0, 284)]), (37, [(0, 147)]), (37, [(0, 73)]), (74, [(0, 319)]), (74, [(0, 339)]), (74, [(0, 1027)]), (37, [(0, 364)]), (74, [(0, 1055)]), (74, [(0, 295)]), (74, [(0, 253)]), (74, [(0, 439)]), (37, [(0, 60)]), (37, [(0, 154)]), (74, [(0, 921)]), (37, [(0, 105)]), (37, [(0, 159)]), (74, [(0, 421)]), (74, [(0, 483)]), (2, [(0, 11)]), (74, [(0, 447)]), (37, [(0, 165)])]), (6, [(37, [(0, 117)]), (74, [(0, 213)]), (74, [(0, 275)]), (74, [(0, 277)]), (74, [(0, 685)]), (37, [(0, 236)]), (74, [(0, 587)]), (74, [(0, 435)]), (74, [(0, 435)]), (37, [(0, 179)]), (37, [(0, 270)]), (37, [(0, 110)]), (37, [(0, 554)]), (37, [(0, 144)]), (37, [(0, 698)]), (74, [(0, 479)]), (74, [(0, 437)]), (74, [(0, 521)]), (74, [(0, 1337)]), (37, [(0, 135)]), (37, [(0, 186)]), (74, [(0, 585)]), (74, [(0, 469)]), (74, [(0, 541)]), (37, [(0, 269)]), (74, [(0, 499)]), (74, [(0, 273)]), (74, [(0, 1113)]), (37, [(0, 482)]), (37, [(0, 210)]), (37, [(0, 239)]), (37, [(0, 194)]), (74, [(0, 463)]), (37, [(0, 69)]), (37, [(0, 639)]), (74, [(0, 319)]), (37, [(0, 290)]), (74, [(0, 275)]), (37, [(0, 91)]), (74, [(0, 271)]), (74, [(0, 373)]), (74, [(0, 1115)]), (74, [(0, 921)]), (37, [(0, 585)]), (74, [(0, 427)]), (37, [(0, 153)]), (74, [(0, 507)]), (74, [(0, 195)]), (37, [(0, 188)]), (74, [(0, 939)]), (74, [(0, 299)]), (74, [(0, 339)]), (74, [(0, 469)]), (37, [(0, 275)]), (74, [(0, 573)]), (37, [(0, 242)]), (37, [(0, 231)])]), (7, [(74, [(0, 233)]), (74, [(0, 235)]), (37, [(0, 150)]), (37, [(0, 138)]), (74, [(0, 685)]), (37, [(0, 166)]), (37, [(0, 291)]), (37, [(0, 241)]), (37, [(0, 172)]), (74, [(0, 439)]), (74, [(0, 475)]), (37, [(0, 95)]), (37, [(0, 546)]), (37, [(0, 120)]), (37, [(0, 577)]), (37, [(0, 258)]), (37, [(0, 212)]), (74, [(0, 505)]), (74, [(0, 1189)]), (37, [(0, 133)]), (74, [(0, 279)]), (74, [(0, 579)]), (37, [(0, 263)]), (37, [(0, 217)]), (37, [(0, 329)]), (74, [(0, 477)]), (37, [(0, 123)]), (74, [(0, 1173)]), (37, [(0, 477)]), (37, [(0, 175)]), (74, [(0, 471)]), (37, [(0, 168)]), (37, [(0, 223)]), (37, [(0, 78)]), (37, [(0, 625)]), (74, [(0, 223)]), (37, [(0, 249)]), (37, [(0, 166)]), (37, [(0, 55)]), (37, [(0, 161)]), (74, [(0, 299)]), (37, [(0, 588)]), (74, [(0, 977)]), (74, [(0, 1081)]), (37, [(0, 180)]), (37, [(0, 117)]), (37, [(0, 231)]), (37, [(0, 80)]), (37, [(0, 164)]), (74, [(0, 887)]), (74, [(0, 299)]), (37, [(0, 132)]), (74, [(0, 583)]), (74, [(0, 447)]), (37, [(0, 294)]), (37, [(0, 285)]), (74, [(0, 443)])]), (8, [(74, [(0, 233)]), (37, [(0, 114)]), (37, [(0, 178)]), (74, [(0, 341)]), (37, [(0, 396)]), (74, [(0, 393)]), (74, [(0, 679)]), (74, [(0, 541)]), (37, [(0, 207)]), (37, [(0, 224)]), (74, [(0, 541)]), (37, [(0, 120)]), (74, [(0, 1391)]), (37, [(0, 106)]), (37, [(0, 704)]), (37, [(0, 301)]), (37, [(0, 210)]), (74, [(0, 635)]), (37, [(0, 642)]), (37, [(0, 144)]), (74, [(0, 339)]), (74, [(0, 729)]), (37, [(0, 271)]), (37, [(0, 266)]), (74, [(0, 659)]), (37, [(0, 270)]), (37, [(0, 186)]), (37, [(0, 722)]), (37, [(0, 551)]), (37, [(0, 156)]), (1, [(0, 8)]), (37, [(0, 157)]), (37, [(0, 298)]), (37, [(0, 94)]), (37, [(0, 813)]), (74, [(0, 207)]), (37, [(0, 338)]), (74, [(0, 357)]), (74, [(0, 125)]), (37, [(0, 169)]), (37, [(0, 213)]), (37, [(0, 697)]), (37, [(0, 527)]), (74, [(0, 1297)]), (74, [(0, 365)]), (37, [(0, 168)]), (74, [(0, 573)]), (37, [(0, 80)]), (37, [(0, 209)]), (74, [(0, 975)]), (74, [(0, 347)]), (74, [(0, 353)]), (74, [(0, 549)]), (37, [(0, 258)]), (74, [(0, 689)]), (37, [(0, 279)]), (37, [(0, 251)])]), (9, [(37, [(0, 117)]), (74, [(0, 181)]), (74, [(0, 275)]), (74, [(0, 371)]), (74, [(0, 599)]), (74, [(0, 273)]), (74, [(0, 503)]), (37, [(0, 252)]), (74, [(0, 271)]), (37, [(0, 232)]), (74, [(0, 349)]), (37, [(0, 122)]), (74, [(0, 1055)]), (37, [(0, 110)]), (37, [(0, 514)]), (74, [(0, 545)]), (37, [(0, 173)]), (74, [(0, 515)]), (74, [(0, 997)]), (74, [(0, 315)]), (37, [(0, 133)]), (37, [(0, 285)]), (74, [(0, 549)]), (37, [(0, 179)]), (37, [(0, 338)]), (74, [(0, 435)]), (37, [(0, 177)]), (74, [(0, 1109)]), (37, [(0, 408)]), (74, [(0, 273)]), (74, [(0, 535)]), (37, [(0, 128)]), (74, [(0, 545)]), (37, [(0, 131)]), (74, [(0, 1163)]), (37, [(0, 78)]), (37, [(0, 258)]), (74, [(0, 429)]), (37, [(0, 39)]), (37, [(0, 193)]), (74, [(0, 361)]), (37, [(0, 521)]), (74, [(0, 877)]), (37, [(0, 472)]), (74, [(0, 329)]), (37, [(0, 161)]), (37, [(0, 203)]), (37, [(0, 83)]), (2, [(0, 11)]), (37, [(0, 367)]), (74, [(0, 233)]), (37, [(0, 127)]), (37, [(0, 267)]), (37, [(0, 213)]), (74, [(0, 603)]), (74, [(0, 577)]), (74, [(0, 499)])]), (10, [(74, [(0, 229)]), (37, [(0, 100)]), (37, [(0, 175)]), (74, [(0, 387)]), (74, [(0, 829)]), (37, [(0, 164)]), (37, [(0, 291)]), (37, [(0, 269)]), (2, [(0, 9)]), (37, [(0, 224)]), (37, [(0, 277)]), (37, [(0, 141)]), (74, [(0, 1305)]), (74, [(0, 219)]), (37, [(0, 553)]), (74, [(0, 655)]), (74, [(0, 351)]), (37, [(0, 326)]), (74, [(0, 1091)]), (74, [(0, 255)]), (74, [(0, 349)]), (74, [(0, 647)]), (37, [(0, 274)]), (74, [(0, 447)]), (37, [(0, 329)]), (74, [(0, 613)]), (37, [(0, 191)]), (74, [(0, 1307)]), (74, [(0, 909)]), (74, [(0, 273)]), (37, [(0, 306)]), (74, [(0, 233)]), (74, [(0, 631)]), (74, [(0, 201)]), (74, [(0, 1487)]), (74, [(0, 249)]), (74, [(0, 645)]), (74, [(0, 405)]), (74, [(0, 145)]), (37, [(0, 190)]), (74, [(0, 361)]), (37, [(0, 621)]), (74, [(0, 1047)]), (74, [(0, 1007)]), (74, [(0, 405)]), (74, [(0, 339)]), (37, [(0, 215)]), (74, [(0, 181)]), (74, [(0, 385)]), (74, [(0, 753)]), (74, [(0, 363)]), (74, [(0, 293)]), (74, [(0, 565)]), (37, [(0, 206)]), (74, [(0, 753)]), (37, [(0, 319)]), (37, [(0, 276)])]), (11, [(74, [(0, 89)]), (37, [(0, 47)]), (37, [(0, 90)]), (37, [(0, 131)]), (74, [(0, 399)]), (74, [(0, 85)]), (74, [(0, 235)]), (74, [(0, 375)]), (37, [(0, 69)]), (74, [(0, 359)]), (2, [(0, 5)]), (74, [(0, 145)]), (37, [(0, 361)]), (74, [(0, 75)]), (37, [(0, 256)]), (74, [(0, 417)]), (37, [(0, 82)]), (37, [(0, 191)]), (74, [(0, 579)]), (37, [(0, 76)]), (74, [(0, 99)]), (37, [(0, 137)]), (74, [(0, 385)]), (74, [(0, 147)]), (74, [(0, 467)]), (37, [(0, 128)]), (37, [(0, 99)]), (74, [(0, 747)]), (74, [(0, 441)]), (37, [(0, 41)]), (74, [(0, 353)]), (74, [(0, 77)]), (37, [(0, 198)]), (74, [(0, 145)]), (37, [(0, 394)]), (1, [(43, 1)]), (74, [(0, 249)]), (37, [(0, 138)]), (1, [(46, 1)]), (74, [(0, 237)]), (37, [(0, 92)]), (37, [(0, 354)]), (74, [(0, 659)]), (74, [(0, 531)]), (37, [(0, 96)]), (74, [(0, 181)]), (37, [(0, 119)]), (37, [(0, 48)]), (74, [(0, 233)]), (37, [(0, 174)]), (37, [(0, 101)]), (37, [(0, 40)]), (74, [(0, 409)]), (74, [(0, 181)]), (2, [(0, 13)]), (74, [(0, 421)]), (37, [(0, 171)])]), (12, [(74, [(0, 123)]), (74, [(0, 125)]), (37, [(0, 133)]), (74, [(0, 279)]), (37, [(0, 292)]), (74, [(0, 145)]), (74, [(0, 455)]), (74, [(0, 365)]), (37, [(0, 87)]), (74, [(0, 317)]), (1, [(0, 5)]), (74, [(0, 255)]), (37, [(0, 507)]), (37, [(0, 40)]), (37, [(0, 304)]), (74, [(0, 523)]), (74, [(0, 177)]), (74, [(0, 515)]), (37, [(0, 267)]), (74, [(0, 179)]), (74, [(0, 155)]), (74, [(0, 503)]), (37, [(0, 204)]), (74, [(0, 227)]), (74, [(0, 491)]), (74, [(0, 389)]), (74, [(0, 309)]), (74, [(0, 987)]), (37, [(0, 332)]), (12, [(1, 25)]), (37, [(0, 231)]), (74, [(0, 63)]), (74, [(0, 487)]), (37, [(0, 100)]), (74, [(0, 1123)]), (74, [(0, 101)]), (37, [(0, 265)]), (37, [(0, 162)]), (74, [(0, 73)]), (74, [(0, 329)]), (74, [(0, 299)]), (74, [(0, 939)]), (74, [(0, 647)]), (74, [(0, 677)]), (74, [(0, 159)]), (74, [(0, 265)]), (74, [(0, 283)]), (74, [(0, 59)]), (74, [(0, 271)]), (37, [(0, 227)]), (74, [(0, 251)]), (37, [(0, 105)]), (74, [(0, 369)]), (74, [(0, 217)]), (74, [(0, 535)]), (37, [(0, 234)]), (37, [(0, 182)])]), (13, [(1, [(5, 1)]), (1, [(8, 1)]), (74, [(0, 47)]), (37, [(0, 87)]), (74, [(0, 119)]), (1, [(13, 1)]), (1, [(14, 1)]), (74, [(0, 163)]), (1, [(16, 1)]), (74, [(0, 169)]), (1, [(18, 1)]), (37, [(0, 69)]), (74, [(0, 253)]), (1, [(20, 1)]), (74, [(0, 115)]), (37, [(0, 112)]), (1, [(23, 1)]), (37, [(0, 100)]), (74, [(0, 135)]), (74, [(0, 121)]), (1, [(29, 1)]), (37, [(0, 45)]), (74, [(0, 227)]), (1, [(31, 1)]), (37, [(0, 121)]), (74, [(0, 85)]), (74, [(0, 145)]), (1, [(0, 3)]), (100, [(0, 69), (5, 25), (8, 84)]), (1, [(35, 1)]), (74, [(0, 217)]), (1, [(38, 1)]), (37, [(0, 128)]), (74, [(0, 135)]), (74, [(0, 215)]), (1, [(44, 1)]), (74, [(0, 121)]), (37, [(0, 98)]), (1, [(47, 1)]), (74, [(0, 173)]), (74, [(0, 131)]), (74, [(0, 169)]), (37, [(0, 96)]), (37, [(0, 52)]), (1, [(0, 1)]), (74, [(0, 157)]), (1, [(49, 1)]), (74, [(0, 55)]), (74, [(0, 167)]), (100, [(0, 10), (5, 53)]), (74, [(0, 55)]), (1, [(53, 1)]), (74, [(0, 157)]), (37, [(0, 35)]), (37, [(0, 123)]), (37, [(0, 119)]), (74, [(0, 229)])]), (14, [(1, [(6, 1)]), (74, [(0, 77)]), (74, [(0, 159)]), (74, [(0, 119)]), (37, [(0, 199)]), (74, [(0, 75)]), (37, [(0, 130)]), (74, [(0, 157)]), (74, [(0, 73)]), (74, [(0, 131)]), (37, [(0, 158)]), (74, [(0, 161)]), (74, [(0, 501)]), (1, [(21, 1)]), (74, [(0, 175)]), (37, [(0, 153)]), (37, [(0, 48)]), (74, [(0, 291)]), (37, [(0, 103)]), (1, [(28, 1)]), (37, [(0, 59)]), (74, [(0, 271)]), (37, [(0, 109)]), (74, [(0, 129)]), (74, [(0, 261)]), (74, [(0, 305)]), (37, [(0, 70)]), (74, [(0, 469)]), (74, [(0, 311)]), (1, [(36, 1)]), (37, [(0, 127)]), (74, [(0, 43)]), (74, [(0, 249)]), (74, [(0, 75)]), (2, [(0, 15)]), (74, [(0, 139)]), (74, [(0, 303)]), (74, [(0, 177)]), (74, [(0, 99)]), (74, [(0, 205)]), (74, [(0, 97)]), (37, [(0, 229)]), (74, [(0, 335)]), (74, [(0, 219)]), (74, [(0, 115)]), (74, [(0, 113)]), (74, [(0, 71)]), (1, [(51, 1)]), (37, [(0, 44)]), (2, [(0, 5)]), (74, [(0, 175)]), (74, [(0, 107)]), (74, [(0, 213)]), (37, [(0, 30)]), (37, [(0, 157)]), (37, [(0, 158)]), (74, [(0, 209)])])]

set_option maxHeartbeats 1600000 in
/-- **Theorem 11.7 (A1.1.1.7_B2.30)** — unconditionally kernel-verified (57 walls, `ℤ/2ℤ * ℤ/15ℤ`). -/
theorem thin_A1_1_1_7_B2_30 :
    let T := mkCycTriple [7] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [30])
      (mkCycTriple_p_map [7] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    ProjFreeProd T 15 :=
  pingpong_case_of_check [7] [30]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [1, -2, 1, 1, -2, 2, -1, -1, 2, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 4, 8, 11, 12, 11, 8, 5, 5]
    [[1, -2, 0, -5, 0, -16, -121, 89, -1], [0, 1, -2, 10, -5, 32, 90, -210, 25], [0, 0, 1, -12, 10, -45, 29, 179, -56], [0, 0, 0, 6, -12, 50, -180, -60, 47], [0, 0, 0, 0, 6, -44, 299, -91, -15], [0, 0, 0, 0, 0, 22, -330, 210, -25], [0, 0, 0, 0, 0, 0, 209, -241, 56], [0, 0, 0, 0, 0, 0, 0, 120, -63], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -6, -6, -66, -66, -418, -25080, -3720, -248]
    15 13 (by decide) (by decide)
    [[5, -4, 0, 0, 1, 0, 4, 1, -3], [-5, 4, 0, -1, 0, 1, -5, -1, 3], [-3, 3, 0, 0, 0, 0, -3, -1, 2], [-4, 4, 1, -1, 0, 0, -4, -1, 3], [-5, 4, 1, -1, 0, 0, -4, -2, 4], [-8, 6, 1, -1, -1, 1, -7, -2, 5], [-9, 7, 0, -1, -1, 1, -8, -2, 6], [-5, 4, 0, 0, -1, 1, -5, -1, 4], [-2, 2, 0, 0, -1, 1, -2, -1, 2]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[1, -2, 2, -2, 1, 0, 1, 1, -1], [0, 4, -3, 3, -2, -1, 0, -2, 2], [0, -6, 2, -1, 1, 2, 1, 1, -2], [0, 5, -1, -1, 0, -1, -2, 1, 0], [0, -2, 0, 3, -1, -1, 2, -2, 2], [1, -2, 1, -4, 2, 3, -1, 2, -3], [-2, 5, -1, 3, -2, -4, 0, -2, 3], [2, -5, -1, 0, 1, 3, 1, 1, -2], [-1, 2, 1, -1, 0, -1, -1, 0, 1]] [8, -8, -3, -6, -9, -12, -15, -10, -5]
    walls_A1_1_1_7_B2_30 disj_A1_1_1_7_B2_30 pb_A1_1_1_7_B2_30
    (by decide +kernel) (by decide +kernel)

/-! ### 7. Four Large-Data Degree-9 Cases (`A1.1.1.7_B2.24`, `A1.1.1.7_B2.20`, `A1.1.1.9_B2.15`, `A1.1.1.3.12_B2.20`): Unconditional Models + Explicit 1-to-1 Certificate Hypotheses -/
def X_mat_A1_1_1_7_B2_24 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[1, -1, -1, 1, 0, 0, 0, 1, -1], [-1, 1, -1, 0, 0, 0, 0, -1, 1], [0, 0, 0, -1, 1, 0, 0, 0, 0], [-1, 0, 0, -1, 1, 0, 0, -1, 1], [-1, 1, 0, -1, 1, 0, 0, -2, 2], [-1, 1, 0, -1, 1, -1, 1, -2, 2], [0, 0, 0, 0, 1, -1, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 0]]
def J_mat_A1_1_1_7_B2_24 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]
def pX_A1_1_1_7_B2_24 : Fin 9 → ℤ := vec9L [8, -8, -5, -10, -15, -12, -9, -6, -3]
def X_mat_A1_1_1_7_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[2, -1, -1, 0, 1, 0, 0, 1, 0], [-2, 1, 0, -1, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0, 0, -1, 1], [-2, 1, 1, -1, 0, 0, 0, -2, 1], [-3, 1, 1, -1, 0, 0, 0, -2, 0], [-3, 1, 1, -1, 0, -1, 1, -2, 0], [-1, 0, 1, -1, 1, -1, 1, -1, 0], [0, 0, 0, 0, 1, -1, 1, -1, 0], [0, 0, 0, 0, 1, -1, 0, 0, 0]]
def J_mat_A1_1_1_7_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]
def pX_A1_1_1_7_B2_20 : Fin 9 → ℤ := vec9L [8, -8, -5, -10, -15, -12, -9, -6, -3]
def X_mat_A1_1_1_9_B2_15 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[0, -1, 0, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, 0, 0, 0, -1, 1], [0, 1, 0, 0, 0, 0, 0, -1, 1], [0, 1, 0, -1, 1, 0, 0, -1, 1], [0, 1, 1, -1, 1, 0, 0, -1, 1], [0, 1, 1, -1, 1, -1, 1, -1, 1], [0, 0, 0, 0, 1, -1, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 0]]
def J_mat_A1_1_1_9_B2_15 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]
def pX_A1_1_1_9_B2_15 : Fin 9 → ℤ := vec9L [8, -8, -5, -10, -15, -12, -9, -6, -3]
def X_mat_A1_1_1_3_12_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[3, -4, -1, 0, 2, -1, 2, 1, 1], [-2, 3, 2, -1, -1, 1, -2, 0, -1], [-1, 1, 1, -1, 0, 0, 0, -1, 0], [-1, 2, 1, -1, 0, 0, 0, -1, -1], [-3, 4, 2, -1, -1, 1, -2, -1, -2], [-4, 6, 3, -1, -2, 1, -3, -1, -2], [-4, 6, 3, -1, -3, 2, -3, -1, -2], [-3, 5, 2, -1, -2, 2, -3, -1, -1], [-2, 3, 1, -1, -1, 1, -2, 0, -1]]
def J_mat_A1_1_1_3_12_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := mat9LL [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]
def pX_A1_1_1_3_12_B2_20 : Fin 9 → ℤ := vec9L [8, -8, -3, -6, -9, -12, -15, -10, -5]
/-- External large-data polyhedral ping-pong certificate (`Lemma 6.6(5)-(6)`) for a concrete
`U ⊕ A_7` model `(X_mat, J_mat, pX, ordX)`, matching `certificates/polyhedral_barrier/data/*_exact_cert.json.gz`. -/
def LargePingPongCertSatisfied (ordX : ℕ) (X_mat J_mat : Matrix (Fin 9) (Fin 9) ℤ)
    (pX : Fin 9 → ℤ) : Prop :=
  ∃ A : List (Fin 9 → ℤ),
    castR (J_mat.mulVec pX) ∈ D_cone pX A ∧
    castR pX ∉ D_cone pX A ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ ordX / 2 →
      ∀ x ∈ D_cone pX A, ∀ y ∈ D_cone pX A,
        x ≠ (((X_mat ^ k).map (Int.castRingHom ℝ)).mulVec y)) ∧
    (∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ x ∈ D_cone pX A,
        ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone pX A)

/-- External large-data single-cone orbit-barrier certificate (`Lemma 6.6(5)-(7)`) for `A1.1.1.9_B2.15`
(1,469 walls, Eichler escape `u_1 = [4,-3,-2,-4,-6,-6,-4,-2,-2]`, `v = e_2`, `N_0 = 1`). -/
def LargeOrbitBarrierCertSatisfied (ordX : ℕ) (X_mat J_mat : Matrix (Fin 9) (Fin 9) ℤ)
    (pX u v : Fin 9 → ℤ) (h : ℤ) (N₀ : ℕ) : Prop :=
  ∃ A : List (Fin 9 → ℤ),
    castR (J_mat.mulVec pX) ∈ D_cone pX A ∧
    (∀ k : ℕ, 1 ≤ k → k < ordX →
      ∀ x ∈ D_cone pX A,
        ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone pX A) ∧
    (∀ k₀ : ℕ, k₀ < ordX →
      ∃ a ∈ A,
        let w1 : Fin 9 → ℤ := fun i => B_Z pX v * u i - B_Z pX u * v i
        let w2 : Fin 9 → ℤ := fun i => h * (-B_Z pX u) * u i
        let Xinv := X_mat ^ ((ordX - k₀) % ordX)
        let c2 := B_Z (Xinv.mulVec w2) a
        let c1 := B_Z (Xinv.mulVec w1) a
        let c0 := B_Z (Xinv.mulVec pX) a
        0 < c2 ∧ 0 < c2 * (N₀ : ℤ) * (N₀ : ℤ) + c1 * (N₀ : ℤ) + c0 ∧
        0 ≤ 2 * c2 * (N₀ : ℤ) + c1)

/-- External large-data 19-state minimal-`J`-count DFA orbit-barrier certificate (`Lemma 6.6(5)-(7)`)
for `A1.1.1.3.12_B2.20` (`F = {(3,1)^5, (19,17)^5}`, 3,828 walls, Eichler escape `u_2`, `v = e_4`, `N_0 = 5`). -/
def LargeDfaBarrierCertSatisfied (ordX numStates : ℕ)
    (X_mat J_mat : Matrix (Fin 9) (Fin 9) ℤ)
    (pX u v : Fin 9 → ℤ) (h : ℤ) (N₀ : ℕ) (F : List (List ℕ)) : Prop :=
  ∃ (q₀ : Fin numStates) (delta : Fin numStates → ℕ → Option (Fin numStates))
    (A_q : Fin numStates → List (Fin 9 → ℤ)),
    castR (J_mat.mulVec pX) ∈ D_cone pX (A_q q₀) ∧
    (∀ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k ∧ k < ordX) → AvoidsForbid F ks →
      ∃ q : Fin numStates,
        ks.foldl (fun oq k => oq.bind (fun s => delta s k)) (some q₀) = some q) ∧
    (∀ (q q' : Fin numStates) (k : ℕ), 1 ≤ k → k < ordX →
      delta q k = some q' →
      ∀ x ∈ D_cone pX (A_q q),
        ((J_mat * X_mat ^ k).map (Int.castRingHom ℝ)).mulVec x ∈ D_cone pX (A_q q')) ∧
    (∀ (q : Fin numStates) (k₀ : ℕ), k₀ < ordX →
      ∃ a ∈ A_q q,
        let w1 : Fin 9 → ℤ := fun i => B_Z pX v * u i - B_Z pX u * v i
        let w2 : Fin 9 → ℤ := fun i => h * (-B_Z pX u) * u i
        let Xinv := X_mat ^ ((ordX - k₀) % ordX)
        let c2 := B_Z (Xinv.mulVec w2) a
        let c1 := B_Z (Xinv.mulVec w1) a
        let c0 := B_Z (Xinv.mulVec pX) a
        0 < c2 ∧ 0 < c2 * (N₀ : ℤ) * (N₀ : ℤ) + c1 * (N₀ : ℤ) + c0 ∧
        0 ≤ 2 * c2 * (N₀ : ℤ) + c1)

/-- Concrete escape data for `A1.1.1.9_B2.15` and `A1.1.1.3.12_B2.20` (Table 9). -/
def u_A1_1_1_9_B2_15 : Fin 9 → ℤ := vec9L [4, -3, -2, -4, -6, -6, -4, -2, -2]
def v_A1_1_1_9_B2_15 : Fin 9 → ℤ := vec9L [0, 0, 1, 0, 0, 0, 0, 0, 0]
def u_A1_1_1_3_12_B2_20 : Fin 9 → ℤ := vec9L [1, -2, 0, -1, -1, -1, -2, -1, -1]
def v_A1_1_1_3_12_B2_20 : Fin 9 → ℤ := vec9L [0, 0, 0, 0, 1, 0, 0, 0, 0]
def forbid_A1_1_1_3_12_B2_20 : List (List ℕ) :=
  [[3, 1, 3, 1, 3, 1, 3, 1, 3, 1], [19, 17, 19, 17, 19, 17, 19, 17, 19, 17]]

abbrev A1_1_1_7_B2_24_Cert := LargePingPongCertSatisfied 24 X_mat_A1_1_1_7_B2_24 J_mat_A1_1_1_7_B2_24 pX_A1_1_1_7_B2_24
abbrev A1_1_1_7_B2_20_Cert := LargePingPongCertSatisfied 20 X_mat_A1_1_1_7_B2_20 J_mat_A1_1_1_7_B2_20 pX_A1_1_1_7_B2_20
abbrev A1_1_1_9_B2_15_Cert := LargeOrbitBarrierCertSatisfied 30 X_mat_A1_1_1_9_B2_15 J_mat_A1_1_1_9_B2_15 pX_A1_1_1_9_B2_15 u_A1_1_1_9_B2_15 v_A1_1_1_9_B2_15 1 1
abbrev A1_1_1_3_12_B2_20_Cert := LargeDfaBarrierCertSatisfied 20 19 X_mat_A1_1_1_3_12_B2_20 J_mat_A1_1_1_3_12_B2_20 pX_A1_1_1_3_12_B2_20 u_A1_1_1_3_12_B2_20 v_A1_1_1_3_12_B2_20 1 5 forbid_A1_1_1_3_12_B2_20
/-- **Theorem 6.7 (A1.1.1.7_B2.24)**: model, signature `(1,8)`, Zariski density, and orbit isometry
are kernel-verified unconditionally; the large ping-pong cone is bound via `A1_1_1_7_B2_24_Cert`. -/
theorem thin_A1_1_1_7_B2_24 (hcert : A1_1_1_7_B2_24_Cert) :
    let T := mkCycTriple [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [24])
      (mkCycTriple_p_map [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    ProjFreeProd T 24 := by
  have hmod : checkUA7ModelL [7] [24]
      [1, -1, 0, 0, -1, 1, 0, 0, 1, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 3, 4, 4, 5, 7, 8, 9, 11]
      [[1, -3, -1, -7, 11, -1, -3, 1, -9], [0, 2, -6, 6, -23, 13, 4, -4, 16], [0, 0, 5, -13, 15, -25, 2, 4, -16], [0, 0, 0, 12, -27, 17, -5, 1, 16], [0, 0, 0, 0, 19, -29, 4, -4, 1], [0, 0, 0, 0, 0, 20, -10, 4, -16], [0, 0, 0, 0, 0, 0, 7, -9, 16], [0, 0, 0, 0, 0, 0, 0, 6, -24], [0, 0, 0, 0, 0, 0, 0, 0, 15]] [2, -10, -60, -228, -380, -420, -42, -30, -120]
      24 1
      [[1, -1, -1, 1, 0, 0, 0, 1, -1], [-1, 1, -1, 0, 0, 0, 0, -1, 1], [0, 0, 0, -1, 1, 0, 0, 0, 0], [-1, 0, 0, -1, 1, 0, 0, -1, 1], [-1, 1, 0, -1, 1, 0, 0, -2, 2], [-1, 1, 0, -1, 1, -1, 1, -2, 2], [0, 0, 0, 0, 1, -1, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 0]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[0, 0, 1, 0, 0, 0, -1, 0, 1], [0, -1, -2, 0, 1, 0, 1, 0, -2], [1, 1, 1, 1, -1, 0, 0, -1, 2], [0, -1, -1, -2, 2, 0, 0, 1, -1], [1, 0, 1, 1, -1, 1, 0, 0, -1], [-1, 0, 1, -1, 1, -2, 0, 0, 2], [0, -1, -1, 1, -1, 2, 0, 0, -2], [0, 1, 0, 1, 0, -2, 0, 0, 2], [0, 0, 0, -1, 0, 1, 0, 0, -1]] [8, -8, -5, -10, -15, -12, -9, -6, -3] = true := by
    decide +kernel
  obtain ⟨X_g, J_g, hX_app, hJ_app, hX_orth, hJ_orth, hXg_ord, hJg_sq, hpp, hXpX, hJpX, hLor, hZar, hThin⟩ :=
    ua7_model_bridge [7] [24]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ _ _ _ 24 1 (by decide) _ _ _ _ hmod
  obtain ⟨eB, heX, heU⟩ := ua7_real_equiv_of_check [7] [24]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ _ _ _ 24 1 _ _ _ _ hmod
  obtain ⟨A, hv0, hpX_out, hdisj, hpb⟩ := hcert
  have ⟨_, hidx⟩ := pingpong_index_eq_zero (by decide) X_mat_A1_1_1_7_B2_24 J_mat_A1_1_1_7_B2_24 X_g J_g
    hX_app hJ_app hX_orth hJ_orth hXg_ord hJg_sq pX_A1_1_1_7_B2_24 hpp hXpX hJpX A hv0 hpX_out hdisj hpb
  have hX_pow_m : X_mat_A1_1_1_7_B2_24 ^ 24 = 1 :=
    by simpa only [X_mat_A1_1_1_7_B2_24, mat9LL_matPow9L, mat9LL_eye9L] using mat9LL_eq_of_matEq9L (by decide +kernel : matEq9L (matPow9L [[1, -1, -1, 1, 0, 0, 0, 1, -1], [-1, 1, -1, 0, 0, 0, 0, -1, 1], [0, 0, 0, -1, 1, 0, 0, 0, 0], [-1, 0, 0, -1, 1, 0, 0, -1, 1], [-1, 1, 0, -1, 1, 0, 0, -2, 2], [-1, 1, 0, -1, 1, -1, 1, -2, 2], [0, 0, 0, 0, 1, -1, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 0]] 24) eye9L = true)
  have hJ_sq_m : J_mat_A1_1_1_7_B2_24 * J_mat_A1_1_1_7_B2_24 = 1 :=
    by simpa only [J_mat_A1_1_1_7_B2_24, mat9LL_matMul9L, mat9LL_eye9L] using mat9LL_eq_of_matEq9L (by decide +kernel : matEq9L (matMul9L [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]) eye9L = true)
  have hfree := pingpong_projective_free_product (ordX := 24) (r_inv := 1) (by decide) (by decide)
    (mkCycTriple [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    X_mat_A1_1_1_7_B2_24 J_mat_A1_1_1_7_B2_24 hX_orth hX_pow_m hJ_sq_m eB heX heU pX_A1_1_1_7_B2_24 hXpX A hv0 hdisj hpb
  exact ⟨⟨hLor, hZar, hThin hidx⟩, hfree⟩
/-- **Theorem 6.7 (A1.1.1.7_B2.20)**: model, signature `(1,8)`, Zariski density, and orbit isometry
are kernel-verified unconditionally; the large ping-pong cone is bound via `A1_1_1_7_B2_20_Cert`. -/
theorem thin_A1_1_1_7_B2_20 (hcert : A1_1_1_7_B2_20_Cert) :
    let T := mkCycTriple [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [20])
      (mkCycTriple_p_map [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    ProjFreeProd T 20 := by
  have hmod : checkUA7ModelL [7] [20]
      [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 2, 1, 0, 0, 0, 0, 1, 2, 1] [2, 3, 5, 7, 8, 8, 8, 9, 11]
      [[1, -3, 1, -7, -11, -1, 3, 1, -9], [0, 2, -9, 15, 10, -10, -5, 1, 16], [0, 0, 5, -23, 10, 10, -2, -4, 1], [0, 0, 0, 12, -30, 10, 5, -1, -16], [0, 0, 0, 0, 19, -31, 2, 4, -1], [0, 0, 0, 0, 0, 20, -11, 1, 16], [0, 0, 0, 0, 0, 0, 7, -9, 1], [0, 0, 0, 0, 0, 0, 0, 6, -24], [0, 0, 0, 0, 0, 0, 0, 0, 15]] [2, -10, -60, -228, -380, -420, -42, -30, -120]
      20 1
      [[2, -1, -1, 0, 1, 0, 0, 1, 0], [-2, 1, 0, -1, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0, 0, -1, 1], [-2, 1, 1, -1, 0, 0, 0, -2, 1], [-3, 1, 1, -1, 0, 0, 0, -2, 0], [-3, 1, 1, -1, 0, -1, 1, -2, 0], [-1, 0, 1, -1, 1, -1, 1, -1, 0], [0, 0, 0, 0, 1, -1, 1, -1, 0], [0, 0, 0, 0, 1, -1, 0, 0, 0]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[0, 0, 1, 0, 0, 0, -1, 1, -1], [0, -1, -2, 0, 1, 0, 1, -2, 2], [2, 0, 1, 0, 0, 1, 0, 0, 0], [-1, 0, 0, 1, 0, -2, 0, 2, -2], [-1, 0, 1, -2, 0, 1, -1, 0, 1], [1, 0, -1, 1, 0, 0, 2, -3, 1], [1, -1, -1, 1, 0, 1, -1, 2, -1], [-1, 1, 2, -2, 1, -2, 0, 1, -1], [0, 0, -1, 1, -1, 1, 0, -1, 1]] [8, -8, -5, -10, -15, -12, -9, -6, -3] = true := by
    decide +kernel
  obtain ⟨X_g, J_g, hX_app, hJ_app, hX_orth, hJ_orth, hXg_ord, hJg_sq, hpp, hXpX, hJpX, hLor, hZar, hThin⟩ :=
    ua7_model_bridge [7] [20]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ _ _ _ 20 1 (by decide) _ _ _ _ hmod
  obtain ⟨eB, heX, heU⟩ := ua7_real_equiv_of_check [7] [20]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ _ _ _ 20 1 _ _ _ _ hmod
  obtain ⟨A, hv0, hpX_out, hdisj, hpb⟩ := hcert
  have ⟨_, hidx⟩ := pingpong_index_eq_zero (by decide) X_mat_A1_1_1_7_B2_20 J_mat_A1_1_1_7_B2_20 X_g J_g
    hX_app hJ_app hX_orth hJ_orth hXg_ord hJg_sq pX_A1_1_1_7_B2_20 hpp hXpX hJpX A hv0 hpX_out hdisj hpb
  have hX_pow_m : X_mat_A1_1_1_7_B2_20 ^ 20 = 1 :=
    by simpa only [X_mat_A1_1_1_7_B2_20, mat9LL_matPow9L, mat9LL_eye9L] using mat9LL_eq_of_matEq9L (by decide +kernel : matEq9L (matPow9L [[2, -1, -1, 0, 1, 0, 0, 1, 0], [-2, 1, 0, -1, 0, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0, 0, -1, 1], [-2, 1, 1, -1, 0, 0, 0, -2, 1], [-3, 1, 1, -1, 0, 0, 0, -2, 0], [-3, 1, 1, -1, 0, -1, 1, -2, 0], [-1, 0, 1, -1, 1, -1, 1, -1, 0], [0, 0, 0, 0, 1, -1, 1, -1, 0], [0, 0, 0, 0, 1, -1, 0, 0, 0]] 20) eye9L = true)
  have hJ_sq_m : J_mat_A1_1_1_7_B2_20 * J_mat_A1_1_1_7_B2_20 = 1 :=
    by simpa only [J_mat_A1_1_1_7_B2_20, mat9LL_matMul9L, mat9LL_eye9L] using mat9LL_eq_of_matEq9L (by decide +kernel : matEq9L (matMul9L [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]) eye9L = true)
  have hfree := pingpong_projective_free_product (ordX := 20) (r_inv := 1) (by decide) (by decide)
    (mkCycTriple [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    X_mat_A1_1_1_7_B2_20 J_mat_A1_1_1_7_B2_20 hX_orth hX_pow_m hJ_sq_m eB heX heU pX_A1_1_1_7_B2_20 hXpX A hv0 hdisj hpb
  exact ⟨⟨hLor, hZar, hThin hidx⟩, hfree⟩
/-- **Theorem 6.7 (A1.1.1.9_B2.15)**: model, signature `(1,8)`, Zariski density, orbit isometry,
and Eichler escape vectors `(u_1, e_2)` are kernel-verified unconditionally; the 1,469-wall
single-cone orbit barrier is bound via `A1_1_1_9_B2_15_Cert`. -/
theorem thin_A1_1_1_9_B2_15 (hcert : A1_1_1_9_B2_15_Cert) :
    let T := mkCycTriple [9] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [9]) (cycProdZ [15])
      (mkCycTriple_p_map [9] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [9] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) := by
  obtain ⟨X_g, J_g, hX_app, hJ_app, _, _, hXg_ord, hJg_sq, _, hXpX, _, hLor, hZar, hThin⟩ :=
    ua7_model_bridge [9] [15]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      [1, 0, -1, -1, 0, 0, 1, 1, 0, -1] [1, 3, 3, 0, -3, -3, 0, 3, 3, 1] [2, 3, 4, 4, 4, 5, 7, 8, 8]
      [[1, -3, -1, -7, -1, 4, 13, -20, -25], [0, 2, -6, 6, -10, -5, -8, 43, 15], [0, 0, 5, -13, 9, -6, -3, -18, 24], [0, 0, 0, 12, -20, 5, -14, 7, 1], [0, 0, 0, 0, 19, -16, 3, -24, 1], [0, 0, 0, 0, 0, 15, -20, 13, -7], [0, 0, 0, 0, 0, 0, 22, -50, -16], [0, 0, 0, 0, 0, 0, 0, 42, -25], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -10, -60, -228, -570, -330, -462, -1302, -248]
      30 1 (by decide)
      [[0, -1, 0, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, 0, 0, 0, -1, 1], [0, 1, 0, 0, 0, 0, 0, -1, 1], [0, 1, 0, -1, 1, 0, 0, -1, 1], [0, 1, 1, -1, 1, 0, 0, -1, 1], [0, 1, 1, -1, 1, -1, 1, -1, 1], [0, 0, 0, 0, 1, -1, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 1], [0, 0, 0, 0, 0, 0, 1, -1, 0]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[-1, -1, 1, 0, 0, 0, -1, 0, 1], [1, 1, 0, -1, 1, -1, 1, 0, -1], [1, 0, -1, 1, -1, 2, 0, -1, 0], [1, 0, 0, 0, 1, -1, 0, 1, 0], [0, -1, 0, 0, 0, 1, 0, 0, -1], [0, 0, -1, 0, 1, -1, 0, 0, 1], [-1, -1, 1, 1, -1, 0, 0, 0, 0], [-1, 0, 1, -2, 1, -1, 0, 0, 1], [1, 1, -1, 1, -1, 1, 0, 0, -1]] [8, -8, -5, -10, -15, -12, -9, -6, -3]
      (by decide +kernel)
  obtain ⟨A, hv0, hpb, hesc⟩ := hcert
  have hfold1 : ∀ ks : List ℕ, ks.foldl (fun oq (_ : ℕ) => oq.bind (fun _ => some (0 : Fin 1))) (some (0 : Fin 1)) = some 0 := by
    intro ks; induction ks with | nil => rfl | cons _ _ ih => exact ih
  have hidx := dfa_barrier_index_eq_zero (numStates := 1) (by decide)
    X_mat_A1_1_1_9_B2_15 J_mat_A1_1_1_9_B2_15 X_g J_g hX_app hJ_app hXg_ord hJg_sq pX_A1_1_1_9_B2_15 hXpX
    [] (fun _ h => by cases h) (0 : Fin 1) (fun _ _ => some 0) (fun _ => A) hv0
    (fun ks _ _ => ⟨0, hfold1 ks⟩)
    (fun _ _ k hk1 hk2 _ x hx => hpb k hk1 hk2 x hx)
    u_A1_1_1_9_B2_15 v_A1_1_1_9_B2_15 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    1 le_rfl (fun _ k₀ hk₀ => hesc k₀ hk₀)
  exact ⟨hLor, hZar, hThin hidx⟩
/-- Exact relators `(g_1 g_3)^9 = I` and `(g_{17} g_{19})^9 = I` for `A1.1.1.3.12_B2.20`,
kernel-verified directly on `X_mat_A1_1_1_3_12_B2_20, J_mat_A1_1_1_3_12_B2_20`! -/
theorem A1_1_1_3_12_B2_20_exact_relators :
    let Xl := [[3, -4, -1, 0, 2, -1, 2, 1, 1], [-2, 3, 2, -1, -1, 1, -2, 0, -1], [-1, 1, 1, -1, 0, 0, 0, -1, 0], [-1, 2, 1, -1, 0, 0, 0, -1, -1], [-3, 4, 2, -1, -1, 1, -2, -1, -2], [-4, 6, 3, -1, -2, 1, -3, -1, -2], [-4, 6, 3, -1, -3, 2, -3, -1, -2], [-3, 5, 2, -1, -2, 2, -3, -1, -1], [-2, 3, 1, -1, -1, 1, -2, 0, -1]]
    let Jl := [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]]
    let g1 := matMul9L Jl Xl
    let g3 := matMul9L Jl (matPow9L Xl 3)
    let g17 := matMul9L Jl (matPow9L Xl 17)
    let g19 := matMul9L Jl (matPow9L Xl 19)
    matEq9L (matPow9L (matMul9L g1 g3) 9) eye9L = true ∧
    matEq9L (matPow9L (matMul9L g17 g19) 9) eye9L = true := by
  decide +kernel

/-- **Theorem 6.7 (A1.1.1.3.12_B2.20)**: model, signature `(1,8)`, Zariski density, orbit isometry,
exact relators `(g_1 g_3)^9 = (g_{17} g_{19})^9 = I`, and Eichler escape vectors `(u_2, e_4)`
are kernel-verified unconditionally; the 19-state 3,828-wall DFA certificate is bound via `A1_1_1_3_12_B2_20_Cert`. -/
theorem thin_A1_1_1_3_12_B2_20 (hcert : A1_1_1_3_12_B2_20_Cert) :
    let T := mkCycTriple [3, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 12]) (cycProdZ [20])
      (mkCycTriple_p_map [3, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) := by
  obtain ⟨X_g, J_g, hX_app, hJ_app, _, _, hXg_ord, hJg_sq, _, hXpX, _, hLor, hZar, hThin⟩ :=
    ua7_model_bridge [3, 12] [20]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      [1, -1, -1, 1, 1, -1, -1, 1, 1, -1] [1, 2, 0, -1, 2, 2, -1, 0, 2, 1] [2, 3, 4, 5, 7, 8, 9, 11, 12]
      [[1, -3, -1, -1, 4, -46, 17, 11, -25], [0, 2, -6, 0, -7, 73, -65, -5, 48], [0, 0, 5, -7, 0, -30, 71, -43, -15], [0, 0, 0, 6, -17, 23, -35, 49, -24], [0, 0, 0, 0, 14, -86, 41, -13, 7], [0, 0, 0, 0, 0, 60, -89, 19, 16], [0, 0, 0, 0, 0, 0, 53, -67, 17], [0, 0, 0, 0, 0, 0, 0, 42, -56], [0, 0, 0, 0, 0, 0, 0, 0, 31]] [2, -10, -60, -84, -420, -3180, -2226, -1302, -248]
      20 1 (by decide)
      [[3, -4, -1, 0, 2, -1, 2, 1, 1], [-2, 3, 2, -1, -1, 1, -2, 0, -1], [-1, 1, 1, -1, 0, 0, 0, -1, 0], [-1, 2, 1, -1, 0, 0, 0, -1, -1], [-3, 4, 2, -1, -1, 1, -2, -1, -2], [-4, 6, 3, -1, -2, 1, -3, -1, -2], [-4, 6, 3, -1, -3, 2, -3, -1, -2], [-3, 5, 2, -1, -2, 2, -3, -1, -1], [-2, 3, 1, -1, -1, 1, -2, 0, -1]] [[3, -4, 0, 0, 2, 0, 2, 0, 0], [-4, 3, 0, 0, -2, 0, -2, 0, 0], [-2, 2, -1, 0, -1, 0, -1, 0, 0], [-4, 4, 0, -1, -2, 0, -2, 0, 0], [-6, 6, 0, 0, -4, 0, -3, 0, 0], [-6, 6, 0, 0, -3, -1, -3, 0, 0], [-6, 6, 0, 0, -3, 0, -4, 0, 0], [-4, 4, 0, 0, -2, 0, -2, -1, 0], [-2, 2, 0, 0, -1, 0, -1, 0, -1]] [[1, -2, 1, 0, 0, 0, 0, 2, 0], [0, 3, -1, -1, 0, 0, 1, -3, 0], [0, -2, -1, 2, -1, 1, 0, 0, 1], [-1, 0, 1, -1, 1, -2, 0, 2, -2], [1, -1, 1, 0, 0, 1, 0, -1, 2], [0, 2, 0, -1, 0, 0, 0, 0, -2], [1, -1, -2, 1, 0, 1, 1, -2, 2], [-1, -1, 1, 1, 0, -2, -1, 4, -2], [0, 1, 0, -1, 0, 1, 0, -2, 1]] [8, -8, -3, -6, -9, -12, -15, -10, -5]
      (by decide +kernel)
  obtain ⟨q₀, delta, A_q, hv0, hacc, hpb, hesc⟩ := hcert
  -- Lift the two kernel-verified matrix relators `(g_1 g_3)^9 = 1` and `(g_17 g_19)^9 = 1` to `IntOrthGroup G_UA7`!
  have hX_app' : ∀ x : Fin 9 → ℚ, X_g.val x = (X_mat_A1_1_1_3_12_B2_20.map (Int.castRingHom ℚ)).mulVec x := hX_app
  have hJ_app' : ∀ x : Fin 9 → ℚ, J_g.val x = (J_mat_A1_1_1_3_12_B2_20.map (Int.castRingHom ℚ)).mulVec x := hJ_app
  have hXpow_g : ∀ k : ℕ, (X_g ^ k).val = fun x => ((X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℚ)).mulVec x := fun k => by
    induction k with
    | zero => ext x i; simp
    | succ k ih =>
      ext x i; rw [pow_succ']; change X_g.val ((X_g ^ k).val x) i = _
      rw [ih, hX_app', Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
  have hlift_rel : ∀ a b : ℕ,
      (J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ a * (J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ b)) ^ 9 = 1 →
      ((J_g * X_g ^ a) * (J_g * X_g ^ b)) ^ 9 = 1 := fun a b hm => by
    have hstep : ((J_g * X_g ^ a) * (J_g * X_g ^ b)).val =
        fun x => ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ a * (J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ b)).map (Int.castRingHom ℚ)).mulVec x := by
      ext x i
      change J_g.val ((X_g ^ a).val (J_g.val ((X_g ^ b).val x))) i = _
      simp only [hJ_app', hXpow_g, Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc]
    have hpow : ∀ k : ℕ, (((J_g * X_g ^ a) * (J_g * X_g ^ b)) ^ k).val =
        fun x => (((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ a * (J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ b)) ^ k).map (Int.castRingHom ℚ)).mulVec x := fun k => by
      induction k with
      | zero => ext x i; simp
      | succ k ih =>
        ext x i; rw [pow_succ']
        change ((J_g * X_g ^ a) * (J_g * X_g ^ b)).val ((((J_g * X_g ^ a) * (J_g * X_g ^ b)) ^ k).val x) i = _
        rw [ih, hstep]; dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← pow_succ']
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    have hx := congrFun (hpow 9) x
    rw [hx, hm, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]; rfl
  have hrel1 : ((J_g * X_g ^ 1) * (J_g * X_g ^ 3)) ^ 9 = 1 := by
    apply hlift_rel 1 3
    have h := mat9LL_eq_of_matEq9L A1_1_1_3_12_B2_20_exact_relators.1
    simpa only [mat9LL_matPow9L, mat9LL_matMul9L, mat9LL_eye9L, pow_one] using h
  have hrel2 : ((J_g * X_g ^ 17) * (J_g * X_g ^ 19)) ^ 9 = 1 := by
    apply hlift_rel 17 19
    have h := mat9LL_eq_of_matEq9L A1_1_1_3_12_B2_20_exact_relators.2
    simpa only [mat9LL_matPow9L, mat9LL_matMul9L, mat9LL_eye9L] using h
  have hJJ : J_g * J_g = 1 := by simpa [sq] using hJg_sq
  have hJinv : J_g⁻¹ = J_g := (eq_inv_of_mul_eq_one_left hJJ).symm
  have hXinv : ∀ k : ℕ, k < 20 → (X_g ^ k)⁻¹ = X_g ^ (20 - k) := fun k hk => by
    symm; refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.sub_add_cancel hk.le, hXg_ord]
  -- Each of the 2 forbidden length-10 words is replaced by an 8-`J` raw word (`8 < 10`)!
  have hF_rep : ∀ fw ∈ forbid_A1_1_1_3_12_B2_20, ∃ rep : List (Option ℕ),
      rawJCount rep < fw.length ∧ evalRaw J_g X_g rep = evalGSeq J_g X_g fw := by
    intro fw hfw
    have hpair_rep : ∀ (a b : ℕ), a < 20 → b < 20 →
        ((J_g * X_g ^ a) * (J_g * X_g ^ b)) ^ 9 = 1 →
        ∃ rep : List (Option ℕ), rawJCount rep < 10 ∧
          evalRaw J_g X_g rep = evalGSeq J_g X_g [b, a, b, a, b, a, b, a, b, a] := fun a b ha hb hrel => by
      let u_inv : List (Option ℕ) := [some (20 - b), none, some (20 - a), none]
      refine ⟨u_inv ++ u_inv ++ u_inv ++ u_inv, by simp [u_inv, rawJCount], ?_⟩
      have hu : evalRaw J_g X_g u_inv = ((J_g * X_g ^ a) * (J_g * X_g ^ b))⁻¹ := by
        simp only [u_inv, evalRaw, mul_one, _root_.mul_inv_rev, hXinv a ha, hXinv b hb, hJinv, mul_assoc]
      have h5 : evalGSeq J_g X_g [b, a, b, a, b, a, b, a, b, a] = ((J_g * X_g ^ a) * (J_g * X_g ^ b)) ^ 5 := by
        simp only [evalGSeq, one_mul, pow_succ, pow_zero, mul_assoc]
      rw [h5, evalRaw_append, evalRaw_append, evalRaw_append, hu]
      set z := (J_g * X_g ^ a) * (J_g * X_g ^ b)
      have hz4 : z⁻¹ * z⁻¹ * z⁻¹ * z⁻¹ = (z ^ 4)⁻¹ := by group
      rw [hz4]
      symm; refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add]; exact hrel
    simp only [forbid_A1_1_1_3_12_B2_20, List.mem_cons, List.not_mem_nil, or_false] at hfw
    rcases hfw with rfl | rfl
    · exact hpair_rep 1 3 (by decide) (by decide) hrel1
    · exact hpair_rep 17 19 (by decide) (by decide) hrel2
  have hidx := dfa_barrier_index_eq_zero (numStates := 19) (by decide)
    X_mat_A1_1_1_3_12_B2_20 J_mat_A1_1_1_3_12_B2_20 X_g J_g hX_app hJ_app hXg_ord hJg_sq pX_A1_1_1_3_12_B2_20 hXpX
    forbid_A1_1_1_3_12_B2_20 hF_rep q₀ delta A_q hv0 hacc hpb
    u_A1_1_1_3_12_B2_20 v_A1_1_1_3_12_B2_20 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    5 (by decide) hesc
  exact ⟨hLor, hZar, hThin hidx⟩

end HGM.Lorentzian.PolyhedralBarrier
