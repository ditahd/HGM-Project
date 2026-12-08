import HGM.Lorentzian.Classification.Basic
import HGM.Core.Lattices.RootLatticeADE
import HGM.Core.Signature.CyclotomicCore
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Toeplitz Even Root Lattice, Primitivity Reduction, and Degree `≤ 8` Classification for McKee–Smyth

This module builds the analytic, algebraic, and finite-enumeration core needed to prove
`HGM.Lorentzian.Classification.McKeeSmythExhaustive` unconditionally:

1. **Toeplitz even positive-definite root lattice (`InterlacingData`)**:
   From any `InterlacingPair P Q` of degree `m ≥ 1`, proves:
   - conjugate angle symmetry (`θ (m - i) = 2π - θ i`, `φ (m - 1 - i) = 2π - φ i`),
   - endpoint constant terms `P.coeff 0 = 1`, `Q.coeff 0 = -1`,
   - explicit strictly positive real partial-fraction residues `resReal j > 0` with `∑ j, resReal j = 2`,
   - integer moment recurrence `momentSeq P Q m n` satisfying `(momentSeq P Q m n : ℂ) = ∑ j, resReal j * (β j)^n`,
   - symmetric even strictly positive-definite Toeplitz Gram matrix `G a b = momentSeq P Q m |a - b|`,
   - companion matrix `B₀` of `Q` preserving `G` with `B₀.charpoly = Q` and `(B₀ * refl_e₀).charpoly = P`.
2. **Primitivity `⇒` connected norm-2 root system (`root_connected_of_primitive`)**:
   Shows that if `PrimitiveInterlacingPair P Q` holds, then every two norm-2 roots of `(ℤ^m, G)`
   are connected in the non-orthogonality graph (using Lagrange-Vandermonde uniqueness of moments).
3. **Exhaustive degree `m ≤ 8` classification (`mcKeeSmyth_deg_le_8`)**:
   Combines Kronecker's theorem (`HGM.CyclotomicCore`), the divisor-of-`5040` totient bound
   (`Nat.totient k ≤ 8 → k ∈ {1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,24,30}`), an exact integer
   Schur-complement positive-definiteness checker, and `decide +kernel` over all coprime squarefree
   cyclotomic pairs of degree `m ≤ 8` to match every primitive interlacing pair of degree `≤ 8`
   to `seedPolyPair s negSign` for an admissible generic seed or sporadic seed `A`–`Z`.
-/

noncomputable section

open Polynomial Matrix
open HGM.Blocks
open HGM.Core.RootLatticeADE
open HGM.Lorentzian
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.Classification
open scoped BigOperators Matrix

namespace HGM.Lorentzian.McKeeSmyth

/-! ### 1. Complex unit-circle and angle-interlacing identities -/

/-- Exact chord identity on the unit circle:
`circleRoot α - circleRoot β = 2 * I * sin((α - β) / 2) * circleRoot ((α + β) / 2)`. -/
lemma circleRoot_sub_eq (α β : ℝ) :
    circleRoot α - circleRoot β =
      2 * Complex.I * (Real.sin ((α - β) / 2) : ℂ) * circleRoot ((α + β) / 2) := by
  unfold circleRoot
  have hsin : (Real.sin ((α - β) / 2) : ℂ) =
      (Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) -
        Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
  have h1 : (((α - β) / 2 : ℝ) : ℂ) * Complex.I + (((α + β) / 2 : ℝ) : ℂ) * Complex.I =
      (α : ℂ) * Complex.I := by
    push_cast; ring
  have h2' : -((((α - β) / 2 : ℝ) : ℂ) * Complex.I) + (((α + β) / 2 : ℝ) : ℂ) * Complex.I =
      (β : ℂ) * Complex.I := by
    push_cast; ring
  have h3 : (2 : ℂ) * Complex.I *
      ((Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) -
        Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) *
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I)) -
      (Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I)) := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (Complex.exp (-((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) -
       Complex.exp ((((α - β) / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp ((((α + β) / 2 : ℝ) : ℂ) * Complex.I) * hI
  rw [hsin, h3, ← Complex.exp_add, ← Complex.exp_add, h1, h2']

lemma circleRoot_add (α β : ℝ) : circleRoot (α + β) = circleRoot α * circleRoot β := by
  unfold circleRoot
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma circleRoot_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    circleRoot (∑ i ∈ s, f i) = ∏ i ∈ s, circleRoot (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleRoot_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, circleRoot_add, ih]

lemma circleRoot_nsmul (k : ℕ) (θ : ℝ) : circleRoot (k * θ) = (circleRoot θ) ^ k := by
  induction k with
  | zero => simp [circleRoot_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, circleRoot_add, ih, pow_succ]

lemma circleRoot_half_pi : circleRoot (Real.pi / 2) = Complex.I := by
  unfold circleRoot
  have h : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by push_cast; rfl
  rw [h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

lemma star_circleRoot (θ : ℝ) : starRingEnd ℂ (circleRoot θ) = circleRoot (-θ) := by
  unfold circleRoot
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma star_circleRoot_eq_inv (θ : ℝ) : starRingEnd ℂ (circleRoot θ) = (circleRoot θ)⁻¹ := by
  rw [star_circleRoot]
  have h := circleRoot_mul_neg θ
  exact eq_inv_of_mul_eq_one_right h

lemma int_poly_eval_conj (F : ℤ[X]) (z : ℂ) :
    (F.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((F.map (Int.castRingHom ℂ)).eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
  have hcomp : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp]

/-- Every strictly antitone involution on `Fin n` is exact order reversal `i ↦ n - 1 - i`. -/
lemma strictAnti_invol_eq_rev {n : ℕ} (τ : Fin n → Fin n)
    (hanti : StrictAnti τ) (hinvol : ∀ i, τ (τ i) = i) (i : Fin n) :
    (τ i).val = n - 1 - i.val := by
  have h1 : i.val + (τ i).val ≤ n - 1 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < i.val)
    let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => (τ i).val < k.val)
    have hsub : S.image τ ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hji : j < i := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti hji⟩
    have hinj : Function.Injective τ := Function.Involutive.injective hinvol
    have hcard_le : S.card ≤ T.card := by
      rw [← Finset.card_image_of_injective S hinj]
      exact Finset.card_le_card hsub
    have hScard : S.card = i.val := by
      have hbij : S = (Finset.range i.val).attach.image
          (fun x => (⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩ : Fin n)) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.val, hj, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hTcard : T.card = n - 1 - (τ i).val := by
      have hbij : T = (Finset.range (n - 1 - (τ i).val)).attach.image
          (fun x => (⟨(τ i).val + 1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
        ext k; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; refine ⟨k.val - ((τ i).val + 1), by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨x, hx, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; apply Subtype.ext; have := congrArg Fin.val hab; dsimp at this; omega
    omega
  have h2 : (n - 1 - i.val) + (n - 1 - (τ i).val) ≤ n - 1 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => i.val < j.val)
    let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < (τ i).val)
    have hsub : S.image τ ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti hij⟩
    have hinj : Function.Injective τ := Function.Involutive.injective hinvol
    have hcard_le : S.card ≤ T.card := by
      rw [← Finset.card_image_of_injective S hinj]
      exact Finset.card_le_card hsub
    have hScard : S.card = n - 1 - i.val := by
      have hbij : S = (Finset.range (n - 1 - i.val)).attach.image
          (fun x => (⟨i.val + 1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; refine ⟨j.val - (i.val + 1), by omega, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨x, hx, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; apply Subtype.ext; have := congrArg Fin.val hab; dsimp at this; omega
    have hTcard : T.card = (τ i).val := by
      have hbij : T = (Finset.range (τ i).val).attach.image
          (fun x => (⟨x.1, lt_trans (Finset.mem_range.mp x.2) (τ i).isLt⟩ : Fin n)) := by
        ext k; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.val, hk, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    omega
  omega

/-! ### 2. Unpacked `InterlacingData` and the Toeplitz even positive-definite root lattice -/

/-- Unpacked witnesses for `InterlacingPair P Q`. -/
structure InterlacingData (P Q : ℤ[X]) where
  m : ℕ
  hm : 1 ≤ m
  hPm : P.Monic
  hQm : Q.Monic
  hPd : P.natDegree = m
  hQd : Q.natDegree = m
  θ : Fin m → ℝ
  φ : Fin m → ℝ
  hθ0 : θ ⟨0, by omega⟩ = 0
  hθφ : ∀ i : Fin m, θ i < φ i
  hφ2π : ∀ i : Fin m, φ i < 2 * Real.pi
  hφθ : ∀ i j : Fin m, i < j → φ i < θ j
  hQfac : Q.map (Int.castRingHom ℂ) = ∏ i : Fin m, (X - C (circleRoot (θ i)))
  hPfac : P.map (Int.castRingHom ℂ) = ∏ i : Fin m, (X - C (circleRoot (φ i)))

namespace InterlacingData

variable {P Q : ℤ[X]} (D : InterlacingData P Q)

def β (i : Fin D.m) : ℂ := circleRoot (D.θ i)
def α (i : Fin D.m) : ℂ := circleRoot (D.φ i)

lemma θ_strictMono : StrictMono D.θ := fun i j hij => lt_trans (D.hθφ i) (D.hφθ i j hij)

lemma φ_strictMono : StrictMono D.φ := fun i j hij => lt_trans (D.hφθ i j hij) (D.hθφ j)

lemma θ_nonneg (i : Fin D.m) : 0 ≤ D.θ i := by
  by_cases hi : i.val = 0
  · have : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [this, D.hθ0]
  · have hlt : (⟨0, by omega⟩ : Fin D.m) < i := by show (0 : ℕ) < i.val; omega
    have := D.θ_strictMono hlt
    rw [D.hθ0] at this; exact le_of_lt this

lemma θ_pos_of_ne_zero {i : Fin D.m} (hi : 0 < i.val) : 0 < D.θ i := by
  have hlt : (⟨0, by omega⟩ : Fin D.m) < i := hi
  have := D.θ_strictMono hlt
  rwa [D.hθ0] at this

lemma θ_lt_two_pi (i : Fin D.m) : D.θ i < 2 * Real.pi := lt_trans (D.hθφ i) (D.hφ2π i)

lemma φ_pos (i : Fin D.m) : 0 < D.φ i := lt_of_le_of_lt (D.θ_nonneg i) (D.hθφ i)

lemma β_inj : Function.Injective D.β := fun i j h => by
  have hθ := circleRoot_injective_on ⟨D.θ_nonneg i, D.θ_lt_two_pi i⟩ ⟨D.θ_nonneg j, D.θ_lt_two_pi j⟩ h
  exact D.θ_strictMono.injective hθ

lemma α_inj : Function.Injective D.α := fun i j h => by
  have hφ := circleRoot_injective_on ⟨le_of_lt (D.φ_pos i), D.hφ2π i⟩ ⟨le_of_lt (D.φ_pos j), D.hφ2π j⟩ h
  exact D.φ_strictMono.injective hφ

lemma β_ne_α (i j : Fin D.m) : D.β i ≠ D.α j := by
  intro h
  have heq := circleRoot_injective_on ⟨D.θ_nonneg i, D.θ_lt_two_pi i⟩ ⟨le_of_lt (D.φ_pos j), D.hφ2π j⟩ h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ne_of_lt (lt_trans (D.θ_strictMono hij) (D.hθφ j)) heq
  · exact ne_of_lt (D.hθφ i) heq
  · exact ne_of_gt (D.hφθ j i hij) heq

lemma Q_eval_β (j : Fin D.m) : (Q.map (Int.castRingHom ℂ)).eval (D.β j) = 0 := by
  rw [D.hQfac, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [β])

lemma P_eval_α (j : Fin D.m) : (P.map (Int.castRingHom ℂ)).eval (D.α j) = 0 := by
  rw [D.hPfac, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [α])

lemma Q_eval_α_ne_zero (j : Fin D.m) : (Q.map (Int.castRingHom ℂ)).eval (D.α j) ≠ 0 := by
  rw [D.hQfac, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr (D.β_ne_α i j).symm

lemma P_eval_β_ne_zero (j : Fin D.m) : (P.map (Int.castRingHom ℂ)).eval (D.β j) ≠ 0 := by
  rw [D.hPfac, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr (D.β_ne_α j i)

lemma no_common_root_C (D : InterlacingData P Q) (z : ℂ) :
    ¬ ((P.map (Int.castRingHom ℂ)).eval z = 0 ∧ (Q.map (Int.castRingHom ℂ)).eval z = 0) := by
  rintro ⟨hP, hQ⟩
  rw [D.hPfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hP
  obtain ⟨j, _, hj⟩ := hP
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  subst hj
  exact D.Q_eval_α_ne_zero j hQ

lemma Q_eval_one (D : InterlacingData P Q) : Q.eval 1 = 0 := by
  have h0 := D.Q_eval_β ⟨0, D.hm⟩
  have hβ0 : D.β ⟨0, D.hm⟩ = 1 := by simp [β, D.hθ0]
  rw [hβ0] at h0
  have hcast : ((Q.eval 1 : ℤ) : ℂ) = 0 := by
    simpa [Polynomial.eval_map] using h0
  exact_mod_cast hcast

lemma P_eval_one_ne_zero (D : InterlacingData P Q) : P.eval 1 ≠ 0 := by
  intro h
  have hP : (P.map (Int.castRingHom ℂ)).eval 1 = 0 := by
    simpa [Polynomial.eval_map] using congrArg (Int.cast : ℤ → ℂ) h
  have hQ : (Q.map (Int.castRingHom ℂ)).eval 1 = 0 := by
    simpa [Polynomial.eval_map] using congrArg (Int.cast : ℤ → ℂ) D.Q_eval_one
  exact D.no_common_root_C 1 ⟨hP, hQ⟩

/-- Conjugate pairing for `φ`: `φ (m - 1 - i) = 2π - φ i`. -/
lemma φ_conj_pair (i : Fin D.m) : D.φ ⟨D.m - 1 - i.val, by omega⟩ = 2 * Real.pi - D.φ i := by
  have hex : ∀ k : Fin D.m, ∃ l : Fin D.m, D.φ l = 2 * Real.pi - D.φ k := by
    intro k
    have h0 : (P.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ (D.α k)) = 0 := by
      rw [int_poly_eval_conj, D.P_eval_α k, map_zero]
    rw [D.hPfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨l, _, hl⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hl
    refine ⟨l, ?_⟩
    have hconj : starRingEnd ℂ (D.α k) = circleRoot (2 * Real.pi - D.φ k) := by
      unfold α; rw [star_circleRoot, circleRoot_reflected]
    rw [hconj] at hl
    exact (circleRoot_injective_on ⟨by linarith [D.hφ2π k], by linarith [D.φ_pos k]⟩
      ⟨le_of_lt (D.φ_pos l), D.hφ2π l⟩ hl).symm
  choose τ hτ using hex
  have hanti : StrictAnti τ := fun a b hab => by
    have hlt : D.φ (τ b) < D.φ (τ a) := by rw [hτ a, hτ b]; linarith [D.φ_strictMono hab]
    exact D.φ_strictMono.lt_iff_lt.mp hlt
  have hinvol : ∀ k, τ (τ k) = k := fun k => by
    apply D.φ_strictMono.injective
    rw [hτ (τ k), hτ k]; ring
  have hval := strictAnti_invol_eq_rev τ hanti hinvol i
  have heq : (⟨D.m - 1 - i.val, by omega⟩ : Fin D.m) = τ i := Fin.ext hval.symm
  rw [heq, hτ i]

/-- Conjugate pairing for nonzero `θ`: `θ (m - i) = 2π - θ i` for `1 ≤ i < m`. -/
lemma θ_conj_pair (i : Fin D.m) (hi : 1 ≤ i.val) :
    D.θ ⟨D.m - i.val, by omega⟩ = 2 * Real.pi - D.θ i := by
  let f : Fin (D.m - 1) → ℝ := fun k => D.θ ⟨k.val + 1, by omega⟩
  have hf_mono : StrictMono f := fun a b hab => D.θ_strictMono (show a.val + 1 < b.val + 1 by omega)
  have hf_pos : ∀ k, 0 < f k := fun k => D.θ_pos_of_ne_zero (by dsimp; omega)
  have hf_lt : ∀ k, f k < 2 * Real.pi := fun k => D.θ_lt_two_pi _
  have hex : ∀ k : Fin (D.m - 1), ∃ l : Fin (D.m - 1), f l = 2 * Real.pi - f k := by
    intro k
    have h0 : (Q.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ (circleRoot (f k))) = 0 := by
      rw [int_poly_eval_conj]; exact by
        have := D.Q_eval_β ⟨k.val + 1, by omega⟩
        unfold β at this; rw [this, map_zero]
    rw [D.hQfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, _, hj⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    have hconj : starRingEnd ℂ (circleRoot (f k)) = circleRoot (2 * Real.pi - f k) := by
      rw [star_circleRoot, circleRoot_reflected]
    rw [hconj] at hj
    have hθj := circleRoot_injective_on ⟨by linarith [hf_lt k], by linarith [hf_pos k]⟩
      ⟨D.θ_nonneg j, D.θ_lt_two_pi j⟩ hj
    have hj_pos : 1 ≤ j.val := by
      by_contra h0'; have hj0 : j = ⟨0, D.hm⟩ := Fin.ext (by dsimp; omega)
      rw [hj0, D.hθ0] at hθj; linarith [hf_lt k]
    refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
    have hj_eq : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin D.m) = j := Fin.ext (by dsimp; omega)
    dsimp [f]; rw [hj_eq]; exact hθj.symm
  choose τ hτ using hex
  have hanti : StrictAnti τ := fun a b hab => by
    have hlt : f (τ b) < f (τ a) := by rw [hτ a, hτ b]; linarith [hf_mono hab]
    exact hf_mono.lt_iff_lt.mp hlt
  have hinvol : ∀ k, τ (τ k) = k := fun k => by
    apply hf_mono.injective; rw [hτ (τ k), hτ k]; ring
  let k₀ : Fin (D.m - 1) := ⟨i.val - 1, by omega⟩
  have hval := strictAnti_invol_eq_rev τ hanti hinvol k₀
  have hτ_eq : (⟨(τ k₀).val + 1, by omega⟩ : Fin D.m) = ⟨D.m - i.val, by omega⟩ :=
    Fin.ext (by dsimp [k₀] at hval ⊢; omega)
  have hk₀_eq : (⟨k₀.val + 1, by omega⟩ : Fin D.m) = i := Fin.ext (by dsimp [k₀]; omega)
  have h := hτ k₀
  dsimp [f] at h
  rwa [hτ_eq, hk₀_eq] at h

lemma sum_φ : ∑ i : Fin D.m, D.φ i = D.m * Real.pi := by
  have h2 : 2 * (∑ i : Fin D.m, D.φ i) = ∑ i : Fin D.m, (D.φ i + D.φ ⟨D.m - 1 - i.val, by omega⟩) := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    let rev : Fin D.m ≃ Fin D.m :=
      { toFun := fun i => ⟨D.m - 1 - i.val, by omega⟩
        invFun := fun i => ⟨D.m - 1 - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun i => Fin.ext (by dsimp; omega) }
    exact (Equiv.sum_comp rev D.φ).symm
  have hsum : ∑ i : Fin D.m, (D.φ i + D.φ ⟨D.m - 1 - i.val, by omega⟩) = D.m * (2 * Real.pi) := by
    have hpt : ∀ i : Fin D.m, D.φ i + D.φ ⟨D.m - 1 - i.val, by omega⟩ = 2 * Real.pi := fun i => by
      rw [D.φ_conj_pair i]; ring
    simp [hpt]
  linarith

lemma sum_θ : ∑ i : Fin D.m, D.θ i = (D.m - 1 : ℝ) * Real.pi := by
  let S : Finset (Fin D.m) := Finset.univ.erase ⟨0, D.hm⟩
  have hsplit : ∑ i : Fin D.m, D.θ i = ∑ i ∈ S, D.θ i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, D.hm⟩), D.hθ0, zero_add]
  have h2 : 2 * (∑ i ∈ S, D.θ i) = (D.m - 1 : ℝ) * (2 * Real.pi) := by
    let rev : Fin D.m → Fin D.m := fun i => if hi : i.val = 0 then i else ⟨D.m - i.val, by omega⟩
    have hbij : ∑ i ∈ S, D.θ i = ∑ i ∈ S, D.θ (rev i) := by
      refine Finset.sum_bij (fun i _ => rev i) ?_ ?_ ?_ ?_
      · intro i hi
        have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only [S, rev, dif_neg hi0, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro a ha b hb hab
        have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        simp only [rev, dif_neg ha0, dif_neg hb0] at hab
        have := congrArg Fin.val hab; dsimp at this
        exact Fin.ext (by omega)
      · intro b hb
        have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        refine ⟨⟨D.m - b.val, by omega⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        · simp only [rev, dif_neg (show D.m - b.val ≠ 0 by omega)]
          exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        congr 1
        simp only [rev, dif_neg hi0, dif_neg (show D.m - i.val ≠ 0 by omega)]
        exact Fin.ext (by dsimp; omega)
    have hpair : ∑ i ∈ S, (D.θ i + D.θ (rev i)) = ∑ _i ∈ S, (2 * Real.pi) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp only [rev, dif_neg hi0]
      rw [D.θ_conj_pair i (by omega)]; ring
    have hcard : (S.card : ℝ) = D.m - 1 := by
      have hc : S.card = D.m - 1 := by simp [S]
      rw [hc, Nat.cast_sub D.hm, Nat.cast_one]
    rw [two_mul]
    conv_lhs => arg 2; rw [hbij]
    rw [← Finset.sum_add_distrib, hpair, Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

lemma P_coeff_zero (D : InterlacingData P Q) : P.coeff 0 = 1 := by
  have heval : (P.map (Int.castRingHom ℂ)).eval 0 = (-1 : ℂ) ^ D.m * ∏ i : Fin D.m, D.α i := by
    rw [D.hPfac, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    rfl
  have hprod : ∏ i : Fin D.m, D.α i = (-1 : ℂ) ^ D.m := by
    unfold α
    rw [← circleRoot_sum, D.sum_φ, circleRoot_nsmul, circleRoot_pi]
  rw [hprod, ← mul_pow, show (-1 : ℂ) * -1 = 1 by ring, one_pow] at heval
  have hcast : ((P.coeff 0 : ℤ) : ℂ) = 1 := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] using heval
  exact_mod_cast hcast

lemma Q_coeff_zero (D : InterlacingData P Q) : Q.coeff 0 = -1 := by
  have heval : (Q.map (Int.castRingHom ℂ)).eval 0 = (-1 : ℂ) ^ D.m * ∏ i : Fin D.m, D.β i := by
    rw [D.hQfac, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    rfl
  have hprod : ∏ i : Fin D.m, D.β i = (-1 : ℂ) ^ (D.m - 1) := by
    unfold β
    rw [← circleRoot_sum, D.sum_θ]
    have hsub : ((D.m - 1 : ℕ) : ℝ) = (D.m : ℝ) - 1 := by rw [Nat.cast_sub D.hm, Nat.cast_one]
    rw [← hsub, circleRoot_nsmul, circleRoot_pi]
  rw [hprod, ← pow_add] at heval
  have hexp : (-1 : ℂ) ^ (D.m + (D.m - 1)) = -1 := by
    have hodd : D.m + (D.m - 1) = 2 * (D.m - 1) + 1 := by have := D.hm; omega
    rw [hodd, pow_succ, pow_mul]
    norm_num
  rw [hexp] at heval
  have hcast : ((Q.coeff 0 : ℤ) : ℂ) = -1 := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] using heval
  exact_mod_cast hcast

/-- Explicit real partial-fraction residue `c_j > 0` at `β_j = circleRoot (θ j)`. -/
def resReal (j : Fin D.m) : ℝ :=
  2 * Real.sin ((D.φ j - D.θ j) / 2) *
    ∏ k ∈ Finset.univ.erase j,
      (Real.sin ((D.θ j - D.φ k) / 2) / Real.sin ((D.θ j - D.θ k) / 2))

lemma resReal_pos (j : Fin D.m) : 0 < D.resReal j := by
  unfold resReal
  apply mul_pos
  · apply mul_pos (by norm_num)
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [D.hθφ j]
    · linarith [D.θ_nonneg j, D.hφ2π j]
  · apply Finset.prod_pos
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · apply div_pos
      · apply Real.sin_pos_of_pos_of_lt_pi
        · linarith [D.hφθ k j hlt]
        · linarith [D.φ_pos k, D.θ_lt_two_pi j]
      · apply Real.sin_pos_of_pos_of_lt_pi
        · linarith [D.θ_strictMono hlt]
        · linarith [D.θ_nonneg k, D.θ_lt_two_pi j]
    · apply div_pos_of_neg_of_neg
      · have hpos : 0 < Real.sin ((D.φ k - D.θ j) / 2) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · linarith [D.θ_strictMono hgt, D.hθφ k]
          · linarith [D.θ_nonneg j, D.hφ2π k]
        have hneg : (D.θ j - D.φ k) / 2 = -((D.φ k - D.θ j) / 2) := by ring
        rw [hneg, Real.sin_neg]; linarith
      · have hpos : 0 < Real.sin ((D.θ k - D.θ j) / 2) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · linarith [D.θ_strictMono hgt]
          · linarith [D.θ_nonneg j, D.θ_lt_two_pi k]
        have hneg : (D.θ j - D.θ k) / 2 = -((D.θ k - D.θ j) / 2) := by ring
        rw [hneg, Real.sin_neg]; linarith

/-- Lagrange polynomial `L_j(X) = ∏_{k ≠ j} (X - β_k)`. -/
def lagrangePoly (j : Fin D.m) : ℂ[X] :=
  ∏ k ∈ Finset.univ.erase j, (X - C (D.β k))

lemma lagrangePoly_mul_linear (j : Fin D.m) :
    (X - C (D.β j)) * D.lagrangePoly j = Q.map (Int.castRingHom ℂ) := by
  rw [D.hQfac, lagrangePoly]
  unfold β
  exact Finset.mul_prod_erase Finset.univ (fun k => X - C (circleRoot (D.θ k))) (Finset.mem_univ j)

lemma lagrangePoly_eval_self (j : Fin D.m) :
    (D.lagrangePoly j).eval (D.β j) = ∏ k ∈ Finset.univ.erase j, (D.β j - D.β k) := by
  rw [lagrangePoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp

lemma lagrangePoly_eval_self_ne_zero (j : Fin D.m) :
    (D.lagrangePoly j).eval (D.β j) ≠ 0 := by
  rw [D.lagrangePoly_eval_self]
  refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (D.β_inj h).symm

lemma lagrangePoly_eval_ne {i j : Fin D.m} (hij : i ≠ j) :
    (D.lagrangePoly j).eval (D.β i) = 0 := by
  rw [lagrangePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp)

/-- The exact complex residue identity `(resReal j : ℂ) * β j * L_j(β j) = P_ℂ(β j)`. -/
lemma resReal_mul_β_mul_lagrange (j : Fin D.m) :
    (D.resReal j : ℂ) * D.β j * (D.lagrangePoly j).eval (D.β j) =
      (P.map (Int.castRingHom ℂ)).eval (D.β j) := by
  have hP : (P.map (Int.castRingHom ℂ)).eval (D.β j) =
      ∏ k : Fin D.m, (2 * Complex.I * (Real.sin ((D.θ j - D.φ k) / 2) : ℂ) *
        circleRoot ((D.θ j + D.φ k) / 2)) := by
    rw [D.hPfac, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact circleRoot_sub_eq (D.θ j) (D.φ k)
  have hL : (D.lagrangePoly j).eval (D.β j) =
      ∏ k ∈ Finset.univ.erase j, (2 * Complex.I * (Real.sin ((D.θ j - D.θ k) / 2) : ℂ) *
        circleRoot ((D.θ j + D.θ k) / 2)) := by
    rw [D.lagrangePoly_eval_self]
    refine Finset.prod_congr rfl fun k _ => circleRoot_sub_eq (D.θ j) (D.θ k)
  rw [hP, hL]
  -- Pull out `k = j` from the `P` product
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  -- Factor `2 * I`, `sin`, and `circleRoot` separately in both products
  have hsin_ne : ∀ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.θ k) / 2) : ℂ) ≠ 0 := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by linarith [D.θ_strictMono hlt])
        (by linarith [D.θ_nonneg k, D.θ_lt_two_pi j])).ne'
    · have hpos : 0 < Real.sin ((D.θ k - D.θ j) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [D.θ_strictMono hgt])
          (by linarith [D.θ_nonneg j, D.θ_lt_two_pi k])
      have hneg : (D.θ j - D.θ k) / 2 = -((D.θ k - D.θ j) / 2) := by ring
      rw [hneg, Real.sin_neg]
      exact_mod_cast (neg_ne_zero.mpr hpos.ne')
  have hphase : D.β j * (∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.θ k) / 2)) *
      Complex.I =
      circleRoot ((D.θ j + D.φ j) / 2) *
        ∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.φ k) / 2) := by
    rw [← circleRoot_sum, ← circleRoot_sum, ← circleRoot_half_pi, ← circleRoot_add]
    unfold β
    rw [← circleRoot_add, ← circleRoot_add]
    congr 1
    have h1 : D.θ j + ∑ k ∈ Finset.univ.erase j, (D.θ j + D.θ k) / 2 =
        (D.m * D.θ j + ∑ k : Fin D.m, D.θ k) / 2 := by
      have hsum_er : ∑ k ∈ Finset.univ.erase j, (D.θ j + D.θ k) / 2 =
          ((D.m - 1 : ℝ) * D.θ j + ∑ k ∈ Finset.univ.erase j, D.θ k) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const]
        have hc : (Finset.univ.erase j).card = D.m - 1 := by simp
        rw [hc, nsmul_eq_mul, Nat.cast_sub D.hm, Nat.cast_one]
      have htot := Finset.add_sum_erase Finset.univ D.θ (Finset.mem_univ j)
      rw [hsum_er]; linarith
    have h2 : (D.θ j + D.φ j) / 2 + ∑ k ∈ Finset.univ.erase j, (D.θ j + D.φ k) / 2 =
        (D.m * D.θ j + ∑ k : Fin D.m, D.φ k) / 2 := by
      rw [Finset.add_sum_erase _ (fun k => (D.θ j + D.φ k) / 2) (Finset.mem_univ j),
        ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h1, h2, D.sum_θ, D.sum_φ]; ring
  have hprod_eq : ∀ s : Finset (Fin D.m), ∀ f g h : Fin D.m → ℂ,
      ∏ k ∈ s, (f k * g k * h k) = (∏ k ∈ s, f k) * (∏ k ∈ s, g k) * (∏ k ∈ s, h k) := by
    intro s f g h; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [hprod_eq, hprod_eq]
  unfold resReal
  push_cast
  have hcancel : (∏ k ∈ Finset.univ.erase j,
      ((Real.sin ((D.θ j - D.φ k) / 2) : ℂ) / (Real.sin ((D.θ j - D.θ k) / 2) : ℂ))) *
      (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.θ k) / 2) : ℂ)) =
      ∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.φ k) / 2) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => div_mul_cancel₀ _ (hsin_ne k hk)
  have hsin_j : (Real.sin ((D.φ j - D.θ j) / 2) : ℂ) = -(Real.sin ((D.θ j - D.φ j) / 2) : ℂ) := by
    have : (D.φ j - D.θ j) / 2 = -((D.θ j - D.φ j) / 2) := by ring
    rw [this, Real.sin_neg, Complex.ofReal_neg]
  have hI2 : (2 * Complex.I) * Complex.I = -2 := by
    have := Complex.I_mul_I; linear_combination 2 * this
  have hstep1 :
      (2 * (Real.sin ((D.φ j - D.θ j) / 2) : ℂ) *
        ∏ k ∈ Finset.univ.erase j,
          ((Real.sin ((D.θ j - D.φ k) / 2) : ℂ) / (Real.sin ((D.θ j - D.θ k) / 2) : ℂ))) *
        D.β j *
        ((∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
          (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.θ k) / 2) : ℂ)) *
          (∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.θ k) / 2))) =
      2 * Complex.I * (Real.sin ((D.θ j - D.φ j) / 2) : ℂ) *
        circleRoot ((D.θ j + D.φ j) / 2) *
        ((∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
         (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.φ k) / 2) : ℂ)) *
         (∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.φ k) / 2))) := by
    rw [hsin_j]
    calc
      (2 * -(Real.sin ((D.θ j - D.φ j) / 2) : ℂ) *
        ∏ k ∈ Finset.univ.erase j,
          ((Real.sin ((D.θ j - D.φ k) / 2) : ℂ) / (Real.sin ((D.θ j - D.θ k) / 2) : ℂ))) *
        D.β j *
        ((∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
          (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.θ k) / 2) : ℂ)) *
          (∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.θ k) / 2)))
        = (-2) * (Real.sin ((D.θ j - D.φ j) / 2) : ℂ) *
          (∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
          ((∏ k ∈ Finset.univ.erase j,
            ((Real.sin ((D.θ j - D.φ k) / 2) : ℂ) / (Real.sin ((D.θ j - D.θ k) / 2) : ℂ))) *
           (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.θ k) / 2) : ℂ))) *
          (D.β j * ∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.θ k) / 2)) := by ring
      _ = ((2 * Complex.I) * Complex.I) * (Real.sin ((D.θ j - D.φ j) / 2) : ℂ) *
          (∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
          (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.φ k) / 2) : ℂ)) *
          (D.β j * ∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.θ k) / 2)) := by
            rw [hI2, hcancel]
      _ = 2 * Complex.I * (Real.sin ((D.θ j - D.φ j) / 2) : ℂ) *
          (∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
          (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.φ k) / 2) : ℂ)) *
          (D.β j * (∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.θ k) / 2)) * Complex.I) := by
            ring
      _ = 2 * Complex.I * (Real.sin ((D.θ j - D.φ j) / 2) : ℂ) *
          circleRoot ((D.θ j + D.φ j) / 2) *
          ((∏ k ∈ Finset.univ.erase j, (2 * Complex.I)) *
           (∏ k ∈ Finset.univ.erase j, (Real.sin ((D.θ j - D.φ k) / 2) : ℂ)) *
           (∏ k ∈ Finset.univ.erase j, circleRoot ((D.θ j + D.φ k) / 2))) := by
            rw [hphase]; ring
  simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat] using hstep1

/-- Exact polynomial partial-fraction identity:
`P_ℂ - Q_ℂ = ∑ j, C (resReal j * β j) * L_j`. -/
lemma partial_fraction_poly :
    P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ) =
      ∑ j : Fin D.m, C ((D.resReal j : ℂ) * D.β j) * D.lagrangePoly j := by
  let R : ℂ[X] := (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)) -
      ∑ j : Fin D.m, C ((D.resReal j : ℂ) * D.β j) * D.lagrangePoly j
  suffices hR : R = 0 from sub_eq_zero.mp hR
  have hdeg_PQ : (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).natDegree < D.m ∨
      P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ) = 0 := by
    by_cases h0 : P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ) = 0
    · exact Or.inr h0
    · left
      have hle : (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).natDegree ≤ D.m := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · rw [D.hPm.natDegree_map, D.hPd]
        · rw [D.hQm.natDegree_map, D.hQd]
      have htop : (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).coeff D.m = 0 := by
        simp only [Polynomial.coeff_sub, Polynomial.coeff_map]
        have hPtop : P.coeff D.m = 1 := by rw [← D.hPd]; exact D.hPm.leadingCoeff
        have hQtop : Q.coeff D.m = 1 := by rw [← D.hQd]; exact D.hQm.leadingCoeff
        rw [hPtop, hQtop]; simp
      by_contra hge
      have heq : (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).natDegree = D.m := by omega
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [Polynomial.leadingCoeff, heq] at hlc
      exact hlc htop
  have hdeg_L : ∀ j : Fin D.m, (C ((D.resReal j : ℂ) * D.β j) * D.lagrangePoly j).natDegree < D.m := by
    intro j
    have hLdeg : (D.lagrangePoly j).natDegree ≤ D.m - 1 := by
      unfold lagrangePoly
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have h1 : ∀ k ∈ Finset.univ.erase j, (X - C (D.β k) : ℂ[X]).natDegree = 1 := fun k _ =>
        Polynomial.natDegree_X_sub_C _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      simp
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by have := D.hm; omega)
  have hdeg_R : R.natDegree < D.m := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · rcases hdeg_PQ with hlt | h0
      · exact hlt
      · rw [h0, Polynomial.natDegree_zero]; exact D.hm
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (show (⊥ : ℕ) < D.m from D.hm)).mpr fun j _ => hdeg_L j
  have hroots : ∀ i : Fin D.m, R.eval (D.β i) = 0 := by
    intro i
    simp only [R, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, D.Q_eval_β i, sub_zero]
    rw [Finset.sum_eq_single i]
    · rw [D.resReal_mul_β_mul_lagrange i, sub_self]
    · intro j _ hji; rw [D.lagrangePoly_eval_ne hji.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  by_contra hRne
  have hcard : D.m ≤ R.roots.card := by
    let S : Finset ℂ := Finset.univ.image D.β
    have hScard : S.card = D.m := by
      rw [Finset.card_image_of_injective _ D.β_inj, Finset.card_univ, Fintype.card_fin]
    have hsub : S.val ⊆ R.roots := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
      exact (Polynomial.mem_roots hRne).mpr (hroots i)
    have hnd : S.val.Nodup := S.nodup
    have hle : S.val ≤ R.roots := (Multiset.le_iff_subset hnd).mpr hsub
    have := Multiset.card_le_card hle
    simpa [hScard] using this
  have hle_deg := Polynomial.card_roots' R
  omega

/-- Total mass of the spectral measure: `∑ j, resReal j = 2`. -/
lemma sum_resReal : ∑ j : Fin D.m, D.resReal j = 2 := by
  have heval := congrArg (Polynomial.eval 0) D.partial_fraction_poly
  simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
    D.P_coeff_zero, D.Q_coeff_zero, Int.coe_castRingHom] at heval
  have hL0 : ∀ j : Fin D.m, D.β j * (D.lagrangePoly j).coeff 0 = 1 := by
    intro j
    have h := congrArg (Polynomial.eval 0) (D.lagrangePoly_mul_linear j)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, D.Q_coeff_zero,
      Int.coe_castRingHom] at h
    push_cast at h
    linear_combination -h
  have hrhs : ∑ j : Fin D.m, (D.resReal j : ℂ) * D.β j * (D.lagrangePoly j).coeff 0 =
      ((∑ j : Fin D.m, D.resReal j : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hL0 j, mul_one]
  rw [hrhs] at heval
  have hcast : ((∑ j : Fin D.m, D.resReal j : ℝ) : ℂ) = 2 := by
    push_cast at heval ⊢; linear_combination heval.symm
  exact_mod_cast hcast

/-! ### 3. Integer moment recurrence and Toeplitz Gram matrix -/

/-- Exact integer moment recurrence `s : ℕ → ℤ` associated to monic polynomials `(P, Q)` of degree `m`. -/
def momentSeq (P Q : ℤ[X]) (m : ℕ) : ℕ → ℤ
  | 0 => 2
  | k + 1 =>
    if k + 1 ≤ m then
      (P - Q).coeff (m - (k + 1)) -
        ∑ t ∈ (Finset.Ico 1 (k + 1)).attach, Q.coeff (m - t.1) * momentSeq P Q m (k + 1 - t.1)
    else
      - ∑ t ∈ (Finset.Ico 1 (m + 1)).attach, Q.coeff (m - t.1) * momentSeq P Q m (k + 1 - t.1)
termination_by k => k
decreasing_by
  · have := (Finset.mem_Ico.mp t.2).1; omega
  · have := (Finset.mem_Ico.mp t.2).1; omega

lemma momentSeq_succ_le (P Q : ℤ[X]) (m k : ℕ) (hle : k + 1 ≤ m) :
    momentSeq P Q m (k + 1) =
      (P - Q).coeff (m - (k + 1)) -
        ∑ t ∈ Finset.Ico 1 (k + 1), Q.coeff (m - t) * momentSeq P Q m (k + 1 - t) := by
  rw [momentSeq, if_pos hle]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (k + 1)) (fun t => Q.coeff (m - t) * momentSeq P Q m (k + 1 - t))

lemma momentSeq_succ_gt (P Q : ℤ[X]) (m k : ℕ) (hgt : m < k + 1) :
    momentSeq P Q m (k + 1) =
      - ∑ t ∈ Finset.Ico 1 (m + 1), Q.coeff (m - t) * momentSeq P Q m (k + 1 - t) := by
  rw [momentSeq, if_neg (by omega)]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (m + 1)) (fun t => Q.coeff (m - t) * momentSeq P Q m (k + 1 - t))

/-- Complex power-sum representation of `momentSeq`:
`(momentSeq P Q m n : ℂ) = ∑ j, resReal j * (β j)^n`. -/
lemma momentSeq_eq_sum (n : ℕ) :
    (momentSeq P Q D.m n : ℂ) = ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ n := by
  let sC : ℕ → ℂ := fun k => ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ k
  -- First prove the exact Horner coefficient formula for `lagrangePoly j`
  have hLcoeff : ∀ (j : Fin D.m) (r : ℕ), r < D.m →
      (D.lagrangePoly j).coeff (D.m - 1 - r) =
        ∑ t ∈ Finset.range (r + 1), (Q.coeff (D.m - t) : ℂ) * (D.β j) ^ (r - t) := by
    intro j r
    induction r with
    | zero =>
      intro _
      have htop : ((X - C (D.β j)) * D.lagrangePoly j).coeff D.m = (Q.map (Int.castRingHom ℂ)).coeff D.m :=
        congrArg (fun F : ℂ[X] => F.coeff D.m) (D.lagrangePoly_mul_linear j)
      have hQtop : Q.coeff D.m = 1 := by rw [← D.hQd]; exact D.hQm.leadingCoeff
      have hLdeg : (D.lagrangePoly j).coeff D.m = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        unfold lagrangePoly
        refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
        have h1 : ∀ k ∈ Finset.univ.erase j, (X - C (D.β k) : ℂ[X]).natDegree = 1 := fun k _ =>
          Polynomial.natDegree_X_sub_C _
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        have := D.hm; simp; omega
      have hmul_c : ((X - C (D.β j)) * D.lagrangePoly j).coeff D.m =
          (D.lagrangePoly j).coeff (D.m - 1) := by
        have hDm : D.m = (D.m - 1) + 1 := by have := D.hm; omega
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hLdeg, mul_zero, sub_zero]
        conv_lhs => rw [hDm]
        rw [Polynomial.coeff_X_mul]
      rw [hmul_c, Polynomial.coeff_map, hQtop] at htop
      simp [htop, hQtop]
    | succ r ihr =>
      intro hr
      have hc : ((X - C (D.β j)) * D.lagrangePoly j).coeff (D.m - (r + 1)) =
          (Q.map (Int.castRingHom ℂ)).coeff (D.m - (r + 1)) :=
        congrArg (fun F : ℂ[X] => F.coeff (D.m - (r + 1))) (D.lagrangePoly_mul_linear j)
      have hmul_c : ((X - C (D.β j)) * D.lagrangePoly j).coeff (D.m - (r + 1)) =
          (D.lagrangePoly j).coeff (D.m - 1 - (r + 1)) -
            D.β j * (D.lagrangePoly j).coeff (D.m - 1 - r) := by
        have hstep : D.m - (r + 1) = (D.m - 1 - (r + 1)) + 1 := by omega
        have hstep2 : D.m - (r + 1) = D.m - 1 - r := by omega
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        congr 1
        · conv_lhs => rw [hstep]
          rw [Polynomial.coeff_X_mul]
        · rw [hstep2]
      rw [hmul_c, Polynomial.coeff_map, Int.coe_castRingHom] at hc
      have hrec : (D.lagrangePoly j).coeff (D.m - 1 - (r + 1)) =
          (Q.coeff (D.m - (r + 1)) : ℂ) + D.β j * (D.lagrangePoly j).coeff (D.m - 1 - r) := by
        linear_combination hc
      rw [hrec, ihr (by omega)]
      conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hexp : r + 1 - t = (r - t) + 1 := by omega
      rw [hexp, pow_succ']; ring
  -- Now prove the `sC` recurrence for `1 ≤ k ≤ m`
  have hsC_small : ∀ k : ℕ, 1 ≤ k → k ≤ D.m →
      sC k = ((P - Q).coeff (D.m - k) : ℂ) -
        ∑ t ∈ Finset.Ico 1 k, (Q.coeff (D.m - t) : ℂ) * sC (k - t) := by
    intro k hk1 hkm
    let r := k - 1
    have hr : r < D.m := by omega
    have hcoeff : (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).coeff (D.m - 1 - r) =
        (∑ j : Fin D.m, C ((D.resReal j : ℂ) * D.β j) * D.lagrangePoly j).coeff (D.m - 1 - r) :=
      congrArg (fun F : ℂ[X] => F.coeff (D.m - 1 - r)) D.partial_fraction_poly
    simp only [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.finset_sum_coeff,
      Int.coe_castRingHom] at hcoeff
    have hPQc : ((P - Q).coeff (D.m - k) : ℂ) =
        (P.coeff (D.m - 1 - r) : ℂ) - (Q.coeff (D.m - 1 - r) : ℂ) := by
      have : D.m - k = D.m - 1 - r := by omega
      rw [this, Polynomial.coeff_sub]; push_cast; rfl
    rw [← hPQc] at hcoeff
    have hrhs : ∑ j : Fin D.m, (C ((D.resReal j : ℂ) * D.β j) * D.lagrangePoly j).coeff (D.m - 1 - r) =
        ∑ t ∈ Finset.range (r + 1), (Q.coeff (D.m - t) : ℂ) * sC (k - t) := by
      have h1 : ∀ j : Fin D.m,
          (C ((D.resReal j : ℂ) * D.β j) * D.lagrangePoly j).coeff (D.m - 1 - r) =
          ∑ t ∈ Finset.range (r + 1),
            (Q.coeff (D.m - t) : ℂ) * ((D.resReal j : ℂ) * (D.β j) ^ (k - t)) := by
        intro j
        rw [Polynomial.coeff_C_mul, hLcoeff j r hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hexp : k - t = (r - t) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]
    rw [hrhs] at hcoeff
    have hrange : Finset.range (r + 1) = insert 0 (Finset.Ico 1 k) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)] at hcoeff
    have hQtop : Q.coeff D.m = 1 := by rw [← D.hQd]; exact D.hQm.leadingCoeff
    simp only [Nat.sub_zero, hQtop, Int.cast_one, one_mul] at hcoeff
    linear_combination -hcoeff
  -- And prove the `sC` recurrence for `k > m`
  have hsC_large : ∀ k : ℕ, D.m < k →
      sC k = - ∑ t ∈ Finset.Ico 1 (D.m + 1), (Q.coeff (D.m - t) : ℂ) * sC (k - t) := by
    intro k hkm
    have hsum0 : ∑ t ∈ Finset.range (D.m + 1), (Q.coeff (D.m - t) : ℂ) * sC (k - t) = 0 := by
      have hswap : ∑ t ∈ Finset.range (D.m + 1), (Q.coeff (D.m - t) : ℂ) * sC (k - t) =
          ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ (k - D.m) *
            (Q.map (Int.castRingHom ℂ)).eval (D.β j) := by
        simp only [sC, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hQdeg : (Q.map (Int.castRingHom ℂ)).natDegree < D.m + 1 :=
          lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [D.hQd]; omega)
        rw [Polynomial.eval_eq_sum_range' hQdeg]
        rw [Finset.mul_sum]
        -- Reindex `t ↦ D.m - t`
        refine Finset.sum_bij (fun t _ => D.m - t) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_range] at ht ⊢; dsimp only; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; dsimp only at hab; omega
        · intro b hb; rw [Finset.mem_range] at hb; refine ⟨D.m - b, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro t ht
          have ht' : t ≤ D.m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [Polynomial.coeff_map, Int.coe_castRingHom]
          have hexp : k - t = (k - D.m) + (D.m - t) := by omega
          rw [hexp, pow_add]; ring
      rw [hswap]
      exact Finset.sum_eq_zero fun j _ => by rw [D.Q_eval_β j, mul_zero]
    have hrange : Finset.range (D.m + 1) = insert 0 (Finset.Ico 1 (D.m + 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)] at hsum0
    have hQtop : Q.coeff D.m = 1 := by rw [← D.hQd]; exact D.hQm.leadingCoeff
    simp only [Nat.sub_zero, hQtop, Int.cast_one, one_mul] at hsum0
    linear_combination hsum0
  -- Strong induction on `n`
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [momentSeq, Int.cast_ofNat, pow_zero, mul_one]
      have h := congrArg Complex.ofReal D.sum_resReal
      simpa using h.symm
    | succ k =>
      change (momentSeq P Q D.m (k + 1) : ℂ) = sC (k + 1)
      by_cases hle : k + 1 ≤ D.m
      · rw [momentSeq_succ_le _ _ _ _ hle, hsC_small (k + 1) (by omega) hle]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht1 := (Finset.mem_Ico.mp ht).1
        rw [ih (k + 1 - t) (by omega)]
      · rw [momentSeq_succ_gt _ _ _ _ (by omega), hsC_large (k + 1) (by omega)]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht1 := (Finset.mem_Ico.mp ht).1
        rw [ih (k + 1 - t) (by omega)]

/-- Negative-power symmetry: `∑ j, resReal j * (β j)^(-n) = momentSeq P Q m n`. -/
lemma sum_resReal_conj_pow (n : ℕ) :
    ∑ j : Fin D.m, (D.resReal j : ℂ) * starRingEnd ℂ ((D.β j) ^ n) = (momentSeq P Q D.m n : ℂ) := by
  have h := congrArg (starRingEnd ℂ) (D.momentSeq_eq_sum n)
  rw [map_intCast, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal]

/-- The symmetric even Toeplitz Gram matrix `G a b = s_{|a - b|}` on `ℤ^m`. -/
def gramMatrix : Matrix (Fin D.m) (Fin D.m) ℤ :=
  fun a b => momentSeq P Q D.m (Int.natAbs ((a.val : ℤ) - b.val))

lemma gramMatrix_transpose : D.gramMatrix.transpose = D.gramMatrix := by
  ext a b
  simp only [Matrix.transpose_apply, gramMatrix]
  have h : Int.natAbs ((b.val : ℤ) - a.val) = Int.natAbs ((a.val : ℤ) - b.val) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  rw [h]

lemma gramMatrix_diag (i : Fin D.m) : D.gramMatrix i i = 2 := by
  simp [gramMatrix, momentSeq]

lemma gramMatrix_eq_sum (a b : Fin D.m) :
    (D.gramMatrix a b : ℂ) =
      ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ a.val * starRingEnd ℂ ((D.β j) ^ b.val) := by
  unfold gramMatrix
  by_cases hab : b.val ≤ a.val
  · have hnat : Int.natAbs ((a.val : ℤ) - b.val) = a.val - b.val := by omega
    rw [hnat, D.momentSeq_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow]
    have hinv : starRingEnd ℂ (D.β j) = (D.β j)⁻¹ := star_circleRoot_eq_inv (D.θ j)
    rw [hinv]
    have hne : D.β j ≠ 0 := by unfold β circleRoot; exact Complex.exp_ne_zero _
    have hexp : a.val = (a.val - b.val) + b.val := by omega
    conv_rhs => rw [hexp, pow_add]
    rw [mul_assoc, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hne), mul_one]
  · have hnat : Int.natAbs ((a.val : ℤ) - b.val) = b.val - a.val := by omega
    rw [hnat, ← D.sum_resReal_conj_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, map_pow]
    have hinv : starRingEnd ℂ (D.β j) = (D.β j)⁻¹ := star_circleRoot_eq_inv (D.θ j)
    rw [hinv]
    have hne : D.β j ≠ 0 := by unfold β circleRoot; exact Complex.exp_ne_zero _
    have hexp : b.val = (b.val - a.val) + a.val := by omega
    conv_rhs => rw [hexp, pow_add]
    rw [mul_assoc]
    congr 1
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]

/-- Strict positive-definiteness of `gramMatrix` over `ℝ`. -/
lemma gramMatrix_posDef (v : Fin D.m → ℝ) (hv : v ≠ 0) : 0 < BR D.gramMatrix v v := by
  -- Express `(BR G v v : ℂ)` as `∑ j, resReal j * ‖∑ a, v a * (β j)^a‖^2`
  have hC : (BR D.gramMatrix v v : ℂ) =
      ∑ j : Fin D.m, (D.resReal j : ℂ) * ((‖∑ a : Fin D.m, (v a : ℂ) * (D.β j) ^ a.val‖ ^ 2 : ℝ) : ℂ) := by
    have hBR_eq : BR D.gramMatrix v v = ∑ a : Fin D.m, ∑ b : Fin D.m, v a * (D.gramMatrix a b : ℝ) * v b := by
      simp only [BR, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hBR_eq, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, D.gramMatrix_eq_sum]
    have h1 : ∀ a b : Fin D.m,
        (v a : ℂ) * (∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ a.val *
            starRingEnd ℂ ((D.β j) ^ b.val)) * (v b : ℂ) =
        ∑ j : Fin D.m, (D.resReal j : ℂ) * ((v a : ℂ) * (D.β j) ^ a.val) *
            starRingEnd ℂ ((v b : ℂ) * (D.β j) ^ b.val) := by
      intro a b
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc
      ∑ b : Fin D.m, ∑ a : Fin D.m, ∑ j : Fin D.m,
          (D.resReal j : ℂ) * ((v a : ℂ) * (D.β j) ^ a.val) *
            starRingEnd ℂ ((v b : ℂ) * (D.β j) ^ b.val)
        = ∑ b : Fin D.m, ∑ j : Fin D.m, ∑ a : Fin D.m,
          (D.resReal j : ℂ) * ((v a : ℂ) * (D.β j) ^ a.val) *
            starRingEnd ℂ ((v b : ℂ) * (D.β j) ^ b.val) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin D.m, ∑ b : Fin D.m, ∑ a : Fin D.m,
          (D.resReal j : ℂ) * ((v a : ℂ) * (D.β j) ^ a.val) *
            starRingEnd ℂ ((v b : ℂ) * (D.β j) ^ b.val) := Finset.sum_comm
      _ = ∑ j : Fin D.m, (D.resReal j : ℂ) *
          ((‖∑ a : Fin D.m, (v a : ℂ) * (D.β j) ^ a.val‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          set z : ℂ := ∑ a : Fin D.m, (v a : ℂ) * (D.β j) ^ a.val
          have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hnorm, map_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hR : BR D.gramMatrix v v =
      ∑ j : Fin D.m, D.resReal j * ‖∑ a : Fin D.m, (v a : ℂ) * (D.β j) ^ a.val‖ ^ 2 := by
    have h := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.re_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hR]
  -- Nonvanishing of `∑ a, v a * (β j)^a` for at least one `j` (degree `< m` polynomial)
  have hex_nz : ∃ j : Fin D.m, ∑ a : Fin D.m, (v a : ℂ) * (D.β j) ^ a.val ≠ 0 := by
    by_contra hall; push_neg at hall
    let F : ℂ[X] := ∑ a : Fin D.m, C (v a : ℂ) * X ^ a.val
    have hFne : F ≠ 0 := by
      have ⟨a₀, ha₀⟩ : ∃ a₀ : Fin D.m, v a₀ ≠ 0 := Function.ne_iff.mp hv
      intro h0
      have hc : F.coeff a₀.val = (0 : ℂ[X]).coeff a₀.val := congrArg (fun p : ℂ[X] => p.coeff a₀.val) h0
      dsimp only [F] at hc
      rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff, Finset.sum_eq_single a₀] at hc
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one] at hc
        exact ha₀ (by exact_mod_cast hc)
      · intro a _ haa
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (fun h : a₀.val = a.val => haa (Fin.ext h.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    have hFdeg : F.natDegree < D.m := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (show (⊥ : ℕ) < D.m from D.hm)).mpr fun a _ =>
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (by rw [Polynomial.natDegree_X_pow]; exact a.isLt)
    have hcard : D.m ≤ F.roots.card := by
      let S : Finset ℂ := Finset.univ.image D.β
      have hScard : S.card = D.m := by
        rw [Finset.card_image_of_injective _ D.β_inj, Finset.card_univ, Fintype.card_fin]
      have hsub : S.val ⊆ F.roots := by
        intro z hz
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
        refine (Polynomial.mem_roots hFne).mpr ?_
        change F.eval (D.β j) = 0
        simp only [F, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact hall j
      have hle : S.val ≤ F.roots := (Multiset.le_iff_subset S.nodup).mpr hsub
      simpa [hScard] using Multiset.card_le_card hle
    have := Polynomial.card_roots' F
    omega
  obtain ⟨j₀, hj₀⟩ := hex_nz
  refine Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (D.resReal_pos j)) (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (D.resReal_pos j₀) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))⟩

/-! ### 4. Companion matrix `B₀` and reflection `refl_e₀` -/

/-- Companion matrix `B₀` of `Q` acting on `ℤ^m`: `B₀ e_i = e_{i+1}`, `B₀ e_{m-1} = -∑ Q_k e_k`. -/
def companionB : Matrix (Fin D.m) (Fin D.m) ℤ :=
  fun i j =>
    if j.val + 1 < D.m then
      if i.val = j.val + 1 then 1 else 0
    else
      -Q.coeff i.val

lemma companionB_mulVec_single (j : Fin D.m) :
    D.companionB *ᵥ Pi.single j 1 =
      if hj : j.val + 1 < D.m then Pi.single ⟨j.val + 1, hj⟩ 1
      else fun i => -Q.coeff i.val := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionB, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hj : j.val + 1 < D.m
  · simp only [dif_pos hj, if_pos hj, Pi.single_apply]
    by_cases h1 : i.val = j.val + 1
    · rw [if_pos h1, if_pos (Fin.ext h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Fin.val h))]
  · simp only [dif_neg hj, if_neg hj]

/-- `B₀ᵀ` has Vandermonde eigenvector `w_j(i) = (β j)^i` with eigenvalue `β j`. -/
lemma companionB_transpose_eigenvector (j : Fin D.m) :
    (D.companionB.map (Int.castRingHom ℂ))ᵀ *ᵥ (fun i : Fin D.m => (D.β j) ^ i.val) =
      D.β j • (fun i : Fin D.m => (D.β j) ^ i.val) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, companionB,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with ha
  · rw [Finset.sum_eq_single ⟨a.val + 1, ha⟩]
    · simp [pow_succ']
    · intro k _ hk
      have hne : k.val ≠ a.val + 1 := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have ham : a.val = D.m - 1 := by omega
    have hQ0 := D.Q_eval_β j
    have hQdeg : (Q.map (Int.castRingHom ℂ)).natDegree < D.m + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [D.hQd]; omega)
    rw [Polynomial.eval_eq_sum_range' hQdeg] at hQ0
    rw [Finset.sum_range_succ, Polynomial.coeff_map, Int.coe_castRingHom] at hQ0
    dsimp only at hQ0
    have hQtop : Q.coeff D.m = 1 := by rw [← D.hQd]; exact D.hQm.leadingCoeff
    rw [hQtop, Int.cast_one, one_mul] at hQ0
    have hsum : ∑ i : Fin D.m, (-(Q.coeff i.val) : ℤ) * (D.β j) ^ i.val = (D.β j) ^ D.m := by
      have hfin : ∑ i : Fin D.m, ((Q.coeff i.val : ℤ) : ℂ) * (D.β j) ^ i.val =
          ∑ k ∈ Finset.range D.m, (Q.map (Int.castRingHom ℂ)).coeff k * (D.β j) ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k => ((Q.coeff k : ℤ) : ℂ) * (D.β j) ^ k)]
        refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map, Int.coe_castRingHom]
      have hneg : ∑ i : Fin D.m, ((-(Q.coeff i.val) : ℤ) : ℂ) * (D.β j) ^ i.val =
          - ∑ i : Fin D.m, ((Q.coeff i.val : ℤ) : ℂ) * (D.β j) ^ i.val := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hneg, hfin]; linear_combination -hQ0
    have hexp : D.m = a.val + 1 := by omega
    simpa [hexp, pow_succ'] using hsum

/-- `companionB` is an isometry of `(ℤ^m, gramMatrix)`. -/
lemma companionB_isometry (u v : Fin D.m → ℤ) :
    BZ D.gramMatrix (D.companionB *ᵥ u) (D.companionB *ᵥ v) = BZ D.gramMatrix u v := by
  -- Check on matrix entries `B₀ᵀ G B₀ = G` over `ℂ` using the Vandermonde eigenvectors!
  suffices hentry : ∀ a b : Fin D.m,
      BZ D.gramMatrix (D.companionB *ᵥ Pi.single a 1) (D.companionB *ᵥ Pi.single b 1) =
        D.gramMatrix a b by
    have hu : u = ∑ a : Fin D.m, u a • Pi.single a 1 := by
      ext i; simp [Pi.single_apply]
    have hv : v = ∑ b : Fin D.m, v b • Pi.single b 1 := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hu, hv]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, BZ_sum_left, BZ_sum_right,
      BZ_smul_left, BZ_smul_right, hentry]
    simp only [BZ, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  intro a b
  -- Cast to `ℂ` and use `B₀ᵀ w_j = β_j w_j` and `|β_j| = 1`!
  have hC : ((BZ D.gramMatrix (D.companionB *ᵥ Pi.single a 1)
      (D.companionB *ᵥ Pi.single b 1) : ℤ) : ℂ) = (D.gramMatrix a b : ℂ) := by
    have hBZ_exp : BZ D.gramMatrix (D.companionB *ᵥ Pi.single a 1) (D.companionB *ᵥ Pi.single b 1) =
        ∑ i : Fin D.m, ∑ k : Fin D.m,
          (D.companionB *ᵥ Pi.single a 1) i * D.gramMatrix i k * (D.companionB *ᵥ Pi.single b 1) k := by
      simp only [BZ, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hBZ_exp]
    push_cast
    simp_rw [D.gramMatrix_eq_sum]
    have hmul : ∀ c : Fin D.m, ∀ j : Fin D.m,
        ∑ i : Fin D.m, (((D.companionB *ᵥ Pi.single c 1) i : ℤ) : ℂ) * (D.β j) ^ i.val =
          D.β j * (D.β j) ^ c.val := by
      intro c j
      have heig := congrFun (D.companionB_transpose_eigenvector j) c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul] at heig
      rw [← heig]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : ∑ i : Fin D.m, ∑ k : Fin D.m,
        (((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) *
        (∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ i.val * starRingEnd ℂ ((D.β j) ^ k.val)) *
        (((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ) =
        ∑ j : Fin D.m, (D.resReal j : ℂ) *
          (∑ i : Fin D.m, (((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) * (D.β j) ^ i.val) *
          starRingEnd ℂ (∑ k : Fin D.m, (((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ) * (D.β j) ^ k.val) := by
      calc
        ∑ i : Fin D.m, ∑ k : Fin D.m,
            (((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) *
            (∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ i.val * starRingEnd ℂ ((D.β j) ^ k.val)) *
            (((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ)
          = ∑ i : Fin D.m, ∑ k : Fin D.m, ∑ j : Fin D.m,
            (D.resReal j : ℂ) * ((((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) * (D.β j) ^ i.val) *
            starRingEnd ℂ ((((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ) * (D.β j) ^ k.val) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul, map_intCast]; ring
        _ = ∑ i : Fin D.m, ∑ j : Fin D.m, ∑ k : Fin D.m,
            (D.resReal j : ℂ) * ((((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) * (D.β j) ^ i.val) *
            starRingEnd ℂ ((((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ) * (D.β j) ^ k.val) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin D.m, ∑ i : Fin D.m, ∑ k : Fin D.m,
            (D.resReal j : ℂ) * ((((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) * (D.β j) ^ i.val) *
            starRingEnd ℂ ((((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ) * (D.β j) ^ k.val) :=
              Finset.sum_comm
        _ = ∑ j : Fin D.m, (D.resReal j : ℂ) *
            (∑ i : Fin D.m, (((D.companionB *ᵥ Pi.single a 1) i : ℤ) : ℂ) * (D.β j) ^ i.val) *
            starRingEnd ℂ (∑ k : Fin D.m, (((D.companionB *ᵥ Pi.single b 1) k : ℤ) : ℂ) * (D.β j) ^ k.val) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_sum, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmul a j, hmul b j, map_mul]
    have hinv : starRingEnd ℂ (D.β j) = (D.β j)⁻¹ := star_circleRoot_eq_inv (D.θ j)
    rw [hinv]
    have hne : D.β j ≠ 0 := by unfold β circleRoot; exact Complex.exp_ne_zero _
    have h1β : D.β j * (D.β j)⁻¹ = 1 := mul_inv_cancel₀ hne
    linear_combination (D.resReal j : ℂ) * (D.β j) ^ a.val * starRingEnd ℂ ((D.β j) ^ b.val) * h1β
  exact_mod_cast hC

/-- Helper: if `M : Matrix (Fin n) (Fin n) ℂ` has `M *ᵥ v = μ • v` with `v ≠ 0`, then `M.charpoly.eval μ = 0`. -/
lemma charpoly_eval_eq_zero_of_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (hv : v ≠ 0) (μ : ℂ) (heig : M *ᵥ v = μ • v) :
    M.charpoly.eval μ = 0 := by
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have haeval : ∀ F : ℂ[X], (Polynomial.aeval M F) *ᵥ v = (F.eval μ) • v := by
    intro F
    induction F using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      have hsc : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c * M ^ k) *ᵥ v = c • ((M ^ k) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [hsc, hpow k, smul_smul, Polynomial.eval_monomial]
  have h0 := haeval M.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  rcases smul_eq_zero.mp h0.symm with hc | hv0
  · exact hc
  · exact (hv hv0).elim

/-- Helper: a monic degree-`n` polynomial over `ℂ` vanishing at `n` distinct points equals their linear product. -/
lemma monic_eq_prod_of_distinct_roots {n : ℕ} (F : ℂ[X]) (hFm : F.Monic) (hFd : F.natDegree = n)
    (r : Fin n → ℂ) (hr_inj : Function.Injective r) (hr_root : ∀ i, F.eval (r i) = 0) :
    F = ∏ i : Fin n, (X - C (r i)) := by
  let G : ℂ[X] := ∏ i : Fin n, (X - C (r i))
  have hGm : G.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hGd : G.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  suffices h0 : F - G = 0 from sub_eq_zero.mp h0
  by_contra hne
  have hdeg_lt : (F - G).natDegree < n := by
    have hle : (F - G).natDegree ≤ n :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hFd.le hGd.le)
    have htop : (F - G).coeff n = 0 := by
      rw [Polynomial.coeff_sub]
      have h1 : F.coeff n = 1 := by rw [← hFd]; exact hFm.leadingCoeff
      have h2 : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
      rw [h1, h2, sub_self]
    by_contra hge
    have heq : (F - G).natDegree = n := by omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, heq] at hlc
    exact hlc htop
  have hcard : n ≤ (F - G).roots.card := by
    let S : Finset ℂ := Finset.univ.image r
    have hScard : S.card = n := by
      rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
    have hsub : S.val ⊆ (F - G).roots := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
      refine (Polynomial.mem_roots hne).mpr ?_
      change (F - G).eval (r i) = 0
      rw [Polynomial.eval_sub, hr_root i, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), sub_self]
    simpa [hScard] using Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have := Polynomial.card_roots' (F - G)
  omega

/-- Characteristic polynomial of `companionB` is `Q`. -/
lemma companionB_charpoly : D.companionB.charpoly = Q := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_transpose, D.hQfac]
  apply monic_eq_prod_of_distinct_roots
  · exact Matrix.charpoly_monic _
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · exact D.β_inj
  · intro j
    have hv_ne : (fun i : Fin D.m => (D.β j) ^ i.val) ≠ 0 := by
      intro h; have := congrFun h ⟨0, D.hm⟩; simp at this
    exact charpoly_eval_eq_zero_of_eigenvector _ _ hv_ne (D.β j) (D.companionB_transpose_eigenvector j)

/-- Reflection matrix `refl_{e₀}(v) = v - (BZ G e₀ v) • e₀` along the root `e₀ = Pi.single 0 1`. -/
def reflE0 : Matrix (Fin D.m) (Fin D.m) ℤ :=
  fun i j => (if i = j then 1 else 0) - (if i.val = 0 then D.gramMatrix ⟨0, D.hm⟩ j else 0)

lemma reflE0_mulVec (v : Fin D.m → ℤ) :
    D.reflE0 *ᵥ v = v - BZ D.gramMatrix (Pi.single ⟨0, D.hm⟩ 1) v • Pi.single ⟨0, D.hm⟩ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, reflE0, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, D.hm⟩ := Fin.ext hi
    simp only [if_pos hi, if_pos hi0, mul_one, BZ, dotProduct, Matrix.mulVec, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hi0 : i ≠ ⟨0, D.hm⟩ := fun h => hi (congrArg Fin.val h)
    simp only [if_neg hi, if_neg hi0, mul_zero, Finset.sum_const_zero]

/-- Characteristic polynomial of `companionB * reflE0` is `P`. -/
lemma companionB_mul_reflE0_charpoly : (D.companionB * D.reflE0).charpoly = P := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_transpose, D.hPfac]
  apply monic_eq_prod_of_distinct_roots
  · exact Matrix.charpoly_monic _
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · exact D.α_inj
  · intro k
    -- Explicit eigenvector `y_k(i) = ∑ j, resReal j / (β j - α k) * (β j)^i` of `(B₀ * reflE0)ᵀ`!
    let y : Fin D.m → ℂ := fun i => ∑ j : Fin D.m, (D.resReal j : ℂ) / (D.β j - D.α k) * (D.β j) ^ i.val
    let BC : Matrix (Fin D.m) (Fin D.m) ℂ := D.companionB.map (Int.castRingHom ℂ)
    let RC : Matrix (Fin D.m) (Fin D.m) ℂ := D.reflE0.map (Int.castRingHom ℂ)
    have hBCy : BCᵀ *ᵥ y = (fun i => (D.gramMatrix ⟨0, D.hm⟩ i : ℂ)) + D.α k • y := by
      ext i
      have hlin : BCᵀ *ᵥ y = ∑ j : Fin D.m, ((D.resReal j : ℂ) / (D.β j - D.α k)) •
          (BCᵀ *ᵥ (fun a : Fin D.m => (D.β j) ^ a.val)) := by
        have hy_sum : y = ∑ j : Fin D.m, ((D.resReal j : ℂ) / (D.β j - D.α k)) •
            (fun a : Fin D.m => (D.β j) ^ a.val) := by
          ext a; simp [y]
        rw [hy_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => Matrix.mulVec_smul _ _ _
      rw [hlin]
      dsimp only [BC]
      simp only [D.companionB_transpose_eigenvector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply]
      have hG0 : (D.gramMatrix ⟨0, D.hm⟩ i : ℂ) = ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ i.val := by
        unfold gramMatrix
        have hnat : Int.natAbs ((0 : ℤ) - i.val) = i.val := by omega
        rw [show (⟨0, D.hm⟩ : Fin D.m).val = 0 from rfl, Nat.cast_zero, hnat, D.momentSeq_eq_sum]
      rw [hG0, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : D.β j - D.α k ≠ 0 := sub_ne_zero.mpr (D.β_ne_α j k)
      field_simp [hne]
      ring
    have hBCy0 : (BCᵀ *ᵥ y) ⟨0, D.hm⟩ = 1 := by
      -- Evaluate `partial_fraction_poly` at `α k`!
      have heval := congrArg (Polynomial.eval (D.α k)) D.partial_fraction_poly
      simp only [Polynomial.eval_sub, D.P_eval_α k, zero_sub, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_C] at heval
      have hQα_ne : (Q.map (Int.castRingHom ℂ)).eval (D.α k) ≠ 0 := D.Q_eval_α_ne_zero k
      have hLj : ∀ j : Fin D.m, (D.lagrangePoly j).eval (D.α k) =
          (Q.map (Int.castRingHom ℂ)).eval (D.α k) / (D.α k - D.β j) := by
        intro j
        have h := congrArg (Polynomial.eval (D.α k)) (D.lagrangePoly_mul_linear j)
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
        exact eq_div_of_mul_eq (sub_ne_zero.mpr (D.β_ne_α j k).symm) (by rw [mul_comm]; exact h)
      have hsum1 : ∑ j : Fin D.m, (D.resReal j : ℂ) * D.β j / (D.β j - D.α k) = 1 := by
        have hmul_sum : (Q.map (Int.castRingHom ℂ)).eval (D.α k) *
            (∑ j : Fin D.m, (D.resReal j : ℂ) * D.β j / (D.β j - D.α k)) =
            (Q.map (Int.castRingHom ℂ)).eval (D.α k) := by
          rw [Finset.mul_sum]
          have hterm : ∀ j : Fin D.m,
              (Q.map (Int.castRingHom ℂ)).eval (D.α k) * ((D.resReal j : ℂ) * D.β j / (D.β j - D.α k)) =
              -((D.resReal j : ℂ) * D.β j * (D.lagrangePoly j).eval (D.α k)) := by
            intro j
            rw [hLj j]
            have hne : D.β j - D.α k ≠ 0 := sub_ne_zero.mpr (D.β_ne_α j k)
            have hne' : D.α k - D.β j ≠ 0 := sub_ne_zero.mpr (D.β_ne_α j k).symm
            field_simp [hne, hne']; ring
          simp_rw [hterm, Finset.sum_neg_distrib]
          linear_combination heval
        exact mul_left_cancel₀ hQα_ne (by simpa using hmul_sum)
      rw [hBCy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, pow_zero, mul_one]
      have hG00 : (D.gramMatrix ⟨0, D.hm⟩ ⟨0, D.hm⟩ : ℂ) = 2 := by rw [D.gramMatrix_diag]; norm_num
      rw [hG00, ← hsum1]
      have hsum2 : (2 : ℂ) = ∑ j : Fin D.m, (D.resReal j : ℂ) := by
        have := congrArg (Complex.ofReal) D.sum_resReal
        simpa using this.symm
      rw [hsum2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : D.β j - D.α k ≠ 0 := sub_ne_zero.mpr (D.β_ne_α j k)
      field_simp [hne]; ring
    have hy_ne : y ≠ 0 := by
      intro hy0
      have h0 := congrFun hBCy ⟨0, D.hm⟩
      rw [hBCy0, hy0] at h0
      simp only [Pi.add_apply, Pi.zero_apply, smul_zero, add_zero, D.gramMatrix_diag] at h0
      norm_num at h0
    have heig : ((D.companionB * D.reflE0).map (Int.castRingHom ℂ))ᵀ *ᵥ y = D.α k • y := by
      have hmap : ((D.companionB * D.reflE0).map (Int.castRingHom ℂ))ᵀ = RCᵀ * BCᵀ := by
        rw [Matrix.map_mul, Matrix.transpose_mul]
      rw [hmap, ← Matrix.mulVec_mulVec]
      ext i
      have hRCt : ∀ z : Fin D.m → ℂ, (RCᵀ *ᵥ z) i =
          z i - (D.gramMatrix ⟨0, D.hm⟩ i : ℂ) * z ⟨0, D.hm⟩ := by
        intro z
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RC, Matrix.map_apply,
          reflE0, Int.coe_castRingHom, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
          sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        congr 1
        rw [Finset.sum_eq_single ⟨0, D.hm⟩]
        · rw [if_pos rfl]
        · intro a _ ha
          rw [if_neg (fun h => ha (Fin.ext h))]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hRCt, hBCy0, mul_one, hBCy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact charpoly_eval_eq_zero_of_eigenvector _ y hy_ne (D.α k) heig

/-! ### 5. Primitivity implies connected norm-2 root system -/

/-- Lagrange-Vandermonde uniqueness: if `∑ j, a_j * r_j^n = 0` for all `n < m` and `r` is injective,
then `a = 0`. -/
lemma vandermonde_zero {m : ℕ} (r a : Fin m → ℂ) (hr : Function.Injective r)
    (hsum : ∀ n : ℕ, n < m → ∑ j : Fin m, a j * (r j) ^ n = 0) :
    ∀ i : Fin m, a i = 0 := by
  intro i
  let L : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (r j))
  have hLdeg : L.natDegree < m := by
    have hle : L.natDegree ≤ m - 1 := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have h1 : ∀ j ∈ Finset.univ.erase i, (X - C (r j) : ℂ[X]).natDegree = 1 := fun j _ =>
        Polynomial.natDegree_X_sub_C _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      simp
    have := i.isLt; omega
  have h0 : ∑ j : Fin m, a j * L.eval (r j) = 0 := by
    have h1 : ∑ j : Fin m, a j * L.eval (r j) =
        ∑ n ∈ Finset.range m, L.coeff n * (∑ j : Fin m, a j * (r j) ^ n) := by
      have h2 : ∀ j : Fin m, L.eval (r j) = ∑ n ∈ Finset.range m, L.coeff n * (r j) ^ n :=
        fun j => Polynomial.eval_eq_sum_range' hLdeg (r j)
      simp_rw [h2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    exact Finset.sum_eq_zero fun n hn => by rw [hsum n (Finset.mem_range.mp hn), mul_zero]
  rw [Finset.sum_eq_single i] at h0
  · have hLi_ne : L.eval (r i) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hr h).symm
    exact (mul_eq_zero.mp h0).resolve_right hLi_ne
  · intro j _ hji
    have hLj : L.eval (r j) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp)
    rw [hLj, mul_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- If `momentSeq P Q m n = 0` for all `k ∤ n` (`k ≥ 2`), then `(P, Q)` is a `k`-th power dilation
`(P'(X^k), Q'(X^k))`, contradicting `PrimitiveInterlacingPair P Q`. -/
lemma power_comp_of_moment_period {k : ℕ} (hk : 2 ≤ k)
    (hzero : ∀ n : ℕ, ¬ (k ∣ n) → momentSeq P Q D.m n = 0) :
    ∃ (P' Q' : ℤ[X]), P = P'.comp (X ^ k) ∧ Q = Q'.comp (X ^ k) := by
  let ζ : ℂ := circleRoot (2 * Real.pi / k)
  have hζk : ζ ^ k = 1 := by
    unfold ζ
    rw [← circleRoot_nsmul]
    have hmul : (k : ℝ) * (2 * Real.pi / k) = 2 * Real.pi :=
      mul_div_cancel₀ _ (by positivity)
    rw [hmul, circleRoot, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 0 := by unfold ζ circleRoot; exact Complex.exp_ne_zero _
  have hζ_pow_ne : ∀ r : ℕ, 0 < r → r < k → ζ ^ r ≠ 1 := by
    intro r hr1 hr2 h1
    unfold ζ at h1
    rw [← circleRoot_nsmul, ← circleRoot_zero] at h1
    have hlt : (r : ℝ) * (2 * Real.pi / k) < 2 * Real.pi := by
      have hkpos : (0 : ℝ) < k := by positivity
      have hrlt : (r : ℝ) < k := by exact_mod_cast hr2
      have := mul_lt_mul_of_pos_right hrlt (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hkpos)
      rwa [mul_div_cancel₀ _ hkpos.ne'] at this
    have hpos : 0 < (r : ℝ) * (2 * Real.pi / k) := by positivity
    have heq := circleRoot_injective_on ⟨le_of_lt hpos, hlt⟩ ⟨le_refl 0, by positivity⟩ h1
    linarith
  -- Step 1: `∑ j, resReal j * (ζ * β j)^n = s_n` for all `n`
  have hrot_mom : ∀ n : ℕ, ∑ j : Fin D.m, (D.resReal j : ℂ) * (ζ * D.β j) ^ n = (momentSeq P Q D.m n : ℂ) := by
    intro n
    simp_rw [mul_pow, ← mul_assoc, mul_right_comm _ (ζ ^ n), ← Finset.sum_mul, ← D.momentSeq_eq_sum n]
    by_cases hd : k ∣ n
    · obtain ⟨q, rfl⟩ := hd
      rw [pow_mul, hζk, one_pow, mul_one]
    · rw [hzero n hd, Int.cast_zero, zero_mul]
  -- Step 2: `Q_ℂ.eval (ζ * β j) = 0` for all `j` via Vandermonde
  have hQ_rot : ∀ j : Fin D.m, (Q.map (Int.castRingHom ℂ)).eval (ζ * D.β j) = 0 := by
    have hv := vandermonde_zero (fun j => ζ * D.β j)
      (fun j => (D.resReal j : ℂ) * (Q.map (Int.castRingHom ℂ)).eval (ζ * D.β j))
      (fun a b hab => D.β_inj (mul_left_cancel₀ hζ_ne hab))
      (fun n _ => by
        have h1 : ∑ j : Fin D.m, (D.resReal j : ℂ) * (Q.map (Int.castRingHom ℂ)).eval (ζ * D.β j) *
            (ζ * D.β j) ^ n =
            ∑ t ∈ Finset.range (D.m + 1), (Q.coeff t : ℂ) *
              (∑ j : Fin D.m, (D.resReal j : ℂ) * (ζ * D.β j) ^ (t + n)) := by
          have hQdeg : (Q.map (Int.castRingHom ℂ)).natDegree < D.m + 1 :=
            lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [D.hQd]; omega)
          have hE : ∀ j : Fin D.m, (Q.map (Int.castRingHom ℂ)).eval (ζ * D.β j) =
              ∑ t ∈ Finset.range (D.m + 1), (Q.coeff t : ℂ) * (ζ * D.β j) ^ t := fun j => by
            rw [Polynomial.eval_eq_sum_range' hQdeg]
            refine Finset.sum_congr rfl fun t _ => by rw [Polynomial.coeff_map, Int.coe_castRingHom]
          simp_rw [hE, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
        rw [h1]
        simp_rw [hrot_mom, D.momentSeq_eq_sum]
        have h2 : ∑ t ∈ Finset.range (D.m + 1), (Q.coeff t : ℂ) *
            (∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ (t + n)) =
            ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ n *
              (Q.map (Int.castRingHom ℂ)).eval (D.β j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hQdeg : (Q.map (Int.castRingHom ℂ)).natDegree < D.m + 1 :=
            lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [D.hQd]; omega)
          rw [Polynomial.eval_eq_sum_range' hQdeg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [Polynomial.coeff_map, Int.coe_castRingHom, pow_add]; ring
        rw [h2]
        exact Finset.sum_eq_zero fun j _ => by rw [D.Q_eval_β j, mul_zero])
    intro j
    have h0 := hv j
    have hc_ne : (D.resReal j : ℂ) ≠ 0 := by exact_mod_cast (D.resReal_pos j).ne'
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  -- Step 3: `Q_ℂ = ∏ j, (X - C (ζ * β j))`, compare with `Q_ℂ.comp (C ζ⁻¹ * X)`
  have hQ_eq : Q.map (Int.castRingHom ℂ) = ∏ j : Fin D.m, (X - C (ζ * D.β j)) :=
    monic_eq_prod_of_distinct_roots _ (D.hQm.map _) (by rw [D.hQm.natDegree_map, D.hQd])
      (fun j => ζ * D.β j) (fun a b hab => D.β_inj (mul_left_cancel₀ hζ_ne hab)) hQ_rot
  have hQ_scale : Q.map (Int.castRingHom ℂ) =
      C (ζ ^ D.m) * (Q.map (Int.castRingHom ℂ)).comp (C ζ⁻¹ * X) := by
    conv_rhs => rw [D.hQfac, Polynomial.prod_comp]
    rw [hQ_eq]
    have hmul : C (ζ ^ D.m) * ∏ i : Fin D.m, (C ζ⁻¹ * X - C (D.β i)) =
        ∏ i : Fin D.m, (C ζ * (C ζ⁻¹ * X - C (D.β i))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    change _ = C (ζ ^ D.m) * ∏ i : Fin D.m, (C ζ⁻¹ * X - C (D.β i))
    rw [hmul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hζ_ne, map_one, one_mul, ← map_mul]
  -- Evaluate at `0` to get `ζ^m = 1` (hence `k ∣ m`)
  have hζm : ζ ^ D.m = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hQ_scale
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_X, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Int.coe_castRingHom, D.Q_coeff_zero, Int.cast_neg, Int.cast_one] at h0
    linear_combination h0
  have hkm : k ∣ D.m := by
    by_contra hnd
    have hmod_pos : 0 < D.m % k := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hmod_lt : D.m % k < k := Nat.mod_lt D.m (by omega)
    have h1 : ζ ^ (D.m % k) = 1 := by
      have hdiv := (Nat.div_add_mod D.m k).symm
      rw [hdiv, pow_add, pow_mul, hζk, one_pow, one_mul] at hζm
      exact hζm
    exact hζ_pow_ne (D.m % k) hmod_pos hmod_lt h1
  -- Step 4: `Q.coeff i = 0` for all `k ∤ i`
  have hQ_coeff_zero : ∀ i : ℕ, ¬ (k ∣ i) → Q.coeff i = 0 := by
    intro i hi
    have hc : (Q.map (Int.castRingHom ℂ)).coeff i =
        (C (ζ ^ D.m) * (Q.map (Int.castRingHom ℂ)).comp (C ζ⁻¹ * X)).coeff i :=
      congrArg (fun F : ℂ[X] => F.coeff i) hQ_scale
    rw [hζm, map_one, one_mul] at hc
    have hcomp_c : ((Q.map (Int.castRingHom ℂ)).comp (C ζ⁻¹ * X)).coeff i =
        (Q.coeff i : ℂ) * (ζ⁻¹) ^ i := by
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, Int.coe_castRingHom]
    rw [Polynomial.coeff_map, Int.coe_castRingHom, hcomp_c] at hc
    have hne1 : (ζ⁻¹) ^ i ≠ 1 := by
      intro h1
      have hζi : ζ ^ i = 1 := by
        rw [inv_pow] at h1
        exact inv_eq_one.mp h1
      have hmod_pos : 0 < i % k := Nat.pos_of_ne_zero (fun h => hi (Nat.dvd_of_mod_eq_zero h))
      have hmod_lt : i % k < k := Nat.mod_lt i (by omega)
      have hdiv := (Nat.div_add_mod i k).symm
      rw [hdiv, pow_add, pow_mul, hζk, one_pow, one_mul] at hζi
      exact hζ_pow_ne (i % k) hmod_pos hmod_lt hζi
    have h0 : (Q.coeff i : ℂ) * ((ζ⁻¹) ^ i - 1) = 0 := by linear_combination -hc
    have hQ0 : (Q.coeff i : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne1)
    exact_mod_cast hQ0
  -- Step 5: `P.coeff i = 0` for all `k ∤ i` (from the moment recurrence!)
  have hP_coeff_zero : ∀ i : ℕ, ¬ (k ∣ i) → P.coeff i = 0 := by
    intro i hi
    by_cases him : D.m ≤ i
    · by_cases heq : i = D.m
      · exfalso; exact hi (heq ▸ hkm)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [D.hPd]; omega)
    · set r := D.m - i
      have hr1 : 1 ≤ r := by omega
      have hrm : r ≤ D.m := by omega
      have hnr : ¬ (k ∣ r) := by
        intro hdr
        have : i = D.m - r := by omega
        exact hi (this ▸ Nat.dvd_sub hkm hdr)
      have hmom := hzero r hnr
      have hrec : momentSeq P Q D.m r =
          (P - Q).coeff (D.m - r) - ∑ t ∈ Finset.Ico 1 r, Q.coeff (D.m - t) * momentSeq P Q D.m (r - t) := by
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have hr'_le : r' + 1 ≤ D.m := by omega
        rw [hr']
        exact momentSeq_succ_le P Q D.m r' hr'_le
      have hsum0 : ∑ t ∈ Finset.Ico 1 r, Q.coeff (D.m - t) * momentSeq P Q D.m (r - t) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht_lt : t < r := (Finset.mem_Ico.mp ht).2
        by_cases hkt : k ∣ t
        · have hkn : ¬ (k ∣ r - t) := by
            intro h
            have heq : r = (r - t) + t := by omega
            exact hnr (heq ▸ dvd_add h hkt)
          rw [hzero (r - t) hkn, mul_zero]
        · have hkmt : ¬ (k ∣ D.m - t) := by
            intro h
            have heq : t = D.m - (D.m - t) := by omega
            exact hkt (heq ▸ Nat.dvd_sub hkm h)
          rw [hQ_coeff_zero (D.m - t) hkmt, zero_mul]
      rw [hmom, hsum0, sub_zero, show D.m - r = i by omega, Polynomial.coeff_sub,
        hQ_coeff_zero i hi, sub_zero] at hrec
      exact hrec.symm
  -- Step 6: Build `P', Q'` directly
  let P' : ℤ[X] := ∑ j ∈ Finset.range (D.m / k + 1), C (P.coeff (k * j)) * X ^ j
  let Q' : ℤ[X] := ∑ j ∈ Finset.range (D.m / k + 1), C (Q.coeff (k * j)) * X ^ j
  have hbuild : ∀ F : ℤ[X], F.natDegree ≤ D.m → (∀ i, ¬ (k ∣ i) → F.coeff i = 0) →
      F = (∑ j ∈ Finset.range (D.m / k + 1), C (F.coeff (k * j)) * X ^ j).comp (X ^ k) := by
    intro F hFd hFz
    ext i
    rw [Polynomial.sum_comp, Polynomial.finset_sum_coeff]
    have hterm : ∀ j : ℕ, ((C (F.coeff (k * j)) * X ^ j).comp (X ^ k)).coeff i =
        if k * j = i then F.coeff (k * j) else 0 := by
      intro j
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : k * j = i
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    simp_rw [hterm]
    by_cases hki : k ∣ i
    · by_cases hi_le : i ≤ D.m
      · obtain ⟨q, rfl⟩ := hki
        have hq_mem : q ∈ Finset.range (D.m / k + 1) := by
          rw [Finset.mem_range]
          have : q ≤ D.m / k := Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hi_le)
          omega
        rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hjq; rw [if_neg (fun h => hjq (Nat.eq_of_mul_eq_mul_left (by omega) h))]
        · intro h; exact (h hq_mem).elim
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        symm; refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg]; intro hkj
        have hjlt := Finset.mem_range.mp hj
        have : k * j ≤ D.m := by
          have h1 : j ≤ D.m / k := by omega
          calc k * j ≤ k * (D.m / k) := Nat.mul_le_mul_left k h1
            _ ≤ D.m := Nat.mul_div_le D.m k
        omega
    · rw [hFz i hki]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]; intro hkj; exact hki ⟨j, hkj.symm⟩
  exact ⟨P', Q', hbuild P D.hPd.le hP_coeff_zero, hbuild Q D.hQd.le hQ_coeff_zero⟩

/-- **Primitivity implies connected norm-2 root system:**
If `PrimitiveInterlacingPair P Q`, every two norm-2 roots of `(ℤ^m, gramMatrix)` lie in the same
connected component of the non-orthogonality graph. -/
theorem root_connected_of_primitive (hprim : PrimitiveInterlacingPair P Q) :
    ∀ u v : Fin D.m → ℤ, BZ D.gramMatrix u u = 2 → BZ D.gramMatrix v v = 2 →
      Relation.ReflTransGen
        (fun a b => BZ D.gramMatrix a a = 2 ∧ BZ D.gramMatrix b b = 2 ∧ BZ D.gramMatrix a b ≠ 0) u v := by
  let adj : (Fin D.m → ℤ) → (Fin D.m → ℤ) → Prop :=
    fun a b => BZ D.gramMatrix a a = 2 ∧ BZ D.gramMatrix b b = 2 ∧ BZ D.gramMatrix a b ≠ 0
  have hadj_symm : ∀ a b, adj a b → adj b a := fun a b ⟨ha, hb, hab⟩ =>
    ⟨hb, ha, by rwa [BZ_symm D.gramMatrix_transpose]⟩
  have hrtg_symm : ∀ a b, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .trans (.single (hadj_symm _ _ hbc)) ih
  -- `B₀` preserves `adj` and `ReflTransGen adj`
  have hB_pow_iso : ∀ n u v,
      BZ D.gramMatrix ((D.companionB ^ n) *ᵥ u) ((D.companionB ^ n) *ᵥ v) = BZ D.gramMatrix u v := by
    intro n
    induction n with
    | zero => intro u v; simp
    | succ n ih =>
      intro u v
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, D.companionB_isometry, ih]
  have hB_rtg : ∀ n a b, Relation.ReflTransGen adj a b →
      Relation.ReflTransGen adj ((D.companionB ^ n) *ᵥ a) ((D.companionB ^ n) *ᵥ b) := by
    intro n a b h
    induction h with
    | refl => exact .refl
    | tail _ hcd ih =>
      refine ih.tail ⟨?_, ?_, ?_⟩
      · rw [hB_pow_iso]; exact hcd.1
      · rw [hB_pow_iso]; exact hcd.2.1
      · rw [hB_pow_iso]; exact hcd.2.2
  -- First show `e₀ = Pi.single 0 1` has `ReflTransGen adj e₀ (B₀ *ᵥ e₀)`!
  let e0 : Fin D.m → ℤ := Pi.single ⟨0, D.hm⟩ 1
  have he0_norm : BZ D.gramMatrix e0 e0 = 2 := by
    rw [BZ_single_single, D.gramMatrix_diag]
  have hB_orbit_norm : ∀ n : ℕ, BZ D.gramMatrix ((D.companionB ^ n) *ᵥ e0) ((D.companionB ^ n) *ᵥ e0) = 2 :=
    fun n => by rw [hB_pow_iso, he0_norm]
  -- Existence of `k ≥ 1` with `ReflTransGen adj e0 (B₀^k *ᵥ e0)` by finiteness of norm-2 roots
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ Relation.ReflTransGen adj e0 ((D.companionB ^ k) *ᵥ e0) := by
    have hfin := roots_finite D.gramMatrix D.gramMatrix_posDef
    let f : ℕ → {v : Fin D.m → ℤ // BZ D.gramMatrix v v = 2} :=
      fun n => ⟨(D.companionB ^ n) *ᵥ e0, hB_orbit_norm n⟩
    haveI : Finite {v : Fin D.m → ℤ // BZ D.gramMatrix v v = 2} := hfin.to_subtype
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hval : (D.companionB ^ a) *ᵥ e0 = (D.companionB ^ b) *ᵥ e0 := congrArg Subtype.val hab
    clear hab
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hval.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    -- Since `B₀^a *ᵥ e0 = B₀^b *ᵥ e0 = B₀^a *ᵥ (B₀^(b-a) *ᵥ e0)` and `B₀^a` is an isometry, `e0 = B₀^(b-a) *ᵥ e0`!
    have hdiff : BZ D.gramMatrix (e0 - (D.companionB ^ (b - a)) *ᵥ e0)
        (e0 - (D.companionB ^ (b - a)) *ᵥ e0) = 0 := by
      have h1 : (D.companionB ^ a) *ᵥ (e0 - (D.companionB ^ (b - a)) *ᵥ e0) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_add,
          show a + (b - a) = b by omega, hval, sub_self]
      rw [← hB_pow_iso a, h1, BZ_zero_left]
    have heq : e0 = (D.companionB ^ (b - a)) *ᵥ e0 := by
      by_contra hne'
      have hpos := BZ_pos_of_BR_pos D.gramMatrix_posDef _ (sub_ne_zero.mpr hne')
      omega
    rw [← heq]
  classical
  let k := Nat.find hex_k
  have hk_spec : 1 ≤ k ∧ Relation.ReflTransGen adj e0 ((D.companionB ^ k) *ᵥ e0) := Nat.find_spec hex_k
  have hk_min : ∀ r : ℕ, 1 ≤ r → r < k → ¬ Relation.ReflTransGen adj e0 ((D.companionB ^ r) *ᵥ e0) :=
    fun r hr1 hr2 h => Nat.find_min hex_k hr2 ⟨hr1, h⟩
  -- Key: if `k ≥ 2`, then `momentSeq P Q m n = 0` for all `k ∤ n`!
  have hk1 : k = 1 := by
    by_contra hne1
    have hk2 : 2 ≤ k := by omega
    have hzero : ∀ n : ℕ, ¬ (k ∣ n) → momentSeq P Q D.m n = 0 := by
      intro n hnd
      -- First prove `BZ G e0 (B₀^n *ᵥ e0) = momentSeq P Q m n`!
      have hmom_eq : BZ D.gramMatrix e0 ((D.companionB ^ n) *ᵥ e0) = momentSeq P Q D.m n := by
        have hC : ((BZ D.gramMatrix e0 ((D.companionB ^ n) *ᵥ e0) : ℤ) : ℂ) = (momentSeq P Q D.m n : ℂ) := by
          have heig_pow : ∀ j : Fin D.m,
              ((D.companionB ^ n).map (Int.castRingHom ℂ))ᵀ *ᵥ (fun i : Fin D.m => (D.β j) ^ i.val) =
                ((D.β j) ^ n) • (fun i : Fin D.m => (D.β j) ^ i.val) := by
            intro j
            clear hnd
            induction n with
            | zero => simp
            | succ t iht =>
              rw [pow_succ', Matrix.map_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
                D.companionB_transpose_eigenvector, Matrix.mulVec_smul, iht, smul_smul, pow_succ']
          simp only [BZ, dotProduct, Matrix.mulVec]
          push_cast
          rw [Finset.sum_eq_single ⟨0, D.hm⟩]
          · simp only [e0, Pi.single_apply, ite_true, Int.cast_one, one_mul]
            have hrow : ∀ i : Fin D.m, (D.gramMatrix ⟨0, D.hm⟩ i : ℂ) =
                ∑ j : Fin D.m, (D.resReal j : ℂ) * (D.β j) ^ i.val := fun i => by
              unfold gramMatrix
              have hnat : Int.natAbs ((0 : ℤ) - i.val) = i.val := by omega
              rw [show (⟨0, D.hm⟩ : Fin D.m).val = 0 from rfl, Nat.cast_zero, hnat, D.momentSeq_eq_sum]
            simp_rw [hrow, Finset.sum_mul]
            rw [Finset.sum_comm, D.momentSeq_eq_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h0 := congrFun (heig_pow j) ⟨0, D.hm⟩
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
              Int.coe_castRingHom, Pi.smul_apply, smul_eq_mul, pow_zero, mul_one] at h0
            rw [← h0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [mul_ite, mul_one, mul_zero, Int.cast_ite,
              Int.cast_one, Int.cast_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          · intro a _ ha; simp [e0, Pi.single_apply, ha]
          · intro h; exact (h (Finset.mem_univ _)).elim
        exact_mod_cast hC
      rw [← hmom_eq]
      by_contra hnz
      have hrtg_n : Relation.ReflTransGen adj e0 ((D.companionB ^ n) *ᵥ e0) :=
        .single ⟨he0_norm, hB_orbit_norm n, hnz⟩
      -- Reduce `n` mod `k` using `B₀^k` preservation!
      have hmult : ∀ q : ℕ, Relation.ReflTransGen adj e0 ((D.companionB ^ (k * q)) *ᵥ e0) := by
        intro q
        induction q with
        | zero => simp; exact .refl
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, ← Matrix.mulVec_mulVec]
          exact ih.trans (hB_rtg (k * q) _ _ hk_spec.2)
      let r := n % k
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
      have hr2 : r < k := Nat.mod_lt n (by omega)
      have hdiv : n = k * (n / k) + r := (Nat.div_add_mod n k).symm
      have hrtg_r : Relation.ReflTransGen adj ((D.companionB ^ (k * (n / k))) *ᵥ e0)
          ((D.companionB ^ (k * (n / k))) *ᵥ ((D.companionB ^ r) *ᵥ e0)) := by
        rw [Matrix.mulVec_mulVec, ← pow_add, ← hdiv]
        exact (hrtg_symm _ _ (hmult (n / k))).trans hrtg_n
      -- Invert `B₀^(k*(n/k))` using periodicity (finite order on `Φ`!)
      -- Even simpler: since `B₀` preserves `ReflTransGen adj`, prove `B₀` is bijective on `Φ` so
      -- `ReflTransGen adj (B₀^t a) (B₀^t b) → ReflTransGen adj a b`!
      have hB_inj_on_rtg : ∀ t a b, Relation.ReflTransGen adj ((D.companionB ^ t) *ᵥ a)
          ((D.companionB ^ t) *ᵥ b) → Relation.ReflTransGen adj a b := by
        intro t a b h
        -- Show `B₀` is surjective on `ℤ^m`: `Q(0) = -1` so `det B₀ = ±1`, hence `B₀` has an integer inverse!
        let Binv : Matrix (Fin D.m) (Fin D.m) ℤ := fun i j =>
          if i.val + 1 < D.m then
            (if j.val = i.val + 1 then 1 else 0) + (if j.val = 0 then Q.coeff (i.val + 1) else 0)
          else
            if j.val = 0 then 1 else 0
        have hBinv_mul : Binv * D.companionB = 1 := by
          ext i j
          simp only [Matrix.mul_apply, Binv, companionB, Matrix.one_apply]
          by_cases hi : i.val + 1 < D.m
          · by_cases hj : j.val + 1 < D.m
            · simp only [if_pos hi, if_pos hj]
              rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
              · simp only [ite_true, mul_one, show j.val + 1 ≠ 0 by omega, ite_false, add_zero]
                by_cases h : i = j
                · subst h; simp
                · have hne : j.val + 1 ≠ i.val + 1 := fun h1 => h (Fin.ext (by omega))
                  rw [if_neg hne, if_neg h]
              · intro x _ hx
                have : x.val ≠ j.val + 1 := fun h => hx (Fin.ext h)
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · simp only [if_pos hi, if_neg hj]
              have hne : i ≠ j := fun h => hj (h ▸ hi)
              rw [if_neg hne]
              have hsplit : ∑ x : Fin D.m,
                  ((if x.val = i.val + 1 then (1 : ℤ) else 0) +
                   (if x.val = 0 then Q.coeff (i.val + 1) else 0)) * (-Q.coeff x.val) =
                  (∑ x : Fin D.m, (if x.val = i.val + 1 then (1 : ℤ) else 0) * (-Q.coeff x.val)) +
                  (∑ x : Fin D.m, (if x.val = 0 then Q.coeff (i.val + 1) else 0) * (-Q.coeff x.val)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun _ _ => add_mul _ _ _
              rw [hsplit]
              rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩, Finset.sum_eq_single ⟨0, D.hm⟩]
              · simp [D.Q_coeff_zero]
              · intro x _ hx; have : x.val ≠ 0 := fun h => hx (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
              · intro x _ hx; have : x.val ≠ i.val + 1 := fun h => hx (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
          · by_cases hj : j.val + 1 < D.m
            · simp only [if_neg hi, if_pos hj]
              have hne : i ≠ j := fun h => hi (h ▸ hj)
              rw [if_neg hne]
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hx0 : x.val = 0
              · simp [hx0]
              · simp [hx0]
            · simp only [if_neg hi, if_neg hj]
              have heq : i = j := Fin.ext (by omega)
              rw [if_pos heq, Finset.sum_eq_single ⟨0, D.hm⟩]
              · simp [D.Q_coeff_zero]
              · intro x _ hx; have : x.val ≠ 0 := fun h => hx (Fin.ext h); simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
        have hmulB : D.companionB * Binv = 1 :=
          mul_eq_one_comm.mp hBinv_mul
        have hBinv_iso : ∀ x y, BZ D.gramMatrix (Binv *ᵥ x) (Binv *ᵥ y) = BZ D.gramMatrix x y := by
          intro x y
          rw [← D.companionB_isometry (Binv *ᵥ x) (Binv *ᵥ y),
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmulB, Matrix.one_mulVec, Matrix.one_mulVec]
        have hBinv_pow_iso : ∀ s x y,
            BZ D.gramMatrix ((Binv ^ s) *ᵥ x) ((Binv ^ s) *ᵥ y) = BZ D.gramMatrix x y := by
          intro s
          induction s with
          | zero => intro x y; simp
          | succ s ih =>
            intro x y; rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBinv_iso, ih]
        have hBinv_rtg : ∀ x y, Relation.ReflTransGen adj x y →
            Relation.ReflTransGen adj ((Binv ^ t) *ᵥ x) ((Binv ^ t) *ᵥ y) := by
          intro x y hxy
          induction hxy with
          | refl => exact .refl
          | tail _ hcd ih =>
            exact ih.tail ⟨by rw [hBinv_pow_iso]; exact hcd.1,
              by rw [hBinv_pow_iso]; exact hcd.2.1,
              by rw [hBinv_pow_iso]; exact hcd.2.2⟩
        have hpow_cancel : (Binv ^ t) * (D.companionB ^ t) = 1 := by
          clear h hBinv_rtg
          induction t with
          | zero => simp
          | succ s ih =>
            rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc Binv D.companionB,
              hBinv_mul, Matrix.one_mul, ih]
        have hres := hBinv_rtg _ _ h
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpow_cancel,
          Matrix.one_mulVec, Matrix.one_mulVec] at hres
      exact hk_min r hr1 hr2 (hB_inj_on_rtg (k * (n / k)) _ _ hrtg_r)
    exact hprim.2 k hk2 (D.power_comp_of_moment_period hk2 hzero)
  -- Since `k = 1`, `ReflTransGen adj e0 (B₀ *ᵥ e0)`, so by induction every standard basis vector `e_i = B₀^i *ᵥ e0` is connected to `e0`!
  have hstep : Relation.ReflTransGen adj e0 (D.companionB *ᵥ e0) := by
    have := hk_spec.2; rwa [hk1, pow_one] at this
  have hbasis_pow : ∀ i : Fin D.m, (D.companionB ^ i.val) *ᵥ e0 = Pi.single i 1 := by
    intro i
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), D.companionB_mulVec_single, dif_pos hn]
  have hbasis_conn : ∀ i : Fin D.m, Relation.ReflTransGen adj e0 (Pi.single i 1) := by
    intro i
    rw [← hbasis_pow i]
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => simp; exact .refl
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hB_rtg n _ _ hstep
      rw [Matrix.mulVec_mulVec, ← pow_succ] at h2
      exact h1.trans h2
  -- Finally, any norm-2 root `u` has `BZ G u (Pi.single i 1) ≠ 0` for some `i`, hence connected to `e0`!
  have hall_to_e0 : ∀ u : Fin D.m → ℤ, BZ D.gramMatrix u u = 2 → Relation.ReflTransGen adj e0 u := by
    intro u hu
    have hex_i : ∃ i : Fin D.m, BZ D.gramMatrix (Pi.single i 1) u ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : BZ D.gramMatrix u u = 0 := by
        have hu_sum : u = ∑ i : Fin D.m, u i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
        conv_lhs => arg 2; rw [hu_sum]
        rw [BZ_sum_left]
        exact Finset.sum_eq_zero fun i _ => by rw [BZ_smul_left, hall i, mul_zero]
      omega
    obtain ⟨i, hi⟩ := hex_i
    have hi_norm : BZ D.gramMatrix (Pi.single i 1) (Pi.single i 1) = 2 := by
      rw [BZ_single_single, D.gramMatrix_diag]
    exact (hbasis_conn i).tail ⟨hi_norm, hu, hi⟩
  intro u v hu hv
  exact (hrtg_symm _ _ (hall_to_e0 u hu)).trans (hall_to_e0 v hv)

end InterlacingData

open InterlacingData

/-! ### 6. Degree `m ≤ 8` exhaustive classification via Kronecker + integer Schur complement -/

/-- The 18 cyclotomic orders with `φ(k) ≤ 8`. -/
def smallCycOrders : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30]

/-- Every positive integer `k` with `Nat.totient k ≤ 8` divides `5040 = 16 * 9 * 5 * 7`. -/
private lemma dvd_5040_of_totient_le_eight {k : ℕ} (hk : 0 < k) (hφ : Nat.totient k ≤ 8) :
    k ∣ 5040 := by
  have hdvd_tot : ∀ d : ℕ, d ∣ k → Nat.totient d ≤ 8 := fun d hd =>
    le_trans (Nat.le_of_dvd (Nat.totient_pos.mpr hk) (Nat.totient_dvd_of_dvd hd)) hφ
  -- Prime-factorization bound: every prime `p ∣ k` has `p ∈ {2, 3, 5, 7}` and bounded valuation
  rw [← Nat.factorization_le_iff_dvd hk.ne' (by decide : (5040 : ℕ) ≠ 0)]
  intro p
  by_cases hp : p ∈ k.primeFactors
  · have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hp_le9 : p ≤ 9 := by
      have h1 := hdvd_tot p hp_dvd
      rw [Nat.totient_prime hp_prime] at h1
      omega
    have hpow_dvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
    have hpow_tot := hdvd_tot (p ^ (k.factorization p)) hpow_dvd
    have hval_pos : 1 ≤ k.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    rw [Nat.totient_prime_pow hp_prime hval_pos] at hpow_tot
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have h2 := hp_prime.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp_prime (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hp_prime (by decide)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hp_prime (by decide)
      · exact absurd hp_prime (by decide)
    rcases hp_cases with rfl | rfl | rfl | rfl
    · have hf : (5040 : ℕ).factorization 2 = 4 := by
        have h : (5040 : ℕ) = 2 ^ 4 * (3 ^ 2 * 5 * 7) := by norm_num
        rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have h0 : (3 ^ 2 * 5 * 7 : ℕ).factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide)
        omega
      rw [hf]
      by_contra hgt
      have h4 : 4 ≤ k.factorization 2 - 1 := by omega
      have h16 : 2 ^ 4 ≤ 2 ^ (k.factorization 2 - 1) := Nat.pow_le_pow_right (by decide) h4
      norm_num at hpow_tot h16; omega
    · have hf : (5040 : ℕ).factorization 3 = 2 := by
        have h : (5040 : ℕ) = 3 ^ 2 * (2 ^ 4 * 5 * 7) := by norm_num
        rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
        have h0 : (2 ^ 4 * 5 * 7 : ℕ).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide)
        omega
      rw [hf]
      by_contra hgt
      have h2 : 2 ≤ k.factorization 3 - 1 := by omega
      have h9 : 3 ^ 2 ≤ 3 ^ (k.factorization 3 - 1) := Nat.pow_le_pow_right (by decide) h2
      norm_num at hpow_tot h9; omega
    · have hf : (5040 : ℕ).factorization 5 = 1 := by
        have h : (5040 : ℕ) = 5 ^ 1 * (2 ^ 4 * 3 ^ 2 * 7) := by norm_num
        rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same]
        have h0 : (2 ^ 4 * 3 ^ 2 * 7 : ℕ).factorization 5 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide)
        omega
      rw [hf]
      by_contra hgt
      have h1 : 1 ≤ k.factorization 5 - 1 := by omega
      have h5 : 5 ^ 1 ≤ 5 ^ (k.factorization 5 - 1) := Nat.pow_le_pow_right (by decide) h1
      norm_num at hpow_tot h5; omega
    · have hf : (5040 : ℕ).factorization 7 = 1 := by
        have h : (5040 : ℕ) = 7 ^ 1 * (2 ^ 4 * 3 ^ 2 * 5) := by norm_num
        rw [h, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide : Nat.Prime 7), Finsupp.single_eq_same]
        have h0 : (2 ^ 4 * 3 ^ 2 * 5 : ℕ).factorization 7 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide)
        omega
      rw [hf]
      by_contra hgt
      have h1 : 1 ≤ k.factorization 7 - 1 := by omega
      have h7 : 7 ^ 1 ≤ 7 ^ (k.factorization 7 - 1) := Nat.pow_le_pow_right (by decide) h1
      norm_num at hpow_tot h7; omega
  · have h0 : k.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [h0]; exact Nat.zero_le _

/-- Every `k > 0` with `Nat.totient k ≤ 8` belongs to `smallCycOrders`. -/
lemma mem_smallCycOrders_of_totient_le_eight {k : ℕ} (hk : 0 < k) (hφ : Nat.totient k ≤ 8) :
    k ∈ smallCycOrders := by
  have hdvd : k ∣ 5040 := dvd_5040_of_totient_le_eight hk hφ
  have hmem : k ∈ Nat.divisors 5040 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hcheck : ∀ d ∈ Nat.divisors 5040, Nat.totient d ≤ 8 → d ∈ smallCycOrders := by
    decide +kernel
  exact hcheck k hmem hφ

/-- Exact cyclotomic table lookup for all 18 orders in `smallCycOrders`. -/
lemma cyclotomic_eq_polyOfList_of_mem_small {k : ℕ} (hk : k ∈ smallCycOrders) :
    Polynomial.cyclotomic k ℤ = polyOfList (cycList k) := by
  simp only [smallCycOrders, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cyclotomic_1_int
  · exact cyclotomic_2_int
  · exact cyclotomic_3_int
  · exact cyclotomic_4_int
  · exact cyclotomic_5_int
  · exact cyclotomic_6_int
  · exact cyclotomic_7_int
  · exact cyclotomic_8_int
  · exact cyclotomic_9_int
  · exact cyclotomic_10_int
  · exact cyclotomic_12_int
  · exact cyclotomic_14_int
  · exact cyclotomic_15_int
  · exact cyclotomic_16_int
  · exact cyclotomic_18_int
  · exact cyclotomic_20_int
  · exact cyclotomic_24_int
  · exact cyclotomic_30_int

/-- Every monic `F : ℤ[X]` with nonzero constant term and all complex roots on the unit circle
factors as a product of positive-order cyclotomic polynomials. -/
lemma cyclotomic_list_of_unit_circle (F : ℤ[X]) (hFm : F.Monic) (hF0 : F.coeff 0 ≠ 0)
    (hroots : ∀ z ∈ (F.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1) :
    ∃ ms : List ℕ, (∀ k ∈ ms, 0 < k) ∧ F = (ms.map fun k => Polynomial.cyclotomic k ℤ).prod := by
  classical
  have hM : (F.map (Int.castRingHom ℂ)).mahlerMeasure = 1 :=
    HGM.CyclotomicCore.mahlerMeasure_eq_one_of_roots_norm_one _ (hFm.map _) hroots
  induction hd : F.natDegree using Nat.strong_induction_on generalizing F with
  | h d ih =>
    by_cases hd0 : F.natDegree = 0
    · refine ⟨[], by simp, ?_⟩
      simpa using Polynomial.eq_one_of_monic_natDegree_zero hFm hd0
    have hX : ¬ X ∣ F := fun h => hF0 (Polynomial.X_dvd_iff.mp h)
    have hdegree : F.degree ≠ 0 := fun h => hd0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
    obtain ⟨k, hk, R, hFR⟩ := Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one hM hX hdegree
    have hRm : R.Monic := (Polynomial.cyclotomic.monic k ℤ).of_mul_monic_left (hFR ▸ hFm)
    have hR0 : R.coeff 0 ≠ 0 := fun h => hF0 (by rw [hFR, Polynomial.mul_coeff_zero, h, mul_zero])
    have hPhiM : ((Polynomial.cyclotomic k ℤ).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      simpa only [algebraMap_int_eq] using (Polynomial.cyclotomic_mahlerMeasure_eq_one (R := ℤ) k)
    have hRM : (R.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rw [hFR, Polynomial.map_mul, Polynomial.mahlerMeasure_mul, hPhiM, one_mul] at hM; exact hM
    have hRroots : ∀ z ∈ (R.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1 := fun z hz => by
      apply hroots z
      rw [hFR, Polynomial.map_mul]
      have hne : (Polynomial.cyclotomic k ℤ).map (Int.castRingHom ℂ) * R.map (Int.castRingHom ℂ) ≠ 0 := by
        rw [← Polynomial.map_mul, ← hFR]; exact (hFm.map _).ne_zero
      rw [Polynomial.roots_mul hne]
      exact Multiset.mem_add.mpr (Or.inr hz)
    have hPhiPos : 0 < (Polynomial.cyclotomic k ℤ).natDegree := by
      rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr hk
    have hRlt : R.natDegree < d := by
      have hh := Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero k ℤ) hRm.ne_zero
      rw [← hFR, hd] at hh; omega
    obtain ⟨ms, hms, hRs⟩ := ih _ hRlt R hRm hR0 hRroots hRM rfl
    refine ⟨k :: ms, fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hk
      · exact hms a ha'
    · simp only [List.map_cons, List.prod_cons, hFR, hRs]

private lemma monic_cyclotomic_prod (l : List ℕ) :
    ((l.map fun r => Polynomial.cyclotomic r ℤ).prod).Monic := by
  induction l with
  | nil => simp [Polynomial.monic_one]
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Polynomial.cyclotomic.monic a ℤ).mul ih

/-- A cyclotomic product with no repeated complex roots has `Nodup` order list. -/
lemma nodup_of_distinct_roots_cyclotomic {ms : List ℕ} (hpos : ∀ k ∈ ms, 0 < k)
    (hsqfree : ∀ z : ℂ, (((ms.map fun k => Polynomial.cyclotomic k ℤ).prod).map (Int.castRingHom ℂ)).roots.count z ≤ 1) :
    ms.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  let k := ms[i]
  have hk_pos : 0 < k := hpos k (List.getElem_mem _)
  -- Extract `Φ_k^2 ∣ prod`
  have h2dvd : (Polynomial.cyclotomic k ℤ) ^ 2 ∣ (ms.map fun r => Polynomial.cyclotomic r ℤ).prod := by
    have hcount : 2 ≤ ms.count k := by
      have hgen : ∀ (l : List ℕ) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
          a ≠ b → l[a] = l[b] → 2 ≤ l.count l[a] := by
        intro l
        induction l with
        | nil => intro a _ ha; simp at ha
        | cons x xs ih =>
          intro a b ha hb hab heq
          cases a with
          | zero =>
            cases b with
            | zero => exact absurd rfl hab
            | succ b =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
              rw [List.count_cons_self]
              have hmem : x ∈ xs := heq ▸ List.getElem_mem (by simp at hb; omega)
              have hpos1 : 0 < xs.count x := List.count_pos_iff.mpr hmem
              omega
          | succ a =>
            have ha' : a < xs.length := by simp at ha; omega
            cases b with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
              rw [heq, List.count_cons_self]
              have hmem : x ∈ xs := heq ▸ List.getElem_mem ha'
              have hpos1 : 0 < xs.count x := List.count_pos_iff.mpr hmem
              omega
            | succ b =>
              have hb' : b < xs.length := by simp at hb; omega
              simp only [List.getElem_cons_succ] at heq ⊢
              have h2 := ih a b ha' hb' (by omega) heq
              have hle : xs.count xs[a] ≤ (x :: xs).count xs[a] := by
                rw [List.count_cons]; omega
              omega
      exact hgen ms i.val j.val i.isLt j.isLt (fun h => hne (Fin.ext h)) hij
    -- Any list containing `k` at least twice has `Φ_k^2` dividing its cyclotomic product
    have hdvd_of_count : ∀ l : List ℕ, ∀ c : ℕ, c ≤ l.count k →
        (Polynomial.cyclotomic k ℤ) ^ c ∣ (l.map fun r => Polynomial.cyclotomic r ℤ).prod := by
      intro l
      induction l with
      | nil => intro c hc; simp at hc; subst hc; simp
      | cons a as ih =>
        intro c hc
        simp only [List.map_cons, List.prod_cons]
        by_cases ha : a = k
        · subst ha
          rw [List.count_cons_self] at hc
          cases c with
          | zero => simp
          | succ c =>
            rw [pow_succ']
            exact mul_dvd_mul_left _ (ih c (by omega))
        · rw [List.count_cons, beq_eq_false_iff_ne.mpr ha] at hc
          simp only [Bool.false_eq_true, ite_false, add_zero] at hc
          exact dvd_mul_of_dvd_right (ih c hc) _
    exact hdvd_of_count ms 2 hcount
  -- Take a primitive `k`-th root of unity `z = circleRoot (2π / k)`
  obtain ⟨R, hR⟩ := h2dvd
  let z : ℂ := circleRoot (2 * Real.pi / k)
  have hprim : IsPrimitiveRoot z k := by
    have := Complex.isPrimitiveRoot_exp k hk_pos.ne'
    have heq : Complex.exp (2 * Real.pi * Complex.I / k) = z := by
      unfold z circleRoot; congr 1; push_cast; ring
    rwa [heq] at this
  have hroot : (Polynomial.cyclotomic k ℂ).IsRoot z := by
    haveI : NeZero k := ⟨hk_pos.ne'⟩
    exact (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mpr hprim
  have hlin : (X - C z) ∣ Polynomial.cyclotomic k ℂ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hsq : (X - C z) ^ 2 ∣ ((ms.map fun r => Polynomial.cyclotomic r ℤ).prod).map (Int.castRingHom ℂ) := by
    rw [hR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_cyclotomic]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hlin 2) _
  have hne0 : ((ms.map fun r => Polynomial.cyclotomic r ℤ).prod).map (Int.castRingHom ℂ) ≠ 0 :=
    ((monic_cyclotomic_prod ms).map _).ne_zero
  have h2le : 2 ≤ (((ms.map fun r => Polynomial.cyclotomic r ℤ).prod).map (Int.castRingHom ℂ)).roots.count z := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hne0]
    exact hsq
  have hle1 := hsqfree z
  omega

/-- Exact unreduced integer Schur-complement positive-definiteness checker on `List (List ℤ)`. -/
def schurStepL (M : List (List ℤ)) : Option (List (List ℤ)) :=
  match M with
  | [] => some []
  | row0 :: rest =>
    match row0 with
    | [] => none
    | a :: r0tail =>
      if a ≤ 0 then none
      else
        some (rest.map fun ri =>
          match ri with
          | [] => []
          | bi :: ritail =>
            (ritail.zip r0tail).map fun (mij, r0j) => a * mij - bi * r0j)

def schurPosDefL : ℕ → List (List ℤ) → Bool
  | 0, _ => true
  | n + 1, M =>
    match schurStepL M with
    | none => false
    | some M' => schurPosDefL n M'

/-- Convert `Matrix (Fin n) (Fin n) ℤ` into a nested `List (List ℤ)`. -/
def matToList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => M i j

/-- Every symmetric strictly positive-definite integer matrix passes `schurPosDefL`. -/
lemma schurPosDefL_of_posDef : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ),
    M.transpose = M → (∀ v : Fin n → ℝ, v ≠ 0 → 0 < BR M v v) →
    schurPosDefL n (matToList M) = true
  | 0, _, _, _ => rfl
  | n + 1, M, hsymm, hpos => by
    have ha_pos : 0 < M 0 0 := by
      have hp := hpos (Pi.single 0 1) (by intro h; have := congrFun h 0; simp at this)
      have hbr : BR M (Pi.single 0 1) (Pi.single 0 1) = (M 0 0 : ℝ) := by
        simp only [BR, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom]
        rw [Finset.sum_eq_single 0]
        · simp only [Pi.single_apply, ite_true, one_mul]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi; simp [Pi.single_apply, hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hbr] at hp
      exact_mod_cast hp
    let M' : Matrix (Fin n) (Fin n) ℤ :=
      fun i j => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ
    have hstep : schurStepL (matToList M) = some (matToList M') := by
      unfold matToList
      rw [List.ofFn_succ, List.ofFn_succ, schurStepL, if_neg (by omega)]
      congr 1
      rw [List.map_ofFn]
      congr 1
      funext i
      dsimp only [Function.comp_apply]
      rw [List.ofFn_succ]
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp [M']
    rw [schurPosDefL, hstep]
    apply schurPosDefL_of_posDef M'
    · ext i j
      simp only [Matrix.transpose_apply, M']
      have h1 : M j.succ i.succ = M i.succ j.succ := congrFun (congrFun hsymm i.succ) j.succ
      have h2 : M j.succ 0 = M 0 j.succ := congrFun (congrFun hsymm 0) j.succ
      have h3 : M 0 i.succ = M i.succ 0 := congrFun (congrFun hsymm i.succ) 0
      rw [h1, h2, h3]; ring
    · intro w hw
      let a : ℝ := (M 0 0 : ℝ)
      have haR : 0 < a := Int.cast_pos.mpr ha_pos
      let v : Fin (n + 1) → ℝ := Fin.cons (- ∑ j : Fin n, (M 0 j.succ : ℝ) * w j) (fun i => a * w i)
      have hv_ne : v ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
        intro h0
        have := congrFun h0 i₀.succ
        simp only [v, Fin.cons_succ, Pi.zero_apply] at this
        exact hi₀ ((mul_eq_zero.mp this).resolve_left haR.ne')
      have hbr_pos := hpos v hv_ne
      have hbr_eq : BR M v v = a * BR M' w w := by
        have hLHS : BR M v v = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v i * (M i j : ℝ) * v j := by
          simp only [BR, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hRHS : BR M' w w = ∑ i : Fin n, ∑ j : Fin n, w i * (M' i j : ℝ) * w j := by
          simp only [BR, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hLHS, hRHS, Fin.sum_univ_succ]
        simp_rw [Fin.sum_univ_succ]
        have hsymmR : ∀ i : Fin n, (M i.succ 0 : ℝ) = (M 0 i.succ : ℝ) := fun i => by
          exact_mod_cast congrFun (congrFun hsymm 0) i.succ
        set s : ℝ := ∑ j : Fin n, (M 0 j.succ : ℝ) * w j
        have ht1 : ∑ j : Fin n, v 0 * (M 0 j.succ : ℝ) * v j.succ = -(a * s * s) := by
          simp only [v, Fin.cons_zero, Fin.cons_succ]
          have h1 : ∑ j : Fin n, (-s) * (M 0 j.succ : ℝ) * (a * w j) =
              -(a * s) * ∑ j : Fin n, (M 0 j.succ : ℝ) * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]; ring
        have ht2 : ∑ i : Fin n, v i.succ * (M i.succ 0 : ℝ) * v 0 = -(a * s * s) := by
          simp only [v, Fin.cons_zero, Fin.cons_succ, hsymmR]
          have h1 : ∑ i : Fin n, (a * w i) * (M 0 i.succ : ℝ) * (-s) =
              -(a * s) * ∑ i : Fin n, (M 0 i.succ : ℝ) * w i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1]; ring
        have ht3 : ∑ i : Fin n, ∑ j : Fin n, v i.succ * (M i.succ j.succ : ℝ) * v j.succ =
            a * a * ∑ i : Fin n, ∑ j : Fin n, w i * (M i.succ j.succ : ℝ) * w j := by
          simp only [v, Fin.cons_succ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hM' : a * ∑ i : Fin n, ∑ j : Fin n, w i * (M' i j : ℝ) * w j =
            a * a * (∑ i : Fin n, ∑ j : Fin n, w i * (M i.succ j.succ : ℝ) * w j) - a * s * s := by
          simp only [M', Int.cast_sub, Int.cast_mul, hsymmR]
          have hsplit : ∑ i : Fin n, ∑ j : Fin n,
              w i * (a * (M i.succ j.succ : ℝ) - (M 0 i.succ : ℝ) * (M 0 j.succ : ℝ)) * w j =
              a * (∑ i : Fin n, ∑ j : Fin n, w i * (M i.succ j.succ : ℝ) * w j) - s * s := by
            have h1 : ∀ i : Fin n, ∑ j : Fin n,
                w i * (a * (M i.succ j.succ : ℝ) - (M 0 i.succ : ℝ) * (M 0 j.succ : ℝ)) * w j =
                a * (∑ j : Fin n, w i * (M i.succ j.succ : ℝ) * w j) -
                  ((M 0 i.succ : ℝ) * w i) * s := by
              intro i
              have hsub : ∀ j : Fin n,
                  w i * (a * (M i.succ j.succ : ℝ) - (M 0 i.succ : ℝ) * (M 0 j.succ : ℝ)) * w j =
                  a * (w i * (M i.succ j.succ : ℝ) * w j) -
                    ((M 0 i.succ : ℝ) * w i) * ((M 0 j.succ : ℝ) * w j) := fun j => by ring
              simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
              rfl
            simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            rfl
          rw [hsplit]; ring
        rw [Finset.sum_add_distrib, ht1, ht2, ht3, hM']
        simp only [v, Fin.cons_zero]
        ring
      rw [hbr_eq] at hbr_pos
      exact pos_of_mul_pos_right hbr_pos (le_of_lt haR)

/-- Exact list-level moment recurrence matching `momentSeq` for monic `pL, qL` of degree `m`. -/
def momentListLoop (pL qL : List ℤ) (m : ℕ) : ℕ → List ℤ → List ℤ
  | 0, acc => acc.reverse
  | rem + 1, acc =>
    let k := acc.length
    let rk := listCoeff pL (m - k) - listCoeff qL (m - k)
    let sub := ((List.range (k - 1)).map fun j =>
      let t := j + 1
      listCoeff qL (m - t) * acc.getD (t - 1) 0).sum
    momentListLoop pL qL m rem ((rk - sub) :: acc)

def momentList (pL qL : List ℤ) (m : ℕ) : List ℤ :=
  if m == 0 then [] else momentListLoop pL qL m (m - 1) [2]

lemma momentListLoop_eq {P Q : ℤ[X]} {pL qL : List ℤ} {m : ℕ}
    (hpL : ∀ i, listCoeff pL i = P.coeff i) (hqL : ∀ i, listCoeff qL i = Q.coeff i) :
    ∀ rem acc, acc.length + rem = m → 1 ≤ acc.length →
      (∀ i (hi : i < acc.length), acc[i] = momentSeq P Q m (acc.length - 1 - i)) →
      momentListLoop pL qL m rem acc = List.ofFn (fun i : Fin m => momentSeq P Q m i.val) := by
  intro rem
  induction rem with
  | zero =>
    intro acc hlen _ hacc
    rw [momentListLoop]
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_reverse, List.getElem_ofFn]
      simp only [List.length_reverse, List.length_ofFn] at hi1 hi2
      have hidx : acc.length - 1 - i < acc.length := by omega
      rw [hacc (acc.length - 1 - i) hidx]
      congr 1; dsimp only; omega
  | succ rem ih =>
    intro acc hlen hacc1 hacc
    rw [momentListLoop]
    apply ih
    · simp; omega
    · simp
    · intro i hi
      cases i with
      | zero =>
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
        have hk_pos : 1 ≤ acc.length := hacc1
        have hk_le : acc.length ≤ m := by omega
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : acc.length ≠ 0)
        have hk'_le : k' + 1 ≤ m := by omega
        have hk'_eq : k' + 1 = acc.length := by omega
        conv_rhs => rw [hk', momentSeq_succ_le _ _ _ _ hk'_le]
        rw [hk'_eq, Polynomial.coeff_sub, hpL, hqL]
        congr 1
        have hsum : ((List.range (acc.length - 1)).map fun j =>
            listCoeff qL (m - (j + 1)) * acc.getD (j + 1 - 1) 0).sum =
            ∑ t ∈ Finset.Ico 1 acc.length, Q.coeff (m - t) * momentSeq P Q m (acc.length - t) := by
          have hrange_sum : ∀ (n : ℕ) (f : ℕ → ℤ),
              ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
            intro n f
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ihn]
              simp
          rw [hrange_sum]
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; dsimp only; omega
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro t ht; rw [Finset.mem_Ico] at ht; exact ⟨t - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro j hj
            have hjlt : j < acc.length := by rw [Finset.mem_range] at hj; omega
            rw [hqL, Nat.add_sub_cancel]
            have hget : acc.getD j 0 = acc[j] := List.getD_eq_getElem _ _ hjlt
            rw [hget, hacc j hjlt]
            congr 2; dsimp only; omega
        exact hsum
      | succ i =>
        simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
        rw [hacc i (by simp at hi; omega)]
        congr 1; omega

lemma listCoeff_eq_coeff (as : List ℤ) (i : ℕ) : listCoeff as i = (polyOfList as).coeff i := by
  induction as generalizing i with
  | nil => simp [listCoeff, polyOfList]
  | cons a as ih =>
    cases i with
    | zero => simp [listCoeff, polyOfList]
    | succ i =>
      simp only [listCoeff, polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]

lemma momentList_eq {pL qL : List ℤ} {m : ℕ} (hm : 1 ≤ m) :
    momentList pL qL m = List.ofFn (fun i : Fin m => momentSeq (polyOfList pL) (polyOfList qL) m i.val) := by
  unfold momentList
  rw [if_neg (by simp; omega)]
  apply momentListLoop_eq (listCoeff_eq_coeff pL) (listCoeff_eq_coeff qL) (m - 1) [2] (by simp; omega) (by simp)
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0; simp [momentSeq]

/-- Build the `m × m` Toeplitz Gram matrix as a `List (List ℤ)` from the moment list. -/
def toeplitzList (m : ℕ) (sL : List ℤ) : List (List ℤ) :=
  (List.range m).map fun a =>
    (List.range m).map fun b =>
      sL.getD (if a ≤ b then b - a else a - b) 0

lemma toeplitzList_eq {P Q : ℤ[X]} (D : InterlacingData P Q) {pL qL : List ℤ}
    (hpL : polyOfList pL = P) (hqL : polyOfList qL = Q) :
    toeplitzList D.m (momentList pL qL D.m) = matToList D.gramMatrix := by
  subst hpL; subst hqL
  rw [momentList_eq D.hm]
  unfold toeplitzList matToList
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hidx : (if i ≤ j then j - i else i - j) < D.m := by
        simp at hi2 hj2; split_ifs <;> omega
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_ofFn]
      unfold InterlacingData.gramMatrix
      congr 1
      dsimp only
      split_ifs <;> omega

/-- List-level primitivity test: no `2 ≤ k ≤ m` with `k ∣ m` has all non-multiple coeffs zero. -/
def isPrimitiveList (m : ℕ) (pL qL : List ℤ) : Bool :=
  (List.range (m + 1)).all fun k =>
    if k < 2 || m % k != 0 then true
    else (List.range (m + 1)).any fun i =>
      i % k != 0 && (listCoeff pL i != 0 || listCoeff qL i != 0)

lemma isPrimitiveList_of_primitive {P Q : ℤ[X]} {pL qL : List ℤ} {m : ℕ}
    (hpL : polyOfList pL = P) (hqL : polyOfList qL = Q)
    (hPd : P.natDegree = m) (hQd : Q.natDegree = m)
    (hprim : PrimitiveInterlacingPair P Q) :
    isPrimitiveList m pL qL = true := by
  unfold isPrimitiveList
  rw [List.all_eq_true]
  intro k hk
  by_cases hcond : k < 2 ∨ m % k ≠ 0
  · rcases hcond with h1 | h2
    · have : (k < 2 || m % k != 0) = true := by simp [h1]
      rw [if_pos this]
    · have : (k < 2 || m % k != 0) = true := by simp [h2]
      rw [if_pos this]
  · push_neg at hcond
    have hk2 : 2 ≤ k := hcond.1
    have hkm : k ∣ m := Nat.dvd_of_mod_eq_zero hcond.2
    have hf : (k < 2 || m % k != 0) = false := by
      simp [show ¬ (k < 2) by omega, hcond.2]
    rw [if_neg (by simp [hf]), List.any_eq_true]
    by_contra hall
    push_neg at hall
    have hzero : ∀ i : ℕ, ¬ (k ∣ i) → P.coeff i = 0 ∧ Q.coeff i = 0 := by
      intro i hi
      by_cases him : i ≤ m
      · have h := hall i (List.mem_range.mpr (by omega))
        have hmod : i % k ≠ 0 := fun h0 => hi (Nat.dvd_of_mod_eq_zero h0)
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, hmod, not_false_eq_true,
          true_and, not_or, not_not] at h
        rw [listCoeff_eq_coeff, hpL] at h
        rw [listCoeff_eq_coeff, hqL] at h
        exact h
      · exact ⟨Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
               Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
    -- Build `P', Q'` with `P = P'.comp (X^k)`, `Q = Q'.comp (X^k)`
    have hbuild : ∀ F : ℤ[X], F.natDegree ≤ m → (∀ i, ¬ (k ∣ i) → F.coeff i = 0) →
        F = (∑ j ∈ Finset.range (m / k + 1), C (F.coeff (k * j)) * X ^ j).comp (X ^ k) := by
      intro F hFd hFz
      ext i
      rw [Polynomial.sum_comp, Polynomial.finset_sum_coeff]
      have hterm : ∀ j : ℕ, ((C (F.coeff (k * j)) * X ^ j).comp (X ^ k)).coeff i =
          if k * j = i then F.coeff (k * j) else 0 := fun j => by
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : k * j = i
        · subst h; simp
        · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
      simp_rw [hterm]
      by_cases hki : k ∣ i
      · by_cases hi_le : i ≤ m
        · obtain ⟨q, rfl⟩ := hki
          have hq_mem : q ∈ Finset.range (m / k + 1) := by
            rw [Finset.mem_range]
            have : q ≤ m / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hi_le)
            omega
          rw [Finset.sum_eq_single q]
          · simp
          · intro j _ hjq; rw [if_neg (fun h => hjq (Nat.eq_of_mul_eq_mul_left (by omega) h))]
          · intro h; exact (h hq_mem).elim
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          symm; refine Finset.sum_eq_zero fun j hj => ?_
          rw [if_neg]; intro hkj
          have hjlt := Finset.mem_range.mp hj
          have : k * j ≤ m := calc k * j ≤ k * (m / k) := Nat.mul_le_mul_left k (by omega)
            _ ≤ m := Nat.mul_div_le m k
          omega
      · rw [hFz i hki]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]; intro hkj; exact hki ⟨j, hkj.symm⟩
    exact hprim.2 k hk2 ⟨_, _, hbuild P hPd.le (fun i hi => (hzero i hi).1),
      hbuild Q hQd.le (fun i hi => (hzero i hi).2)⟩

/-- List-level mirror of `GenericSeed.rawPair` and `seedPolyPair`. -/
def geomSumList (k : ℕ) : List ℤ := List.replicate k 1

def xPowAddOne (m : ℕ) : List ℤ :=
  match m with
  | 0 => [2]
  | k + 1 => (1 : ℤ) :: (List.replicate k (0 : ℤ) ++ [1])

def genericRawList : GenericSeed → List ℤ × List ℤ
  | .A m j => (geomSumList (m + 1), listMul (xPowSubOne j) (geomSumList (m + 1 - j)))
  | .D m j => (xPowAddOne m, listMul (xPowSubOne j) (xPowAddOne (m - j)))

def preSignList (m : ℕ) (pL qL : List ℤ) : List ℤ × List ℤ :=
  let sgn : ℤ := if m % 2 == 0 then 1 else -1
  let ps := listScale sgn (listCompNeg pL)
  let qs := listScale sgn (listCompNeg qL)
  if listEval ps 1 == 0 then (qs, ps) else (ps, qs)

def seedPolyList : (GenericSeed ⊕ SporadicSeed) → Bool → List ℤ × List ℤ
  | .inl g, false => genericRawList g
  | .inl g, true  => preSignList g.rank (genericRawList g).1 (genericRawList g).2
  | .inr s, neg   =>
    let (pO, qO) := s.orders neg
    (listProd (pO.map cycList), listProd (qO.map cycList))

lemma polyOfList_geomSumList (k : ℕ) : polyOfList (geomSumList k) = geomSum k := by
  induction k with
  | zero => simp [geomSumList, polyOfList, geomSum]
  | succ k ih =>
    simp only [geomSumList, List.replicate_succ, polyOfList, map_one]
    change 1 + X * polyOfList (geomSumList k) = geomSum (k + 1)
    rw [ih]
    unfold geomSum
    rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']

lemma polyOfList_xPowAddOne {m : ℕ} (hm : 0 < m) : polyOfList (xPowAddOne m) = X ^ m + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [xPowAddOne, polyOfList, map_one]
  have hrep : ∀ j : ℕ, polyOfList (List.replicate j (0 : ℤ) ++ [1]) = X ^ j := by
    intro j
    induction j with
    | zero => simp [polyOfList]
    | succ j ih =>
      simp only [List.replicate_succ, List.cons_append, polyOfList, map_zero, zero_add, ih, pow_succ']
  rw [hrep k, pow_succ']; ring

lemma polyOfList_seedPolyList (s : GenericSeed ⊕ SporadicSeed) (neg : Bool)
    (hadm : match s with | .inl g => g.Admissible | .inr _ => True) :
    (polyOfList (seedPolyList s neg).1, polyOfList (seedPolyList s neg).2) = seedPolyPair s neg := by
  cases s with
  | inr sp => rfl
  | inl g =>
    have hraw : (polyOfList (genericRawList g).1, polyOfList (genericRawList g).2) = g.rawPair := by
      cases g with
      | A m j =>
        obtain ⟨_, hj, _, _⟩ := hadm
        simp only [genericRawList, GenericSeed.rawPair, polyOfList_geomSumList,
          polyOfList_listMul, polyOfList_xPowSubOne (by omega : 0 < j)]
      | D m j =>
        obtain ⟨hm, hj, hjm, _⟩ := hadm
        simp only [genericRawList, GenericSeed.rawPair, polyOfList_listMul,
          polyOfList_xPowSubOne (by omega : 0 < j), polyOfList_xPowAddOne (by omega : 0 < m),
          polyOfList_xPowAddOne (by omega : 0 < m - j)]
    cases neg with
    | false => exact hraw
    | true =>
      simp only [seedPolyList, seedPolyPair, preSignList, preSignPair]
      rw [← hraw]
      have hsgn : (if g.rank % 2 == 0 then (1 : ℤ) else -1) = (if Even g.rank then 1 else -1) := by
        by_cases he : Even g.rank
        · rw [if_pos he, if_pos (by simp [Nat.even_iff.mp he])]
        · rw [if_neg he, if_neg (by simp [Nat.even_iff.not.mp he])]
      rw [hsgn]
      set sgn : ℤ := if Even g.rank then 1 else -1
      have hps : polyOfList (listScale sgn (listCompNeg (genericRawList g).1)) =
          C sgn * (polyOfList (genericRawList g).1).comp (-X) := by
        rw [polyOfList_listScale, polyOfList_listCompNeg]
      have hqs : polyOfList (listScale sgn (listCompNeg (genericRawList g).2)) =
          C sgn * (polyOfList (genericRawList g).2).comp (-X) := by
        rw [polyOfList_listScale, polyOfList_listCompNeg]
      have hev : (listEval (listScale sgn (listCompNeg (genericRawList g).1)) 1 == 0) =
          decide ((C sgn * (polyOfList (genericRawList g).1).comp (-X)).eval 1 = 0) := by
        rw [← hps, polyOfList_eval]
        by_cases h0 : listEval (listScale sgn (listCompNeg (genericRawList g).1)) 1 = 0
        · simp [h0]
        · simp [h0]
      by_cases h0 : (C sgn * (polyOfList (genericRawList g).1).comp (-X)).eval 1 = 0
      · simp only [hev, h0, decide_true, ite_true, hps, hqs]
      · simp only [hev, h0, decide_false, Bool.false_eq_true, ite_false, hps, hqs]

/-- Finite catalog of all admissible generic seeds of rank `≤ 8` and all 26 sporadic seeds, both signs. -/
def allDegLe8Seeds : List ((GenericSeed ⊕ SporadicSeed) × Bool) :=
  let genA := (List.range 8).flatMap fun m0 =>
    let m := m0 + 1
    ((List.range m).filter fun j0 =>
      let j := j0 + 1
      2 * j ≤ m + 1 && Nat.gcd j (m + 1) == 1).flatMap fun j0 =>
        [(.inl (.A m (j0 + 1)), false), (.inl (.A m (j0 + 1)), true)]
  let genD := (List.range 6).flatMap fun m0 =>
    let m := m0 + 3
    ((List.range (m - 1)).filter fun j0 =>
      let j := j0 + 1
      Nat.gcd j (2 * m) == 1).flatMap fun j0 =>
        [(.inl (.D m (j0 + 1)), false), (.inl (.D m (j0 + 1)), true)]
  let spor := allSporadicSeeds.flatMap fun s => [(.inr s, false), (.inr s, true)]
  genA ++ genD ++ spor

lemma allDegLe8Seeds_admissible :
    ∀ x ∈ allDegLe8Seeds, match x.1 with | .inl g => g.Admissible | .inr _ => True := by
  intro x hx
  simp only [allDegLe8Seeds, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hx
  rcases hx with (⟨m0, hm0, j0, ⟨hj0, h2j, hgcd⟩, rfl | rfl⟩ |
                  ⟨m0, hm0, j0, ⟨hj0, hgcd⟩, rfl | rfl⟩) |
                 ⟨s, _, rfl | rfl⟩
  · exact ⟨by omega, by omega, h2j, hgcd⟩
  · exact ⟨by omega, by omega, h2j, hgcd⟩
  · exact ⟨by omega, by omega, by omega, hgcd⟩
  · exact ⟨by omega, by omega, by omega, hgcd⟩
  · trivial
  · trivial

/-- Precomputed list of `(pL, qL)` polynomial lists for `allDegLe8Seeds`. -/
def degLe8SeedPolys : List (List ℤ × List ℤ) :=
  allDegLe8Seeds.map fun x => seedPolyList x.1 x.2

/-- Degree of `Φ_k` for `k ∈ smallCycOrders`. -/
def cycDeg (k : ℕ) : ℕ := (cycList k).length - 1

/-- Enumerate all strictly increasing sublists of `ords` with total degree `≤ cap`. -/
def enumSubsetsAux : List ℕ → ℕ → List (List ℕ × ℕ)
  | [], _ => [([], 0)]
  | k :: ks, cap =>
    let without := enumSubsetsAux ks cap
    let dk := cycDeg k
    if dk ≤ cap then
      let withK := (enumSubsetsAux ks (cap - dk)).map fun (l, d) => (k :: l, d + dk)
      without ++ withK
    else without

/-- All sublists of `smallCycOrders` of total degree exactly `m`. -/
def subsetsOfDeg (m : ℕ) : List (List ℕ) :=
  ((enumSubsetsAux smallCycOrders m).filter fun (_, d) => d == m).map Prod.fst

/-- Check whether every pair `(pO, qO)` of disjoint sublists of `smallCycOrders` of equal degree
`m` (`1 ∈ qO`, `1 ∉ pO`, `P(0)=1`, `Q(0)=-1`, `|s_k| ≤ 1`, `schurPosDefL`, `isPrimitiveList`)
appears in `degLe8SeedPolys`. -/
def checkDegM (m : ℕ) : Bool :=
  let subs := subsetsOfDeg m
  let qs := subs.filter fun l => l.contains 1
  let ps := subs.filter fun l => !l.contains 1
  qs.all fun qO =>
    let qL := listProd (qO.map cycList)
    if listCoeff qL 0 != -1 then true
    else
      ps.all fun pO =>
        if pO.any (fun k => qO.contains k) then true
        else
          let pL := listProd (pO.map cycList)
          if listCoeff pL 0 != 1 then true
          else
            let sL := momentList pL qL m
            if !(sL.tail.all fun x => -1 ≤ x && x ≤ 1) then true
            else if !schurPosDefL m (toeplitzList m sL) then true
            else if !isPrimitiveList m pL qL then true
            else degLe8SeedPolys.any fun (sp, sq) => listEq pL sp && listEq qL sq

/-- **Kernel-verified exhaustive check for all degrees `1 ≤ m ≤ 8`**:
Every primitive positive-definite cyclotomic pair of degree `1 ≤ m ≤ 8` appears in `allDegLe8Seeds`! -/
theorem checkDegLe8_kernel :
    ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).all checkDegM = true := by
  decide +kernel

/-- Helper: every `Sublist` of `ords` with sum of `cycDeg` `≤ cap` appears in `enumSubsetsAux`. -/
private lemma mem_enumSubsetsAux : ∀ (ords l : List ℕ) (cap : ℕ),
    l.Sublist ords → (l.map cycDeg).sum ≤ cap → (l, (l.map cycDeg).sum) ∈ enumSubsetsAux ords cap
  | [], l, cap, hsub, _ => by
    cases hsub; simp [enumSubsetsAux]
  | k :: ks, l, cap, hsub, hle => by
    cases hsub with
    | cons _ hsub' =>
      simp only [enumSubsetsAux]
      split_ifs
      · exact List.mem_append_left _ (mem_enumSubsetsAux ks l cap hsub' hle)
      · exact mem_enumSubsetsAux ks l cap hsub' hle
    | cons₂ _ hsub' =>
      rename_i l'
      simp only [List.map_cons, List.sum_cons] at hle ⊢
      simp only [enumSubsetsAux, if_pos (by omega : cycDeg k ≤ cap)]
      apply List.mem_append_right
      rw [List.mem_map]
      refine ⟨(l', (l'.map cycDeg).sum), mem_enumSubsetsAux ks l' (cap - cycDeg k) hsub' (by omega), ?_⟩
      simp [Nat.add_comm]

/-- Any `Nodup` list whose elements lie in `ords` can be reordered to a `Sublist` of `ords`
(specifically `ords.filter (fun x => l.contains x)`). -/
private lemma filter_perm_of_nodup_subset {α : Type*} [DecidableEq α] {ords l : List α}
    (hnd_o : ords.Nodup) (hnd_l : l.Nodup) (hsub : ∀ x ∈ l, x ∈ ords) :
    (ords.filter (fun x => l.contains x)).Perm l := by
  rw [List.perm_ext_iff_of_nodup (hnd_o.filter _) hnd_l]
  intro x
  simp only [List.mem_filter, List.contains_iff_mem]
  exact ⟨fun h => h.2, fun hx => ⟨hsub x hx, hx⟩⟩

/-- **Degree `m ≤ 8` case of McKee–Smyth**: every `PrimitiveInterlacingPair P Q` of degree `m ≤ 8`
equals `seedPolyPair s negSign` for an admissible generic or sporadic seed. -/
theorem mcKeeSmyth_deg_le_8 {P Q : ℤ[X]} (D : InterlacingData P Q)
    (hprim : PrimitiveInterlacingPair P Q) (hm8 : D.m ≤ 8) :
    ∃ (s : GenericSeed ⊕ SporadicSeed) (negSign : Bool),
      (match s with | .inl g => g.Admissible | .inr _ => True) ∧
      (P, Q) = seedPolyPair s negSign := by
  -- Step 1: Factor `P` and `Q` into `Nodup` lists of cyclotomic orders in `smallCycOrders`
  have hP_roots_norm : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1 := fun z hz => by
    have h0 := (Polynomial.mem_roots (D.hPm.map (Int.castRingHom ℂ)).ne_zero).mp hz
    rw [Polynomial.IsRoot.def, D.hPfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    subst hi; exact norm_circleRoot _
  have hQ_roots_norm : ∀ z ∈ (Q.map (Int.castRingHom ℂ)).roots, ‖z‖ = 1 := fun z hz => by
    have h0 := (Polynomial.mem_roots (D.hQm.map (Int.castRingHom ℂ)).ne_zero).mp hz
    rw [Polynomial.IsRoot.def, D.hQfac, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    subst hi; exact norm_circleRoot _
  obtain ⟨ps0, hps0_pos, hP_cyc⟩ :=
    cyclotomic_list_of_unit_circle P D.hPm (by rw [D.P_coeff_zero]; decide) hP_roots_norm
  obtain ⟨qs0, hqs0_pos, hQ_cyc⟩ :=
    cyclotomic_list_of_unit_circle Q D.hQm (by rw [D.Q_coeff_zero]; decide) hQ_roots_norm
  have hP_sqf : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).roots.count z ≤ 1 := by
    intro z
    rw [D.hPfac, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.count_bind]
    change (∑ i : Fin D.m, Multiset.count z {D.α i}) ≤ 1
    by_cases hex : ∃ i : Fin D.m, D.α i = z
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum : (∑ i : Fin D.m, Multiset.count z {D.α i}) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hi
          have hne : z ≠ D.α i := fun h => hi (D.α_inj (hi₀.trans h).symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      omega
    · push_neg at hex
      have hsum : (∑ i : Fin D.m, Multiset.count z {D.α i}) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [(hex i).symm]
      omega
  have hQ_sqf : ∀ z : ℂ, (Q.map (Int.castRingHom ℂ)).roots.count z ≤ 1 := by
    intro z
    rw [D.hQfac, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.count_bind]
    change (∑ i : Fin D.m, Multiset.count z {D.β i}) ≤ 1
    by_cases hex : ∃ i : Fin D.m, D.β i = z
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum : (∑ i : Fin D.m, Multiset.count z {D.β i}) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hi
          have hne : z ≠ D.β i := fun h => hi (D.β_inj (hi₀.trans h).symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      omega
    · push_neg at hex
      have hsum : (∑ i : Fin D.m, Multiset.count z {D.β i}) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [(hex i).symm]
      omega
  have hps0_nd : ps0.Nodup := nodup_of_distinct_roots_cyclotomic hps0_pos (hP_cyc ▸ hP_sqf)
  have hqs0_nd : qs0.Nodup := nodup_of_distinct_roots_cyclotomic hqs0_pos (hQ_cyc ▸ hQ_sqf)
  -- Every factor has `Nat.totient k ≤ m ≤ 8`, hence in `smallCycOrders`
  have hdeg_list : ∀ l : List ℕ, ((l.map fun k => Polynomial.cyclotomic k ℤ).prod).natDegree =
      (l.map Nat.totient).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hmon : ((ks.map fun r => Polynomial.cyclotomic r ℤ).prod).Monic :=
        monic_cyclotomic_prod ks
      rw [Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero k ℤ) hmon.ne_zero,
        Polynomial.natDegree_cyclotomic, ih]
  have hps0_small : ∀ k ∈ ps0, k ∈ smallCycOrders := fun k hk => by
    apply mem_smallCycOrders_of_totient_le_eight (hps0_pos k hk)
    have hle : Nat.totient k ≤ (ps0.map Nat.totient).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hk)
    rw [← hdeg_list, ← hP_cyc, D.hPd] at hle; omega
  have hqs0_small : ∀ k ∈ qs0, k ∈ smallCycOrders := fun k hk => by
    apply mem_smallCycOrders_of_totient_le_eight (hqs0_pos k hk)
    have hle : Nat.totient k ≤ (qs0.map Nat.totient).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hk)
    rw [← hdeg_list, ← hQ_cyc, D.hQd] at hle; omega
  -- Canonicalize order to sublists `pO, qO` of `smallCycOrders`
  let pO := smallCycOrders.filter (fun k => ps0.contains k)
  let qO := smallCycOrders.filter (fun k => qs0.contains k)
  have hsmall_nd : smallCycOrders.Nodup := by decide
  have hpO_perm : pO.Perm ps0 := filter_perm_of_nodup_subset hsmall_nd hps0_nd hps0_small
  have hqO_perm : qO.Perm qs0 := filter_perm_of_nodup_subset hsmall_nd hqs0_nd hqs0_small
  have hpO_eq : polyOfList (listProd (pO.map cycList)) = P := by
    rw [polyOfList_listProd, List.map_map, hP_cyc]
    have hmap : (pO.map (polyOfList ∘ cycList)) = pO.map (fun k => Polynomial.cyclotomic k ℤ) :=
      List.map_congr_left fun k hk =>
        (cyclotomic_eq_polyOfList_of_mem_small (List.mem_filter.mp hk).1).symm
    rw [hmap]
    exact (hpO_perm.map _).prod_eq
  have hqO_eq : polyOfList (listProd (qO.map cycList)) = Q := by
    rw [polyOfList_listProd, List.map_map, hQ_cyc]
    have hmap : (qO.map (polyOfList ∘ cycList)) = qO.map (fun k => Polynomial.cyclotomic k ℤ) :=
      List.map_congr_left fun k hk =>
        (cyclotomic_eq_polyOfList_of_mem_small (List.mem_filter.mp hk).1).symm
    rw [hmap]
    exact (hqO_perm.map _).prod_eq
  -- Verify all hypotheses of `checkDegM D.m` for `(pO, qO)`
  have hcycDeg_eq : ∀ k ∈ smallCycOrders, cycDeg k = Nat.totient k := by decide +kernel
  have hpO_deg : (pO.map cycDeg).sum = D.m := by
    have h1 : pO.map cycDeg = pO.map Nat.totient :=
      List.map_congr_left fun k hk => hcycDeg_eq k (List.mem_filter.mp hk).1
    rw [h1, (hpO_perm.map _).sum_eq, ← hdeg_list, ← hP_cyc, D.hPd]
  have hqO_deg : (qO.map cycDeg).sum = D.m := by
    have h1 : qO.map cycDeg = qO.map Nat.totient :=
      List.map_congr_left fun k hk => hcycDeg_eq k (List.mem_filter.mp hk).1
    rw [h1, (hqO_perm.map _).sum_eq, ← hdeg_list, ← hQ_cyc, D.hQd]
  have hpO_mem : pO ∈ subsetsOfDeg D.m := by
    unfold subsetsOfDeg
    rw [List.mem_map]
    refine ⟨(pO, D.m), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
    have h := mem_enumSubsetsAux smallCycOrders pO D.m List.filter_sublist hpO_deg.le
    rwa [hpO_deg] at h
  have hqO_mem : qO ∈ subsetsOfDeg D.m := by
    unfold subsetsOfDeg
    rw [List.mem_map]
    refine ⟨(qO, D.m), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
    have h := mem_enumSubsetsAux smallCycOrders qO D.m List.filter_sublist hqO_deg.le
    rwa [hqO_deg] at h
  have h1_qO : 1 ∈ qO := by
    have hq1 := D.Q_eval_one
    rw [hQ_cyc, Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at hq1
    obtain ⟨p, hp, hp0⟩ := hq1
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    have hk1 : k = 1 := by
      have hkpos := hqs0_pos k hk
      have hC : (Polynomial.cyclotomic k ℂ).IsRoot 1 := by
        rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic k (Int.castRingHom ℂ),
          ← map_one (Int.castRingHom ℂ), Polynomial.eval_map_apply, hp0, map_zero]
      haveI : NeZero k := ⟨hkpos.ne'⟩
      have hprim := (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mp hC
      have hdvd : k ∣ 1 := hprim.dvd_of_pow_eq_one 1 (by simp)
      have hle : k ≤ 1 := Nat.le_of_dvd (by decide) hdvd
      omega
    subst hk1
    exact hqO_perm.mem_iff.mpr hk
  have h1_not_pO : 1 ∉ pO := by
    intro h1
    apply D.P_eval_one_ne_zero
    rw [hP_cyc, Polynomial.eval_list_prod]
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨Polynomial.cyclotomic 1 ℤ, List.mem_map.mpr ⟨1, hpO_perm.mem_iff.mp h1, rfl⟩, by simp⟩
  have hdisj : ∀ k ∈ pO, k ∉ qO := by
    intro k hkp hkq
    have hkpos := hps0_pos k (hpO_perm.mem_iff.mp hkp)
    let z : ℂ := circleRoot (2 * Real.pi / k)
    have hprim : IsPrimitiveRoot z k := by
      have := Complex.isPrimitiveRoot_exp k hkpos.ne'
      have heq : Complex.exp (2 * Real.pi * Complex.I / k) = z := by
        unfold z circleRoot; congr 1; push_cast; ring
      rwa [heq] at this
    have hz_cyc : (Polynomial.cyclotomic k ℂ).eval z = 0 := by
      haveI : NeZero k := ⟨hkpos.ne'⟩
      exact (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mpr hprim
    have hPz : (P.map (Int.castRingHom ℂ)).eval z = 0 := by
      rw [hP_cyc, Polynomial.map_list_prod, Polynomial.eval_list_prod]
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨Polynomial.cyclotomic k ℤ |>.map (Int.castRingHom ℂ),
        List.mem_map_of_mem (List.mem_map_of_mem (hpO_perm.mem_iff.mp hkp)), ?_⟩
      rwa [Polynomial.map_cyclotomic]
    have hQz : (Q.map (Int.castRingHom ℂ)).eval z = 0 := by
      rw [hQ_cyc, Polynomial.map_list_prod, Polynomial.eval_list_prod]
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨Polynomial.cyclotomic k ℤ |>.map (Int.castRingHom ℂ),
        List.mem_map_of_mem (List.mem_map_of_mem (hqO_perm.mem_iff.mp hkq)), ?_⟩
      rwa [Polynomial.map_cyclotomic]
    exact D.no_common_root_C z ⟨hPz, hQz⟩
  -- Invoke `checkDegLe8_kernel`!
  have hm_mem : D.m ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
    have := D.hm; interval_cases D.m <;> simp
  have hchk := List.all_eq_true.mp checkDegLe8_kernel D.m hm_mem
  unfold checkDegM at hchk
  have hchk_q := List.all_eq_true.mp hchk qO (List.mem_filter.mpr ⟨hqO_mem, by simp [h1_qO]⟩)
  set pL := listProd (pO.map cycList)
  set qL := listProd (qO.map cycList)
  have hq0 : listCoeff qL 0 = -1 := by rw [listCoeff_eq_coeff, hqO_eq, D.Q_coeff_zero]
  have hp0 : listCoeff pL 0 = 1 := by rw [listCoeff_eq_coeff, hpO_eq, D.P_coeff_zero]
  rw [if_neg (by simp [hq0])] at hchk_q
  have hchk_p := List.all_eq_true.mp hchk_q pO (List.mem_filter.mpr ⟨hpO_mem, by simp [h1_not_pO]⟩)
  have hnot_any : pO.any (fun k => qO.contains k) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨k, hkp, hkq⟩ := List.any_eq_true.mp h
    exact hdisj k hkp (List.contains_iff_mem.mp hkq)
  dsimp only at hchk_p
  change (if (pO.any fun k => qO.contains k) = true then true
    else if (listCoeff pL 0 != 1) = true then true
    else if (!(momentList pL qL D.m).tail.all fun x => decide (-1 ≤ x) && decide (x ≤ 1)) = true then true
    else if (!schurPosDefL D.m (toeplitzList D.m (momentList pL qL D.m))) = true then true
    else if (!isPrimitiveList D.m pL qL) = true then true
    else degLe8SeedPolys.any fun x => listEq pL x.1 && listEq qL x.2) = true at hchk_p
  rw [hnot_any, if_neg (by decide), hp0, if_neg (by decide)] at hchk_p
  -- Check `|s_k| ≤ 1` for `1 ≤ k < m` (from positive-definiteness of `gramMatrix`)
  have htail_small : (momentList pL qL D.m).tail.all (fun x => -1 ≤ x && x ≤ 1) = true := by
    rw [momentList_eq D.hm, hpO_eq, hqO_eq, List.all_eq_true]
    intro x hx
    have hx_mem : ∃ i : Fin D.m, 1 ≤ i.val ∧ x = momentSeq P Q D.m i.val := by
      have hlen : (List.ofFn fun i : Fin D.m => momentSeq P Q D.m i.val).tail.length = D.m - 1 := by
        simp
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_tail, List.getElem_ofFn]
      exact ⟨⟨idx + 1, by omega⟩, by dsimp; omega, rfl⟩
    obtain ⟨i, hi1, rfl⟩ := hx_mem
    have hval : momentSeq P Q D.m i.val = D.gramMatrix ⟨0, D.hm⟩ i := by
      unfold InterlacingData.gramMatrix
      congr 1; dsimp; omega
    have hne : (Pi.single ⟨0, D.hm⟩ 1 : Fin D.m → ℤ) ≠ Pi.single i 1 := by
      intro h; have := congrFun h i
      simp [show i ≠ ⟨0, D.hm⟩ from fun h' => by have := congrArg Fin.val h'; dsimp at this; omega] at this
    have hne_neg : (Pi.single ⟨0, D.hm⟩ 1 : Fin D.m → ℤ) ≠ -(Pi.single i 1) := by
      intro h; have := congrFun h i
      simp [show i ≠ ⟨0, D.hm⟩ from fun h' => by have := congrArg Fin.val h'; dsimp at this; omega] at this
    have hp1 := BZ_pos_of_BR_pos D.gramMatrix_posDef _ (sub_ne_zero.mpr hne)
    have hp2 := BZ_pos_of_BR_pos D.gramMatrix_posDef _
      (show (Pi.single ⟨0, D.hm⟩ 1 : Fin D.m → ℤ) + Pi.single i 1 ≠ 0 from fun h => hne_neg (eq_neg_of_add_eq_zero_left h))
    rw [BZ_sub_left, BZ_sub_right, BZ_sub_right, BZ_single_single, BZ_single_single,
      BZ_single_single, BZ_single_single, D.gramMatrix_diag, D.gramMatrix_diag,
      show D.gramMatrix i ⟨0, D.hm⟩ = D.gramMatrix ⟨0, D.hm⟩ i from
        congrFun (congrFun D.gramMatrix_transpose ⟨0, D.hm⟩) i] at hp1
    rw [BZ_add_left, BZ_add_right, BZ_add_right, BZ_single_single, BZ_single_single,
      BZ_single_single, BZ_single_single, D.gramMatrix_diag, D.gramMatrix_diag,
      show D.gramMatrix i ⟨0, D.hm⟩ = D.gramMatrix ⟨0, D.hm⟩ i from
        congrFun (congrFun D.gramMatrix_transpose ⟨0, D.hm⟩) i] at hp2
    rw [hval]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hschur : schurPosDefL D.m (toeplitzList D.m (momentList pL qL D.m)) = true := by
    rw [toeplitzList_eq D hpO_eq hqO_eq]
    exact schurPosDefL_of_posDef D.gramMatrix D.gramMatrix_transpose D.gramMatrix_posDef
  have hprimL : isPrimitiveList D.m pL qL = true :=
    isPrimitiveList_of_primitive hpO_eq hqO_eq D.hPd D.hQd hprim
  rw [htail_small, hschur, hprimL] at hchk_p
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hchk_p
  obtain ⟨⟨sp, sq⟩, hmem_sp, heq_pq⟩ := List.any_eq_true.mp hchk_p
  obtain ⟨⟨s, neg⟩, hmem_s, hpair_eq⟩ := List.mem_map.mp hmem_sp
  have hadm := allDegLe8Seeds_admissible (s, neg) hmem_s
  have ⟨heqP, heqQ⟩ : listEq pL sp = true ∧ listEq qL sq = true := by
    simpa [Bool.and_eq_true] using heq_pq
  have hP_eq : P = polyOfList sp := by rw [← hpO_eq]; exact polyOfList_eq_of_listEq heqP
  have hQ_eq : Q = polyOfList sq := by rw [← hqO_eq]; exact polyOfList_eq_of_listEq heqQ
  refine ⟨s, neg, hadm, ?_⟩
  have hseed := polyOfList_seedPolyList s neg hadm
  rw [hpair_eq] at hseed
  rw [hP_eq, hQ_eq, ← hseed]

end HGM.Lorentzian.McKeeSmyth
