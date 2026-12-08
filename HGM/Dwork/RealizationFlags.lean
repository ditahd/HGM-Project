import HGM.Dwork.ModelSupplements
import HGM.Core.Reversible.Rigidity
import HGM.Core.LinearAlgebra.SymplecticGeneration

/-!
# Dwork Section 13 Realization and Flag-Chamber Results: Propositions 13.1 and 13.3

Establishes the algebraic realization and flag-chamber properties of Propositions 13.1 and 13.3 in Part III:

1. **Proposition 13.1 (`prop:realization`)**:
   - `AngleConfig.betaForm`: symmetric bilinear form `β(a, b) = λ_Θ(a b)` on `A = Fin r → ℝ`,
     proved symmetric, nondegenerate, and of exact split signature `(⌈r/2⌉, ⌊r/2⌋)`
     (`betaForm_signature`).
   - `AngleConfig.sigma`: the `β`-adjoint anti-involution on `End_ℝ(A)`, proving `σ² = id`,
     anti-multiplicativity, and `σ`-self-adjointness of every multiplication operator `a ∈ A`,
     the rank-one projection `P = 1 · λ_Θ`, and `∂ = P - I`.
   - `AngleConfig.Sp2Sigma` and `AngleConfig.Sp2Sigma.symplecticGroupEquiv`: explicit group
     isomorphism `Sp(V, Ω) ≃* Sp₂(End_ℝ(A), σ)` sending `A, B, U, X` into `Sp₂(End_ℝ(A), σ)`,
     while `E` is anti-symplectic.
   - `AngleConfig.lambdaTheta_unique_of_charpoly` and `AngleConfig.lambdaTheta_unique_of_unipotent`:
     unconditional proof that for an arbitrary state `ℓ : A →ₗ[ℝ] ℝ` (`ℓ 1 = 1`),
     `A_ℓ = u_-(1·ℓ - I) u_+(w)` is unipotent (equivalently has characteristic polynomial
     `(x - 1)^{2r}`) if and only if `ℓ = λ_Θ`.

2. **Proposition 13.3 (`prop:flag-chamber`)**:
   - `AngleConfig.spectralFlag`, `spectralFlagU`, `spectralFlagE`: the complete spectral flag
     `F_s = {f ∈ A | ∀ k > s, f k = 0}` and its opposite `Ω`-isotropic lifts `F_s^u, F_s^e`.
   - `AngleConfig.spectralFlagU_inter_ker_AminusI_pow` and
     `AngleConfig.spectralFlagE_inter_ker_AminusI_pow`: exact line intersections
     `F_s^u ∩ ker (A - I)^{2r - 2s - 1} = ℝ · u_s` and
     `F_s^e ∩ ker (A - I)^{2r - 2s} = ℝ · e_s` for EVERY `0 ≤ s < r` (0-indexed, matching
     1-indexed `1 ≤ s ≤ r` in Proposition 13.3).
   - `AngleConfig.partialUnit_self_pos` and `AngleConfig.flagE_self_pos`: positive orientation
     `1_s(θ_s) = e_s(θ_s) = ∏_{j > s} (1 - w_j / w_s) > 0`.
   - `AngleConfig.AminusI_pow_top_apply_e0`: exact leading coefficient identity
     `(A - I)^{2r - 1} e_1 = (∏_i w_i) · u_r`.
   - `AngleConfig.flagChamber_extreme_rays`: classification of all extreme rays of the simplicial
     flag chamber `C_0 = M_0^u × M_0^e`.
-/

noncomputable section

namespace HGM.Dwork

open Polynomial BigOperators Real Matrix

/-! ### Part 1: Proposition 13.1 (`prop:realization`) -/

section Prop13_1_Realization

variable {r : ℕ} (C : AngleConfig r)

/-- Symmetric bilinear trace pairing `β(a, b) = λ_Θ(a b)` on `A = Fin r → ℝ`. -/
def AngleConfig.betaForm : LinearMap.BilinForm ℝ (Fin r → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => C.lambdaTheta (fun i => a i * b i))
    (fun a₁ a₂ b => by
      dsimp only
      have h : (fun i => (a₁ + a₂) i * b i) = (fun i => a₁ i * b i) + (fun i => a₂ i * b i) := by
        ext i; simp [add_mul]
      rw [h, map_add])
    (fun c a b => by
      dsimp only
      have h : (fun i => (c • a) i * b i) = c • (fun i => a i * b i) := by ext i; simp [mul_assoc]
      rw [h, map_smul])
    (fun a b₁ b₂ => by
      dsimp only
      have h : (fun i => a i * (b₁ + b₂) i) = (fun i => a i * b₁ i) + (fun i => a i * b₂ i) := by
        ext i; simp [mul_add]
      rw [h, map_add])
    (fun c a b => by
      dsimp only
      have h : (fun i => a i * (c • b) i) = c • (fun i => a i * b i) := by ext i; simp; ring
      rw [h, map_smul])

@[simp] theorem AngleConfig.betaForm_apply (a b : Fin r → ℝ) :
    C.betaForm a b = ∑ i : Fin r, C.weight i * (a i * b i) := by
  change C.lambdaTheta (fun i => a i * b i) = _
  rw [C.lambdaTheta_apply]

theorem AngleConfig.betaForm_isSymm : C.betaForm.IsSymm := by
  constructor
  intro a b
  simp only [AngleConfig.betaForm_apply, mul_comm]

theorem AngleConfig.betaForm_nondegenerate : C.betaForm.Nondegenerate := by
  have hleft : ∀ a : Fin r → ℝ, (∀ b, C.betaForm a b = 0) → a = 0 := by
    intro a ha
    ext i
    have hi := ha (Pi.single i 1)
    rw [C.betaForm_apply, Finset.sum_eq_single i] at hi
    · simp only [Pi.single_eq_same, mul_one] at hi
      exact (mul_eq_zero.mp hi).resolve_left (C.weight_ne_zero i)
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  exact ⟨hleft, fun b hb => hleft b fun a => by rw [C.betaForm_isSymm.eq]; exact hb a⟩

theorem AngleConfig.sympForm_eq_betaForm (v w : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.sympForm v w = C.betaForm v.2 w.1 - C.betaForm v.1 w.2 := by
  change C.lambdaTheta (fun i => v.2 i * w.1 i - v.1 i * w.2 i) =
    C.lambdaTheta (fun i => v.2 i * w.1 i) - C.lambdaTheta (fun i => v.1 i * w.2 i)
  rw [← map_sub]; rfl

/-- Explicit diagonalizing equivalence exhibiting the exact split signature
`(⌈r / 2⌉, ⌊r / 2⌋) = ((r + 1) / 2, r / 2)` of `β(a, b) = λ_Θ(a b)`. -/
def AngleConfig.betaSignatureEquiv :
    (Fin r → ℝ) ≃ₗ[ℝ] ((Fin ((r + 1) / 2) → ℝ) × (Fin (r / 2) → ℝ)) where
  toFun a :=
    (fun i => Real.sqrt (C.weight ⟨2 * i.val, by omega⟩) * a ⟨2 * i.val, by omega⟩,
     fun j => Real.sqrt (-C.weight ⟨2 * j.val + 1, by omega⟩) * a ⟨2 * j.val + 1, by omega⟩)
  invFun p k :=
    if h : Even k.val then
      (Real.sqrt (C.weight k))⁻¹ * p.1 ⟨k.val / 2, by have := k.isLt; omega⟩
    else
      (Real.sqrt (-C.weight k))⁻¹ * p.2 ⟨k.val / 2, by
        have hk := k.isLt
        have hodd := Nat.not_even_iff_odd.mp h
        obtain ⟨t, ht⟩ := hodd; omega⟩
  left_inv a := by
    ext k
    by_cases h : Even k.val
    · have hpos : 0 < C.weight k := by
        have hs := C.weight_sign k
        rw [h.neg_one_pow, one_mul] at hs
        exact hs
      have hsq : Real.sqrt (C.weight k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hidx : (⟨2 * (k.val / 2), by have := k.isLt; omega⟩ : Fin r) = k := by
        ext; dsimp; obtain ⟨t, ht⟩ := h; omega
      simp only [dif_pos h, hidx, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
    · have hodd : Odd k.val := Nat.not_even_iff_odd.mp h
      have hpos : 0 < -C.weight k := by
        have hs := C.weight_sign k
        rw [hodd.neg_one_pow] at hs
        linarith
      have hsq : Real.sqrt (-C.weight k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hidx : (⟨2 * (k.val / 2) + 1, by have := k.isLt; obtain ⟨t, ht⟩ := hodd; omega⟩ : Fin r) = k := by
        ext; dsimp; obtain ⟨t, ht⟩ := hodd; omega
      simp only [dif_neg h, hidx, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
  right_inv p := by
    apply Prod.ext
    · ext i
      have hev : Even (2 * i.val) := ⟨i.val, by ring⟩
      have hpos : 0 < C.weight ⟨2 * i.val, by omega⟩ := by
        have hs := C.weight_sign ⟨2 * i.val, by omega⟩
        rw [hev.neg_one_pow, one_mul] at hs
        exact hs
      have hsq : Real.sqrt (C.weight ⟨2 * i.val, by omega⟩) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hdiv : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin ((r + 1) / 2)) = i := by
        ext; dsimp; omega
      simp only [dif_pos hev, hdiv, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
    · ext j
      have hodd : Odd (2 * j.val + 1) := ⟨j.val, by ring⟩
      have hnev : ¬ Even (2 * j.val + 1) := Nat.not_even_iff_odd.mpr hodd
      have hpos : 0 < -C.weight ⟨2 * j.val + 1, by omega⟩ := by
        have hs := C.weight_sign ⟨2 * j.val + 1, by omega⟩
        rw [hodd.neg_one_pow] at hs
        linarith
      have hsq : Real.sqrt (-C.weight ⟨2 * j.val + 1, by omega⟩) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hdiv : (⟨(2 * j.val + 1) / 2, by have := j.isLt; omega⟩ : Fin (r / 2)) = j := by
        ext; dsimp; omega
      simp only [dif_neg hnev, hdiv, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  map_add' a b := by
    apply Prod.ext <;> (ext i; simp [mul_add])
  map_smul' c a := by
    apply Prod.ext <;> (ext i; simp; ring)

/-- **Proposition 13.1 (Signature of `β`)**: `β(a, b) = λ_Θ(a b)` has exact split signature
`((r + 1) / 2, r / 2) = (⌈r / 2⌉, ⌊r / 2⌋)`. -/
theorem AngleConfig.betaForm_signature (a b : Fin r → ℝ) :
    C.betaForm a b =
      (∑ i : Fin ((r + 1) / 2), (C.betaSignatureEquiv a).1 i * (C.betaSignatureEquiv b).1 i) -
      (∑ j : Fin (r / 2), (C.betaSignatureEquiv a).2 j * (C.betaSignatureEquiv b).2 j) := by
  rw [C.betaForm_apply]
  let E := Finset.univ.filter (fun k : Fin r => Even k.val)
  let O := Finset.univ.filter (fun k : Fin r => ¬ Even k.val)
  have hdisj : Disjoint E O := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : E ∪ O = Finset.univ := by
    ext k; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (Even k.val)
  rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · symm
    refine Finset.sum_bij (fun (i : Fin ((r + 1) / 2)) _ => (⟨2 * i.val, by omega⟩ : Fin r))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.val, by ring⟩⟩)
      (fun i₁ _ i₂ _ h => by ext; have := congrArg Fin.val h; dsimp at this; omega)
      (fun k hk => ?_) (fun i _ => ?_)
    · have hev : Even k.val := (Finset.mem_filter.mp hk).2
      refine ⟨⟨k.val / 2, by have := k.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; obtain ⟨t, ht⟩ := hev; omega
    · have hev : Even (2 * i.val) := ⟨i.val, by ring⟩
      have hpos : 0 ≤ C.weight ⟨2 * i.val, by omega⟩ := by
        have hs := C.weight_sign ⟨2 * i.val, by omega⟩
        rw [hev.neg_one_pow, one_mul] at hs
        exact hs.le
      dsimp only [AngleConfig.betaSignatureEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      calc Real.sqrt (C.weight ⟨2 * i.val, by omega⟩) * a ⟨2 * i.val, by omega⟩ *
              (Real.sqrt (C.weight ⟨2 * i.val, by omega⟩) * b ⟨2 * i.val, by omega⟩)
          = (Real.sqrt (C.weight ⟨2 * i.val, by omega⟩) *
              Real.sqrt (C.weight ⟨2 * i.val, by omega⟩)) *
              (a ⟨2 * i.val, by omega⟩ * b ⟨2 * i.val, by omega⟩) := by ring
        _ = C.weight ⟨2 * i.val, by omega⟩ *
              (a ⟨2 * i.val, by omega⟩ * b ⟨2 * i.val, by omega⟩) := by
              rw [Real.mul_self_sqrt hpos]
  · symm
    refine Finset.sum_bij (fun (j : Fin (r / 2)) _ => (⟨2 * j.val + 1, by omega⟩ : Fin r))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_even_iff_odd.mpr ⟨j.val, by ring⟩⟩)
      (fun j₁ _ j₂ _ h => by ext; have := congrArg Fin.val h; dsimp at this; omega)
      (fun k hk => ?_) (fun j _ => ?_)
    · have hodd : Odd k.val := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
      obtain ⟨t, ht⟩ := hodd
      refine ⟨⟨k.val / 2, by have := k.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · have hodd : Odd (2 * j.val + 1) := ⟨j.val, by ring⟩
      have hpos : 0 ≤ -C.weight ⟨2 * j.val + 1, by omega⟩ := by
        have hs := C.weight_sign ⟨2 * j.val + 1, by omega⟩
        rw [hodd.neg_one_pow] at hs
        linarith
      dsimp only [AngleConfig.betaSignatureEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      calc -(Real.sqrt (-C.weight ⟨2 * j.val + 1, by omega⟩) * a ⟨2 * j.val + 1, by omega⟩ *
              (Real.sqrt (-C.weight ⟨2 * j.val + 1, by omega⟩) * b ⟨2 * j.val + 1, by omega⟩))
          = -((Real.sqrt (-C.weight ⟨2 * j.val + 1, by omega⟩) *
              Real.sqrt (-C.weight ⟨2 * j.val + 1, by omega⟩)) *
              (a ⟨2 * j.val + 1, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩)) := by ring
        _ = C.weight ⟨2 * j.val + 1, by omega⟩ *
              (a ⟨2 * j.val + 1, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩) := by
              rw [Real.mul_self_sqrt hpos]; ring

/-! #### Adjoint involution `σ` on `R = End_ℝ(A)` and `Sp(V, Ω) ≃* Sp₂(End_ℝ(A), σ)` -/

/-- The `β`-adjoint anti-involution `σ` on `End_ℝ(A)` (Proposition 13.1). -/
def AngleConfig.sigma (T : Module.End ℝ (Fin r → ℝ)) : Module.End ℝ (Fin r → ℝ) where
  toFun b i := (C.weight i)⁻¹ * ∑ j : Fin r, C.weight j * T (Pi.single i 1) j * b j
  map_add' b₁ b₂ := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c b := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Defining adjoint identity `β(T a, b) = β(a, σ(T) b)`. -/
theorem AngleConfig.betaForm_sigma (T : Module.End ℝ (Fin r → ℝ)) (a b : Fin r → ℝ) :
    C.betaForm (T a) b = C.betaForm a (C.sigma T b) := by
  have ha : a = ∑ i : Fin r, a i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hTa : ∀ j : Fin r, T a j = ∑ i : Fin r, a i * T (Pi.single i 1) j := by
    intro j
    conv_lhs => rw [ha, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  simp only [AngleConfig.betaForm_apply, hTa, AngleConfig.sigma, LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ j : Fin r, C.weight j * ((∑ i : Fin r, a i * T (Pi.single i 1) j) * b j)
      = ∑ j : Fin r, ∑ i : Fin r, C.weight j * a i * T (Pi.single i 1) j * b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin r, ∑ j : Fin r, C.weight j * a i * T (Pi.single i 1) j * b j :=
          Finset.sum_comm
    _ = ∑ i : Fin r, C.weight i *
          (a i * ((C.weight i)⁻¹ * ∑ j : Fin r, C.weight j * T (Pi.single i 1) j * b j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hw : C.weight i ≠ 0 := C.weight_ne_zero i
          have hcancel : C.weight i * (a i * ((C.weight i)⁻¹ *
              ∑ j : Fin r, C.weight j * T (Pi.single i 1) j * b j)) =
              a i * ∑ j : Fin r, C.weight j * T (Pi.single i 1) j * b j := by
            field_simp [hw]
          rw [hcancel, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

theorem AngleConfig.sigma_unique (T S : Module.End ℝ (Fin r → ℝ))
    (h : ∀ a b, C.betaForm (T a) b = C.betaForm a (S b)) : S = C.sigma T := by
  apply LinearMap.ext; intro b
  apply sub_eq_zero.mp
  apply C.betaForm_nondegenerate.2 (S b - C.sigma T b)
  intro a
  rw [map_sub, ← h a b, C.betaForm_sigma, sub_self]

theorem AngleConfig.sigma_sigma (T : Module.End ℝ (Fin r → ℝ)) :
    C.sigma (C.sigma T) = T := by
  symm
  apply C.sigma_unique
  intro a b
  rw [C.betaForm_isSymm.eq (C.sigma T a) b, ← C.betaForm_sigma, C.betaForm_isSymm.eq]

theorem AngleConfig.sigma_comp (S T : Module.End ℝ (Fin r → ℝ)) :
    C.sigma (S.comp T) = (C.sigma T).comp (C.sigma S) := by
  symm
  apply C.sigma_unique
  intro a b
  simp only [LinearMap.comp_apply, C.betaForm_sigma]

theorem AngleConfig.sigma_id : C.sigma LinearMap.id = LinearMap.id := by
  symm; apply C.sigma_unique; intro a b; rfl

theorem AngleConfig.sigma_zero : C.sigma 0 = 0 := by
  symm; apply C.sigma_unique; intro a b; simp

theorem AngleConfig.sigma_add (S T : Module.End ℝ (Fin r → ℝ)) :
    C.sigma (S + T) = C.sigma S + C.sigma T := by
  symm; apply C.sigma_unique; intro a b
  simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, C.betaForm_sigma]

theorem AngleConfig.sigma_neg (T : Module.End ℝ (Fin r → ℝ)) :
    C.sigma (-T) = -C.sigma T := by
  symm; apply C.sigma_unique; intro a b
  simp only [LinearMap.neg_apply, map_neg, C.betaForm_sigma]

/-- Multiplication by any `m ∈ A` is `σ`-self-adjoint (Proposition 13.1). -/
def AngleConfig.mulDiag (_C : AngleConfig r) (m : Fin r → ℝ) : Module.End ℝ (Fin r → ℝ) where
  toFun a i := m i * a i
  map_add' a b := by ext i; simp [mul_add]
  map_smul' c a := by ext i; simp; ring

theorem AngleConfig.sigma_mulDiag (m : Fin r → ℝ) :
    C.sigma (C.mulDiag m) = C.mulDiag m := by
  symm; apply C.sigma_unique; intro a b
  simp only [AngleConfig.betaForm_apply, AngleConfig.mulDiag, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem AngleConfig.sigma_mulW : C.sigma C.mulW = C.mulW := by
  have : C.mulW = C.mulDiag C.w := rfl
  rw [this]; exact C.sigma_mulDiag C.w

/-- The rank-one projection `P = 1 · λ_Θ` is `σ`-self-adjoint (Proposition 13.1). -/
theorem AngleConfig.sigma_projP : C.sigma C.projP = C.projP := by
  symm; apply C.sigma_unique; intro a b
  simp only [AngleConfig.betaForm_apply, AngleConfig.projP_apply]
  have h1 : ∑ i : Fin r, C.weight i * (C.lambdaTheta a * b i) =
      C.lambdaTheta a * C.lambdaTheta b := by
    rw [C.lambdaTheta_apply b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin r, C.weight i * (a i * C.lambdaTheta b) =
      C.lambdaTheta a * C.lambdaTheta b := by
    rw [C.lambdaTheta_apply a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]

/-- The coupling operator `∂ = P - I` is `σ`-self-adjoint (Proposition 13.1). -/
theorem AngleConfig.sigma_dOp : C.sigma C.dOp = C.dOp := by
  rw [AngleConfig.dOp, sub_eq_add_neg, C.sigma_add, C.sigma_neg, C.sigma_projP, C.sigma_id,
    ← sub_eq_add_neg]

/-- `2 × 2` block matrices over `End_ℝ(A)` satisfying the `[ABRRW, §3.1]` symplectic condition
`M^σ J M = J` (with `J = [[0, -I], [I, 0]]`, matching `Ω((x, y), (x', y')) = β(y, x') - β(x, y')`),
equipped with its natural group structure `Sp₂(End_ℝ(A), σ)`. -/
structure AngleConfig.Sp2Sigma where
  a : Module.End ℝ (Fin r → ℝ)
  b : Module.End ℝ (Fin r → ℝ)
  c : Module.End ℝ (Fin r → ℝ)
  d : Module.End ℝ (Fin r → ℝ)
  ac_symm : (C.sigma a).comp c = (C.sigma c).comp a
  bd_symm : (C.sigma b).comp d = (C.sigma d).comp b
  det_one : (C.sigma d).comp a - (C.sigma b).comp c = LinearMap.id

namespace AngleConfig.Sp2Sigma

variable {C}

@[ext] theorem ext {M N : C.Sp2Sigma} (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only [mk.injEq]; exact ⟨ha, hb, hc, hd⟩

/-- Underlying linear endomorphism on `A × A`. -/
def toEnd (M : C.Sp2Sigma) : Module.End ℝ ((Fin r → ℝ) × (Fin r → ℝ)) where
  toFun v := (M.a v.1 + M.b v.2, M.c v.1 + M.d v.2)
  map_add' v w := by apply Prod.ext <;> simp [map_add] <;> abel
  map_smul' t v := by apply Prod.ext <;> simp [map_smul]

/-- Formal symplectic adjoint inverse `M⁻¹ = [[σ d, -σ b], [-σ c, σ a]]`. -/
def invEnd (M : C.Sp2Sigma) : Module.End ℝ ((Fin r → ℝ) × (Fin r → ℝ)) where
  toFun v := (C.sigma M.d v.1 - C.sigma M.b v.2, -C.sigma M.c v.1 + C.sigma M.a v.2)
  map_add' v w := by apply Prod.ext <;> simp [map_add] <;> abel
  map_smul' t v := by apply Prod.ext <;> simp [map_smul, smul_sub, smul_add]

theorem invEnd_comp_toEnd (M : C.Sp2Sigma) : M.invEnd.comp M.toEnd = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨x, y⟩
  have h1 := LinearMap.congr_fun M.det_one x
  have h2 := LinearMap.congr_fun M.bd_symm y
  have h3 := LinearMap.congr_fun M.ac_symm x
  have h4 : (C.sigma M.a).comp M.d - (C.sigma M.c).comp M.b = LinearMap.id := by
    have hs := congrArg C.sigma M.det_one
    rw [sub_eq_add_neg, C.sigma_add, C.sigma_neg, C.sigma_comp, C.sigma_comp,
      C.sigma_sigma, C.sigma_sigma, C.sigma_id, ← sub_eq_add_neg] at hs
    exact hs
  have h4y := LinearMap.congr_fun h4 y
  apply Prod.ext
  · change C.sigma M.d (M.a x + M.b y) - C.sigma M.b (M.c x + M.d y) = x
    simp only [map_add, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 ⊢
    rw [h2]; abel_nf at h1 ⊢; exact h1
  · change -C.sigma M.c (M.a x + M.b y) + C.sigma M.a (M.c x + M.d y) = y
    simp only [map_add, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at h3 h4y ⊢
    rw [h3]; abel_nf at h4y ⊢; exact h4y

/-- In finite dimension, a left inverse of an endomorphism is a two-sided inverse. -/
theorem toEnd_comp_invEnd (M : C.Sp2Sigma) : M.toEnd.comp M.invEnd = LinearMap.id := by
  have hmul : M.invEnd * M.toEnd = 1 := M.invEnd_comp_toEnd
  exact mul_eq_one_comm.mp hmul

/-- Convert `M ∈ Sp₂(End_ℝ(A), σ)` to a symplectic linear equivalence on `A × A`. -/
def toLinearEquiv (M : C.Sp2Sigma) : ((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) :=
  LinearEquiv.ofLinear M.toEnd M.invEnd M.toEnd_comp_invEnd M.invEnd_comp_toEnd

theorem toLinearEquiv_preserves_sympForm (M : C.Sp2Sigma)
    (v w : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.sympForm (M.toLinearEquiv v) (M.toLinearEquiv w) = C.sympForm v w := by
  rw [C.sympForm_eq_betaForm, C.sympForm_eq_betaForm]
  change C.betaForm (M.c v.1 + M.d v.2) (M.a w.1 + M.b w.2) -
      C.betaForm (M.a v.1 + M.b v.2) (M.c w.1 + M.d w.2) =
    C.betaForm v.2 w.1 - C.betaForm v.1 w.2
  simp only [map_add, LinearMap.add_apply]
  have hac : C.betaForm (M.c v.1) (M.a w.1) = C.betaForm (M.a v.1) (M.c w.1) := by
    rw [C.betaForm_sigma, C.betaForm_sigma]
    have h := LinearMap.congr_fun M.ac_symm w.1
    simp only [LinearMap.comp_apply] at h
    rw [h]
  have hbd : C.betaForm (M.d v.2) (M.b w.2) = C.betaForm (M.b v.2) (M.d w.2) := by
    rw [C.betaForm_sigma, C.betaForm_sigma]
    have h := LinearMap.congr_fun M.bd_symm w.2
    simp only [LinearMap.comp_apply] at h
    rw [h]
  have hda : C.betaForm (M.d v.2) (M.a w.1) - C.betaForm (M.b v.2) (M.c w.1) = C.betaForm v.2 w.1 := by
    rw [C.betaForm_sigma, C.betaForm_sigma, ← map_sub]
    have h := LinearMap.congr_fun M.det_one w.1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [h]
  have hcb : C.betaForm (M.c v.1) (M.b w.2) - C.betaForm (M.a v.1) (M.d w.2) = -C.betaForm v.1 w.2 := by
    rw [C.betaForm_isSymm.eq (M.c v.1), C.betaForm_isSymm.eq (M.a v.1),
      C.betaForm_isSymm.eq v.1 w.2, C.betaForm_sigma, C.betaForm_sigma, ← map_sub]
    have h := LinearMap.congr_fun M.det_one v.1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    have hneg : (C.sigma M.b) (M.c v.1) - (C.sigma M.d) (M.a v.1) = -v.1 := by
      rw [← neg_sub, h]
    rw [hneg, map_neg]
  linarith

/-- Extract block matrix entries from any `g ∈ Sp(V, Ω)` and prove `g ∈ Sp₂(End_ℝ(A), σ)`. -/
def ofSymplectic (g : HGM.SymplecticGeneration.symplecticGroup C.sympForm) : C.Sp2Sigma :=
  let a : Module.End ℝ (Fin r → ℝ) := (LinearMap.fst ℝ _ _).comp (g.val.toLinearMap.comp (LinearMap.inl ℝ _ _))
  let b : Module.End ℝ (Fin r → ℝ) := (LinearMap.fst ℝ _ _).comp (g.val.toLinearMap.comp (LinearMap.inr ℝ _ _))
  let c : Module.End ℝ (Fin r → ℝ) := (LinearMap.snd ℝ _ _).comp (g.val.toLinearMap.comp (LinearMap.inl ℝ _ _))
  let d : Module.End ℝ (Fin r → ℝ) := (LinearMap.snd ℝ _ _).comp (g.val.toLinearMap.comp (LinearMap.inr ℝ _ _))
  { a := a, b := b, c := c, d := d
    ac_symm := by
      apply LinearMap.ext; intro x
      apply sub_eq_zero.mp
      apply C.betaForm_nondegenerate.2 ((C.sigma a (c x)) - (C.sigma c (a x)))
      intro y
      rw [map_sub, ← C.betaForm_sigma, ← C.betaForm_sigma]
      have hg := g.property (y, 0) (x, 0)
      rw [C.sympForm_eq_betaForm, C.sympForm_eq_betaForm] at hg
      simp only [map_zero, LinearMap.zero_apply, sub_zero] at hg
      have h1 : (g.val (y, 0)).1 = a y := rfl
      have h2 : (g.val (y, 0)).2 = c y := rfl
      have h3 : (g.val (x, 0)).1 = a x := rfl
      have h4 : (g.val (x, 0)).2 = c x := rfl
      rw [h1, h2, h3, h4] at hg
      linarith
    bd_symm := by
      apply LinearMap.ext; intro x
      apply sub_eq_zero.mp
      apply C.betaForm_nondegenerate.2 ((C.sigma b (d x)) - (C.sigma d (b x)))
      intro y
      rw [map_sub, ← C.betaForm_sigma, ← C.betaForm_sigma]
      have hg := g.property (0, y) (0, x)
      rw [C.sympForm_eq_betaForm, C.sympForm_eq_betaForm] at hg
      simp only [map_zero, LinearMap.zero_apply, sub_zero] at hg
      have h1 : (g.val (0, y)).1 = b y := rfl
      have h2 : (g.val (0, y)).2 = d y := rfl
      have h3 : (g.val (0, x)).1 = b x := rfl
      have h4 : (g.val (0, x)).2 = d x := rfl
      rw [h1, h2, h3, h4] at hg
      linarith
    det_one := by
      apply LinearMap.ext; intro x
      apply sub_eq_zero.mp
      apply C.betaForm_nondegenerate.2 (((C.sigma d) (a x) - (C.sigma b) (c x)) - x)
      intro y
      rw [map_sub, map_sub, ← C.betaForm_sigma, ← C.betaForm_sigma]
      have hg := g.property (0, y) (x, 0)
      rw [C.sympForm_eq_betaForm, C.sympForm_eq_betaForm] at hg
      simp only [map_zero, sub_zero] at hg
      have h1 : (g.val (0, y)).1 = b y := rfl
      have h2 : (g.val (0, y)).2 = d y := rfl
      have h3 : (g.val (x, 0)).1 = a x := rfl
      have h4 : (g.val (x, 0)).2 = c x := rfl
      rw [h1, h2, h3, h4] at hg
      linarith }

/-- Map `Sp₂(End_ℝ(A), σ)` into `Sp(V, Ω)`. -/
def toSymplectic (M : C.Sp2Sigma) : HGM.SymplecticGeneration.symplecticGroup C.sympForm :=
  ⟨M.toLinearEquiv, M.toLinearEquiv_preserves_sympForm⟩

theorem toSymplectic_ofSymplectic (g : HGM.SymplecticGeneration.symplecticGroup C.sympForm) :
    (ofSymplectic g).toSymplectic = g := by
  apply Subtype.ext; apply LinearEquiv.ext; rintro ⟨x, y⟩
  have hxy : (x, y) = (x, (0 : Fin r → ℝ)) + (0, y) := by apply Prod.ext <;> simp
  change ((g.val (x, 0)).1 + (g.val (0, y)).1, (g.val (x, 0)).2 + (g.val (0, y)).2) = g.val (x, y)
  conv_rhs => rw [hxy, map_add]
  apply Prod.ext <;> rfl

theorem ofSymplectic_toSymplectic (M : C.Sp2Sigma) :
    ofSymplectic M.toSymplectic = M := by
  ext x <;> simp [ofSymplectic, toSymplectic, toLinearEquiv, toEnd]

/-- Identity element in `Sp₂(End_ℝ(A), σ)`. -/
def oneElem : C.Sp2Sigma where
  a := LinearMap.id
  b := 0
  c := 0
  d := LinearMap.id
  ac_symm := by simp [C.sigma_zero]
  bd_symm := by simp [C.sigma_zero]
  det_one := by simp [C.sigma_id, C.sigma_zero]

theorem oneElem_toSymplectic : (oneElem (C := C)).toSymplectic = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; rintro ⟨x, y⟩
  change (x + 0, 0 + y) = (x, y); simp

/-- Natural group instance on `Sp₂(End_ℝ(A), σ)` via block multiplication. -/
instance : Group C.Sp2Sigma where
  one := oneElem
  mul M N := ofSymplectic (M.toSymplectic * N.toSymplectic)
  inv M := ofSymplectic (M.toSymplectic⁻¹)
  mul_assoc M N P := by
    change ofSymplectic ((ofSymplectic (M.toSymplectic * N.toSymplectic)).toSymplectic * P.toSymplectic) =
      ofSymplectic (M.toSymplectic * (ofSymplectic (N.toSymplectic * P.toSymplectic)).toSymplectic)
    rw [toSymplectic_ofSymplectic, toSymplectic_ofSymplectic, mul_assoc]
  one_mul M := by
    change ofSymplectic (oneElem.toSymplectic * M.toSymplectic) = M
    rw [oneElem_toSymplectic, one_mul, ofSymplectic_toSymplectic]
  mul_one M := by
    change ofSymplectic (M.toSymplectic * oneElem.toSymplectic) = M
    rw [oneElem_toSymplectic, mul_one, ofSymplectic_toSymplectic]
  inv_mul_cancel M := by
    change ofSymplectic ((ofSymplectic (M.toSymplectic⁻¹)).toSymplectic * M.toSymplectic) = oneElem
    rw [toSymplectic_ofSymplectic, inv_mul_cancel, ← oneElem_toSymplectic, ofSymplectic_toSymplectic]

/-- Explicit block-multiplication formula in `Sp₂(End_ℝ(A), σ)`. -/
theorem mul_blocks (M N : C.Sp2Sigma) :
    (M * N).a = M.a.comp N.a + M.b.comp N.c ∧
    (M * N).b = M.a.comp N.b + M.b.comp N.d ∧
    (M * N).c = M.c.comp N.a + M.d.comp N.c ∧
    (M * N).d = M.c.comp N.b + M.d.comp N.d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply LinearMap.ext; intro x; simp [HMul.hMul, Mul.mul,
    ofSymplectic, toSymplectic, toLinearEquiv, toEnd])

/-- **Proposition 13.1 (Group identification)**: `Sp(V, Ω) ≃* Sp₂(End_ℝ(A), σ)`. -/
def symplecticGroupEquiv :
    HGM.SymplecticGeneration.symplecticGroup C.sympForm ≃* C.Sp2Sigma where
  toFun := ofSymplectic
  invFun := toSymplectic
  left_inv := toSymplectic_ofSymplectic
  right_inv := ofSymplectic_toSymplectic
  map_mul' g h := by
    change ofSymplectic (g * h) = ofSymplectic ((ofSymplectic g).toSymplectic * (ofSymplectic h).toSymplectic)
    rw [toSymplectic_ofSymplectic, toSymplectic_ofSymplectic]

end AngleConfig.Sp2Sigma

/-- Membership of `A, B, U, X` in `Sp(V, Ω) ≃* Sp₂(End_ℝ(A), σ)` (and anti-symplecticity of `E`). -/
theorem AngleConfig.generators_mem_symplecticGroup :
    C.lagrangianSystem.A ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm ∧
    C.lagrangianSystem.B ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm ∧
    C.lagrangianSystem.U ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm ∧
    C.lagrangianSystem.X ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm ∧
    (∀ v w, C.sympForm (C.lagrangianSystem.E v) (C.lagrangianSystem.E w) = -C.sympForm v w) := by
  have hX : C.lagrangianSystem.X ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm :=
    C.sympForm_X
  have hU : C.lagrangianSystem.U ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm :=
    C.sympForm_U
  have hB : C.lagrangianSystem.B ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm := by
    intro v w
    change C.sympForm (-(C.XEquiv v)) (-(C.XEquiv w)) = C.sympForm v w
    rw [LinearMap.map_neg₂, map_neg, neg_neg, C.sympForm_X]
  have hA : C.lagrangianSystem.A ∈ HGM.SymplecticGeneration.symplecticGroup C.sympForm := by
    intro v w
    rw [HGM.RankOneSystem.A_apply, HGM.RankOneSystem.A_apply, LinearMap.map_neg₂, map_neg,
      neg_neg, hU, hX]
  exact ⟨hA, hB, hU, hX, C.sympForm_E⟩

/-! #### Uniqueness of `λ_Θ` from unipotence of `u_-(1·ℓ - I) u_+(w)` for an arbitrary state `ℓ` -/

/-- Rank-one operator `1 · ℓ` for an arbitrary state `ℓ : A →ₗ[ℝ] ℝ`. -/
def AngleConfig.projPOfState (ℓ : (Fin r → ℝ) →ₗ[ℝ] ℝ) : Module.End ℝ (Fin r → ℝ) where
  toFun x := ℓ x • C.oneA
  map_add' x y := by simp [map_add, add_smul]
  map_smul' c x := by simp [map_smul, smul_smul]

/-- The operator `A_ℓ = u_-(1 · ℓ - I) u_+(w)` associated with an arbitrary state `ℓ`. -/
def AngleConfig.AOfState (ℓ : (Fin r → ℝ) →ₗ[ℝ] ℝ) :
    Module.End ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
  (C.uMinus (C.projPOfState ℓ - LinearMap.id)).comp (C.uPlus C.mulW)

theorem AngleConfig.AOfState_lambdaTheta :
    C.AOfState C.lambdaTheta = C.lagrangianSystem.A.toLinearMap := by
  apply LinearMap.ext; intro v
  exact (C.lagrangianSystem_A_apply v).symm

/-- A nilpotent endomorphism `N = A - I` over `ℝ` has `A.charpoly = (X - 1)^d`. -/
private theorem charpoly_eq_X_sub_one_pow_of_isNilpotent
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : Module.End ℝ V) (hN : IsNilpotent (A - LinearMap.id)) :
    A.charpoly = (Polynomial.X - 1) ^ Module.finrank ℝ V := by
  have hshift : A.charpoly = (A - LinearMap.id).charpoly.comp (Polynomial.X - 1) := by
    let b := Module.finBasis ℝ V
    rw [← LinearMap.charpoly_toMatrix A b, ← LinearMap.charpoly_toMatrix (A - LinearMap.id) b]
    have hM : LinearMap.toMatrix b b (A - LinearMap.id) = LinearMap.toMatrix b b A - 1 := by
      simp [map_sub]
    rw [hM, Matrix.charpoly, Matrix.charpoly]
    have hcomp := RingHom.map_det (Polynomial.compRingHom (Polynomial.X - 1))
      (Matrix.charmatrix (LinearMap.toMatrix b b A - 1))
    change (Matrix.charmatrix (LinearMap.toMatrix b b A)).det =
      (Polynomial.compRingHom (Polynomial.X - 1)) (Matrix.charmatrix (LinearMap.toMatrix b b A - 1)).det
    rw [hcomp]
    congr 1
    apply Matrix.ext; intro i j
    have h1 : (Matrix.charmatrix (LinearMap.toMatrix b b A)) i j =
        (if i = j then Polynomial.X else 0) - Polynomial.C (LinearMap.toMatrix b b A i j) := by
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
    have h2 : ((Polynomial.compRingHom (Polynomial.X - 1)).mapMatrix
        (Matrix.charmatrix (LinearMap.toMatrix b b A - 1))) i j =
        ((if i = j then Polynomial.X else 0) - Polynomial.C (LinearMap.toMatrix b b A i j - (if i = j then 1 else 0))).comp (Polynomial.X - 1) := by
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij; simp [Polynomial.sub_comp, Polynomial.C_comp]
    · simp [hij, Polynomial.C_comp]
  have hnil_char : (A - LinearMap.id).charpoly = Polynomial.X ^ Module.finrank ℝ V := by
    rcases hN with ⟨k, hk⟩
    let p : ℝ[X] := (A - LinearMap.id).charpoly
    have hp_monic : p.Monic := LinearMap.charpoly_monic _
    have hp_deg : p.natDegree = Module.finrank ℝ V := LinearMap.charpoly_natDegree _
    let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
    have hpC_monic : pC.Monic := hp_monic.map _
    have hpC_deg : pC.natDegree = Module.finrank ℝ V := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hp_deg]
    have hroots : ∀ z ∈ pC.roots, z = 0 := by
      intro z hz
      have hzeval : pC.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
      let b := Module.finBasis ℝ V
      let M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
        LinearMap.toMatrix b b (A - LinearMap.id)
      let MC : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ :=
        M.map (algebraMap ℝ ℂ)
      have hMC_char : MC.charpoly = pC := by
        dsimp [pC, p, M, MC]
        rw [← LinearMap.charpoly_toMatrix (A - LinearMap.id) b]
        exact Matrix.charpoly_map M (algebraMap ℝ ℂ)
      have hMC_pow : MC ^ k = 0 := by
        have hM_pow : M ^ k = 0 := by
          have hpow : M ^ k = LinearMap.toMatrix b b ((A - LinearMap.id) ^ k) :=
            LinearMap.toMatrix_pow b (A - LinearMap.id) k
          rw [hpow, hk, map_zero]
        have hmap : (M ^ k).map (algebraMap ℝ ℂ) = MC ^ k := by
          simpa [MC] using (RingHom.mapMatrix (algebraMap ℝ ℂ)).map_pow M k
        rw [← hmap, hM_pow]
        ext i j; simp
      have hdet : (Matrix.scalar (Fin (Module.finrank ℝ V)) z - MC).det = 0 := by
        have h1 := Matrix.eval_charpoly MC z
        rw [hMC_char, hzeval] at h1
        exact h1.symm
      obtain ⟨v, hv0, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hMv : MC.mulVec v = z • v := by
        have hsub : (Matrix.scalar (Fin (Module.finrank ℝ V)) z).mulVec v - MC.mulVec v = 0 := by
          simpa [Matrix.sub_mulVec] using hv_eq
        have hsc : (Matrix.scalar (Fin (Module.finrank ℝ V)) z).mulVec v = z • v := by
          ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        rw [hsc] at hsub
        exact (sub_eq_zero.mp hsub).symm
      have hMpow_v : ∀ m : ℕ, (MC ^ m).mulVec v = z ^ m • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ',
            mul_comm]
      have hmk := hMpow_v k
      rw [hMC_pow, Matrix.zero_mulVec] at hmk
      have hzk : z ^ k = 0 := (smul_eq_zero.mp hmk.symm).resolve_right hv0
      exact eq_zero_of_pow_eq_zero hzk
    have hpC_eq : pC = Polynomial.X ^ Module.finrank ℝ V := by
      have hsplit := IsAlgClosed.splits pC
      have hprod := hsplit.eq_prod_roots_of_monic hpC_monic
      rw [hprod]
      have hcard : pC.roots.card = Module.finrank ℝ V := by
        rw [Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm, hpC_deg]
      have hall : ∀ a ∈ pC.roots, Polynomial.X - Polynomial.C a = Polynomial.X := by
        intro a ha; rw [hroots a ha, map_zero, sub_zero]
      rw [Multiset.map_congr rfl hall, Multiset.map_const', Multiset.prod_replicate, hcard]
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    simpa [pC] using hpC_eq
  rw [hshift, hnil_char, Polynomial.X_pow_comp]

/-- **Proposition 13.1 (Unipotence uniqueness of `λ_Θ`, charpoly version)**:
For ANY state `ℓ : A →ₗ[ℝ] ℝ` (`ℓ 1 = 1`), `A_ℓ = u_-(1 · ℓ - I) u_+(w)` has characteristic
polynomial `(x - 1)^{2r}` if and only if `ℓ = λ_Θ`. -/
theorem AngleConfig.lambdaTheta_unique_of_charpoly (ℓ : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (hℓ : ℓ C.oneA = 1) :
    (C.AOfState ℓ).charpoly = (Polynomial.X - 1) ^ (2 * r) ↔ ℓ = C.lambdaTheta := by
  constructor
  · intro hcharA
    have hcharB : (-C.XEquiv.toLinearMap).charpoly = C.baseTriple.g := by
      let b := C.interleavedBasis
      let b' := b.map C.realizationEquiv
      rw [← C.baseTriple.model_B_charpoly, ← LinearMap.charpoly_toMatrix (-C.XEquiv.toLinearMap) b,
        ← LinearMap.charpoly_toMatrix C.baseTriple.system.B.toLinearMap b']
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hb'j : b' j = C.realizationEquiv (b j) := rfl
      rw [hb'j]
      have hB1 : C.baseTriple.system.B.toLinearMap (C.realizationEquiv (b j)) =
          C.realizationEquiv ((-C.XEquiv.toLinearMap) (b j)) := by
        change C.baseTriple.system.B (C.realizationEquiv (b j)) = _
        rw [← C.realizationEquiv_B (b j)]; rfl
      rw [hB1]
      simp [b']
    have hTf : C.baseTriple.f = (Polynomial.X - 1) ^ (2 * r) := by
      simp [Triple.f, Triple.kappa1]
    let cℓ : Module.Dual ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
      ℓ.comp (LinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))
    let φℓ : Module.Dual ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
      ℓ.comp (LinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))
    have hA_eq : -C.XEquiv.toLinearMap + (φℓ.smulRight C.eVec).comp (-C.XEquiv.toLinearMap) =
        C.AOfState ℓ := by
      apply LinearMap.ext; intro v
      apply Prod.ext
      · ext i
        simp [AOfState, uMinus, uPlus, projPOfState, XEquiv, mulW, φℓ, eVec]; ring
      · ext i
        have hlin : ℓ (-v.1 - fun j => C.w j * v.2 j) = -ℓ (v.1 + fun j => C.w j * v.2 j) := by
          rw [show (-v.1 - fun j => C.w j * v.2 j) = -(v.1 + fun j => C.w j * v.2 j) by
            ext j; simp; ring, map_neg]
        change -((v.1 i + C.w i * v.2 i) - v.2 i) + ℓ (-(-v.1 - fun j => C.w j * v.2 j)) * 1 =
          (ℓ (v.1 + fun j => C.w j * v.2 j) * 1 - (v.1 i + C.w i * v.2 i)) + v.2 i
        rw [map_neg, hlin, neg_neg]
        ring
    let D : HGM.Rigidity.Data C.baseTriple ((Fin r → ℝ) × (Fin r → ℝ)) :=
      { X := C.XEquiv
        E := C.EEquiv
        e := C.eVec
        c := cℓ
        φ := φℓ
        c_e := hℓ
        c_A := by
          apply LinearMap.ext; intro v
          rw [LinearMap.comp_apply, hA_eq]
          change ℓ (ℓ (v.1 + C.mulW v.2) • C.oneA - (v.1 + C.mulW v.2) + v.2) = ℓ v.2
          rw [map_add, map_sub, map_smul, hℓ, smul_eq_mul, mul_one]
          ring
        E_involutive := fun v => C.EEquiv.left_inv v
        reverse := fun v => by ext i <;> simp [XEquiv, EEquiv, mulW] <;> ring
        c_E := fun v => by
          change ℓ (v.1 + v.2) = ℓ v.2 + ℓ v.1
          rw [map_add, add_comm]
        charpoly_A := by rw [hA_eq, hTf]; exact hcharA
        charpoly_B := hcharB }
    have hresp_eq : PowerSeries.mk (fun k => cℓ ((C.XEquiv.toLinearMap ^ k) C.eVec)) =
        C.baseTriple.responseSeries := D.response
    let wℓ : Fin r → ℝ := fun i => ℓ (Pi.single i 1)
    have hℓ_apply : ∀ f : Fin r → ℝ, ℓ f = ∑ i : Fin r, wℓ i * f i := by
      intro f
      have hf : f = ∑ i : Fin r, f i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hf, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hresp_sum : PowerSeries.mk (fun k => cℓ ((C.XEquiv.toLinearMap ^ k) C.eVec)) =
        ∑ i : Fin r, PowerSeries.C (wℓ i) * PowerSeries.mk (fun k => C.Dk k i) := by
      ext k
      rw [PowerSeries.coeff_mk, map_sum]
      have hpow : (C.XEquiv.toLinearMap ^ k) C.eVec = (C.XEquiv ^ k) C.eVec := by
        clear hresp_eq hcharA hA_eq D
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
      rw [hpow]
      simp only [cℓ, LinearMap.comp_apply, LinearMap.snd_apply, C.XEquiv_pow_apply, eVec, oneA,
        Pi.zero_apply, mul_zero, zero_add, mul_one, hℓ_apply, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk]
    have hdelta_eq : C.baseTriple.delta = C.deltaPoly := by
      rw [HGM.Triple.delta, HGM.Triple.g, C.baseTriple_q, HGM.Triple.kappa2, C.baseTriple_d,
        C.baseTriple_q, C.qPoly_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact C.qPoly_comp_neg_X
    have hnum_eq : C.baseTriple.responseNumerator = (1 + Polynomial.X) ^ (2 * r - 1) := by
      rw [HGM.Triple.responseNumerator, C.baseTriple_p, Polynomial.one_comp, mul_one,
        HGM.Triple.kappa1, C.baseTriple_d, C.baseTriple_p, Polynomial.natDegree_one, Nat.sub_zero,
        add_comm]
    have hmul_ps : (C.deltaPoly : PowerSeries ℝ) *
        (∑ i : Fin r, PowerSeries.C (wℓ i) * PowerSeries.mk (fun k => C.Dk k i)) =
        (((1 + Polynomial.X : ℝ[X]) ^ (2 * r - 1) : ℝ[X]) : PowerSeries ℝ) := by
      rw [← hresp_sum, hresp_eq, ← hdelta_eq, C.baseTriple.delta_mul_responseSeries, hnum_eq]
    have hterm : ∀ i : Fin r,
        (C.deltaPoly : PowerSeries ℝ) * (PowerSeries.C (wℓ i) * PowerSeries.mk (fun k => C.Dk k i)) =
        ((Polynomial.C (wℓ i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ) *
          ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
      intro i
      have hsplit : C.deltaPoly = (∏ j ∈ Finset.univ.erase i, C.deltaFactor j) * C.deltaFactor i := by
        rw [AngleConfig.deltaPoly, mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [hsplit]; push_cast
      calc ((∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ) *
            (C.deltaFactor i : PowerSeries ℝ) *
            (PowerSeries.C (wℓ i) * PowerSeries.mk (fun k => C.Dk k i))
          = (PowerSeries.C (wℓ i) * ((∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ)) *
            ((C.deltaFactor i : PowerSeries ℝ) * PowerSeries.mk (fun k => C.Dk k i)) := by ring
        _ = _ := by rw [C.deltaFactor_mul_Dk_series i]; simp
    rw [Finset.mul_sum] at hmul_ps
    simp_rw [hterm, ← Finset.sum_mul] at hmul_ps
    have hsum_coe : (∑ i : Fin r,
        ((Polynomial.C (wℓ i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ)) =
        ((∑ i : Fin r, Polynomial.C (wℓ i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ) :=
      (map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) _ _).symm
    rw [hsum_coe] at hmul_ps
    have hpoly_mul : (∑ i : Fin r, Polynomial.C (wℓ i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j) *
        (1 + Polynomial.X) = (1 + Polynomial.X) ^ (2 * r - 1) := by
      ext k
      have hk := congrArg (PowerSeries.coeff k) hmul_ps
      simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using hk
    have hr := C.hr
    have hpoly_eq : (∑ i : Fin r, Polynomial.C (wℓ i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j) =
        (1 + Polynomial.X) ^ (2 * (r - 1)) := by
      have hexp : (1 + Polynomial.X : ℝ[X]) ^ (2 * r - 1) =
          (1 + Polynomial.X) ^ (2 * (r - 1)) * (1 + Polynomial.X) := by
        rw [← pow_succ, show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
      rw [hexp] at hpoly_mul
      have hne : (1 + Polynomial.X : ℝ[X]) ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      exact mul_right_cancel₀ hne hpoly_mul
    have hdiff : ∑ i : Fin r, Polynomial.C (wℓ i - C.weight i) *
        ∏ j ∈ Finset.univ.erase i, C.deltaFactor j = 0 := by
      have h1 : ∑ i : Fin r, Polynomial.C (wℓ i - C.weight i) *
          ∏ j ∈ Finset.univ.erase i, C.deltaFactor j =
          (∑ i : Fin r, Polynomial.C (wℓ i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j) -
          (∑ i : Fin r, Polynomial.C (C.weight i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
      rw [h1, hpoly_eq, C.lagrange_delta_identity, sub_self]
    have hw_eq : ∀ k : Fin r, wℓ k = C.weight k := by
      intro k
      let ζ : ℂ := Complex.exp (Complex.I * (C.θ k : ℂ))
      have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
      have hζ_delta : ∀ j : Fin r,
          ((C.deltaFactor j).map (algebraMap ℝ ℂ)).eval ζ =
            ζ * ((C.w k - C.w j : ℝ) : ℂ) := by
        intro j
        rw [C.deltaFactor_eq j]
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
          Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C]
        have hsum : ζ + ζ⁻¹ = (2 * Real.cos (C.θ k) : ℂ) := by
          dsimp [ζ]
          rw [← Complex.exp_neg, mul_comm Complex.I (C.θ k : ℂ), Complex.exp_mul_I,
            show -((C.θ k : ℂ) * Complex.I) = ((-(C.θ k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I]
          push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
        have h1 : (1 + ζ) ^ 2 = ζ * (C.w k : ℂ) := by
          have h2 : (1 + ζ) ^ 2 = ζ * (2 + (ζ + ζ⁻¹)) := by field_simp [hζ_ne]; ring
          rw [h2, hsum]; unfold AngleConfig.w; push_cast; ring
        have halg : (algebraMap ℝ ℂ) (C.w j) = (C.w j : ℂ) := rfl
        rw [h1, halg]; push_cast; ring
      have hev := congrArg (fun P : ℝ[X] => (P.map (algebraMap ℝ ℂ)).eval ζ) hdiff
      simp only [Polynomial.map_zero, Polynomial.eval_zero, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_prod, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod] at hev
      rw [Finset.sum_eq_single k] at hev
      · have hprod_ne : (∏ j ∈ Finset.univ.erase k, ((C.deltaFactor j).map (algebraMap ℝ ℂ)).eval ζ) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
          rw [hζ_delta j]
          apply mul_ne_zero hζ_ne
          exact_mod_cast sub_ne_zero.mpr fun h =>
            (Finset.mem_erase.mp hj).1 (C.w_injective h.symm)
        have hsub0 : ((algebraMap ℝ ℂ) (wℓ k - C.weight k)) = 0 :=
          (mul_eq_zero.mp hev).resolve_right hprod_ne
        exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsub0)
      · intro i _ hik
        have hk_er : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        have hzero : ∏ j ∈ Finset.univ.erase i, ((C.deltaFactor j).map (algebraMap ℝ ℂ)).eval ζ = 0 :=
          Finset.prod_eq_zero hk_er (by rw [hζ_delta k, sub_self, Complex.ofReal_zero, mul_zero])
        rw [hzero, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    apply LinearMap.ext; intro f
    rw [hℓ_apply, C.lambdaTheta_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hw_eq i]
  · rintro rfl
    rw [C.AOfState_lambdaTheta]
    have hnil : IsNilpotent (C.lagrangianSystem.A.toLinearMap - LinearMap.id) :=
      ⟨2 * r, C.AminusI_regular_unipotent.1⟩
    have hdim : Module.finrank ℝ ((Fin r → ℝ) × (Fin r → ℝ)) = 2 * r := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
    simpa [hdim] using charpoly_eq_X_sub_one_pow_of_isNilpotent C.lagrangianSystem.A.toLinearMap hnil

/-- **Proposition 13.1 (Unipotence uniqueness of `λ_Θ`, nilpotency version)**:
For ANY state `ℓ : A →ₗ[ℝ] ℝ` (`ℓ 1 = 1`), `A_ℓ = u_-(1 · ℓ - I) u_+(w)` is unipotent
(`IsNilpotent (A_ℓ - I)`) if and only if `ℓ = λ_Θ`. -/
theorem AngleConfig.lambdaTheta_unique_of_unipotent (ℓ : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (hℓ : ℓ C.oneA = 1) :
    IsNilpotent (C.AOfState ℓ - LinearMap.id) ↔ ℓ = C.lambdaTheta := by
  constructor
  · intro hnil
    have hdim : Module.finrank ℝ ((Fin r → ℝ) × (Fin r → ℝ)) = 2 * r := by
      rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
    have hchar := charpoly_eq_X_sub_one_pow_of_isNilpotent (C.AOfState ℓ) hnil
    rw [hdim] at hchar
    exact (C.lambdaTheta_unique_of_charpoly ℓ hℓ).mp hchar
  · rintro rfl
    rw [C.AOfState_lambdaTheta]
    exact ⟨2 * r, C.AminusI_regular_unipotent.1⟩

end Prop13_1_Realization

/-! ### Part 2: Proposition 13.3 (`prop:flag-chamber`) -/

section Prop13_3_Flags

variable {r : ℕ}

/-- Spectral flag `F_s = {f ∈ A | ∀ k > s, f k = 0}` (`0 ≤ s < r`, matching 1-indexed `1 ≤ s ≤ r`). -/
def AngleConfig.spectralFlag (_C : AngleConfig r) (s : Fin r) : Submodule ℝ (Fin r → ℝ) where
  carrier := {f | ∀ k : Fin r, s < k → f k = 0}
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  zero_mem' _ _ := rfl
  smul_mem' c _ hf k hk := by simp [hf k hk]

/-- Opposite `Ω`-isotropic spectral flags `F_s^u = F_s ⊕ 0` and `F_s^e = 0 ⊕ F_s` in `A × A`. -/
def AngleConfig.spectralFlagU (C : AngleConfig r) (s : Fin r) :
    Submodule ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
  (C.spectralFlag s).map (LinearMap.inl ℝ (Fin r → ℝ) (Fin r → ℝ))

def AngleConfig.spectralFlagE (C : AngleConfig r) (s : Fin r) :
    Submodule ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
  (C.spectralFlag s).map (LinearMap.inr ℝ (Fin r → ℝ) (Fin r → ℝ))

theorem AngleConfig.partialUnit_mem_spectralFlag (C : AngleConfig r) (s : Fin r) :
    C.partialUnit s ∈ C.spectralFlag s := by
  intro k hk
  unfold AngleConfig.partialUnit
  apply Finset.prod_eq_zero (i := k)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
  · rw [div_self (C.w_pos k).ne', sub_self]

theorem AngleConfig.flagE_mem_spectralFlag (C : AngleConfig r) (s : Fin r) :
    C.flagE s ∈ C.spectralFlag s := by
  intro k hk
  unfold AngleConfig.flagE
  split_ifs with h0
  · exact C.partialUnit_mem_spectralFlag s k hk
  · have h1 := C.partialUnit_mem_spectralFlag s k hk
    have h2 := C.partialUnit_mem_spectralFlag ⟨s.val - 1, by omega⟩ k
      (by change s.val - 1 < k.val; have : s.val < k.val := hk; omega)
    simp [h1, h2]

/-- Positive orientation at `θ_s`: `1_s(θ_s) = e_s(θ_s) = ∏_{j > s} (1 - w_j / w_s) > 0`. -/
theorem AngleConfig.partialUnit_self_pos (C : AngleConfig r) (s : Fin r) :
    C.partialUnit s s =
      ∏ j ∈ Finset.univ.filter (fun j : Fin r => s.val < j.val), (1 - C.w j / C.w s) ∧
    0 < C.partialUnit s s := by
  refine ⟨rfl, Finset.prod_pos fun j hj => ?_⟩
  have hlt : s < j := (Finset.mem_filter.mp hj).2
  have hw : C.w j < C.w s := C.w_strictAnti hlt
  have hdiv : C.w j / C.w s < 1 := (div_lt_one (C.w_pos s)).mpr hw
  linarith

theorem AngleConfig.flagE_self_pos (C : AngleConfig r) (s : Fin r) :
    C.flagE s s = C.partialUnit s s ∧ 0 < C.flagE s s := by
  have heq : C.flagE s s = C.partialUnit s s := by
    unfold AngleConfig.flagE
    split_ifs with h0
    · rfl
    · have hzero : C.partialUnit ⟨s.val - 1, by omega⟩ s = 0 :=
        C.partialUnit_mem_spectralFlag ⟨s.val - 1, by omega⟩ s (by change s.val - 1 < s.val; omega)
      simp [hzero]
  exact ⟨heq, heq ▸ (C.partialUnit_self_pos s).2⟩

theorem AngleConfig.mem_spectralFlag_iff_flagE_repr (C : AngleConfig r) (s : Fin r) (f : Fin r → ℝ) :
    f ∈ C.spectralFlag s ↔ ∀ i : Fin r, s < i → C.flagEBasis.repr f i = 0 := by
  constructor
  · intro hf i hi
    have hrepr : C.flagEBasis.repr f i = C.tailState i f := rfl
    rw [hrepr]
    unfold AngleConfig.tailState AngleConfig.subState
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hik : i ≤ k := (Finset.mem_filter.mp hk).2
    rw [hf k (lt_of_lt_of_le hi hik), mul_zero]
  · intro hvan k hk
    have hexp := (C.flagEBasis.sum_repr f).symm
    conv_lhs => rw [hexp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C.flagEBasis_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : s < i
    · rw [hvan i hi, zero_mul]
    · have hik : i < k := lt_of_le_of_lt (not_lt.mp hi) hk
      rw [C.flagE_mem_spectralFlag i k hik, mul_zero]

theorem AngleConfig.mem_spectralFlag_iff_partialUnit_repr (C : AngleConfig r) (s : Fin r) (f : Fin r → ℝ) :
    f ∈ C.spectralFlag s ↔ ∀ i : Fin r, s < i → C.partialUnitBasis.repr f i = 0 := by
  have hmul : ∀ g : Fin r → ℝ, g ∈ C.spectralFlag s ↔ (fun k => (C.w k)⁻¹ * g k) ∈ C.spectralFlag s := by
    intro g
    constructor
    · intro hg k hk; change (C.w k)⁻¹ * g k = 0; rw [hg k hk, mul_zero]
    · intro hg k hk
      have h1 : (C.w k)⁻¹ * g k = 0 := hg k hk
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (C.w_pos k).ne')
  rw [hmul f, C.mem_spectralFlag_iff_flagE_repr s]
  have hcoord : ∀ i : Fin r,
      C.partialUnitBasis.repr f i = C.w i * C.flagEBasis.repr (fun k => (C.w k)⁻¹ * f k) i := by
    intro i
    have hexp := (C.partialUnitBasis.sum_repr f).symm
    have hmul_eq : (fun k => (C.w k)⁻¹ * f k) =
        ∑ t : Fin r, (C.partialUnitBasis.repr f t * (C.w t)⁻¹) • C.flagE t := by
      ext k
      conv_lhs => rw [hexp]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C.partialUnitBasis_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hwe := congrFun (C.w_mul_flagE t) k
      dsimp [AngleConfig.mulW] at hwe
      have hwk : C.w k ≠ 0 := (C.w_pos k).ne'
      have hwt : C.w t ≠ 0 := (C.w_pos t).ne'
      have hfe : (C.w k)⁻¹ * C.partialUnit t k = (C.w t)⁻¹ * C.flagE t k := by
        field_simp [hwk, hwt]
        linarith
      calc (C.w k)⁻¹ * (C.partialUnitBasis.repr f t * C.partialUnit t k)
          = C.partialUnitBasis.repr f t * ((C.w k)⁻¹ * C.partialUnit t k) := by ring
        _ = C.partialUnitBasis.repr f t * ((C.w t)⁻¹ * C.flagE t k) := by rw [hfe]
        _ = C.partialUnitBasis.repr f t * (C.w t)⁻¹ * C.flagE t k := by ring
    rw [hmul_eq, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, ← C.flagEBasis_apply i, Module.Basis.repr_self, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      have hwi : C.w i ≠ 0 := (C.w_pos i).ne'
      field_simp [hwi]
    · intro t _ hti
      rw [map_smul, ← C.flagEBasis_apply t, Module.Basis.repr_self, Finsupp.coe_smul,
        Pi.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hti), smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  constructor
  · intro h i hi; rw [hcoord i, h i hi, mul_zero]
  · intro h i hi; exact (mul_eq_zero.mp ((hcoord i).symm.trans (h i hi))).resolve_left (C.w_pos i).ne'

/-- **Proposition 13.3 (`F_s^u ∩ J_{2r - 2s - 1} = ℝ · u_s`)** for EVERY `s : Fin r`
(0-indexed `s`, matching 1-indexed `s' = s + 1`, `2r - 2s' + 1 = 2r - 2s - 1`). -/
theorem AngleConfig.spectralFlagU_inter_ker_AminusI_pow (C : AngleConfig r) (s : Fin r) :
    C.spectralFlagU s ⊓ LinearMap.ker (C.AminusI ^ (2 * r - 2 * s.val - 1)) =
      Submodule.span ℝ {(C.partialUnit s, (0 : Fin r → ℝ))} := by
  let idx : Fin (2 * r) := ⟨2 * s.val + 1, by omega⟩
  ext v
  simp only [Submodule.mem_inf, AngleConfig.spectralFlagU, Submodule.mem_map, LinearMap.inl_apply,
    C.mem_ker_AminusI_pow_iff]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hker⟩
    have hv_eq : (f, (0 : Fin r → ℝ)) =
        C.interleavedBasis.repr (f, 0) idx • C.interleavedBasis idx := by
      conv_lhs => rw [← C.interleavedBasis.sum_repr (f, 0)]
      rw [Finset.sum_eq_single idx]
      · intro j _ hj
        by_cases hjlt : j.val < 2 * r - (2 * r - 2 * s.val - 1)
        · rw [hker j hjlt, zero_smul]
        · by_cases hev : Even j.val
          · let t : Fin r := ⟨j.val / 2, by have := j.isLt; omega⟩
            have hjeq : j = ⟨2 * t.val, by omega⟩ := by
              ext; dsimp [t]; obtain ⟨m, hm⟩ := hev; omega
            rw [hjeq, C.interleavedBasis_repr_even, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul]
          · have hodd : Odd j.val := Nat.not_even_iff_odd.mp hev
            let t : Fin r := ⟨j.val / 2, by have := j.isLt; omega⟩
            have hjeq : j = ⟨2 * t.val + 1, by omega⟩ := by
              ext; dsimp [t]; obtain ⟨m, hm⟩ := hodd; omega
            have hst : s < t := by
              have hne : j.val ≠ 2 * s.val + 1 := fun h => hj (Fin.ext h)
              change s.val < j.val / 2; obtain ⟨m, hm⟩ := hodd; omega
            rw [hjeq, C.interleavedBasis_repr_odd, (C.mem_spectralFlag_iff_partialUnit_repr s f).mp hf t hst,
              zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hv_eq, C.interleavedBasis_odd s]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
    refine ⟨⟨a • C.partialUnit s, (C.spectralFlag s).smul_mem a (C.partialUnit_mem_spectralFlag s),
      by simp⟩, ?_⟩
    have hvec : a • (C.partialUnit s, (0 : Fin r → ℝ)) = a • C.interleavedBasis idx := by
      rw [C.interleavedBasis_odd s]
    rw [hvec]
    intro j hj
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      if_neg (by intro he; have := congrArg Fin.val he; dsimp [idx] at this; omega), smul_zero]

/-- **Proposition 13.3 (`F_s^e ∩ J_{2r - 2s} = ℝ · e_s`)** for EVERY `s : Fin r`
(0-indexed `s`, matching 1-indexed `s' = s + 1`, `2r - 2s' + 2 = 2r - 2s`). -/
theorem AngleConfig.spectralFlagE_inter_ker_AminusI_pow (C : AngleConfig r) (s : Fin r) :
    C.spectralFlagE s ⊓ LinearMap.ker (C.AminusI ^ (2 * r - 2 * s.val)) =
      Submodule.span ℝ {((0 : Fin r → ℝ), C.flagE s)} := by
  let idx : Fin (2 * r) := ⟨2 * s.val, by omega⟩
  ext v
  simp only [Submodule.mem_inf, AngleConfig.spectralFlagE, Submodule.mem_map, LinearMap.inr_apply,
    C.mem_ker_AminusI_pow_iff]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hker⟩
    have hv_eq : ((0 : Fin r → ℝ), f) =
        C.interleavedBasis.repr (0, f) idx • C.interleavedBasis idx := by
      conv_lhs => rw [← C.interleavedBasis.sum_repr (0, f)]
      rw [Finset.sum_eq_single idx]
      · intro j _ hj
        by_cases hjlt : j.val < 2 * r - (2 * r - 2 * s.val)
        · rw [hker j hjlt, zero_smul]
        · by_cases hev : Even j.val
          · let t : Fin r := ⟨j.val / 2, by have := j.isLt; omega⟩
            have hjeq : j = ⟨2 * t.val, by omega⟩ := by
              ext; dsimp [t]; obtain ⟨m, hm⟩ := hev; omega
            have hst : s < t := by
              have hne : j.val ≠ 2 * s.val := fun h => hj (Fin.ext h)
              change s.val < j.val / 2; obtain ⟨m, hm⟩ := hev; omega
            rw [hjeq, C.interleavedBasis_repr_even, (C.mem_spectralFlag_iff_flagE_repr s f).mp hf t hst,
              zero_smul]
          · have hodd : Odd j.val := Nat.not_even_iff_odd.mp hev
            let t : Fin r := ⟨j.val / 2, by have := j.isLt; omega⟩
            have hjeq : j = ⟨2 * t.val + 1, by omega⟩ := by
              ext; dsimp [t]; obtain ⟨m, hm⟩ := hodd; omega
            rw [hjeq, C.interleavedBasis_repr_odd, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hv_eq, C.interleavedBasis_even s]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
    refine ⟨⟨a • C.flagE s, (C.spectralFlag s).smul_mem a (C.flagE_mem_spectralFlag s),
      by simp⟩, ?_⟩
    have hvec : a • ((0 : Fin r → ℝ), C.flagE s) = a • C.interleavedBasis idx := by
      rw [C.interleavedBasis_even s]
    rw [hvec]
    intro j hj
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      if_neg (by intro he; have := congrArg Fin.val he; dsimp [idx] at this; omega), smul_zero]

/-! #### Exact first subdiagonal & leading coefficient `(A - I)^{2r - 1} e_1 = (∏ w_i) u_r` -/

/-- Exact first-subdiagonal entry of `A - I` in the interleaved basis `e_1, u_1, …, e_r, u_r`:
`w_0, 1, w_1, 1, …, w_{r-1}`. -/
def AngleConfig.interleavedSubdiag (C : AngleConfig r) (k : ℕ) : ℝ :=
  if Even k then
    if hk : k / 2 < r then C.w ⟨k / 2, hk⟩ else 0
  else 1

theorem AngleConfig.AminusI_interleaved_subdiag (C : AngleConfig r) (i j : Fin (2 * r))
    (hij : j.val = i.val + 1) :
    C.interleavedBasis.repr (C.AminusI (C.interleavedBasis i)) j =
      C.interleavedSubdiag i.val := by
  by_cases hi : Even i.val
  · obtain ⟨m, hm⟩ := hi
    let s : Fin r := ⟨i.val / 2, by have := i.isLt; omega⟩
    have hs_val : s.val = m := by dsimp [s]; omega
    have hi_eq : i = ⟨2 * s.val, by omega⟩ := by ext; dsimp; omega
    have hj_eq : j = ⟨2 * s.val + 1, by omega⟩ := by ext; dsimp; omega
    rw [hi_eq, C.AminusI_interleaved_even s]
    simp only [map_add, map_smul, map_sum, Finsupp.coe_add, Finsupp.coe_smul,
      Finsupp.coe_finset_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [if_pos hj_eq.symm]
    have hsum0 : ∑ k : Fin r, (if (⟨2 * k.val, by omega⟩ : Fin (2 * r)) = j then
        if s < k then C.w s else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro h
        have h1 : 2 * k.val = j.val := congrArg Fin.val h
        have h2 : j.val = 2 * s.val + 1 := congrArg Fin.val hj_eq
        omega
      simp [hne]
    rw [hsum0, add_zero]
    have hs_lt : 2 * s.val / 2 < r := by omega
    have hev2s : Even (2 * s.val) := ⟨s.val, by ring⟩
    simp only [AngleConfig.interleavedSubdiag, if_pos hev2s, dif_pos hs_lt]
    congr 1; ext; dsimp; omega
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hi
    obtain ⟨m, hm⟩ := hodd
    let s : Fin r := ⟨i.val / 2, by have := i.isLt; omega⟩
    have hs_val : s.val = m := by dsimp [s]; omega
    have hi_eq : i = ⟨2 * s.val + 1, by omega⟩ := by ext; dsimp; omega
    let s' : Fin r := ⟨s.val + 1, by have := j.isLt; omega⟩
    have hj_eq : j = ⟨2 * s'.val, by omega⟩ := by ext; dsimp [s']; omega
    rw [hi_eq, C.AminusI_interleaved_odd s]
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single s']
    · have hss' : s < s' := by change s.val < s.val + 1; omega
      have hnev2s : ¬ Even (2 * s.val + 1) := Nat.not_even_iff_odd.mpr ⟨s.val, by ring⟩
      simp only [if_pos hj_eq.symm, if_pos hss', AngleConfig.interleavedSubdiag, if_neg hnev2s]
    · intro k _ hks
      have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * r)) ≠ j := by
        intro h; apply hks; ext
        have h1 : 2 * k.val = j.val := congrArg Fin.val h
        have h2 : j.val = 2 * s'.val := congrArg Fin.val hj_eq
        omega
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem AminusI_pow_subdiag_exact (C : AngleConfig r) (k : ℕ) (i j : Fin (2 * r)) :
    (j.val < i.val + k → C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) j = 0) ∧
    (j.val = i.val + k →
      C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) j =
        ∏ t ∈ Finset.range k, C.interleavedSubdiag (i.val + t)) := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Module.Basis.repr_self, Finsupp.single_apply,
      add_zero, Finset.range_zero, Finset.prod_empty]
    exact ⟨fun hj => if_neg (by intro h; subst h; omega),
      fun hj => if_pos (by ext; exact hj.symm)⟩
  | succ k ih =>
    have hsum : C.interleavedBasis.repr ((C.AminusI ^ (k + 1)) (C.interleavedBasis i)) j =
        ∑ p : Fin (2 * r),
          C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p *
            C.interleavedBasis.repr (C.AminusI (C.interleavedBasis p)) j := by
      have hexp : (C.AminusI ^ k) (C.interleavedBasis i) =
          ∑ p : Fin (2 * r),
            C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p •
              C.interleavedBasis p := (C.interleavedBasis.sum_repr _).symm
      rw [pow_succ', Module.End.mul_apply]
      conv_lhs => rw [hexp, map_sum]
      simp only [map_smul, map_sum, Finsupp.coe_finset_sum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have htri : ∀ p q : Fin (2 * r), q.val ≤ p.val →
        C.interleavedBasis.repr (C.AminusI (C.interleavedBasis p)) q = 0 := by
      intro p q hqp
      by_cases hp : Even p.val
      · obtain ⟨m, hm⟩ := hp
        let s : Fin r := ⟨p.val / 2, by have := p.isLt; omega⟩
        have hs_val : s.val = m := by dsimp [s]; omega
        have hp_eq : p = ⟨2 * s.val, by omega⟩ := by ext; dsimp; omega
        rw [hp_eq, C.AminusI_interleaved_even s]
        simp only [map_add, map_smul, map_sum, Finsupp.coe_add, Finsupp.coe_smul,
          Finsupp.coe_finset_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
          Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        have hne1 : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * r)) ≠ q := by
          intro h; have h1 : 2 * s.val + 1 = q.val := congrArg Fin.val h; omega
        rw [if_neg hne1, zero_add]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hst : s < t
        · have hne2 : (⟨2 * t.val, by omega⟩ : Fin (2 * r)) ≠ q := by
            intro h
            have h1 : 2 * t.val = q.val := congrArg Fin.val h
            have h2 : s.val < t.val := hst
            omega
          simp [hne2]
        · simp [hst]
      · have hodd : Odd p.val := Nat.not_even_iff_odd.mp hp
        obtain ⟨m, hm⟩ := hodd
        let s : Fin r := ⟨p.val / 2, by have := p.isLt; omega⟩
        have hs_val : s.val = m := by dsimp [s]; omega
        have hp_eq : p = ⟨2 * s.val + 1, by omega⟩ := by ext; dsimp; omega
        rw [hp_eq, C.AminusI_interleaved_odd s]
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hst : s < t
        · have hne2 : (⟨2 * t.val, by omega⟩ : Fin (2 * r)) ≠ q := by
            intro h
            have h1 : 2 * t.val = q.val := congrArg Fin.val h
            have h2 : s.val < t.val := hst
            omega
          simp [hne2]
        · simp [hst]
    rw [hsum]
    constructor
    · intro hj
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p.val < i.val + k
      · rw [(ih p).1 hp, zero_mul]
      · rw [htri p j (by omega), mul_zero]
    · intro hj
      let p0 : Fin (2 * r) := ⟨i.val + k, by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single p0]
      · rw [(ih p0).2 rfl, C.AminusI_interleaved_subdiag p0 j (by dsimp [p0]; omega),
          Finset.prod_range_succ]
      · intro p _ hp0
        by_cases hplt : p.val < i.val + k
        · rw [(ih p).1 hplt, zero_mul]
        · have hne : p.val ≠ i.val + k := fun h => hp0 (Fin.ext h)
          rw [htri p j (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Proposition 13.3 (Leading coefficient of `(A - I)^{2r - 1} e_1`)**:
`(A - I)^{2r - 1} (0, e_1) = (w_1 ⋯ w_r) · (1_r, 0)`. -/
theorem AngleConfig.AminusI_pow_top_apply_e0 (C : AngleConfig r) :
    (C.AminusI ^ (2 * r - 1)) (0, C.flagE ⟨0, C.hr⟩) =
      (∏ i : Fin r, C.w i) • (C.partialUnit ⟨r - 1, by have := C.hr; omega⟩, (0 : Fin r → ℝ)) := by
  let idx0 : Fin (2 * r) := ⟨0, by have := C.hr; omega⟩
  let idxLast : Fin (2 * r) := ⟨2 * r - 1, by have := C.hr; omega⟩
  have he0 : ((0 : Fin r → ℝ), C.flagE ⟨0, C.hr⟩) = C.interleavedBasis idx0 := by
    rw [← C.interleavedBasis_even ⟨0, C.hr⟩]; rfl
  have hur : (C.partialUnit ⟨r - 1, by have := C.hr; omega⟩, (0 : Fin r → ℝ)) =
      C.interleavedBasis idxLast := by
    rw [← C.interleavedBasis_odd ⟨r - 1, by have := C.hr; omega⟩]
    congr 1; ext; dsimp [idxLast]; have := C.hr; omega
  rw [he0, hur]
  apply C.interleavedBasis.ext_elem
  intro j
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j = idxLast
  · subst hj
    rw [if_pos rfl, (AminusI_pow_subdiag_exact C (2 * r - 1) idx0 idxLast).2 (by dsimp [idx0, idxLast]; omega)]
    have hprod : ∏ t ∈ Finset.range (2 * r - 1), C.interleavedSubdiag (0 + t) =
        ∏ i : Fin r, C.w i := by
      simp only [zero_add]
      let E := (Finset.range (2 * r - 1)).filter Even
      let O := (Finset.range (2 * r - 1)).filter (fun t => ¬ Even t)
      have hdisj : Disjoint E O := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : E ∪ O = Finset.range (2 * r - 1) := by
        ext t; simp only [E, O, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases em (Even t) with he | ho; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨h, ho⟩
      rw [← hunion, Finset.prod_union hdisj]
      have hO : ∏ t ∈ O, C.interleavedSubdiag t = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        have hne := (Finset.mem_filter.mp ht).2
        simp [AngleConfig.interleavedSubdiag, hne]
      rw [hO, mul_one]
      symm
      refine Finset.prod_bij (fun (i : Fin r) _ => 2 * i.val)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; have := i.isLt; omega), ⟨i.val, by ring⟩⟩)
        (fun i₁ _ i₂ _ h => by ext; dsimp at h; omega)
        (fun t ht => ?_) (fun i _ => ?_)
      · rcases Finset.mem_filter.mp ht with ⟨htr, hev⟩
        have htlt := Finset.mem_range.mp htr
        obtain ⟨m, hm⟩ := hev
        refine ⟨⟨m, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · have hev : Even (2 * i.val) := ⟨i.val, by ring⟩
        have hlt : 2 * i.val / 2 < r := by have := i.isLt; omega
        simp only [AngleConfig.interleavedSubdiag, if_pos hev, dif_pos hlt]
        congr 1; ext; dsimp; omega
    exact hprod
  · rw [if_neg (Ne.symm hj)]
    exact (AminusI_pow_subdiag_exact C (2 * r - 1) idx0 j).1 (by
      have := j.isLt
      have hne : j.val ≠ 2 * r - 1 := fun h => hj (Fin.ext h)
      dsimp [idx0]; omega)

/-- The simplicial flag chamber `C_0 = M_0^u × M_0^e ⊆ A × A`. -/
def AngleConfig.flagChamber (C : AngleConfig r) : Set ((Fin r → ℝ) × (Fin r → ℝ)) :=
  {v | v.1 ∈ C.M0u ∧ v.2 ∈ C.M0e}

/-- **Proposition 13.3 (Extreme rays of the simplicial flag chamber `C_0 = M_0^u × M_0^e`)**:
A nonzero vector `v ∈ C_0` spans an extreme ray of `C_0` if and only if it is a positive multiple
of one of the `2r` basis vectors `e_s = (0, flagE s)` or `u_s = (partialUnit s, 0)`. -/
def AngleConfig.IsExtremeRayOfFlagChamber (C : AngleConfig r) (v : (Fin r → ℝ) × (Fin r → ℝ)) : Prop :=
  v ∈ C.flagChamber ∧ v ≠ 0 ∧
    ∀ x y : (Fin r → ℝ) × (Fin r → ℝ), x ∈ C.flagChamber → y ∈ C.flagChamber →
      x + y = v → ∃ a : ℝ, 0 ≤ a ∧ x = a • v

theorem AngleConfig.mem_flagChamber_iff_interleaved_nonneg (C : AngleConfig r)
    (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    v ∈ C.flagChamber ↔ ∀ j : Fin (2 * r), 0 ≤ C.interleavedBasis.repr v j := by
  rcases v with ⟨x, y⟩
  change (x ∈ C.M0u ∧ y ∈ C.M0e) ↔ _
  rw [C.mem_M0e_iff]
  have hx_iff : x ∈ C.M0u ↔ ∀ s : Fin r, 0 ≤ C.partialUnitBasis.repr x s := by
    constructor
    · intro hx s
      have hle : C.M0u ≤ HGM.FiniteCertificates.nonnegative (C.partialUnitBasis.coord s) := by
        rw [AngleConfig.M0u, Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        change 0 ≤ C.partialUnitBasis.repr (C.partialUnit t) s
        rw [← C.partialUnitBasis_apply t, Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs <;> norm_num
      exact hle hx
    · intro hnn
      rw [← C.partialUnitBasis.sum_repr x]
      refine Submodule.sum_mem C.M0u fun s _ => ?_
      rw [C.partialUnitBasis_apply s]
      exact C.M0u.smul_mem (hnn s) (Submodule.subset_span ⟨s, rfl⟩)
  rw [hx_iff]
  constructor
  · rintro ⟨hx, hy⟩ j
    by_cases hev : Even j.val
    · let s : Fin r := ⟨j.val / 2, by have := j.isLt; omega⟩
      have hjeq : j = ⟨2 * s.val, by omega⟩ := by ext; dsimp [s]; obtain ⟨t, ht⟩ := hev; omega
      rw [hjeq, C.interleavedBasis_repr_even]
      exact hy s
    · have hodd : Odd j.val := Nat.not_even_iff_odd.mp hev
      let s : Fin r := ⟨j.val / 2, by have := j.isLt; omega⟩
      have hjeq : j = ⟨2 * s.val + 1, by omega⟩ := by ext; dsimp [s]; obtain ⟨t, ht⟩ := hodd; omega
      rw [hjeq, C.interleavedBasis_repr_odd]
      exact hx s
  · intro hj
    refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [← C.interleavedBasis_repr_odd x y s]; exact hj ⟨2 * s.val + 1, by omega⟩
    · change 0 ≤ C.flagEBasis.repr y s
      rw [← C.interleavedBasis_repr_even x y s]; exact hj ⟨2 * s.val, by omega⟩

theorem AngleConfig.flagChamber_extreme_rays (C : AngleConfig r)
    (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.IsExtremeRayOfFlagChamber v ↔
      ∃ j : Fin (2 * r), ∃ c : ℝ, 0 < c ∧ v = c • C.interleavedBasis j := by
  constructor
  · rintro ⟨hv_mem, hv_ne, hext⟩
    have hv_nn := (C.mem_flagChamber_iff_interleaved_nonneg v).mp hv_mem
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (2 * r), C.interleavedBasis.repr v j₀ ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hv_ne
      rw [← C.interleavedBasis.sum_repr v]
      exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    have hj₀_pos : 0 < C.interleavedBasis.repr v j₀ := lt_of_le_of_ne (hv_nn j₀) (Ne.symm hj₀)
    let x := C.interleavedBasis.repr v j₀ • C.interleavedBasis j₀
    let y := v - x
    have hx_mem : x ∈ C.flagChamber := by
      rw [C.mem_flagChamber_iff_interleaved_nonneg]
      intro j
      dsimp [x]
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul]
      split_ifs <;> linarith
    have hy_mem : y ∈ C.flagChamber := by
      rw [C.mem_flagChamber_iff_interleaved_nonneg]
      intro j
      dsimp [y, x]
      rw [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs with h
      · subst h; linarith
      · linarith [hv_nn j]
    obtain ⟨a, ha_nn, hxa⟩ := hext x y hx_mem hy_mem (add_sub_cancel x v)
    have ha_ne : a ≠ 0 := by
      intro ha0; subst ha0
      have := congrArg (fun w => C.interleavedBasis.repr w j₀) hxa
      simp [x] at this; exact hj₀ this
    refine ⟨j₀, C.interleavedBasis.repr v j₀ / a, div_pos hj₀_pos (lt_of_le_of_ne ha_nn (Ne.symm ha_ne)), ?_⟩
    have hv_eq : v = a⁻¹ • x := by rw [hxa, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
    calc v = a⁻¹ • x := hv_eq
      _ = (a⁻¹ * C.interleavedBasis.repr v j₀) • C.interleavedBasis j₀ := by
            dsimp [x]; rw [smul_smul]
      _ = (C.interleavedBasis.repr v j₀ / a) • C.interleavedBasis j₀ := by
            rw [div_eq_mul_inv, mul_comm]
  · rintro ⟨j₀, c, hc_pos, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [C.mem_flagChamber_iff_interleaved_nonneg]
      intro j
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul]
      split_ifs <;> linarith
    · intro h0
      have := congrArg (fun w => C.interleavedBasis.repr w j₀) h0
      simp at this; linarith
    · intro x y hx hy hxy
      have hx_nn := (C.mem_flagChamber_iff_interleaved_nonneg x).mp hx
      have hy_nn := (C.mem_flagChamber_iff_interleaved_nonneg y).mp hy
      refine ⟨C.interleavedBasis.repr x j₀ / c, div_nonneg (hx_nn j₀) hc_pos.le, ?_⟩
      apply C.interleavedBasis.ext_elem
      intro j
      rw [map_smul, map_smul, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases hj : j₀ = j
      · subst hj; simp [div_mul_cancel₀ _ hc_pos.ne']
      · rw [if_neg hj, mul_zero, mul_zero]
        have hsum := congrArg (fun w => C.interleavedBasis.repr w j) hxy
        simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Module.Basis.repr_self, Finsupp.single_apply, if_neg hj, smul_zero] at hsum
        linarith [hx_nn j, hy_nn j]

end Prop13_3_Flags

end HGM.Dwork
