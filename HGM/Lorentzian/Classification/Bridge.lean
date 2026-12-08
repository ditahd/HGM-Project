import HGM.Core.Model.LorentzIndex
import HGM.Core.Model.SignatureReal
import HGM.Lorentzian.Classification.Basic
import HGM.Lorentzian.Classification.McKeeSmyth

/-!
# Part II, §7.2 (Theorem 7.5(a)): Classification Bridge from `HGM.Triple` to McKee–Smyth

This module proves **Theorem 2.5(a)** (`classify_lorentzian` unconditionally, via
`classify_lorentzian_of_MS` and `McKeeSmyth.mcKeeSmythExhaustive_proved`) directly from the
already-proved core Beukers–Heckman signature converse (`HGM.Triple.isHyperbolicBlock_iff_real_signature`)
and our unconditional ADE root-lattice proof of `Classification.McKeeSmythExhaustive`:

1. **Lorentzian `⇒` Hyperbolic Block (`lorentzian_exists_angleBlock`)**: any integral Lorentzian
   unit-circle triple `T` of odd degree `T.d ≥ 3` has real signature `(1, T.d - 1)`, so
   `HGM.Triple.isHyperbolicBlock_iff_real_signature` produces an exact alternating `AngleBlock s`
   with `T = B.toTriple` and `T.d = 2 * s + 1`.
2. **Inverting the Four Endpoint Surgeries (`angleBlock_undo_surgery`)**: for `T.d ≥ 5` (`s ≥ 2`),
   multiplying `(P, Q)` by the appropriate endpoint factors `(X ± 1)` recovers an integer
   `InterlacingPair (P₀, Q₀)` of degree `M ∈ {T.d, T.d - 1, T.d - 2}` together with the exact
   surgery `surg : EndpointSurgery` realizing `T`.
3. **Maximal Dilation Extraction (`exists_primitive_dilation`)**: if `(P₀, Q₀) = (P(X^k), Q(X^k))`
   is an `InterlacingPair` with `k ≥ 1`, then `(P, Q)` is itself an `InterlacingPair` of degree
   `M / k` (proved via the `2π / k` angular shift bijection on `Fin M`). Strong induction on
   degree factors out the maximal dilation `ℓ ≥ 1` leaving a `PrimitiveInterlacingPair`.
4. **Classification Bridge (`classify_lorentzian_of_MS`)**: invoking `McKeeSmythExhaustive` on the
   primitive core yields an admissible `o : FiniteCoreOrigin` with `RealizesOrigin o T`.
-/

noncomputable section

open Polynomial
open scoped BigOperators

namespace HGM.Lorentzian.ClassificationBridge

open HGM.Lorentzian
open HGM.Lorentzian.Classification
open HGM.Lorentzian.CyclotomicTable

/-! ### 1. Lorentzian signature forces an exact `AngleBlock` -/

/-- For a nondegenerate real symmetric form `B`, the positive and negative indices sum to `finrank`. -/
private theorem realPositiveIndex_add_realNegativeIndex {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    HGM.realPositiveIndex B + HGM.Core.SignatureReal.realNegativeIndex B =
      Module.finrank ℝ V := by
  classical
  obtain ⟨w, E, hw, hdiag⟩ := HGM.Core.SignatureReal.exists_real_sign_coordinates B hB hnd
  let e := Module.Basis.ofEquivFun E
  have hdiag' : ∀ x, B x x = ∑ i, w i * (e.repr x i) ^ 2 := by
    intro x; simpa only [e, Module.Basis.ofEquivFun_repr_apply] using hdiag x
  rw [HGM.Core.SignatureReal.realPositiveIndex_eq_card B e w hdiag',
    HGM.Core.SignatureReal.realNegativeIndex_eq_card B e w hdiag']
  have hdisj : ∀ i : Fin (Module.finrank ℝ V), (0 < w i) ↔ ¬ (w i < 0) := by
    intro i; rcases hw i with h | h <;> rw [h] <;> norm_num
  have hcard : Fintype.card {i : Fin (Module.finrank ℝ V) // 0 < w i} +
      Fintype.card {i : Fin (Module.finrank ℝ V) // w i < 0} =
      Fintype.card (Fin (Module.finrank ℝ V)) := by
    have h1 : Fintype.card {i : Fin (Module.finrank ℝ V) // 0 < w i} =
        (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) => 0 < w i).card :=
      Fintype.card_subtype _
    have h2 : Fintype.card {i : Fin (Module.finrank ℝ V) // w i < 0} =
        (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) => w i < 0).card :=
      Fintype.card_subtype _
    rw [h1, h2]
    have hfilt : (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) => w i < 0) =
        (Finset.univ.filter fun i : Fin (Module.finrank ℝ V) => ¬ (0 < w i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdisj i, not_not]
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  simpa using hcard

/-- Every Lorentzian unit-circle triple of degree `≥ 3` equals `B.toTriple` for an `AngleBlock`. -/
theorem lorentzian_exists_angleBlock (T : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd3 : 3 ≤ T.d) :
    ∃ (s : ℕ) (B : HGM.Blocks.AngleBlock s), T = B.toTriple := by
  have ha : T.Admissible := hLor.1
  have hodd : Odd T.d := hLor.2.1
  have hpos : HGM.realPositiveIndex T.orthogonalForm = 1 := T.lorentzian_positiveIndex_eq_one hLor
  have hsymm : T.orthogonalForm.IsSymm :=
    T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd hodd)
  have hnd : T.orthogonalForm.Nondegenerate := by
    obtain ⟨_, hirred, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly T.model_charpoly_coprime
    exact T.system.orthogonalForm_nondegenerate T.modelLaurentCyclic hirred hAB
  have hsum := realPositiveIndex_add_realNegativeIndex T.orthogonalForm hsymm hnd
  rw [T.model_finrank, hpos] at hsum
  have hneg : HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm = T.d - 1 := by omega
  have hdiff : |(HGM.realPositiveIndex T.orthogonalForm : ℤ) -
      (HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm : ℤ)| = (T.d : ℤ) - 2 := by
    rw [hpos, hneg, Nat.cast_one]
    have hcast : ((T.d - 1 : ℕ) : ℤ) = (T.d : ℤ) - 1 := by omega
    rw [hcast]
    have hsub : (1 : ℤ) - ((T.d : ℤ) - 1) = -((T.d : ℤ) - 2) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by omega)]
  have hblock : HGM.Blocks.IsHyperbolicBlock T :=
    (T.isHyperbolicBlock_iff_real_signature hodd hd3 ha huc.1 huc.2).mpr hdiff
  obtain ⟨s, B, _, hf, hg⟩ := hblock
  exact ⟨s, B, HGM.Triple.ext_of_f_g (hf.trans B.toTriple_f.symm) (hg.trans B.toTriple_g.symm)⟩

/-! ### 2. Half-angle interlacing builders for odd and even core degree `M` -/

private theorem int_cast_real_complex_comp :
    Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
  RingHom.ext_int _ _

private theorem map_complex_of_map_real {P : ℤ[X]} {p : ℝ[X]}
    (h : P.map (Int.castRingHom ℝ) = p) :
    P.map (Int.castRingHom ℂ) = p.map Complex.ofRealHom := by
  rw [← h, Polynomial.map_map, int_cast_real_complex_comp]

private theorem monic_of_map_real {P : ℤ[X]} {p : ℝ[X]}
    (h : P.map (Int.castRingHom ℝ) = p) (hm : p.Monic) : P.Monic := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hlc : (P.map (Int.castRingHom ℝ)).leadingCoeff = (Int.castRingHom ℝ) P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective hinj P
  rw [h] at hlc
  apply hinj
  rw [← hlc, hm.leadingCoeff, map_one]

private theorem natDegree_of_map_real {P : ℤ[X]} {p : ℝ[X]}
    (h : P.map (Int.castRingHom ℝ) = p) : P.natDegree = p.natDegree := by
  rw [← h, Polynomial.natDegree_map_eq_of_injective Int.cast_injective P]

/-- Helper: product of `∏ i : Fin k, (X - e^{i α_i})(X - e^{-i α_i})` arranged in sorted full-circle order. -/
private theorem prod_rootQuadratic_split {k : ℕ} (α : Fin k → ℝ) :
    (∏ j : Fin k, (HGM.Blocks.rootQuadratic (α j)).map Complex.ofRealHom) =
      (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (α j)))) *
      (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (2 * Real.pi - α ⟨k - 1 - j.val, by omega⟩)))) := by
  simp_rw [HGM.Blocks.rootQuadratic_map_complex, Finset.prod_mul_distrib]
  congr 1
  have hrev : (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (2 * Real.pi - α ⟨k - 1 - j.val, by omega⟩)))) =
      ∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (-α j.rev))) := by
    apply Finset.prod_congr rfl; intro j _
    rw [HGM.Blocks.circleRoot_reflected]
    have hidx : (⟨k - 1 - j.val, by omega⟩ : Fin k) = j.rev := Fin.ext (by simp [Fin.val_rev]; omega)
    rw [hidx]
  rw [hrev]
  exact (Equiv.prod_comp Fin.revPerm (fun j : Fin k => (X - C (HGM.Blocks.circleRoot (-α j)) : ℂ[X]))).symm

/-- Odd-degree (`M = 2 k + 1`) interlacing builder from strictly interlacing open half-angles
`0 < u 0 < v 0 < u 1 < ... < u (k-1) < v (k-1) < π`. -/
private theorem interlacingPair_of_odd_half_angles {k : ℕ} (P₀ Q₀ : ℤ[X])
    (u v : Fin k → ℝ)
    (hu0 : ∀ j : Fin k, 0 < u j)
    (huv : ∀ j : Fin k, u j < v j)
    (hvpi : ∀ j : Fin k, v j < Real.pi)
    (hvu : ∀ i j : Fin k, i < j → v i < u j)
    (hP_mon : P₀.Monic) (hQ_mon : Q₀.Monic)
    (hP_deg : P₀.natDegree = 2 * k + 1) (hQ_deg : Q₀.natDegree = 2 * k + 1)
    (hQ_fac : Q₀.map (Int.castRingHom ℂ) =
      (X - 1) * ∏ j : Fin k, (HGM.Blocks.rootQuadratic (v j)).map Complex.ofRealHom)
    (hP_fac : P₀.map (Int.castRingHom ℂ) =
      (X + 1) * ∏ j : Fin k, (HGM.Blocks.rootQuadratic (u j)).map Complex.ofRealHom) :
    InterlacingPair P₀ Q₀ := by
  let M := 2 * k + 1
  let θ : Fin M → ℝ := fun i =>
    if h0 : i.val = 0 then 0
    else if h1 : i.val ≤ k then v ⟨i.val - 1, by omega⟩
    else 2 * Real.pi - v ⟨2 * k - i.val, by omega⟩
  let φ : Fin M → ℝ := fun i =>
    if h1 : i.val < k then u ⟨i.val, h1⟩
    else if h2 : i.val = k then Real.pi
    else 2 * Real.pi - u ⟨2 * k - i.val, by omega⟩
  have hθ_lt_φ : ∀ i : Fin M, θ i < φ i := by
    intro i
    by_cases hi0 : i.val = 0
    · by_cases hk0 : k = 0
      · have hφ : φ i = Real.pi := by
          dsimp only [φ]; rw [dif_neg (by omega), dif_pos (by omega)]
        have hθ : θ i = 0 := by dsimp only [θ]; rw [dif_pos hi0]
        rw [hθ, hφ]; exact Real.pi_pos
      · have hθ : θ i = 0 := by dsimp only [θ]; rw [dif_pos hi0]
        have hφ : φ i = u ⟨0, by omega⟩ := by
          dsimp only [φ]; rw [dif_pos (by omega)]
          congr 1; exact Fin.ext hi0
        rw [hθ, hφ]; exact hu0 _
    · by_cases hik : i.val < k
      · have hθ : θ i = v ⟨i.val - 1, by omega⟩ := by
          dsimp only [θ]; rw [dif_neg hi0, dif_pos (by omega)]
        have hφ : φ i = u ⟨i.val, hik⟩ := by dsimp only [φ]; rw [dif_pos hik]
        rw [hθ, hφ]
        exact hvu ⟨i.val - 1, by omega⟩ ⟨i.val, hik⟩ (by change i.val - 1 < i.val; omega)
      · by_cases hiek : i.val = k
        · have hθ : θ i = v ⟨k - 1, by omega⟩ := by
            dsimp only [θ]; rw [dif_neg hi0, dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp; omega)
          have hφ : φ i = Real.pi := by dsimp only [φ]; rw [dif_neg hik, dif_pos hiek]
          rw [hθ, hφ]; exact hvpi _
        · have hθ : θ i = 2 * Real.pi - v ⟨2 * k - i.val, by omega⟩ := by
            dsimp only [θ]; rw [dif_neg hi0, dif_neg (by omega)]
          have hφ : φ i = 2 * Real.pi - u ⟨2 * k - i.val, by omega⟩ := by
            dsimp only [φ]; rw [dif_neg hik, dif_neg hiek]
          rw [hθ, hφ]; linarith [huv ⟨2 * k - i.val, by omega⟩]
  have hθ_step : ∀ a b : Fin M, a.val + 1 = b.val → φ a < θ b := by
    intro a b hab
    by_cases hak : a.val < k
    · have hφ : φ a = u ⟨a.val, hak⟩ := by dsimp only [φ]; rw [dif_pos hak]
      have hθ : θ b = v ⟨a.val, hak⟩ := by
        dsimp only [θ]; rw [dif_neg (by omega), dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hφ, hθ]; exact huv _
    · by_cases haek : a.val = k
      · have hφ : φ a = Real.pi := by dsimp only [φ]; rw [dif_neg hak, dif_pos haek]
        have hθ : θ b = 2 * Real.pi - v ⟨k - 1, by omega⟩ := by
          dsimp only [θ]; rw [dif_neg (by omega), dif_neg (by omega)]
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [hφ, hθ]; linarith [hvpi ⟨k - 1, by omega⟩]
      · have hφ : φ a = 2 * Real.pi - u ⟨2 * k - a.val, by omega⟩ := by
          dsimp only [φ]; rw [dif_neg hak, dif_neg haek]
        have hθ : θ b = 2 * Real.pi - v ⟨2 * k - b.val, by omega⟩ := by
          dsimp only [θ]; rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hφ, hθ]
        have hlt : (⟨2 * k - b.val, by omega⟩ : Fin k) < ⟨2 * k - a.val, by omega⟩ := by
          change 2 * k - b.val < 2 * k - a.val; omega
        linarith [hvu _ _ hlt]
  refine ⟨M, by omega, hP_mon, hQ_mon, hP_deg, hQ_deg, θ, φ, by simp [θ], hθ_lt_φ, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hik : i.val < k
    · dsimp only [φ]; rw [dif_pos hik]; linarith [huv ⟨i.val, hik⟩, hvpi ⟨i.val, hik⟩, Real.pi_pos]
    · by_cases hiek : i.val = k
      · dsimp only [φ]; rw [dif_neg hik, dif_pos hiek]; linarith [Real.pi_pos]
      · dsimp only [φ]; rw [dif_neg hik, dif_neg hiek]; linarith [hu0 ⟨2 * k - i.val, by omega⟩]
  · intro i j hij
    have hij' : i.val < j.val := hij
    have hchain : ∀ d : ℕ, ∀ b : Fin M, b.val = i.val + 1 + d → φ i < θ b := by
      intro d
      induction d with
      | zero => intro b hb; exact hθ_step i b (by omega)
      | succ d ih =>
        intro b hb
        let p : Fin M := ⟨i.val + 1 + d, by omega⟩
        exact ((ih p rfl).trans (hθ_lt_φ p)).trans (hθ_step p b (by dsimp [p]; omega))
    exact hchain (j.val - (i.val + 1)) j (by omega)
  · -- Product identity for `Q₀`
    rw [hQ_fac, prod_rootQuadratic_split]
    have hsplit : (∏ i : Fin M, (X - C (HGM.Blocks.circleRoot (θ i)))) =
        (X - C (HGM.Blocks.circleRoot (θ ⟨0, by omega⟩))) *
        (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (θ ⟨j.val + 1, by omega⟩)))) *
        (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (θ ⟨k + 1 + j.val, by omega⟩)))) := by
      have hm1 : M = 1 + (k + k) := by dsimp [M]; omega
      rw [← Fin.prod_congr' (fun i : Fin M => (X - C (HGM.Blocks.circleRoot (θ i)))) hm1.symm]
      rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one, ← mul_assoc]
      have hA : (Fin.cast hm1.symm (Fin.castAdd (k + k) (0 : Fin 1))) = (⟨0, by omega⟩ : Fin M) :=
        Fin.ext (by simp)
      have hB : ∀ j : Fin k, (Fin.cast hm1.symm (Fin.natAdd 1 (Fin.castAdd k j))) = ⟨j.val + 1, by omega⟩ :=
        fun j => Fin.ext (by simp; omega)
      have hC : ∀ j : Fin k, (Fin.cast hm1.symm (Fin.natAdd 1 (Fin.natAdd k j))) = ⟨k + 1 + j.val, by omega⟩ :=
        fun j => Fin.ext (by simp; omega)
      simp_rw [hA, hB, hC]
    rw [hsplit]
    have h0 : θ ⟨0, by omega⟩ = 0 := by simp [θ]
    have h1 : ∀ j : Fin k, θ ⟨j.val + 1, by omega⟩ = v j := fun j => by
      dsimp only [θ]; rw [dif_neg (by omega), dif_pos (by omega)]; rfl
    have h2 : ∀ j : Fin k, θ ⟨k + 1 + j.val, by omega⟩ = 2 * Real.pi - v ⟨k - 1 - j.val, by omega⟩ := fun j => by
      simp only [θ, show k + 1 + j.val ≠ 0 by omega, ↓reduceDIte, show ¬ (k + 1 + j.val ≤ k) by omega]
      congr 2; exact Fin.ext (by dsimp; omega)
    simp_rw [h0, h1, h2, HGM.Blocks.circleRoot_zero, C_1]
    ring
  · -- Product identity for `P₀`
    rw [hP_fac, prod_rootQuadratic_split]
    have hsplit : (∏ i : Fin M, (X - C (HGM.Blocks.circleRoot (φ i)))) =
        (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (φ ⟨j.val, by omega⟩)))) *
        (X - C (HGM.Blocks.circleRoot (φ ⟨k, by omega⟩))) *
        (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (φ ⟨k + 1 + j.val, by omega⟩)))) := by
      have hm1 : M = (k + 1) + k := by dsimp [M]; omega
      rw [← Fin.prod_congr' (fun i : Fin M => (X - C (HGM.Blocks.circleRoot (φ i)))) hm1.symm]
      rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one]
      have hA : ∀ j : Fin k, (Fin.cast hm1.symm (Fin.castAdd k (Fin.castAdd 1 j))) = ⟨j.val, by omega⟩ :=
        fun j => Fin.ext (by simp)
      have hB : (Fin.cast hm1.symm (Fin.castAdd k (Fin.natAdd k (0 : Fin 1)))) = ⟨k, by omega⟩ :=
        Fin.ext (by simp)
      have hC : ∀ j : Fin k, (Fin.cast hm1.symm (Fin.natAdd (k + 1) j)) = ⟨k + 1 + j.val, by omega⟩ :=
        fun j => Fin.ext (by simp)
      simp_rw [hA, hB, hC]
    rw [hsplit]
    have h1 : ∀ j : Fin k, φ ⟨j.val, by omega⟩ = u j := fun j => by simp only [φ, j.isLt, ↓reduceDIte]
    have hmid : φ ⟨k, by omega⟩ = Real.pi := by simp [φ]
    have h2 : ∀ j : Fin k, φ ⟨k + 1 + j.val, by omega⟩ = 2 * Real.pi - u ⟨k - 1 - j.val, by omega⟩ := fun j => by
      simp only [φ, show ¬ (k + 1 + j.val < k) by omega, show k + 1 + j.val ≠ k by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    simp_rw [h1, hmid, h2, HGM.Blocks.circleRoot_pi, C_neg, C_1, sub_neg_eq_add]
    ring

/-- Even-degree (`M = 2 k`, `k ≥ 1`) interlacing builder from strictly interlacing open half-angles
`0 < u 0 < v 0 < u 1 < ... < v (k-2) < u (k-1) < π`. -/
private theorem interlacingPair_of_even_half_angles {k : ℕ} (hk : 1 ≤ k) (P₀ Q₀ : ℤ[X])
    (u : Fin k → ℝ) (v : Fin (k - 1) → ℝ)
    (hu0 : ∀ j : Fin k, 0 < u j)
    (hupi : ∀ j : Fin k, u j < Real.pi)
    (huv : ∀ j : Fin (k - 1), u ⟨j.val, by omega⟩ < v j)
    (hvu : ∀ j : Fin (k - 1), v j < u ⟨j.val + 1, by omega⟩)
    (hP_mon : P₀.Monic) (hQ_mon : Q₀.Monic)
    (hP_deg : P₀.natDegree = 2 * k) (hQ_deg : Q₀.natDegree = 2 * k)
    (hQ_fac : Q₀.map (Int.castRingHom ℂ) =
      (X - 1) * (X + 1) * ∏ j : Fin (k - 1), (HGM.Blocks.rootQuadratic (v j)).map Complex.ofRealHom)
    (hP_fac : P₀.map (Int.castRingHom ℂ) =
      ∏ j : Fin k, (HGM.Blocks.rootQuadratic (u j)).map Complex.ofRealHom) :
    InterlacingPair P₀ Q₀ := by
  let M := 2 * k
  let θ : Fin M → ℝ := fun i =>
    if h0 : i.val = 0 then 0
    else if h1 : i.val < k then v ⟨i.val - 1, by omega⟩
    else if h2 : i.val = k then Real.pi
    else 2 * Real.pi - v ⟨2 * k - 1 - i.val, by omega⟩
  let φ : Fin M → ℝ := fun i =>
    if h1 : i.val < k then u ⟨i.val, h1⟩
    else 2 * Real.pi - u ⟨2 * k - 1 - i.val, by omega⟩
  have hθ_lt_φ : ∀ i : Fin M, θ i < φ i := by
    intro i
    by_cases hi0 : i.val = 0
    · have hθ : θ i = 0 := by simp [θ, hi0]
      have hφ : φ i = u ⟨0, by omega⟩ := by
        simp only [φ, show i.val < k by omega, ↓reduceDIte]
        congr 1; exact Fin.ext hi0
      rw [hθ, hφ]; exact hu0 _
    · by_cases hik : i.val < k
      · have hθ : θ i = v ⟨i.val - 1, by omega⟩ := by simp only [θ, hi0, hik, ↓reduceDIte]
        have hφ : φ i = u ⟨i.val, hik⟩ := by simp only [φ, hik, ↓reduceDIte]
        rw [hθ, hφ]
        have := hvu ⟨i.val - 1, by omega⟩
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = ⟨i.val, hik⟩ := Fin.ext (by dsimp; omega)
        rwa [heq] at this
      · by_cases hiek : i.val = k
        · have hθ : θ i = Real.pi := by dsimp only [θ]; rw [dif_neg hi0, dif_neg hik, dif_pos hiek]
          have hφ : φ i = 2 * Real.pi - u ⟨k - 1, by omega⟩ := by
            dsimp only [φ]; rw [dif_neg hik]
            congr 2; exact Fin.ext (by dsimp; omega)
          rw [hθ, hφ]; linarith [hupi ⟨k - 1, by omega⟩]
        · have hθ : θ i = 2 * Real.pi - v ⟨2 * k - 1 - i.val, by omega⟩ := by
            dsimp only [θ]; rw [dif_neg hi0, dif_neg hik, dif_neg hiek]
          have hφ : φ i = 2 * Real.pi - u ⟨2 * k - 1 - i.val, by omega⟩ := by
            dsimp only [φ]; rw [dif_neg hik]
          rw [hθ, hφ]; linarith [huv ⟨2 * k - 1 - i.val, by omega⟩]
  have hθ_step : ∀ a b : Fin M, a.val + 1 = b.val → φ a < θ b := by
    intro a b hab
    by_cases hak : a.val < k
    · have hφ : φ a = u ⟨a.val, hak⟩ := by dsimp only [φ]; rw [dif_pos hak]
      by_cases hbk : b.val < k
      · have hθ : θ b = v ⟨a.val, by omega⟩ := by
          dsimp only [θ]; rw [dif_neg (by omega), dif_pos hbk]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hφ, hθ]; exact huv ⟨a.val, by omega⟩
      · have hθ : θ b = Real.pi := by
          dsimp only [θ]; rw [dif_neg (by omega), dif_neg hbk, dif_pos (by omega)]
        rw [hφ, hθ]; exact hupi _
    · have hφ : φ a = 2 * Real.pi - u ⟨2 * k - 1 - a.val, by omega⟩ := by
        simp only [φ, hak, ↓reduceDIte]
      have hθ : θ b = 2 * Real.pi - v ⟨2 * k - 1 - b.val, by omega⟩ := by
        simp only [θ, show b.val ≠ 0 by omega, show ¬ (b.val < k) by omega,
          show b.val ≠ k by omega, ↓reduceDIte]
      rw [hφ, hθ]
      have := hvu ⟨2 * k - 1 - b.val, by omega⟩
      have heq : (⟨2 * k - 1 - b.val + 1, by omega⟩ : Fin k) = ⟨2 * k - 1 - a.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at this; linarith
  refine ⟨M, by omega, hP_mon, hQ_mon, hP_deg, hQ_deg, θ, φ, by simp [θ], hθ_lt_φ, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hik : i.val < k
    · simp only [φ, hik, ↓reduceDIte]; linarith [hupi ⟨i.val, hik⟩, Real.pi_pos]
    · simp only [φ, hik, ↓reduceDIte]; linarith [hu0 ⟨2 * k - 1 - i.val, by omega⟩]
  · intro i j hij
    have hij' : i.val < j.val := hij
    have hchain : ∀ d : ℕ, ∀ b : Fin M, b.val = i.val + 1 + d → φ i < θ b := by
      intro d
      induction d with
      | zero => intro b hb; exact hθ_step i b (by omega)
      | succ d ih =>
        intro b hb
        let p : Fin M := ⟨i.val + 1 + d, by omega⟩
        exact ((ih p rfl).trans (hθ_lt_φ p)).trans (hθ_step p b (by dsimp [p]; omega))
    exact hchain (j.val - (i.val + 1)) j (by omega)
  · -- Product identity for `Q₀`
    rw [hQ_fac, prod_rootQuadratic_split]
    have hsplit : (∏ i : Fin M, (X - C (HGM.Blocks.circleRoot (θ i)))) =
        (X - C (HGM.Blocks.circleRoot (θ ⟨0, by omega⟩))) *
        (∏ j : Fin (k - 1), (X - C (HGM.Blocks.circleRoot (θ ⟨j.val + 1, by omega⟩)))) *
        (X - C (HGM.Blocks.circleRoot (θ ⟨k, by omega⟩))) *
        (∏ j : Fin (k - 1), (X - C (HGM.Blocks.circleRoot (θ ⟨k + 1 + j.val, by omega⟩)))) := by
      have hm1 : M = ((1 + (k - 1)) + 1) + (k - 1) := by dsimp [M]; omega
      rw [← Fin.prod_congr' (fun i : Fin M => (X - C (HGM.Blocks.circleRoot (θ i)))) hm1.symm]
      rw [Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one, Fin.prod_univ_one]
      have hA : Fin.cast hm1.symm (Fin.castAdd (k - 1) (Fin.castAdd 1 (Fin.castAdd (k - 1) (0 : Fin 1)))) =
          (⟨0, by omega⟩ : Fin M) := Fin.ext (by simp)
      have hB : ∀ j : Fin (k - 1), Fin.cast hm1.symm (Fin.castAdd (k - 1) (Fin.castAdd 1 (Fin.natAdd 1 j))) =
          ⟨j.val + 1, by omega⟩ := fun j => Fin.ext (by simp; omega)
      have hC : Fin.cast hm1.symm (Fin.castAdd (k - 1) (Fin.natAdd (1 + (k - 1)) (0 : Fin 1))) =
          ⟨k, by omega⟩ := Fin.ext (by simp; omega)
      have hD : ∀ j : Fin (k - 1), Fin.cast hm1.symm (Fin.natAdd (1 + (k - 1) + 1) j) =
          ⟨k + 1 + j.val, by omega⟩ := fun j => Fin.ext (by simp; omega)
      simp_rw [hA, hB, hC, hD]
    rw [hsplit]
    have h0 : θ ⟨0, by omega⟩ = 0 := by simp [θ]
    have h1 : ∀ j : Fin (k - 1), θ ⟨j.val + 1, by omega⟩ = v j := fun j => by
      dsimp only [θ]; rw [dif_neg (by omega), dif_pos (by omega)]; rfl
    have hmid : θ ⟨k, by omega⟩ = Real.pi := by
      simp only [θ, show k ≠ 0 by omega, show ¬ (k < k) by omega, ↓reduceDIte]
    have h2 : ∀ j : Fin (k - 1), θ ⟨k + 1 + j.val, by omega⟩ =
        2 * Real.pi - v ⟨(k - 1) - 1 - j.val, by omega⟩ := fun j => by
      simp only [θ, show k + 1 + j.val ≠ 0 by omega, show ¬ (k + 1 + j.val < k) by omega,
        show k + 1 + j.val ≠ k by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    simp_rw [h0, h1, hmid, h2, HGM.Blocks.circleRoot_zero, HGM.Blocks.circleRoot_pi,
      C_neg, C_1, sub_neg_eq_add]
    ring
  · -- Product identity for `P₀`
    rw [hP_fac, prod_rootQuadratic_split]
    have hsplit : (∏ i : Fin M, (X - C (HGM.Blocks.circleRoot (φ i)))) =
        (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (φ ⟨j.val, by omega⟩)))) *
        (∏ j : Fin k, (X - C (HGM.Blocks.circleRoot (φ ⟨k + j.val, by omega⟩)))) := by
      have hm1 : M = k + k := by dsimp [M]; omega
      rw [← Fin.prod_congr' (fun i : Fin M => (X - C (HGM.Blocks.circleRoot (φ i)))) hm1.symm]
      rw [Fin.prod_univ_add]
      have hA : ∀ j : Fin k, Fin.cast hm1.symm (Fin.castAdd k j) = ⟨j.val, by omega⟩ :=
        fun j => Fin.ext (by simp)
      have hB : ∀ j : Fin k, Fin.cast hm1.symm (Fin.natAdd k j) = ⟨k + j.val, by omega⟩ :=
        fun j => Fin.ext (by simp; omega)
      simp_rw [hA, hB]
    rw [hsplit]
    have h1 : ∀ j : Fin k, φ ⟨j.val, by omega⟩ = u j := fun j => by simp only [φ, j.isLt, ↓reduceDIte]
    have h2 : ∀ j : Fin k, φ ⟨k + j.val, by omega⟩ = 2 * Real.pi - u ⟨k - 1 - j.val, by omega⟩ := fun j => by
      simp only [φ, show ¬ (k + j.val < k) by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    simp_rw [h1, h2]

/-! ### 3. Undoing the four endpoint surgeries on any `AngleBlock s` (`s ≥ 2`) -/

/-- Exact surgery relation between `(P₀, Q₀)` and `T : HGM.Triple`. -/
def SurgeryRel (P₀ Q₀ : ℤ[X]) (surg : EndpointSurgery) (T : HGM.Triple) : Prop :=
  let P0R : ℝ[X] := P₀.map (Int.castRingHom ℝ)
  let Q0R : ℝ[X] := Q₀.map (Int.castRingHom ℝ)
  match surg with
  | .S0 => (X + 1) * T.f = (X - 1) * P0R ∧ (X - 1) * T.g = (X + 1) * Q0R
  | .S2 => T.f = (X - 1) ^ 2 * Q0R ∧ T.g = (X + 1) ^ 2 * P0R
  | .Splus => T.f = (X - 1) * P0R ∧ (X - 1) * T.g = (X + 1) ^ 2 * Q0R
  | .Sminus => (X + 1) * T.f = (X - 1) ^ 2 * Q0R ∧ T.g = (X + 1) * P0R

/-- Undo the endpoint surgery on any integral `AngleBlock s` (`s ≥ 2`, i.e. `T.d ≥ 5`),
producing an exact integer `InterlacingPair (P₀, Q₀)` and matching `EndpointSurgery`. -/
theorem angleBlock_undo_surgery {s : ℕ} (hs : 2 ≤ s) (B : HGM.Blocks.AngleBlock s)
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = B.toTriple.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = B.toTriple.q.poly) :
    ∃ (P₀ Q₀ : ℤ[X]) (surg : EndpointSurgery),
      InterlacingPair P₀ Q₀ ∧
      (match surg with
       | .S0 | .S2 => Odd P₀.natDegree
       | .Splus | .Sminus => Even P₀.natDegree) ∧
      (match surg with
       | .S0 => P₀.natDegree = B.toTriple.d
       | .S2 => P₀.natDegree + 2 = B.toTriple.d
       | .Splus | .Sminus => P₀.natDegree + 1 = B.toTriple.d) ∧
      SurgeryRel P₀ Q₀ surg B.toTriple := by
  have hP' : P.map (Int.castRingHom ℝ) = B.p.poly := hP
  have hQ' : Q.map (Int.castRingHom ℝ) = B.q.poly := hQ
  have hP_mon : P.Monic := monic_of_map_real hP B.toTriple.p.monic
  have hQ_mon : Q.Monic := monic_of_map_real hQ B.toTriple.q.monic
  have hX1_mon : (X - 1 : ℤ[X]).Monic := Polynomial.monic_X_sub_C 1
  have hXm1_mon : (X + 1 : ℤ[X]).Monic := Polynomial.monic_X_add_C 1
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have hXm1_deg : (X + 1 : ℤ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  have hP_C : P.map (Int.castRingHom ℂ) = B.p.poly.map Complex.ofRealHom := map_complex_of_map_real hP'
  have hQ_C : Q.map (Int.castRingHom ℂ) = B.q.poly.map Complex.ofRealHom := map_complex_of_map_real hQ'
  have hprod_a : (∏ i : Fin s, HGM.Blocks.rootQuadratic (B.a i)) =
      (if B.a B.first = 0 then (X - 1 : ℝ[X]) ^ 2 else 1) * B.p.poly := B.prod_a_factors
  have hprod_b : (∏ i : Fin s, HGM.Blocks.rootQuadratic (B.b i)) =
      (if B.b B.last = Real.pi then (X + 1 : ℝ[X]) ^ 2 else 1) * B.q.poly := B.prod_b_factors
  -- Split off `first` (index 0) and `last` (index `s - 1`) products:
  have hprod_a_tail : B.a B.first = 0 →
      B.p.poly = ∏ j : Fin (s - 1), HGM.Blocks.rootQuadratic (B.a ⟨j.val + 1, by omega⟩) := by
    intro h0
    have h1 := hprod_a
    rw [if_pos h0] at h1
    have hsplit : (∏ i : Fin s, HGM.Blocks.rootQuadratic (B.a i)) =
        HGM.Blocks.rootQuadratic (B.a B.first) *
        ∏ j : Fin (s - 1), HGM.Blocks.rootQuadratic (B.a ⟨j.val + 1, by omega⟩) := by
      have hs1 : s = 1 + (s - 1) := by omega
      rw [← Fin.prod_congr' (fun i : Fin s => HGM.Blocks.rootQuadratic (B.a i)) hs1.symm,
        Fin.prod_univ_add, Fin.prod_univ_one]
      have hA : Fin.cast hs1.symm (Fin.castAdd (s - 1) (0 : Fin 1)) = B.first :=
        Fin.ext (by simp [HGM.Blocks.AngleBlock.first])
      have hB : ∀ j : Fin (s - 1), Fin.cast hs1.symm (Fin.natAdd 1 j) = ⟨j.val + 1, by omega⟩ :=
        fun j => Fin.ext (by simp; omega)
      simp_rw [hA, hB]
    rw [hsplit, h0, HGM.Blocks.rootQuadratic_zero] at h1
    have hne : ((X - 1 : ℝ[X]) ^ 2) ≠ 0 := pow_ne_zero 2 (by
      intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this)
    exact (mul_left_cancel₀ hne h1).symm
  have hprod_b_init : B.b B.last = Real.pi →
      B.q.poly = ∏ j : Fin (s - 1), HGM.Blocks.rootQuadratic (B.b ⟨j.val, by omega⟩) := by
    intro hpi
    have h1 := hprod_b
    rw [if_pos hpi] at h1
    have hsplit : (∏ i : Fin s, HGM.Blocks.rootQuadratic (B.b i)) =
        (∏ j : Fin (s - 1), HGM.Blocks.rootQuadratic (B.b ⟨j.val, by omega⟩)) *
        HGM.Blocks.rootQuadratic (B.b B.last) := by
      have hs1 : s = (s - 1) + 1 := by omega
      rw [← Fin.prod_congr' (fun i : Fin s => HGM.Blocks.rootQuadratic (B.b i)) hs1.symm,
        Fin.prod_univ_add, Fin.prod_univ_one]
      have hA : ∀ j : Fin (s - 1), Fin.cast hs1.symm (Fin.castAdd 1 j) = ⟨j.val, by omega⟩ :=
        fun j => Fin.ext (by simp)
      have hB : Fin.cast hs1.symm (Fin.natAdd (s - 1) (0 : Fin 1)) = B.last :=
        Fin.ext (by simp [HGM.Blocks.AngleBlock.last])
      simp_rw [hA, hB]
    rw [hsplit, hpi, HGM.Blocks.rootQuadratic_pi, mul_comm] at h1
    have hne : ((X + 1 : ℝ[X]) ^ 2) ≠ 0 := pow_ne_zero 2 (by
      intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this)
    exact (mul_left_cancel₀ hne h1).symm
  by_cases h0 : B.a B.first = 0 <;> by_cases hpi : B.b B.last = Real.pi
  · -- Case `(3, 3)` → `.S2`, `M = 2*(s-1) + 1` odd, `P₀ = (X + 1) * Q`, `Q₀ = (X - 1) * P`
    have hp_eq := hprod_a_tail h0
    have hq_eq := hprod_b_init hpi
    have hP_deg : P.natDegree = 2 * (s - 1) := by
      rw [natDegree_of_map_real hP', hp_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    have hQ_deg : Q.natDegree = 2 * (s - 1) := by
      rw [natDegree_of_map_real hQ', hq_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    let P₀ : ℤ[X] := (X + 1) * Q
    let Q₀ : ℤ[X] := (X - 1) * P
    have hP₀_mon : P₀.Monic := hXm1_mon.mul hQ_mon
    have hQ₀_mon : Q₀.Monic := hX1_mon.mul hP_mon
    have hP₀_deg : P₀.natDegree = 2 * (s - 1) + 1 := by
      rw [hXm1_mon.natDegree_mul hQ_mon, hXm1_deg, hQ_deg]; omega
    have hQ₀_deg : Q₀.natDegree = 2 * (s - 1) + 1 := by
      rw [hX1_mon.natDegree_mul hP_mon, hX1_deg, hP_deg]; omega
    refine ⟨P₀, Q₀, .S2, ?_, ⟨s - 1, hP₀_deg⟩, by rw [hP₀_deg, B.toTriple_dim]; omega, ?_⟩
    · apply interlacingPair_of_odd_half_angles P₀ Q₀
        (fun j : Fin (s - 1) => B.b ⟨j.val, by omega⟩)
        (fun j : Fin (s - 1) => B.a ⟨j.val + 1, by omega⟩)
      · intro j; exact B.b_pos _
      · intro j; exact B.alternating ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by change j.val < j.val + 1; omega)
      · intro j; exact B.a_lt_pi _
      · intro i j hij
        exact (B.a_lt_b ⟨i.val + 1, by omega⟩).trans_le (B.b_strictMono.monotone (by
          change i.val + 1 ≤ j.val; have : i.val < j.val := hij; omega))
      · exact hP₀_mon
      · exact hQ₀_mon
      · exact hP₀_deg
      · exact hQ₀_deg
      · simp only [Q₀, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
          hP_C, hp_eq, Polynomial.map_prod]
      · simp only [P₀, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
          hQ_C, hq_eq, Polynomial.map_prod]
    · simp only [SurgeryRel, B.toTriple_f, B.toTriple_g, HGM.Blocks.AngleBlock.f,
        HGM.Blocks.AngleBlock.g, hprod_a, hprod_b, if_pos h0, if_pos hpi, P₀, Q₀,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, hP', hQ']
      constructor <;> ring
  · -- Case `(3, 1)` → `.Sminus`, `M = 2*s` even, `P₀ = Q`, `Q₀ = (X - 1) * (X + 1) * P`
    have hp_eq := hprod_a_tail h0
    have hq_eq : B.q.poly = ∏ i : Fin s, HGM.Blocks.rootQuadratic (B.b i) := by
      simpa [if_neg hpi] using hprod_b.symm
    have hP_deg : P.natDegree = 2 * (s - 1) := by
      rw [natDegree_of_map_real hP', hp_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    have hQ_deg : Q.natDegree = 2 * s := by
      rw [natDegree_of_map_real hQ', hq_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    let P₀ : ℤ[X] := Q
    let Q₀ : ℤ[X] := (X - 1) * (X + 1) * P
    have hQ₀_mon : Q₀.Monic := (hX1_mon.mul hXm1_mon).mul hP_mon
    have hQ₀_deg : Q₀.natDegree = 2 * s := by
      rw [(hX1_mon.mul hXm1_mon).natDegree_mul hP_mon, hX1_mon.natDegree_mul hXm1_mon,
        hX1_deg, hXm1_deg, hP_deg]; omega
    refine ⟨P₀, Q₀, .Sminus, ?_, ⟨s, by rw [hQ_deg]; omega⟩, by rw [hQ_deg, B.toTriple_dim], ?_⟩
    · apply interlacingPair_of_even_half_angles (by omega : 1 ≤ s) P₀ Q₀
        B.b (fun j : Fin (s - 1) => B.a ⟨j.val + 1, by omega⟩)
      · intro j; exact B.b_pos j
      · intro j
        by_contra hge
        have hEq : B.b j = Real.pi := le_antisymm (B.b_le_pi j) (not_lt.mp hge)
        have hlast : j = B.last := Fin.ext (by
          have := B.b_eq_pi_only_last hEq; simp [HGM.Blocks.AngleBlock.last]; omega)
        exact hpi (hlast ▸ hEq)
      · intro j; exact B.alternating ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by change j.val < j.val + 1; omega)
      · intro j; exact B.a_lt_b ⟨j.val + 1, by omega⟩
      · exact hQ_mon
      · exact hQ₀_mon
      · exact hQ_deg
      · exact hQ₀_deg
      · simp only [Q₀, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
          Polynomial.map_one, hP_C, hp_eq, Polynomial.map_prod]
      · simp only [P₀, hQ_C, hq_eq, Polynomial.map_prod]
    · simp only [SurgeryRel, B.toTriple_f, B.toTriple_g, HGM.Blocks.AngleBlock.f,
        HGM.Blocks.AngleBlock.g, hprod_a, hprod_b, if_pos h0, if_neg hpi, one_mul, P₀, Q₀,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, hP', hQ']
      exact ⟨by ring, trivial⟩
  · -- Case `(1, 3)` → `.Splus`, `M = 2*s` even, `P₀ = P`, `Q₀ = (X - 1) * (X + 1) * Q`
    have hp_eq : B.p.poly = ∏ i : Fin s, HGM.Blocks.rootQuadratic (B.a i) := by
      simpa [if_neg h0] using hprod_a.symm
    have hq_eq := hprod_b_init hpi
    have hP_deg : P.natDegree = 2 * s := by
      rw [natDegree_of_map_real hP', hp_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    have hQ_deg : Q.natDegree = 2 * (s - 1) := by
      rw [natDegree_of_map_real hQ', hq_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    let P₀ : ℤ[X] := P
    let Q₀ : ℤ[X] := (X - 1) * (X + 1) * Q
    have hQ₀_mon : Q₀.Monic := (hX1_mon.mul hXm1_mon).mul hQ_mon
    have hQ₀_deg : Q₀.natDegree = 2 * s := by
      rw [(hX1_mon.mul hXm1_mon).natDegree_mul hQ_mon, hX1_mon.natDegree_mul hXm1_mon,
        hX1_deg, hXm1_deg, hQ_deg]; omega
    refine ⟨P₀, Q₀, .Splus, ?_, ⟨s, by rw [hP_deg]; omega⟩, by rw [hP_deg, B.toTriple_dim], ?_⟩
    · apply interlacingPair_of_even_half_angles (by omega : 1 ≤ s) P₀ Q₀
        B.a (fun j : Fin (s - 1) => B.b ⟨j.val, by omega⟩)
      · intro j
        by_contra hle
        have hEq : B.a j = 0 := le_antisymm (not_lt.mp hle) (B.a_nonneg j)
        have hfirst : j = B.first := Fin.ext (B.a_eq_zero_only_first hEq)
        exact h0 (hfirst ▸ hEq)
      · intro j; exact B.a_lt_pi j
      · intro j; exact B.a_lt_b ⟨j.val, by omega⟩
      · intro j; exact B.alternating ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by change j.val < j.val + 1; omega)
      · exact hP_mon
      · exact hQ₀_mon
      · exact hP_deg
      · exact hQ₀_deg
      · simp only [Q₀, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
          Polynomial.map_one, hQ_C, hq_eq, Polynomial.map_prod]
      · simp only [P₀, hP_C, hp_eq, Polynomial.map_prod]
    · simp only [SurgeryRel, B.toTriple_f, B.toTriple_g, HGM.Blocks.AngleBlock.f,
        HGM.Blocks.AngleBlock.g, hprod_a, hprod_b, if_neg h0, if_pos hpi, one_mul, P₀, Q₀,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, hP', hQ']
      exact ⟨trivial, by ring⟩
  · -- Case `(1, 1)` → `.S0`, `M = 2*s + 1` odd, `P₀ = (X + 1) * P`, `Q₀ = (X - 1) * Q`
    have hp_eq : B.p.poly = ∏ i : Fin s, HGM.Blocks.rootQuadratic (B.a i) := by
      simpa [if_neg h0] using hprod_a.symm
    have hq_eq : B.q.poly = ∏ i : Fin s, HGM.Blocks.rootQuadratic (B.b i) := by
      simpa [if_neg hpi] using hprod_b.symm
    have hP_deg : P.natDegree = 2 * s := by
      rw [natDegree_of_map_real hP', hp_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    have hQ_deg : Q.natDegree = 2 * s := by
      rw [natDegree_of_map_real hQ', hq_eq,
        natDegree_prod_of_monic _ _ (fun _ _ => HGM.Blocks.rootQuadratic_monic _)]
      simp; omega
    let P₀ : ℤ[X] := (X + 1) * P
    let Q₀ : ℤ[X] := (X - 1) * Q
    have hP₀_mon : P₀.Monic := hXm1_mon.mul hP_mon
    have hQ₀_mon : Q₀.Monic := hX1_mon.mul hQ_mon
    have hP₀_deg : P₀.natDegree = 2 * s + 1 := by
      rw [hXm1_mon.natDegree_mul hP_mon, hXm1_deg, hP_deg]; omega
    have hQ₀_deg : Q₀.natDegree = 2 * s + 1 := by
      rw [hX1_mon.natDegree_mul hQ_mon, hX1_deg, hQ_deg]; omega
    refine ⟨P₀, Q₀, .S0, ?_, ⟨s, hP₀_deg⟩, by rw [hP₀_deg, B.toTriple_dim], ?_⟩
    · apply interlacingPair_of_odd_half_angles P₀ Q₀ B.a B.b
      · intro j
        by_contra hle
        have hEq : B.a j = 0 := le_antisymm (not_lt.mp hle) (B.a_nonneg j)
        have hfirst : j = B.first := Fin.ext (B.a_eq_zero_only_first hEq)
        exact h0 (hfirst ▸ hEq)
      · intro j; exact B.a_lt_b j
      · intro j
        by_contra hge
        have hEq : B.b j = Real.pi := le_antisymm (B.b_le_pi j) (not_lt.mp hge)
        have hlast : j = B.last := Fin.ext (by
          have := B.b_eq_pi_only_last hEq; simp [HGM.Blocks.AngleBlock.last]; omega)
        exact hpi (hlast ▸ hEq)
      · intro i j hij; exact B.alternating i j hij
      · exact hP₀_mon
      · exact hQ₀_mon
      · exact hP₀_deg
      · exact hQ₀_deg
      · simp only [Q₀, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
          hQ_C, hq_eq, Polynomial.map_prod]
      · simp only [P₀, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
          hP_C, hp_eq, Polynomial.map_prod]
    · simp only [SurgeryRel, B.toTriple_f, B.toTriple_g, HGM.Blocks.AngleBlock.f,
        HGM.Blocks.AngleBlock.g, hprod_a, hprod_b, if_neg h0, if_neg hpi, one_mul, P₀, Q₀,
        Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, hP', hQ']
      constructor <;> ring

/-! ### 4. Maximal dilation extraction for any `InterlacingPair` -/

private theorem circleRoot_pow_nat (α : ℝ) (k : ℕ) :
    HGM.Blocks.circleRoot α ^ k = HGM.Blocks.circleRoot ((k : ℝ) * α) := by
  simp only [HGM.Blocks.circleRoot, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem circleRoot_add (α β : ℝ) :
    HGM.Blocks.circleRoot (α + β) = HGM.Blocks.circleRoot α * HGM.Blocks.circleRoot β := by
  simp only [HGM.Blocks.circleRoot, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem circleRoot_two_pi_mul_nat (t : ℕ) :
    HGM.Blocks.circleRoot ((t : ℝ) * (2 * Real.pi)) = 1 := by
  rw [← circleRoot_pow_nat]
  have h1 : HGM.Blocks.circleRoot (2 * Real.pi) = 1 := by
    simp only [HGM.Blocks.circleRoot, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  rw [h1, one_pow]

private theorem monic_and_deg_of_comp_X_pow {P₀ P : ℤ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hmon : P₀.Monic) (hcomp : P₀ = P.comp (X ^ k)) :
    P.Monic ∧ P.natDegree * k = P₀.natDegree := by
  have hdeg : P₀.natDegree = P.natDegree * k := by
    rw [hcomp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have hlc : P₀.leadingCoeff = P.leadingCoeff := by
    have hxk_mon : (X ^ k : ℤ[X]).Monic := Polynomial.monic_X_pow k
    have hlc1 : (P.comp (X ^ k)).leadingCoeff = P.leadingCoeff * ((X ^ k : ℤ[X]).leadingCoeff) ^ P.natDegree := by
      have hne : (X ^ k : ℤ[X]).natDegree ≠ 0 := by rw [Polynomial.natDegree_X_pow]; omega
      exact Polynomial.leadingCoeff_comp hne
    rw [hcomp, hlc1, hxk_mon.leadingCoeff, one_pow, mul_one]
  exact ⟨by rw [Polynomial.Monic, ← hlc]; exact hmon.leadingCoeff, hdeg.symm⟩

private theorem prod_X_sub_C_eq_of_roots {m : ℕ} (F : ℂ[X]) (z : Fin m → ℂ)
    (hmon : F.Monic) (hdeg : F.natDegree = m)
    (hinj : Function.Injective z) (hroot : ∀ i : Fin m, F.eval (z i) = 0) :
    F = ∏ i : Fin m, (X - C (z i)) := by
  have hdvd : (∏ i : Fin m, (X - C (z i))) ∣ F := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hij (hinj h)))
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  have hprod_mon : (∏ i : Fin m, (X - C (z i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
  have hprod_deg : (∏ i : Fin m, (X - C (z i))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))]
    simp
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_mon hmon hdvd (by omega)

set_option maxHeartbeats 400000 in
/-- Undoing a dilation `x ↦ x^k` (`k ≥ 1`) preserves `InterlacingPair`! -/
theorem interlacingPair_of_comp_X_pow {P₀ Q₀ P Q : ℤ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hint : InterlacingPair P₀ Q₀) (hP : P₀ = P.comp (X ^ k)) (hQ : Q₀ = Q.comp (X ^ k)) :
    InterlacingPair P Q ∧ P.natDegree * k = P₀.natDegree := by
  obtain ⟨M, hM1, hP₀_mon, hQ₀_mon, hP₀_deg, hQ₀_deg, θ, φ, hθ0, hθφ, hφ2π, hφθ, hQ₀_fac, hP₀_fac⟩ := hint
  obtain ⟨hP_mon, hP_deg_mul⟩ := monic_and_deg_of_comp_X_pow hk hP₀_mon hP
  obtain ⟨hQ_mon, hQ_deg_mul⟩ := monic_and_deg_of_comp_X_pow hk hQ₀_mon hQ
  set m := P.natDegree
  have hm_mul : m * k = M := by omega
  have hQ_deg : Q.natDegree = m := by
    have hkpos : 0 < k := by omega
    exact Nat.eq_of_mul_eq_mul_right hkpos (by omega)
  have hm1 : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    rw [this, zero_mul] at hm_mul; omega
  have hm_le_M : m ≤ M := by
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * k := Nat.mul_le_mul_left m hk
      _ = M := hm_mul
  have hθ_strict : StrictMono θ := fun i j hij => (hθφ i).trans (hφθ i j hij)
  have hφ_strict : StrictMono φ := fun i j hij => (hφθ i j hij).trans (hθφ j)
  have hθ_nonneg : ∀ i : Fin M, 0 ≤ θ i := fun i => by
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hipos
    · have : i = ⟨0, by omega⟩ := Fin.ext hi0.symm; rw [this, hθ0]
    · rw [← hθ0]; exact (hθ_strict (show (⟨0, by omega⟩ : Fin M) < i from hipos)).le
  have hθ_lt_2π : ∀ i : Fin M, θ i < 2 * Real.pi := fun i => (hθφ i).trans (hφ2π i)
  have hQ₀_comp : Q₀.map (Int.castRingHom ℂ) = (Q.map (Int.castRingHom ℂ)).comp (X ^ k) := by
    rw [hQ, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hP₀_comp : P₀.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).comp (X ^ k) := by
    rw [hP, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hQ_root_iff : ∀ α : ℝ, α ∈ Set.Ico 0 (2 * Real.pi) →
      ((Q₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot α) = 0 ↔ ∃ j : Fin M, θ j = α) := by
    intro α hα
    rw [hQ₀_fac, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨j, _, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      exact ⟨j, HGM.Blocks.circleRoot_injective_on ⟨hθ_nonneg j, hθ_lt_2π j⟩ hα hj.symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, Finset.mem_univ j, by simp⟩
  -- Key step: prove `φ ⟨m - 1, _⟩ < 2π / k`!
  have hφ_bound : φ ⟨m - 1, by omega⟩ < 2 * Real.pi / (k : ℝ) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.cast_one, div_one]; exact hφ2π _
    · let Δ : ℝ := 2 * Real.pi / (k : ℝ)
      have hkR_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hΔ_pos : 0 < Δ := div_pos (by positivity) hkR_pos
      have hkΔ : (k : ℝ) * Δ = 2 * Real.pi := mul_div_cancel₀ _ hkR_pos.ne'
      have hshift_root : ∀ (α : ℝ) (t : ℕ),
          (Q₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot α) = 0 →
          (Q₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot (α + (t : ℝ) * Δ)) = 0 := by
        intro α t hα
        rw [hQ₀_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hα ⊢
        rw [circleRoot_pow_nat, mul_add, ← mul_assoc, mul_comm (k : ℝ) (t : ℝ), mul_assoc, hkΔ,
          circleRoot_add, circleRoot_two_pi_mul_nat, mul_one, ← circleRoot_pow_nat]
        exact hα
      have hshift_sub_root : ∀ (α : ℝ) (t : ℕ),
          (Q₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot α) = 0 →
          (Q₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot (α - (t : ℝ) * Δ)) = 0 := by
        intro α t hα
        rw [hQ₀_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hα ⊢
        rw [circleRoot_pow_nat, mul_sub, ← mul_assoc, mul_comm (k : ℝ) (t : ℝ), mul_assoc, hkΔ]
        have hneg : HGM.Blocks.circleRoot ((k : ℝ) * α - (t : ℝ) * (2 * Real.pi)) =
            HGM.Blocks.circleRoot ((k : ℝ) * α) := by
          have hadd := circleRoot_add ((k : ℝ) * α - (t : ℝ) * (2 * Real.pi)) ((t : ℝ) * (2 * Real.pi))
          rw [sub_add_cancel, circleRoot_two_pi_mul_nat, mul_one] at hadd
          exact hadd.symm
        rw [hneg, ← circleRoot_pow_nat]; exact hα
      let S0 := Finset.univ.filter fun j : Fin M => θ j < Δ
      have hex_add : ∀ (j : Fin M) (t : Fin k), θ j < Δ → ∃ j' : Fin M, θ j' = θ j + (t.val : ℝ) * Δ := by
        intro j t hj
        have hmem : θ j + (t.val : ℝ) * Δ ∈ Set.Ico 0 (2 * Real.pi) := by
          constructor
          · exact add_nonneg (hθ_nonneg j) (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le)
          · have ht : ((t.val : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast t.isLt
            have h1 : ((t.val : ℝ) + 1) * Δ ≤ (k : ℝ) * Δ := mul_le_mul_of_nonneg_right ht hΔ_pos.le
            linarith
        refine (hQ_root_iff _ hmem).mp (hshift_root (θ j) t.val ?_)
        exact (hQ_root_iff (θ j) ⟨hθ_nonneg j, hθ_lt_2π j⟩).mpr ⟨j, rfl⟩
      have hex_sub : ∀ j : Fin M, ∃ (j₀ : Fin M) (t : Fin k), θ j₀ < Δ ∧ θ j = θ j₀ + (t.val : ℝ) * Δ := by
        intro j
        let tN : ℕ := ⌊θ j / Δ⌋₊
        have ht_le : (tN : ℝ) ≤ θ j / Δ := Nat.floor_le (div_nonneg (hθ_nonneg j) hΔ_pos.le)
        have ht_lt : θ j / Δ < (tN : ℝ) + 1 := Nat.lt_floor_add_one _
        have ht_k : tN < k := by
          have h1 : θ j / Δ < (k : ℝ) := by
            rw [div_lt_iff₀ hΔ_pos, hkΔ]; exact hθ_lt_2π j
          exact_mod_cast (ht_le.trans_lt h1)
        let α := θ j - (tN : ℝ) * Δ
        have hα_nn : 0 ≤ α := by
          have : (tN : ℝ) * Δ ≤ θ j := (le_div_iff₀ hΔ_pos).mp ht_le
          linarith
        have hα_lt : α < Δ := by
          have : θ j < ((tN : ℝ) + 1) * Δ := (div_lt_iff₀ hΔ_pos).mp ht_lt
          linarith
        have hα_2π : α < 2 * Real.pi := by
          have h1 : Δ ≤ 2 * Real.pi := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have := mul_le_mul_of_nonneg_right hk1 hΔ_pos.le
            linarith
          linarith
        obtain ⟨j₀, hj₀⟩ := (hQ_root_iff α ⟨hα_nn, hα_2π⟩).mp
          (hshift_sub_root (θ j) tN ((hQ_root_iff _ ⟨hθ_nonneg j, hθ_lt_2π j⟩).mpr ⟨j, rfl⟩))
        exact ⟨j₀, ⟨tN, ht_k⟩, hj₀.symm ▸ hα_lt, by dsimp [α] at hj₀; linarith⟩
      let f : {j : Fin M // j ∈ S0} × Fin k → Fin M := fun p =>
        Classical.choose (hex_add p.1.val p.2 (Finset.mem_filter.mp p.1.property).2)
      have hf_spec : ∀ p, θ (f p) = θ p.1.val + (p.2.val : ℝ) * Δ := fun p =>
        Classical.choose_spec (hex_add p.1.val p.2 (Finset.mem_filter.mp p.1.property).2)
      have hf_bij : Function.Bijective f := by
        constructor
        · rintro ⟨⟨j1, hj1⟩, t1⟩ ⟨⟨j2, hj2⟩, t2⟩ hEq
          have hsp1 := hf_spec (⟨j1, hj1⟩, t1)
          have hsp2 := hf_spec (⟨j2, hj2⟩, t2)
          rw [hEq] at hsp1
          have hθeq : θ j1 + (t1.val : ℝ) * Δ = θ j2 + (t2.val : ℝ) * Δ := hsp1.symm.trans hsp2
          have hj1_lt : θ j1 < Δ := (Finset.mem_filter.mp hj1).2
          have hj2_lt : θ j2 < Δ := (Finset.mem_filter.mp hj2).2
          have ht_eq : t1 = t2 := by
            apply Fin.ext
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (t1.val : ℝ) + 1 ≤ (t2.val : ℝ) := by exact_mod_cast hlt
              have := mul_le_mul_of_nonneg_right this hΔ_pos.le
              linarith [hθ_nonneg j2]
            · have : (t2.val : ℝ) + 1 ≤ (t1.val : ℝ) := by exact_mod_cast hgt
              have := mul_le_mul_of_nonneg_right this hΔ_pos.le
              linarith [hθ_nonneg j1]
          subst ht_eq
          have hj_eq : j1 = j2 := hθ_strict.injective (by linarith)
          exact Prod.ext (Subtype.ext hj_eq) rfl
        · intro j
          obtain ⟨j₀, t, hj₀, hθj⟩ := hex_sub j
          refine ⟨(⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩, t), ?_⟩
          apply hθ_strict.injective
          rw [hf_spec]; exact hθj.symm
      have hcard_mul : S0.card * k = M := by
        have h1 := Fintype.card_of_bijective hf_bij
        simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h1
        exact h1
      have hS0_card : S0.card = m := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by omega)
      have hm_lt_M : m < M := by
        calc m = m * 1 := (mul_one m).symm
          _ < m * k := Nat.mul_lt_mul_of_pos_left hk2 (by omega)
          _ = M := hm_mul
      have hΔ_root : ∃ jΔ : Fin M, θ jΔ = Δ := by
        have h := hex_add ⟨0, by omega⟩ ⟨1, hk2⟩ (by rw [hθ0]; exact hΔ_pos)
        simpa [hθ0] using h
      obtain ⟨jΔ, hjΔ⟩ := hΔ_root
      have hjΔ_eq : jΔ.val = S0.card := by
        have hset : S0 = Finset.univ.filter fun j : Fin M => j.val < jΔ.val := by
          ext j; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, ← hjΔ]
          exact ⟨fun h => hθ_strict.lt_iff_lt.mp h, fun h => hθ_strict h⟩
        rw [hset]
        have hbi : (Finset.univ.filter fun j : Fin M => j.val < jΔ.val).card = jΔ.val := by
          let g : Fin jΔ.val ≃ {j : Fin M // j.val < jΔ.val} :=
            { toFun := fun i => ⟨⟨i.val, lt_trans i.isLt jΔ.isLt⟩, i.isLt⟩
              invFun := fun j => ⟨j.val.val, j.property⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Fintype.card_subtype, ← Fintype.card_congr g, Fintype.card_fin]
        exact hbi.symm
      change φ ⟨m - 1, by omega⟩ < Δ
      rw [← hjΔ]
      exact hφθ ⟨m - 1, by omega⟩ jΔ (by change m - 1 < jΔ.val; omega)
  let θ' : Fin m → ℝ := fun i => (k : ℝ) * θ ⟨i.val, by omega⟩
  let φ' : Fin m → ℝ := fun i => (k : ℝ) * φ ⟨i.val, by omega⟩
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hθ'0 : θ' ⟨0, by omega⟩ = 0 := by simp [θ', hθ0]
  have hθ'φ' : ∀ i : Fin m, θ' i < φ' i := fun i => mul_lt_mul_of_pos_left (hθφ _) hkR_pos
  have hφ'2π : ∀ i : Fin m, φ' i < 2 * Real.pi := fun i => by
    have hle : φ ⟨i.val, by omega⟩ ≤ φ ⟨m - 1, by omega⟩ :=
      hφ_strict.monotone (by change i.val ≤ m - 1; omega)
    have hlt : φ ⟨i.val, by omega⟩ < 2 * Real.pi / (k : ℝ) := lt_of_le_of_lt hle hφ_bound
    exact (lt_div_iff₀' hkR_pos).mp hlt
  have hφ'θ' : ∀ i j : Fin m, i < j → φ' i < θ' j := fun i j hij =>
    mul_lt_mul_of_pos_left (hφθ _ _ hij) hkR_pos
  have hθ'_strict : StrictMono θ' := fun i j hij => (hθ'φ' i).trans (hφ'θ' i j hij)
  have hφ'_strict : StrictMono φ' := fun i j hij => (hφ'θ' i j hij).trans (hθ'φ' j)
  have hθ'_mem : ∀ i : Fin m, θ' i ∈ Set.Ico 0 (2 * Real.pi) := fun i =>
    ⟨mul_nonneg hkR_pos.le (hθ_nonneg _), (hθ'φ' i).trans (hφ'2π i)⟩
  have hφ'_mem : ∀ i : Fin m, φ' i ∈ Set.Ico 0 (2 * Real.pi) := fun i =>
    ⟨(hθ'_mem i).1.trans (hθ'φ' i).le, hφ'2π i⟩
  have hQ_fac : Q.map (Int.castRingHom ℂ) = ∏ i : Fin m, (X - C (HGM.Blocks.circleRoot (θ' i))) := by
    apply prod_X_sub_C_eq_of_roots
    · exact hQ_mon.map _
    · rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hQ_deg]
    · intro i j hij
      exact hθ'_strict.injective (HGM.Blocks.circleRoot_injective_on (hθ'_mem i) (hθ'_mem j) hij)
    · intro i
      have h0 : (Q₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot (θ ⟨i.val, by omega⟩)) = 0 := by
        rw [hQ₀_fac, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i.val, by omega⟩ : Fin M)) (by simp)
      rw [hQ₀_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, circleRoot_pow_nat] at h0
      exact h0
  have hP_fac : P.map (Int.castRingHom ℂ) = ∏ i : Fin m, (X - C (HGM.Blocks.circleRoot (φ' i))) := by
    apply prod_X_sub_C_eq_of_roots
    · exact hP_mon.map _
    · rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    · intro i j hij
      exact hφ'_strict.injective (HGM.Blocks.circleRoot_injective_on (hφ'_mem i) (hφ'_mem j) hij)
    · intro i
      have h0 : (P₀.map (Int.castRingHom ℂ)).eval (HGM.Blocks.circleRoot (φ ⟨i.val, by omega⟩)) = 0 := by
        rw [hP₀_fac, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i.val, by omega⟩ : Fin M)) (by simp)
      rw [hP₀_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, circleRoot_pow_nat] at h0
      exact h0
  exact ⟨⟨m, hm1, hP_mon, hQ_mon, rfl, hQ_deg, θ', φ', hθ'0, hθ'φ', hφ'2π, hφ'θ', hQ_fac, hP_fac⟩,
    hP_deg_mul⟩

/-- Strong induction on degree extracts the maximal dilation `ℓ ≥ 1` and primitive core `(P, Q)`. -/
theorem exists_primitive_dilation (P₀ Q₀ : ℤ[X]) (hint : InterlacingPair P₀ Q₀) :
    ∃ (ℓ : ℕ) (P Q : ℤ[X]), 1 ≤ ℓ ∧ PrimitiveInterlacingPair P Q ∧
      P₀ = P.comp (X ^ ℓ) ∧ Q₀ = Q.comp (X ^ ℓ) := by
  suffices h : ∀ n : ℕ, ∀ P₀ Q₀ : ℤ[X], P₀.natDegree = n → InterlacingPair P₀ Q₀ →
      ∃ (ℓ : ℕ) (P Q : ℤ[X]), 1 ≤ ℓ ∧ PrimitiveInterlacingPair P Q ∧
        P₀ = P.comp (X ^ ℓ) ∧ Q₀ = Q.comp (X ^ ℓ) from h P₀.natDegree P₀ Q₀ rfl hint
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P₀ Q₀ hdeg hint
    by_cases hprim : ∀ (k : ℕ), 2 ≤ k → ¬ ∃ (P' Q' : ℤ[X]), P₀ = P'.comp (X ^ k) ∧ Q₀ = Q'.comp (X ^ k)
    · refine ⟨1, P₀, Q₀, le_rfl, ⟨hint, hprim⟩, ?_, ?_⟩ <;> simp
    · push_neg at hprim
      obtain ⟨k, hk2, P', Q', hP', hQ'⟩ := hprim
      obtain ⟨hint', hdeg_mul⟩ := interlacingPair_of_comp_X_pow (by omega : 1 ≤ k) hint hP' hQ'
      obtain ⟨m, hm1, _, _, hP₀_m, _⟩ := hint
      have hlt : P'.natDegree < n := by nlinarith
      obtain ⟨ℓ', P, Q, hℓ'1, hP_prim, hP_eq, hQ_eq⟩ := ih P'.natDegree hlt P' Q' rfl hint'
      refine ⟨ℓ' * k, P, Q, by nlinarith, hP_prim, ?_, ?_⟩
      · rw [hP', hP_eq, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]
      · rw [hQ', hQ_eq, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]

/-! ### 5. Exact degree lemma for `seedPolyPair` and final Classification Bridge -/

private theorem checkSporadicSeedDegrees :
    allSporadicSeeds.all (fun s =>
      let check1 (neg : Bool) : Bool :=
        let (pO, _) := s.orders neg
        let pL := listProd (pO.map cycList)
        (pL.length == s.rank + 1) && (pL.getD s.rank 0 == 1)
      check1 false && check1 true) = true := by
  decide +kernel

private theorem polyOfList_coeff_eq_getD : ∀ (L : List ℤ) (k : ℕ), (polyOfList L).coeff k = L.getD k 0
  | [], _ => by simp [polyOfList]
  | a :: as, 0 => by simp [polyOfList]
  | a :: as, k + 1 => by
    simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, List.getD_cons_succ]
    exact polyOfList_coeff_eq_getD as k

private theorem polyOfList_natDegree_eq_of_last_one {L : List ℤ} {m : ℕ}
    (hlen : L.length = m + 1) (hlast : L.getD m 0 = 1) :
    (polyOfList L).natDegree = m := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [polyOfList_coeff_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [polyOfList_coeff_eq_getD, hlast]; norm_num)

private theorem preSignPair_fst_natDegree (m : ℕ) {P Q : ℤ[X]}
    (hP : P.natDegree = m) (hQ : Q.natDegree = m) :
    (preSignPair m P Q).1.natDegree = m := by
  have hcomp : ∀ (sgn : ℤ) (R : ℤ[X]), sgn ≠ 0 → (C sgn * R.comp (-X)).natDegree = R.natDegree := by
    intro sgn R hsgn
    rw [Polynomial.natDegree_C_mul hsgn, Polynomial.natDegree_comp, Polynomial.natDegree_neg,
      Polynomial.natDegree_X, mul_one]
  dsimp only [preSignPair]
  set sgn : ℤ := if Even m then 1 else -1
  have hsgn : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
  by_cases h : (C sgn * P.comp (-X)).eval 1 = 0
  · rw [if_pos h]; exact (hcomp sgn Q hsgn).trans hQ
  · rw [if_neg h]; exact (hcomp sgn P hsgn).trans hP

/-- Every admissible generic or sporadic seed has exact degree equal to its rank. -/
theorem seedPolyPair_fst_natDegree (s : GenericSeed ⊕ SporadicSeed) (neg : Bool)
    (hadm : match s with | .inl g => g.Admissible | .inr _ => True) :
    (seedPolyPair s neg).1.natDegree =
      match s with
      | .inl (.A m _) => m
      | .inl (.D m _) => m
      | .inr sp => sp.rank := by
  cases s with
  | inl g =>
    cases g with
    | A m j =>
      obtain ⟨hm1, hj1, h2j, _⟩ := hadm
      have hP_deg : (geomSum (m + 1)).natDegree = m := by
        rw [geomSum_eq_blockGeomSum]
        have := (blockGeomSum_natDegree_and_monic (ℓ := 1) (k := m + 1) (by omega) (by omega)).1
        simpa using this
      have hQ_deg : ((X ^ j - 1) * geomSum (m + 1 - j)).natDegree = m := by
        have hm1 : (X ^ j - 1 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
        have hd1 : (X ^ j - 1 : ℤ[X]).natDegree = j := Polynomial.natDegree_X_pow_sub_C
        have hbg := blockGeomSum_natDegree_and_monic (ℓ := 1) (k := m + 1 - j) (by omega) (by omega)
        rw [geomSum_eq_blockGeomSum, hm1.natDegree_mul hbg.2, hd1, hbg.1]; omega
      cases neg
      · simpa [seedPolyPair, GenericSeed.rawPair] using hP_deg
      · exact preSignPair_fst_natDegree m hP_deg hQ_deg
    | D m j =>
      obtain ⟨hm3, hj1, hjm, _⟩ := hadm
      have hP_deg : (X ^ m + 1 : ℤ[X]).natDegree = m := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := m) (r := (1 : ℤ)))
      have hQ_deg : ((X ^ j - 1) * (X ^ (m - j) + 1) : ℤ[X]).natDegree = m := by
        have hm1 : (X ^ j - 1 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
        have hm2 : (X ^ (m - j) + 1 : ℤ[X]).Monic := by
          simpa using (Polynomial.monic_X_pow_add_C (1 : ℤ) (by omega : m - j ≠ 0))
        have hd1 : (X ^ j - 1 : ℤ[X]).natDegree = j := Polynomial.natDegree_X_pow_sub_C
        have hd2 : (X ^ (m - j) + 1 : ℤ[X]).natDegree = m - j := by
          simpa using (Polynomial.natDegree_X_pow_add_C (n := m - j) (r := (1 : ℤ)))
        rw [hm1.natDegree_mul hm2, hd1, hd2]; omega
      cases neg
      · simpa [seedPolyPair, GenericSeed.rawPair] using hP_deg
      · exact preSignPair_fst_natDegree m hP_deg hQ_deg
  | inr sp =>
    have hmem : sp ∈ allSporadicSeeds := by cases sp <;> decide
    have hall := List.all_eq_true.mp checkSporadicSeedDegrees sp hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    dsimp only [seedPolyPair]
    cases neg
    · exact polyOfList_natDegree_eq_of_last_one hall.1.1 hall.1.2
    · exact polyOfList_natDegree_eq_of_last_one hall.2.1 hall.2.2

/-- **Theorem 2.5(a) (`thm:classification`, Classification Bridge)**:
Given the faithful `[MS13, Theorem 1.1]` interface `hMS : McKeeSmythExhaustive`, EVERY integral
Lorentzian unit-circle triple `T : HGM.Triple` of dimension `T.d ≥ 5` is realized by an
admissible `o : FiniteCoreOrigin` (`RealizesOrigin o T`). -/
theorem classify_lorentzian_of_MS (hMS : McKeeSmythExhaustive)
    (T : HGM.Triple) (P Q : ℤ[X])
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd5 : 5 ≤ T.d)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    ∃ o : FiniteCoreOrigin, o.Admissible ∧ RealizesOrigin o T := by
  obtain ⟨s, B, rfl⟩ := lorentzian_exists_angleBlock T hLor huc (by omega)
  have hs2 : 2 ≤ s := by
    have : B.toTriple.d = 2 * s + 1 := B.toTriple_dim
    omega
  obtain ⟨P₀, Q₀, surg, hint, hpar, hdeg_rel, hsurg⟩ := angleBlock_undo_surgery hs2 B P Q hP hQ
  obtain ⟨ℓ, P₁, Q₁, hℓ1, hprim, hP₀_eq, hQ₀_eq⟩ := exists_primitive_dilation P₀ Q₀ hint
  obtain ⟨seed, negSign, hseed_adm, hseed_eq⟩ := hMS P₁ Q₁ hprim
  have hP₁_eq : P₁ = (seedPolyPair seed negSign).1 := congrArg Prod.fst hseed_eq
  have hQ₁_eq : Q₁ = (seedPolyPair seed negSign).2 := congrArg Prod.snd hseed_eq
  let o : FiniteCoreOrigin := ⟨seed, negSign, ℓ, surg⟩
  have hP₀_deg : P₀.natDegree = o.coreRank := by
    rw [hP₀_eq, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hP₁_eq,
      seedPolyPair_fst_natDegree seed negSign hseed_adm]
    dsimp only [FiniteCoreOrigin.coreRank, o]
    cases seed with
    | inl g => cases g <;> rfl
    | inr sp => rfl
  have ho_deg : o.degree = B.toTriple.d := by
    cases hsu : surg <;> simp only [hsu] at hdeg_rel <;>
      simp only [FiniteCoreOrigin.degree, o, hsu] <;>
      have hc : o.coreRank = P₀.natDegree := hP₀_deg.symm <;>
      simp only [o, hsu] at hc <;> omega
  have ho_adm : o.Admissible := by
    refine ⟨hseed_adm, hℓ1, ?_, by omega⟩
    cases hsu : surg <;> simp only [hsu] at hpar <;>
      simp only [o, hsu] <;>
      have hc : o.coreRank = P₀.natDegree := hP₀_deg.symm <;>
      simp only [o, hsu] at hc <;> rwa [hc]
  have ho_real : RealizesOrigin o B.toTriple := by
    have hdil : o.dilatedPair = (P₀, Q₀) := by
      dsimp only [FiniteCoreOrigin.dilatedPair, o]
      rw [← hP₁_eq, ← hQ₁_eq, hP₀_eq, hQ₀_eq]
    dsimp only [RealizesOrigin]
    rw [hdil]
    exact hsurg
  exact ⟨o, ho_adm, ho_real⟩

/-- **Unconditional Theorem 2.5(a) (`classify_lorentzian`)**: Every integral Lorentzian
unit-circle triple `T : HGM.Triple` of dimension `T.d ≥ 5` is realized by an admissible
`o : FiniteCoreOrigin` (`RealizesOrigin o T`), with `McKeeSmythExhaustive` discharged
unconditionally by `HGM.Lorentzian.McKeeSmyth.mcKeeSmythExhaustive_proved`. -/
theorem classify_lorentzian
    (T : HGM.Triple) (P Q : ℤ[X])
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd5 : 5 ≤ T.d)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    ∃ o : FiniteCoreOrigin, o.Admissible ∧ RealizesOrigin o T :=
  classify_lorentzian_of_MS McKeeSmyth.mcKeeSmythExhaustive_proved T P Q hLor huc hd5 hP hQ

end HGM.Lorentzian.ClassificationBridge
