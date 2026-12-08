import HGM.Lorentzian.Classification.CyclotomicTable
import HGM.Lorentzian.Separators.SeparatingHyperplanes
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Part II, Section 9.4: Canonical Light-Cone Separator Certificates (Lemma 9.6)

This module formalizes **Lemma 9.6 (`lem:separator-cert`)** of Part II unconditionally:
- `hasLorentzSignature_of_upperTriangular`: Sylvester signature `(1, d - 1)` from an upper-triangular
  integer congruence matrix `S` (`Sᵀ G_orb S = diag(d₀, ..., d_{d-1})` with `d₀ > 0`, `d_i < 0`),
  eliminating the need for an explicit inverse matrix `S⁻¹`.
- `orderOf_X_eq_of_listCert`: exact order `orderOf T.system.X = M` from integer polynomial
  divisibility certificates `delta * Q_M = X^M - 1` and `Φ_M * R_M = delta`.
- `separator_cert_finite`: exact integer certificate checker for finite-order separators (`κ₁ = 3, κ₂ = 1`),
  certifying `T.Lorentzian`, nonnegativity of `coeff m (separatingSeries T)` for `m ≤ M - 3`,
  projective free product `ℤ/2ℤ * ℤ/Mℤ`, Zariski density, and thinness.
- `separator_cert_infinite`: exact integer period-`P` quadratic residue checker for infinite-order
  separators (`κ₁ = κ₂ = 3`), certifying `T.Lorentzian`, nonnegativity of `coeff m (separatingSeries T)`
  for all `m : ℕ`, projective free product `ℤ/2ℤ * ℤ`, Zariski density, and thinness.
- `dual_transfer_cyc`: transfers `Lorentzian`, Zariski density, and `Thin` across spectral duality
  `T₁ = T₂^∨` (used for `A1.1.1.3.8_B2.2.2.14`).
-/

noncomputable section

open Polynomial HGM.PingPong HGM.Core.HoroballCusp HGM.Lorentzian.OrbitBridge HGM.Lorentzian.CyclotomicTable

namespace HGM.Lorentzian.SeparatorCert

/-! ### 1. List-to-vector and coefficient bridges -/

theorem polyOfList_coeff (as : List ℤ) (k : ℕ) : (polyOfList as).coeff k = listCoeff as k := by
  induction as generalizing k with
  | nil => simp [polyOfList, listCoeff]
  | cons a as ih =>
    cases k with
    | zero => simp [polyOfList, listCoeff]
    | succ k =>
      simp only [polyOfList, listCoeff, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]

theorem polyOfList_natDegree_lt_of_length_le {as : List ℤ} {n : ℕ} (h : as.length ≤ n)
    (k : ℕ) (hk : n ≤ k) : (polyOfList as).coeff k = 0 := by
  rw [polyOfList_coeff]
  induction as generalizing k n with
  | nil => rfl
  | cons a as ih =>
    cases k with
    | zero => simp at h; omega
    | succ k =>
      cases n with
      | zero => simp at h
      | succ n =>
        exact ih (by simp at h; omega) k (by omega)

/-- View an ascending integer coefficient list as a `Fin n → ℤ` vector (zero-padded). -/
def vecOfList (as : List ℤ) (n : ℕ) : Fin n → ℤ :=
  fun i => listCoeff as i.val

theorem polyOfVec_vecOfList {as : List ℤ} {n : ℕ} (h : as.length ≤ n + 1) :
    polyOfVec (vecOfList as (n + 1)) = polyOfList as := by
  ext k
  rw [polyOfList_coeff]
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [vecOfList]
    · intro i _ hne
      have : k ≠ i.val := fun heq => hne (Fin.ext heq.symm)
      simp [this]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have h0 : listCoeff as k = 0 := by
      rw [← polyOfList_coeff]
      exact polyOfList_natDegree_lt_of_length_le h k (by omega)
    rw [h0]
    apply Finset.sum_eq_zero; intro i _
    have : k ≠ i.val := by omega
    simp [this]

/-- `1 - t^P` as an ascending `List ℤ` (`P ≥ 1`). -/
def oneSubXPow (P : ℕ) : List ℤ :=
  match P with
  | 0 => []
  | k + 1 => (1 : ℤ) :: (List.replicate k (0 : ℤ) ++ [-1])

theorem polyOfList_oneSubXPow {P : ℕ} (hP : 0 < P) :
    polyOfList (oneSubXPow P) = 1 - X ^ P := by
  have hneg : listNeg (xPowSubOne P) = oneSubXPow P := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
    simp [xPowSubOne, oneSubXPow, listNeg, List.map_append, List.map_replicate]
  rw [← hneg, polyOfList_listNeg, polyOfList_xPowSubOne hP]; ring

/-- Decidable check for the orbit-moment recurrence `∑_{j=0}^k δ_j q_{k-j} = δ_k + (-f(-t))_k`. -/
def checkMomentRec {m : ℕ} (delta negF : List ℤ) (q_vec : Fin (m + 1) → ℤ) : Bool :=
  (List.finRange (m + 1)).all fun k =>
    let lhs := ((List.range (k.val + 1)).map fun j =>
      listCoeff delta j * q_vec ⟨k.val - j, by omega⟩).sum
    lhs == listCoeff delta k.val + listCoeff negF k.val

theorem checkMomentRec_sound {m : ℕ} {delta negF : List ℤ} {q_vec : Fin (m + 1) → ℤ}
    (h : checkMomentRec delta negF q_vec = true) (k : Fin (m + 1)) :
    (∑ j : Fin (k.val + 1), listCoeff delta j.val * q_vec ⟨k.val - j.val, by omega⟩) =
      listCoeff delta k.val + listCoeff negF k.val := by
  simp only [checkMomentRec, List.all_eq_true, beq_iff_eq] at h
  have hk := h k (List.mem_finRange k)
  rw [← hk, Fin.sum_univ_eq_sum_range (fun j => listCoeff delta j * q_vec ⟨k.val - j, by omega⟩)]
  have hsum : ∀ n (f : ℕ → ℤ), (∑ j ∈ Finset.range n, f j) = ((List.range n).map f).sum := by
    intro n f; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]
  exact hsum (k.val + 1) (fun j => listCoeff delta j * q_vec ⟨k.val - j, by omega⟩)

/-- Decidable check that an upper-triangular integer matrix `S` diagonalizes `orbGramMat q_vec`
to `diag(d)` with `d 0 > 0`, `d (j+1) < 0`, and nonzero diagonal of `S`. -/
def checkUpperSylvester {m : ℕ} (q_vec : Fin (m + 1) → ℤ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (d : Fin (m + 1) → ℤ) : Bool :=
  decide (0 < d 0) &&
  (List.finRange m).all (fun j => decide (d j.succ < 0)) &&
  (List.finRange (m + 1)).all (fun i => decide (S i i ≠ 0)) &&
  (List.finRange (m + 1)).all (fun i =>
    (List.finRange (m + 1)).all fun j =>
      (!decide (j < i) || decide (S i j == 0)) &&
      decide (intMatMul (intMatMul S.transpose (orbGramMat q_vec)) S i j == if i = j then d i else 0))

theorem checkUpperSylvester_sound {m : ℕ} {q_vec : Fin (m + 1) → ℤ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {d : Fin (m + 1) → ℤ}
    (h : checkUpperSylvester q_vec S d = true) :
    0 < d 0 ∧ (∀ j : Fin m, d j.succ < 0) ∧ (∀ i : Fin (m + 1), S i i ≠ 0) ∧
    (∀ i j : Fin (m + 1), j < i → S i j = 0) ∧
    (∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose (orbGramMat q_vec)) S i j = if i = j then d i else 0) := by
  simp only [checkUpperSylvester, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hd0, hdneg⟩, hdiag⟩, hmat⟩
  refine ⟨hd0, fun j => hdneg j (List.mem_finRange j), fun i => hdiag i (List.mem_finRange i),
    fun i j hji => ?_, fun i j => ?_⟩
  · have hij := (hmat i (List.mem_finRange i) j (List.mem_finRange j)).1
    rcases hij with hnot | h0
    · exact (hnot hji).elim
    · exact h0
  · exact (hmat i (List.mem_finRange i) j (List.mem_finRange j)).2

/-! ### 2. Upper-triangular Sylvester signature criterion -/

/-- Upper-triangular integer Sylvester congruence certifying `T.HasLorentzSignature 1` without
needing an explicit inverse matrix `S⁻¹`. -/
theorem hasLorentzSignature_of_upperTriangular {m : ℕ} (T : HGM.Triple)
    (hodd : Odd T.d) (hd : T.d = m + 1)
    (delta_list negF_list : List ℤ)
    (hdl : delta_list.length ≤ m + 2) (hnl : negF_list.length ≤ m + 2)
    (hΔ : (polyOfList delta_list).map (Int.castRingHom ℝ) = T.delta)
    (hN : (polyOfList negF_list).map (Int.castRingHom ℝ) = -(T.f.comp (-X)))
    (q_vec : Fin (m + 1) → ℤ)
    (hd0 : listCoeff delta_list 0 = 1)
    (hrec : ∀ k : Fin (m + 1),
      (∑ j : Fin (k.val + 1), listCoeff delta_list j.val * q_vec ⟨k.val - j.val, by omega⟩) =
        listCoeff delta_list k.val + listCoeff negF_list k.val)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hup : ∀ i j : Fin (m + 1), j < i → S i j = 0)
    (hdiag : ∀ i : Fin (m + 1), S i i ≠ 0)
    (d : Fin (m + 1) → ℤ) (hd_pos : 0 < d 0) (hd_neg : ∀ j : Fin m, d j.succ < 0)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose (orbGramMat q_vec)) S i j = if i = j then d i else 0) :
    T.HasLorentzSignature 1 := by
  have hΔv : (polyOfVec (vecOfList delta_list (m + 2))).map (Int.castRingHom ℝ) = T.delta := by
    rw [polyOfVec_vecOfList hdl]; exact hΔ
  have hNv : (polyOfVec (vecOfList negF_list (m + 2))).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    rw [polyOfVec_vecOfList hnl]; exact hN
  have hq_val := orbit_moments_eq T hodd hd (vecOfList delta_list (m + 2))
    (vecOfList negF_list (m + 2)) q_vec hΔv hNv hd0 hrec
  let eOrb : Module.Basis (Fin (m + 1)) ℝ T.ModelSpace :=
    (HGM.Lorentzian.orbitBasis T).reindex (finCongr hd)
  have heOrb_apply : ∀ i : Fin (m + 1), eOrb i = (T.system.X ^ i.val) T.e := by
    intro i; simp [eOrb, HGM.Lorentzian.orbitBasis]
  have hGramR : ∀ i j : Fin (m + 1),
      T.orthogonalForm (eOrb i) (eOrb j) = (orbGramMat q_vec i j : ℝ) := by
    intro i j; rw [heOrb_apply, heOrb_apply]
    rcases le_or_gt i.val j.val with hij | hji
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (j.val - i.val)) T.e) := by
        have hpow : (T.system.X ^ j.val) T.e = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (j.val - i.val) (by omega)]
      simp only [orbGramMat, Matrix.of_apply]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [HGM.Lorentzian.orthogonalForm_symm T hodd]
        have hpow : (T.system.X ^ i.val) T.e = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (i.val - j.val) (by omega)]
      simp only [orbGramMat, Matrix.of_apply]
      congr 2; exact Fin.ext (by dsimp only; omega)
  let SR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := S.map (Int.castRingHom ℝ)
  let GR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (orbGramMat q_vec).map (Int.castRingHom ℝ)
  have hSR_tri : SR.BlockTriangular id := fun i j hji => by
    simp only [SR, Matrix.map_apply, Int.coe_castRingHom, hup i j hji, Int.cast_zero]
  have hSR_det : SR.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular hSR_tri, Finset.prod_ne_zero_iff]
    intro i _
    simp only [SR, Matrix.map_apply, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr (hdiag i)
  have hSR_unit : IsUnit SR.det := isUnit_iff_ne_zero.mpr hSR_det
  let SinvR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := SR⁻¹
  have hSSinv : SR * SinvR = 1 := Matrix.mul_nonsing_inv SR hSR_unit
  have hSylR : SR.transpose * GR * SR = Matrix.diagonal (fun i => (d i : ℝ)) := by
    have hZ : S.transpose * orbGramMat q_vec * S = Matrix.diagonal d := by
      ext i j; have h := hSyl i j
      rw [intMatMul_eq_mul, intMatMul_eq_mul] at h
      simpa [Matrix.diagonal_apply] using h
    dsimp only [SR, GR]
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hZ]
    ext i j; simp [Matrix.diagonal_apply]
  have hG_eq : GR = SinvR.transpose * Matrix.diagonal (fun i => (d i : ℝ)) * SinvR := by
    calc GR = (SinvR.transpose * SR.transpose) * GR * (SR * SinvR) := by
          rw [← Matrix.transpose_mul, hSSinv, Matrix.transpose_one, one_mul, mul_one]
      _ = SinvR.transpose * (SR.transpose * GR * SR) * SinvR := by simp only [Matrix.mul_assoc]
      _ = SinvR.transpose * Matrix.diagonal (fun i => (d i : ℝ)) * SinvR := by rw [hSylR]
  let coords : T.ModelSpace →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    (Matrix.mulVecLin SinvR).comp eOrb.equivFun.toLinearMap
  let ι : T.ModelSpace →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun v =>
        (Real.sqrt (d 0 : ℝ) * coords v 0,
         (EuclideanSpace.equiv (Fin m) ℝ).symm fun j =>
           Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ)
      map_add' := fun u v => by ext <;> simp [map_add, mul_add]
      map_smul' := fun r u => by ext <;> (simp [map_smul]; ring) }
  apply HGM.Lorentzian.hasLorentzSignature_of_lorentz_embedding T hodd ι
  intro u v
  have hpair : HGM.Lorentz.pairing (ι u) (ι v) =
      (d 0 : ℝ) * (coords u 0 * coords v 0) +
        ∑ j : Fin m, (d j.succ : ℝ) * (coords u j.succ * coords v j.succ) := by
    simp only [HGM.Lorentz.pairing, ι, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change (Real.sqrt (d 0 : ℝ) * coords u 0) * (Real.sqrt (d 0 : ℝ) * coords v 0) -
        (∑ j : Fin m,
          (Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ) *
            (Real.sqrt (-(d j.succ : ℝ)) * coords u j.succ)) = _
    have hd0_nonneg : (0 : ℝ) ≤ (d 0 : ℝ) := by exact_mod_cast hd_pos.le
    have h0 : (Real.sqrt (d 0 : ℝ) * coords u 0) * (Real.sqrt (d 0 : ℝ) * coords v 0) =
        (d 0 : ℝ) * (coords u 0 * coords v 0) := by
      calc (Real.sqrt (d 0 : ℝ) * coords u 0) * (Real.sqrt (d 0 : ℝ) * coords v 0)
          = (Real.sqrt (d 0 : ℝ) * Real.sqrt (d 0 : ℝ)) * (coords u 0 * coords v 0) := by ring
        _ = (d 0 : ℝ) * (coords u 0 * coords v 0) := by rw [Real.mul_self_sqrt hd0_nonneg]
    have hsum : (∑ j : Fin m,
        (Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ) *
          (Real.sqrt (-(d j.succ : ℝ)) * coords u j.succ)) =
        -(∑ j : Fin m, (d j.succ : ℝ) * (coords u j.succ * coords v j.succ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      have hdj_nonneg : (0 : ℝ) ≤ -(d j.succ : ℝ) := by
        have : (d j.succ : ℝ) < 0 := by exact_mod_cast hd_neg j
        linarith
      calc (Real.sqrt (-(d j.succ : ℝ)) * coords v j.succ) *
              (Real.sqrt (-(d j.succ : ℝ)) * coords u j.succ)
          = (Real.sqrt (-(d j.succ : ℝ)) * Real.sqrt (-(d j.succ : ℝ))) *
              (coords u j.succ * coords v j.succ) := by ring
        _ = (-(d j.succ : ℝ)) * (coords u j.succ * coords v j.succ) := by
            rw [Real.mul_self_sqrt hdj_nonneg]
        _ = -((d j.succ : ℝ) * (coords u j.succ * coords v j.succ)) := by ring
    rw [h0, hsum]; ring
  rw [hpair, ← Fin.sum_univ_succ (f := fun i : Fin (m + 1) => (d i : ℝ) * (coords u i * coords v i))]
  have hQ_repr : T.orthogonalForm u v =
      (eOrb.equivFun u) ⬝ᵥ GR.mulVec (eOrb.equivFun v) := by
    have hu : u = ∑ i : Fin (m + 1), eOrb.equivFun u i • eOrb i := (eOrb.sum_repr u).symm
    have hv : v = ∑ j : Fin (m + 1), eOrb.equivFun v j • eOrb j := (eOrb.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hGramR,
      dotProduct, Matrix.mulVec, GR, Matrix.map_apply, eq_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hQ_repr, hG_eq]
  have hcalc : (eOrb.equivFun u) ⬝ᵥ
        (SinvR.transpose * Matrix.diagonal (fun i => (d i : ℝ)) * SinvR).mulVec (eOrb.equivFun v) =
      (coords u) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℝ))).mulVec (coords v) := by
    change (eOrb.equivFun u) ⬝ᵥ _ = (SinvR.mulVec (eOrb.equivFun u)) ⬝ᵥ
        (Matrix.diagonal (fun i => (d i : ℝ))).mulVec (SinvR.mulVec (eOrb.equivFun v))
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hcalc]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl; intro i _; ring

/-! ### 3. Exact finite-order calculator from list divisibility certificates -/

theorem orderOf_X_eq_of_listCert (T : HGM.Triple) (hodd : Odd T.d) (M : ℕ) (hM : 0 < M)
    (htab : isTableOrder M = true)
    (delta_list Q_list R_list : List ℤ)
    (hΔ : (polyOfList delta_list).map (Int.castRingHom ℝ) = T.delta)
    (hQ : listEq (listMul delta_list Q_list) (xPowSubOne M) = true)
    (hR : listEq (listMul (cycList M) R_list) delta_list = true) :
    orderOf T.system.X = M := by
  have hdvd : T.delta ∣ (X ^ M - 1 : ℝ[X]) := by
    have hZ : polyOfList delta_list * polyOfList Q_list = X ^ M - 1 := by
      rw [← polyOfList_listMul, polyOfList_eq_of_listEq hQ, polyOfList_xPowSubOne hM]
    refine ⟨(polyOfList Q_list).map (Int.castRingHom ℝ), ?_⟩
    rw [← hΔ, ← Polynomial.map_mul, hZ]
    simp [Polynomial.map_sub, Polynomial.map_pow]
  have hroot : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) T.delta = 0 := by
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
    have hprim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
    have hcyc_root : (Polynomial.cyclotomic M ℂ).eval ζ = 0 :=
      (Polynomial.isRoot_cyclotomic_iff_charZero hM).mpr hprim
    have hZ : Polynomial.cyclotomic M ℤ * polyOfList R_list = polyOfList delta_list := by
      rw [cyclotomic_table_int htab, ← polyOfList_listMul, polyOfList_eq_of_listEq hR]
    have hR_eq : (Polynomial.cyclotomic M ℤ).map (Int.castRingHom ℝ) *
        (polyOfList R_list).map (Int.castRingHom ℝ) = T.delta := by
      rw [← Polynomial.map_mul, hZ, hΔ]
    rw [← hR_eq, map_mul]
    have hzero : Polynomial.aeval ζ ((Polynomial.cyclotomic M ℤ).map (Int.castRingHom ℝ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hmap : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
        ext; simp
      rw [hmap, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
      exact hcyc_root
    rw [hzero, zero_mul]
  exact orderOf_X_eq_of_root T hodd M hM hdvd hroot

/-! ### 4. Spectral duality transfer for arbitrary cyclotomic triples -/

private theorem thin_congr_loc {T1 T2 : HGM.Triple} {p1 q1 p2 q2 : ℤ[X]}
    (hT : T1 = T2) (hp : p1 = p2) (hq : q1 = q2)
    (hp1 : p1.map (Int.castRingHom ℝ) = T1.p.poly)
    (hq1 : q1.map (Int.castRingHom ℝ) = T1.q.poly)
    (hp2 : p2.map (Int.castRingHom ℝ) = T2.p.poly)
    (hq2 : q2.map (Int.castRingHom ℝ) = T2.q.poly) :
    HGM.CompanionCoordinates.Thin T1 p1 q1 hp1 hq1 ↔
      HGM.CompanionCoordinates.Thin T2 p2 q2 hp2 hq2 := by
  subst hT; subst hp; subst hq; rfl

theorem dual_transfer_general (T1 T2 : HGM.Triple)
    (ha2 : T2.Admissible) (hodd : Odd T2.d) (hd : T1.d = T2.d)
    (p1 q1 p2 q2 : ℤ[X])
    (hp1 : p1.map (Int.castRingHom ℝ) = T1.p.poly)
    (hq1 : q1.map (Int.castRingHom ℝ) = T1.q.poly)
    (hp2 : p2.map (Int.castRingHom ℝ) = T2.p.poly)
    (hq2 : q2.map (Int.castRingHom ℝ) = T2.q.poly)
    (hpZ : p1 = q2.comp (-X)) (hqZ : q1 = p2.comp (-X)) :
    (T2.Lorentzian → T1.Lorentzian) ∧
    (2 < |T2.traceDifference| →
      HGM.Zariski.linearClosure T1.modelComplexBasis T1.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T1.complexQ) ∧
    (HGM.CompanionCoordinates.Thin T2 p2 q2 hp2 hq2 →
      HGM.CompanionCoordinates.Thin T1 p1 q1 hp1 hq1) := by
  have hTeq : T1 = T2.dual ha2 := by
    apply HGM.Triple.ext
    · apply HGM.CorePoly.ext
      rw [← hp1, hpZ, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, hq2]; rfl
    · apply HGM.CorePoly.ext
      rw [← hq1, hqZ, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, hp2]; rfl
    · exact hd
  refine ⟨fun hL => hTeq ▸ (dual_lorentzian_iff T2 ha2 hodd).mpr hL, fun hδ => ?_, fun hthin => ?_⟩
  · have hδ1 : 2 < |T1.traceDifference| := by
      rw [hTeq, dual_traceDifference T2 ha2 hodd]; exact hδ
    exact zariski_dense_of_abs_delta_gt_two T1 (hd ▸ hodd) hδ1
  · have hthin_d := (T2.dual_thin_iff ha2 p2 q2 hp2 hq2).mp hthin
    exact (thin_congr_loc hTeq.symm hpZ.symm hqZ.symm
      (T2.dual_p_map_int ha2 q2 hq2) (T2.dual_q_map_int ha2 p2 hp2) hp1 hq1).mp hthin_d

theorem dual_transfer_cyc
    (mp1 mq1 mp2 mq2 : List ℕ) (d : ℕ)
    (hp1 : ∀ m ∈ mp1, 3 ≤ m) (hq1 : ∀ m ∈ mq1, 3 ≤ m) (hd1 : ∀ m ∈ mp1, m ∉ mq1)
    (hdp1 : (mp1.map Nat.totient).sum < d) (hdq1 : (mq1.map Nat.totient).sum < d)
    (hp2 : ∀ m ∈ mp2, 3 ≤ m) (hq2 : ∀ m ∈ mq2, 3 ≤ m) (hd2 : ∀ m ∈ mp2, m ∉ mq2)
    (hdp2 : (mp2.map Nat.totient).sum < d) (hdq2 : (mq2.map Nat.totient).sum < d)
    (hodd : Odd d)
    (htp1 : ∀ m ∈ mp1, isTableOrder m = true) (htq1 : ∀ m ∈ mq1, isTableOrder m = true)
    (htp2 : ∀ m ∈ mp2, isTableOrder m = true) (htq2 : ∀ m ∈ mq2, isTableOrder m = true)
    (hp_dual : listEq (listProd (mp1.map cycList)) (listCompNeg (listProd (mq2.map cycList))) = true)
    (hq_dual : listEq (listProd (mq1.map cycList)) (listCompNeg (listProd (mp2.map cycList))) = true) :
    let T1 := mkCycTriple mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1
    let T2 := mkCycTriple mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2
    (T2.Lorentzian → T1.Lorentzian) ∧
    (2 < |T2.traceDifference| →
      HGM.Zariski.linearClosure T1.modelComplexBasis T1.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T1.complexQ) ∧
    (HGM.CompanionCoordinates.Thin T2 (cycProdZ mp2) (cycProdZ mq2)
        (mkCycTriple_p_map mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2)
        (mkCycTriple_q_map mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2) →
      HGM.CompanionCoordinates.Thin T1 (cycProdZ mp1) (cycProdZ mq1)
        (mkCycTriple_p_map mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1)
        (mkCycTriple_q_map mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1)) := by
  have hpZ : cycProdZ mp1 = (cycProdZ mq2).comp (-X) := by
    rw [cycProdZ_eq_polyOfList mp1 htp1, cycProdZ_eq_polyOfList mq2 htq2,
      ← polyOfList_listCompNeg]
    exact polyOfList_eq_of_listEq hp_dual
  have hqZ : cycProdZ mq1 = (cycProdZ mp2).comp (-X) := by
    rw [cycProdZ_eq_polyOfList mq1 htq1, cycProdZ_eq_polyOfList mp2 htp2,
      ← polyOfList_listCompNeg]
    exact polyOfList_eq_of_listEq hq_dual
  exact dual_transfer_general
    (mkCycTriple mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1)
    (mkCycTriple mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2)
    (mkCycTriple_admissible mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2) hodd rfl
    (cycProdZ mp1) (cycProdZ mq1) (cycProdZ mp2) (cycProdZ mq2)
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)
    hpZ hqZ

/-- Explicit isomorphism `Multiplicative ℤ ≃* Subgroup.zpowers b` for any infinite-order `b`. -/
private def zpowersEquivInt {G : Type*} [Group G] (b : G) (hinf : ¬ IsOfFinOrder b) :
    Multiplicative ℤ ≃* Subgroup.zpowers b :=
  MulEquiv.ofBijective
    ({ toFun := fun k => ⟨b ^ Multiplicative.toAdd k, Subgroup.zpow_mem_zpowers b _⟩
       map_one' := Subtype.ext (zpow_zero b)
       map_mul' := fun x y => Subtype.ext (zpow_add b _ _) } :
      Multiplicative ℤ →* Subgroup.zpowers b)
    ⟨fun x y hxy => by
       have hz : b ^ Multiplicative.toAdd x = b ^ Multiplicative.toAdd y := congrArg Subtype.val hxy
       have h1 : b ^ (Multiplicative.toAdd x - Multiplicative.toAdd y) = 1 := by
         rw [zpow_sub, hz, mul_inv_cancel]
       have h0 : Multiplicative.toAdd x - Multiplicative.toAdd y = 0 := by
         by_contra hne
         apply hinf
         refine isOfFinOrder_iff_pow_eq_one.mpr
           ⟨(Multiplicative.toAdd x - Multiplicative.toAdd y).natAbs, Int.natAbs_pos.mpr hne, ?_⟩
         cases h : Multiplicative.toAdd x - Multiplicative.toAdd y with
         | ofNat n => simpa [h] using h1
         | negSucc n => simpa [h, zpow_negSucc, inv_eq_one] using h1
       exact Multiplicative.toAdd.injective (sub_eq_zero.mp h0),
     fun ⟨x, k, hk⟩ => ⟨Multiplicative.ofAdd k, Subtype.ext (by simpa using hk)⟩⟩

/-- Projective bijection induced by an `ℝ`-linear equivalence `V ≃ₗ[ℝ] W`. -/
def projEquivOfLinearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) :
    Projectivization ℝ V ≃ Projectivization ℝ W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.map e.symm.toLinearMap e.symm.injective
        (Projectivization.map e.toLinearMap e.injective (Projectivization.mk ℝ v hv)) = _
      rw [Projectivization.map_mk, Projectivization.map_mk]
      simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.map e.toLinearMap e.injective
        (Projectivization.map e.symm.toLinearMap e.symm.injective (Projectivization.mk ℝ v hv)) = _
      rw [Projectivization.map_mk, Projectivization.map_mk]
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Projective-permutation conjugation `PGL(V) ≃* PGL(W)` induced by `e : V ≃ₗ[ℝ] W`. -/
def conjPermOfLinearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) :
    Equiv.Perm (Projectivization ℝ V) ≃* Equiv.Perm (Projectivization ℝ W) where
  toFun σ := (projEquivOfLinearEquiv e).symm.trans (σ.trans (projEquivOfLinearEquiv e))
  invFun τ := (projEquivOfLinearEquiv e).trans (τ.trans (projEquivOfLinearEquiv e).symm)
  left_inv σ := by ext p; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv τ := by ext p; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  map_mul' σ τ := by ext p; simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply]

private def zpowHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun k := g ^ Multiplicative.toAdd k
  map_one' := zpow_zero g
  map_mul' x y := zpow_add g (Multiplicative.toAdd x) (Multiplicative.toAdd y)

theorem conjPermOfLinearEquiv_apply_projectiveAction {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) (L : V ≃ₗ[ℝ] V) (M : W ≃ₗ[ℝ] W)
    (c : ℝ) (h : ∀ v : V, e (L v) = c • M (e v)) :
    conjPermOfLinearEquiv e (projectiveAction L) = projectiveAction M := by
  ext p
  induction p using Projectivization.ind with
  | h w hw =>
    have h1 : (projEquivOfLinearEquiv e).symm (Projectivization.mk ℝ w hw) =
        Projectivization.mk ℝ (e.symm w) (e.symm.map_ne_zero_iff.mpr hw) := by
      show Projectivization.map e.symm.toLinearMap e.symm.injective (Projectivization.mk ℝ w hw) = _
      rw [Projectivization.map_mk]; rfl
    have h2 : projectiveAction L (Projectivization.mk ℝ (e.symm w) (e.symm.map_ne_zero_iff.mpr hw)) =
        Projectivization.mk ℝ (L (e.symm w)) (L.map_ne_zero_iff.mpr (e.symm.map_ne_zero_iff.mpr hw)) := rfl
    have h3 : (projEquivOfLinearEquiv e)
        (Projectivization.mk ℝ (L (e.symm w)) (L.map_ne_zero_iff.mpr (e.symm.map_ne_zero_iff.mpr hw))) =
        Projectivization.mk ℝ (e (L (e.symm w)))
          (e.map_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr (e.symm.map_ne_zero_iff.mpr hw))) := by
      dsimp only [projEquivOfLinearEquiv, Equiv.coe_fn_mk]
      rw [Projectivization.map_mk]; rfl
    change (projEquivOfLinearEquiv e)
      (projectiveAction L ((projEquivOfLinearEquiv e).symm (Projectivization.mk ℝ w hw))) =
      Projectivization.mk ℝ (M w) (M.map_ne_zero_iff.mpr hw)
    rw [h1, h2, h3]
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    refine ⟨c, ?_⟩
    have hv := h (e.symm w)
    rw [e.apply_symm_apply] at hv
    exact hv.symm

/-- Abstract group-theoretic subgroup isomorphism under a shear `e u = u1, e b = u1 * b1`
with `u1^2 = 1`. -/
def mulEquiv_zpowers_sup_of_shear {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (u b : G₁) (u1 b1 : G₂)
    (hU1_sq : u1 ^ 2 = 1) (heU : e u = u1) (heB : e b = u1 * b1) :
    ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b) ≃* ↥(Subgroup.zpowers u1 ⊔ Subgroup.zpowers b1) := by
  have hmap : Subgroup.map e.toMonoidHom (Subgroup.zpowers u ⊔ Subgroup.zpowers b) =
      Subgroup.zpowers u1 ⊔ Subgroup.zpowers b1 := by
    apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap, sup_le_iff]
      constructor
      · rw [Subgroup.zpowers_le]
        change e u ∈ Subgroup.zpowers u1 ⊔ Subgroup.zpowers b1
        rw [heU]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers u1)
      · rw [Subgroup.zpowers_le]
        change e b ∈ Subgroup.zpowers u1 ⊔ Subgroup.zpowers b1
        rw [heB]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u1))
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers b1))
    · rw [sup_le_iff]
      constructor
      · rw [Subgroup.zpowers_le]
        exact ⟨u, Subgroup.mem_sup_left (Subgroup.mem_zpowers u), heU⟩
      · rw [Subgroup.zpowers_le]
        refine ⟨u * b, Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u))
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers b)), ?_⟩
        change e (u * b) = b1
        rw [map_mul, heU, heB, ← mul_assoc, show u1 * u1 = 1 by simpa [pow_two] using hU1_sq,
          one_mul]
  exact (e.subgroupMap (Subgroup.zpowers u ⊔ Subgroup.zpowers b)).trans
    (MulEquiv.subgroupCongr hmap)

/-- Abstract group-theoretic shear transfer for `IsFreePair`: if `e : G₁ ≃* G₂` sends `u ↦ u1`
and `b ↦ u1 * b1` where `u1^2 = 1`, `u ≠ 1`, `¬ IsOfFinOrder b`, and `IsFreePair u b`,
then `IsFreePair u1 b1`. -/
theorem isFreePair_of_mulEquiv_shear {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (u b : G₁) (u1 b1 : G₂)
    (hU1_sq : u1 ^ 2 = 1) (heU : e u = u1) (heB : e b = u1 * b1)
    (hfree : IsFreePair u b) (hu_ne : u ≠ 1) (hb_inf : ¬ IsOfFinOrder b) :
    IsFreePair u1 b1 := by
  have heSymmU1 : e.symm u1 = u := by rw [← heU, MulEquiv.symm_apply_apply]
  have heSymmB1 : e.symm b1 = u * b := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply, map_mul, heU, heB, ← mul_assoc,
      show u1 * u1 = 1 by simpa [pow_two] using hU1_sq, one_mul]
  have hb_ne : b ≠ 1 := fun h => hb_inf (h ▸ isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩)
  have hb1_inf : ¬ IsOfFinOrder b1 := by
    intro hfin
    have hfin_ub : IsOfFinOrder (u * b) := heSymmB1 ▸ e.symm.toMonoidHom.isOfFinOrder hfin
    exact not_isFreePair_of_finite_order_mul u b hu_ne hb_ne hfin_ub hfree
  let eB := zpowersEquivInt b hb_inf
  let eB1 := zpowersEquivInt b1 hb1_inf
  let uMem : Factors (Subgroup.zpowers u) (Subgroup.zpowers b) false := ⟨u, Subgroup.mem_zpowers u⟩
  let bMem : Factors (Subgroup.zpowers u) (Subgroup.zpowers b) true := ⟨b, Subgroup.mem_zpowers b⟩
  let u1Mem : Factors (Subgroup.zpowers u1) (Subgroup.zpowers b1) false := ⟨u1, Subgroup.mem_zpowers u1⟩
  let b1Mem : Factors (Subgroup.zpowers u1) (Subgroup.zpowers b1) true := ⟨b1, Subgroup.mem_zpowers b1⟩
  let mapU_fwd : Subgroup.zpowers u1 →* Subgroup.zpowers u :=
    (e.symm.toMonoidHom.restrict (Subgroup.zpowers u1)).codRestrict (Subgroup.zpowers u) fun x => by
      rcases x.property with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      change u ^ k = e.symm x.val
      rw [← hk, map_zpow, heSymmU1]
  let mapU_bwd : Subgroup.zpowers u →* Subgroup.zpowers u1 :=
    (e.toMonoidHom.restrict (Subgroup.zpowers u)).codRestrict (Subgroup.zpowers u1) fun x => by
      rcases x.property with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      change u1 ^ k = e x.val
      rw [← hk, map_zpow, heU]
  let φ : Monoid.CoprodI (Factors (Subgroup.zpowers u1) (Subgroup.zpowers b1)) →*
      Monoid.CoprodI (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) :=
    Monoid.CoprodI.lift (factorMaps
      ((Monoid.CoprodI.of (i := false)).comp mapU_fwd)
      ((zpowHom (Monoid.CoprodI.of (i := false) uMem * Monoid.CoprodI.of (i := true) bMem)).comp
        eB1.symm.toMonoidHom))
  let ψ : Monoid.CoprodI (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) →*
      Monoid.CoprodI (Factors (Subgroup.zpowers u1) (Subgroup.zpowers b1)) :=
    Monoid.CoprodI.lift (factorMaps
      ((Monoid.CoprodI.of (i := false)).comp mapU_bwd)
      ((zpowHom (Monoid.CoprodI.of (i := false) u1Mem * Monoid.CoprodI.of (i := true) b1Mem)).comp
        eB.symm.toMonoidHom))
  have hψφ : ψ.comp φ = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro i
    cases i
    · apply MonoidHom.ext; intro x
      have h1 : mapU_bwd (mapU_fwd x) = x := Subtype.ext (e.apply_symm_apply x.val)
      change ψ (φ (Monoid.CoprodI.of (i := false) x)) = Monoid.CoprodI.of (i := false) x
      have hφx : φ (Monoid.CoprodI.of (i := false) x) = Monoid.CoprodI.of (i := false) (mapU_fwd x) := by
        dsimp only [φ]; rw [Monoid.CoprodI.lift_of]; rfl
      have hψy : ψ (Monoid.CoprodI.of (i := false) (mapU_fwd x)) =
          Monoid.CoprodI.of (i := false) (mapU_bwd (mapU_fwd x)) := by
        dsimp only [ψ]; rw [Monoid.CoprodI.lift_of]; rfl
      rw [hφx, hψy, h1]
    · apply MonoidHom.ext; intro x
      obtain ⟨k, rfl⟩ := eB1.surjective x
      have heB1_symm : eB1.symm (eB1 k) = k := eB1.symm_apply_apply k
      have heB_one : eB.symm bMem = Multiplicative.ofAdd 1 := by
        apply eB.injective; rw [MulEquiv.apply_symm_apply]
        apply Subtype.ext; change b = b ^ (1 : ℤ); exact (zpow_one b).symm
      have hmapU_u : mapU_bwd uMem = u1Mem := Subtype.ext heU
      have hu1_sq_sub : u1Mem * u1Mem = 1 :=
        Subtype.ext (show u1 * u1 = 1 by simpa [pow_two] using hU1_sq)
      have hψ_step : ψ (Monoid.CoprodI.of (i := false) uMem * Monoid.CoprodI.of (i := true) bMem) =
          Monoid.CoprodI.of (i := true) b1Mem := by
        rw [map_mul]
        have hL : ψ (Monoid.CoprodI.of (i := false) uMem) = Monoid.CoprodI.of (i := false) u1Mem := by
          dsimp only [ψ]; rw [Monoid.CoprodI.lift_of]; exact congrArg (Monoid.CoprodI.of (i := false)) hmapU_u
        have hR : ψ (Monoid.CoprodI.of (i := true) bMem) =
            Monoid.CoprodI.of (i := false) u1Mem * Monoid.CoprodI.of (i := true) b1Mem := by
          dsimp only [ψ]; rw [Monoid.CoprodI.lift_of]
          change (Monoid.CoprodI.of (i := false) u1Mem * Monoid.CoprodI.of (i := true) b1Mem) ^
            Multiplicative.toAdd (eB.symm bMem) = _
          rw [heB_one, toAdd_ofAdd, zpow_one]
        rw [hL, hR, ← mul_assoc, ← MonoidHom.map_mul, hu1_sq_sub, map_one, one_mul]
      change ψ (φ (Monoid.CoprodI.of (i := true) (eB1 k))) = Monoid.CoprodI.of (i := true) (eB1 k)
      have hφ_b1 : φ (Monoid.CoprodI.of (i := true) (eB1 k)) =
          (Monoid.CoprodI.of (i := false) uMem * Monoid.CoprodI.of (i := true) bMem) ^
            Multiplicative.toAdd k := by
        dsimp only [φ]; rw [Monoid.CoprodI.lift_of]
        change (Monoid.CoprodI.of (i := false) uMem * Monoid.CoprodI.of (i := true) bMem) ^
          Multiplicative.toAdd (eB1.symm (eB1 k)) = _
        rw [heB1_symm]
      rw [hφ_b1, map_zpow, hψ_step, ← map_zpow]
      congr 1
  have hcomm : e.toMonoidHom.comp ((cyclicLift u b).comp φ) = cyclicLift u1 b1 := by
    apply Monoid.CoprodI.ext_hom
    intro i
    cases i
    · apply MonoidHom.ext; intro x
      change e (cyclicLift u b (φ (Monoid.CoprodI.of (i := false) x))) =
        cyclicLift u1 b1 (Monoid.CoprodI.of (i := false) x)
      have hφx : φ (Monoid.CoprodI.of (i := false) x) = Monoid.CoprodI.of (i := false) (mapU_fwd x) := by
        dsimp only [φ]; rw [Monoid.CoprodI.lift_of]; rfl
      rw [hφx, cyclicLift, Monoid.CoprodI.lift_of, cyclicLift, Monoid.CoprodI.lift_of]
      exact e.apply_symm_apply x.val
    · apply MonoidHom.ext; intro x
      obtain ⟨k, rfl⟩ := eB1.surjective x
      have heB1_symm : eB1.symm (eB1 k) = k := eB1.symm_apply_apply k
      change e (cyclicLift u b (φ (Monoid.CoprodI.of (i := true) (eB1 k)))) =
        cyclicLift u1 b1 (Monoid.CoprodI.of (i := true) (eB1 k))
      have hφ_b1 : φ (Monoid.CoprodI.of (i := true) (eB1 k)) =
          (Monoid.CoprodI.of (i := false) uMem * Monoid.CoprodI.of (i := true) bMem) ^
            Multiplicative.toAdd k := by
        dsimp only [φ]; rw [Monoid.CoprodI.lift_of]
        change (Monoid.CoprodI.of (i := false) uMem * Monoid.CoprodI.of (i := true) bMem) ^
          Multiplicative.toAdd (eB1.symm (eB1 k)) = _
        rw [heB1_symm]
      rw [hφ_b1, map_zpow, map_mul, cyclicLift, Monoid.CoprodI.lift_of, Monoid.CoprodI.lift_of,
        cyclicLift, Monoid.CoprodI.lift_of]
      change e ((u * b) ^ Multiplicative.toAdd k) = b1 ^ Multiplicative.toAdd k
      rw [map_zpow, map_mul, heU, heB, ← mul_assoc,
        show u1 * u1 = 1 by simpa [pow_two] using hU1_sq, one_mul]
  have hφ_inj : Function.Injective φ :=
    Function.LeftInverse.injective (fun x => DFunLike.congr_fun hψφ x)
  rw [IsFreePair, ← hcomm]
  exact e.injective.comp (hfree.comp hφ_inj)

private theorem dualConjPerm_A (T : HGM.Triple) (ha : T.Admissible) :
    conjPermOfLinearEquiv (T.starredEquiv ha) (projectiveAction T.system.A) =
      projectiveAction (T.dual ha).system.B :=
  conjPermOfLinearEquiv_apply_projectiveAction (T.starredEquiv ha) T.system.A (T.dual ha).system.B (-1) fun v => by
    rw [T.starredEquiv_original_A ha v, HGM.RankOneSystem.B_apply, neg_one_smul, neg_neg]

private theorem dualConjPerm_B (T : HGM.Triple) (ha : T.Admissible) :
    conjPermOfLinearEquiv (T.starredEquiv ha) (projectiveAction T.system.B) =
      projectiveAction (T.dual ha).system.A :=
  conjPermOfLinearEquiv_apply_projectiveAction (T.starredEquiv ha) T.system.B (T.dual ha).system.A (-1) fun v => by
    rw [T.starredEquiv_original_B ha v, neg_one_smul]

private theorem dualConjPerm_U (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    conjPermOfLinearEquiv (T.starredEquiv ha) (projectiveAction T.system.U) =
      projectiveAction (T.dual ha).system.U := by
  have hU_eq : T.system.U = T.system.A * T.system.B⁻¹ :=
    eq_mul_inv_of_mul_eq (HGM.PingPong.A_eq_U_mul_B T.system).symm
  have hU1_sq : (T.dual ha).system.U ^ 2 = 1 := by
    refine LinearEquiv.ext fun v => ?_
    rw [pow_two, LinearEquiv.mul_apply]
    exact (T.dual ha).system.U_involutive_of_odd ((T.dual ha).system_sign_odd hodd) v
  have hU1_inv : (T.dual ha).system.U⁻¹ = (T.dual ha).system.U :=
    inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hU1_sq)
  have hBA : (T.dual ha).system.B * (T.dual ha).system.A⁻¹ = (T.dual ha).system.U := by
    rw [HGM.PingPong.A_eq_U_mul_B, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, hU1_inv]
  rw [hU_eq, map_mul, map_inv, map_mul, map_inv, dualConjPerm_A, dualConjPerm_B,
    ← map_inv, ← map_mul, hBA]

/-- Spectral duality `T.dual ha` induces an explicit group isomorphism between projective
monodromy groups `PΓ(T) ≃* PΓ(T.dual ha)` for every odd-degree admissible triple `T`. -/
def dual_projective_group_equiv (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
      Subgroup.zpowers (projectiveAction T.system.B)) ≃*
    ↥(Subgroup.zpowers (projectiveAction (T.dual ha).system.U) ⊔
      Subgroup.zpowers (projectiveAction (T.dual ha).system.B)) := by
  have hU1_sq : (projectiveAction (T.dual ha).system.U) ^ 2 = 1 := by
    rw [← map_pow]
    have h1 : (T.dual ha).system.U ^ 2 = 1 := by
      refine LinearEquiv.ext fun v => ?_
      rw [pow_two, LinearEquiv.mul_apply]
      exact (T.dual ha).system.U_involutive_of_odd ((T.dual ha).system_sign_odd hodd) v
    rw [h1, map_one]
  exact mulEquiv_zpowers_sup_of_shear (conjPermOfLinearEquiv (T.starredEquiv ha))
    (projectiveAction T.system.U) (projectiveAction T.system.B)
    (projectiveAction (T.dual ha).system.U) (projectiveAction (T.dual ha).system.B)
    hU1_sq (dualConjPerm_U T ha hodd)
    (by rw [dualConjPerm_B, HGM.PingPong.A_eq_U_mul_B, map_mul])

/-- In the infinite-order case, spectral duality preserves `IsFreePair (projectiveAction U) (projectiveAction B)`
via the involutive automorphism `u ↦ u, b ↦ u * b` of `ℤ/2ℤ * ℤ`. -/
theorem dual_isFreePair_infinite (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d)
    (hfree : IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B))
    (hu_ne : projectiveAction T.system.U ≠ 1)
    (hb_inf : ¬ IsOfFinOrder (projectiveAction T.system.B)) :
    IsFreePair (projectiveAction (T.dual ha).system.U) (projectiveAction (T.dual ha).system.B) := by
  have hU1_sq : (projectiveAction (T.dual ha).system.U) ^ 2 = 1 := by
    rw [← map_pow]
    have h1 : (T.dual ha).system.U ^ 2 = 1 := by
      refine LinearEquiv.ext fun v => ?_
      rw [pow_two, LinearEquiv.mul_apply]
      exact (T.dual ha).system.U_involutive_of_odd ((T.dual ha).system_sign_odd hodd) v
    rw [h1, map_one]
  exact isFreePair_of_mulEquiv_shear (conjPermOfLinearEquiv (T.starredEquiv ha))
    (projectiveAction T.system.U) (projectiveAction T.system.B)
    (projectiveAction (T.dual ha).system.U) (projectiveAction (T.dual ha).system.B)
    hU1_sq (dualConjPerm_U T ha hodd)
    (by rw [dualConjPerm_B, HGM.PingPong.A_eq_U_mul_B, map_mul])
    hfree hu_ne hb_inf

/-- Transfers `IsFreePair` and projective free-product presentation `ℤ/2ℤ * ℤ` across spectral
duality `T1 = T2^∨` for odd-degree cyclotomic triples of dimension `d ≥ 3` (`κ₂(T2) ≥ 2`). -/
theorem dual_transfer_cyc_free_infinite
    (mp1 mq1 mp2 mq2 : List ℕ) (d : ℕ)
    (hp1 : ∀ m ∈ mp1, 3 ≤ m) (hq1 : ∀ m ∈ mq1, 3 ≤ m) (hd1 : ∀ m ∈ mp1, m ∉ mq1)
    (hdp1 : (mp1.map Nat.totient).sum < d) (hdq1 : (mq1.map Nat.totient).sum < d)
    (hp2 : ∀ m ∈ mp2, 3 ≤ m) (hq2 : ∀ m ∈ mq2, 3 ≤ m) (hd2 : ∀ m ∈ mp2, m ∉ mq2)
    (hdp2 : (mp2.map Nat.totient).sum < d) (hdq2 : (mq2.map Nat.totient).sum < d)
    (hd3 : 3 ≤ d) (hodd : Odd d) (hk2 : 2 ≤ d - (mq2.map Nat.totient).sum)
    (htp1 : ∀ m ∈ mp1, isTableOrder m = true) (htq1 : ∀ m ∈ mq1, isTableOrder m = true)
    (htp2 : ∀ m ∈ mp2, isTableOrder m = true) (htq2 : ∀ m ∈ mq2, isTableOrder m = true)
    (hp_dual : listEq (listProd (mp1.map cycList)) (listCompNeg (listProd (mq2.map cycList))) = true)
    (hq_dual : listEq (listProd (mq1.map cycList)) (listCompNeg (listProd (mp2.map cycList))) = true) :
    let T1 := mkCycTriple mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1
    let T2 := mkCycTriple mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2
    (IsFreePair (projectiveAction T2.system.U) (projectiveAction T2.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
        ↥(Subgroup.zpowers (projectiveAction T2.system.U) ⊔
          Subgroup.zpowers (projectiveAction T2.system.B)))) →
    (IsFreePair (projectiveAction T1.system.U) (projectiveAction T1.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
        ↥(Subgroup.zpowers (projectiveAction T1.system.U) ⊔
          Subgroup.zpowers (projectiveAction T1.system.B)))) := by
  intro T1 T2 ⟨hfree2, ⟨heq2⟩⟩
  have ha2 : T2.Admissible := mkCycTriple_admissible mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2
  have hpZ : cycProdZ mp1 = (cycProdZ mq2).comp (-X) := by
    rw [cycProdZ_eq_polyOfList mp1 htp1, cycProdZ_eq_polyOfList mq2 htq2, ← polyOfList_listCompNeg]
    exact polyOfList_eq_of_listEq hp_dual
  have hqZ : cycProdZ mq1 = (cycProdZ mp2).comp (-X) := by
    rw [cycProdZ_eq_polyOfList mq1 htq1, cycProdZ_eq_polyOfList mp2 htp2, ← polyOfList_listCompNeg]
    exact polyOfList_eq_of_listEq hq_dual
  have hTeq : T1 = T2.dual ha2 := by
    apply HGM.Triple.ext
    · apply HGM.CorePoly.ext
      rw [← mkCycTriple_p_map mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1, hpZ, Polynomial.map_comp,
        Polynomial.map_neg, Polynomial.map_X, mkCycTriple_q_map mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2]
      rfl
    · apply HGM.CorePoly.ext
      rw [← mkCycTriple_q_map mp1 mq1 d hp1 hq1 hd1 hdp1 hdq1, hqZ, Polynomial.map_comp,
        Polynomial.map_neg, Polynomial.map_X, mkCycTriple_p_map mp2 mq2 d hp2 hq2 hd2 hdp2 hdq2]
      rfl
    · rfl
  have hu2_ne : projectiveAction T2.system.U ≠ 1 :=
    odd_U_projective_nontrivial T2.system (T2.system_sign_odd hodd)
      (by rw [T2.model_finrank]; change 1 < d; omega)
  have hb2_inf : ¬ IsOfFinOrder (projectiveAction T2.system.B) := by
    rw [isOfFinOrder_projectiveAction_B_iff T2 ha2 hodd]
    apply not_isOfFinOrder_X_of_two_le_kappa2 T2 hodd
    simp only [T2, HGM.Triple.kappa2, mkCycTriple, cycProdDefect_natDegree]
    exact hk2
  have hfree_d := dual_isFreePair_infinite T2 ha2 hodd hfree2 hu2_ne hb2_inf
  have heq_d := heq2.trans (dual_projective_group_equiv T2 ha2 hodd)
  rw [hTeq]
  exact ⟨hfree_d, ⟨heq_d⟩⟩

/-! ### 5. Lemma 4.6(a): Finite-order canonical separator certificate (`κ₁ = 3, κ₂ = 1`) -/

/-- Decidable certificate check for cleared finite-order separator coefficients `c_0, ..., c_{M-3}`:
all `c_k ≥ 0` and `∑_{j=0}^k delta_j * c_{k-j} = NH_k`. -/
def checkFiniteSep (delta NH c : List ℤ) : Bool :=
  c.all (0 ≤ ·) &&
  (List.range c.length).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j => listCoeff delta j * listCoeff c (k - j)).sum
    lhs == listCoeff NH k

theorem checkFiniteSep_sound {delta NH c : List ℤ} (h : checkFiniteSep delta NH c = true) :
    (∀ k < c.length, 0 ≤ listCoeff c k) ∧
    (∀ k < c.length,
      (∑ j ∈ Finset.range (k + 1), listCoeff delta j * listCoeff c (k - j)) = listCoeff NH k) := by
  simp only [checkFiniteSep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, beq_iff_eq] at h
  rcases h with ⟨hnn, hconv⟩
  constructor
  · intro k hk
    have hmem : listCoeff c k ∈ c := by
      clear hnn hconv
      induction c generalizing k with
      | nil => simp at hk
      | cons a as ih =>
        cases k with
        | zero => simp [listCoeff]
        | succ k => exact List.mem_cons_of_mem a (ih k (by simp at hk; omega))
    exact hnn _ hmem
  · intro k hk
    have hk_eq := hconv k hk
    have hsum : (∑ j ∈ Finset.range (k + 1), listCoeff delta j * listCoeff c (k - j)) =
        ((List.range (k + 1)).map fun j => listCoeff delta j * listCoeff c (k - j)).sum := by
      clear hnn hconv hk hk_eq
      induction (k + 1) with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ih]
    rw [hsum]; exact hk_eq

/-- **Lemma 4.6 (Finite-order canonical separator certificate)**:
For any odd-degree `d ≥ 5` cyclotomic triple with `κ₁ = 3, κ₂ = 1`, exact order `M ≥ 3`,
an upper-triangular Sylvester signature `(1, d - 1)`, `|q₁| > 2`, and a valid nonnegative integer
certificate `checkFiniteSep` for `q(1) * T.delta * separatingSeries T = NH`:
1. `T.Lorentzian`,
2. `∀ m ≤ M - 3, 0 ≤ PowerSeries.coeff m (separatingSeries T)`,
3. `PΓ(f, g) ≅ ℤ/2ℤ * ℤ/Mℤ` via a canonical separating hyperplane,
4. `Γ(f, g)` is Zariski dense in `O(Q)` and unconditionally **thin**! -/
theorem separator_cert_finite {m : ℕ}
    (ms_p ms_q : List ℕ) (M : ℕ)
    (hm4 : 4 ≤ m) (hodd : Odd (m + 1)) (hM3 : 3 ≤ M)
    (hp3 : ∀ k ∈ ms_p, 3 ≤ k) (hq3 : ∀ k ∈ ms_q, 3 ≤ k)
    (hdisj : ∀ k ∈ ms_p, k ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum = m - 2)
    (hdq : (ms_q.map Nat.totient).sum = m)
    (htp : ∀ k ∈ ms_p, isTableOrder k = true)
    (htq : ∀ k ∈ ms_q, isTableOrder k = true)
    (htM : isTableOrder M = true)
    (Q_M R_M NH c : List ℤ)
    (hc_len : c.length = M - 2)
    (hQM : listEq (listMul (mkDeltaList ms_q (m + 1)) Q_M) (xPowSubOne M) = true)
    (hRM : listEq (listMul (cycList M) R_M) (mkDeltaList ms_q (m + 1)) = true)
    (hNH : listEq (listMul [1, 1] NH)
      (listSub
        (listScale (listEval (listProd (ms_q.map cycList)) 1) (listCompNeg (listProd (ms_p.map cycList))))
        (listScale (listEval (listProd (ms_p.map cycList)) 1) (listCompNeg (listProd (ms_q.map cycList))))) = true)
    (hsep : checkFiniteSep (mkDeltaList ms_q (m + 1)) NH c = true)
    (hdl : (mkDeltaList ms_q (m + 1)).length ≤ m + 2)
    (hnl : (mkNegFList ms_p (m + 1)).length ≤ m + 2)
    (q_vec : Fin (m + 1) → ℤ)
    (hd0 : listCoeff (mkDeltaList ms_q (m + 1)) 0 = 1)
    (hrec_b : checkMomentRec (mkDeltaList ms_q (m + 1)) (mkNegFList ms_p (m + 1)) q_vec = true)
    (hq1_gt : 2 < |q_vec ⟨1, by omega⟩|)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (d_vec : Fin (m + 1) → ℤ)
    (hsyl_b : checkUpperSylvester q_vec S d_vec = true) :
    let T := mkCycTriple ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)
    T.Lorentzian ∧
    (∀ k : ℕ, k ≤ M - 3 → 0 ≤ PowerSeries.coeff k (separatingSeries T)) ∧
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ ms_p) (cycProdZ ms_q)
      (mkCycTriple_p_map ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega))
      (mkCycTriple_q_map ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)) := by
  intro T
  have hrec := checkMomentRec_sound hrec_b
  obtain ⟨hd_pos, hd_neg, hdiag, hup, hSyl⟩ := checkUpperSylvester_sound hsyl_b
  have ha : T.Admissible := mkCycTriple_admissible ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)
  have huc : T.UnitCircle := mkCycTriple_unitCircle ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)
  have hk1 : T.kappa1 = 3 := by simp [T, HGM.Triple.kappa1, mkCycTriple, cycProdDefect_natDegree]; omega
  have hk2 : T.kappa2 = 1 := by simp [T, HGM.Triple.kappa2, mkCycTriple, cycProdDefect_natDegree]; omega
  have hΔ : (polyOfList (mkDeltaList ms_q (m + 1))).map (Int.castRingHom ℝ) = T.delta :=
    mkCycTriple_delta_eq_polyOfList ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega) htq
  have hN : (polyOfList (mkNegFList ms_p (m + 1))).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) :=
    mkCycTriple_negF_eq_polyOfList ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega) hodd htp
  have hsig : T.HasLorentzSignature 1 :=
    hasLorentzSignature_of_upperTriangular T hodd rfl _ _ hdl hnl hΔ hN q_vec hd0 hrec
      S hup hdiag d_vec hd_pos hd_neg hSyl
  have hLor : T.Lorentzian := ⟨ha, hodd, hsig, by change 3 ≤ m + 1; omega⟩
  have hord : orderOf T.system.X = M :=
    orderOf_X_eq_of_listCert T hodd M (by omega) htM _ Q_M R_M hΔ hQM hRM
  -- Identify `q(1) * T.delta * separatingSeries T = NH` in `PowerSeries ℝ`:
  let pL := listProd (ms_p.map cycList)
  let qL := listProd (ms_q.map cycList)
  have hp_eq : (polyOfList pL).map (Int.castRingHom ℝ) = T.p.poly := by
    rw [← cycProdZ_eq_polyOfList ms_p htp]; exact mkCycTriple_p_map _ _ _ _ _ _ _ _
  have hq_eq : (polyOfList qL).map (Int.castRingHom ℝ) = T.q.poly := by
    rw [← cycProdZ_eq_polyOfList ms_q htq]; exact mkCycTriple_q_map _ _ _ _ _ _ _ _
  have hTd : T.d = m + 1 := rfl
  have hp1_val : (listEval pL 1 : ℝ) = T.p.poly.eval 1 := by
    rw [← polyOfList_eval, ← hp_eq, Polynomial.eval_map, ← map_one (Int.castRingHom ℝ),
      Polynomial.eval₂_at_apply]; simp
  have hq1_val : (listEval qL 1 : ℝ) = T.q.poly.eval 1 := by
    rw [← polyOfList_eval, ← hq_eq, Polynomial.eval_map, ← map_one (Int.castRingHom ℝ),
      Polynomial.eval₂_at_apply]; simp
  have hq1_pos : 0 < T.q.poly.eval 1 := triple_q_eval_one_pos T huc
  have hNH_R : (1 + X : ℝ[X]) * (polyOfList NH).map (Int.castRingHom ℝ) =
      C (T.q.poly.eval 1) * T.p.poly.comp (-X) - C (T.p.poly.eval 1) * T.q.poly.comp (-X) := by
    have hZ := polyOfList_eq_of_listEq hNH
    rw [polyOfList_listMul, polyOfList_listSub, polyOfList_listScale, polyOfList_listScale,
      polyOfList_listCompNeg, polyOfList_listCompNeg] at hZ
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_X, Int.coe_castRingHom] at hmap
    have h11 : (polyOfList [1, 1]).map (Int.castRingHom ℝ) = 1 + X := by
      simp [polyOfList, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
    change (polyOfList [1, 1]).map (Int.castRingHom ℝ) * (polyOfList NH).map (Int.castRingHom ℝ) =
      C (listEval qL 1 : ℝ) * ((polyOfList pL).map (Int.castRingHom ℝ)).comp (-X) -
      C (listEval pL 1 : ℝ) * ((polyOfList qL).map (Int.castRingHom ℝ)).comp (-X) at hmap
    rw [h11, hp_eq, hq_eq, hp1_val, hq1_val] at hmap; exact hmap
  have hser_id : (T.delta : PowerSeries ℝ) * (PowerSeries.C (T.q.poly.eval 1) * separatingSeries T) =
      (((polyOfList NH).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by
    have h1unit : IsUnit (1 + PowerSeries.X : PowerSeries ℝ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    apply h1unit.mul_left_cancel
    have hinv1 : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvSq : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hdelW : (T.delta : PowerSeries ℝ) * T.functionSeries =
        (((1 + X) ^ 3 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
      have hnu : T.nu = -1 := hodd.neg_one_pow
      rw [HGM.Triple.functionSeries, mul_left_comm,
        PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero),
        mul_one]
      congr 1; rw [hnu, map_neg, map_one, neg_one_mul]
      change -(((X - 1) ^ T.kappa1 * T.p.poly).comp (-X)) = _
      rw [hk1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp]; ring
    have hdel_fac : T.delta = (1 - X) * T.q.poly.comp (-X) := by
      change ((X + 1) ^ T.kappa2 * T.q.poly).comp (-X) = _
      rw [hk2, pow_one, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp]; ring
    have h2lam : 2 * canonicalLambda T = T.p.poly.eval 1 / T.q.poly.eval 1 := by
      unfold canonicalLambda
      have hg1 : T.g.eval 1 = 2 * T.q.poly.eval 1 := by
        change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
        rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]; ring
      rw [hg1]; field_simp [hq1_pos.ne']
    have h1 : (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
        (PowerSeries.C (T.q.poly.eval 1) * (T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4))) =
        PowerSeries.C (T.q.poly.eval 1) * ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
      have hinv4 : (1 + PowerSeries.X : PowerSeries ℝ) ^ 4 * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4 = 1 := by
        rw [← mul_pow, hinv1, one_pow]
      calc (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
              (PowerSeries.C (T.q.poly.eval 1) * (T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4)))
          = PowerSeries.C (T.q.poly.eval 1) *
              (((T.delta : PowerSeries ℝ) * T.functionSeries) *
                ((1 + PowerSeries.X) * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4)) := by ring
        _ = PowerSeries.C (T.q.poly.eval 1) *
              ((((1 + PowerSeries.X) ^ 4 * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4)) *
                ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
            rw [hdelW]; simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
              Polynomial.coe_one, Polynomial.coe_X]; ring
        _ = PowerSeries.C (T.q.poly.eval 1) * ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
            rw [hinv4, one_mul]
    have h2 : (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
        (PowerSeries.C (T.q.poly.eval 1) *
          (PowerSeries.C (2 * canonicalLambda T) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹))) =
        PowerSeries.C (T.p.poly.eval 1) * ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
      have hCprod : PowerSeries.C (T.q.poly.eval 1) * PowerSeries.C (2 * canonicalLambda T) =
          PowerSeries.C (T.p.poly.eval 1) := by
        rw [← map_mul, h2lam, mul_div_cancel₀ _ hq1_pos.ne']
      calc (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
              (PowerSeries.C (T.q.poly.eval 1) *
                (PowerSeries.C (2 * canonicalLambda T) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹)))
          = (PowerSeries.C (T.q.poly.eval 1) * PowerSeries.C (2 * canonicalLambda T)) *
              ((1 + PowerSeries.X) * (T.delta : PowerSeries ℝ) *
                (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹) := by ring
        _ = PowerSeries.C (T.p.poly.eval 1) *
              (((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹) *
                ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
            rw [hCprod, hdel_fac]
            simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
            ring
        _ = PowerSeries.C (T.p.poly.eval 1) * ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
            rw [hinvSq, one_mul]
    dsimp only [separatingSeries]
    rw [mul_sub, mul_sub, mul_sub, h1, h2]
    have hNH_ps := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) hNH_R
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_C] at hNH_ps
    exact hNH_ps.symm
  -- Strong induction: `q(1) * coeff k (separatingSeries T) = listCoeff c k` for `k < M - 2`:
  obtain ⟨hc_nn, hc_conv⟩ := checkFiniteSep_sound hsep
  have hcoeff_eq : ∀ k < M - 2,
      T.q.poly.eval 1 * PowerSeries.coeff k (separatingSeries T) = (listCoeff c k : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hmul_k := congrArg (PowerSeries.coeff k) hser_id
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (T.delta : PowerSeries ℝ) *
            PowerSeries.coeff j (PowerSeries.C (T.q.poly.eval 1) * separatingSeries T))] at hmul_k
      simp only [Polynomial.coeff_coe, PowerSeries.coeff_C_mul] at hmul_k
      have hdel_c : ∀ j, T.delta.coeff j = (listCoeff (mkDeltaList ms_q (m + 1)) j : ℝ) := fun j => by
        rw [← hΔ, Polynomial.coeff_map, polyOfList_coeff]; rfl
      have hNH_c : ((polyOfList NH).map (Int.castRingHom ℝ)).coeff k = (listCoeff NH k : ℝ) := by
        rw [Polynomial.coeff_map, polyOfList_coeff]; rfl
      rw [hNH_c] at hmul_k
      have hsplit : ∑ j ∈ Finset.range (k + 1),
          T.delta.coeff j * (T.q.poly.eval 1 * PowerSeries.coeff (k - j) (separatingSeries T)) =
          T.q.poly.eval 1 * PowerSeries.coeff k (separatingSeries T) +
          ∑ j ∈ Finset.Ico 1 (k + 1),
            (listCoeff (mkDeltaList ms_q (m + 1)) j : ℝ) * (listCoeff c (k - j) : ℝ) := by
        rw [Finset.sum_range_succ', Nat.sub_zero, T.delta_coeff_zero, one_mul, add_comm]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega]
        apply Finset.sum_congr rfl; intro j hj
        have hlt : k - (j + 1) < k := by rw [Finset.mem_range] at hj; omega
        rw [show 1 + j = j + 1 by omega, hdel_c, ih _ hlt (by omega)]
      have hconv_k : (listCoeff c k : ℝ) +
          ∑ j ∈ Finset.Ico 1 (k + 1),
            (listCoeff (mkDeltaList ms_q (m + 1)) j : ℝ) * (listCoeff c (k - j) : ℝ) =
          (listCoeff NH k : ℝ) := by
        have hZ := congrArg (Int.cast : ℤ → ℝ) (hc_conv k (by omega))
        push_cast at hZ
        rw [Finset.sum_range_succ', Nat.sub_zero, hd0, Int.cast_one, one_mul, add_comm] at hZ
        rw [← hZ]; congr 1
        rw [Finset.sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega]
        apply Finset.sum_congr rfl; intro j _
        rw [show 1 + j = j + 1 by omega]
      linarith
  have hH_nn : ∀ k : ℕ, k ≤ M - 3 → 0 ≤ PowerSeries.coeff k (separatingSeries T) := by
    intro k hk
    have h1 := hcoeff_eq k (by omega)
    have h2 : (0 : ℝ) ≤ (listCoeff c k : ℝ) := by exact_mod_cast hc_nn k (by omega)
    exact nonneg_of_mul_nonneg_right (h1.symm ▸ h2) hq1_pos
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite T hLor huc (by rw [hTd]; omega) hk1 M (by omega) hord).2 hH_nn
  have hq1_eq : T.traceDifference = (q_vec ⟨1, by omega⟩ : ℝ) := by
    rw [← orthogonalForm_e_X_e T hodd]
    have hΔv : (polyOfVec (vecOfList (mkDeltaList ms_q (m + 1)) (m + 2))).map (Int.castRingHom ℝ) = T.delta := by
      rw [polyOfVec_vecOfList hdl]; exact hΔ
    have hNv : (polyOfVec (vecOfList (mkNegFList ms_p (m + 1)) (m + 2))).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
      rw [polyOfVec_vecOfList hnl]; exact hN
    have hm1 := orbit_moments_eq T hodd rfl (vecOfList (mkDeltaList ms_q (m + 1)) (m + 2))
      (vecOfList (mkNegFList ms_p (m + 1)) (m + 2)) q_vec hΔv hNv hd0 hrec 1 (by rw [hTd]; omega)
    simpa using hm1
  have hδ : 2 < |T.traceDifference| := by
    rw [hq1_eq, ← Int.cast_abs]; exact_mod_cast hq1_gt
  obtain ⟨hdense, hthin⟩ := thin_of_projective_free_product T hodd (by rw [hTd]; omega) (cycProdZ ms_p) (cycProdZ ms_q)
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) hδ hfree
  exact ⟨hLor, hH_nn, hfree, hcop, hdense, hthin⟩

/-! ### 6. Lemma 4.6(b): Infinite-order canonical separator certificate (`κ₁ = κ₂ = 3`) -/

/-- Decidable certificate that `A k^2 + B k + C ≥ 0` for all `k : ℕ`. -/
def checkQuadNonneg (A B C : ℤ) : Bool :=
  decide (0 ≤ A) && decide (0 ≤ C) &&
  (decide (0 ≤ B) || decide (B * B ≤ 4 * A * C) ||
    (decide (0 < A) &&
      let k0 := (-B) / (2 * A)
      decide (0 ≤ A * k0 * k0 + B * k0 + C) &&
      decide (0 ≤ A * (k0 + 1) * (k0 + 1) + B * (k0 + 1) + C)))

theorem checkQuadNonneg_sound {A B C : ℤ} (h : checkQuadNonneg A B C = true) (k : ℕ) :
    0 ≤ A * (k : ℤ) ^ 2 + B * (k : ℤ) + C := by
  simp only [checkQuadNonneg, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hA, hC⟩, (hB | hdisc) | ⟨hApos, hk0, hk1⟩⟩
  · nlinarith [Nat.cast_nonneg (α := ℤ) k]
  · rcases eq_or_lt_of_le hA with rfl | hApos
    · have hB0 : B = 0 := by nlinarith
      subst hB0; linarith
    · have hsq : 0 ≤ (2 * A * (k : ℤ) + B) ^ 2 := sq_nonneg _
      nlinarith
  · set k0 : ℤ := (-B) / (2 * A)
    have hdiv : 2 * A * k0 + (-B) % (2 * A) = -B := Int.mul_ediv_add_emod (-B) (2 * A)
    have hrem_nn : 0 ≤ (-B) % (2 * A) := Int.emod_nonneg (-B) (by omega)
    have hrem_lt : (-B) % (2 * A) < 2 * A := Int.emod_lt_of_pos (-B) (by omega)
    have hlo : 2 * A * k0 ≤ -B := by omega
    have hhi : -B < 2 * A * (k0 + 1) := by nlinarith
    rcases le_or_gt (k : ℤ) k0 with hle | hgt
    · have h1 : 0 ≤ k0 - (k : ℤ) := by omega
      have h2 : 0 ≤ (-B) - A * ((k : ℤ) + k0) := by nlinarith
      have hprod : 0 ≤ (k0 - (k : ℤ)) * ((-B) - A * ((k : ℤ) + k0)) := mul_nonneg h1 h2
      have hdiff : (A * (k : ℤ) ^ 2 + B * (k : ℤ) + C) - (A * k0 * k0 + B * k0 + C) =
          (k0 - (k : ℤ)) * ((-B) - A * ((k : ℤ) + k0)) := by ring
      linarith
    · have hge : k0 + 1 ≤ (k : ℤ) := by omega
      have h1 : 0 ≤ (k : ℤ) - (k0 + 1) := by omega
      have h2 : 0 ≤ A * ((k : ℤ) + k0 + 1) + B := by nlinarith
      have hprod : 0 ≤ ((k : ℤ) - (k0 + 1)) * (A * ((k : ℤ) + k0 + 1) + B) := mul_nonneg h1 h2
      have hdiff : (A * (k : ℤ) ^ 2 + B * (k : ℤ) + C) - (A * (k0 + 1) * (k0 + 1) + B * (k0 + 1) + C) =
          ((k : ℤ) - (k0 + 1)) * (A * ((k : ℤ) + k0 + 1) + B) := by ring
      linarith

/-- Check all `P` residue-class quadratics of `(1 - t^P)^{-3} R(t)` (`deg R < 3 P`). -/
def checkInfSep (P : ℕ) (R : List ℤ) : Bool :=
  (List.range P).all fun r =>
    let r0 := listCoeff R r
    let r1 := listCoeff R (P + r)
    let r2 := listCoeff R (2 * P + r)
    checkQuadNonneg (r0 + r1 + r2) (3 * r0 + r1 - r2) (2 * r0)

/-- Coefficient formula for `((1 - X^P)⁻¹)^3` in `PowerSeries ℝ`:
nonzero only at multiples `k * P`, where it equals `((k + 1) * (k + 2) : ℝ) / 2`. -/
private theorem coeff_inv_one_sub_X_pow_cube (P : ℕ) (hP : 0 < P) (m : ℕ) :
    PowerSeries.coeff m (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) =
      if P ∣ m then (((m / P + 1) * (m / P + 2) : ℕ) : ℝ) / 2 else 0 := by
  let S : PowerSeries ℝ := PowerSeries.mk fun n =>
    if P ∣ n then (((n / P + 1) * (n / P + 2) : ℕ) : ℝ) / 2 else 0
  have hunit : IsUnit ((1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, map_sub, map_one, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hP.ne', sub_zero, one_pow]
    exact isUnit_one
  have hinv_eq : ((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3 = S := by
    apply hunit.mul_left_cancel
    rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hP.ne', sub_zero]
      exact one_ne_zero), one_pow]
    ext n
    have hexp : (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 =
        1 - PowerSeries.C 3 * PowerSeries.X ^ P +
          PowerSeries.C 3 * PowerSeries.X ^ (2 * P) - PowerSeries.X ^ (3 * P) := by
      rw [map_ofNat]; ring
    rw [hexp, sub_mul, add_mul, sub_mul, one_mul, map_sub, map_add, map_sub,
      mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    simp only [S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hdvd : P ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_div : ∀ a, (P * a) / P = a := fun a => Nat.mul_div_cancel_left a hP
      have h0 : P ∣ P * k := dvd_mul_right P k
      have h1 : P ≤ P * k ↔ 1 ≤ k := by
        constructor
        · intro h
          rcases Nat.eq_zero_or_pos k with rfl | hp
          · simp at h; omega
          · exact hp
        · intro h; exact Nat.le_mul_of_pos_right P h
      have h2 : 2 * P ≤ P * k ↔ 2 ≤ k := by
        constructor
        · intro h
          rcases k with _ | _ | k
          · simp at h; omega
          · linarith
          · omega
        · intro h; nlinarith
      have h3 : 3 * P ≤ P * k ↔ 3 ≤ k := by
        constructor
        · intro h
          rcases k with _ | _ | _ | k
          · simp at h; omega
          · linarith
          · linarith
          · omega
        · intro h; nlinarith
      rcases k with _ | _ | _ | k
      · simp [hP.ne']
      · have hne1 : P * 1 ≠ 0 := by omega
        have hle1 : P ≤ P * 1 := by omega
        have hgt2 : ¬ 2 * P ≤ P * 1 := by omega
        have hgt3 : ¬ 3 * P ≤ P * 1 := by omega
        have hs1 : P * 1 - P = 0 := by omega
        rw [if_neg hne1, if_pos h0, if_pos hle1, if_neg hgt2, if_neg hgt3,
          hs1, if_pos (dvd_zero P), hk_div 1]
        norm_num
      · have hne2 : P * 2 ≠ 0 := by omega
        have hle1 : P ≤ P * 2 := by omega
        have hle2 : 2 * P ≤ P * 2 := by omega
        have hgt3 : ¬ 3 * P ≤ P * 2 := by omega
        rw [if_neg hne2, if_pos h0, if_pos hle1, if_pos hle2, if_neg hgt3]
        have hs1 : P * 2 - P = P * 1 := by omega
        have hs2 : P * 2 - 2 * P = 0 := by omega
        rw [hs1, hs2, if_pos (dvd_mul_right P 1), if_pos (dvd_zero P), hk_div 2, hk_div 1]
        norm_num
      · rw [if_neg (Nat.mul_ne_zero hP.ne' (by omega)), if_pos h0, if_pos (h1.mpr (by omega)),
          if_pos (h2.mpr (by omega)), if_pos (h3.mpr (by omega))]
        have hs1 : P * (k + 3) - P = P * (k + 2) := by
          have : P * (k + 3) = P * (k + 2) + P := by ring
          omega
        have hs2 : P * (k + 3) - 2 * P = P * (k + 1) := by
          have : P * (k + 3) = P * (k + 1) + 2 * P := by ring
          omega
        have hs3 : P * (k + 3) - 3 * P = P * k := by
          have : P * (k + 3) = P * k + 3 * P := by ring
          omega
        rw [hs1, hs2, hs3, if_pos (dvd_mul_right P _), if_pos (dvd_mul_right P _),
          if_pos (dvd_mul_right P _), hk_div, hk_div, hk_div, hk_div]
        push_cast; ring
    · have hn0 : n ≠ 0 := fun h => hdvd (h ▸ dvd_zero P)
      have hnd1 : P ≤ n → ¬ P ∣ (n - P) := fun hle h => hdvd (by
        obtain ⟨a, ha⟩ := h; exact ⟨a + 1, by zify [hle] at ha ⊢; linarith⟩)
      have hnd2 : 2 * P ≤ n → ¬ P ∣ (n - 2 * P) := fun hle h => hdvd (by
        obtain ⟨a, ha⟩ := h; exact ⟨a + 2, by zify [hle] at ha ⊢; linarith⟩)
      have hnd3 : 3 * P ≤ n → ¬ P ∣ (n - 3 * P) := fun hle h => hdvd (by
        obtain ⟨a, ha⟩ := h; exact ⟨a + 3, by zify [hle] at ha ⊢; linarith⟩)
      have hm1 : (if P ≤ n then if P ∣ n - P then ((((n - P) / P + 1) * ((n - P) / P + 2) : ℕ) : ℝ) / 2 else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exact (hnd1 h1 h2).elim
        · rfl
        · rfl
      have hm2 : (if 2 * P ≤ n then if P ∣ n - 2 * P then ((((n - 2 * P) / P + 1) * ((n - 2 * P) / P + 2) : ℕ) : ℝ) / 2 else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exact (hnd2 h1 h2).elim
        · rfl
        · rfl
      have hm3 : (if 3 * P ≤ n then if P ∣ n - 3 * P then ((((n - 3 * P) / P + 1) * ((n - 3 * P) / P + 2) : ℕ) : ℝ) / 2 else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exact (hnd3 h1 h2).elim
        · rfl
        · rfl
      rw [if_neg hn0, if_neg hdvd, hm1, hm2, hm3]; ring
  rw [hinv_eq]; simp [S]

-- Keep the elaboration budget local to this fully instantiated separator proof.
set_option maxHeartbeats 800000 in
/-- **Lemma 4.6 (Infinite-order canonical separator certificate)**:
For any odd-degree `d ≥ 5` cyclotomic triple with `κ₁ = κ₂ = 3`, period `P ≥ 1`,
`T.delta * Q_P = (1 - t^P)^3`, `(1 + t) * R = (4 q(1) p(-t) - p(1)(1 - t)^2 q(-t)) * Q_P`
with `R.length ≤ 3 * P`, `checkInfSep P R = true`, upper-triangular Sylvester signature `(1, d - 1)`,
and `|q₁| > 2`:
1. `T.Lorentzian`,
2. `∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T)`,
3. `PΓ(f, g) ≅ ℤ/2ℤ * ℤ` via a canonical separating hyperplane,
4. `Γ(f, g)` is Zariski dense in `O(Q)` and unconditionally **thin**! -/
theorem separator_cert_infinite {m : ℕ}
    (ms_p ms_q : List ℕ) (P : ℕ)
    (hm4 : 4 ≤ m) (hodd : Odd (m + 1)) (hP : 0 < P)
    (hp3 : ∀ k ∈ ms_p, 3 ≤ k) (hq3 : ∀ k ∈ ms_q, 3 ≤ k)
    (hdisj : ∀ k ∈ ms_p, k ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum = m - 2)
    (hdq : (ms_q.map Nat.totient).sum = m - 2)
    (htp : ∀ k ∈ ms_p, isTableOrder k = true)
    (htq : ∀ k ∈ ms_q, isTableOrder k = true)
    (Q_P R : List ℤ)
    (hR_len : R.length ≤ 3 * P)
    (hQP : listEq (listMul (mkDeltaList ms_q (m + 1)) Q_P) (listPow (oneSubXPow P) 3) = true)
    (hR_eq : listEq (listMul [1, 1] R)
      (listMul
        (listSub
          (listScale (4 * listEval (listProd (ms_q.map cycList)) 1) (listCompNeg (listProd (ms_p.map cycList))))
          (listScale (listEval (listProd (ms_p.map cycList)) 1)
            (listMul [1, -2, 1] (listCompNeg (listProd (ms_q.map cycList))))))
        Q_P) = true)
    (hsep : checkInfSep P R = true)
    (hdl : (mkDeltaList ms_q (m + 1)).length ≤ m + 2)
    (hnl : (mkNegFList ms_p (m + 1)).length ≤ m + 2)
    (q_vec : Fin (m + 1) → ℤ)
    (hd0 : listCoeff (mkDeltaList ms_q (m + 1)) 0 = 1)
    (hrec_b : checkMomentRec (mkDeltaList ms_q (m + 1)) (mkNegFList ms_p (m + 1)) q_vec = true)
    (hq1_gt : 2 < |q_vec ⟨1, by omega⟩|)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (d_vec : Fin (m + 1) → ℤ)
    (hsyl_b : checkUpperSylvester q_vec S d_vec = true) :
    let T := mkCycTriple ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)
    T.Lorentzian ∧
    (∀ k : ℕ, 0 ≤ PowerSeries.coeff k (separatingSeries T)) ∧
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ ms_p) (cycProdZ ms_q)
      (mkCycTriple_p_map ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega))
      (mkCycTriple_q_map ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)) := by
  intro T
  have hrec := checkMomentRec_sound hrec_b
  obtain ⟨hd_pos, hd_neg, hdiag, hup, hSyl⟩ := checkUpperSylvester_sound hsyl_b
  have ha : T.Admissible := mkCycTriple_admissible ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)
  have huc : T.UnitCircle := mkCycTriple_unitCircle ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega)
  have hk1 : T.kappa1 = 3 := by simp [T, HGM.Triple.kappa1, mkCycTriple, cycProdDefect_natDegree]; omega
  have hk2 : T.kappa2 = 3 := by simp [T, HGM.Triple.kappa2, mkCycTriple, cycProdDefect_natDegree]; omega
  have hΔ : (polyOfList (mkDeltaList ms_q (m + 1))).map (Int.castRingHom ℝ) = T.delta :=
    mkCycTriple_delta_eq_polyOfList ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega) htq
  have hN : (polyOfList (mkNegFList ms_p (m + 1))).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) :=
    mkCycTriple_negF_eq_polyOfList ms_p ms_q (m + 1) hp3 hq3 hdisj (by omega) (by omega) hodd htp
  have hsig : T.HasLorentzSignature 1 :=
    hasLorentzSignature_of_upperTriangular T hodd rfl _ _ hdl hnl hΔ hN q_vec hd0 hrec
      S hup hdiag d_vec hd_pos hd_neg hSyl
  have hLor : T.Lorentzian := ⟨ha, hodd, hsig, by change 3 ≤ m + 1; omega⟩
  -- Identify `4 q(1) (1 - t^P)^3 separatingSeries T = R(t)` in `PowerSeries ℝ`:
  let pL := listProd (ms_p.map cycList)
  let qL := listProd (ms_q.map cycList)
  have hp_eq : (polyOfList pL).map (Int.castRingHom ℝ) = T.p.poly := by
    rw [← cycProdZ_eq_polyOfList ms_p htp]; exact mkCycTriple_p_map _ _ _ _ _ _ _ _
  have hq_eq : (polyOfList qL).map (Int.castRingHom ℝ) = T.q.poly := by
    rw [← cycProdZ_eq_polyOfList ms_q htq]; exact mkCycTriple_q_map _ _ _ _ _ _ _ _
  have hTd : T.d = m + 1 := rfl
  have hp1_val : (listEval pL 1 : ℝ) = T.p.poly.eval 1 := by
    rw [← polyOfList_eval, ← hp_eq, Polynomial.eval_map, ← map_one (Int.castRingHom ℝ),
      Polynomial.eval₂_at_apply]; simp
  have hq1_val : (listEval qL 1 : ℝ) = T.q.poly.eval 1 := by
    rw [← polyOfList_eval, ← hq_eq, Polynomial.eval_map, ← map_one (Int.castRingHom ℝ),
      Polynomial.eval₂_at_apply]; simp
  have hq1_pos : 0 < T.q.poly.eval 1 := triple_q_eval_one_pos T huc
  have hQP_R : T.delta * (polyOfList Q_P).map (Int.castRingHom ℝ) = (1 - X ^ P : ℝ[X]) ^ 3 := by
    have hZ := polyOfList_eq_of_listEq hQP
    rw [polyOfList_listMul, polyOfList_listPow, polyOfList_oneSubXPow hP] at hZ
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    rw [Polynomial.map_mul, hΔ, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X] at hmap
    exact hmap
  have hR_poly : (1 + X : ℝ[X]) * (polyOfList R).map (Int.castRingHom ℝ) =
      (C (4 * T.q.poly.eval 1) * T.p.poly.comp (-X) -
        C (T.p.poly.eval 1) * ((1 - X) ^ 2 * T.q.poly.comp (-X))) *
      (polyOfList Q_P).map (Int.castRingHom ℝ) := by
    have hZ := polyOfList_eq_of_listEq hR_eq
    rw [polyOfList_listMul, polyOfList_listMul, polyOfList_listSub, polyOfList_listScale,
      polyOfList_listScale, polyOfList_listMul, polyOfList_listCompNeg, polyOfList_listCompNeg] at hZ
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_comp,
      Polynomial.map_neg, Polynomial.map_X, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_ofNat] at hmap
    have h11 : (polyOfList [1, 1]).map (Int.castRingHom ℝ) = 1 + X := by
      simp [polyOfList, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
    have hsq : (polyOfList [1, -2, 1]).map (Int.castRingHom ℝ) = (1 - X) ^ 2 := by
      simp [polyOfList, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.map_X]; ring
    change (polyOfList [1, 1]).map (Int.castRingHom ℝ) * (polyOfList R).map (Int.castRingHom ℝ) =
      (C (4 * (listEval qL 1 : ℝ)) * ((polyOfList pL).map (Int.castRingHom ℝ)).comp (-X) -
        C (listEval pL 1 : ℝ) *
          ((polyOfList [1, -2, 1]).map (Int.castRingHom ℝ) *
            ((polyOfList qL).map (Int.castRingHom ℝ)).comp (-X))) *
      (polyOfList Q_P).map (Int.castRingHom ℝ) at hmap
    rw [h11, hsq, hp_eq, hq_eq, hp1_val, hq1_val] at hmap; exact hmap
  have hser_id : (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 *
      (PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T) =
      (((polyOfList R).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by
    have h1unit : IsUnit (1 + PowerSeries.X : PowerSeries ℝ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    apply h1unit.mul_left_cancel
    have hinv1 : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvSq : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hdelW : (T.delta : PowerSeries ℝ) * T.functionSeries =
        (((1 + X) ^ 3 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
      have hnu : T.nu = -1 := hodd.neg_one_pow
      rw [HGM.Triple.functionSeries, mul_left_comm,
        PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero),
        mul_one]
      congr 1; rw [hnu, map_neg, map_one, neg_one_mul]
      change -(((X - 1) ^ T.kappa1 * T.p.poly).comp (-X)) = _
      rw [hk1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp]; ring
    have hdel_fac : T.delta = (1 - X) ^ 3 * T.q.poly.comp (-X) := by
      change ((X + 1) ^ T.kappa2 * T.q.poly).comp (-X) = _
      rw [hk2, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp]; ring
    have h2lam : 2 * canonicalLambda T = T.p.poly.eval 1 / (4 * T.q.poly.eval 1) := by
      unfold canonicalLambda
      have hg1 : T.g.eval 1 = 8 * T.q.poly.eval 1 := by
        change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
        rw [hk2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]; ring
      rw [hg1]; field_simp [hq1_pos.ne']; ring
    have hcore : (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
        (PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T)) =
        PowerSeries.C (4 * T.q.poly.eval 1) * ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) -
        PowerSeries.C (T.p.poly.eval 1) *
          ((1 - PowerSeries.X) ^ 2 * ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
      have h1 : (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
          (PowerSeries.C (4 * T.q.poly.eval 1) *
            (T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4))) =
          PowerSeries.C (4 * T.q.poly.eval 1) * ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
        have hinv4 : (1 + PowerSeries.X : PowerSeries ℝ) ^ 4 * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4 = 1 := by
          rw [← mul_pow, hinv1, one_pow]
        calc (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
                (PowerSeries.C (4 * T.q.poly.eval 1) *
                  (T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4)))
            = PowerSeries.C (4 * T.q.poly.eval 1) *
                (((T.delta : PowerSeries ℝ) * T.functionSeries) *
                  ((1 + PowerSeries.X) * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4)) := by ring
          _ = PowerSeries.C (4 * T.q.poly.eval 1) *
                (((1 + PowerSeries.X) ^ 4 * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4) *
                  ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
              rw [hdelW]; simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
                Polynomial.coe_one, Polynomial.coe_X]; ring
          _ = PowerSeries.C (4 * T.q.poly.eval 1) * ((T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
              rw [hinv4, one_mul]
      have h2 : (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
          (PowerSeries.C (4 * T.q.poly.eval 1) *
            (PowerSeries.C (2 * canonicalLambda T) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹))) =
          PowerSeries.C (T.p.poly.eval 1) *
            ((1 - PowerSeries.X) ^ 2 * ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
        have hCprod : PowerSeries.C (4 * T.q.poly.eval 1) * PowerSeries.C (2 * canonicalLambda T) =
            PowerSeries.C (T.p.poly.eval 1) := by
          rw [← map_mul, h2lam, mul_div_cancel₀ _ (by linarith)]
        calc (1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) *
                (PowerSeries.C (4 * T.q.poly.eval 1) *
                  (PowerSeries.C (2 * canonicalLambda T) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹)))
            = (PowerSeries.C (4 * T.q.poly.eval 1) * PowerSeries.C (2 * canonicalLambda T)) *
                ((1 + PowerSeries.X) * (T.delta : PowerSeries ℝ) *
                  (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹) := by ring
          _ = PowerSeries.C (T.p.poly.eval 1) *
                (((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹) *
                  ((1 - PowerSeries.X) ^ 2 * ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ))) := by
              rw [hCprod, hdel_fac]
              simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
                Polynomial.coe_one, Polynomial.coe_X]
              ring
          _ = PowerSeries.C (T.p.poly.eval 1) *
                ((1 - PowerSeries.X) ^ 2 * ((T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
              rw [hinvSq, one_mul]
      dsimp only [separatingSeries]; rw [mul_sub, mul_sub, mul_sub, h1, h2]
    have hQP_ps : (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 =
        (T.delta : PowerSeries ℝ) * (((polyOfList Q_P).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by
      have := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) hQP_R
      simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X] using this.symm
    have hR_ps := congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) hR_poly
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C] at hR_ps
    rw [hQP_ps, hR_ps]
    calc (1 + PowerSeries.X) *
            ((T.delta : PowerSeries ℝ) *
              (((polyOfList Q_P).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
              (PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T))
        = ((1 + PowerSeries.X) *
            ((T.delta : PowerSeries ℝ) * (PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T))) *
          (((polyOfList Q_P).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by ring
      _ = _ := by rw [hcore]
  -- Invert `(1 - X^P)^3` and check nonnegativity on every residue class `m = k * P + r`:
  have hinv_ser : PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T =
      (((polyOfList R).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
        ((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3 := by
    have hinv : ((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3 * (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 = 1 := by
      rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hP.ne', sub_zero]
        exact one_ne_zero), one_pow]
    calc PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T
        = (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3 * (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3) *
            (PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T) := by rw [hinv, one_mul]
      _ = ((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3 *
            ((1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 *
              (PowerSeries.C (4 * T.q.poly.eval 1) * separatingSeries T)) := by ring
      _ = _ := by rw [hser_id, mul_comm]
  have hH_nn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (separatingSeries T) := by
    intro n
    set k := n / P
    set r := n % P
    have hr_lt : r < P := Nat.mod_lt n hP
    have hn_eq : n = k * P + r := by
      rw [mul_comm]; exact (Nat.div_add_mod n P).symm
    have hcoeff_n := congrArg (PowerSeries.coeff n) hinv_ser
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j i =>
        PowerSeries.coeff j ((((polyOfList R).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) *
          PowerSeries.coeff i (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3))] at hcoeff_n
    have hR_c : ∀ j, PowerSeries.coeff j ((((polyOfList R).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) =
        (listCoeff R j : ℝ) := fun j => by
      rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff]; rfl
    have hR_zero : ∀ j, 3 * P ≤ j → listCoeff R j = 0 := fun j hj => by
      rw [← polyOfList_coeff]; exact polyOfList_natDegree_lt_of_length_le hR_len j hj
    have hsum_3 : ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j ((((polyOfList R).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) *
          PowerSeries.coeff (n - j) (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) =
        ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2) * (listCoeff R r : ℝ) +
        (if 1 ≤ k then (((k * (k + 1) : ℕ) : ℝ) / 2) * (listCoeff R (P + r) : ℝ) else 0) +
        (if 2 ≤ k then ((((k - 1) * k : ℕ) : ℝ) / 2) * (listCoeff R (2 * P + r) : ℝ) else 0) := by
      let f : ℕ → ℝ := fun j =>
        PowerSeries.coeff (n - j) (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) * (listCoeff R j : ℝ)
      have hrew : (∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j ((((polyOfList R).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) *
            PowerSeries.coeff (n - j) (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3)) =
          ∑ j ∈ Finset.range (n + 1), f j :=
        Finset.sum_congr rfl fun j _ => by rw [hR_c, mul_comm]
      rw [hrew]
      have hsupp : ∀ j ∈ Finset.range (n + 1), j ≠ r → j ≠ P + r → j ≠ 2 * P + r → f j = 0 := by
        intro j hj hne0 hne1 hne2
        dsimp only [f]
        rw [coeff_inv_one_sub_X_pow_cube P hP]
        by_cases hj3 : 3 * P ≤ j
        · rw [hR_zero j hj3, Int.cast_zero, mul_zero]
        · have hndvd : ¬ P ∣ (n - j) := by
            intro hdvd
            have hj_le : j ≤ n := by rw [Finset.mem_range] at hj; omega
            obtain ⟨q, hq⟩ := hdvd
            have hmod_eq : j % P = r := by
              have hsum : j + P * q = P * k + r := by
                zify [hj_le] at hq ⊢; linarith [hn_eq]
              have hmod := congrArg (· % P) hsum
              dsimp only at hmod
              rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt] at hmod
              exact hmod
            have hdiv_lt : j / P < 3 := Nat.div_lt_of_lt_mul (by omega)
            have hj_dec : j = P * (j / P) + r := by
              have := Nat.div_add_mod j P; omega
            interval_cases (j / P)
            · exact hne0 (by omega)
            · exact hne1 (by omega)
            · exact hne2 (by omega)
          rw [if_neg hndvd, zero_mul]
      have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hfr : f r = ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2) * (listCoeff R r : ℝ) := by
        dsimp only [f]
        rw [coeff_inv_one_sub_X_pow_cube P hP, show n - r = P * k by rw [hn_eq, Nat.add_sub_cancel, mul_comm],
          if_pos (dvd_mul_right P k), Nat.mul_div_cancel_left k hP]
      have hf1 : 1 ≤ k → f (P + r) = (((k * (k + 1) : ℕ) : ℝ) / 2) * (listCoeff R (P + r) : ℝ) := by
        intro hk1; dsimp only [f]
        rw [coeff_inv_one_sub_X_pow_cube P hP, show n - (P + r) = P * (k - 1) by
          have hle1 : P + r ≤ n := by have : 1 * P ≤ k * P := Nat.mul_le_mul_right P hk1; linarith
          zify [hle1, hk1] at hn_eq ⊢; linarith,
          if_pos (dvd_mul_right P _), Nat.mul_div_cancel_left _ hP,
          show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
      have hf2 : 2 ≤ k → f (2 * P + r) = ((((k - 1) * k : ℕ) : ℝ) / 2) * (listCoeff R (2 * P + r) : ℝ) := by
        intro hk2; dsimp only [f]
        rw [coeff_inv_one_sub_X_pow_cube P hP, show n - (2 * P + r) = P * (k - 2) by
          have hle2 : 2 * P + r ≤ n := by have : 2 * P ≤ k * P := Nat.mul_le_mul_right P hk2; linarith
          zify [hle2, hk2] at hn_eq ⊢; linarith,
          if_pos (dvd_mul_right P _), Nat.mul_div_cancel_left _ hP,
          show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega]
      -- Split `k = 0`, `k = 1`, `k ≥ 2`:
      rcases k with _ | _ | k'
      · rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero, ← hfr]
        refine Finset.sum_eq_single r (fun j hj hne => hsupp j hj hne ?_ ?_) (fun h => (h hr_mem).elim)
        · rw [Finset.mem_range] at hj; omega
        · rw [Finset.mem_range] at hj; omega
      · rw [if_pos (by omega), if_neg (by omega), add_zero, ← hfr, ← hf1 (by omega)]
        have h1_mem : P + r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hsub : ({r, P + r} : Finset ℕ) ⊆ Finset.range (n + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hr_mem; exact h1_mem
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega)]
        · intro j hj hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          refine hsupp j hj hnot.1 hnot.2 ?_
          rw [Finset.mem_range] at hj; omega
      · rw [if_pos (by omega), if_pos (by omega), ← hfr, ← hf1 (by omega), ← hf2 (by omega)]
        have h1_mem : P + r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by nlinarith)
        have h2_mem : 2 * P + r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by nlinarith)
        have hsub : ({r, P + r, 2 * P + r} : Finset ℕ) ⊆ Finset.range (n + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl; exact hr_mem; exact h1_mem; exact h2_mem
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; ring
        · intro j hj hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hsupp j hj hnot.1 hnot.2.1 hnot.2.2
    -- Note that the quadratic formula holds uniformly for `k = 0`, `k = 1`, and `k ≥ 2`!
    have hquad_eq : 2 * (4 * T.q.poly.eval 1 * PowerSeries.coeff n (separatingSeries T)) =
        (((listCoeff R r + listCoeff R (P + r) + listCoeff R (2 * P + r)) * (k : ℤ) ^ 2 +
          (3 * listCoeff R r + listCoeff R (P + r) - listCoeff R (2 * P + r)) * (k : ℤ) +
          2 * listCoeff R r : ℤ) : ℝ) := by
      rw [hcoeff_n, hsum_3]
      rcases k with _ | _ | k'
      · simp only [show ¬ 1 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, ↓reduceIte]
        push_cast; ring
      · simp only [show 1 ≤ 1 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte]
        push_cast; ring
      · simp only [show 1 ≤ k' + 2 by omega, show 2 ≤ k' + 2 by omega, ↓reduceIte,
          show k' + 2 - 1 = k' + 1 by omega]
        push_cast; ring
    have hquad_r : checkQuadNonneg
        (listCoeff R r + listCoeff R (P + r) + listCoeff R (2 * P + r))
        (3 * listCoeff R r + listCoeff R (P + r) - listCoeff R (2 * P + r))
        (2 * listCoeff R r) = true := by
      simp only [checkInfSep, List.all_eq_true, List.mem_range] at hsep
      exact hsep r hr_lt
    have hnn_Z := checkQuadNonneg_sound hquad_r k
    have hnn_R : (0 : ℝ) ≤ 2 * (4 * T.q.poly.eval 1 * PowerSeries.coeff n (separatingSeries T)) := by
      rw [hquad_eq]; exact_mod_cast hnn_Z
    have hpos : (0 : ℝ) < 8 * T.q.poly.eval 1 := by linarith
    have hprod : 0 ≤ (8 * T.q.poly.eval 1) * PowerSeries.coeff n (separatingSeries T) := by
      linarith [hnn_R]
    exact nonneg_of_mul_nonneg_right hprod hpos
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_infinite T hLor huc (by rw [hTd]; omega) hk1 hk2).2 hH_nn
  have hq1_eq : T.traceDifference = (q_vec ⟨1, by omega⟩ : ℝ) := by
    rw [← orthogonalForm_e_X_e T hodd]
    have hΔv : (polyOfVec (vecOfList (mkDeltaList ms_q (m + 1)) (m + 2))).map (Int.castRingHom ℝ) = T.delta := by
      rw [polyOfVec_vecOfList hdl]; exact hΔ
    have hNv : (polyOfVec (vecOfList (mkNegFList ms_p (m + 1)) (m + 2))).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
      rw [polyOfVec_vecOfList hnl]; exact hN
    have hm1 := orbit_moments_eq T hodd rfl (vecOfList (mkDeltaList ms_q (m + 1)) (m + 2))
      (vecOfList (mkNegFList ms_p (m + 1)) (m + 2)) q_vec hΔv hNv hd0 hrec 1 (by rw [hTd]; omega)
    simpa using hm1
  have hδ : 2 < |T.traceDifference| := by
    rw [hq1_eq, ← Int.cast_abs]; exact_mod_cast hq1_gt
  obtain ⟨hdense, hthin⟩ := thin_of_projective_free_product T hodd (by rw [hTd]; omega) (cycProdZ ms_p) (cycProdZ ms_q)
    (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) hδ hfree
  exact ⟨hLor, hH_nn, hfree, hcop, hdense, hthin⟩

end HGM.Lorentzian.SeparatorCert
