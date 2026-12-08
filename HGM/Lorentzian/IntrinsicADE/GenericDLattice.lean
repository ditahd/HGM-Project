import HGM.Lorentzian.Classification.McKeeSmythLattice

/-!
# The integral orbit lattice of a generic D seed

Write the signed coordinate vectors of the negative cycle as `e(a)`,
so that `e(a + m) = -e(a)`. The Gram matrix of the first `m` differences
`e(a) - e(a + j)` is the seed moment matrix. Since `j` is coprime to
`2*m`, paths of step `j` join every pair of signed coordinate vectors.
Telescoping along these paths gives integral generation of the even-sum lattice.
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.RootLatticeADE
open HGM.Lorentzian.Classification HGM.Lorentzian.McKeeSmyth

namespace HGM.Lorentzian

/-- Toeplitz orbit Gram matrix with the first raw seed polynomial as denominator. -/
def genericDGram (m j : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i k =>
  InterlacingData.momentSeq (GenericSeed.D m j).rawPair.2 (GenericSeed.D m j).rawPair.1 m
    (Int.natAbs ((i.val : ℤ) - k.val))

namespace GenericDLattice

variable {m j : ℕ}

private theorem moment (hj : 1 ≤ j) (hjm : j < m) {k : ℕ} (hk : k < m) :
    InterlacingData.momentSeq (GenericSeed.D m j).rawPair.2 (GenericSeed.D m j).rawPair.1 m k =
      (if k = 0 then 2 else 0) - (if k = j then 1 else 0) +
        (if k = m - j then 1 else 0) := by
  cases k with
  | zero => simp [InterlacingData.momentSeq, show 0 ≠ j by omega, show 0 ≠ m - j by omega]
  | succ k =>
    let P := (GenericSeed.D m j).rawPair.2
    let Q := (GenericSeed.D m j).rawPair.1
    have hPQ : P - Q = X ^ j - X ^ (m - j) - 1 - 1 := by
      dsimp [P, Q, GenericSeed.rawPair]
      have hpow : (X ^ m : ℤ[X]) = X ^ j * X ^ (m - j) := by
        rw [← pow_add, show j + (m - j) = m by omega]
      rw [hpow]
      ring
    rw [InterlacingData.momentSeq_succ_le _ _ _ _ (by omega)]
    have hs : ∑ t ∈ Finset.Ico 1 (k + 1), Q.coeff (m - t) *
        InterlacingData.momentSeq P Q m (k + 1 - t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      obtain ⟨ht1, htk⟩ := Finset.mem_Ico.mp ht
      simp [Q, GenericSeed.rawPair, coeff_X_pow, coeff_one, show m - t ≠ m by omega,
        show m - t ≠ 0 by omega]
    rw [hs, sub_zero, hPQ]
    simp only [coeff_sub, coeff_X_pow, coeff_one, if_neg (show m - (k + 1) ≠ 0 by omega),
      if_neg (show k + 1 ≠ 0 by omega), sub_zero]
    split_ifs <;> omega

/-- Signed coordinate of the negative cycle after `a` steps. -/
def axis (hm : 0 < m) (a : ℕ) : Fin m → ℤ :=
  (-1 : ℤ) ^ (a / m) • Pi.single ⟨a % m, Nat.mod_lt _ hm⟩ 1

theorem axis_small (hm : 0 < m) {a : ℕ} (ha : a < m) :
    axis hm a = Pi.single ⟨a, ha⟩ 1 := by
  simp [axis, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha]

theorem axis_shift (hm : 0 < m) (a : ℕ) : axis hm (a + m) = -axis hm a := by
  simp [axis, Nat.add_div_right _ hm, pow_succ]

private theorem axis_large (hm : 0 < m) {a : ℕ} (ha : m ≤ a) (ha' : a < 2 * m) :
    axis hm a = -Pi.single ⟨a - m, by omega⟩ 1 := by
  rw [← axis_small hm (show a - m < m by omega), ← axis_shift, Nat.sub_add_cancel ha]

/-- The finite orbit generators as columns of an integer matrix. -/
def roots (hm : 0 < m) (j : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun t a =>
  (axis hm a.val - axis hm (a.val + j)) t

private theorem axis_dot (hm : 0 < m) {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m) :
    stdDot (axis hm a) (axis hm b) =
      if a = b then 1 else if a + m = b ∨ b + m = a then -1 else 0 := by
  change dotProduct _ _ = _
  rcases lt_or_ge a m with ha' | ha' <;> rcases lt_or_ge b m with hb' | hb'
  · rw [axis_small hm ha', axis_small hm hb']
    simp only [single_dotProduct, one_mul, Pi.single_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · rw [axis_small hm ha', axis_large hm hb' hb]
    simp only [dotProduct_neg, single_dotProduct, one_mul, Pi.single_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · rw [axis_large hm ha' ha, axis_small hm hb']
    simp only [neg_dotProduct, single_dotProduct, one_mul, Pi.single_apply, Fin.mk.injEq]
    split_ifs <;> omega
  · rw [axis_large hm ha' ha, axis_large hm hb' hb]
    simp only [neg_dotProduct, dotProduct_neg, single_dotProduct, one_mul, Pi.single_apply,
      Fin.mk.injEq, neg_neg]
    split_ifs <;> omega

private theorem col_dot_le (hm : 0 < m) (hj : 1 ≤ j) (hjm : j < m)
    (a b : Fin m) (hab : a.val ≤ b.val) :
    stdDot ((roots hm j).col a) ((roots hm j).col b) = genericDGram m j a b := by
  change stdDot (axis hm a.val - axis hm (a.val + j))
    (axis hm b.val - axis hm (b.val + j)) = _
  have ha := a.isLt
  have hb := b.isLt
  have hd : Int.natAbs ((a.val : ℤ) - b.val) = b.val - a.val := by omega
  simp only [genericDGram, hd, moment hj hjm (show b.val - a.val < m by omega),
    stdDot_sub_left, stdDot_sub_right]
  rw [axis_dot hm (by omega) (by omega), axis_dot hm (by omega) (by omega),
    axis_dot hm (by omega) (by omega), axis_dot hm (by omega) (by omega)]
  simp only [if_neg (show ¬(a.val + m = b.val ∨ b.val + m = a.val) by omega),
    if_neg (show ¬(a.val + j + m = b.val + j ∨ b.val + j + m = a.val + j) by omega),
    if_neg (show a.val ≠ b.val + j by omega),
    if_neg (show ¬(a.val + j + m = b.val ∨ b.val + m = a.val + j) by omega),
    show (a.val + m = b.val + j ∨ b.val + j + m = a.val) ↔ b.val - a.val = m - j by omega,
    show a.val + j = b.val ↔ b.val - a.val = j by omega,
    show a.val + j = b.val + j ↔ b.val - a.val = 0 by omega,
    show a.val = b.val ↔ b.val - a.val = 0 by omega]
  split_ifs <;> omega

theorem roots_gram (hm : 0 < m) (hj : 1 ≤ j) (hjm : j < m) :
    (roots hm j).transpose * roots hm j = genericDGram m j := by
  ext a b
  change stdDot ((roots hm j).col a) ((roots hm j).col b) = _
  rcases le_total a.val b.val with hab | hba
  · exact col_dot_le hm hj hjm a b hab
  · rw [stdDot_symm, col_dot_le hm hj hjm b a hba]
    unfold genericDGram
    congr 1
    omega

private theorem col_mem (hm : 0 < m) (hjm : j < m) (a : Fin m) :
    (roots hm j).col a ∈ DM_lat m := by
  change Even (∑ t : Fin m, (axis hm a.val - axis hm (a.val + j)) t)
  rw [axis_small hm a.isLt]
  rcases lt_or_ge (a.val + j) m with ha | ha
  · rw [axis_small hm ha]
    simp [Pi.single_apply, Finset.sum_sub_distrib]
  · rw [axis_large hm ha (by omega), sub_neg_eq_add]
    simp [Pi.single_apply, Finset.sum_add_distrib]

private theorem step_mem (hm : 0 < m) (j a : ℕ) :
    axis hm a - axis hm (a + j) ∈ (roots hm j).mulVecLin.range := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < m
    · refine ⟨Pi.single ⟨a, ha⟩ 1, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_single_one]
      rfl
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + m := ⟨a - m, by omega⟩
      rw [show b + m + j = (b + j) + m by omega, axis_shift, axis_shift,
        show -axis hm b - -axis hm (b + j) = -(axis hm b - axis hm (b + j)) by abel]
      exact (roots hm j).mulVecLin.range.neg_mem (ih b (by omega))

private theorem reaches (hm : 0 < m) (hc : j.Coprime (2 * m)) (a : ℕ) :
    ∃ n : ℕ, axis hm (j * n) = axis hm a := by
  have hp : Function.Periodic (axis hm) (2 * m) := by
    intro t
    rw [show t + 2 * m = t + m + m by omega, axis_shift, axis_shift, neg_neg]
  let f : Fin (2 * m) → Fin (2 * m) := fun x => ⟨j * x.val % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro x y h
    have he : Nat.ModEq (2 * m) (j * x.val) (j * y.val) := congrArg Fin.val h
    have hh := Nat.ModEq.cancel_left_of_coprime hc.symm he
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using hh)
  obtain ⟨n, hn⟩ := Finite.surjective_of_injective hinj ⟨a % (2 * m), Nat.mod_lt _ (by omega)⟩
  have he : (j * n.val) % (2 * m) = a % (2 * m) := congrArg Fin.val hn
  refine ⟨n.val, ?_⟩
  rw [← hp.map_mod_nat (j * n.val), he, hp.map_mod_nat]

private theorem diff_mem (hm : 0 < m) (hc : j.Coprime (2 * m)) (a : ℕ) :
    axis hm 0 - axis hm a ∈ (roots hm j).mulVecLin.range := by
  obtain ⟨n, hn⟩ := reaches hm hc a
  rw [← hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← sub_add_sub_cancel (axis hm 0) (axis hm (j * n)) (axis hm (j * n + j))]
    exact (roots hm j).mulVecLin.range.add_mem ih (step_mem hm j (j * n))

/-- The first `m` orbit differences generate exactly the integral even-sum lattice. -/
theorem roots_range (hm : 0 < m) (hjm : j < m) (hc : j.Coprime (2 * m)) :
    (roots hm j).mulVecLin.range = DM_lat m := by
  let L := (roots hm j).mulVecLin.range
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [pi_eq_sum_univ' v, map_sum]
    refine (DM_lat m).sum_mem fun a _ => ?_
    rw [map_smul, Matrix.mulVecLin_apply, mulVec_single_one]
    exact (DM_lat m).smul_mem _ (col_mem hm hjm a)
  · intro x hx
    have htwo : axis hm 0 + axis hm 0 ∈ L := by
      simpa only [axis_shift, sub_neg_eq_add] using diff_mem hm hc (0 + m)
    have hsum : (∑ i : Fin m, x i) • axis hm 0 ∈ L := by
      obtain ⟨s, hs⟩ := hx
      rw [hs, add_smul, ← smul_add]
      exact L.smul_mem s htwo
    have hd : (∑ i : Fin m, x i • (axis hm 0 - Pi.single i 1)) ∈ L := by
      refine L.sum_mem fun i _ => L.smul_mem _ ?_
      simpa only [axis_small hm i.isLt] using diff_mem hm hc i.val
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← pi_eq_sum_univ'] at hd
    simpa only [sub_sub_cancel] using L.sub_mem hsum hd

/-- A square integer matrix mapping onto the even-sum lattice has zero left
kernel, since its range contains twice each coordinate vector. -/
private theorem injective (A : Matrix (Fin m) (Fin m) ℤ) (hr : A.mulVecLin.range = DM_lat m) :
    Function.Injective A.mulVecLin := by
  have hdet : A.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hv
    funext i
    have hi : Pi.single i (2 : ℤ) ∈ A.mulVecLin.range := by
      rw [hr]
      change Even (∑ t : Fin m, (Pi.single i (2 : ℤ) : Fin m → ℤ) t)
      simp [Pi.single_apply]
    obtain ⟨w, hw⟩ := hi
    have hzero : dotProduct v (Pi.single i (2 : ℤ)) = 0 := by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hvA, zero_dotProduct]
    simpa using hzero
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ hv =>
    Matrix.eq_zero_of_mulVec_eq_zero hdet hv)

end GenericDLattice

/-- An admissible generic D seed identifies its raw moment lattice integrally
and isometrically with the whole standard D lattice, including in rank three. -/
theorem genericD_lattice {m j : ℕ} (h : (GenericSeed.D m j).Admissible) :
    ∃ Φ : (Fin m → ℤ) ≃ₗ[ℤ] DM_lat m, ∀ u v,
      stdDot (Φ u).val (Φ v).val = BZ (genericDGram m j) u v := by
  obtain ⟨hm, hj, hjm, hc⟩ := h
  have hm' : 0 < m := by omega
  let A := GenericDLattice.roots hm' j
  have hr : A.mulVecLin.range = DM_lat m := GenericDLattice.roots_range hm' hjm hc
  refine ⟨(LinearEquiv.ofInjective A.mulVecLin (GenericDLattice.injective A hr)).trans
    (LinearEquiv.ofEq _ _ hr), ?_⟩
  intro u v
  change dotProduct (A.mulVec u) (A.mulVec v) = dotProduct u ((genericDGram m j).mulVec v)
  rw [← GenericDLattice.roots_gram hm' hj hjm, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]

end HGM.Lorentzian
