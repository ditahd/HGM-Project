import HGM.Lorentzian.Poincare.CertCore
import HGM.Lorentzian.Polyhedral.CertFast
import HGM.Lorentzian.Poincare.Geometry

/-!
# Soundness Bridge for Pure-`Nat` `HGM.Lorentzian.PoincareCertCore` (`A1.1.1.3.5_B2.30`)

Proves exact per-shard soundness lemmas bridging every zero-Mathlib pure-`Nat` checker in
`HGM.Lorentzian.PoincareCertCore` (`checkDagSteps`, `checkFacetsRange`, `checkPtsStrictInc`,
`checkGenuineRepsShard`, `checkPairingsShard`, `checkRidgesShard`, `checkCyclesRange`,
`checkCycleCoverageShard`) to `HGM.Lorentzian.PoincareBarrier.PoincareDirichletCertD2Core`.
-/

noncomputable section

open Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.PolyhedralBarrier
open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareBarrier
open HGM.Lorentzian.PoincareGeometry
open scoped BigOperators

namespace HGM.Lorentzian.PoincareCertFast

/-! ### 1. Pure-`Nat` Vector, Matrix & `D_2` Index Soundness Lemmas -/

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
private theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl

private lemma nat_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.noConfusion h
  omega

private lemma nat_blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have h1 : ¬ (a < b) := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; exact Bool.noConfusion h
  omega

private lemma nat_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; rw [Nat.beq_eq.mpr heq] at h; exact Bool.noConfusion h

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b :=
  ⟨nat_beq_false, fun hne => by
    cases h : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp h) hne⟩

private lemma nat_blt_false_iff {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a :=
  ⟨nat_blt_false, fun hle => by
    cases h : Nat.blt a b with
    | false => rfl
    | true => have := Nat.blt_eq.mp h; omega⟩

theorem SVec9.dot_eq_zero_of_check {a b : SVec9} (h : a.dotEqZero b = true) :
    dotProduct a.toFin9 b.toFin9 = 0 := by
  rw [← SVec9.dotPair_eq]
  simp only [SVec9.dotEqZero, Nat.beq_eq] at h
  have hZ : ((a.dotPair b).1 : ℤ) = ((a.dotPair b).2 : ℤ) := by exact_mod_cast h
  linarith

theorem SVec9.B_self_ge_zero_of_QGeZero {c : SVec9} (h : c.QGeZero = true) :
    0 ≤ B_Z c.toFin9 c.toFin9 := by
  simp only [SVec9.QGeZero, Nat.ble_eq, nat_add_eq] at h
  have hZ : ((c.p.Qneg : ℤ) + (c.m.Qneg : ℤ) + (c.p.Bpos c.m : ℤ)) ≤
      ((c.p.Qpos : ℤ) + (c.m.Qpos : ℤ) + (c.p.Bneg c.m : ℤ)) := by exact_mod_cast h
  have h2 : B_Z c.toFin9 c.toFin9 =
      2 * (((c.p.Qpos : ℤ) + (c.m.Qpos : ℤ) + (c.p.Bneg c.m : ℤ)) -
           ((c.p.Qneg : ℤ) + (c.m.Qneg : ℤ) + (c.p.Bpos c.m : ℤ))) := by
    rw [← SVec9.Bpair_eq]
    simp only [SVec9.Bpair, NVec9.Bpos, NVec9.Bneg, NVec9.Qpos, NVec9.Qneg, nat_add_eq, nat_mul_eq]
    push_cast; ring
  linarith

theorem SVec9.signedSmul_toFin9 (pos : Bool) (c : ℕ) (v : SVec9) :
    (v.signedSmul pos c).toFin9 = (if pos then (c : ℤ) else -(c : ℤ)) • v.toFin9 := by
  cases pos
  · simp [SVec9.signedSmul, SVec9.neg_toFin9, SVec9.smul_toFin9]
  · simp [SVec9.signedSmul, SVec9.smul_toFin9]

theorem SVec9.eq_of_eqv {a b : SVec9} (h : a.eqv b = true) : a.toFin9 = b.toFin9 := by
  have heq := NVec9.eq_of_beq h
  rw [NVec9.add_toFin9, NVec9.add_toFin9] at heq
  ext i
  have hi := congrFun heq i
  simp only [Pi.add_apply] at hi
  simp only [SVec9.toFin9, Pi.sub_apply]
  linarith

/-- Strict lexicographic order on `Fin 9 → ℤ`. -/
def LexVecLt (u v : Fin 9 → ℤ) : Prop :=
  ∃ i : Fin 9, (∀ j : Fin 9, j < i → u j = v j) ∧ u i < v i

theorem LexVecLt.irrefl (u : Fin 9 → ℤ) : ¬ LexVecLt u u := by
  rintro ⟨i, _, hi⟩; exact lt_irrefl _ hi

theorem LexVecLt.trans {u v w : Fin 9 → ℤ} (h1 : LexVecLt u v) (h2 : LexVecLt v w) :
    LexVecLt u w := by
  rcases h1 with ⟨i, hi_eq, hi_lt⟩
  rcases h2 with ⟨j, hj_eq, hj_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (hk.trans hij)), by rw [← hj_eq i hij]; exact hi_lt⟩
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), hi_lt.trans hj_lt⟩
  · exact ⟨j, fun k hk => (hi_eq k (hk.trans hji)).trans (hj_eq k hk), by rw [hi_eq j hji]; exact hj_lt⟩

private lemma intLt_sound {ap am bp bm : ℕ} (h : intLt ap am bp bm = true) :
    (ap : ℤ) - (am : ℤ) < (bp : ℤ) - (bm : ℤ) := by
  simp only [intLt, Nat.blt_eq, nat_add_eq] at h
  have hZ : (ap : ℤ) + (bm : ℤ) < (am : ℤ) + (bp : ℤ) := by exact_mod_cast h
  linarith

private lemma intEq_sound {ap am bp bm : ℕ} (h : intEq ap am bp bm = true) :
    (ap : ℤ) - (am : ℤ) = (bp : ℤ) - (bm : ℤ) := by
  simp only [intEq, Nat.beq_eq, nat_add_eq] at h
  have hZ : (ap : ℤ) + (bm : ℤ) = (am : ℤ) + (bp : ℤ) := by exact_mod_cast h
  linarith

private lemma lex_branch_aux {ap am bp bm : ℕ} {cond : Bool}
    (h : (if intLt ap am bp bm then true else if !intEq ap am bp bm then false else cond) = true) :
    ((ap : ℤ) - (am : ℤ) < (bp : ℤ) - (bm : ℤ)) ∨
    ((ap : ℤ) - (am : ℤ) = (bp : ℤ) - (bm : ℤ) ∧ cond = true) := by
  cases hlt : intLt ap am bp bm with
  | true => exact Or.inl (intLt_sound hlt)
  | false =>
    rw [hlt] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases heq : intEq ap am bp bm with
    | true =>
      rw [heq] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr ⟨intEq_sound heq, h⟩
    | false => rw [heq] at h; simp at h

theorem SVec9.lexLt_sound {a b : SVec9} (h : a.lexLt b = true) : LexVecLt a.toFin9 b.toFin9 := by
  unfold SVec9.lexLt at h
  have hcoord : ∀ (k : Fin 9), a.toFin9 k = (a.p.toFin9 k) - (a.m.toFin9 k) := fun _ => rfl
  rcases lex_branch_aux h with h0 | ⟨e0, h⟩
  · exact ⟨⟨0, by decide⟩, fun j hj => absurd hj (Nat.not_lt_zero _), h0⟩
  rcases lex_branch_aux h with h1 | ⟨e1, h⟩
  · refine ⟨⟨1, by decide⟩, fun j hj => ?_, h1⟩
    match j, hj with | ⟨0, _⟩, _ => exact e0
  rcases lex_branch_aux h with h2 | ⟨e2, h⟩
  · refine ⟨⟨2, by decide⟩, fun j hj => ?_, h2⟩
    match j, hj with | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1
  rcases lex_branch_aux h with h3 | ⟨e3, h⟩
  · refine ⟨⟨3, by decide⟩, fun j hj => ?_, h3⟩
    match j, hj with | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1 | ⟨2, _⟩, _ => exact e2
  rcases lex_branch_aux h with h4 | ⟨e4, h⟩
  · refine ⟨⟨4, by decide⟩, fun j hj => ?_, h4⟩
    match j, hj with | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1 | ⟨2, _⟩, _ => exact e2 | ⟨3, _⟩, _ => exact e3
  rcases lex_branch_aux h with h5 | ⟨e5, h⟩
  · refine ⟨⟨5, by decide⟩, fun j hj => ?_, h5⟩
    match j, hj with
    | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1 | ⟨2, _⟩, _ => exact e2
    | ⟨3, _⟩, _ => exact e3 | ⟨4, _⟩, _ => exact e4
  rcases lex_branch_aux h with h6 | ⟨e6, h⟩
  · refine ⟨⟨6, by decide⟩, fun j hj => ?_, h6⟩
    match j, hj with
    | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1 | ⟨2, _⟩, _ => exact e2
    | ⟨3, _⟩, _ => exact e3 | ⟨4, _⟩, _ => exact e4 | ⟨5, _⟩, _ => exact e5
  rcases lex_branch_aux h with h7 | ⟨e7, h⟩
  · refine ⟨⟨7, by decide⟩, fun j hj => ?_, h7⟩
    match j, hj with
    | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1 | ⟨2, _⟩, _ => exact e2
    | ⟨3, _⟩, _ => exact e3 | ⟨4, _⟩, _ => exact e4 | ⟨5, _⟩, _ => exact e5 | ⟨6, _⟩, _ => exact e6
  refine ⟨⟨8, by decide⟩, fun j hj => ?_, intLt_sound h⟩
  match j, hj with
  | ⟨0, _⟩, _ => exact e0 | ⟨1, _⟩, _ => exact e1 | ⟨2, _⟩, _ => exact e2
  | ⟨3, _⟩, _ => exact e3 | ⟨4, _⟩, _ => exact e4 | ⟨5, _⟩, _ => exact e5
  | ⟨6, _⟩, _ => exact e6 | ⟨7, _⟩, _ => exact e7

private theorem J_cartan_formula_fast :
    ∀ i j : Fin 9,
      J_mat_A1_1_1_3_5_B2_30 i j = -(if i = j then (1 : ℤ) else 0) -
        p_A1_1_1_3_5_B2_30 i * (Q_UA7.mulVec p_A1_1_1_3_5_B2_30) j := by
  decide +kernel

private theorem rowMulJ_toFin9 {p fp r : SVec9}
    (hp : p.toFin9 = p_A1_1_1_3_5_B2_30) (hfp : fp.toFin9 = Q_UA7.mulVec p_A1_1_1_3_5_B2_30) :
    (rowMulJ p fp r).toFin9 = fun j => -r.toFin9 j - dotProduct r.toFin9 p_A1_1_1_3_5_B2_30 * (Q_UA7.mulVec p_A1_1_1_3_5_B2_30) j := by
  unfold rowMulJ
  rw [SVec9.norm_toFin9, SVec9.add_toFin9, SVec9.neg_toFin9]
  have hdp : ((r.dotPair p).1 : ℤ) - ((r.dotPair p).2 : ℤ) = dotProduct r.toFin9 p_A1_1_1_3_5_B2_30 := by
    rw [← hp]; exact SVec9.dotPair_eq r p
  cases hle : Nat.ble (r.dotPair p).2 (r.dotPair p).1 with
  | true =>
    have hle' : (r.dotPair p).2 ≤ (r.dotPair p).1 := Nat.ble_eq.mp hle
    ext j
    simp only [Pi.add_apply, Pi.neg_apply, SVec9.neg_toFin9, SVec9.smul_toFin9, Pi.smul_apply,
      smul_eq_mul, hfp, nat_sub_eq]
    have hsub : (((r.dotPair p).1 - (r.dotPair p).2 : ℕ) : ℤ) = ((r.dotPair p).1 : ℤ) - ((r.dotPair p).2 : ℤ) :=
      Nat.cast_sub hle'
    rw [hsub, hdp]; ring
  | false =>
    have hgt : (r.dotPair p).1 ≤ (r.dotPair p).2 := (nat_ble_false hle).le
    ext j
    simp only [Pi.add_apply, Pi.neg_apply, SVec9.smul_toFin9, Pi.smul_apply, smul_eq_mul, hfp, nat_sub_eq]
    have hsub : (((r.dotPair p).2 - (r.dotPair p).1 : ℕ) : ℤ) = ((r.dotPair p).2 : ℤ) - ((r.dotPair p).1 : ℤ) :=
      Nat.cast_sub hgt
    rw [hsub, ← hdp]; ring

theorem mulJRightFast_toMatrix {p fp : SVec9} (M : SMat9)
    (hp : p.toFin9 = p_A1_1_1_3_5_B2_30) (hfp : fp.toFin9 = Q_UA7.mulVec p_A1_1_1_3_5_B2_30) :
    (mulJRightFast p fp M).toMatrix = M.toMatrix * J_mat_A1_1_1_3_5_B2_30 := by
  ext i j
  have hrow : (mulJRightFast p fp M).toMatrix i j =
      (rowMulJ p fp ⟨M.p.row i, M.m.row i⟩).toFin9 j := by
    fin_cases i <;> rfl
  rw [hrow, rowMulJ_toFin9 hp hfp]
  simp only [Matrix.mul_apply, J_cartan_formula_fast, dotProduct, mul_sub, mul_neg, mul_ite, mul_one,
    mul_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hMr : ∀ k : Fin 9, (SVec9.mk (M.p.row i) (M.m.row i)).toFin9 k = M.toMatrix i k := fun _ => rfl
  simp only [hMr, Finset.sum_mul, mul_assoc]

theorem mulKRightFast_toMatrix {p fp : SVec9} (useJ : Bool) (M : SMat9)
    (hp : p.toFin9 = p_A1_1_1_3_5_B2_30) (hfp : fp.toFin9 = Q_UA7.mulVec p_A1_1_1_3_5_B2_30) :
    (mulKRightFast p fp useJ M).toMatrix = M.toMatrix * (if useJ then J_mat_A1_1_1_3_5_B2_30 else 1) := by
  cases useJ
  · simp [mulKRightFast]
  · simp [mulKRightFast, mulJRightFast_toMatrix M hp hfp]

/-! ### 2. `D_2` Index Algebra (`xor2Bit`, `d2ActIdx`, `canonD2Pair`) -/

lemma xor2Bit_lt {a b : ℕ} (ha : a < 4) (hb : b < 4) : xor2Bit a b < 4 := by
  interval_cases a <;> interval_cases b <;> decide

lemma xor2Bit_zero_left {b : ℕ} (hb : b < 4) : xor2Bit 0 b = b := by
  interval_cases b <;> rfl

lemma xor2Bit_invol {a b : ℕ} (ha : a < 4) (hb : b < 4) : xor2Bit a (xor2Bit a b) = b := by
  interval_cases a <;> interval_cases b <;> rfl

lemma xor2Bit_comm {a b : ℕ} (ha : a < 4) (hb : b < 4) : xor2Bit a b = xor2Bit b a := by
  interval_cases a <;> interval_cases b <;> rfl

lemma xor2Bit_assoc {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    xor2Bit a (xor2Bit b c) = xor2Bit (xor2Bit a b) c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> rfl

lemma d2ActIdx_lt {m idx : ℕ} (hm : m < 4) (hi : idx < 4372) : d2ActIdx m idx < 4372 := by
  simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have hx := xor2Bit_lt hm (Nat.mod_lt idx (by decide))
  omega

lemma d2ActIdx_zero {idx : ℕ} : d2ActIdx 0 idx = idx := by
  simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  rw [xor2Bit_zero_left (Nat.mod_lt idx (by decide))]; omega

lemma d2ActIdx_invol {m idx : ℕ} (hm : m < 4) : d2ActIdx m (d2ActIdx m idx) = idx := by
  simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have hx := xor2Bit_lt hm (Nat.mod_lt idx (by decide))
  have hdiv : (4 * (idx / 4) + xor2Bit m (idx % 4)) / 4 = idx / 4 := by omega
  have hmod : (4 * (idx / 4) + xor2Bit m (idx % 4)) % 4 = xor2Bit m (idx % 4) := by omega
  rw [hdiv, hmod, xor2Bit_invol hm (Nat.mod_lt idx (by decide))]; omega

lemma d2ActIdx_comp {m₁ m₂ idx : ℕ} (h1 : m₁ < 4) (h2 : m₂ < 4) :
    d2ActIdx m₁ (d2ActIdx m₂ idx) = d2ActIdx (xor2Bit m₁ m₂) idx := by
  simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have hx := xor2Bit_lt h2 (Nat.mod_lt idx (by decide))
  have hdiv : (4 * (idx / 4) + xor2Bit m₂ (idx % 4)) / 4 = idx / 4 := by omega
  have hmod : (4 * (idx / 4) + xor2Bit m₂ (idx % 4)) % 4 = xor2Bit m₂ (idx % 4) := by omega
  rw [hdiv, hmod, xor2Bit_assoc h1 h2 (Nat.mod_lt idx (by decide))]

lemma d2ActIdx_inj {m a b : ℕ} (hm : m < 4) (h : d2ActIdx m a = d2ActIdx m b) : a = b := by
  have := congrArg (d2ActIdx m) h
  rwa [d2ActIdx_invol hm, d2ActIdx_invol hm] at this

lemma d2ActIdx_four_mul {m k : ℕ} (hm : m < 4) : d2ActIdx m (4 * k) = 4 * k + m := by
  simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
  have hdiv : (4 * k) / 4 = k := by omega
  have hmod : (4 * k) % 4 = 0 := by omega
  rw [hdiv, hmod]
  have : xor2Bit m 0 = m := by interval_cases m <;> rfl
  rw [this]

private def PairLe (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

private lemma pairLe_refl (x : ℕ × ℕ) : PairLe x x := Or.inr ⟨rfl, le_rfl⟩

private lemma pairLe_trans {x y z : ℕ × ℕ} (h1 : PairLe x y) (h2 : PairLe y z) : PairLe x z := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a.symm ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, h1b.trans h2b⟩

private lemma pairLe_antisymm {x y : ℕ × ℕ} (h1 : PairLe x y) (h2 : PairLe y x) : x = y := by
  ext <;> rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> omega

private lemma minPair_spec (x y : ℕ × ℕ) :
    (minPair x y = x ∨ minPair x y = y) ∧ PairLe (minPair x y) x ∧ PairLe (minPair x y) y := by
  unfold minPair
  cases h1 : Nat.blt x.1 y.1 with
  | true =>
    have hlt : x.1 < y.1 := Nat.blt_eq.mp h1
    exact ⟨Or.inl rfl, pairLe_refl x, Or.inl hlt⟩
  | false =>
    have hge : y.1 ≤ x.1 := nat_blt_false h1
    cases h2 : (Nat.beq x.1 y.1 && Nat.blt x.2 y.2) with
    | true =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h2
      exact ⟨Or.inl rfl, pairLe_refl x, Or.inr ⟨h2.1, h2.2.le⟩⟩
    | false =>
      simp only [Bool.and_eq_false_iff, nat_beq_false_iff, nat_blt_false_iff] at h2
      refine ⟨Or.inr rfl, ?_, pairLe_refl y⟩
      dsimp only [PairLe]
      rcases h2 with hne | hle
      · exact Or.inl (by omega)
      · by_cases heq : y.1 = x.1
        · exact Or.inr ⟨heq, by omega⟩
        · exact Or.inl (by omega)

lemma sortPair_comm (a b : ℕ) : sortPair a b = sortPair b a := by
  unfold sortPair
  cases h1 : Nat.ble a b <;> cases h2 : Nat.ble b a
  · have := nat_ble_false h1; have := nat_ble_false h2; omega
  · rfl
  · rfl
  · have h1' := Nat.ble_eq.mp h1; have h2' := Nat.ble_eq.mp h2; ext <;> dsimp <;> omega

lemma sortPair_spec (a b : ℕ) :
    ((sortPair a b = (a, b) ∧ a ≤ b) ∨ (sortPair a b = (b, a) ∧ b ≤ a)) := by
  unfold sortPair
  cases h : Nat.ble a b with
  | true => exact Or.inl ⟨rfl, Nat.ble_eq.mp h⟩
  | false => exact Or.inr ⟨rfl, (nat_ble_false h).le⟩

lemma canonD2Pair_swap (a b : ℕ) : canonD2Pair a b = canonD2Pair b a := by
  simp only [canonD2Pair, sortPair_comm]

lemma canonD2Pair_spec {a b : ℕ} (ha : a < 4372) (hb : b < 4372) (hne : a ≠ b) :
    let uv := canonD2Pair a b
    uv.1 % 4 = 0 ∧ uv.1 < uv.2 ∧ uv.2 < 4372 ∧
    ∃ m < 4,
      (d2ActIdx m a = uv.1 ∧ d2ActIdx m b = uv.2) ∨
      (d2ActIdx m a = uv.2 ∧ d2ActIdx m b = uv.1) := by
  dsimp only [canonD2Pair]
  set p0 := sortPair a b
  set p1 := sortPair (d2ActIdx 1 a) (d2ActIdx 1 b)
  set p2 := sortPair (d2ActIdx 2 a) (d2ActIdx 2 b)
  set p3 := sortPair (d2ActIdx 3 a) (d2ActIdx 3 b)
  have hs01 := minPair_spec p0 p1
  have hs23 := minPair_spec p2 p3
  have hsf := minPair_spec (minPair p0 p1) (minPair p2 p3)
  set uv := minPair (minPair p0 p1) (minPair p2 p3)
  have hle_all : ∀ m < 4, PairLe uv (sortPair (d2ActIdx m a) (d2ActIdx m b)) := by
    intro m hm
    interval_cases m
    · rw [d2ActIdx_zero, d2ActIdx_zero]; exact pairLe_trans hsf.2.1 hs01.2.1
    · exact pairLe_trans hsf.2.1 hs01.2.2
    · exact pairLe_trans hsf.2.2 hs23.2.1
    · exact pairLe_trans hsf.2.2 hs23.2.2
  have hmem : ∃ m < 4, uv = sortPair (d2ActIdx m a) (d2ActIdx m b) := by
    rcases hsf.1 with h | h
    · rcases hs01.1 with h' | h'
      · exact ⟨0, by decide, by rw [d2ActIdx_zero, d2ActIdx_zero]; exact h.trans h'⟩
      · exact ⟨1, by decide, h.trans h'⟩
    · rcases hs23.1 with h' | h'
      · exact ⟨2, by decide, h.trans h'⟩
      · exact ⟨3, by decide, h.trans h'⟩
  obtain ⟨m, hm, huv⟩ := hmem
  have hne_m : d2ActIdx m a ≠ d2ActIdx m b := fun h => hne (d2ActIdx_inj hm h)
  have ha_m := d2ActIdx_lt hm ha
  have hb_m := d2ActIdx_lt hm hb
  have hlt : uv.1 < uv.2 ∧ uv.2 < 4372 ∧
      ((d2ActIdx m a = uv.1 ∧ d2ActIdx m b = uv.2) ∨ (d2ActIdx m a = uv.2 ∧ d2ActIdx m b = uv.1)) := by
    rcases sortPair_spec (d2ActIdx m a) (d2ActIdx m b) with ⟨heq, hle⟩ | ⟨heq, hle⟩
    · rw [huv, heq]; exact ⟨by omega, hb_m, Or.inl ⟨rfl, rfl⟩⟩
    · rw [huv, heq]; exact ⟨by omega, ha_m, Or.inr ⟨rfl, rfl⟩⟩
  have hmod : uv.1 % 4 = 0 := by
    -- Conjugate by `m' = xor2Bit (uv.1 % 4) m`, which sends `uv.1` to `4 * (uv.1 / 4) ≤ uv.1`!
    set r := uv.1 % 4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    set m' := xor2Bit r m
    have hm' : m' < 4 := xor2Bit_lt hr hm
    have hact_u : d2ActIdx r uv.1 = 4 * (uv.1 / 4) := by
      simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
      have : xor2Bit r r = 0 := by interval_cases r <;> rfl
      rw [this]; omega
    have hle' := hle_all m' hm'
    have hfirst : (sortPair (d2ActIdx m' a) (d2ActIdx m' b)).1 ≤ 4 * (uv.1 / 4) := by
      have ha' : d2ActIdx m' a = d2ActIdx r (d2ActIdx m a) := (d2ActIdx_comp hr hm).symm
      have hb' : d2ActIdx m' b = d2ActIdx r (d2ActIdx m b) := (d2ActIdx_comp hr hm).symm
      rw [ha', hb']
      rcases hlt.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hact_u]
        rcases sortPair_spec (4 * (uv.1 / 4)) (d2ActIdx r uv.2) with ⟨hs, _⟩ | ⟨hs, hle2⟩
        · rw [hs]
        · rw [hs]; exact hle2
      · rw [h1, h2, hact_u]
        rcases sortPair_spec (d2ActIdx r uv.2) (4 * (uv.1 / 4)) with ⟨hs, hle2⟩ | ⟨hs, _⟩
        · rw [hs]; exact hle2
        · rw [hs]
    rcases hle' with h1 | ⟨h1, _⟩ <;> omega
  exact ⟨hmod, hlt.1, hlt.2.1, m, hm, hlt.2.2⟩

lemma canonD2Pair_d2 {m a b : ℕ} (hm : m < 4) :
    canonD2Pair (d2ActIdx m a) (d2ActIdx m b) = canonD2Pair a b := by
  have hchar : ∀ x y : ℕ, (∀ k < 4, PairLe (canonD2Pair x y) (sortPair (d2ActIdx k x) (d2ActIdx k y))) ∧
      ∃ k < 4, canonD2Pair x y = sortPair (d2ActIdx k x) (d2ActIdx k y) := by
    intro x y
    dsimp only [canonD2Pair]
    set p0 := sortPair x y
    set p1 := sortPair (d2ActIdx 1 x) (d2ActIdx 1 y)
    set p2 := sortPair (d2ActIdx 2 x) (d2ActIdx 2 y)
    set p3 := sortPair (d2ActIdx 3 x) (d2ActIdx 3 y)
    have hs01 := minPair_spec p0 p1
    have hs23 := minPair_spec p2 p3
    have hsf := minPair_spec (minPair p0 p1) (minPair p2 p3)
    refine ⟨fun k hk => ?_, ?_⟩
    · interval_cases k
      · rw [d2ActIdx_zero, d2ActIdx_zero]; exact pairLe_trans hsf.2.1 hs01.2.1
      · exact pairLe_trans hsf.2.1 hs01.2.2
      · exact pairLe_trans hsf.2.2 hs23.2.1
      · exact pairLe_trans hsf.2.2 hs23.2.2
    · rcases hsf.1 with h | h
      · rcases hs01.1 with h' | h'
        · exact ⟨0, by decide, by rw [d2ActIdx_zero, d2ActIdx_zero]; exact h.trans h'⟩
        · exact ⟨1, by decide, h.trans h'⟩
      · rcases hs23.1 with h' | h'
        · exact ⟨2, by decide, h.trans h'⟩
        · exact ⟨3, by decide, h.trans h'⟩
  apply pairLe_antisymm
  · obtain ⟨k, hk, heq⟩ := (hchar a b).2
    rw [heq]
    have h1 := (hchar (d2ActIdx m a) (d2ActIdx m b)).1 (xor2Bit k m) (xor2Bit_lt hk hm)
    have hmm : xor2Bit m m = 0 := by interval_cases m <;> rfl
    rwa [d2ActIdx_comp (xor2Bit_lt hk hm) hm, d2ActIdx_comp (xor2Bit_lt hk hm) hm,
      ← xor2Bit_assoc hk hm hm, hmm,
      show xor2Bit k 0 = k by interval_cases k <;> rfl] at h1
  · obtain ⟨k, hk, heq⟩ := (hchar (d2ActIdx m a) (d2ActIdx m b)).2
    rw [heq, d2ActIdx_comp hk hm, d2ActIdx_comp hk hm]
    exact (hchar a b).1 (xor2Bit k m) (xor2Bit_lt hk hm)

lemma memNat_iff {x : ℕ} : ∀ {l : List ℕ}, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by
    simp only [memNat, List.mem_cons]
    cases h : Nat.beq x y with
    | true => simp [Nat.beq_eq.mp h]
    | false => simp [nat_beq_false h, memNat_iff]

lemma isGenuineD2_d2 {genuineAdj : BTree (List ℕ)} {m a b : ℕ} (hm : m < 4) :
    isGenuineD2 genuineAdj (d2ActIdx m a) (d2ActIdx m b) = true ↔
      isGenuineD2 genuineAdj a b = true := by
  constructor <;> intro h
  · simp only [isGenuineD2, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
      nat_beq_false_iff] at h
    rcases h with ⟨⟨⟨ha', hb'⟩, hne'⟩, hrest⟩
    have ha : a < 4372 := by rw [← @d2ActIdx_invol m a hm]; exact d2ActIdx_lt hm ha'
    have hb : b < 4372 := by rw [← @d2ActIdx_invol m b hm]; exact d2ActIdx_lt hm hb'
    have hne : a ≠ b := fun heq => hne' (by rw [heq])
    simp only [isGenuineD2, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
      nat_beq_false_iff]
    refine ⟨⟨⟨ha, hb⟩, hne⟩, ?_⟩
    rwa [canonD2Pair_d2 hm] at hrest
  · simp only [isGenuineD2, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
      nat_beq_false_iff] at h ⊢
    rcases h with ⟨⟨⟨ha, hb⟩, hne⟩, hrest⟩
    refine ⟨⟨⟨d2ActIdx_lt hm ha, d2ActIdx_lt hm hb⟩, fun heq => hne (d2ActIdx_inj hm heq)⟩, ?_⟩
    rwa [canonD2Pair_d2 hm]

lemma isGenuineD2_swap {genuineAdj : BTree (List ℕ)} {a b : ℕ} :
    isGenuineD2 genuineAdj a b = true ↔ isGenuineD2 genuineAdj b a = true := by
  simp only [isGenuineD2, canonD2Pair_swap a b, Bool.and_eq_true, Nat.blt_eq,
    Bool.not_eq_true', nat_beq_false_iff]
  constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ <;> exact ⟨⟨⟨h2, h1⟩, h3.symm⟩, h4⟩

/-! ### 3. Pure-Algebra Triangle Dihedral Angle Theorem (`L = 3, d = 1`) -/

private lemma arccos_sum_tri_aux {a b c Δsq : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hΔsq_pos : 0 < Δsq)
    (hΔsq_heron : Δsq = 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4)
    {A B C : ℝ}
    (hA_range : 0 < A ∧ A < Real.pi) (hB_range : 0 < B ∧ B < Real.pi) (hC_range : 0 < C ∧ C < Real.pi)
    (hcosA : Real.cos A = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))
    (hcosB : Real.cos B = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))
    (hcosC : Real.cos C = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)) :
    A + B + C = Real.pi := by
  have hΔ_pos : 0 < Real.sqrt Δsq := Real.sqrt_pos.mpr hΔsq_pos
  have hsinA : Real.sin A = Real.sqrt Δsq / (2 * a * b) := by
    have hpos : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA_range.1 hA_range.2
    have hsq : Real.sin A ^ 2 = (Real.sqrt Δsq / (2 * a * b)) ^ 2 := by
      rw [Real.sin_sq, hcosA, div_pow, div_pow, Real.sq_sqrt hΔsq_pos.le, hΔsq_heron]
      field_simp [ha.ne', hb.ne']; ring
    have hrhs : 0 < Real.sqrt Δsq / (2 * a * b) := div_pos hΔ_pos (by positivity)
    nlinarith
  have hsinB : Real.sin B = Real.sqrt Δsq / (2 * b * c) := by
    have hpos : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB_range.1 hB_range.2
    have hsq : Real.sin B ^ 2 = (Real.sqrt Δsq / (2 * b * c)) ^ 2 := by
      rw [Real.sin_sq, hcosB, div_pow, div_pow, Real.sq_sqrt hΔsq_pos.le, hΔsq_heron]
      field_simp [hb.ne', hc.ne']; ring
    have hrhs : 0 < Real.sqrt Δsq / (2 * b * c) := div_pos hΔ_pos (by positivity)
    nlinarith
  have hcosAB : Real.cos (A + B) = Real.cos (Real.pi - C) := by
    rw [Real.cos_add, Real.cos_pi_sub, hcosA, hcosB, hcosC, hsinA, hsinB]
    have hΔ2 : Real.sqrt Δsq * Real.sqrt Δsq = Δsq := Real.mul_self_sqrt hΔsq_pos.le
    have hstep :
        (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) * ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) -
          Real.sqrt Δsq / (2 * a * b) * (Real.sqrt Δsq / (2 * b * c)) =
        ((a ^ 2 + b ^ 2 - c ^ 2) * (b ^ 2 + c ^ 2 - a ^ 2) - Δsq) / (4 * a * b ^ 2 * c) := by
      have hsq : Real.sqrt Δsq / (2 * a * b) * (Real.sqrt Δsq / (2 * b * c)) =
          Δsq / (4 * a * b ^ 2 * c) := by
        calc Real.sqrt Δsq / (2 * a * b) * (Real.sqrt Δsq / (2 * b * c))
            = (Real.sqrt Δsq * Real.sqrt Δsq) / (4 * a * b ^ 2 * c) := by ring
          _ = Δsq / (4 * a * b ^ 2 * c) := by rw [hΔ2]
      rw [hsq]; field_simp [ha.ne', hb.ne', hc.ne']; ring
    rw [hstep, hΔsq_heron]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  have hsinAB_pos : 0 < Real.sin (A + B) := by
    rw [Real.sin_add, hsinA, hcosB, hcosA, hsinB]
    have hstep :
        Real.sqrt Δsq / (2 * a * b) * ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) +
          (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) * (Real.sqrt Δsq / (2 * b * c)) =
        Real.sqrt Δsq / (2 * a * c) := by
      field_simp [ha.ne', hb.ne', hc.ne']; ring
    rw [hstep]
    exact div_pos hΔ_pos (by positivity)
  have hAB_lt_pi : A + B < Real.pi := by
    by_contra hge
    push_neg at hge
    have hlt2pi : A + B < 2 * Real.pi := by linarith [hA_range.2, hB_range.2]
    have hsin_le : Real.sin (A + B) ≤ 0 := by
      have h1 : 0 ≤ (A + B) - Real.pi := by linarith
      have h2 : (A + B) - Real.pi ≤ Real.pi := by linarith
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_sub_pi] at hsn; linarith
    linarith
  have hAB_eq : A + B = Real.pi - C :=
    Real.injOn_cos ⟨by linarith [hA_range.1, hB_range.1], hAB_lt_pi.le⟩
      ⟨by linarith [hC_range.2], by linarith [hC_range.1]⟩ hcosAB
  linarith

/-- **Single-Winding Triangle Theorem**: if `u₀, u₁, u₂ ∈ ℝ⁹` satisfy `posDefGram2 u₀ u₁` and
`u₀ + u₁ + u₂ = 0`, then the three exterior-normal angles `arccos(B(u_t, u_{t+1}) / √(B(u_t,u_t) B(u_{t+1},u_{t+1})))`
sum to `2π` (equivalently the three interior triangle angles sum to `π`). -/
theorem arccos_sum_tri_eq_two_pi {u₀ u₁ u₂ : Fin 9 → ℝ}
    (hpd01 : posDefGram2 u₀ u₁) (hsum : u₀ + u₁ + u₂ = 0) :
    0 < B_R u₀ u₀ ∧ 0 < B_R u₁ u₁ ∧ 0 < B_R u₂ u₂ ∧
    posDefGram2 u₁ u₂ ∧ posDefGram2 u₂ u₀ ∧
    Real.arccos (B_R u₀ u₁ / Real.sqrt (B_R u₀ u₀ * B_R u₁ u₁)) +
    Real.arccos (B_R u₁ u₂ / Real.sqrt (B_R u₁ u₁ * B_R u₂ u₂)) +
    Real.arccos (B_R u₂ u₀ / Real.sqrt (B_R u₂ u₂ * B_R u₀ u₀)) = 2 * Real.pi := by
  have hu₂ : u₂ = -(u₀ + u₁) := eq_neg_of_add_eq_zero_right hsum
  have hn0 : 0 < B_R u₀ u₀ := hpd01.1
  have hdet01 : 0 < B_R u₀ u₀ * B_R u₁ u₁ - (B_R u₀ u₁) ^ 2 := hpd01.2
  have hn1 : 0 < B_R u₁ u₁ := by nlinarith [sq_nonneg (B_R u₀ u₁)]
  have hB12 : B_R u₁ u₂ = -(B_R u₀ u₁ + B_R u₁ u₁) := by
    rw [hu₂, B_R_neg_right, B_R_add_right, B_R_symm u₁ u₀]
  have hB20 : B_R u₂ u₀ = -(B_R u₀ u₀ + B_R u₀ u₁) := by
    rw [hu₂, B_R_neg_left, B_R_add_left, B_R_symm u₁ u₀]
  have hn2_eq : B_R u₂ u₂ = B_R u₀ u₀ + 2 * B_R u₀ u₁ + B_R u₁ u₁ := by
    rw [hu₂, B_R_neg_left, B_R_neg_right, neg_neg, B_R_add_left, B_R_add_right, B_R_add_right,
      B_R_symm u₁ u₀]; ring
  have hn2 : 0 < B_R u₂ u₂ := by
    have hmul : B_R u₀ u₀ * B_R u₂ u₂ = (B_R u₀ u₀ + B_R u₀ u₁) ^ 2 + (B_R u₀ u₀ * B_R u₁ u₁ - (B_R u₀ u₁) ^ 2) := by
      rw [hn2_eq]; ring
    nlinarith [sq_nonneg (B_R u₀ u₀ + B_R u₀ u₁)]
  have hdet12 : B_R u₁ u₁ * B_R u₂ u₂ - (B_R u₁ u₂) ^ 2 = B_R u₀ u₀ * B_R u₁ u₁ - (B_R u₀ u₁) ^ 2 := by
    rw [hn2_eq, hB12]; ring
  have hdet20 : B_R u₂ u₂ * B_R u₀ u₀ - (B_R u₂ u₀) ^ 2 = B_R u₀ u₀ * B_R u₁ u₁ - (B_R u₀ u₁) ^ 2 := by
    rw [hn2_eq, hB20]; ring
  refine ⟨hn0, hn1, hn2, ⟨hn1, hdet12.symm ▸ hdet01⟩, ⟨hn2, hdet20.symm ▸ hdet01⟩, ?_⟩
  set a := Real.sqrt (B_R u₀ u₀)
  set b := Real.sqrt (B_R u₁ u₁)
  set c := Real.sqrt (B_R u₂ u₂)
  have ha : 0 < a := Real.sqrt_pos.mpr hn0
  have hb : 0 < b := Real.sqrt_pos.mpr hn1
  have hc : 0 < c := Real.sqrt_pos.mpr hn2
  have ha2 : a ^ 2 = B_R u₀ u₀ := Real.sq_sqrt hn0.le
  have hb2 : b ^ 2 = B_R u₁ u₁ := Real.sq_sqrt hn1.le
  have hc2 : c ^ 2 = B_R u₂ u₂ := Real.sq_sqrt hn2.le
  set θ0 := Real.arccos (B_R u₀ u₁ / Real.sqrt (B_R u₀ u₀ * B_R u₁ u₁))
  set θ1 := Real.arccos (B_R u₁ u₂ / Real.sqrt (B_R u₁ u₁ * B_R u₂ u₂))
  set θ2 := Real.arccos (B_R u₂ u₀ / Real.sqrt (B_R u₂ u₂ * B_R u₀ u₀))
  set A := Real.pi - θ0
  set B := Real.pi - θ1
  set C := Real.pi - θ2
  have hbd : ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < x * y - z ^ 2 →
      z / Real.sqrt (x * y) ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro x y z hx hy hdet
    have hs : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
    have hsq : z ^ 2 < Real.sqrt (x * y) ^ 2 := by rw [Real.sq_sqrt (mul_pos hx hy).le]; linarith
    have habs : |z| < Real.sqrt (x * y) := by nlinarith [abs_nonneg z, sq_abs z]
    rw [Set.mem_Ioo, lt_div_iff₀ hs, div_lt_iff₀ hs]
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hI0 := hbd hn0 hn1 hdet01
  have hI1 := hbd hn1 hn2 (hdet12.symm ▸ hdet01)
  have hI2 := hbd hn2 hn0 (hdet20.symm ▸ hdet01)
  have hA_range : 0 < A ∧ A < Real.pi :=
    ⟨by linarith [Real.arccos_lt_pi.mpr hI0.1], by linarith [Real.arccos_pos.mpr hI0.2]⟩
  have hB_range : 0 < B ∧ B < Real.pi :=
    ⟨by linarith [Real.arccos_lt_pi.mpr hI1.1], by linarith [Real.arccos_pos.mpr hI1.2]⟩
  have hC_range : 0 < C ∧ C < Real.pi :=
    ⟨by linarith [Real.arccos_lt_pi.mpr hI2.1], by linarith [Real.arccos_pos.mpr hI2.2]⟩
  have hcosA : Real.cos A = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
    dsimp only [A, θ0]
    rw [Real.cos_pi_sub, Real.cos_arccos hI0.1.le hI0.2.le, Real.sqrt_mul hn0.le]
    have h1 : B_R u₀ u₁ = (c ^ 2 - a ^ 2 - b ^ 2) / 2 := by rw [ha2, hb2, hc2, hn2_eq]; ring
    rw [h1]; field_simp [ha.ne', hb.ne']; ring
  have hcosB : Real.cos B = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
    dsimp only [B, θ1]
    rw [Real.cos_pi_sub, Real.cos_arccos hI1.1.le hI1.2.le, Real.sqrt_mul hn1.le]
    have h1 : B_R u₁ u₂ = (a ^ 2 - b ^ 2 - c ^ 2) / 2 := by rw [ha2, hb2, hc2, hB12, hn2_eq]; ring
    rw [h1]; field_simp [hb.ne', hc.ne']; ring
  have hcosC : Real.cos C = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) := by
    dsimp only [C, θ2]
    rw [Real.cos_pi_sub, Real.cos_arccos hI2.1.le hI2.2.le, Real.sqrt_mul hn2.le]
    have h1 : B_R u₂ u₀ = (b ^ 2 - c ^ 2 - a ^ 2) / 2 := by rw [ha2, hb2, hc2, hB20, hn2_eq]; ring
    rw [h1]; field_simp [hc.ne', ha.ne']; ring
  set Δsq := 4 * (B_R u₀ u₀ * B_R u₁ u₁ - (B_R u₀ u₁) ^ 2)
  have hΔsq_pos : 0 < Δsq := by linarith
  have hΔsq_heron : Δsq = 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
    dsimp only [Δsq]
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring,
      show c ^ 4 = (c ^ 2) ^ 2 by ring, ha2, hb2, hc2, hn2_eq]
    ring
  have hsumABC := arccos_sum_tri_aux ha hb hc hΔsq_pos hΔsq_heron hA_range hB_range hC_range hcosA hcosB hcosC
  dsimp only [A, B, C] at hsumABC
  linarith

/-! ### 4. GMP-SIMD Bit-Parallel & `B128` `PVec` Soundness Lemmas -/

section BitParallel

/-- Core radix bound: a base-`2^W` polynomial of degree `< N` with digits `< 2^W` is `< 2^(W * N)`. -/
lemma sum_shift_lt (W : ℕ) : ∀ (N : ℕ) (a : ℕ → ℕ), (∀ j < N, a j < 2 ^ W) →
    ∑ j ∈ Finset.range N, a j * 2 ^ (W * j) < 2 ^ (W * N)
  | 0, _, _ => by simp
  | N + 1, a, ha => by
    rw [Finset.sum_range_succ]
    have ih := sum_shift_lt W N a (fun j hj => ha j (Nat.lt_succ_of_lt hj))
    have hN : a N ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (ha N (Nat.lt_succ_self N))
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    calc (∑ j ∈ Finset.range N, a j * 2 ^ (W * j)) + a N * 2 ^ (W * N)
        < 2 ^ (W * N) + (2 ^ W - 1) * 2 ^ (W * N) :=
          Nat.add_lt_add_of_lt_of_le ih (Nat.mul_le_mul_right _ hN)
      _ = (1 + (2 ^ W - 1)) * 2 ^ (W * N) := by ring
      _ = 2 ^ W * 2 ^ (W * N) := by rw [Nat.add_sub_cancel' h1]
      _ = 2 ^ (W * (N + 1)) := by rw [← pow_add, mul_add, mul_one, add_comm]

/-- Core radix extraction: the `k`-th base-`2^W` digit of `∑_{j<N} a j * 2^(W*j)` is `a k`. -/
lemma sum_shift_div_mod (W N : ℕ) (a : ℕ → ℕ) (ha : ∀ j < N, a j < 2 ^ W)
    {k : ℕ} (hk : k < N) :
    (∑ j ∈ Finset.range N, a j * 2 ^ (W * j)) / 2 ^ (W * k) % 2 ^ W = a k := by
  have hN : N = k + 1 + (N - (k + 1)) := by omega
  conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_succ]
  set lo := ∑ j ∈ Finset.range k, a j * 2 ^ (W * j)
  set hi := ∑ j ∈ Finset.range (N - (k + 1)), a (k + 1 + j) * 2 ^ (W * j)
  have hlo : lo < 2 ^ (W * k) := sum_shift_lt W k a (fun j hj => ha j (hj.trans hk))
  have hhi : ∑ j ∈ Finset.range (N - (k + 1)), a (k + 1 + j) * 2 ^ (W * (k + 1 + j)) =
      hi * 2 ^ W * 2 ^ (W * k) := by
    dsimp only [hi]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2; ring
  rw [hhi]
  have hsum : lo + a k * 2 ^ (W * k) + hi * 2 ^ W * 2 ^ (W * k) =
      lo + (a k + hi * 2 ^ W) * 2 ^ (W * k) := by ring
  rw [hsum, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha k hk)]

/-- Bitwise extraction from a base-`2^W` packed sum. -/
lemma sum_shift_testBit (W N : ℕ) (a : ℕ → ℕ) (ha : ∀ j < N, a j < 2 ^ W)
    {k b : ℕ} (hk : k < N) (hb : b < W) :
    Nat.testBit (∑ j ∈ Finset.range N, a j * 2 ^ (W * j)) (W * k + b) = Nat.testBit (a k) b := by
  have h1 := sum_shift_div_mod W N a ha hk
  rw [← h1, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow,
    add_comm (W * k) b]

/-- Bitwise vanishing above `W * N`. -/
lemma sum_shift_testBit_ge (W N : ℕ) (a : ℕ → ℕ) (ha : ∀ j < N, a j < 2 ^ W)
    {m : ℕ} (hm : W * N ≤ m) :
    Nat.testBit (∑ j ∈ Finset.range N, a j * 2 ^ (W * j)) m = false := by
  have hlt : ∑ j ∈ Finset.range N, a j * 2 ^ (W * j) < 2 ^ m :=
    lt_of_lt_of_le (sum_shift_lt W N a ha) (Nat.pow_le_pow_right (by decide) hm)
  exact Nat.testBit_lt_two_pow hlt

private lemma two_pow_lt_two_pow {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by omega) h

private lemma mul_pow512_lt_pow1088 {x : ℕ} (hx : x < 2 ^ 64) : x * 2 ^ 512 < 2 ^ 1088 := by
  calc x * 2 ^ 512 < 2 ^ 64 * 2 ^ 512 := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = 2 ^ (64 + 512) := (pow_add 2 64 512).symm
    _ < 2 ^ 1088 := two_pow_lt_two_pow (by omega)

private lemma pow575_lt_pow1088 : 2 ^ 575 < 2 ^ 1088 :=
  two_pow_lt_two_pow (by omega)

private lemma testBit_mul_two_pow (x k m : ℕ) :
    Nat.testBit (x * 2 ^ k) m = (decide (k ≤ m) && Nat.testBit x (m - k)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

/-- Coordinate accessor for `NVec9` indexed by `ℕ` (`0` for `≥ 9`). -/
def nvecGetNat (v : NVec9) : ℕ → ℕ
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4
  | 5 => v.x5 | 6 => v.x6 | 7 => v.x7 | 8 => v.x8 | _ => 0

lemma nvecGetNat_lt {v : NVec9} {B : ℕ} (h : v.ltBound B = true) {c : ℕ} (hc : c < 9) :
    nvecGetNat v c < B := by
  simp only [NVec9.ltBound, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  interval_cases c <;> simpa [nvecGetNat]

lemma NVec9.toFin9_eq_getNat (v : NVec9) (c : Fin 9) : v.toFin9 c = (nvecGetNat v c.val : ℤ) := by
  fin_cases c <;> rfl

private lemma horner9_eq_sum (W : ℕ) (f : ℕ → ℕ) :
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8 * 2 ^ W) * 2 ^ W) * 2 ^ W) * 2 ^ W) *
      2 ^ W) * 2 ^ W) * 2 ^ W) * 2 ^ W =
    ∑ c ∈ Finset.range 9, f c * 2 ^ (W * c) := by
  have hB : ∀ B : ℕ,
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8 * B) * B) * B) * B) *
        B) * B) * B) * B =
      f 0 * B ^ 0 + f 1 * B ^ 1 + f 2 * B ^ 2 + f 3 * B ^ 3 + f 4 * B ^ 4 +
      f 5 * B ^ 5 + f 6 * B ^ 6 + f 7 * B ^ 7 + f 8 * B ^ 8 := fun B => by ring
  rw [hB (2 ^ W)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← pow_mul]

private lemma horner9_nat_eq_sum (W : ℕ) (f : ℕ → ℕ) :
    Nat.add (f 0) (Nat.shiftLeft
    (Nat.add (f 1) (Nat.shiftLeft
    (Nat.add (f 2) (Nat.shiftLeft
    (Nat.add (f 3) (Nat.shiftLeft
    (Nat.add (f 4) (Nat.shiftLeft
    (Nat.add (f 5) (Nat.shiftLeft
    (Nat.add (f 6) (Nat.shiftLeft
    (Nat.add (f 7) (Nat.shiftLeft (f 8) W)) W)) W)) W)) W)) W)) W)) W) =
    ∑ c ∈ Finset.range 9, f c * 2 ^ (W * c) := by
  simp only [nat_add_eq, nat_shiftLeft_eq]
  exact horner9_eq_sum W f

lemma NVec9.dot_eq_sum_range (a b : NVec9) :
    a.dot b = ∑ c ∈ Finset.range 9, nvecGetNat a c * nvecGetNat b c := by
  simp only [NVec9.dot, nvecGetNat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    nat_add_eq, nat_mul_eq]

lemma packNVec64_eq_sum (v : NVec9) :
    packNVec64 v = ∑ c ∈ Finset.range 9, nvecGetNat v c * 2 ^ (64 * c) := by
  simpa only [packNVec64, nvecGetNat, nat_add_eq, nat_shiftLeft_eq] using horner9_eq_sum 64 (nvecGetNat v)

lemma packNVec64Rev_eq_sum (v : NVec9) :
    packNVec64Rev v = ∑ c ∈ Finset.range 9, nvecGetNat v (8 - c) * 2 ^ (64 * c) := by
  simpa only [packNVec64Rev, nvecGetNat, nat_add_eq, nat_shiftLeft_eq] using
    horner9_eq_sum 64 (fun c => nvecGetNat v (8 - c))

lemma packNVec128_eq_sum (v : NVec9) :
    packNVec128 v = ∑ c ∈ Finset.range 9, nvecGetNat v c * 2 ^ (128 * c) := by
  simpa only [packNVec128, nvecGetNat, nat_add_eq, nat_shiftLeft_eq] using horner9_eq_sum 128 (nvecGetNat v)

lemma packNVec128Rev_eq_sum (v : NVec9) :
    packNVec128Rev v = ∑ c ∈ Finset.range 9, nvecGetNat v (8 - c) * 2 ^ (128 * c) := by
  simpa only [packNVec128Rev, nvecGetNat, nat_add_eq, nat_shiftLeft_eq] using
    horner9_eq_sum 128 (fun c => nvecGetNat v (8 - c))

lemma packNVec128_add (a b : NVec9) :
    packNVec128 a + packNVec128 b = packNVec128 (a.add b) := by
  rw [packNVec128_eq_sum, packNVec128_eq_sum, packNVec128_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc9 : c < 9 := Finset.mem_range.mp hc
  rw [← add_mul]
  congr 1
  interval_cases c <;> rfl

lemma packNVec128_smul (c : ℕ) (v : NVec9) :
    c * packNVec128 v = packNVec128 (v.smul c) := by
  rw [packNVec128_eq_sum, packNVec128_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk9 : k < 9 := Finset.mem_range.mp hk
  rw [← mul_assoc]
  congr 1
  interval_cases k <;> rfl

lemma B16_eq : B16 = 2 ^ 16 := rfl
lemma B24_eq : B24 = 2 ^ 24 := rfl
lemma B42_eq : B42 = 2 ^ 42 := by rw [B42, nat_shiftLeft_eq, one_mul]
lemma B63_eq : B63 = 2 ^ 63 := by rw [B63, nat_shiftLeft_eq, one_mul]
lemma B64_eq : B64 = 2 ^ 64 := by rw [B64, nat_shiftLeft_eq, one_mul]
lemma B64M1_eq : B64M1 = 2 ^ 64 - 1 := by rw [B64M1, nat_sub_eq, B64_eq]
lemma B128_eq : B128 = 2 ^ 128 := by rw [B128, nat_shiftLeft_eq, one_mul]
lemma B8_128_eq : B8_128 = 2 ^ (128 * 8) := by rw [B8_128, nat_shiftLeft_eq, one_mul]

lemma unpackNVec128_packNVec128 {v : NVec9} (h : v.ltBound B128 = true) :
    unpackNVec128 (packNVec128 v) = v := by
  have hsum := packNVec128_eq_sum v
  have hlt : ∀ c < 9, nvecGetNat v c < 2 ^ 128 := fun c hc => by
    rw [← B128_eq]; exact nvecGetNat_lt h hc
  have hdigit : ∀ k < 9, (packNVec128 v / 2 ^ (128 * k)) % 2 ^ 128 = nvecGetNat v k := fun k hk => by
    rw [hsum]; exact sum_shift_div_mod 128 9 (nvecGetNat v) hlt hk
  have hdiv_pow : ∀ (x a b : ℕ), x / 2 ^ a / 2 ^ b = x / 2 ^ (a + b) := fun x a b => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have h0 : packNVec128 v % 2 ^ 128 = v.x0 := by
    have := hdigit 0 (by decide); simpa [nvecGetNat] using this
  have h1 : packNVec128 v / 2 ^ 128 % 2 ^ 128 = v.x1 := by
    have := hdigit 1 (by decide); simpa [nvecGetNat] using this
  have h2 : packNVec128 v / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x2 := by
    rw [hdiv_pow, show 128 + 128 = 128 * 2 by decide]; exact hdigit 2 (by decide)
  have h3 : packNVec128 v / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x3 := by
    rw [hdiv_pow, hdiv_pow, show 128 + 128 + 128 = 128 * 3 by decide]; exact hdigit 3 (by decide)
  have h4 : packNVec128 v / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x4 := by
    rw [hdiv_pow, hdiv_pow, hdiv_pow, show 128 + 128 + 128 + 128 = 128 * 4 by decide]; exact hdigit 4 (by decide)
  have h5 : packNVec128 v / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x5 := by
    rw [hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, show 128 + 128 + 128 + 128 + 128 = 128 * 5 by decide]; exact hdigit 5 (by decide)
  have h6 : packNVec128 v / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x6 := by
    rw [hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, show 128 + 128 + 128 + 128 + 128 + 128 = 128 * 6 by decide]; exact hdigit 6 (by decide)
  have h7 : packNVec128 v / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x7 := by
    rw [hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, show 128 + 128 + 128 + 128 + 128 + 128 + 128 = 128 * 7 by decide]; exact hdigit 7 (by decide)
  have h8 : packNVec128 v / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = v.x8 := by
    rw [hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, hdiv_pow, show 128 + 128 + 128 + 128 + 128 + 128 + 128 + 128 = 128 * 8 by decide]; exact hdigit 8 (by decide)
  unfold unpackNVec128
  simp only [nat_mod_eq, nat_div_eq, B128_eq]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- 1D convolution digit `s` of `a` (forward) and `b` (reversed) of length `9`. -/
def conv9 (a b : NVec9) (s : ℕ) : ℕ :=
  ∑ c ∈ Finset.range 9, if c ≤ s ∧ s - c < 9 then nvecGetNat a c * nvecGetNat b (8 - (s - c)) else 0

lemma conv9_eight (a b : NVec9) : conv9 a b 8 = a.dot b := by
  rw [conv9, NVec9.dot_eq_sum_range]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc9 : c < 9 := Finset.mem_range.mp hc
  have hcond : c ≤ 8 ∧ 8 - c < 9 := ⟨by omega, by omega⟩
  rw [if_pos hcond, show 8 - (8 - c) = c by omega]

lemma conv9_lt {a b : NVec9} {Ba Bb : ℕ} (ha : a.ltBound Ba = true) (hb : b.ltBound Bb = true) (s : ℕ) :
    conv9 a b s ≤ 9 * (Ba * Bb) := by
  have hle : ∀ c ∈ Finset.range 9,
      (if c ≤ s ∧ s - c < 9 then nvecGetNat a c * nvecGetNat b (8 - (s - c)) else 0) ≤ Ba * Bb := by
    intro c hc
    split_ifs with h
    · have hc9 : c < 9 := Finset.mem_range.mp hc
      have h1 : nvecGetNat a c < Ba := nvecGetNat_lt ha hc9
      have h2 : nvecGetNat b (8 - (s - c)) < Bb := nvecGetNat_lt hb (by omega)
      exact le_of_lt (Nat.mul_lt_mul'' h1 h2)
    · exact Nat.zero_le _
  calc conv9 a b s ≤ ∑ _c ∈ Finset.range 9, (Ba * Bb) := Finset.sum_le_sum hle
    _ = 9 * (Ba * Bb) := by simp

lemma conv9_strict_lt {a b : NVec9} {Ba Bb : ℕ} (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : a.ltBound Ba = true) (hb : b.ltBound Bb = true) (s : ℕ) :
    conv9 a b s < 9 * (Ba * Bb) := by
  have hlt : ∀ c ∈ Finset.range 9,
      (if c ≤ s ∧ s - c < 9 then nvecGetNat a c * nvecGetNat b (8 - (s - c)) else 0) < Ba * Bb := by
    intro c hc
    split_ifs with h
    · have hc9 : c < 9 := Finset.mem_range.mp hc
      exact Nat.mul_lt_mul'' (nvecGetNat_lt ha hc9) (nvecGetNat_lt hb (by omega))
    · exact Nat.mul_pos hBa hBb
  calc conv9 a b s < ∑ _c ∈ Finset.range 9, (Ba * Bb) :=
        Finset.sum_lt_sum_of_nonempty (by simp) hlt
    _ = 9 * (Ba * Bb) := by simp

/-- Exact polynomial convolution identity for radix `2^W`. -/
lemma mul_pack_conv9 (W : ℕ) (a b : NVec9) :
    (∑ c ∈ Finset.range 9, nvecGetNat a c * 2 ^ (W * c)) *
      (∑ d ∈ Finset.range 9, nvecGetNat b (8 - d) * 2 ^ (W * d)) =
    ∑ s ∈ Finset.range 17, conv9 a b s * 2 ^ (W * s) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs : ∑ s ∈ Finset.range 17, conv9 a b s * 2 ^ (W * s) =
      ∑ c ∈ Finset.range 9, ∑ s ∈ Finset.range 17,
        (if c ≤ s ∧ s - c < 9 then nvecGetNat a c * nvecGetNat b (8 - (s - c)) * 2 ^ (W * s) else 0) := by
    simp_rw [conv9, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc9 : c < 9 := Finset.mem_range.mp hc
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => s - c) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    exact hs.2.2
  · intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
    omega
  · intro d hd
    have hd9 : d < 9 := Finset.mem_range.mp hd
    refine ⟨c + d, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have hpow : 2 ^ (W * c) * 2 ^ (W * (s - c)) = 2 ^ (W * s) := by
      rw [← pow_add, ← mul_add, Nat.add_sub_of_le hs.2.1]
    calc nvecGetNat a c * nvecGetNat b (8 - (s - c)) * 2 ^ (W * s)
        = nvecGetNat a c * nvecGetNat b (8 - (s - c)) * (2 ^ (W * c) * 2 ^ (W * (s - c))) := by rw [hpow]
      _ = nvecGetNat a c * 2 ^ (W * c) * (nvecGetNat b (8 - (s - c)) * 2 ^ (W * (s - c))) := by ring

lemma packShiftRange_eq_sum (W : ℕ) (f : ℕ → ℕ) :
    ∀ (fuel start count : ℕ), (count = 0 ∨ (1 ≤ fuel ∧ count ≤ 2 ^ (fuel - 1))) →
      packShiftRange W f fuel start count =
        ∑ j ∈ Finset.range count, f (start + j) * 2 ^ (W * j)
  | 0, start, count, h => by
    rcases h with rfl | ⟨h1, _⟩
    · simp [packShiftRange]
    · omega
  | fuel + 1, start, 0, _ => by simp [packShiftRange]
  | fuel + 1, start, 1, _ => by simp [packShiftRange]
  | fuel + 1, start, count + 2, h => by
    have hle : count + 2 ≤ 2 ^ fuel := by
      rcases h with h0 | ⟨_, hle⟩
      · omega
      · simpa using hle
    have hfuel : 1 ≤ fuel := by
      by_contra hlt; have hf0 : fuel = 0 := by omega
      subst hf0; simp at hle
    have hpow : 2 ^ fuel = 2 * 2 ^ (fuel - 1) := by
      conv_lhs => rw [show fuel = (fuel - 1) + 1 by omega, pow_succ']
    set half := (count + 2) / 2
    set rem := (count + 2) - half
    have hhalf : half ≤ 2 ^ (fuel - 1) := by omega
    have hrem : rem ≤ 2 ^ (fuel - 1) := by omega
    have hlo := packShiftRange_eq_sum W f fuel start half (Or.inr ⟨hfuel, hhalf⟩)
    have hhi := packShiftRange_eq_sum W f fuel (start + half) rem (Or.inr ⟨hfuel, hrem⟩)
    simp only [packShiftRange, nat_div_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_shiftLeft_eq]
    rw [hlo, hhi]
    have hsplit : count + 2 = half + rem := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_assoc, mul_assoc, ← pow_add, ← mul_add, add_comm j half]

lemma repShiftFuel_eq_sum (x W : ℕ) :
    ∀ (fuel count : ℕ), (count = 0 ∨ (1 ≤ fuel ∧ count ≤ 2 ^ (fuel - 1))) →
      repShiftFuel x W fuel count =
        ∑ j ∈ Finset.range count, x * 2 ^ (W * j)
  | 0, count, h => by
    rcases h with rfl | ⟨h1, _⟩
    · simp [repShiftFuel]
    · omega
  | fuel + 1, 0, _ => by simp [repShiftFuel]
  | fuel + 1, 1, _ => by simp [repShiftFuel]
  | fuel + 1, count + 2, h => by
    have hle : count + 2 ≤ 2 ^ fuel := by
      rcases h with h0 | ⟨_, hle⟩
      · omega
      · simpa using hle
    have hfuel : 1 ≤ fuel := by
      by_contra hlt; have hf0 : fuel = 0 := by omega
      subst hf0; simp at hle
    have hpow : 2 ^ fuel = 2 * 2 ^ (fuel - 1) := by
      conv_lhs => rw [show fuel = (fuel - 1) + 1 by omega, pow_succ']
    set half := (count + 2) / 2
    set rem := (count + 2) - half
    have hhalf : half ≤ 2 ^ (fuel - 1) := by omega
    have hrem : rem ≤ 2 ^ (fuel - 1) := by omega
    have ha := repShiftFuel_eq_sum x W fuel half (Or.inr ⟨hfuel, hhalf⟩)
    have hb := repShiftFuel_eq_sum x W fuel rem (Or.inr ⟨hfuel, hrem⟩)
    simp only [repShiftFuel, nat_div_eq, nat_sub_eq, nat_add_eq, nat_mul_eq, nat_shiftLeft_eq]
    have hbeq : (match Nat.beq ((count + 2) / 2) (count + 2 - (count + 2) / 2) with
        | true => repShiftFuel x W fuel ((count + 2) / 2)
        | false => repShiftFuel x W fuel (count + 2 - (count + 2) / 2)) =
        repShiftFuel x W fuel rem := by
      cases hEq : Nat.beq ((count + 2) / 2) (count + 2 - (count + 2) / 2) with
      | true => rw [Nat.beq_eq.mp hEq]
      | false => rfl
    change repShiftFuel x W fuel half +
      (match Nat.beq ((count + 2) / 2) (count + 2 - (count + 2) / 2) with
        | true => repShiftFuel x W fuel ((count + 2) / 2)
        | false => repShiftFuel x W fuel (count + 2 - (count + 2) / 2)) * 2 ^ (W * half) = _
    rw [hbeq, ha, hb]
    have hsplit : count + 2 = half + rem := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_add, add_comm j half]

lemma oneMask4372_eq :
    oneMask4372 = ∑ j ∈ Finset.range 4372, 2 ^ 512 * 2 ^ (1088 * j) := by
  rw [oneMask4372, nat_shiftLeft_eq, repShiftFuel_eq_sum 1 1088 15 4372 (Or.inr ⟨by decide, by decide⟩),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by rw [one_mul, mul_comm]

lemma slotMask4372_eq :
    slotMask4372 = ∑ j ∈ Finset.range 4372, ((2 ^ 64 - 1) * 2 ^ 512) * 2 ^ (1088 * j) := by
  rw [slotMask4372, nat_shiftLeft_eq,
    repShiftFuel_eq_sum B64M1 1088 15 4372 (Or.inr ⟨by decide, by decide⟩), B64M1_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by rw [mul_right_comm]

lemma highMask4372_eq :
    highMask4372 = ∑ j ∈ Finset.range 4372, 2 ^ 575 * 2 ^ (1088 * j) := by
  rw [highMask4372, nat_shiftLeft_eq, oneMask4372_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm, ← pow_add]

lemma slotMask4372_testBit (m : ℕ) :
    Nat.testBit slotMask4372 m = (decide (m / 1088 < 4372) && decide (512 ≤ m % 1088) && decide (m % 1088 < 576)) := by
  have hlt : ∀ j < 4372, (2 ^ 64 - 1) * 2 ^ 512 < 2 ^ 1088 :=
    fun _ _ => mul_pow512_lt_pow1088 (Nat.sub_lt (by positivity) (by decide))
  by_cases hm : 1088 * 4372 ≤ m
  · rw [slotMask4372_eq, sum_shift_testBit_ge 1088 4372 _ hlt hm]
    have : ¬ m / 1088 < 4372 := by omega
    simp [this]
  · set q := m / 1088
    set r := m % 1088
    have hq : q < 4372 := by omega
    have hr : r < 1088 := Nat.mod_lt m (by decide)
    have hdecomp : m = 1088 * q + r := by omega
    rw [slotMask4372_eq, hdecomp, sum_shift_testBit 1088 4372 _ hlt hq hr]
    simp only [decide_eq_true hq, Bool.true_and, testBit_mul_two_pow]
    by_cases hge : 512 ≤ r
    · simp only [decide_eq_true hge, Bool.true_and, Nat.testBit_two_pow_sub_one]
      have hiff : r - 512 < 64 ↔ r < 576 := by omega
      simp [hiff]
    · simp only [decide_eq_false hge, Bool.false_and]

lemma highMask4372_testBit (m : ℕ) :
    Nat.testBit highMask4372 m = (decide (m / 1088 < 4372) && decide (m % 1088 = 575)) := by
  have hlt : ∀ j < 4372, 2 ^ 575 < 2 ^ 1088 := fun _ _ => pow575_lt_pow1088
  by_cases hm : 1088 * 4372 ≤ m
  · rw [highMask4372_eq, sum_shift_testBit_ge 1088 4372 _ hlt hm]
    have : ¬ m / 1088 < 4372 := by omega
    simp [this]
  · set q := m / 1088
    set r := m % 1088
    have hq : q < 4372 := by omega
    have hr : r < 1088 := Nat.mod_lt m (by decide)
    have hdecomp : m = 1088 * q + r := by omega
    rw [highMask4372_eq, hdecomp, sum_shift_testBit 1088 4372 _ hlt hq hr]
    simp only [decide_eq_true hq, Bool.true_and, Nat.testBit_two_pow, eq_comm]

lemma highBit4372_testBit (j m : ℕ) :
    Nat.testBit (highBit4372 j) m = decide (m = 1088 * j + 575) := by
  simp only [highBit4372, nat_shiftLeft_eq, one_mul, nat_add_eq, nat_mul_eq, Nat.testBit_two_pow]
  have : 575 + 1088 * j = 1088 * j + 575 := by omega
  rw [this]; by_cases h : m = 1088 * j + 575 <;> simp [h, eq_comm]

/-- Key GMP-SIMD 4,372-wall dot-product extraction. -/
lemma simd_dot_extract_4372 {a1 a2 : ℕ → NVec9} {b1 b2 : NVec9} {Ba Bb : ℕ}
    (hBa : 0 < Ba) (hBb : 0 < Bb) (hbound : 18 * (Ba * Bb) ≤ 2 ^ 64)
    (ha1 : ∀ j < 4372, (a1 j).ltBound Ba = true)
    (ha2 : ∀ j < 4372, (a2 j).ltBound Ba = true)
    (hb1 : b1.ltBound Bb = true) (hb2 : b2.ltBound Bb = true) :
    let A1 := ∑ j ∈ Finset.range 4372, packNVec64 (a1 j) * 2 ^ (1088 * j)
    let A2 := ∑ j ∈ Finset.range 4372, packNVec64 (a2 j) * 2 ^ (1088 * j)
    Nat.land (Nat.add (Nat.mul A1 (packNVec64Rev b1)) (Nat.mul A2 (packNVec64Rev b2))) slotMask4372 =
      ∑ j ∈ Finset.range 4372, (((a1 j).dot b1 + (a2 j).dot b2) * 2 ^ 512) * 2 ^ (1088 * j) := by
  intro A1 A2
  let block : ℕ → ℕ := fun j =>
    ∑ s ∈ Finset.range 17, (conv9 (a1 j) b1 s + conv9 (a2 j) b2 s) * 2 ^ (64 * s)
  have hslot_lt : ∀ j < 4372, ∀ s < 17, conv9 (a1 j) b1 s + conv9 (a2 j) b2 s < 2 ^ 64 := by
    intro j hj s _
    have h1 := conv9_strict_lt hBa hBb (ha1 j hj) hb1 s
    have h2 := conv9_strict_lt hBa hBb (ha2 j hj) hb2 s
    omega
  have hblock_lt : ∀ j < 4372, block j < 2 ^ 1088 := fun j hj => by
    simpa only [show 64 * 17 = 1088 by decide] using
      sum_shift_lt 64 17 (fun s => conv9 (a1 j) b1 s + conv9 (a2 j) b2 s) (hslot_lt j hj)
  have hdot_lt : ∀ j < 4372, ((a1 j).dot b1 + (a2 j).dot b2) * 2 ^ 512 < 2 ^ 1088 := by
    intro j hj
    have h8 := hslot_lt j hj 8 (by decide)
    rw [conv9_eight, conv9_eight] at h8
    exact mul_pow512_lt_pow1088 h8
  have hprod : Nat.add (Nat.mul A1 (packNVec64Rev b1)) (Nat.mul A2 (packNVec64Rev b2)) =
      ∑ j ∈ Finset.range 4372, block j * 2 ^ (1088 * j) := by
    simp only [A1, A2, nat_add_eq, nat_mul_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm (packNVec64 (a1 j)), mul_right_comm (packNVec64 (a2 j)), ← add_mul,
      packNVec64_eq_sum, packNVec64_eq_sum, packNVec64Rev_eq_sum, packNVec64Rev_eq_sum,
      mul_pack_conv9, mul_pack_conv9, ← Finset.sum_add_distrib]
    exact congrArg (· * 2 ^ (1088 * j)) (Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm)
  rw [hprod]
  apply Nat.eq_of_testBit_eq
  intro m
  rw [nat_land_eq, Nat.testBit_and, slotMask4372_testBit]
  by_cases hm : 1088 * 4372 ≤ m
  · have hq : ¬ m / 1088 < 4372 := by omega
    rw [sum_shift_testBit_ge 1088 4372 _ hdot_lt hm]
    simp [hq]
  · set q := m / 1088
    set r := m % 1088
    have hq : q < 4372 := by omega
    have hr : r < 1088 := Nat.mod_lt m (by decide)
    have hdecomp : m = 1088 * q + r := by omega
    conv_lhs => rw [hdecomp, sum_shift_testBit 1088 4372 _ hblock_lt hq hr]
    conv_rhs => rw [hdecomp, sum_shift_testBit 1088 4372 _ hdot_lt hq hr]
    simp only [decide_eq_true hq, Bool.true_and, testBit_mul_two_pow]
    by_cases hge : 512 ≤ r
    · by_cases hlt576 : r < 576
      · simp only [decide_eq_true hge, decide_eq_true hlt576, Bool.and_true, Bool.true_and]
        have hrem : r = 64 * 8 + (r - 512) := by omega
        have hb64 : r - 512 < 64 := by omega
        dsimp only [block]
        conv_lhs => rw [hrem, sum_shift_testBit 64 17 _ (hslot_lt q hq) (by decide) hb64]
        rw [conv9_eight, conv9_eight]
      · simp only [decide_eq_true hge, decide_eq_false hlt576, Bool.and_false, Bool.true_and]
        have h8 := hslot_lt q hq 8 (by decide)
        rw [conv9_eight, conv9_eight] at h8
        have hlt_pow : (a1 q).dot b1 + (a2 q).dot b2 < 2 ^ (r - 512) :=
          lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.testBit_lt_two_pow hlt_pow).symm
    · simp only [decide_eq_false hge, Bool.false_and, Bool.and_false]

/-- Borrow-free bit-63 parallel comparison. -/
lemma simd_cmp64_testBit {l r : ℕ → ℕ}
    (hl : ∀ j < 4372, l j < 2 ^ 63) (hr : ∀ j < 4372, r j < 2 ^ 63)
    {j : ℕ} (hj : j < 4372) :
    let L := ∑ i ∈ Finset.range 4372, (l i * 2 ^ 512) * 2 ^ (1088 * i)
    let R := ∑ i ∈ Finset.range 4372, (r i * 2 ^ 512) * 2 ^ (1088 * i)
    Nat.testBit (Nat.land (Nat.sub (Nat.add L highMask4372) R) highMask4372) (1088 * j + 575) =
      decide (r j ≤ l j) := by
  intro L R
  have hsub : Nat.sub (Nat.add L highMask4372) R =
      ∑ i ∈ Finset.range 4372, ((l i + 2 ^ 63 - r i) * 2 ^ 512) * 2 ^ (1088 * i) := by
    simp only [nat_sub_eq, nat_add_eq]
    apply Nat.sub_eq_of_eq_add
    dsimp only [L, R]
    rw [highMask4372_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hri := hr i (Finset.mem_range.mp hi)
    have h1 : (l i + 2 ^ 63 - r i) + r i = l i + 2 ^ 63 := by omega
    have h575 : 2 ^ 575 = 2 ^ 63 * 2 ^ 512 := by rw [← pow_add]
    rw [h575, ← add_mul, ← add_mul, ← add_mul, ← add_mul, h1]
  rw [nat_land_eq, Nat.testBit_and, highMask4372_testBit]
  have hdiv : (1088 * j + 575) / 1088 = j := by omega
  have hmod : (1088 * j + 575) % 1088 = 575 := by omega
  rw [hdiv, hmod, decide_eq_true hj, decide_eq_true rfl, Bool.and_true, Bool.and_true, hsub]
  have hlt : ∀ i < 4372, (l i + 2 ^ 63 - r i) * 2 ^ 512 < 2 ^ 1088 := by
    intro i hi
    have hli := hl i hi
    exact mul_pow512_lt_pow1088 (by omega)
  rw [sum_shift_testBit 1088 4372 _ hlt hj (by decide), testBit_mul_two_pow]
  have h512 : 512 ≤ 575 := by decide
  rw [decide_eq_true h512, Bool.true_and, show 575 - 512 = 63 by decide]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlj := hl j hj
  have hrj := hr j hj
  by_cases hle : r j ≤ l j
  · have hq : (l j + 2 ^ 63 - r j) / 2 ^ 63 = 1 := by omega
    rw [hq, decide_eq_true hle]; rfl
  · have hq : (l j + 2 ^ 63 - r j) / 2 ^ 63 = 0 := by omega
    rw [hq, decide_eq_false hle]; rfl

/-- `B64` packed `9×9` matrix multiplication soundness: `checkMatMulEq64 A B C = true → A * B = C`. -/
theorem checkMatMulEq64_sound {A B C : SMat9} (h : checkMatMulEq64 A B C = true) :
    A.toMatrix * B.toMatrix = C.toMatrix := by
  simp only [checkMatMulEq64, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨hA, hB⟩, hC⟩, heq⟩
  simp only [SMat9.ltBound, NMat9.ltBound, Bool.and_eq_true] at hA hB hC
  have hrow_lt : ∀ (M : NMat9),
      ((((((((M.r0.ltBound B24 = true ∧ M.r1.ltBound B24 = true) ∧ M.r2.ltBound B24 = true) ∧
        M.r3.ltBound B24 = true) ∧ M.r4.ltBound B24 = true) ∧ M.r5.ltBound B24 = true) ∧
        M.r6.ltBound B24 = true) ∧ M.r7.ltBound B24 = true) ∧ M.r8.ltBound B24 = true) →
      ∀ i : Fin 9, (M.row i).ltBound B24 = true := by
    intro M hM i
    fin_cases i <;> simp [NMat9.row, hM]
  have hAp := hrow_lt A.p hA.1
  have hAm := hrow_lt A.m hA.2
  have hBp_row := hrow_lt B.p hB.1
  have hBm_row := hrow_lt B.m hB.2
  have hCp := hrow_lt C.p hC.1
  have hCm := hrow_lt C.m hC.2
  have htrans_lt : ∀ (M : NMat9), (∀ i : Fin 9, (M.row i).ltBound B24 = true) →
      ∀ j : Fin 9, (M.transpose.row j).ltBound B24 = true := by
    intro M hM j
    have hget : ∀ i : Fin 9, nvecGetNat (M.transpose.row j) i.val = nvecGetNat (M.row i) j.val := by
      intro i; fin_cases i <;> fin_cases j <;> rfl
    have hlt_all : ∀ i : Fin 9, nvecGetNat (M.transpose.row j) i.val < B24 := fun i => by
      rw [hget i]; exact nvecGetNat_lt (hM i) j.isLt
    simp only [NVec9.ltBound, Bool.and_eq_true, Nat.blt_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hlt_all 0, hlt_all 1⟩, hlt_all 2⟩, hlt_all 3⟩, hlt_all 4⟩, hlt_all 5⟩,
      hlt_all 6⟩, hlt_all 7⟩, hlt_all 8⟩
  have hBp := htrans_lt B.p hBp_row
  have hBm := htrans_lt B.m hBm_row
  let rowAt : NMat9 → ℕ → NVec9 := fun M i => M.row ⟨i % 9, Nat.mod_lt _ (by decide)⟩
  let colAt : NMat9 → ℕ → NVec9 := fun M j => M.transpose.row ⟨j % 9, Nat.mod_lt _ (by decide)⟩
  have hrowAt_eq : ∀ (M : NMat9) (i : Fin 9), rowAt M i.val = M.row i := fun M i => by
    simp only [rowAt, Nat.mod_eq_of_lt i.isLt]
  have hcolAt_eq : ∀ (M : NMat9) (j : Fin 9), colAt M j.val = M.transpose.row j := fun M j => by
    simp only [colAt, Nat.mod_eq_of_lt j.isLt]
  have hrow_sum : ∀ M : NMat9,
      packNMatRow64 M = ∑ i ∈ Finset.range 9, packNVec64 (rowAt M i) * 2 ^ (9792 * i) := fun M =>
    horner9_nat_eq_sum 9792 (fun i => packNVec64 (rowAt M i))
  have hcol_sum : ∀ M : NMat9,
      packNMatCol64Rev M = ∑ j ∈ Finset.range 9, packNVec64Rev (colAt M j) * 2 ^ (1088 * j) := fun M =>
    horner9_nat_eq_sum 1088 (fun j => packNVec64Rev (colAt M j))
  have hout_sum : ∀ M : NMat9,
      packNMatOut64 M =
        ∑ k ∈ Finset.range 81, (nvecGetNat (rowAt M (k / 9)) (k % 9) * 2 ^ 512) * 2 ^ (1088 * k) := by
    intro M
    have hvec_out : ∀ v : NVec9,
        packNVecOut64 v = ∑ j ∈ Finset.range 9, nvecGetNat v j * 2 ^ (1088 * j) := fun v =>
      horner9_nat_eq_sum 1088 (nvecGetNat v)
    have h81 : ∑ k ∈ Finset.range 81, (nvecGetNat (rowAt M (k / 9)) (k % 9) * 2 ^ 512) * 2 ^ (1088 * k) =
        (∑ i ∈ Finset.range 9,
          (∑ j ∈ Finset.range 9, nvecGetNat (rowAt M i) j * 2 ^ (1088 * j)) * 2 ^ (9792 * i)) * 2 ^ 512 := by
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => 9 * p.1 + p.2) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p1 hp1 p2 hp2 h12
        dsimp only at h12
        simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
        ext <;> omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨(k / 9, k % 9), ?_, by dsimp only; omega⟩
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro p hp
        dsimp only
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hdiv : (9 * p.1 + p.2) / 9 = p.1 := by omega
        have hmod : (9 * p.1 + p.2) % 9 = p.2 := by omega
        rw [hdiv, hmod]
        have hpow : 2 ^ (1088 * p.2) * 2 ^ (9792 * p.1) = 2 ^ (1088 * (9 * p.1 + p.2)) := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by ring)
        rw [mul_assoc (nvecGetNat (rowAt M p.1) p.2), hpow, mul_right_comm]
    rw [h81]
    have hhor' : packNMatOut64 M = (∑ i ∈ Finset.range 9, packNVecOut64 (rowAt M i) * 2 ^ (9792 * i)) * 2 ^ 512 :=
      (nat_shiftLeft_eq _ 512).trans (congrArg (· * 2 ^ 512) (horner9_nat_eq_sum 9792 (fun i => packNVecOut64 (rowAt M i))))
    rw [hhor']
    simp_rw [hvec_out]
  have hmask81 : matMask64 = ∑ k ∈ Finset.range 81, ((2 ^ 64 - 1) * 2 ^ 512) * 2 ^ (1088 * k) := by
    rw [matMask64, nat_shiftLeft_eq,
      repShiftFuel_eq_sum _ 9792 6 9 (Or.inr ⟨by decide, by decide⟩),
      repShiftFuel_eq_sum B64M1 1088 6 9 (Or.inr ⟨by decide, by decide⟩), B64M1_eq]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => 9 * p.1 + p.2) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
    · intro p1 hp1 p2 hp2 h12
      dsimp only at h12
      simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
      ext <;> omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨(k / 9, k % 9), ?_, by dsimp only; omega⟩
      simp only [Finset.mem_product, Finset.mem_range]; omega
    · intro p _
      dsimp only
      have hpow : 2 ^ (1088 * p.2) * 2 ^ (9792 * p.1) = 2 ^ (1088 * (9 * p.1 + p.2)) := by
        rw [← pow_add]; exact congrArg (2 ^ ·) (by ring)
      rw [mul_assoc (2 ^ 64 - 1), hpow, mul_right_comm]
  have hmask_extract : ∀ (X1 X2 Y1 Y2 : NMat9),
      (∀ i : Fin 9, (X1.row i).ltBound B24 = true) →
      (∀ i : Fin 9, (X2.row i).ltBound B24 = true) →
      (∀ j : Fin 9, (Y1.transpose.row j).ltBound B24 = true) →
      (∀ j : Fin 9, (Y2.transpose.row j).ltBound B24 = true) →
      Nat.land (Nat.add (Nat.mul (packNMatRow64 X1) (packNMatCol64Rev Y1))
                        (Nat.mul (packNMatRow64 X2) (packNMatCol64Rev Y2))) matMask64 =
        ∑ k ∈ Finset.range 81,
          (((rowAt X1 (k / 9)).dot (colAt Y1 (k % 9)) +
            (rowAt X2 (k / 9)).dot (colAt Y2 (k % 9))) * 2 ^ 512) * 2 ^ (1088 * k) := by
    intro X1 X2 Y1 Y2 hX1 hX2 hY1 hY2
    let blk : ℕ → ℕ := fun k =>
      ∑ s ∈ Finset.range 17,
        (conv9 (rowAt X1 (k / 9)) (colAt Y1 (k % 9)) s +
         conv9 (rowAt X2 (k / 9)) (colAt Y2 (k % 9)) s) * 2 ^ (64 * s)
    have hslot_lt : ∀ k < 81, ∀ s < 17,
        conv9 (rowAt X1 (k / 9)) (colAt Y1 (k % 9)) s +
        conv9 (rowAt X2 (k / 9)) (colAt Y2 (k % 9)) s < 2 ^ 64 := by
      intro k _ s _
      have h1 := conv9_strict_lt (by decide : 0 < B24) (by decide : 0 < B24)
        (hX1 ⟨k / 9 % 9, Nat.mod_lt _ (by decide)⟩) (hY1 ⟨k % 9 % 9, Nat.mod_lt _ (by decide)⟩) s
      have h2 := conv9_strict_lt (by decide : 0 < B24) (by decide : 0 < B24)
        (hX2 ⟨k / 9 % 9, Nat.mod_lt _ (by decide)⟩) (hY2 ⟨k % 9 % 9, Nat.mod_lt _ (by decide)⟩) s
      have hb : 18 * (B24 * B24) < 2 ^ 64 := by norm_num [B24_eq]
      dsimp only [rowAt, colAt]
      omega
    have hblk_lt : ∀ k < 81, blk k < 2 ^ 1088 := fun k hk => by
      simpa only [show 64 * 17 = 1088 by decide] using sum_shift_lt 64 17 _ (hslot_lt k hk)
    have hdot_lt : ∀ k < 81,
        ((rowAt X1 (k / 9)).dot (colAt Y1 (k % 9)) +
         (rowAt X2 (k / 9)).dot (colAt Y2 (k % 9))) * 2 ^ 512 < 2 ^ 1088 := by
      intro k hk
      have h8 := hslot_lt k hk 8 (by decide)
      rw [conv9_eight, conv9_eight] at h8
      exact mul_pow512_lt_pow1088 h8
    have hprod_one : ∀ (X Y : NMat9),
        packNMatRow64 X * packNMatCol64Rev Y =
          ∑ k ∈ Finset.range 81,
            (∑ s ∈ Finset.range 17,
              conv9 (rowAt X (k / 9)) (colAt Y (k % 9)) s * 2 ^ (64 * s)) * 2 ^ (1088 * k) := by
      intro X Y
      rw [hrow_sum X, hcol_sum Y, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => 9 * p.1 + p.2) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p1 hp1 p2 hp2 h12
        dsimp only at h12
        simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
        ext <;> omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨(k / 9, k % 9), ?_, by dsimp only; omega⟩
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro p hp
        dsimp only
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hdiv : (9 * p.1 + p.2) / 9 = p.1 := by omega
        have hmod : (9 * p.1 + p.2) % 9 = p.2 := by omega
        rw [hdiv, hmod, ← mul_pack_conv9, ← packNVec64_eq_sum, ← packNVec64Rev_eq_sum]
        have hpow : 2 ^ (9792 * p.1) * 2 ^ (1088 * p.2) = 2 ^ (1088 * (9 * p.1 + p.2)) := by
          rw [← pow_add]; exact congrArg (2 ^ ·) (by ring)
        rw [← hpow, mul_mul_mul_comm]
    have hprod : Nat.add (Nat.mul (packNMatRow64 X1) (packNMatCol64Rev Y1))
                         (Nat.mul (packNMatRow64 X2) (packNMatCol64Rev Y2)) =
        ∑ k ∈ Finset.range 81, blk k * 2 ^ (1088 * k) := by
      simp only [nat_add_eq, nat_mul_eq, hprod_one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_mul]
      refine congrArg (· * 2 ^ (1088 * k)) ?_
      dsimp only [blk]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
    rw [hprod]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [nat_land_eq, Nat.testBit_and, hmask81]
    have hm_lt : ∀ k < 81, (2 ^ 64 - 1) * 2 ^ 512 < 2 ^ 1088 :=
      fun _ _ => mul_pow512_lt_pow1088 (Nat.sub_lt (by positivity) (by decide))
    by_cases hm : 1088 * 81 ≤ m
    · rw [sum_shift_testBit_ge 1088 81 _ hm_lt hm, sum_shift_testBit_ge 1088 81 _ hdot_lt hm,
        Bool.and_false]
    · set q := m / 1088
      set r := m % 1088
      have hq : q < 81 := by omega
      have hr : r < 1088 := Nat.mod_lt m (by decide)
      have hdecomp : m = 1088 * q + r := by omega
      rw [hdecomp, sum_shift_testBit 1088 81 _ hblk_lt hq hr,
        sum_shift_testBit 1088 81 _ hm_lt hq hr, sum_shift_testBit 1088 81 _ hdot_lt hq hr,
        testBit_mul_two_pow, testBit_mul_two_pow]
      by_cases hge : 512 ≤ r
      · simp only [decide_eq_true hge, Bool.true_and, Nat.testBit_two_pow_sub_one]
        by_cases hlt64 : r - 512 < 64
        · simp only [decide_eq_true hlt64, Bool.and_true]
          have hrem : r = 64 * 8 + (r - 512) := by omega
          dsimp only [blk]
          conv_lhs => rw [hrem, sum_shift_testBit 64 17 _ (hslot_lt q hq) (by decide) hlt64]
          rw [conv9_eight, conv9_eight]
        · simp only [decide_eq_false hlt64, Bool.and_false]
          have h8 := hslot_lt q hq 8 (by decide)
          rw [conv9_eight, conv9_eight] at h8
          exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le h8 (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      · simp only [decide_eq_false hge, Bool.false_and, Bool.and_false]
  have hP := hmask_extract A.p A.m B.p B.m hAp hAm hBp hBm
  have hN := hmask_extract A.p A.m B.m B.p hAp hAm hBm hBp
  rw [hP, hN, hout_sum C.m, hout_sum C.p, nat_add_eq, nat_add_eq,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at heq
  have hsum_eq :
      ∑ k ∈ Finset.range 81,
        (((rowAt A.p (k / 9)).dot (colAt B.p (k % 9)) +
          (rowAt A.m (k / 9)).dot (colAt B.m (k % 9)) +
          nvecGetNat (rowAt C.m (k / 9)) (k % 9)) * 2 ^ 512) * 2 ^ (1088 * k) =
      ∑ k ∈ Finset.range 81,
        (((rowAt A.p (k / 9)).dot (colAt B.m (k % 9)) +
          (rowAt A.m (k / 9)).dot (colAt B.p (k % 9)) +
          nvecGetNat (rowAt C.p (k / 9)) (k % 9)) * 2 ^ 512) * 2 ^ (1088 * k) := by
    refine (Finset.sum_congr rfl fun k _ => by rw [add_mul, add_mul]).trans
      (heq.trans (Finset.sum_congr rfl fun k _ => by rw [← add_mul, ← add_mul]))
  have hdigit_lt : ∀ (X1 X2 Y1 Y2 Z : NMat9),
      (∀ i : Fin 9, (X1.row i).ltBound B24 = true) →
      (∀ i : Fin 9, (X2.row i).ltBound B24 = true) →
      (∀ j : Fin 9, (Y1.transpose.row j).ltBound B24 = true) →
      (∀ j : Fin 9, (Y2.transpose.row j).ltBound B24 = true) →
      (∀ i : Fin 9, (Z.row i).ltBound B24 = true) →
      ∀ k < 81,
        (((rowAt X1 (k / 9)).dot (colAt Y1 (k % 9)) +
          (rowAt X2 (k / 9)).dot (colAt Y2 (k % 9)) +
          nvecGetNat (rowAt Z (k / 9)) (k % 9)) * 2 ^ 512) < 2 ^ 1088 := by
    intro X1 X2 Y1 Y2 Z hX1 hX2 hY1 hY2 hZ k _
    have h1 := conv9_lt (hX1 ⟨k / 9 % 9, Nat.mod_lt _ (by decide)⟩) (hY1 ⟨k % 9 % 9, Nat.mod_lt _ (by decide)⟩) 8
    have h2 := conv9_lt (hX2 ⟨k / 9 % 9, Nat.mod_lt _ (by decide)⟩) (hY2 ⟨k % 9 % 9, Nat.mod_lt _ (by decide)⟩) 8
    rw [conv9_eight] at h1 h2
    have h3 : nvecGetNat (rowAt Z (k / 9)) (k % 9) < B24 :=
      nvecGetNat_lt (hZ ⟨k / 9 % 9, Nat.mod_lt _ (by decide)⟩) (Nat.mod_lt _ (by decide))
    have hbd : 9 * (B24 * B24) + 9 * (B24 * B24) + B24 < 2 ^ 64 := by norm_num [B24_eq]
    dsimp only [rowAt, colAt] at h3 ⊢
    exact mul_pow512_lt_pow1088 (by omega)
  ext i j
  set k := 9 * i.val + j.val
  have hk : k < 81 := by omega
  have hL := sum_shift_div_mod 1088 81 _ (hdigit_lt A.p A.m B.p B.m C.m hAp hAm hBp hBm hCm) hk
  have hR := sum_shift_div_mod 1088 81 _ (hdigit_lt A.p A.m B.m B.p C.p hAp hAm hBm hBp hCp) hk
  rw [hsum_eq] at hL
  have hmul_eq :
      ((rowAt A.p (k / 9)).dot (colAt B.p (k % 9)) +
       (rowAt A.m (k / 9)).dot (colAt B.m (k % 9)) +
       nvecGetNat (rowAt C.m (k / 9)) (k % 9)) * 2 ^ 512 =
      ((rowAt A.p (k / 9)).dot (colAt B.m (k % 9)) +
       (rowAt A.m (k / 9)).dot (colAt B.p (k % 9)) +
       nvecGetNat (rowAt C.p (k / 9)) (k % 9)) * 2 ^ 512 := hL.symm.trans hR
  have hnat_eq := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ 512) hmul_eq
  have hkdiv : k / 9 = i.val := by omega
  have hkmod : k % 9 = j.val := by omega
  rw [hkdiv, hkmod, hrowAt_eq, hrowAt_eq, hrowAt_eq, hrowAt_eq, hcolAt_eq, hcolAt_eq] at hnat_eq
  have hint : (((A.p.row i).dot (B.p.transpose.row j) : ℤ) + ((A.m.row i).dot (B.m.transpose.row j) : ℤ) +
      (nvecGetNat (C.m.row i) j.val : ℤ)) =
      (((A.p.row i).dot (B.m.transpose.row j) : ℤ) + ((A.m.row i).dot (B.p.transpose.row j) : ℤ) +
      (nvecGetNat (C.p.row i) j.val : ℤ)) := by exact_mod_cast hnat_eq
  have hAB : (A.toMatrix * B.toMatrix) i j =
      ((A.p.row i).dot (B.p.transpose.row j) : ℤ) + ((A.m.row i).dot (B.m.transpose.row j) : ℤ) -
      ((A.p.row i).dot (B.m.transpose.row j) : ℤ) - ((A.m.row i).dot (B.p.transpose.row j) : ℤ) := by
    have hdot_mul : ∀ (X Y : NMat9), ((X.row i).dot (Y.transpose.row j) : ℤ) = (X.toMatrix * Y.toMatrix) i j := by
      intro X Y
      rw [← NMat9.mul_toMatrix]
      have h1 : (X.mul Y).toMatrix i j = ((X.mul Y).row i).toFin9 j := rfl
      rw [h1]
      fin_cases i <;> fin_cases j <;> rfl
    rw [hdot_mul A.p B.p, hdot_mul A.m B.m, hdot_mul A.p B.m, hdot_mul A.m B.p]
    simp only [SMat9.toMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
    ring
  have hCij : C.toMatrix i j = (nvecGetNat (C.p.row i) j.val : ℤ) - (nvecGetNat (C.m.row i) j.val : ℤ) := by
    simp only [SMat9.toMatrix, NMat9.toMatrix, Matrix.sub_apply, Matrix.of_apply, NVec9.toFin9_eq_getNat]
  rw [hAB, hCij]
  linarith

/-! ### 4b. `B128` Packed `PVec` Soundness Lemmas -/

/-- `PVec.Rep B v z`: `v` is the exact `B128`-packed representation of a signed 9D vector `u`
with all coordinates `< B` and `u.toFin9 = z`. -/
def PVec.Rep (B : ℕ) (v : PVec) (z : Fin 9 → ℤ) : Prop :=
  ∃ u : SVec9, v = packSVec128 u ∧ u.ltBound B = true ∧ u.toFin9 = z

lemma PVec.rep_pack {u : SVec9} {B : ℕ} (h : u.ltBound B = true) :
    PVec.Rep B (packSVec128 u) u.toFin9 := ⟨u, rfl, h, rfl⟩

lemma PVec.rep_zero : PVec.Rep 1 (0, 0) 0 := by
  refine ⟨SVec9.zero, ?_, by decide, SVec9.zero_toFin9⟩
  simp [packSVec128, SVec9.zero, packNVec128, NVec9.zero]

lemma NVec9.ltBound_add {a b : NVec9} {Ba Bb : ℕ}
    (ha : a.ltBound Ba = true) (hb : b.ltBound Bb = true) :
    (a.add b).ltBound (Ba + Bb) = true := by
  simp only [NVec9.ltBound, NVec9.add, Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at ha hb ⊢
  rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩
  rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

lemma NVec9.ltBound_smul {v : NVec9} {c C B : ℕ}
    (hc : c < C) (hv : v.ltBound B = true) :
    (v.smul c).ltBound (C * B) = true := by
  simp only [NVec9.ltBound, NVec9.smul, Bool.and_eq_true, Nat.blt_eq, nat_mul_eq] at hv ⊢
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨v0, v1⟩, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, v7⟩, v8⟩
  have hle : ∀ x < B, c * x < C * B := fun x hx => Nat.mul_lt_mul'' hc hx
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hle _ v0, hle _ v1⟩, hle _ v2⟩, hle _ v3⟩, hle _ v4⟩, hle _ v5⟩, hle _ v6⟩, hle _ v7⟩, hle _ v8⟩

lemma NVec9.ltBound_mono {v : NVec9} {B1 B2 : ℕ} (h : v.ltBound B1 = true) (hle : B1 ≤ B2) :
    v.ltBound B2 = true := by
  simp only [NVec9.ltBound, Bool.and_eq_true, Nat.blt_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨v0, v1⟩, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, v7⟩, v8⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

lemma SVec9.ltBound_mono {v : SVec9} {B1 B2 : ℕ} (h : v.ltBound B1 = true) (hle : B1 ≤ B2) :
    v.ltBound B2 = true := by
  simp only [SVec9.ltBound, Bool.and_eq_true] at h ⊢
  exact ⟨NVec9.ltBound_mono h.1 hle, NVec9.ltBound_mono h.2 hle⟩

lemma PVec.rep_mono {B1 B2 : ℕ} {v : PVec} {z : Fin 9 → ℤ}
    (h : PVec.Rep B1 v z) (hle : B1 ≤ B2) : PVec.Rep B2 v z := by
  rcases h with ⟨u, rfl, hlt, rfl⟩
  exact ⟨u, rfl, SVec9.ltBound_mono hlt hle, rfl⟩

lemma PVec.rep_add {B1 B2 : ℕ} {v1 v2 : PVec} {z1 z2 : Fin 9 → ℤ}
    (h1 : PVec.Rep B1 v1 z1) (h2 : PVec.Rep B2 v2 z2) :
    PVec.Rep (B1 + B2) (PVec.add v1 v2) (z1 + z2) := by
  rcases h1 with ⟨u1, rfl, hlt1, rfl⟩
  rcases h2 with ⟨u2, rfl, hlt2, rfl⟩
  simp only [SVec9.ltBound, Bool.and_eq_true] at hlt1 hlt2
  refine ⟨u1.add u2, ?_, ?_, SVec9.add_toFin9 u1 u2⟩
  · simp [PVec.add, packSVec128, SVec9.add, packNVec128_add]
  · simp [SVec9.ltBound, SVec9.add, NVec9.ltBound_add hlt1.1 hlt2.1, NVec9.ltBound_add hlt1.2 hlt2.2]

lemma PVec.rep_sub {B1 B2 : ℕ} {v1 v2 : PVec} {z1 z2 : Fin 9 → ℤ}
    (h1 : PVec.Rep B1 v1 z1) (h2 : PVec.Rep B2 v2 z2) :
    PVec.Rep (B1 + B2) (PVec.sub v1 v2) (z1 - z2) := by
  rcases h1 with ⟨u1, rfl, hlt1, rfl⟩
  rcases h2 with ⟨u2, rfl, hlt2, rfl⟩
  simp only [SVec9.ltBound, Bool.and_eq_true] at hlt1 hlt2
  refine ⟨u1.sub u2, ?_, ?_, SVec9.sub_toFin9 u1 u2⟩
  · simp [PVec.sub, packSVec128, SVec9.sub, packNVec128_add]
  · simp [SVec9.ltBound, SVec9.sub, NVec9.ltBound_add hlt1.1 hlt2.2, NVec9.ltBound_add hlt1.2 hlt2.1]

lemma PVec.rep_smul {B C c : ℕ} {v : PVec} {z : Fin 9 → ℤ}
    (hc : c < C) (h : PVec.Rep B v z) :
    PVec.Rep (C * B) (PVec.smul c v) ((c : ℤ) • z) := by
  rcases h with ⟨u, rfl, hlt, rfl⟩
  simp only [SVec9.ltBound, Bool.and_eq_true] at hlt
  refine ⟨u.smul c, ?_, ?_, SVec9.smul_toFin9 c u⟩
  · simp [PVec.smul, packSVec128, SVec9.smul, packNVec128_smul]
  · simp [SVec9.ltBound, SVec9.smul, NVec9.ltBound_smul hc hlt.1, NVec9.ltBound_smul hc hlt.2]

lemma PVec.rep_signedSmul {B C c : ℕ} (pos : Bool) {v : PVec} {z : Fin 9 → ℤ}
    (hc : c < C) (h : PVec.Rep B v z) :
    PVec.Rep (C * B) (PVec.signedSmul pos c v) ((if pos then (c : ℤ) else -(c : ℤ)) • z) := by
  rcases h with ⟨u, rfl, hlt, rfl⟩
  simp only [SVec9.ltBound, Bool.and_eq_true] at hlt
  refine ⟨u.signedSmul pos c, ?_, ?_, SVec9.signedSmul_toFin9 pos c u⟩
  · cases pos <;> simp [PVec.signedSmul, packSVec128, SVec9.signedSmul, SVec9.smul, SVec9.neg, packNVec128_smul]
  · cases pos <;> simp [SVec9.ltBound, SVec9.signedSmul, SVec9.smul, SVec9.neg,
      NVec9.ltBound_smul hc hlt.1, NVec9.ltBound_smul hc hlt.2]

lemma PVec.unpack_toFin9 {B : ℕ} {v : PVec} {z : Fin 9 → ℤ}
    (h : PVec.Rep B v z) (hB : B ≤ B128) :
    (unpackSVec128 v).toFin9 = z := by
  rcases h with ⟨u, rfl, hlt, rfl⟩
  have h128 := SVec9.ltBound_mono hlt hB
  simp only [SVec9.ltBound, Bool.and_eq_true] at h128
  simp only [unpackSVec128, packSVec128, unpackNVec128_packNVec128 h128.1,
    unpackNVec128_packNVec128 h128.2]

lemma PVec.eq_zero_of_isZero {B : ℕ} {v : PVec} {z : Fin 9 → ℤ}
    (h : PVec.Rep B v z) (hB : B ≤ B128) (hz : PVec.isZero v = true) : z = 0 := by
  rcases h with ⟨u, rfl, hlt, rfl⟩
  have h128 := SVec9.ltBound_mono hlt hB
  simp only [SVec9.ltBound, Bool.and_eq_true] at h128
  simp only [PVec.isZero, packSVec128, Nat.beq_eq] at hz
  have hup := congrArg unpackNVec128 hz
  rw [unpackNVec128_packNVec128 h128.1, unpackNVec128_packNVec128 h128.2] at hup
  ext i; simp [SVec9.toFin9, hup]

lemma PVec.dotPairRev_eq {Ba Bb : ℕ} {v : PVec} {z : Fin 9 → ℤ} {w : SVec9}
    (hBa : 0 < Ba) (hBb : 0 < Bb) (hbound : 18 * (Ba * Bb) ≤ B128)
    (hv : PVec.Rep Ba v z) (hw : w.ltBound Bb = true) :
    ((PVec.dotPairRev v (packSVec128Rev w)).1 : ℤ) -
    ((PVec.dotPairRev v (packSVec128Rev w)).2 : ℤ) = dotProduct z w.toFin9 := by
  rcases hv with ⟨u, rfl, hu, rfl⟩
  simp only [SVec9.ltBound, Bool.and_eq_true] at hu hw
  have hextract : ∀ (a1 a2 b1 b2 : NVec9),
      a1.ltBound Ba = true → a2.ltBound Ba = true → b1.ltBound Bb = true → b2.ltBound Bb = true →
      Nat.mod (Nat.div (Nat.add (Nat.mul (packNVec128 a1) (packNVec128Rev b1))
                                (Nat.mul (packNVec128 a2) (packNVec128Rev b2))) B8_128) B128 =
        a1.dot b1 + a2.dot b2 := by
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2
    simp only [nat_mod_eq, nat_div_eq, nat_add_eq, nat_mul_eq, B8_128_eq, B128_eq,
      packNVec128_eq_sum, packNVec128Rev_eq_sum, mul_pack_conv9, ← Finset.sum_add_distrib]
    have hsum : (∑ s ∈ Finset.range 17, (conv9 a1 b1 s * 2 ^ (128 * s) + conv9 a2 b2 s * 2 ^ (128 * s))) =
        ∑ s ∈ Finset.range 17, (conv9 a1 b1 s + conv9 a2 b2 s) * 2 ^ (128 * s) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [hsum]
    have hlt : ∀ s < 17, conv9 a1 b1 s + conv9 a2 b2 s < 2 ^ 128 := fun s _ => by
      have h1 := conv9_strict_lt hBa hBb ha1 hb1 s
      have h2 := conv9_strict_lt hBa hBb ha2 hb2 s
      rw [B128_eq] at hbound; omega
    have h8 := sum_shift_div_mod 128 17 (fun s => conv9 a1 b1 s + conv9 a2 b2 s) hlt (by decide : 8 < 17)
    dsimp only at h8
    rwa [conv9_eight, conv9_eight] at h8
  simp only [PVec.dotPairRev, packSVec128, packSVec128Rev]
  rw [hextract u.p u.m w.p w.m hu.1 hu.2 hw.1 hw.2, hextract u.p u.m w.m w.p hu.1 hu.2 hw.2 hw.1]
  simpa only [SVec9.dotPair, nat_add_eq] using SVec9.dotPair_eq u w

lemma PVec.dot_eq_zero_of_check {Ba Bb : ℕ} {v : PVec} {z : Fin 9 → ℤ} {w : SVec9}
    (hBa : 0 < Ba) (hBb : 0 < Bb) (hbound : 18 * (Ba * Bb) ≤ B128)
    (hv : PVec.Rep Ba v z) (hw : w.ltBound Bb = true)
    (h : PVec.dotEqZeroRev v (packSVec128Rev w) = true) :
    dotProduct z w.toFin9 = 0 := by
  rw [← PVec.dotPairRev_eq hBa hBb hbound hv hw]
  simp only [PVec.dotEqZeroRev, Nat.beq_eq] at h
  have hZ : ((PVec.dotPairRev v (packSVec128Rev w)).1 : ℤ) =
      ((PVec.dotPairRev v (packSVec128Rev w)).2 : ℤ) := by exact_mod_cast h
  linarith

lemma PVec.dot_lt_zero_of_check {Ba Bb : ℕ} {v : PVec} {z : Fin 9 → ℤ} {w : SVec9}
    (hBa : 0 < Ba) (hBb : 0 < Bb) (hbound : 18 * (Ba * Bb) ≤ B128)
    (hv : PVec.Rep Ba v z) (hw : w.ltBound Bb = true)
    (h : PVec.dotLtZeroRev v (packSVec128Rev w) = true) :
    dotProduct z w.toFin9 < 0 := by
  rw [← PVec.dotPairRev_eq hBa hBb hbound hv hw]
  simp only [PVec.dotLtZeroRev, Nat.blt_eq] at h
  have hZ : ((PVec.dotPairRev v (packSVec128Rev w)).1 : ℤ) <
      ((PVec.dotPairRev v (packSVec128Rev w)).2 : ℤ) := by exact_mod_cast h
  linarith

end BitParallel

/-! ### 5. Shardable Range-Check Helpers & Bundled Verified Facet Table (`VerifiedTables`) -/

/-- `D_2` group element indexed by `m ∈ {0, 1, 2, 3}`. -/
def d2GroupElem (J_g S_g : IntOrthGroup G_UA7) : ℕ → IntOrthGroup G_UA7
  | 0 => 1
  | 1 => J_g
  | 2 => S_g
  | _ => J_g * S_g

lemma d2GroupElem_mem {J_g S_g : IntOrthGroup G_UA7} {m : ℕ} (hm : m < 4) :
    d2GroupElem J_g S_g m ∈ d2Elems J_g S_g := by
  interval_cases m <;> simp [d2GroupElem, d2Elems]

lemma checkDagSteps_sound {X Xi J : SMat9} {allMats : BTree SMat9} {rankTree : BTree ℕ}
    {r0 : ℕ} {steps : List (ℕ × List DagAtom)}
    (h : checkDagSteps X Xi J allMats rankTree r0 steps = true)
    (hlt : steps.all (fun x => Nat.blt x.1 1093) = true) :
    ∀ rk, r0 ≤ rk → rk < r0 + steps.length →
      ∃ (k : ℕ) (atoms : List DagAtom) (M M' : SMat9),
        k < 1093 ∧ rankTree.get k = some rk ∧ allMats.get (4 * k) = some M ∧
        evalDagAtoms X Xi J allMats rankTree rk SMat9.eye atoms = some M' ∧ M'.eqv M = true := by
  induction steps generalizing r0 with
  | nil => intro rk hge hlt_len; simp at hlt_len; omega
  | cons hd rest ih =>
    rcases hd with ⟨k, atoms⟩
    intro rk hge hlt_len
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hlt
    unfold checkDagSteps at h
    cases hrk : rankTree.get k with
    | none => rw [hrk] at h; exact Bool.noConfusion h
    | some rval =>
      cases hM : allMats.get (Nat.mul 4 k) with
      | none => rw [hrk, hM] at h; exact Bool.noConfusion h
      | some targetM =>
        rw [hrk, hM] at h; dsimp only at h
        cases heq : Nat.beq rval r0 with
        | false => rw [heq] at h; exact Bool.noConfusion h
        | true =>
          have hrval : rval = r0 := Nat.beq_eq.mp heq
          rw [heq] at h; dsimp only at h
          cases heval : evalDagAtoms X Xi J allMats rankTree r0 SMat9.eye atoms with
          | none => rw [heval] at h; exact Bool.noConfusion h
          | some M' =>
            rw [heval] at h; dsimp only at h
            cases hmeq : M'.eqv targetM with
            | false => rw [hmeq] at h; exact Bool.noConfusion h
            | true =>
              rw [hmeq] at h; dsimp only at h
              rw [nat_add_eq] at h
              by_cases hcur : rk = r0
              · subst hcur
                exact ⟨k, atoms, targetM, M', hlt.1, hrval ▸ hrk, by simpa [nat_mul_eq] using hM, heval, hmeq⟩
              · simp only [List.length_cons] at hlt_len
                exact ih h hlt.2 rk (by omega) (by omega)

lemma checkBijectionRange_sound {n : ℕ} {fwd inv : BTree ℕ} :
    ∀ {s c : ℕ}, checkBijectionRange n fwd inv s c = true →
      ∀ i, s ≤ i → i < s + c → ∃ pos < n, fwd.get i = some pos ∧ inv.get pos = some i
  | _, 0, _, _, hge, hlt => by omega
  | s, c + 1, h, i, hge, hlt => by
    unfold checkBijectionRange at h
    cases hfwd : fwd.get s with
    | none => rw [hfwd] at h; exact Bool.noConfusion h
    | some pos =>
      rw [hfwd] at h; dsimp only at h
      cases hltp : Nat.blt pos n with
      | false => rw [hltp] at h; exact Bool.noConfusion h
      | true =>
        rw [hltp] at h; dsimp only at h
        cases hinv : inv.get pos with
        | none => rw [hinv] at h; exact Bool.noConfusion h
        | some i' =>
          rw [hinv] at h; dsimp only at h
          cases heq : Nat.beq i' s with
          | false => rw [heq] at h; exact Bool.noConfusion h
          | true =>
            rw [heq] at h; dsimp only at h
            rw [nat_add_eq] at h
            by_cases his : i = s
            · subst his
              exact ⟨pos, Nat.blt_eq.mp hltp, hfwd, (Nat.beq_eq.mp heq) ▸ hinv⟩
            · exact checkBijectionRange_sound h i (by omega) (by omega)

lemma checkFacetsRange_sound {J S JS : SMat9} {p fp xi : SVec9}
    {allMats : BTree SMat9} {ptTree rTree rfTree : BTree SVec9}
    {negPpairTree normTree : BTree ℕ} {invTree : BTree (ℕ × Bool)} :
    ∀ {s c : ℕ},
      checkFacetsRange J S JS p fp xi allMats ptTree rTree rfTree negPpairTree normTree invTree s c = true →
      ∀ k, s ≤ k → k < s + c →
        checkFacetRep J S JS p fp xi allMats ptTree rTree rfTree negPpairTree normTree invTree k = true
  | _, 0, _, _, hge, hlt => by omega
  | s, c + 1, h, k, hge, hlt => by
    unfold checkFacetsRange at h
    cases hrep : checkFacetRep J S JS p fp xi allMats ptTree rTree rfTree negPpairTree normTree invTree s with
    | false => rw [hrep] at h; exact Bool.noConfusion h
    | true =>
      rw [hrep] at h; dsimp only at h
      rw [nat_add_eq] at h
      by_cases hks : k = s
      · subst hks; exact hrep
      · exact checkFacetsRange_sound h k (by omega) (by omega)

lemma checkPtsStrictIncRange_sound {ptTree : BTree SVec9} {sortedTree : BTree ℕ} :
    ∀ {s c : ℕ}, checkPtsStrictIncRange ptTree sortedTree s c = true →
      ∀ pos, s ≤ pos → pos < s + c →
        ∃ i j pi pj, sortedTree.get pos = some i ∧ sortedTree.get (pos + 1) = some j ∧
          ptTree.get i = some pi ∧ ptTree.get j = some pj ∧ pi.lexLt pj = true
  | _, 0, _, _, hge, hlt => by omega
  | s, c + 1, h, pos, hge, hlt => by
    unfold checkPtsStrictIncRange at h
    cases hi : sortedTree.get s with
    | none => rw [hi] at h; exact Bool.noConfusion h
    | some i =>
      cases hj : sortedTree.get (Nat.add s 1) with
      | none => rw [hi, hj] at h; exact Bool.noConfusion h
      | some j =>
        rw [hi, hj] at h; dsimp only at h
        cases hpi : ptTree.get i with
        | none => rw [hpi] at h; exact Bool.noConfusion h
        | some pi =>
          cases hpj : ptTree.get j with
          | none => rw [hpi, hpj] at h; exact Bool.noConfusion h
          | some pj =>
            rw [hpi, hpj] at h; dsimp only at h
            cases hlex : pi.lexLt pj with
            | false => rw [hlex] at h; exact Bool.noConfusion h
            | true =>
              rw [hlex] at h; dsimp only at h
              rw [nat_add_eq] at h hj
              by_cases hps : pos = s
              · subst hps; exact ⟨i, j, pi, pj, hi, hj, hpi, hpj, hlex⟩
              · exact checkPtsStrictIncRange_sound h pos (by omega) (by omega)

/-- Bundled verified facet tables & core metadata for `A1.1.1.3.5_B2.30` (`4,372` active facets). -/
structure VerifiedTables where
  X_g : IntOrthGroup G_UA7
  J_g : IntOrthGroup G_UA7
  hX_app : ∀ x : Fin 9 → ℚ, X_g.val x = (X_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x
  hJ_app : ∀ x : Fin 9 → ℚ, J_g.val x = (J_mat_A1_1_1_3_5_B2_30.map (Int.castRingHom ℚ)).mulVec x
  X_SM : SMat9
  Xi_SM : SMat9
  J_SM : SMat9
  S_SM : SMat9
  JS_SM : SMat9
  p_SV : SVec9
  fp_SV : SVec9
  xi_SV : SVec9
  hX_SM : X_SM.toMatrix = X_mat_A1_1_1_3_5_B2_30
  hXi_SM : Xi_SM.toMatrix * X_mat_A1_1_1_3_5_B2_30 = 1
  hJ_SM : J_SM.toMatrix = J_mat_A1_1_1_3_5_B2_30
  hS_SM : S_SM.toMatrix = S_mat_A1_1_1_3_5_B2_30
  hJS_SM : JS_SM.toMatrix = J_mat_A1_1_1_3_5_B2_30 * S_mat_A1_1_1_3_5_B2_30
  hp_SV : p_SV.toFin9 = p_A1_1_1_3_5_B2_30
  hfp_SV : fp_SV.toFin9 = Q_UA7.mulVec p_A1_1_1_3_5_B2_30
  hxi_SV : xi_SV.toFin9 = xi_A1_1_1_3_5_B2_30
  hp_lt : p_SV.ltBound B16 = true
  hfp_lt : fp_SV.ltBound B16 = true
  allMats : BTree SMat9
  ptTree : BTree SVec9
  rTree : BTree SVec9
  rfTree : BTree SVec9
  negPpairTree : BTree ℕ
  normTree : BTree ℕ
  invTree : BTree (ℕ × Bool)
  genuineAdj : BTree (List ℕ)
  rankTree : BTree ℕ
  orderTree : BTree ℕ
  posTree : BTree ℕ
  sortedTree : BTree ℕ
  hDag : ∀ rk < 1093, ∃ (k : ℕ) (atoms : List DagAtom) (M M' : SMat9),
    k < 1093 ∧ rankTree.get k = some rk ∧ allMats.get (4 * k) = some M ∧
    evalDagAtoms X_SM Xi_SM J_SM allMats rankTree rk SMat9.eye atoms = some M' ∧ M'.eqv M = true
  hRankBij : ∀ i < 1093, ∃ pos < 1093, rankTree.get i = some pos ∧ orderTree.get pos = some i
  hFacets : ∀ k < 1093,
    checkFacetRep J_SM S_SM JS_SM p_SV fp_SV xi_SV allMats ptTree rTree rfTree negPpairTree normTree invTree k = true
  hPtsInc : ∀ pos < 4371, ∃ i j pi pj,
    sortedTree.get pos = some i ∧ sortedTree.get (pos + 1) = some j ∧
    ptTree.get i = some pi ∧ ptTree.get j = some pj ∧ pi.lexLt pj = true
  hPtsBij : ∀ i < 4372, ∃ pos < 4372, posTree.get i = some pos ∧ sortedTree.get pos = some i
  hX_at_2 : (match allMats.get 2 with | some M => M.eqv X_SM | none => false) = true

namespace VerifiedTables

variable (T : VerifiedTables)

lemma hpp_eq : B_Z p_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 = -2 := by
  have h := A1_1_1_3_5_B2_30_obstructions.2.2.2.2.2.2.2.2.2.2.1
  rw [B_UA7_L_eq] at h; exact h

lemma hpp_neg : B_Z p_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 < 0 := by rw [hpp_eq]; omega

lemma hppR_eq : B_R (castR p_A1_1_1_3_5_B2_30) (castR p_A1_1_1_3_5_B2_30) = -2 := by
  rw [B_R_cast, hpp_eq]; norm_num

lemma hppR_neg : B_R (castR p_A1_1_1_3_5_B2_30) (castR p_A1_1_1_3_5_B2_30) < 0 := by rw [hppR_eq]; norm_num

lemma hJ_sq_mat : J_mat_A1_1_1_3_5_B2_30 * J_mat_A1_1_1_3_5_B2_30 = 1 := by decide +kernel

lemma hJ_fix_p_mat : J_mat_A1_1_1_3_5_B2_30.mulVec p_A1_1_1_3_5_B2_30 = p_A1_1_1_3_5_B2_30 := by decide +kernel

lemma hJ_sq : T.J_g * T.J_g = 1 := by
  apply Subtype.ext; ext x i
  change T.J_g.val (T.J_g.val x) i = x i
  rw [T.hJ_app, T.hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul, hJ_sq_mat,
    Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]

lemma hSJ : S_g_A1_1_1_3_5_B2_30 * T.J_g * S_g_A1_1_1_3_5_B2_30 = T.J_g := by
  apply Subtype.ext; ext x i
  change S_g_A1_1_1_3_5_B2_30.val (T.J_g.val (S_g_A1_1_1_3_5_B2_30.val x)) i = T.J_g.val x i
  simp only [S_g_A1_1_1_3_5_B2_30_apply, T.hJ_app, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    ← Matrix.mul_assoc, S_A1_1_1_3_5_B2_30_sym_verified.2.2.2.1]

lemma hSX : S_g_A1_1_1_3_5_B2_30 * T.X_g * S_g_A1_1_1_3_5_B2_30 = T.X_g⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext; ext x i
  change S_g_A1_1_1_3_5_B2_30.val (T.X_g.val (S_g_A1_1_1_3_5_B2_30.val (T.X_g.val x))) i = x i
  simp only [S_g_A1_1_1_3_5_B2_30_apply, T.hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    ← Matrix.mul_assoc, S_A1_1_1_3_5_B2_30_sym_verified.2.2.2.2,
    Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]

lemma hJS_comm : T.J_g * S_g_A1_1_1_3_5_B2_30 = S_g_A1_1_1_3_5_B2_30 * T.J_g := by
  calc T.J_g * S_g_A1_1_1_3_5_B2_30 = (S_g_A1_1_1_3_5_B2_30 * T.J_g * S_g_A1_1_1_3_5_B2_30) * S_g_A1_1_1_3_5_B2_30 := by rw [T.hSJ]
    _ = S_g_A1_1_1_3_5_B2_30 * T.J_g * (S_g_A1_1_1_3_5_B2_30 * S_g_A1_1_1_3_5_B2_30) := by rw [mul_assoc]
    _ = S_g_A1_1_1_3_5_B2_30 * T.J_g := by rw [S_g_A1_1_1_3_5_B2_30_sq, mul_one]

lemma hXi_app (x : Fin 9 → ℚ) :
    (T.X_g⁻¹).val x = (T.Xi_SM.toMatrix.map (Int.castRingHom ℚ)).mulVec x := by
  have h1 : T.X_g.val ((T.Xi_SM.toMatrix.map (Int.castRingHom ℚ)).mulVec x) = x := by
    rw [T.hX_app, Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hcomm : X_mat_A1_1_1_3_5_B2_30 * T.Xi_SM.toMatrix = 1 := mul_eq_one_comm.mp T.hXi_SM
    rw [hcomm, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have h2 : (T.X_g⁻¹ * T.X_g).val ((T.Xi_SM.toMatrix.map (Int.castRingHom ℚ)).mulVec x) =
      (T.X_g⁻¹).val x := by
    change (T.X_g⁻¹).val (T.X_g.val _) = _; rw [h1]
  rw [inv_mul_cancel] at h2
  exact h2.symm

lemma hd2_sq {m : ℕ} (hm : m < 4) :
    d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m = 1 := by
  interval_cases m
  · simp [d2GroupElem]
  · exact T.hJ_sq
  · exact S_g_A1_1_1_3_5_B2_30_sq
  · dsimp only [d2GroupElem]
    calc T.J_g * S_g_A1_1_1_3_5_B2_30 * (T.J_g * S_g_A1_1_1_3_5_B2_30)
        = T.J_g * (S_g_A1_1_1_3_5_B2_30 * T.J_g * S_g_A1_1_1_3_5_B2_30) := by simp only [mul_assoc]
      _ = T.J_g * T.J_g := by rw [T.hSJ]
      _ = 1 := T.hJ_sq

lemma hd2_mul {m₁ m₂ : ℕ} (h1 : m₁ < 4) (h2 : m₂ < 4) :
    d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m₁ * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m₂ =
      d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (xor2Bit m₁ m₂) := by
  interval_cases m₁ <;> interval_cases m₂ <;> simp only [d2GroupElem, xor2Bit, one_mul, mul_one]
  · exact T.hJ_sq
  · rw [← mul_assoc, T.hJ_sq, one_mul]
  · exact T.hJS_comm.symm
  · exact S_g_A1_1_1_3_5_B2_30_sq
  · calc S_g_A1_1_1_3_5_B2_30 * (T.J_g * S_g_A1_1_1_3_5_B2_30) = S_g_A1_1_1_3_5_B2_30 * T.J_g * S_g_A1_1_1_3_5_B2_30 := by rw [mul_assoc]
      _ = T.J_g := T.hSJ
  · calc T.J_g * S_g_A1_1_1_3_5_B2_30 * T.J_g = T.J_g * (T.J_g * S_g_A1_1_1_3_5_B2_30) := by rw [mul_assoc, ← T.hJS_comm]
      _ = (T.J_g * T.J_g) * S_g_A1_1_1_3_5_B2_30 := by rw [← mul_assoc]
      _ = S_g_A1_1_1_3_5_B2_30 := by rw [T.hJ_sq, one_mul]
  · rw [mul_assoc, S_g_A1_1_1_3_5_B2_30_sq, mul_one]
  · exact T.hd2_sq (by decide : 3 < 4)

lemma hd2_app {m : ℕ} (hm : m < 4) (x : Fin 9 → ℚ) :
    (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m).val x =
      ((d2Mat T.J_SM T.S_SM T.JS_SM m).toMatrix.map (Int.castRingHom ℚ)).mulVec x := by
  interval_cases m
  · simp [d2GroupElem, d2Mat, SMat9.eye_toMatrix, Matrix.map_one]
  · simp [d2GroupElem, d2Mat, T.hJ_SM, T.hJ_app]
  · simp [d2GroupElem, d2Mat, T.hS_SM, S_g_A1_1_1_3_5_B2_30_apply]
  · change T.J_g.val (S_g_A1_1_1_3_5_B2_30.val x) = _
    simp only [d2Mat, T.hJS_SM, T.hJ_app, S_g_A1_1_1_3_5_B2_30_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul]

lemma hd2_J {m : ℕ} (hm : m < 4) :
    d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * T.J_g * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m = T.J_g := by
  interval_cases m
  · simp [d2GroupElem]
  · dsimp only [d2GroupElem]; rw [T.hJ_sq, one_mul]
  · exact T.hSJ
  · dsimp only [d2GroupElem]
    calc T.J_g * S_g_A1_1_1_3_5_B2_30 * T.J_g * (T.J_g * S_g_A1_1_1_3_5_B2_30)
        = T.J_g * S_g_A1_1_1_3_5_B2_30 * ((T.J_g * T.J_g) * S_g_A1_1_1_3_5_B2_30) := by simp only [mul_assoc]
      _ = T.J_g * (S_g_A1_1_1_3_5_B2_30 * S_g_A1_1_1_3_5_B2_30) := by rw [T.hJ_sq, one_mul, mul_assoc]
      _ = T.J_g := by rw [S_g_A1_1_1_3_5_B2_30_sq, mul_one]

lemma hd2_fix_p {m : ℕ} (hm : m < 4) :
    (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m).val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := by
  have hJp : T.J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := by
    rw [T.hJ_app]
    ext i
    have hi := congrFun hJ_fix_p_mat i
    simp only [castVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hi ⊢
    exact_mod_cast hi
  interval_cases m
  · rfl
  · exact hJp
  · exact S_g_A1_1_1_3_5_B2_30_fix_p
  · change T.J_g.val (S_g_A1_1_1_3_5_B2_30.val (castVec ℚ p_A1_1_1_3_5_B2_30)) = castVec ℚ p_A1_1_1_3_5_B2_30
    rw [S_g_A1_1_1_3_5_B2_30_fix_p, hJp]

lemma hd2_gamma {m : ℕ} (hm : m < 4) {g : IntOrthGroup G_UA7}
    (hg : g ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7))) :
    d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * g * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m ∈
      Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) := by
  have hd2 : d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m = 1 := T.hd2_sq hm
  refine Subgroup.closure_induction
    (p := fun x _ => d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * x * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m ∈
      Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7))) ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [T.hd2_J hm]; exact Subgroup.subset_closure (by simp)
    · interval_cases m
      · simpa [d2GroupElem] using Subgroup.subset_closure (show T.X_g ∈ ({T.J_g, T.X_g} : Set _) by simp)
      · dsimp only [d2GroupElem]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
      · dsimp only [d2GroupElem]; rw [T.hSX]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · dsimp only [d2GroupElem]
        have h1 : T.J_g * S_g_A1_1_1_3_5_B2_30 * T.X_g * (T.J_g * S_g_A1_1_1_3_5_B2_30) =
            T.J_g * (S_g_A1_1_1_3_5_B2_30 * T.X_g * S_g_A1_1_1_3_5_B2_30) * T.J_g := by
          calc T.J_g * S_g_A1_1_1_3_5_B2_30 * T.X_g * (T.J_g * S_g_A1_1_1_3_5_B2_30)
              = T.J_g * S_g_A1_1_1_3_5_B2_30 * T.X_g * (S_g_A1_1_1_3_5_B2_30 * T.J_g) := by
                  conv_lhs => rhs; rw [T.hJS_comm]
            _ = T.J_g * (S_g_A1_1_1_3_5_B2_30 * T.X_g * S_g_A1_1_1_3_5_B2_30) * T.J_g := by simp only [mul_assoc]
        rw [h1, T.hSX]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))) (Subgroup.subset_closure (by simp))
  · dsimp only; rw [mul_one, hd2]; exact Subgroup.one_mem _
  · intro x y _ _ hx hy
    dsimp only
    set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m
    have hmul : (d * x * d) * (d * y * d) = d * (x * y) * d := by
      calc (d * x * d) * (d * y * d) = d * x * ((d * d) * y) * d := by simp only [mul_assoc]
        _ = d * (x * y) * d := by rw [hd2, one_mul]; simp only [mul_assoc]
    rw [← hmul]; exact Subgroup.mul_mem _ hx hy
  · intro x _ hx
    dsimp only
    set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m
    have hinv : d * x⁻¹ * d = (d * x * d)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc (d * x⁻¹ * d) * (d * x * d) = d * x⁻¹ * ((d * d) * x) * d := by simp only [mul_assoc]
        _ = d * (x⁻¹ * x) * d := by rw [hd2, one_mul]; simp only [mul_assoc]
        _ = 1 := by rw [inv_mul_cancel, mul_one, hd2]
    rw [hinv]; exact Subgroup.inv_mem _ hx

private lemma intOrth_eq_of_mat {g h : IntOrthGroup G_UA7} {M : Matrix (Fin 9) (Fin 9) ℤ}
    (hg : ∀ x : Fin 9 → ℚ, g.val x = (M.map (Int.castRingHom ℚ)).mulVec x)
    (hh : ∀ x : Fin 9 → ℚ, h.val x = (M.map (Int.castRingHom ℚ)).mulVec x) : g = h := by
  apply Subtype.ext; ext x i; rw [hg, hh]

private lemma intOrth_mul_app {g h : IntOrthGroup G_UA7} {A B : Matrix (Fin 9) (Fin 9) ℤ}
    (hg : ∀ x : Fin 9 → ℚ, g.val x = (A.map (Int.castRingHom ℚ)).mulVec x)
    (hh : ∀ x : Fin 9 → ℚ, h.val x = (B.map (Int.castRingHom ℚ)).mulVec x) :
    ∀ x : Fin 9 → ℚ, (g * h).val x = ((A * B).map (Int.castRingHom ℚ)).mulVec x := fun x => by
  change g.val (h.val x) = _
  rw [hg, hh, Matrix.mulVec_mulVec, ← Matrix.map_mul]

/-- Unpack every `checkFacetRep` clause for any active facet `i < 4372`. -/
lemma facet_spec {i : ℕ} (hi : i < 4372) :
    ∃ (M g0 : SMat9) (pt r rf : SVec9) (npp nm invI : ℕ) (invK : Bool) (inv0 : ℕ) (invK0 : Bool),
      T.allMats.get (4 * (i / 4)) = some g0 ∧
      T.invTree.get (4 * (i / 4)) = some (inv0, invK0) ∧
      T.allMats.get i = some M ∧
      T.ptTree.get i = some pt ∧
      T.rTree.get i = some r ∧
      T.rfTree.get i = some rf ∧
      T.negPpairTree.get i = some npp ∧
      T.normTree.get i = some nm ∧
      T.invTree.get i = some (invI, invK) ∧
      M.ltBound B16 = true ∧ pt.ltBound B16 = true ∧ r.ltBound B16 = true ∧ rf.ltBound B16 = true ∧
      2 < npp ∧ npp < B16 ∧ nm < B16 ∧
      M.toMatrix = (d2Mat T.J_SM T.S_SM T.JS_SM (i % 4)).toMatrix * g0.toMatrix *
        (d2Mat T.J_SM T.S_SM T.JS_SM (i % 4)).toMatrix ∧
      pt.toFin9 = M.toMatrix.mulVec p_A1_1_1_3_5_B2_30 ∧
      r.toFin9 = pt.toFin9 - p_A1_1_1_3_5_B2_30 ∧
      rf.toFin9 = Q_UA7.mulVec r.toFin9 ∧
      B_Z p_A1_1_1_3_5_B2_30 pt.toFin9 = -(npp : ℤ) ∧
      nm = 2 * (npp - 2) ∧
      dotProduct rf.toFin9 xi_A1_1_1_3_5_B2_30 < 0 ∧
      invI < 4372 ∧
      (if i % 4 = 0 then
         ∃ M', T.allMats.get invI = some M' ∧ M.toMatrix * M'.toMatrix = (if invK then J_mat_A1_1_1_3_5_B2_30 else 1)
       else invI = d2ActIdx (i % 4) inv0 ∧ invK = invK0) := by
  set k := i / 4
  set m := i % 4
  have hk : k < 1093 := by omega
  have hm : m < 4 := Nat.mod_lt i (by decide)
  have hi_eq : 4 * k + m = i := by omega
  have hrep := T.hFacets k hk
  unfold checkFacetRep at hrep
  cases hg0 : T.allMats.get (Nat.mul 4 k) with
  | none => rw [hg0] at hrep; exact Bool.noConfusion hrep
  | some g0 =>
    cases hinv0 : T.invTree.get (Nat.mul 4 k) with
    | none => rw [hg0, hinv0] at hrep; exact Bool.noConfusion hrep
    | some p0 =>
      rcases p0 with ⟨inv0, invK0⟩
      rw [hg0, hinv0] at hrep
      simp only [Bool.and_eq_true] at hrep
      have hg0' : T.allMats.get (4 * k) = some g0 := hg0
      have hinv0' : T.invTree.get (4 * k) = some (inv0, invK0) := hinv0
      have hOne : (let idx := Nat.add (Nat.mul 4 k) m
          let d := d2Mat T.J_SM T.S_SM T.JS_SM m
          match T.allMats.get idx, T.ptTree.get idx, T.rTree.get idx, T.rfTree.get idx,
                T.negPpairTree.get idx, T.normTree.get idx, T.invTree.get idx with
          | some M, some pt, some r, some rf, some npp, some nm, some (invI, invK) =>
            let pr := T.fp_SV.dotPair pt
            let invOk :=
              match m with
              | 0 =>
                Nat.blt invI 4372 &&
                (match T.allMats.get invI with
                 | some M' => checkMatMulEq64 M M' (if invK then T.J_SM else SMat9.eye)
                 | none => false)
              | _ => Nat.beq invI (d2ActIdx m inv0) && (invK == invK0)
            let conjOk :=
              match m with
              | 0 => true
              | _ => checkMatMulEq64 d (g0.mul d) M
            M.ltBound B16 && pt.ltBound B16 && r.ltBound B16 && rf.ltBound B16 &&
            Nat.blt 2 npp && Nat.blt npp B16 && Nat.blt nm B16 &&
            conjOk &&
            pt.eqv (M.mulVec T.p_SV) &&
            r.eqv (pt.sub T.p_SV) &&
            rf.eqv (SMat9.Q_UA7_M.mulVec r) &&
            Nat.beq (Nat.add pr.1 npp) pr.2 &&
            Nat.beq nm (Nat.mul 2 (Nat.sub npp 2)) &&
            rf.dotLtZero T.xi_SV &&
            invOk
          | _, _, _, _, _, _, _ => false) = true := by
        interval_cases m
        · exact hrep.1.1.1
        · exact hrep.1.1.2
        · exact hrep.1.2
        · exact hrep.2
      have hidx : Nat.add (Nat.mul 4 k) m = i := hi_eq
      rw [hidx] at hOne
      cases hM : T.allMats.get i with | none => simp [hM] at hOne | some M =>
      cases hpt : T.ptTree.get i with | none => simp [hM, hpt] at hOne | some pt =>
      cases hr : T.rTree.get i with | none => simp [hM, hpt, hr] at hOne | some r =>
      cases hrf : T.rfTree.get i with | none => simp [hM, hpt, hr, hrf] at hOne | some rf =>
      cases hnpp : T.negPpairTree.get i with | none => simp [hM, hpt, hr, hrf, hnpp] at hOne | some npp =>
      cases hnm : T.normTree.get i with | none => simp [hM, hpt, hr, hrf, hnpp, hnm] at hOne | some nm =>
      cases hinv : T.invTree.get i with
      | none => simp [hM, hpt, hr, hrf, hnpp, hnm, hinv] at hOne
      | some pinv =>
        rcases pinv with ⟨invI, invK⟩
        simp only [hM, hpt, hr, hrf, hnpp, hnm, hinv, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
          nat_add_eq, nat_mul_eq, nat_sub_eq] at hOne
        rcases hOne with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hMlt, hptlt⟩, hrlt⟩, hrflt⟩, hnpp2⟩, hnpplt⟩, hnmlt⟩,
          hconj⟩, hpteq⟩, hreq⟩, hrfeq⟩, hpr⟩, hnm_eq⟩, hxi⟩, hinvOk⟩
        have hinv0_lt : inv0 < 4372 := by
          have h0 := hrep.1.1.1
          simp only [nat_add_eq, nat_mul_eq, add_zero] at h0
          rw [hg0'] at h0
          cases hpt0 : T.ptTree.get (4 * k) with | none => simp [hpt0] at h0 | some pt0 =>
          cases hr0 : T.rTree.get (4 * k) with | none => simp [hpt0, hr0] at h0 | some r0 =>
          cases hrf0 : T.rfTree.get (4 * k) with | none => simp [hpt0, hr0, hrf0] at h0 | some rf0 =>
          cases hnpp0 : T.negPpairTree.get (4 * k) with | none => simp [hpt0, hr0, hrf0, hnpp0] at h0 | some npp0 =>
          cases hnm0 : T.normTree.get (4 * k) with | none => simp [hpt0, hr0, hrf0, hnpp0, hnm0] at h0 | some nm0 =>
          simp only [hpt0, hr0, hrf0, hnpp0, hnm0, hinv0', Bool.and_eq_true, Nat.blt_eq] at h0
          exact h0.2.1
        refine ⟨M, g0, pt, r, rf, npp, nm, invI, invK, inv0, invK0,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          hMlt, hptlt, hrlt, hrflt, hnpp2, hnpplt, hnmlt, ?_, ?_, ?_, ?_, ?_, hnm_eq, ?_, ?_, ?_⟩
        · interval_cases m
          · have hMeq : M = g0 := by
              have h4ki : 4 * k = i := by omega
              have h1 : T.allMats.get (4 * k) = some M := h4ki ▸ hM
              rw [hg0'] at h1; exact Option.some.inj h1.symm
            subst hMeq
            simp [d2Mat, SMat9.eye_toMatrix]
          · have hcm := checkMatMulEq64_sound hconj
            rw [SMat9.mul_toMatrix, ← Matrix.mul_assoc] at hcm; exact hcm.symm
          · have hcm := checkMatMulEq64_sound hconj
            rw [SMat9.mul_toMatrix, ← Matrix.mul_assoc] at hcm; exact hcm.symm
          · have hcm := checkMatMulEq64_sound hconj
            rw [SMat9.mul_toMatrix, ← Matrix.mul_assoc] at hcm; exact hcm.symm
        · have := SVec9.eq_of_eqv hpteq
          rwa [SMat9.mulVec_toFin9, T.hp_SV] at this
        · have := SVec9.eq_of_eqv hreq
          rwa [SVec9.sub_toFin9, T.hp_SV] at this
        · have := SVec9.eq_of_eqv hrfeq
          rwa [SMat9.mulVec_toFin9, SMat9.Q_UA7_M_toMatrix] at this
        · have hdp := SVec9.dotPair_eq T.fp_SV pt
          rw [T.hfp_SV] at hdp
          have hB : B_Z p_A1_1_1_3_5_B2_30 pt.toFin9 = dotProduct (Q_UA7.mulVec p_A1_1_1_3_5_B2_30) pt.toFin9 := by
            rw [B_Z_symm, B_Z, dotProduct_comm]
          rw [hB, ← hdp]
          have hZ : ((T.fp_SV.dotPair pt).1 : ℤ) + (npp : ℤ) = ((T.fp_SV.dotPair pt).2 : ℤ) := by
            exact_mod_cast hpr
          linarith
        · have := SVec9.dot_lt_zero_of_check hxi
          rwa [T.hxi_SV] at this
        · interval_cases m
          · simp only [Bool.and_eq_true, Nat.blt_eq] at hinvOk; exact hinvOk.1
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hinvOk; rw [hinvOk.1]; exact d2ActIdx_lt (by decide) hinv0_lt
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hinvOk; rw [hinvOk.1]; exact d2ActIdx_lt (by decide) hinv0_lt
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hinvOk; rw [hinvOk.1]; exact d2ActIdx_lt (by decide) hinv0_lt
        · interval_cases m
          · simp only [↓reduceIte]
            simp only [Bool.and_eq_true, Nat.blt_eq] at hinvOk
            cases hM' : T.allMats.get invI with
            | none => simp [hM'] at hinvOk
            | some M' =>
              rw [hM'] at hinvOk
              refine ⟨M', rfl, ?_⟩
              have hcm := checkMatMulEq64_sound hinvOk.2
              cases invK
              · simpa [SMat9.eye_toMatrix] using hcm
              · simpa [T.hJ_SM] using hcm
          · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hinvOk
            exact hinvOk
          · simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hinvOk
            exact hinvOk
          · simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hinvOk
            exact hinvOk

/-- Soundness of `evalDagAtoms`: if all strictly-smaller-rank reps lie in `Γ`, the evaluated
matrix represents an element of `Γ`. -/
private lemma evalDagAtoms_sound {curRank : ℕ}
    (hprev : ∀ k < 1093, ∀ r' < curRank, T.rankTree.get k = some r' →
      ∀ M : SMat9, T.allMats.get (4 * k) = some M →
        ∃ g : IntOrthGroup G_UA7, g ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) ∧
          ∀ x : Fin 9 → ℚ, g.val x = (M.toMatrix.map (Int.castRingHom ℚ)).mulVec x) :
    ∀ (atoms : List DagAtom) (acc : SMat9) (gAcc : IntOrthGroup G_UA7),
      gAcc ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) →
      (∀ x : Fin 9 → ℚ, gAcc.val x = (acc.toMatrix.map (Int.castRingHom ℚ)).mulVec x) →
      ∀ M' : SMat9, evalDagAtoms T.X_SM T.Xi_SM T.J_SM T.allMats T.rankTree curRank acc atoms = some M' →
        ∃ g : IntOrthGroup G_UA7, g ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) ∧
          ∀ x : Fin 9 → ℚ, g.val x = (M'.toMatrix.map (Int.castRingHom ℚ)).mulVec x
  | [], acc, gAcc, hgAcc, happ, M', h => by
    simp only [evalDagAtoms, Option.some.injEq] at h; subst h; exact ⟨gAcc, hgAcc, happ⟩
  | .eye :: rest, acc, gAcc, hgAcc, happ, M', h =>
    evalDagAtoms_sound hprev rest acc gAcc hgAcc happ M' h
  | .J :: rest, acc, gAcc, hgAcc, happ, M', h => by
    refine evalDagAtoms_sound hprev rest (acc.mul T.J_SM) (gAcc * T.J_g)
      (Subgroup.mul_mem _ hgAcc (Subgroup.subset_closure (by simp))) ?_ M' h
    intro x; rw [SMat9.mul_toMatrix, T.hJ_SM]; exact intOrth_mul_app happ T.hJ_app x
  | .X :: rest, acc, gAcc, hgAcc, happ, M', h => by
    refine evalDagAtoms_sound hprev rest (acc.mul T.X_SM) (gAcc * T.X_g)
      (Subgroup.mul_mem _ hgAcc (Subgroup.subset_closure (by simp))) ?_ M' h
    intro x; rw [SMat9.mul_toMatrix, T.hX_SM]; exact intOrth_mul_app happ T.hX_app x
  | .Xi :: rest, acc, gAcc, hgAcc, happ, M', h => by
    refine evalDagAtoms_sound hprev rest (acc.mul T.Xi_SM) (gAcc * T.X_g⁻¹)
      (Subgroup.mul_mem _ hgAcc (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))) ?_ M' h
    intro x; rw [SMat9.mul_toMatrix]; exact intOrth_mul_app happ T.hXi_app x
  | .fac idx :: rest, acc, gAcc, hgAcc, happ, M', h => by
    simp only [evalDagAtoms] at h
    cases hlt : Nat.blt idx 4372 with
    | false => simp [hlt] at h
    | true =>
      have hidx : idx < 4372 := Nat.blt_eq.mp hlt
      simp only [hlt] at h
      cases hr' : T.rankTree.get (Nat.div idx 4) with
      | none => simp [hr'] at h
      | some r' =>
        cases hM : T.allMats.get idx with
        | none => simp [hr', hM] at h
        | some M =>
          simp only [hr', hM] at h
          cases hrl : Nat.blt r' curRank with
          | false => simp [hrl] at h
          | true =>
            simp only [hrl] at h
            obtain ⟨M1, g0, _, _, _, _, _, _, _, _, _, hg0, _, hM1, _, _, _, _, _, _,
              _, _, _, _, _, _, _, hconj, _, _, _, _, _, _, _, _⟩ := T.facet_spec hidx
            have hMeq : M1 = M := Option.some.inj (hM1.symm.trans hM)
            subst hMeq
            obtain ⟨gRep, hgRep_mem, hgRep_app⟩ :=
              hprev (idx / 4) (by omega) r' (Nat.blt_eq.mp hrl) hr' g0 hg0
            set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (idx % 4)
            have hm4 : idx % 4 < 4 := Nat.mod_lt idx (by decide)
            have hgIdx_mem := T.hd2_gamma hm4 hgRep_mem
            have hgIdx_app : ∀ x : Fin 9 → ℚ, (d * gRep * d).val x =
                (M1.toMatrix.map (Int.castRingHom ℚ)).mulVec x := fun x => by
              rw [hconj]
              exact intOrth_mul_app (intOrth_mul_app (T.hd2_app hm4) hgRep_app) (T.hd2_app hm4) x
            refine evalDagAtoms_sound hprev rest (acc.mul M1) (gAcc * (d * gRep * d))
              (Subgroup.mul_mem _ hgAcc hgIdx_mem) ?_ M' h
            intro x; rw [SMat9.mul_toMatrix]; exact intOrth_mul_app happ hgIdx_app x

/-- Every rep `k < 1093` realizes an element of `Γ = ⟨J_g, X_g⟩` matching `allMats[4*k]`. -/
lemma exists_rep_elem :
    ∀ rk < 1093, ∀ k < 1093, T.rankTree.get k = some rk →
      ∀ M : SMat9, T.allMats.get (4 * k) = some M →
        ∃ g : IntOrthGroup G_UA7, g ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) ∧
          ∀ x : Fin 9 → ℚ, g.val x = (M.toMatrix.map (Int.castRingHom ℚ)).mulVec x := by
  intro rk
  induction rk using Nat.strong_induction_on with
  | h rk ih =>
    intro hrk k hk hgetk M hM
    obtain ⟨k', atoms, M0, M', hk', hgetk', hM0, heval, heqv⟩ := T.hDag rk hrk
    obtain ⟨pos1, _, hr1, ho1⟩ := T.hRankBij k hk
    obtain ⟨pos2, _, hr2, ho2⟩ := T.hRankBij k' hk'
    have hp1 : pos1 = rk := Option.some.inj (hr1.symm.trans hgetk)
    have hp2 : pos2 = rk := Option.some.inj (hr2.symm.trans hgetk')
    subst hp1
    have hk_eq : k' = k := Option.some.inj ((hp2 ▸ ho2).symm.trans ho1)
    subst hk_eq
    have hM_eq : M0 = M := Option.some.inj (hM0.symm.trans hM)
    subst hM_eq
    have heye : ∀ x : Fin 9 → ℚ, (1 : IntOrthGroup G_UA7).val x =
        (SMat9.eye.toMatrix.map (Int.castRingHom ℚ)).mulVec x := fun x => by
      simp [SMat9.eye_toMatrix, Matrix.map_one]
    obtain ⟨g, hg_mem, hg_app⟩ :=
      T.evalDagAtoms_sound (fun j hj r' hr' => ih r' hr' (hr'.trans hrk) j hj)
        atoms SMat9.eye 1 (Subgroup.one_mem _) heye M' heval
    refine ⟨g, hg_mem, fun x => ?_⟩
    rw [hg_app x, SMat9.eq_of_eqv heqv]

/-- Every active facet `i < 4372` realizes an element of `Γ = ⟨J_g, X_g⟩` matching `allMats[i]`. -/
lemma exists_facet_elem {i : ℕ} (hi : i < 4372) :
    ∃ g : IntOrthGroup G_UA7, g ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) ∧
      ∀ M : SMat9, T.allMats.get i = some M →
        ∀ x : Fin 9 → ℚ, g.val x = (M.toMatrix.map (Int.castRingHom ℚ)).mulVec x := by
  obtain ⟨M, g0, _, _, _, _, _, _, _, _, _, hg0, _, hM, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hconj, _, _, _, _, _, _, _, _⟩ := T.facet_spec hi
  obtain ⟨rk, hrk, hgetk, _⟩ := T.hRankBij (i / 4) (by omega)
  obtain ⟨gRep, hgRep_mem, hgRep_app⟩ := T.exists_rep_elem rk hrk (i / 4) (by omega) hgetk g0 hg0
  have hm4 : i % 4 < 4 := Nat.mod_lt i (by decide)
  set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4)
  refine ⟨d * gRep * d, T.hd2_gamma hm4 hgRep_mem, fun M' hM' x => ?_⟩
  have hMeq : M' = M := Option.some.inj (hM'.symm.trans hM)
  subst hMeq
  rw [hconj]
  exact intOrth_mul_app (intOrth_mul_app (T.hd2_app hm4) hgRep_app) (T.hd2_app hm4) x

/-- Canonical active facet group element `g_i ∈ Γ ⊆ IntOrthGroup G_UA7` for `i < 4372`. -/
def facetElem (i : ℕ) (hi : i < 4372) : IntOrthGroup G_UA7 :=
  Classical.choose (T.exists_facet_elem hi)

lemma facetElem_mem_Gamma {i : ℕ} (hi : i < 4372) :
    T.facetElem i hi ∈ Subgroup.closure ({T.J_g, T.X_g} : Set (IntOrthGroup G_UA7)) :=
  (Classical.choose_spec (T.exists_facet_elem hi)).1

lemma facetElem_app {i : ℕ} (hi : i < 4372) {M : SMat9} (hM : T.allMats.get i = some M) (x : Fin 9 → ℚ) :
    (T.facetElem i hi).val x = (M.toMatrix.map (Int.castRingHom ℚ)).mulVec x :=
  (Classical.choose_spec (T.exists_facet_elem hi)).2 M hM x

lemma facetElem_applyReal {i : ℕ} (hi : i < 4372) {M : SMat9} (hM : T.allMats.get i = some M) (x : Fin 9 → ℝ) :
    applyReal (T.facetElem i hi) x = (M.toMatrix.map (Int.castRingHom ℝ)).mulVec x := by
  ext r
  simp only [applyReal, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrFun (T.facetElem_app hi hM (Pi.single j (1 : ℚ))) r
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
  rw [hj]; norm_cast

lemma facetElem_d2 {i m : ℕ} (hi : i < 4372) (hm : m < 4) :
    T.facetElem (d2ActIdx m i) (d2ActIdx_lt hm hi) =
      d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * T.facetElem i hi * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m := by
  have hdiv : d2ActIdx m i / 4 = i / 4 := by
    simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hx := xor2Bit_lt hm (Nat.mod_lt i (by decide))
    omega
  have hmod : d2ActIdx m i % 4 = xor2Bit m (i % 4) := by
    simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hx := xor2Bit_lt hm (Nat.mod_lt i (by decide))
    omega
  obtain ⟨M1, g01, _, _, _, _, _, _, _, _, _, hg01, _, hM1, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hconj1, _, _, _, _, _, _, _, _⟩ := T.facet_spec hi
  obtain ⟨M2, g02, _, _, _, _, _, _, _, _, _, hg02, _, hM2, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hconj2, _, _, _, _, _, _, _, _⟩ := T.facet_spec (d2ActIdx_lt hm hi)
  rw [hdiv] at hg02
  have hg0eq : g02 = g01 := Option.some.inj (hg02.symm.trans hg01)
  rw [hg0eq] at hconj2
  obtain ⟨g0_el, _, hg0_app⟩ := T.exists_facet_elem (show 4 * (i / 4) < 4372 by omega)
  have h1eq : T.facetElem i hi =
      d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * g0_el * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) := by
    apply intOrth_eq_of_mat (T.facetElem_app hi hM1)
    intro x; rw [hconj1]
    exact intOrth_mul_app (intOrth_mul_app (T.hd2_app (Nat.mod_lt i (by decide))) (hg0_app g01 hg01))
      (T.hd2_app (Nat.mod_lt i (by decide))) x
  have h2eq : T.facetElem (d2ActIdx m i) (d2ActIdx_lt hm hi) =
      d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (xor2Bit m (i % 4)) * g0_el *
        d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (xor2Bit m (i % 4)) := by
    apply intOrth_eq_of_mat (T.facetElem_app (d2ActIdx_lt hm hi) hM2)
    intro x; rw [hconj2, hmod]
    have hx := xor2Bit_lt hm (Nat.mod_lt i (by decide))
    exact intOrth_mul_app (intOrth_mul_app (T.hd2_app hx) (hg0_app g01 hg01)) (T.hd2_app hx) x
  have hcomm : d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) =
      d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m := by
    rw [T.hd2_mul hm (Nat.mod_lt i (by decide)), T.hd2_mul (Nat.mod_lt i (by decide)) hm,
      xor2Bit_comm hm (Nat.mod_lt i (by decide))]
  rw [h2eq, h1eq, ← T.hd2_mul hm (Nat.mod_lt i (by decide))]
  calc d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * g0_el *
        (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4))
      = d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * g0_el *
        (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m) := by rw [hcomm]
    _ = _ := by simp only [mul_assoc]

lemma facetElem_pt {i : ℕ} (hi : i < 4372) {pt : SVec9} (hpt : T.ptTree.get i = some pt) :
    (T.facetElem i hi).val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ pt.toFin9 := by
  obtain ⟨M, _, pt', _, _, _, _, _, _, _, _, _, _, hM, hpt', _, _, _, _, _,
    _, _, _, _, _, _, _, _, hpt_eq, _, _, _, _, _, _, _⟩ := T.facet_spec hi
  have heq : pt' = pt := Option.some.inj (hpt'.symm.trans hpt)
  subst heq
  rw [T.facetElem_app hi hM]
  ext c
  have hc := congrFun hpt_eq c
  simp only [castVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hc ⊢
  exact_mod_cast hc.symm

lemma facetElem_bisector {i : ℕ} (hi : i < 4372) {r : SVec9} (hr : T.rTree.get i = some r) :
    bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30 = castR r.toFin9 := by
  obtain ⟨_, _, pt, r', _, _, _, _, _, _, _, _, _, _, hpt, hr', _, _, _, _,
    _, _, _, _, _, _, _, _, _, hr_eq, _, _, _, _, _, _⟩ := T.facet_spec hi
  have heq : r' = r := Option.some.inj (hr'.symm.trans hr)
  subst heq
  ext c
  have h1 := congrFun (T.facetElem_pt hi hpt) c
  simp only [bisectorNormal, h1, castVec, castR, hr_eq, Pi.sub_apply]
  push_cast; rfl

lemma facetElem_B_R_bisector {i : ℕ} (hi : i < 4372) {rf : SVec9} (hrf : T.rfTree.get i = some rf)
    (x : Fin 9 → ℝ) :
    B_R x (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30) = dotProduct x (castR rf.toFin9) := by
  obtain ⟨_, _, _, r, rf', _, _, _, _, _, _, _, _, _, _, hr, hrf', _, _, _,
    _, _, _, _, _, _, _, _, _, _, hrf_eq, _, _, _, _, _⟩ := T.facet_spec hi
  have heq : rf' = rf := Option.some.inj (hrf'.symm.trans hrf)
  subst heq
  rw [T.facetElem_bisector hi hr, B_R]
  have hQ : (Q_UA7.map (Int.castRingHom ℝ)).mulVec (castR r.toFin9) = castR rf'.toFin9 := by
    rw [hrf_eq]; ext c
    simp only [castR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    push_cast; rfl
  rw [hQ]

lemma facetElem_inj {i j : ℕ} (hi : i < 4372) (hj : j < 4372) (hne : i ≠ j) :
    T.facetElem i hi ≠ T.facetElem j hj := by
  have htrans : ∀ (d p1 : ℕ), p1 + d < 4372 → 0 < d →
      ∀ a b pa pb, T.sortedTree.get p1 = some a → T.sortedTree.get (p1 + d) = some b →
        T.ptTree.get a = some pa → T.ptTree.get b = some pb → LexVecLt pa.toFin9 pb.toFin9 := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro p1 hlt _ a b pa pb ha hb hpa hpb
      obtain ⟨i1, j1, pi1, pj1, hs1, hs2, hpt1, hpt2, hlex⟩ := T.hPtsInc p1 (by omega)
      have ha1 : i1 = a := Option.some.inj (hs1.symm.trans ha)
      subst ha1
      have hpa1 : pi1 = pa := Option.some.inj (hpt1.symm.trans hpa)
      subst hpa1
      cases d with
      | zero =>
        have hb1 : j1 = b := Option.some.inj (hs2.symm.trans hb)
        subst hb1
        have hpb1 : pj1 = pb := Option.some.inj (hpt2.symm.trans hpb)
        subst hpb1
        exact SVec9.lexLt_sound hlex
      | succ d' =>
        have hrec := ih (p1 + 1) (by omega) (by omega) j1 b pj1 pb hs2 (by simpa [add_assoc, add_comm] using hb) hpt2 hpb
        exact (SVec9.lexLt_sound hlex).trans hrec
  obtain ⟨pi, hpi_lt, hposi, hsorti⟩ := T.hPtsBij i hi
  obtain ⟨pj, hpj_lt, hposj, hsortj⟩ := T.hPtsBij j hj
  have hpne : pi ≠ pj := fun heq => hne (Option.some.inj (hsorti.symm.trans ((heq ▸ hsortj))))
  obtain ⟨_, _, pti, _, _, _, _, _, _, _, _, _, _, _, hpti, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hi
  obtain ⟨_, _, ptj, _, _, _, _, _, _, _, _, _, _, _, hptj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hj
  intro heq
  have hpt_eq : pti.toFin9 = ptj.toFin9 := by
    have h1 := T.facetElem_pt hi hpti
    have h2 := T.facetElem_pt hj hptj
    rw [heq] at h1
    ext c
    have hc := congrFun (h1.symm.trans h2) c
    simp only [castVec] at hc
    exact_mod_cast hc
  rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
  · have hlex := htrans (pj - pi) pi (by omega) (by omega) i j pti ptj hsorti
      (by simpa [Nat.add_sub_of_le hlt.le] using hsortj) hpti hptj
    rw [hpt_eq] at hlex; exact LexVecLt.irrefl _ hlex
  · have hlex := htrans (pi - pj) pj (by omega) (by omega) j i ptj pti hsortj
      (by simpa [Nat.add_sub_of_le hgt.le] using hsorti) hptj hpti
    rw [hpt_eq] at hlex; exact LexVecLt.irrefl _ hlex

lemma facetElem_inv {i : ℕ} (hi : i < 4372) {invI : ℕ} {invK : Bool}
    (hinv : T.invTree.get i = some (invI, invK)) :
    ∃ hinv_lt : invI < 4372,
      T.facetElem i hi * T.facetElem invI hinv_lt = (if invK then T.J_g else 1) := by
  obtain ⟨M, g0, _, _, _, _, _, invI', invK', inv0, invK0, hg0, hinv0, hM, _, _, _, _, _, hinv',
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinvI_lt, hinv_spec⟩ := T.facet_spec hi
  have hp : (invI', invK') = (invI, invK) := Option.some.inj (hinv'.symm.trans hinv)
  cases hp
  refine ⟨hinvI_lt, ?_⟩
  by_cases hm0 : i % 4 = 0
  · rw [if_pos hm0] at hinv_spec
    rcases hinv_spec with ⟨M', hM', hmul⟩
    apply intOrth_eq_of_mat (intOrth_mul_app (T.facetElem_app hi hM) (T.facetElem_app hinvI_lt hM'))
    intro x
    rw [hmul]
    cases invK
    · simp [Matrix.map_one]
    · exact T.hJ_app x
  · rw [if_neg hm0] at hinv_spec
    rcases hinv_spec with ⟨rfl, rfl⟩
    have hi0 : 4 * (i / 4) < 4372 := by omega
    obtain ⟨_, _, _, _, _, _, _, inv0', invK0', _, _, _, _, hM0, _, _, _, _, _, hinv0',
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv0_lt, hinv0_spec⟩ := T.facet_spec hi0
    have hp0 : inv0' = inv0 ∧ invK0' = invK := Prod.mk.inj (Option.some.inj (hinv0'.symm.trans hinv0))
    rcases hp0 with ⟨rfl, rfl⟩
    have hmod0 : (4 * (i / 4)) % 4 = 0 := by omega
    rw [if_pos hmod0] at hinv0_spec
    rcases hinv0_spec with ⟨M', hM', hmul⟩
    have h0_inv : T.facetElem (4 * (i / 4)) hi0 * T.facetElem inv0' hinv0_lt =
        (if invK0' then T.J_g else 1) := by
      apply intOrth_eq_of_mat (intOrth_mul_app (T.facetElem_app hi0 hM0) (T.facetElem_app hinv0_lt hM'))
      intro x; rw [hmul]
      cases invK0'
      · simp [Matrix.map_one]
      · exact T.hJ_app x
    have hm4 : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hd_i : d2ActIdx (i % 4) (4 * (i / 4)) = i := by
      rw [d2ActIdx_four_mul hm4]; omega
    have hfi : T.facetElem i hi =
        d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * T.facetElem (4 * (i / 4)) hi0 *
          d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) := by
      have := T.facetElem_d2 hi0 hm4
      convert this using 1
      · congr 1; exact hd_i.symm
    have hfinv : T.facetElem (d2ActIdx (i % 4) inv0') hinvI_lt =
        d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) * T.facetElem inv0' hinv0_lt *
          d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4) := T.facetElem_d2 hinv0_lt hm4
    rw [hfi, hfinv]
    set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4)
    calc (d * T.facetElem (4 * (i / 4)) hi0 * d) * (d * T.facetElem inv0' hinv0_lt * d)
        = d * (T.facetElem (4 * (i / 4)) hi0 * ((d * d) * T.facetElem inv0' hinv0_lt)) * d := by simp only [mul_assoc]
      _ = d * (T.facetElem (4 * (i / 4)) hi0 * T.facetElem inv0' hinv0_lt) * d := by rw [T.hd2_sq hm4, one_mul]
      _ = d * (if invK0' then T.J_g else 1) * d := by rw [h0_inv]
      _ = if invK0' then T.J_g else 1 := by
          cases invK0'
          · rw [if_neg Bool.false_ne_true, mul_one]; exact T.hd2_sq hm4
          · exact T.hd2_J hm4

/-- Canonical list of `1,093` `D_2`-orbit representative facets. -/
def rep_facets : List (IntOrthGroup G_UA7) :=
  (List.finRange 1093).map fun k => T.facetElem (4 * k.val) (by omega)

/-- Expanded `D_2`-symmetric retained facet list (`4,372` active facets). -/
def G_ret : List (IntOrthGroup G_UA7) :=
  T.rep_facets.flatMap fun h => (d2Elems T.J_g S_g_A1_1_1_3_5_B2_30).map fun d => d * h * d

lemma rep_facets_nonempty : T.rep_facets ≠ [] := by
  intro h; have := congrArg List.length h; simp [rep_facets] at this

lemma rep_facets_mem_iff {g : IntOrthGroup G_UA7} :
    g ∈ T.rep_facets ↔ ∃ (k : ℕ) (hk : k < 1093), g = T.facetElem (4 * k) (by omega) := by
  simp only [rep_facets, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k.val, k.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩

lemma G_ret_mem_iff {g : IntOrthGroup G_UA7} :
    g ∈ T.G_ret ↔ ∃ (i : ℕ) (hi : i < 4372), g = T.facetElem i hi := by
  simp only [G_ret, List.mem_flatMap, List.mem_map, T.rep_facets_mem_iff]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, d, hd, rfl⟩
    simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hex_m : ∃ m < 4, d = d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m := by
      rcases hd with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hex_m
    refine ⟨4 * k + m, by omega, ?_⟩
    have h1 := T.facetElem_d2 (show 4 * k < 4372 by omega) hm
    have hidx : d2ActIdx m (4 * k) = 4 * k + m := d2ActIdx_four_mul hm
    exact (by convert h1 using 1; congr 1; exact hidx.symm : T.facetElem (4 * k + m) _ = _).symm
  · rintro ⟨i, hi, rfl⟩
    have hk : i / 4 < 1093 := by omega
    have hm : i % 4 < 4 := Nat.mod_lt i (by decide)
    refine ⟨T.facetElem (4 * (i / 4)) (by omega), ⟨i / 4, hk, rfl⟩,
      d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 (i % 4), d2GroupElem_mem hm, ?_⟩
    have h1 := T.facetElem_d2 (show 4 * (i / 4) < 4372 by omega) hm
    have hidx : d2ActIdx (i % 4) (4 * (i / 4)) = i := by rw [d2ActIdx_four_mul hm]; omega
    exact (by convert h1 using 1; congr 1; exact hidx.symm : T.facetElem i hi = _).symm

lemma X_g_mem_G_ret : T.X_g ∈ T.G_ret := by
  rw [T.G_ret_mem_iff]
  refine ⟨2, by decide, ?_⟩
  have h2 := T.hX_at_2
  cases hM : T.allMats.get 2 with
  | none => simp [hM] at h2
  | some M =>
    rw [hM] at h2
    apply intOrth_eq_of_mat T.hX_app
    intro x
    rw [T.facetElem_app (by decide) hM, SMat9.eq_of_eqv h2, T.hX_SM]

lemma facetElem_future {i : ℕ} (hi : i < 4372) :
    B_R (castR p_A1_1_1_3_5_B2_30) (fun c => ((T.facetElem i hi).val (castVec ℚ p_A1_1_1_3_5_B2_30) c : ℝ)) <
      B_R (castR p_A1_1_1_3_5_B2_30) (castR p_A1_1_1_3_5_B2_30) := by
  obtain ⟨_, _, pt, _, _, npp, _, _, _, _, _, _, _, _, hpt, _, _, hnpp, _, _,
    _, _, _, _, hnpp2, _, _, _, _, _, _, hB_eq, _, _, _, _⟩ := T.facet_spec hi
  have h1 : (fun c => ((T.facetElem i hi).val (castVec ℚ p_A1_1_1_3_5_B2_30) c : ℝ)) = castR pt.toFin9 := by
    rw [T.facetElem_pt hi hpt]; ext c; simp [castVec, castR]
  rw [h1, B_R_cast, hppR_eq, hB_eq]
  have hnppR : (2 : ℝ) < (npp : ℝ) := by exact_mod_cast hnpp2
  push_cast; linarith

lemma facetElem_xi {i : ℕ} (hi : i < 4372) :
    B_R (castR xi_A1_1_1_3_5_B2_30) (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30) < 0 := by
  obtain ⟨_, _, _, _, rf, _, _, _, _, _, _, _, _, _, _, _, hrf, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hxi, _, _⟩ := T.facet_spec hi
  rw [T.facetElem_B_R_bisector hi hrf, dotProduct_comm]
  have hcast : dotProduct (castR rf.toFin9) (castR xi_A1_1_1_3_5_B2_30) =
      ((dotProduct rf.toFin9 xi_A1_1_1_3_5_B2_30 : ℤ) : ℝ) := by
    simp only [dotProduct, castR]; push_cast; rfl
  rw [hcast]
  exact_mod_cast hxi

lemma facetElem_B_Z_self {i : ℕ} (hi : i < 4372) {r : SVec9} {nm : ℕ}
    (hr : T.rTree.get i = some r) (hnm : T.normTree.get i = some nm) :
    B_Z r.toFin9 r.toFin9 = (nm : ℤ) ∧ 0 < nm := by
  obtain ⟨M, _, pt, r', _, npp, nm', _, _, _, _, _, _, hM, hpt, hr', _, hnpp, hnm', _,
    _, _, _, _, hnpp2, _, _, _, hpt_eq, hr_eq, _, hBpt, hnm_eq, _, _, _⟩ := T.facet_spec hi
  have hr1 : r' = r := Option.some.inj (hr'.symm.trans hr)
  have hnm1 : nm' = nm := Option.some.inj (hnm'.symm.trans hnm)
  subst hr1; subst hnm1
  have hpt_self : B_Z pt.toFin9 pt.toFin9 = -2 := by
    have hR : B_R (castR pt.toFin9) (castR pt.toFin9) = -2 := by
      have h1 : castR pt.toFin9 = applyReal (T.facetElem i hi) (castR p_A1_1_1_3_5_B2_30) := by
        rw [applyReal_castR, T.facetElem_pt hi hpt]; ext c; simp [castQ, castVec, castR]
      rw [h1, B_R_applyReal, hppR_eq]
    rw [B_R_cast] at hR; exact_mod_cast hR
  have hBr : B_Z r'.toFin9 r'.toFin9 =
      B_Z pt.toFin9 pt.toFin9 - 2 * B_Z p_A1_1_1_3_5_B2_30 pt.toFin9 + B_Z p_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 := by
    have hR : B_R (castR r'.toFin9) (castR r'.toFin9) =
        B_R (castR pt.toFin9) (castR pt.toFin9) - 2 * B_R (castR p_A1_1_1_3_5_B2_30) (castR pt.toFin9) +
        B_R (castR p_A1_1_1_3_5_B2_30) (castR p_A1_1_1_3_5_B2_30) := by
      have hsub : castR r'.toFin9 = castR pt.toFin9 - castR p_A1_1_1_3_5_B2_30 := by
        rw [hr_eq]; ext c; simp [castR]
      rw [hsub, B_R_sub_left, B_R_sub_right, B_R_sub_right, B_R_symm (castR pt.toFin9) (castR p_A1_1_1_3_5_B2_30)]
      ring
    simp only [B_R_cast] at hR
    exact_mod_cast hR
  rw [hBr, hpt_self, hBpt, hpp_eq, hnm_eq]
  refine ⟨?_, by omega⟩
  have hsub : ((npp - 2 : ℕ) : ℤ) = (npp : ℤ) - 2 := Nat.cast_sub (by omega)
  push_cast [hsub]; ring

end VerifiedTables

end HGM.Lorentzian.PoincareCertFast
