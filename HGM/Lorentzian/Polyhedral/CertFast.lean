import HGM.Lorentzian.Polyhedral.CertCore
import HGM.Lorentzian.Polyhedral.BarrierEngine

/-!
# Soundness Bridge for Pure-`Nat` `HGM.Lorentzian.PolyhedralCertCore`

Bridges the zero-Mathlib, pure-`Nat` checkers (`SVec9`, `SMat9`, `BTree`, `checkImpZip`,
`checkDisjCert`, `checkBaseIn`, `checkBaseOut`, `checkEscapeAll`) to
`HGM.Lorentzian.PolyhedralBarrier.D_cone`, `LargePingPongCertSatisfied`,
`LargeOrbitBarrierCertSatisfied`, and `LargeDfaBarrierCertSatisfied`.
-/

open Matrix
open HGM.Lorentzian.PolyhedralBarrier

namespace HGM.Lorentzian.PolyhedralCertFast

/-! ### 1. Algebraic bridge lemmas (`NVec9`, `SVec9`, `NMat9`, `SMat9`) -/

def NVec9.toFin9 (v : NVec9) : Fin 9 → ℤ
  | ⟨0, _⟩ => (v.x0 : ℤ)
  | ⟨1, _⟩ => (v.x1 : ℤ)
  | ⟨2, _⟩ => (v.x2 : ℤ)
  | ⟨3, _⟩ => (v.x3 : ℤ)
  | ⟨4, _⟩ => (v.x4 : ℤ)
  | ⟨5, _⟩ => (v.x5 : ℤ)
  | ⟨6, _⟩ => (v.x6 : ℤ)
  | ⟨7, _⟩ => (v.x7 : ℤ)
  | ⟨8, _⟩ => (v.x8 : ℤ)

def SVec9.toFin9 (v : SVec9) : Fin 9 → ℤ := v.p.toFin9 - v.m.toFin9

def NMat9.toMatrix (M : NMat9) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (M.row i).toFin9 j

def SMat9.toMatrix (M : SMat9) : Matrix (Fin 9) (Fin 9) ℤ := M.p.toMatrix - M.m.toMatrix

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

private theorem sum_fin9_fast {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]; rfl

theorem NVec9.zero_toFin9 : NVec9.zero.toFin9 = 0 := by
  ext i; fin_cases i <;> rfl

theorem NVec9.add_toFin9 (a b : NVec9) : (a.add b).toFin9 = a.toFin9 + b.toFin9 := by
  ext i; fin_cases i <;> simp [NVec9.add, NVec9.toFin9]

theorem NVec9.smul_toFin9 (c : ℕ) (v : NVec9) : (v.smul c).toFin9 = (c : ℤ) • v.toFin9 := by
  ext i; fin_cases i <;> simp [NVec9.smul, NVec9.toFin9]

theorem NVec9.eq_of_beq {a b : NVec9} (h : a.beq b = true) : a.toFin9 = b.toFin9 := by
  simp only [NVec9.beq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  ext i; fin_cases i <;> simp [NVec9.toFin9, h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem NVec9.dot_eq (a b : NVec9) : (a.dot b : ℤ) = dotProduct a.toFin9 b.toFin9 := by
  simp only [NVec9.dot, dotProduct, sum_fin9_fast, NVec9.toFin9, nat_add_eq, nat_mul_eq]
  push_cast; ring

theorem SVec9.zero_toFin9 : SVec9.zero.toFin9 = 0 := by
  ext i; simp [SVec9.toFin9, SVec9.zero, NVec9.zero_toFin9]

theorem SVec9.neg_toFin9 (v : SVec9) : v.neg.toFin9 = -v.toFin9 := by
  ext i; simp [SVec9.toFin9, SVec9.neg]

theorem SVec9.add_toFin9 (a b : SVec9) : (a.add b).toFin9 = a.toFin9 + b.toFin9 := by
  ext i; simp [SVec9.toFin9, SVec9.add, NVec9.add_toFin9]; ring

theorem SVec9.sub_toFin9 (a b : SVec9) : (a.sub b).toFin9 = a.toFin9 - b.toFin9 := by
  ext i; simp [SVec9.toFin9, SVec9.sub, NVec9.add_toFin9]; ring

theorem SVec9.smul_toFin9 (c : ℕ) (v : SVec9) : (v.smul c).toFin9 = (c : ℤ) • v.toFin9 := by
  ext i; simp [SVec9.toFin9, SVec9.smul, NVec9.smul_toFin9]; ring

theorem SVec9.norm_toFin9 (v : SVec9) : v.norm.toFin9 = v.toFin9 := by
  ext i
  fin_cases i <;> simp only [SVec9.toFin9, SVec9.norm, Pi.sub_apply, NVec9.sub, NVec9.toFin9, nat_sub_eq] <;> omega

theorem SVec9.toFin9_eq_zero_of_isZero {v : SVec9} (h : v.isZero = true) : v.toFin9 = 0 := by
  have heq := NVec9.eq_of_beq h
  ext i; simp [SVec9.toFin9, heq]

theorem SVec9.dotPair_eq (a b : SVec9) :
    ((a.dotPair b).1 : ℤ) - ((a.dotPair b).2 : ℤ) = dotProduct a.toFin9 b.toFin9 := by
  simp only [SVec9.dotPair, nat_add_eq, Nat.cast_add, NVec9.dot_eq]
  simp only [SVec9.toFin9, dotProduct_sub, sub_dotProduct]
  ring

theorem SVec9.dot_lt_zero_of_check {a b : SVec9} (h : a.dotLtZero b = true) :
    dotProduct a.toFin9 b.toFin9 < 0 := by
  rw [← SVec9.dotPair_eq]
  simp only [SVec9.dotLtZero, Nat.blt_eq] at h
  have hZ : ((a.dotPair b).1 : ℤ) < ((a.dotPair b).2 : ℤ) := by exact_mod_cast h
  linarith

theorem NMat9.add_toMatrix (A B : NMat9) : (A.add B).toMatrix = A.toMatrix + B.toMatrix := by
  ext i j
  fin_cases i <;> simp [NMat9.add, NMat9.toMatrix, NMat9.row, NVec9.add_toFin9]

theorem NMat9.eq_of_beq {A B : NMat9} (h : A.beq B = true) : A.toMatrix = B.toMatrix := by
  simp only [NMat9.beq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  ext i j
  fin_cases i
  · exact congrFun (NVec9.eq_of_beq h0) j
  · exact congrFun (NVec9.eq_of_beq h1) j
  · exact congrFun (NVec9.eq_of_beq h2) j
  · exact congrFun (NVec9.eq_of_beq h3) j
  · exact congrFun (NVec9.eq_of_beq h4) j
  · exact congrFun (NVec9.eq_of_beq h5) j
  · exact congrFun (NVec9.eq_of_beq h6) j
  · exact congrFun (NVec9.eq_of_beq h7) j
  · exact congrFun (NVec9.eq_of_beq h8) j

theorem NMat9.mulVec_toFin9 (M : NMat9) (v : NVec9) :
    (M.mulVec v).toFin9 = M.toMatrix.mulVec v.toFin9 := by
  ext i
  fin_cases i <;> exact NVec9.dot_eq _ v

theorem NMat9.transpose_toMatrix (M : NMat9) : M.transpose.toMatrix = M.toMatrix.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem NMat9.mul_entry (A B : NMat9) (i j : Fin 9) :
    ((A.mul B).row i).toFin9 j = ((A.row i).dot (B.transpose.row j) : ℤ) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem NMat9.transpose_row_toFin9 (B : NMat9) (j k : Fin 9) :
    (B.transpose.row j).toFin9 k = B.toMatrix k j := by
  fin_cases j <;> fin_cases k <;> rfl

theorem NMat9.mul_toMatrix (A B : NMat9) : (A.mul B).toMatrix = A.toMatrix * B.toMatrix := by
  ext i j
  change ((A.mul B).row i).toFin9 j = ∑ k : Fin 9, A.toMatrix i k * B.toMatrix k j
  rw [NMat9.mul_entry, NVec9.dot_eq, dotProduct]
  congr 1; ext k
  rw [NMat9.transpose_row_toFin9]; rfl

private theorem NMat9.sub_row (A B : NMat9) (i : Fin 9) :
    (A.sub B).row i = (A.row i).sub (B.row i) := by
  fin_cases i <;> rfl

theorem SMat9.norm_toMatrix (M : SMat9) : M.norm.toMatrix = M.toMatrix := by
  ext i j
  simp only [SMat9.norm, SMat9.toMatrix, NMat9.toMatrix, Matrix.sub_apply, Matrix.of_apply,
    NMat9.sub_row]
  fin_cases j <;> simp only [NVec9.sub, NVec9.toFin9, nat_sub_eq] <;> omega

theorem SMat9.eq_of_eqv {A B : SMat9} (h : A.eqv B = true) : A.toMatrix = B.toMatrix := by
  have heq := NMat9.eq_of_beq h
  rw [NMat9.add_toMatrix, NMat9.add_toMatrix] at heq
  ext i j
  have hij := congrFun (congrFun heq i) j
  simp only [Matrix.add_apply] at hij
  simp only [SMat9.toMatrix, Matrix.sub_apply]
  linarith

theorem SMat9.mulVec_toFin9 (M : SMat9) (v : SVec9) :
    (M.mulVec v).toFin9 = M.toMatrix.mulVec v.toFin9 := by
  ext i
  simp only [SVec9.toFin9, SMat9.mulVec, SMat9.toMatrix, NVec9.add_toFin9, Pi.add_apply,
    NMat9.mulVec_toFin9, Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
  ring

theorem SMat9.transpose_toMatrix (M : SMat9) : M.transpose.toMatrix = M.toMatrix.transpose := by
  simp [SMat9.transpose, SMat9.toMatrix, NMat9.transpose_toMatrix]

theorem SMat9.mul_toMatrix (A B : SMat9) : (A.mul B).toMatrix = A.toMatrix * B.toMatrix := by
  rw [SMat9.mul, SMat9.norm_toMatrix]
  simp only [SMat9.toMatrix, NMat9.add_toMatrix, NMat9.mul_toMatrix, Matrix.sub_mul,
    Matrix.mul_sub]
  abel

theorem SMat9.eye_toMatrix : SMat9.eye.toMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem SMat9.Q_UA7_M_toMatrix : SMat9.Q_UA7_M.toMatrix = Q_UA7 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem SMat9.pow_toMatrix (A : SMat9) (k : ℕ) : (A.pow k).toMatrix = A.toMatrix ^ k := by
  induction k with
  | zero => exact SMat9.eye_toMatrix
  | succ k ih => rw [SMat9.pow, SMat9.mul_toMatrix, ih, pow_succ']

theorem SMat9.orth_of_check {M : SMat9}
    (h : (M.transpose.mul (SMat9.Q_UA7_M.mul M)).eqv SMat9.Q_UA7_M = true) :
    M.toMatrix.transpose * Q_UA7 * M.toMatrix = Q_UA7 := by
  have hm := SMat9.eq_of_eqv h
  rw [SMat9.mul_toMatrix, SMat9.mul_toMatrix, SMat9.transpose_toMatrix, SMat9.Q_UA7_M_toMatrix,
    ← Matrix.mul_assoc] at hm
  exact hm

theorem SMat9.mul_eq_one_of_check {A B : SMat9} (h : (A.mul B).eqv SMat9.eye = true) :
    A.toMatrix * B.toMatrix = 1 := by
  have hm := SMat9.eq_of_eqv h
  rw [SMat9.mul_toMatrix, SMat9.eye_toMatrix] at hm
  exact hm

theorem NVec9.B_eq (a b : NVec9) :
    (a.Bpos b : ℤ) - (a.Bneg b : ℤ) = B_Z a.toFin9 b.toFin9 := by
  rw [B_Z, ← SMat9.Q_UA7_M_toMatrix]
  have h1 : Q_UA7.mulVec b.toFin9 = (SMat9.Q_UA7_M.mulVec ⟨b, NVec9.zero⟩).toFin9 := by
    rw [SMat9.mulVec_toFin9, SMat9.Q_UA7_M_toMatrix]
    congr 1; ext i; simp [SVec9.toFin9, NVec9.zero_toFin9]
  rw [SMat9.Q_UA7_M_toMatrix, h1]
  simp only [NVec9.Bpos, NVec9.Bneg, dotProduct, sum_fin9_fast, SVec9.toFin9, Pi.sub_apply,
    SMat9.mulVec, NVec9.add, NMat9.mulVec, SMat9.Q_UA7_M, NVec9.dot, NVec9.zero, NVec9.toFin9,
    nat_add_eq, nat_mul_eq]
  push_cast; ring

theorem SVec9.Bpair_eq (a b : SVec9) :
    ((a.Bpair b).1 : ℤ) - ((a.Bpair b).2 : ℤ) = B_Z a.toFin9 b.toFin9 := by
  have hlin : B_Z a.toFin9 b.toFin9 =
      B_Z a.p.toFin9 b.p.toFin9 + B_Z a.m.toFin9 b.m.toFin9 -
      B_Z a.p.toFin9 b.m.toFin9 - B_Z a.m.toFin9 b.p.toFin9 := by
    simp only [B_Z, SVec9.toFin9, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [hlin, ← NVec9.B_eq a.p b.p, ← NVec9.B_eq a.m b.m, ← NVec9.B_eq a.p b.m, ← NVec9.B_eq a.m b.p]
  simp only [SVec9.Bpair, nat_add_eq, Nat.cast_add]
  ring

theorem SVec9.B_lt_zero_of_check {a b : SVec9} (h : a.BLtZero b = true) :
    B_Z a.toFin9 b.toFin9 < 0 := by
  rw [← SVec9.Bpair_eq]
  simp only [SVec9.BLtZero, Nat.blt_eq] at h
  have hZ : ((a.Bpair b).1 : ℤ) < ((a.Bpair b).2 : ℤ) := by exact_mod_cast h
  linarith

theorem SVec9.B_gt_zero_of_check {a b : SVec9} (h : a.BGtZero b = true) :
    0 < B_Z a.toFin9 b.toFin9 := by
  rw [← SVec9.Bpair_eq]
  simp only [SVec9.BGtZero, Nat.blt_eq] at h
  have hZ : ((a.Bpair b).2 : ℤ) < ((a.Bpair b).1 : ℤ) := by exact_mod_cast h
  linarith

theorem SVec9.B_self_le_zero_of_QLeZero {c : SVec9} (h : c.QLeZero = true) :
    B_Z c.toFin9 c.toFin9 ≤ 0 := by
  simp only [SVec9.QLeZero, Nat.ble_eq, nat_add_eq] at h
  have hZ : ((c.p.Qpos : ℤ) + (c.m.Qpos : ℤ) + (c.p.Bneg c.m : ℤ)) ≤
      ((c.p.Qneg : ℤ) + (c.m.Qneg : ℤ) + (c.p.Bpos c.m : ℤ)) := by exact_mod_cast h
  have h2 : B_Z c.toFin9 c.toFin9 =
      2 * (((c.p.Qpos : ℤ) + (c.m.Qpos : ℤ) + (c.p.Bneg c.m : ℤ)) -
           ((c.p.Qneg : ℤ) + (c.m.Qneg : ℤ) + (c.p.Bpos c.m : ℤ))) := by
    rw [← SVec9.Bpair_eq]
    simp only [SVec9.Bpair, NVec9.Bpos, NVec9.Bneg, NVec9.Qpos, NVec9.Qneg, nat_add_eq, nat_mul_eq]
    push_cast; ring
  linarith

/-! ### 2. `BTree` membership soundness -/

theorem BTree.mem_toList_of_getPos {α : Type} :
    ∀ (t : BTree α) (n : ℕ) (v : α), t.getPos n = some v → v ∈ t.toList
  | .leaf, _, _, h => by simp [BTree.getPos] at h
  | .node a l r, n, v, h => by
    simp only [BTree.getPos] at h
    cases hle : Nat.ble n 1 with
    | true =>
      rw [hle] at h; cases h; exact List.mem_cons_self ..
    | false =>
      rw [hle] at h
      cases hmod : Nat.beq (Nat.mod n 2) 0 with
      | true =>
        rw [hmod] at h
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (BTree.mem_toList_of_getPos l (Nat.div n 2) v h))
      | false =>
        rw [hmod] at h
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (BTree.mem_toList_of_getPos r (Nat.div n 2) v h))

theorem BTree.mem_toList_of_get {α : Type} (t : BTree α) (idx : ℕ) (v : α)
    (h : t.get idx = some v) : v ∈ t.toList :=
  BTree.mem_toList_of_getPos t (Nat.add idx 1) v h

/-! ### 3. Pullback, basepoint, disjointness, and Eichler escape soundness -/

private theorem sumTermsV_sound {pX : Fin 9 → ℤ} {tree : BTree SVec9}
    {x : Fin 9 → ℝ} (hx : x ∈ D_cone pX (tree.toList.map SVec9.toFin9)) :
    ∀ (terms : List (ℕ × ℕ)) (s : SVec9), sumTermsV tree terms = some s →
      B_R x (castR s.toFin9) ≤ 0 ∧ (terms ≠ [] → B_R x (castR s.toFin9) < 0)
  | [], s, h => by
    simp only [sumTermsV, Option.some.injEq] at h
    subst h
    have h0 : castR SVec9.zero.toFin9 = 0 := by rw [SVec9.zero_toFin9]; ext i; simp [castR]
    exact ⟨by rw [h0, B_R_zero_right], fun hne => absurd rfl hne⟩
  | (idx, w) :: rest, s, h => by
    simp only [sumTermsV] at h
    cases hw : Nat.blt 0 w with
    | false => simp [hw] at h
    | true =>
      rw [hw] at h
      have hwpos : 0 < w := by simpa [Nat.blt_eq] using hw
      cases hget : tree.get idx with
      | none => simp [hget] at h
      | some a =>
        cases hrec : sumTermsV tree rest with
        | none => simp [hget, hrec] at h
        | some acc =>
          simp only [hget, hrec, Option.some.injEq] at h
          subst h
          have ha_mem : a.toFin9 ∈ tree.toList.map SVec9.toFin9 :=
            List.mem_map_of_mem (BTree.mem_toList_of_get tree idx a hget)
          have hacc := sumTermsV_sound hx rest acc hrec
          have hcast : castR (acc.add (a.smul w)).toFin9 =
              castR acc.toFin9 + ((w : ℤ) : ℝ) • castR a.toFin9 := by
            ext i
            simp only [SVec9.add_toFin9, SVec9.smul_toFin9, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, castR, Int.cast_add, Int.cast_mul]
          rw [hcast, B_R_add_right, B_R_smul_right]
          have hwR : (0 : ℝ) < ((w : ℤ) : ℝ) := by exact_mod_cast hwpos
          have hterm : ((w : ℤ) : ℝ) * B_R x (castR a.toFin9) < 0 :=
            mul_neg_of_pos_of_neg hwR (hx.2.2 _ ha_mem)
          exact ⟨by linarith [hacc.1], fun _ => by linarith [hacc.1]⟩

private theorem checkResidualV_sound {pX qPX c : SVec9} {allowZero : Bool}
    (hpp : B_Z pX.toFin9 pX.toFin9 < 0)
    (hqPX : qPX.toFin9 = Q_UA7.mulVec pX.toFin9)
    (hres : checkResidualV c qPX allowZero = true)
    {x : Fin 9 → ℝ} (hxx : B_R x x < 0) (hxp : B_R x (castR pX.toFin9) < 0) :
    (c.toFin9 = 0 ∧ allowZero = true) ∨ B_R x (castR c.toFin9) < 0 := by
  simp only [checkResidualV] at hres
  cases hz : c.isZero with
  | true =>
    rw [hz] at hres
    exact Or.inl ⟨SVec9.toFin9_eq_zero_of_isZero hz, hres⟩
  | false =>
    rw [hz] at hres
    simp only [Bool.and_eq_true] at hres
    right
    have hppR : B_R (castR pX.toFin9) (castR pX.toFin9) < 0 := by rw [B_R_cast]; exact_mod_cast hpp
    have hccR : B_R (castR c.toFin9) (castR c.toFin9) ≤ 0 := by
      rw [B_R_cast]; exact_mod_cast SVec9.B_self_le_zero_of_QLeZero hres.1
    have hcpZ : B_Z c.toFin9 pX.toFin9 < 0 := by
      have hd := SVec9.dot_lt_zero_of_check hres.2
      rw [hqPX] at hd
      exact hd
    have hcpR : B_R (castR c.toFin9) (castR pX.toFin9) < 0 := by
      rw [B_R_cast]; exact_mod_cast hcpZ
    exact reverse_cauchy_schwarz hppR hxx hxp hccR hcpR

private theorem farkas_step_sound {pX qPX b s : SVec9} {D : ℕ} {allowZero : Bool}
    (hpp : B_Z pX.toFin9 pX.toFin9 < 0)
    (hqPX : qPX.toFin9 = Q_UA7.mulVec pX.toFin9)
    (hD : 0 < D)
    {x : Fin 9 → ℝ} (hxx : B_R x x < 0) (hxp : B_R x (castR pX.toFin9) < 0)
    (hs_le : B_R x (castR s.toFin9) ≤ 0)
    (hs_lt : allowZero = true → B_R x (castR s.toFin9) < 0)
    (hres : checkResidualV ((b.smul D).sub s) qPX allowZero = true) :
    B_R x (castR b.toFin9) < 0 := by
  set c := (b.smul D).sub s
  have hlin : ((D : ℤ) : ℝ) * B_R x (castR b.toFin9) =
      B_R x (castR s.toFin9) + B_R x (castR c.toFin9) := by
    have hvec : ((D : ℤ) : ℝ) • castR b.toFin9 = castR s.toFin9 + castR c.toFin9 := by
      ext i
      simp only [c, SVec9.sub_toFin9, SVec9.smul_toFin9, Pi.sub_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, castR, Int.cast_sub, Int.cast_mul]
      ring
    rw [← B_R_smul_right, hvec, B_R_add_right]
  have hDR : (0 : ℝ) < ((D : ℤ) : ℝ) := by exact_mod_cast hD
  have hDB : ((D : ℤ) : ℝ) * B_R x (castR b.toFin9) < 0 := by
    rcases checkResidualV_sound hpp hqPX hres hxx hxp with ⟨hc0, ha⟩ | hxc
    · have hcR : castR c.toFin9 = 0 := by rw [hc0]; ext i; simp [castR]
      rw [hlin, hcR, B_R_zero_right, add_zero]
      exact hs_lt ha
    · linarith
  nlinarith

theorem checkImpCert_sound {srcTree : BTree SVec9} {b pX qPX : SVec9} {cert : FarkasCert}
    (hpp : B_Z pX.toFin9 pX.toFin9 < 0)
    (hqPX : qPX.toFin9 = Q_UA7.mulVec pX.toFin9)
    (hchk : checkImpCert srcTree b qPX cert = true)
    {x : Fin 9 → ℝ} (hx : x ∈ D_cone pX.toFin9 (srcTree.toList.map SVec9.toFin9)) :
    B_R x (castR b.toFin9) < 0 := by
  cases cert with
  | wall idx =>
    simp only [checkImpCert] at hchk
    cases hget : srcTree.get idx with
    | none => simp [hget] at hchk
    | some a =>
      simp only [hget] at hchk
      have ha_mem : a.toFin9 ∈ srcTree.toList.map SVec9.toFin9 :=
        List.mem_map_of_mem (BTree.mem_toList_of_get srcTree idx a hget)
      have hb1 : b.smul 1 = b := by
        cases b with
        | mk bp bm =>
          cases bp; cases bm
          simp [SVec9.smul, NVec9.smul]
      rw [← hb1] at hchk
      exact farkas_step_sound hpp hqPX one_pos hx.1 hx.2.1 (hx.2.2 _ ha_mem).le
        (fun _ => hx.2.2 _ ha_mem) hchk
  | one D idx w =>
    simp only [checkImpCert] at hchk
    cases hDw : Nat.blt 0 D && Nat.blt 0 w with
    | false => rw [hDw] at hchk; exact Bool.noConfusion hchk
    | true =>
      rw [hDw] at hchk
      simp only [Bool.and_eq_true, Nat.blt_eq] at hDw
      cases hget : srcTree.get idx with
      | none => simp [hget] at hchk
      | some a =>
        simp only [hget] at hchk
        have ha_mem : a.toFin9 ∈ srcTree.toList.map SVec9.toFin9 :=
          List.mem_map_of_mem (BTree.mem_toList_of_get srcTree idx a hget)
        have hwa : B_R x (castR (a.smul w).toFin9) < 0 := by
          have hc : castR (a.smul w).toFin9 = ((w : ℤ) : ℝ) • castR a.toFin9 := by
            ext i; simp [SVec9.smul_toFin9, castR]
          rw [hc, B_R_smul_right]
          exact mul_neg_of_pos_of_neg (by exact_mod_cast hDw.2) (hx.2.2 _ ha_mem)
        exact farkas_step_sound hpp hqPX hDw.1 hx.1 hx.2.1 hwa.le (fun _ => hwa) hchk
  | many D terms =>
    simp only [checkImpCert] at hchk
    cases hD : Nat.blt 0 D with
    | false => rw [hD] at hchk; exact Bool.noConfusion hchk
    | true =>
      rw [hD] at hchk
      have hDpos : 0 < D := by simpa [Nat.blt_eq] using hD
      cases hsum : sumTermsV srcTree terms with
      | none => simp [hsum] at hchk
      | some s =>
        simp only [hsum] at hchk
        have hs := sumTermsV_sound hx terms s hsum
        exact farkas_step_sound hpp hqPX hDpos hx.1 hx.2.1 hs.1
          (fun hne => hs.2 (by cases terms <;> simp at hne ⊢)) hchk

private theorem checkImpZip_forall {srcTree : BTree SVec9} {Mpb : SMat9} {pX qPX : SVec9}
    (hpp : B_Z pX.toFin9 pX.toFin9 < 0)
    (hqPX : qPX.toFin9 = Q_UA7.mulVec pX.toFin9)
    {x : Fin 9 → ℝ} (hx : x ∈ D_cone pX.toFin9 (srcTree.toList.map SVec9.toFin9)) :
    ∀ (tgt : List SVec9) (certs : List FarkasCert),
      checkImpZip srcTree Mpb qPX tgt certs = true →
      ∀ a ∈ tgt, B_R x (castR (Mpb.mulVec a).toFin9) < 0
  | [], [], _, _, ha => by cases ha
  | [], _ :: _, h, _, _ => by simp [checkImpZip] at h
  | _ :: _, [], h, _, _ => by simp [checkImpZip] at h
  | a :: restA, c :: restC, h, b, hb => by
    simp only [checkImpZip, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact checkImpCert_sound hpp hqPX h.1 hx
    · exact checkImpZip_forall hpp hqPX hx restA restC h.2 b hmem

/-- **Per-edge Pullback Soundness (`O(|A| log |A|)` pure-`Nat` kernel check)**. -/
theorem checkImpZip_sound {srcTree tgtTree : BTree SVec9} {M Mpb : SMat9} {pX qPX : SVec9}
    {certs : List FarkasCert}
    (hpp : B_Z pX.toFin9 pX.toFin9 < 0)
    (hqPX : qPX.toFin9 = Q_UA7.mulVec pX.toFin9)
    (hM_orth : M.toMatrix.transpose * Q_UA7 * M.toMatrix = Q_UA7)
    (hM_inv : M.toMatrix * Mpb.toMatrix = 1)
    (hsheet : B_Z pX.toFin9 (M.toMatrix.mulVec pX.toFin9) < 0)
    (hchk : checkImpZip srcTree Mpb qPX tgtTree.toList certs = true) :
    ∀ x ∈ D_cone pX.toFin9 (srcTree.toList.map SVec9.toFin9),
      (M.toMatrix.map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX.toFin9 (tgtTree.toList.map SVec9.toFin9) := by
  intro x hx
  have hfut := orth_preserves_future hM_orth hpp hsheet hx.1 hx.2.1
  refine ⟨hfut.1, hfut.2, ?_⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
  have hpb := checkImpZip_forall hpp hqPX hx tgtTree.toList certs hchk v hv
  have hcast : castR v.toFin9 =
      (M.toMatrix.map (Int.castRingHom ℝ)).mulVec (castR (Mpb.mulVec v).toFin9) := by
    have h1 : M.toMatrix.mulVec (Mpb.mulVec v).toFin9 = v.toFin9 := by
      rw [SMat9.mulVec_toFin9, Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
    rw [← h1]
    ext i; simp [castR, Matrix.mulVec, dotProduct]
  rw [hcast, B_R_orth hM_orth]
  exact hpb

theorem checkBaseIn_sound {tree : BTree SVec9} {pX v0 : SVec9}
    (hv0_neg : B_Z v0.toFin9 v0.toFin9 < 0)
    (hv0_pX : B_Z v0.toFin9 pX.toFin9 < 0)
    (hchk : checkBaseIn tree v0 = true) :
    castR v0.toFin9 ∈ D_cone pX.toFin9 (tree.toList.map SVec9.toFin9) := by
  refine ⟨by rw [B_R_cast]; exact_mod_cast hv0_neg,
    by rw [B_R_cast]; exact_mod_cast hv0_pX, ?_⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
  simp only [checkBaseIn, List.all_eq_true] at hchk
  rw [B_R_cast]
  exact_mod_cast SVec9.B_lt_zero_of_check (hchk v hv)

theorem checkBaseOut_sound {tree : BTree SVec9} {pX : SVec9}
    (hchk : checkBaseOut tree pX = true) :
    castR pX.toFin9 ∉ D_cone pX.toFin9 (tree.toList.map SVec9.toFin9) := by
  simp only [checkBaseOut, List.any_eq_true] at hchk
  obtain ⟨v, hv, hpos⟩ := hchk
  intro hmem
  have hneg := hmem.2.2 v.toFin9 (List.mem_map_of_mem hv)
  rw [B_R_cast] at hneg
  have hposR : (0 : ℝ) < (B_Z pX.toFin9 v.toFin9 : ℝ) := by
    exact_mod_cast SVec9.B_gt_zero_of_check hpos
  linarith

theorem checkDisjCert_sound {tree : BTree SVec9} {Xk : SMat9} {pX qPX : SVec9}
    {D1 D2 : ℕ} {lams mus : List (ℕ × ℕ)}
    (hpp : B_Z pX.toFin9 pX.toFin9 < 0)
    (hqPX : qPX.toFin9 = Q_UA7.mulVec pX.toFin9)
    (hXk_orth : Xk.toMatrix.transpose * Q_UA7 * Xk.toMatrix = Q_UA7)
    (hchk : checkDisjCert tree Xk qPX D1 D2 lams mus = true) :
    ∀ x ∈ D_cone pX.toFin9 (tree.toList.map SVec9.toFin9),
      ∀ y ∈ D_cone pX.toFin9 (tree.toList.map SVec9.toFin9),
        x ≠ (Xk.toMatrix.map (Int.castRingHom ℝ)).mulVec y := by
  simp only [checkDisjCert, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
  rcases hchk with ⟨⟨⟨hD1, hD2⟩, hne⟩, hmatch⟩
  cases h1 : sumTermsV tree lams with
  | none => simp [h1] at hmatch
  | some s1 =>
    cases h2 : sumTermsV tree mus with
    | none => simp [h1, h2] at hmatch
    | some s2 =>
      simp only [h1, h2] at hmatch
      intro x hx y hy hxy
      have hs1 := sumTermsV_sound hx lams s1 h1
      have hs2 := sumTermsV_sound hy mus s2 h2
      have hXks2 : B_R x (castR (Xk.mulVec s2).toFin9) = B_R y (castR s2.toFin9) := by
        have hM : castR (Xk.mulVec s2).toFin9 =
            (Xk.toMatrix.map (Int.castRingHom ℝ)).mulVec (castR s2.toFin9) := by
          rw [SMat9.mulVec_toFin9]; ext i; simp [castR, Matrix.mulVec, dotProduct]
        rw [hxy, hM, B_R_orth hXk_orth]
      set c := ((s1.smul D2).add ((Xk.mulVec s2).smul D1)).neg
      have hBxc_pos : 0 < B_R x (castR c.toFin9) := by
        have hvec : castR c.toFin9 =
            -(((D2 : ℤ) : ℝ) • castR s1.toFin9 + ((D1 : ℤ) : ℝ) • castR (Xk.mulVec s2).toFin9) := by
          ext i
          simp only [c, SVec9.neg_toFin9, SVec9.add_toFin9, SVec9.smul_toFin9, Pi.neg_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, castR, Int.cast_neg, Int.cast_add,
            Int.cast_mul]
        rw [hvec, B_R_neg_right, B_R_add_right, B_R_smul_right, B_R_smul_right, hXks2]
        have hD1R : (0 : ℝ) < ((D1 : ℤ) : ℝ) := by exact_mod_cast hD1
        have hD2R : (0 : ℝ) < ((D2 : ℤ) : ℝ) := by exact_mod_cast hD2
        rcases hne with hl | hm
        · have hlne : lams ≠ [] := by cases lams <;> simp at hl ⊢
          nlinarith [hs1.2 hlne, hs2.1]
        · have hmne : mus ≠ [] := by cases mus <;> simp at hm ⊢
          nlinarith [hs1.1, hs2.2 hmne]
      rcases checkResidualV_sound hpp hqPX hmatch hx.1 hx.2.1 with ⟨hc0, _⟩ | hxc
      · have hcR : castR c.toFin9 = 0 := by rw [hc0]; ext i; simp [castR]
        rw [hcR, B_R_zero_right] at hBxc_pos; linarith
      · linarith

theorem checkEscapeAll_sound {X : SMat9} {ordX : ℕ} {pX u v w1_V w2_V : SVec9} {h : ℤ} {N₀ : ℕ}
    {tree : BTree SVec9} {idxs : List ℕ}
    (hw1 : w1_V.toFin9 = fun i => B_Z pX.toFin9 v.toFin9 * u.toFin9 i - B_Z pX.toFin9 u.toFin9 * v.toFin9 i)
    (hw2 : w2_V.toFin9 = fun i => h * (-B_Z pX.toFin9 u.toFin9) * u.toFin9 i)
    (hchk : checkEscapeAll X ordX pX w1_V w2_V N₀ tree idxs = true) :
    ∀ k₀ : ℕ, k₀ < ordX →
      ∃ a ∈ tree.toList.map SVec9.toFin9,
        let w1 : Fin 9 → ℤ := fun i => B_Z pX.toFin9 v.toFin9 * u.toFin9 i - B_Z pX.toFin9 u.toFin9 * v.toFin9 i
        let w2 : Fin 9 → ℤ := fun i => h * (-B_Z pX.toFin9 u.toFin9) * u.toFin9 i
        let Xinv := X.toMatrix ^ ((ordX - k₀) % ordX)
        let c2 := B_Z (Xinv.mulVec w2) a
        let c1 := B_Z (Xinv.mulVec w1) a
        let c0 := B_Z (Xinv.mulVec pX.toFin9) a
        0 < c2 ∧ 0 < c2 * (N₀ : ℤ) * (N₀ : ℤ) + c1 * (N₀ : ℤ) + c0 ∧
        0 ≤ 2 * c2 * (N₀ : ℤ) + c1 := by
  simp only [checkEscapeAll, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at hchk
  intro k₀ hk₀
  have h1 := hchk.2 k₀ hk₀
  set idx := idxs.getD k₀ 0
  dsimp only [checkEscapeAt] at h1
  cases hget : tree.get idx with
  | none => rw [hget] at h1; exact Bool.noConfusion h1
  | some a =>
    rw [hget] at h1
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_add_eq, nat_mul_eq] at h1
    refine ⟨a.toFin9, List.mem_map_of_mem (BTree.mem_toList_of_get tree _ a hget), ?_⟩
    set XinvM := X.pow ((ordX - k₀) % ordX)
    have hXinv : XinvM.toMatrix = X.toMatrix ^ ((ordX - k₀) % ordX) := SMat9.pow_toMatrix X _
    have hc2 : B_Z ((X.toMatrix ^ ((ordX - k₀) % ordX)).mulVec
        (fun i => h * (-B_Z pX.toFin9 u.toFin9) * u.toFin9 i)) a.toFin9 =
        (((XinvM.mulVec w2_V).Bpair a).1 : ℤ) - (((XinvM.mulVec w2_V).Bpair a).2 : ℤ) := by
      rw [SVec9.Bpair_eq, SMat9.mulVec_toFin9, hXinv, hw2]
    have hc1 : B_Z ((X.toMatrix ^ ((ordX - k₀) % ordX)).mulVec
        (fun i => B_Z pX.toFin9 v.toFin9 * u.toFin9 i - B_Z pX.toFin9 u.toFin9 * v.toFin9 i)) a.toFin9 =
        (((XinvM.mulVec w1_V).Bpair a).1 : ℤ) - (((XinvM.mulVec w1_V).Bpair a).2 : ℤ) := by
      rw [SVec9.Bpair_eq, SMat9.mulVec_toFin9, hXinv, hw1]
    have hc0 : B_Z ((X.toMatrix ^ ((ordX - k₀) % ordX)).mulVec pX.toFin9) a.toFin9 =
        (((XinvM.mulVec pX).Bpair a).1 : ℤ) - (((XinvM.mulVec pX).Bpair a).2 : ℤ) := by
      rw [SVec9.Bpair_eq, SMat9.mulVec_toFin9, hXinv]
    dsimp only
    rw [hc2, hc1, hc0]
    have hlt2 : (((XinvM.mulVec w2_V).Bpair a).2 : ℤ) < (((XinvM.mulVec w2_V).Bpair a).1 : ℤ) := by
      exact_mod_cast h1.1.1
    have hltq : (((XinvM.mulVec w2_V).Bpair a).2 : ℤ) * ((N₀ : ℤ) * (N₀ : ℤ)) +
        (((XinvM.mulVec w1_V).Bpair a).2 : ℤ) * (N₀ : ℤ) + (((XinvM.mulVec pX).Bpair a).2 : ℤ) <
        (((XinvM.mulVec w2_V).Bpair a).1 : ℤ) * ((N₀ : ℤ) * (N₀ : ℤ)) +
        (((XinvM.mulVec w1_V).Bpair a).1 : ℤ) * (N₀ : ℤ) + (((XinvM.mulVec pX).Bpair a).1 : ℤ) := by
      exact_mod_cast h1.1.2
    have hled : 2 * (((XinvM.mulVec w2_V).Bpair a).2 : ℤ) * (N₀ : ℤ) +
        (((XinvM.mulVec w1_V).Bpair a).2 : ℤ) ≤
        2 * (((XinvM.mulVec w2_V).Bpair a).1 : ℤ) * (N₀ : ℤ) +
        (((XinvM.mulVec w1_V).Bpair a).1 : ℤ) := by
      exact_mod_cast h1.2
    exact ⟨by linarith, by nlinarith, by linarith⟩

end HGM.Lorentzian.PolyhedralCertFast
