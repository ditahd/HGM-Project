/-!
# Zero-Mathlib Pure-`Nat` Kernel Core for Large Polyhedral & DFA Certificates

Lean 4's kernel provides C++ GMP fast paths for `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.mod`, `Nat.beq`, and `Nat.ble`, whereas `Int` arithmetic reduces symbolically in WHNF.

This module represents signed 9D integer vectors (`SVec9`) and `9 × 9` integer matrices (`SMat9`)
as pairs `(p, m)` of nonnegative `Nat` vectors/matrices representing `p - m ∈ ℤ^9` / `ℤ^{9×9}`.
Every checker (`checkImpZip`, `checkDisjCert`, `checkBaseIn`, `checkBaseOut`, `checkEscapeAll`)
executes 100% via native `Nat` kernel primitives with zero `Int`, zero typeclass dispatch, and
zero Mathlib imports.
-/

namespace HGM.Lorentzian.PolyhedralCertFast

/-! ### 1. Pure-`Nat` 9D vectors (`NVec9`), signed pairs (`SVec9`), and matrices (`SMat9`) -/

/-- Nonnegative 9-dimensional `Nat` vector. -/
structure NVec9 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat
  deriving DecidableEq, Repr

/-- Signed 9D integer vector stored as difference `p - m` of nonnegative `NVec9`s. -/
structure SVec9 where
  p : NVec9
  m : NVec9
  deriving DecidableEq, Repr

/-- Nonnegative `9 × 9` `Nat` matrix stored as 9 rows. -/
structure NMat9 where
  r0 : NVec9
  r1 : NVec9
  r2 : NVec9
  r3 : NVec9
  r4 : NVec9
  r5 : NVec9
  r6 : NVec9
  r7 : NVec9
  r8 : NVec9
  deriving DecidableEq, Repr

/-- Signed `9 × 9` integer matrix stored as difference `p - m` of nonnegative `NMat9`s. -/
structure SMat9 where
  p : NMat9
  m : NMat9
  deriving DecidableEq, Repr

def NVec9.zero : NVec9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def NVec9.add (a b : NVec9) : NVec9 :=
  ⟨Nat.add a.x0 b.x0, Nat.add a.x1 b.x1, Nat.add a.x2 b.x2,
   Nat.add a.x3 b.x3, Nat.add a.x4 b.x4, Nat.add a.x5 b.x5,
   Nat.add a.x6 b.x6, Nat.add a.x7 b.x7, Nat.add a.x8 b.x8⟩

def NVec9.sub (a b : NVec9) : NVec9 :=
  ⟨Nat.sub a.x0 b.x0, Nat.sub a.x1 b.x1, Nat.sub a.x2 b.x2,
   Nat.sub a.x3 b.x3, Nat.sub a.x4 b.x4, Nat.sub a.x5 b.x5,
   Nat.sub a.x6 b.x6, Nat.sub a.x7 b.x7, Nat.sub a.x8 b.x8⟩

def NVec9.smul (c : Nat) (v : NVec9) : NVec9 :=
  ⟨Nat.mul c v.x0, Nat.mul c v.x1, Nat.mul c v.x2,
   Nat.mul c v.x3, Nat.mul c v.x4, Nat.mul c v.x5,
   Nat.mul c v.x6, Nat.mul c v.x7, Nat.mul c v.x8⟩

def NVec9.beq (a b : NVec9) : Bool :=
  Nat.beq a.x0 b.x0 && Nat.beq a.x1 b.x1 && Nat.beq a.x2 b.x2 &&
  Nat.beq a.x3 b.x3 && Nat.beq a.x4 b.x4 && Nat.beq a.x5 b.x5 &&
  Nat.beq a.x6 b.x6 && Nat.beq a.x7 b.x7 && Nat.beq a.x8 b.x8

def NVec9.dot (a b : NVec9) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul a.x0 b.x0) (Nat.mul a.x1 b.x1)) (Nat.mul a.x2 b.x2)) (Nat.mul a.x3 b.x3))
    (Nat.mul a.x4 b.x4)) (Nat.mul a.x5 b.x5)) (Nat.mul a.x6 b.x6)) (Nat.mul a.x7 b.x7))
    (Nat.mul a.x8 b.x8)

/-- Positive part of `B_Z(a, b)` for nonnegative `NVec9`s. -/
def NVec9.Bpos (a b : NVec9) : Nat :=
  Nat.add (Nat.add (Nat.mul a.x0 b.x1) (Nat.mul a.x1 b.x0))
    (Nat.mul 2 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul a.x2 b.x2) (Nat.mul a.x3 b.x3)) (Nat.mul a.x4 b.x4)) (Nat.mul a.x5 b.x5))
      (Nat.mul a.x6 b.x6)) (Nat.mul a.x7 b.x7)) (Nat.mul a.x8 b.x8)))

/-- Negative part of `B_Z(a, b)` for nonnegative `NVec9`s. -/
def NVec9.Bneg (a b : NVec9) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul a.x2 b.x3) (Nat.mul a.x3 b.x2)) (Nat.mul a.x3 b.x4)) (Nat.mul a.x4 b.x3))
    (Nat.mul a.x4 b.x5)) (Nat.mul a.x5 b.x4)) (Nat.mul a.x5 b.x6)) (Nat.mul a.x6 b.x5))
    (Nat.mul a.x6 b.x7)) (Nat.mul a.x7 b.x6)) (Nat.mul a.x7 b.x8)) (Nat.mul a.x8 b.x7)

/-- Positive part of half-quadratic form `½ B_Z(v, v)` for nonnegative `v`. -/
def NVec9.Qpos (v : NVec9) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul v.x0 v.x1) (Nat.mul v.x2 v.x2)) (Nat.mul v.x3 v.x3)) (Nat.mul v.x4 v.x4))
    (Nat.mul v.x5 v.x5)) (Nat.mul v.x6 v.x6)) (Nat.mul v.x7 v.x7)) (Nat.mul v.x8 v.x8)

/-- Negative part of half-quadratic form `½ B_Z(v, v)` for nonnegative `v`. -/
def NVec9.Qneg (v : NVec9) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul v.x2 v.x3) (Nat.mul v.x3 v.x4)) (Nat.mul v.x4 v.x5)) (Nat.mul v.x5 v.x6))
    (Nat.mul v.x6 v.x7)) (Nat.mul v.x7 v.x8)

def SVec9.zero : SVec9 := ⟨NVec9.zero, NVec9.zero⟩

def SVec9.neg (v : SVec9) : SVec9 := ⟨v.m, v.p⟩

def SVec9.add (a b : SVec9) : SVec9 := ⟨a.p.add b.p, a.m.add b.m⟩

def SVec9.sub (a b : SVec9) : SVec9 := ⟨a.p.add b.m, a.m.add b.p⟩

def SVec9.smul (c : Nat) (v : SVec9) : SVec9 := ⟨v.p.smul c, v.m.smul c⟩

def SVec9.norm (v : SVec9) : SVec9 := ⟨v.p.sub v.m, v.m.sub v.p⟩

def SVec9.isZero (v : SVec9) : Bool := v.p.beq v.m

def SVec9.eqv (a b : SVec9) : Bool := (a.p.add b.m).beq (a.m.add b.p)

/-- Signed dot product `(pos, neg)` representing `a · b = pos - neg`. -/
def SVec9.dotPair (a b : SVec9) : Nat × Nat :=
  (Nat.add (a.p.dot b.p) (a.m.dot b.m), Nat.add (a.p.dot b.m) (a.m.dot b.p))

/-- Check `a · b < 0` in pure `Nat`. -/
def SVec9.dotLtZero (a b : SVec9) : Bool :=
  Nat.blt (Nat.add (a.p.dot b.p) (a.m.dot b.m)) (Nat.add (a.p.dot b.m) (a.m.dot b.p))

/-- Signed bilinear form `(pos, neg)` representing `B_Z(a, b) = pos - neg`. -/
def SVec9.Bpair (a b : SVec9) : Nat × Nat :=
  (Nat.add (Nat.add (a.p.Bpos b.p) (a.m.Bpos b.m)) (Nat.add (a.p.Bneg b.m) (a.m.Bneg b.p)),
   Nat.add (Nat.add (a.p.Bneg b.p) (a.m.Bneg b.m)) (Nat.add (a.p.Bpos b.m) (a.m.Bpos b.p)))

/-- Check `B_Z(a, b) < 0` in pure `Nat`. -/
def SVec9.BLtZero (a b : SVec9) : Bool :=
  let pr := a.Bpair b
  Nat.blt pr.1 pr.2

/-- Check `0 < B_Z(a, b)` in pure `Nat`. -/
def SVec9.BGtZero (a b : SVec9) : Bool :=
  let pr := a.Bpair b
  Nat.blt pr.2 pr.1

/-- Fast check `B_Z(c, c) ≤ 0` (`½ B_Z(c, c) ≤ 0`) in 35 `Nat.mul`s. -/
def SVec9.QLeZero (c : SVec9) : Bool :=
  Nat.ble (Nat.add (Nat.add c.p.Qpos c.m.Qpos) (c.p.Bneg c.m))
          (Nat.add (Nat.add c.p.Qneg c.m.Qneg) (c.p.Bpos c.m))

def NMat9.row (M : NMat9) : Fin 9 → NVec9
  | ⟨0, _⟩ => M.r0
  | ⟨1, _⟩ => M.r1
  | ⟨2, _⟩ => M.r2
  | ⟨3, _⟩ => M.r3
  | ⟨4, _⟩ => M.r4
  | ⟨5, _⟩ => M.r5
  | ⟨6, _⟩ => M.r6
  | ⟨7, _⟩ => M.r7
  | ⟨8, _⟩ => M.r8

def NMat9.zero : NMat9 :=
  ⟨NVec9.zero, NVec9.zero, NVec9.zero, NVec9.zero, NVec9.zero,
   NVec9.zero, NVec9.zero, NVec9.zero, NVec9.zero⟩

def NMat9.add (A B : NMat9) : NMat9 :=
  ⟨A.r0.add B.r0, A.r1.add B.r1, A.r2.add B.r2,
   A.r3.add B.r3, A.r4.add B.r4, A.r5.add B.r5,
   A.r6.add B.r6, A.r7.add B.r7, A.r8.add B.r8⟩

def NMat9.sub (A B : NMat9) : NMat9 :=
  ⟨A.r0.sub B.r0, A.r1.sub B.r1, A.r2.sub B.r2,
   A.r3.sub B.r3, A.r4.sub B.r4, A.r5.sub B.r5,
   A.r6.sub B.r6, A.r7.sub B.r7, A.r8.sub B.r8⟩

def NMat9.beq (A B : NMat9) : Bool :=
  A.r0.beq B.r0 && A.r1.beq B.r1 && A.r2.beq B.r2 &&
  A.r3.beq B.r3 && A.r4.beq B.r4 && A.r5.beq B.r5 &&
  A.r6.beq B.r6 && A.r7.beq B.r7 && A.r8.beq B.r8

def NMat9.mulVec (M : NMat9) (v : NVec9) : NVec9 :=
  ⟨M.r0.dot v, M.r1.dot v, M.r2.dot v, M.r3.dot v, M.r4.dot v,
   M.r5.dot v, M.r6.dot v, M.r7.dot v, M.r8.dot v⟩

def NMat9.transpose (M : NMat9) : NMat9 :=
  ⟨⟨M.r0.x0, M.r1.x0, M.r2.x0, M.r3.x0, M.r4.x0, M.r5.x0, M.r6.x0, M.r7.x0, M.r8.x0⟩,
   ⟨M.r0.x1, M.r1.x1, M.r2.x1, M.r3.x1, M.r4.x1, M.r5.x1, M.r6.x1, M.r7.x1, M.r8.x1⟩,
   ⟨M.r0.x2, M.r1.x2, M.r2.x2, M.r3.x2, M.r4.x2, M.r5.x2, M.r6.x2, M.r7.x2, M.r8.x2⟩,
   ⟨M.r0.x3, M.r1.x3, M.r2.x3, M.r3.x3, M.r4.x3, M.r5.x3, M.r6.x3, M.r7.x3, M.r8.x3⟩,
   ⟨M.r0.x4, M.r1.x4, M.r2.x4, M.r3.x4, M.r4.x4, M.r5.x4, M.r6.x4, M.r7.x4, M.r8.x4⟩,
   ⟨M.r0.x5, M.r1.x5, M.r2.x5, M.r3.x5, M.r4.x5, M.r5.x5, M.r6.x5, M.r7.x5, M.r8.x5⟩,
   ⟨M.r0.x6, M.r1.x6, M.r2.x6, M.r3.x6, M.r4.x6, M.r5.x6, M.r6.x6, M.r7.x6, M.r8.x6⟩,
   ⟨M.r0.x7, M.r1.x7, M.r2.x7, M.r3.x7, M.r4.x7, M.r5.x7, M.r6.x7, M.r7.x7, M.r8.x7⟩,
   ⟨M.r0.x8, M.r1.x8, M.r2.x8, M.r3.x8, M.r4.x8, M.r5.x8, M.r6.x8, M.r7.x8, M.r8.x8⟩⟩

def NMat9.mul (A B : NMat9) : NMat9 :=
  let Bt := B.transpose
  ⟨⟨A.r0.dot Bt.r0, A.r0.dot Bt.r1, A.r0.dot Bt.r2, A.r0.dot Bt.r3, A.r0.dot Bt.r4,
    A.r0.dot Bt.r5, A.r0.dot Bt.r6, A.r0.dot Bt.r7, A.r0.dot Bt.r8⟩,
   ⟨A.r1.dot Bt.r0, A.r1.dot Bt.r1, A.r1.dot Bt.r2, A.r1.dot Bt.r3, A.r1.dot Bt.r4,
    A.r1.dot Bt.r5, A.r1.dot Bt.r6, A.r1.dot Bt.r7, A.r1.dot Bt.r8⟩,
   ⟨A.r2.dot Bt.r0, A.r2.dot Bt.r1, A.r2.dot Bt.r2, A.r2.dot Bt.r3, A.r2.dot Bt.r4,
    A.r2.dot Bt.r5, A.r2.dot Bt.r6, A.r2.dot Bt.r7, A.r2.dot Bt.r8⟩,
   ⟨A.r3.dot Bt.r0, A.r3.dot Bt.r1, A.r3.dot Bt.r2, A.r3.dot Bt.r3, A.r3.dot Bt.r4,
    A.r3.dot Bt.r5, A.r3.dot Bt.r6, A.r3.dot Bt.r7, A.r3.dot Bt.r8⟩,
   ⟨A.r4.dot Bt.r0, A.r4.dot Bt.r1, A.r4.dot Bt.r2, A.r4.dot Bt.r3, A.r4.dot Bt.r4,
    A.r4.dot Bt.r5, A.r4.dot Bt.r6, A.r4.dot Bt.r7, A.r4.dot Bt.r8⟩,
   ⟨A.r5.dot Bt.r0, A.r5.dot Bt.r1, A.r5.dot Bt.r2, A.r5.dot Bt.r3, A.r5.dot Bt.r4,
    A.r5.dot Bt.r5, A.r5.dot Bt.r6, A.r5.dot Bt.r7, A.r5.dot Bt.r8⟩,
   ⟨A.r6.dot Bt.r0, A.r6.dot Bt.r1, A.r6.dot Bt.r2, A.r6.dot Bt.r3, A.r6.dot Bt.r4,
    A.r6.dot Bt.r5, A.r6.dot Bt.r6, A.r6.dot Bt.r7, A.r6.dot Bt.r8⟩,
   ⟨A.r7.dot Bt.r0, A.r7.dot Bt.r1, A.r7.dot Bt.r2, A.r7.dot Bt.r3, A.r7.dot Bt.r4,
    A.r7.dot Bt.r5, A.r7.dot Bt.r6, A.r7.dot Bt.r7, A.r7.dot Bt.r8⟩,
   ⟨A.r8.dot Bt.r0, A.r8.dot Bt.r1, A.r8.dot Bt.r2, A.r8.dot Bt.r3, A.r8.dot Bt.r4,
    A.r8.dot Bt.r5, A.r8.dot Bt.r6, A.r8.dot Bt.r7, A.r8.dot Bt.r8⟩⟩

def SMat9.norm (M : SMat9) : SMat9 := ⟨M.p.sub M.m, M.m.sub M.p⟩

def SMat9.eqv (A B : SMat9) : Bool := (A.p.add B.m).beq (A.m.add B.p)

def SMat9.mulVec (M : SMat9) (v : SVec9) : SVec9 :=
  ⟨(M.p.mulVec v.p).add (M.m.mulVec v.m), (M.p.mulVec v.m).add (M.m.mulVec v.p)⟩

def SMat9.transpose (M : SMat9) : SMat9 := ⟨M.p.transpose, M.m.transpose⟩

def SMat9.mul (A B : SMat9) : SMat9 :=
  (SMat9.mk ((A.p.mul B.p).add (A.m.mul B.m)) ((A.p.mul B.m).add (A.m.mul B.p))).norm

def SMat9.eye : SMat9 :=
  ⟨⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩⟩,
   NMat9.zero⟩

def SMat9.Q_UA7_M : SMat9 :=
  ⟨⟨⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 2, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 2, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 2, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 2, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 2, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 2, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 2⟩⟩,
   ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 1, 0, 1, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 1, 0, 1, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 1, 0, 1, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 1, 0, 1, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 1, 0, 1⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩⟩⟩

def SMat9.pow (A : SMat9) : Nat → SMat9
  | 0 => SMat9.eye
  | n + 1 => A.mul (A.pow n)

/-! ### 2. `O(log n)` Balanced Binary Trie (`BTree`) via pure `Nat` primitives -/

/-- Balanced binary trie for `O(log n)` kernel lookup by positive binary bits. -/
inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α

/-- Positive-key (`n ≥ 1`) LSB-routed lookup using pure `Nat` primitives. -/
def BTree.getPos {α : Type} : BTree α → Nat → Option α
  | .leaf, _ => none
  | .node v l r, n =>
    match Nat.ble n 1 with
    | true => some v
    | false =>
      match Nat.beq (Nat.mod n 2) 0 with
      | true => l.getPos (Nat.div n 2)
      | false => r.getPos (Nat.div n 2)

/-- 0-based lookup into a `BTree` keyed at `idx + 1`. -/
def BTree.get {α : Type} (t : BTree α) (idx : Nat) : Option α := t.getPos (Nat.add idx 1)

/-- Canonical preorder traversal of all elements stored in `t`. -/
def BTree.toList {α : Type} : BTree α → List α
  | .leaf => []
  | .node v l r => v :: (l.toList ++ r.toList)

/-! ### 3. Pure-`Nat` Compact Farkas Certificates & Checkers -/

/-- Compact exact positive-integer Farkas certificate `(D, terms)`. -/
inductive FarkasCert where
  /-- Single-wall certificate with `D = 1, terms = [(idx, 1)]`. -/
  | wall (idx : Nat) : FarkasCert
  /-- Single-term certificate with `terms = [(idx, w)]`. -/
  | one (D : Nat) (idx : Nat) (w : Nat) : FarkasCert
  /-- General multi-term certificate `(D, terms)`. -/
  | many (D : Nat) (terms : List (Nat × Nat)) : FarkasCert

/-- Accumulate `∑ (idx, w) ∈ terms, w • tree[idx]`, checking `0 < w` and lookup success. -/
def sumTermsV (tree : BTree SVec9) : List (Nat × Nat) → Option SVec9
  | [] => some SVec9.zero
  | (idx, w) :: rest =>
    match Nat.blt 0 w with
    | false => none
    | true =>
      match tree.get idx, sumTermsV tree rest with
      | some a, some acc => some (acc.add (a.smul w))
      | _, _ => none

/-- Check Farkas residual `c`: either `c = 0` (when `allowZero`), or `B(c,c) ≤ 0 ∧ c · qPX < 0`
where `qPX = Q_UA7 * pX`. Pure `Nat` primitives throughout. -/
def checkResidualV (c qPX : SVec9) (allowZero : Bool) : Bool :=
  match c.isZero with
  | true => allowZero
  | false => c.QLeZero && c.dotLtZero qPX

/-- Verify a single `FarkasCert` proving `∀ x ∈ D_cone pX srcTree, B_R x b < 0`. -/
def checkImpCert (srcTree : BTree SVec9) (b qPX : SVec9) : FarkasCert → Bool
  | .wall idx =>
    match srcTree.get idx with
    | some a => checkResidualV (b.sub a) qPX true
    | none => false
  | .one D idx w =>
    match Nat.blt 0 D && Nat.blt 0 w with
    | false => false
    | true =>
      match srcTree.get idx with
      | some a => checkResidualV ((b.smul D).sub (a.smul w)) qPX true
      | none => false
  | .many D terms =>
    match Nat.blt 0 D with
    | false => false
    | true =>
      match sumTermsV srcTree terms with
      | some s => checkResidualV ((b.smul D).sub s) qPX (!terms.isEmpty)
      | none => false

/-- Simultaneous linear traversal over target walls and their matching Farkas certificates. -/
def checkImpZip (srcTree : BTree SVec9) (Mpb : SMat9) (qPX : SVec9) :
    List SVec9 → List FarkasCert → Bool
  | [], [] => true
  | a :: restA, c :: restC =>
    checkImpCert srcTree (Mpb.mulVec a) qPX c && checkImpZip srcTree Mpb qPX restA restC
  | _, _ => false

def checkBaseIn (tree : BTree SVec9) (v0 : SVec9) : Bool :=
  tree.toList.all fun a => v0.BLtZero a

def checkBaseOut (tree : BTree SVec9) (pX : SVec9) : Bool :=
  tree.toList.any fun a => pX.BGtZero a

/-- Fast `BTree`-based disjointness check for a single `k` (`qPX = Q_UA7 * pX`). -/
def checkDisjCert (tree : BTree SVec9) (Xk : SMat9) (qPX : SVec9)
    (D1 D2 : Nat) (lams mus : List (Nat × Nat)) : Bool :=
  Nat.blt 0 D1 && Nat.blt 0 D2 && (!lams.isEmpty || !mus.isEmpty) &&
  match sumTermsV tree lams, sumTermsV tree mus with
  | some s1, some s2 =>
    let c := ((s1.smul D2).add ((Xk.mulVec s2).smul D1)).neg
    checkResidualV c qPX true
  | _, _ => false

/-- Fast pure-`Nat` single-wall Eichler escape check for rotation `k₀ < ordX`.
Takes precomputed `w1 = B(pX, v) • u - B(pX, u) • v` and `w2 = (h * (-B(pX, u))) • u`. -/
def checkEscapeAt (X : SMat9) (ordX : Nat) (pX w1 w2 : SVec9) (N₀ : Nat)
    (tree : BTree SVec9) (k₀ idx : Nat) : Bool :=
  match tree.get idx with
  | none => false
  | some a =>
    let Xinv := X.pow (Nat.mod (Nat.sub ordX k₀) ordX)
    let c2 := (Xinv.mulVec w2).Bpair a
    let c1 := (Xinv.mulVec w1).Bpair a
    let c0 := (Xinv.mulVec pX).Bpair a
    let n2 := Nat.mul N₀ N₀
    Nat.blt c2.2 c2.1 &&
    Nat.blt (Nat.add (Nat.add (Nat.mul c2.2 n2) (Nat.mul c1.2 N₀)) c0.2)
            (Nat.add (Nat.add (Nat.mul c2.1 n2) (Nat.mul c1.1 N₀)) c0.1) &&
    Nat.ble (Nat.add (Nat.mul (Nat.mul 2 c2.2) N₀) c1.2)
            (Nat.add (Nat.mul (Nat.mul 2 c2.1) N₀) c1.1)

/-- Check Eichler escape for every `k₀ ∈ {0, ..., ordX - 1}` using witness indices `idxs`. -/
def checkEscapeAll (X : SMat9) (ordX : Nat) (pX w1 w2 : SVec9) (N₀ : Nat)
    (tree : BTree SVec9) (idxs : List Nat) : Bool :=
  Nat.beq idxs.length ordX &&
  ((List.range ordX).all fun k₀ => checkEscapeAt X ordX pX w1 w2 N₀ tree k₀ (idxs.getD k₀ 0))

end HGM.Lorentzian.PolyhedralCertFast
