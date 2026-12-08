import HGM.Lorentzian.Polyhedral.CertCore

/-!
# Zero-Mathlib Pure-`Nat` GMP-SIMD Kernel Core for `A1.1.1.3.5_B2.30` Poincaré Dirichlet Certificate

Extends `HGM.Lorentzian.PolyhedralCertCore` (`NVec9`, `SVec9`, `NMat9`, `SMat9`, `BTree`) with
100% pure-`Nat` GMP-SIMD bit-parallel checkers for the active-only `D_2`-symmetric Poincaré
Dirichlet polyhedron certificate of `A1.1.1.3.5_B2.30`:
- `1,093` `D_2`-orbit reps expanding to `4,372` active facets (height-ordered DAG + strict-lex injectivity);
- `4,778,596` `genuine_reps` dot products verified via bit-parallel `B64` GMP-SIMD (`4` `Nat.mul`s per rep);
- `4,777,503` `D_2`-rep side-pairing implications (`99.895%` via 19-slope linear tangent GMP-SIMD +
  `B128` packed `PVec` causal-Farkas / `exist` / exact cap);
- `2,389,000` `D_2` ridge pairs (`99.996%` non-posDef via 21-ratio AM-GM GMP-SIMD + `B128` packed `PVec`
  KKT / Farkas third-wall forcing);
- `9,062` `D_2` single-winding `d = 1` cycles (`9,045` triangles via `B64` packed `9×9` matrix multiply +
  `17` orthogonal quads) + `100%` `D_2`-coverage of all `13,612 × 2` canonical oriented genuine ridges.

Every checker executes exclusively via Lean 4's native C++ GMP `Nat` primitives (`Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor`, `Nat.shiftLeft`, `Nat.beq`, `Nat.ble`,
`Nat.blt`) with zero `Int`, zero typeclass dispatch, and zero Mathlib imports.
-/

open HGM.Lorentzian.PolyhedralCertFast

namespace HGM.Lorentzian.PolyhedralCertFast

/-! ### 1. Pure-`Nat` Vector Extensions (`SVec9`) -/

/-- Check `a · b = 0` in pure `Nat`. -/
def SVec9.dotEqZero (a b : SVec9) : Bool :=
  Nat.beq (Nat.add (a.p.dot b.p) (a.m.dot b.m)) (Nat.add (a.p.dot b.m) (a.m.dot b.p))

/-- Check `B_Z(c, c) ≥ 0` (`½ B_Z(c, c) ≥ 0`) in pure `Nat`. -/
def SVec9.QGeZero (c : SVec9) : Bool :=
  Nat.ble (Nat.add (Nat.add c.p.Qneg c.m.Qneg) (c.p.Bpos c.m))
          (Nat.add (Nat.add c.p.Qpos c.m.Qpos) (c.p.Bneg c.m))

/-- Signed scalar multiplication `(if pos then c else -c) • v` in pure `Nat`. -/
def SVec9.signedSmul (pos : Bool) (c : Nat) (v : SVec9) : SVec9 :=
  match pos with
  | true => v.smul c
  | false => (v.smul c).neg

/-- Signed integer comparison `ap - am < bp - bm` in pure `Nat`. -/
def intLt (ap am bp bm : Nat) : Bool :=
  Nat.blt (Nat.add ap bm) (Nat.add am bp)

/-- Signed integer equality `ap - am = bp - bm` in pure `Nat`. -/
def intEq (ap am bp bm : Nat) : Bool :=
  Nat.beq (Nat.add ap bm) (Nat.add am bp)

/-- Strict lexicographic order on signed 9D vectors `a.toFin9 < b.toFin9`. -/
def SVec9.lexLt (a b : SVec9) : Bool :=
  if intLt a.p.x0 a.m.x0 b.p.x0 b.m.x0 then true else if !intEq a.p.x0 a.m.x0 b.p.x0 b.m.x0 then false else
  if intLt a.p.x1 a.m.x1 b.p.x1 b.m.x1 then true else if !intEq a.p.x1 a.m.x1 b.p.x1 b.m.x1 then false else
  if intLt a.p.x2 a.m.x2 b.p.x2 b.m.x2 then true else if !intEq a.p.x2 a.m.x2 b.p.x2 b.m.x2 then false else
  if intLt a.p.x3 a.m.x3 b.p.x3 b.m.x3 then true else if !intEq a.p.x3 a.m.x3 b.p.x3 b.m.x3 then false else
  if intLt a.p.x4 a.m.x4 b.p.x4 b.m.x4 then true else if !intEq a.p.x4 a.m.x4 b.p.x4 b.m.x4 then false else
  if intLt a.p.x5 a.m.x5 b.p.x5 b.m.x5 then true else if !intEq a.p.x5 a.m.x5 b.p.x5 b.m.x5 then false else
  if intLt a.p.x6 a.m.x6 b.p.x6 b.m.x6 then true else if !intEq a.p.x6 a.m.x6 b.p.x6 b.m.x6 then false else
  if intLt a.p.x7 a.m.x7 b.p.x7 b.m.x7 then true else if !intEq a.p.x7 a.m.x7 b.p.x7 b.m.x7 then false else
  intLt a.p.x8 a.m.x8 b.p.x8 b.m.x8

/-- Check all 9 coordinates of `v : NVec9` are `< bound`. -/
def NVec9.ltBound (v : NVec9) (bound : Nat) : Bool :=
  Nat.blt v.x0 bound && Nat.blt v.x1 bound && Nat.blt v.x2 bound &&
  Nat.blt v.x3 bound && Nat.blt v.x4 bound && Nat.blt v.x5 bound &&
  Nat.blt v.x6 bound && Nat.blt v.x7 bound && Nat.blt v.x8 bound

/-- Check all 18 nonnegative components of `v : SVec9` are `< bound`. -/
def SVec9.ltBound (v : SVec9) (bound : Nat) : Bool :=
  v.p.ltBound bound && v.m.ltBound bound

/-- Check all 81 coordinates of `M : NMat9` are `< bound`. -/
def NMat9.ltBound (M : NMat9) (bound : Nat) : Bool :=
  M.r0.ltBound bound && M.r1.ltBound bound && M.r2.ltBound bound &&
  M.r3.ltBound bound && M.r4.ltBound bound && M.r5.ltBound bound &&
  M.r6.ltBound bound && M.r7.ltBound bound && M.r8.ltBound bound

/-- Check all 162 nonnegative components of `M : SMat9` are `< bound`. -/
def SMat9.ltBound (M : SMat9) (bound : Nat) : Bool :=
  M.p.ltBound bound && M.m.ltBound bound

end HGM.Lorentzian.PolyhedralCertFast

namespace HGM.Lorentzian.PoincareCertFast

/-! ### 2. Pure-`Nat` GMP-SIMD Constants, Bounds & Bit-Parallel Packing -/

def B16 : Nat := 65536
def B24 : Nat := 16777216
def B42 : Nat := Nat.shiftLeft 1 42
def B63 : Nat := Nat.shiftLeft 1 63
def B64 : Nat := Nat.shiftLeft 1 64
def B64M1 : Nat := Nat.sub B64 1
def B128 : Nat := Nat.shiftLeft 1 128
def B8_128 : Nat := Nat.shiftLeft 1 1024

/-- Pack `v : NVec9` into 9 `64`-bit slots (`∑_{c=0}^8 v_c * 2^{64*c}`). -/
def packNVec64 (v : NVec9) : Nat :=
  Nat.add v.x0 (Nat.shiftLeft
  (Nat.add v.x1 (Nat.shiftLeft
  (Nat.add v.x2 (Nat.shiftLeft
  (Nat.add v.x3 (Nat.shiftLeft
  (Nat.add v.x4 (Nat.shiftLeft
  (Nat.add v.x5 (Nat.shiftLeft
  (Nat.add v.x6 (Nat.shiftLeft
  (Nat.add v.x7 (Nat.shiftLeft v.x8 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)

/-- Pack `v : NVec9` REVERSED into 9 `64`-bit slots (`∑_{c=0}^8 v_{8-c} * 2^{64*c}`). -/
def packNVec64Rev (v : NVec9) : Nat :=
  Nat.add v.x8 (Nat.shiftLeft
  (Nat.add v.x7 (Nat.shiftLeft
  (Nat.add v.x6 (Nat.shiftLeft
  (Nat.add v.x5 (Nat.shiftLeft
  (Nat.add v.x4 (Nat.shiftLeft
  (Nat.add v.x3 (Nat.shiftLeft
  (Nat.add v.x2 (Nat.shiftLeft
  (Nat.add v.x1 (Nat.shiftLeft v.x0 64)) 64)) 64)) 64)) 64)) 64)) 64)) 64)

/-- Pack `v : NVec9` into 9 `128`-bit slots (`∑_{c=0}^8 v_c * 2^{128*c}`). -/
def packNVec128 (v : NVec9) : Nat :=
  Nat.add v.x0 (Nat.shiftLeft
  (Nat.add v.x1 (Nat.shiftLeft
  (Nat.add v.x2 (Nat.shiftLeft
  (Nat.add v.x3 (Nat.shiftLeft
  (Nat.add v.x4 (Nat.shiftLeft
  (Nat.add v.x5 (Nat.shiftLeft
  (Nat.add v.x6 (Nat.shiftLeft
  (Nat.add v.x7 (Nat.shiftLeft v.x8 128)) 128)) 128)) 128)) 128)) 128)) 128)) 128)

/-- Pack `v : NVec9` REVERSED into 9 `128`-bit slots (`∑_{c=0}^8 v_{8-c} * 2^{128*c}`). -/
def packNVec128Rev (v : NVec9) : Nat :=
  Nat.add v.x8 (Nat.shiftLeft
  (Nat.add v.x7 (Nat.shiftLeft
  (Nat.add v.x6 (Nat.shiftLeft
  (Nat.add v.x5 (Nat.shiftLeft
  (Nat.add v.x4 (Nat.shiftLeft
  (Nat.add v.x3 (Nat.shiftLeft
  (Nat.add v.x2 (Nat.shiftLeft
  (Nat.add v.x1 (Nat.shiftLeft v.x0 128)) 128)) 128)) 128)) 128)) 128)) 128)) 128)

/-- Unpack 9 `128`-bit slots back into an `NVec9`. -/
def unpackNVec128 (x : Nat) : NVec9 :=
  let x0 := Nat.mod x B128; let q1 := Nat.div x B128
  let x1 := Nat.mod q1 B128; let q2 := Nat.div q1 B128
  let x2 := Nat.mod q2 B128; let q3 := Nat.div q2 B128
  let x3 := Nat.mod q3 B128; let q4 := Nat.div q3 B128
  let x4 := Nat.mod q4 B128; let q5 := Nat.div q4 B128
  let x5 := Nat.mod q5 B128; let q6 := Nat.div q5 B128
  let x6 := Nat.mod q6 B128; let q7 := Nat.div q6 B128
  let x7 := Nat.mod q7 B128; let q8 := Nat.div q7 B128
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, Nat.mod q8 B128⟩

/-- Packed `128`-bit-slot signed 9D vector `(p, m)` for O(1) sparse linear combinations. -/
abbrev PVec := Nat × Nat

def packSVec128 (v : SVec9) : PVec := (packNVec128 v.p, packNVec128 v.m)
def packSVec128Rev (v : SVec9) : PVec := (packNVec128Rev v.p, packNVec128Rev v.m)
def unpackSVec128 (v : PVec) : SVec9 := ⟨unpackNVec128 v.1, unpackNVec128 v.2⟩

def PVec.add (a b : PVec) : PVec := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def PVec.sub (a b : PVec) : PVec := (Nat.add a.1 b.2, Nat.add a.2 b.1)
def PVec.smul (c : Nat) (v : PVec) : PVec := (Nat.mul c v.1, Nat.mul c v.2)
def PVec.signedSmul (pos : Bool) (c : Nat) (v : PVec) : PVec :=
  match pos with
  | true => (Nat.mul c v.1, Nat.mul c v.2)
  | false => (Nat.mul c v.2, Nat.mul c v.1)
def PVec.isZero (v : PVec) : Bool := Nat.beq v.1 v.2
def PVec.dotPairRev (a bRev : PVec) : Nat × Nat :=
  (Nat.mod (Nat.div (Nat.add (Nat.mul a.1 bRev.1) (Nat.mul a.2 bRev.2)) B8_128) B128,
   Nat.mod (Nat.div (Nat.add (Nat.mul a.1 bRev.2) (Nat.mul a.2 bRev.1)) B8_128) B128)
def PVec.dotEqZeroRev (a bRev : PVec) : Bool :=
  let pr := PVec.dotPairRev a bRev
  Nat.beq pr.1 pr.2
def PVec.dotLtZeroRev (a bRev : PVec) : Bool :=
  let pr := PVec.dotPairRev a bRev
  Nat.blt pr.1 pr.2

/-- Balanced binary divide-and-conquer packing:
`packShiftRange bitStride f fuel start count = ∑_{j=0}^{count-1} f (start + j) * 2^{bitStride * j}`. -/
def packShiftRange (bitStride : Nat) (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, start, 1 => f start
  | fuel + 1, start, count =>
    let half := Nat.div count 2
    let lo := packShiftRange bitStride f fuel start half
    let hi := packShiftRange bitStride f fuel (Nat.add start half) (Nat.sub count half)
    Nat.add lo (Nat.shiftLeft hi (Nat.mul bitStride half))

/-- Repeated constant packing: `repShiftFuel x bitStride fuel count = ∑_{j=0}^{count-1} x * 2^{bitStride * j}`. -/
def repShiftFuel (x bitStride : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => x
  | fuel + 1, count =>
    let half := Nat.div count 2
    let rem := Nat.sub count half
    let a := repShiftFuel x bitStride fuel half
    let b := match Nat.beq half rem with
      | true => a
      | false => repShiftFuel x bitStride fuel rem
    Nat.add a (Nat.shiftLeft b (Nat.mul bitStride half))

/-- `N = 4372` GMP-SIMD bit masks (base `2^64`, stride `17` slots = `1088` bits, dot slot at offset `512`). -/
def oneMask4372 : Nat := Nat.shiftLeft (repShiftFuel 1 1088 15 4372) 512
def slotMask4372 : Nat := Nat.shiftLeft (repShiftFuel B64M1 1088 15 4372) 512
def highMask4372 : Nat := Nat.shiftLeft oneMask4372 63

/-- Single-wall bit `2^{1088*j + 512}` (low bit of dot slot `j`). -/
def lowBit4372 (j : Nat) : Nat := Nat.shiftLeft 1 (Nat.add 512 (Nat.mul 1088 j))

/-- Single-wall check bit `2^{1088*j + 575}` (sign bit 63 of dot slot `j`). -/
def highBit4372 (j : Nat) : Nat := Nat.shiftLeft 1 (Nat.add 575 (Nat.mul 1088 j))

/-- Packed `B64` `9×9` matrix multiplication (`4` `Nat.mul`s + `2` `Nat.land`s + `1` `Nat.beq`)!
Row `i` occupies `153` `64`-bit slots (`9792` bits); col `j` occupies `17` `64`-bit slots (`1088` bits);
entry `(i, j)` of `A * B` lands at bit offset `9792 * i + 1088 * j + 512`! -/
def packNMatRow64 (M : NMat9) : Nat :=
  Nat.add (packNVec64 M.r0) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r1) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r2) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r3) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r4) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r5) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r6) (Nat.shiftLeft
  (Nat.add (packNVec64 M.r7) (Nat.shiftLeft (packNVec64 M.r8) 9792))
    9792)) 9792)) 9792)) 9792)) 9792)) 9792)) 9792)

def packNMatCol64Rev (M : NMat9) : Nat :=
  let Mt := M.transpose
  Nat.add (packNVec64Rev Mt.r0) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r1) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r2) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r3) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r4) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r5) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r6) (Nat.shiftLeft
  (Nat.add (packNVec64Rev Mt.r7) (Nat.shiftLeft (packNVec64Rev Mt.r8) 1088))
    1088)) 1088)) 1088)) 1088)) 1088)) 1088)) 1088)

def packNVecOut64 (v : NVec9) : Nat :=
  Nat.add v.x0 (Nat.shiftLeft
  (Nat.add v.x1 (Nat.shiftLeft
  (Nat.add v.x2 (Nat.shiftLeft
  (Nat.add v.x3 (Nat.shiftLeft
  (Nat.add v.x4 (Nat.shiftLeft
  (Nat.add v.x5 (Nat.shiftLeft
  (Nat.add v.x6 (Nat.shiftLeft
  (Nat.add v.x7 (Nat.shiftLeft v.x8 1088)) 1088)) 1088)) 1088)) 1088)) 1088)) 1088)) 1088)

def packNMatOut64 (M : NMat9) : Nat :=
  Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r0) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r1) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r2) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r3) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r4) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r5) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r6) (Nat.shiftLeft
    (Nat.add (packNVecOut64 M.r7) (Nat.shiftLeft (packNVecOut64 M.r8) 9792))
      9792)) 9792)) 9792)) 9792)) 9792)) 9792)) 9792)) 512

def matMask64 : Nat :=
  Nat.shiftLeft (repShiftFuel (repShiftFuel B64M1 1088 6 9) 9792 6 9) 512

/-- Check `A * B = C` in `4` `Nat.mul`s (requires all entries of `A, B, C` `< 2^24`). -/
def checkMatMulEq64 (A B C : SMat9) : Bool :=
  A.ltBound B24 && B.ltBound B24 && C.ltBound B24 &&
  let ap := packNMatRow64 A.p; let am := packNMatRow64 A.m
  let bp := packNMatCol64Rev B.p; let bm := packNMatCol64Rev B.m
  let P := Nat.land (Nat.add (Nat.mul ap bp) (Nat.mul am bm)) matMask64
  let N := Nat.land (Nat.add (Nat.mul ap bm) (Nat.mul am bp)) matMask64
  Nat.beq (Nat.add P (packNMatOut64 C.m)) (Nat.add N (packNMatOut64 C.p))

/-! ### 3. `D_2` Index & Fast Rank-1 `J`-Multiplication Helpers -/

/-- Pure-`Nat` XOR on `2`-bit `D_2` indices `{0, 1, 2, 3}`. -/
def xor2Bit (a b : Nat) : Nat :=
  match a, b with
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- `D_2`-conjugation action on `4`-block facet indices `0 .. 4371` (`idx ↦ idx ^^^ m`). -/
def d2ActIdx (m idx : Nat) : Nat :=
  Nat.add (Nat.mul 4 (Nat.div idx 4)) (xor2Bit m (Nat.mod idx 4))

/-- Matrix for `D_2` element `m ∈ {0, 1, 2, 3}` (`I, J, S, J*S`). -/
def d2Mat (J S JS : SMat9) (m : Nat) : SMat9 :=
  match m with
  | 0 => SMat9.eye
  | 1 => J
  | 2 => S
  | _ => JS

/-- Fast rank-1 row update `r ↦ -r - (r · p) fp` computing one row of `M * J` in 36 `Nat.mul`s. -/
def rowMulJ (p fp r : SVec9) : SVec9 :=
  let pr := r.dotPair p
  let corr :=
    match Nat.ble pr.2 pr.1 with
    | true => (fp.smul (Nat.sub pr.1 pr.2)).neg
    | false => fp.smul (Nat.sub pr.2 pr.1)
  (r.neg.add corr).norm

/-- Fast multiplication `M * J` using `J_{k,j} = -δ_{k,j} - p_k fp_j`. -/
def mulJRightFast (p fp : SVec9) (M : SMat9) : SMat9 :=
  let r0 := rowMulJ p fp ⟨M.p.r0, M.m.r0⟩
  let r1 := rowMulJ p fp ⟨M.p.r1, M.m.r1⟩
  let r2 := rowMulJ p fp ⟨M.p.r2, M.m.r2⟩
  let r3 := rowMulJ p fp ⟨M.p.r3, M.m.r3⟩
  let r4 := rowMulJ p fp ⟨M.p.r4, M.m.r4⟩
  let r5 := rowMulJ p fp ⟨M.p.r5, M.m.r5⟩
  let r6 := rowMulJ p fp ⟨M.p.r6, M.m.r6⟩
  let r7 := rowMulJ p fp ⟨M.p.r7, M.m.r7⟩
  let r8 := rowMulJ p fp ⟨M.p.r8, M.m.r8⟩
  ⟨⟨r0.p, r1.p, r2.p, r3.p, r4.p, r5.p, r6.p, r7.p, r8.p⟩,
   ⟨r0.m, r1.m, r2.m, r3.m, r4.m, r5.m, r6.m, r7.m, r8.m⟩⟩

/-- Conditional right multiplication by `k ∈ {1, J}`. -/
def mulKRightFast (p fp : SVec9) (useJ : Bool) (M : SMat9) : SMat9 :=
  match useJ with
  | false => M
  | true => mulJRightFast p fp M

/-- Pure-`Nat` boolean XOR. -/
def bxor (a b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

/-- Pure-`Nat` membership in a `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys =>
    match Nat.beq x y with
    | true => true
    | false => memNat x ys

/-! ### 4. Checker 1: DAG Membership in `Γ = ⟨J, X⟩`, Facet Consistency, Bounds & Injectivity -/

inductive DagAtom where
  | eye : DagAtom
  | J : DagAtom
  | X : DagAtom
  | Xi : DagAtom
  | fac (idx : Nat) : DagAtom

def evalDagAtoms (X Xi J : SMat9) (allMats : BTree SMat9) (rankTree : BTree Nat)
    (curRank : Nat) (acc : SMat9) : List DagAtom → Option SMat9
  | [] => some acc
  | .eye :: rest => evalDagAtoms X Xi J allMats rankTree curRank acc rest
  | .J :: rest => evalDagAtoms X Xi J allMats rankTree curRank (acc.mul J) rest
  | .X :: rest => evalDagAtoms X Xi J allMats rankTree curRank (acc.mul X) rest
  | .Xi :: rest => evalDagAtoms X Xi J allMats rankTree curRank (acc.mul Xi) rest
  | .fac idx :: rest =>
    match Nat.blt idx 4372 with
    | false => none
    | true =>
      match rankTree.get (Nat.div idx 4), allMats.get idx with
      | some r', some M =>
        match Nat.blt r' curRank with
        | false => none
        | true => evalDagAtoms X Xi J allMats rankTree curRank (acc.mul M) rest
      | _, _ => none

def checkDagSteps (X Xi J : SMat9) (allMats : BTree SMat9) (rankTree : BTree Nat)
    (curRank : Nat) : List (Nat × List DagAtom) → Bool
  | [] => true
  | (k, atoms) :: rest =>
    match rankTree.get k, allMats.get (Nat.mul 4 k) with
    | some rk, some targetM =>
      match Nat.beq rk curRank with
      | false => false
      | true =>
        match evalDagAtoms X Xi J allMats rankTree curRank SMat9.eye atoms with
        | some M =>
          match M.eqv targetM with
          | false => false
          | true => checkDagSteps X Xi J allMats rankTree (Nat.add curRank 1) rest
        | none => false
    | _, _ => false

def checkBijectionRange (n : Nat) (fwdTree invTree : BTree Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, count + 1 =>
    match fwdTree.get i with
    | some pos =>
      match Nat.blt pos n with
      | false => false
      | true =>
        match invTree.get pos with
        | some i' =>
          match Nat.beq i' i with
          | false => false
          | true => checkBijectionRange n fwdTree invTree (Nat.add i 1) count
        | none => false
    | none => false

/-- Verify one `D_2`-orbit rep `k` and its `4`-block `4*k + m` (`m = 0,1,2,3`), including
strict coordinate bounds `< 2^16` (for zero-carry GMP-SIMD soundness!). -/
def checkFacetRep (J S JS : SMat9) (p fp xi : SVec9)
    (allMats : BTree SMat9) (ptTree rTree rfTree : BTree SVec9)
    (negPpairTree normTree : BTree Nat) (invTree : BTree (Nat × Bool)) (k : Nat) : Bool :=
  match allMats.get (Nat.mul 4 k), invTree.get (Nat.mul 4 k) with
  | some g0, some (inv0, invK0) =>
    let checkOne (m : Nat) : Bool :=
      let i := Nat.add (Nat.mul 4 k) m
      let d := d2Mat J S JS m
      match allMats.get i, ptTree.get i, rTree.get i, rfTree.get i,
            negPpairTree.get i, normTree.get i, invTree.get i with
      | some M, some pt, some r, some rf, some npp, some nm, some (invI, invK) =>
        let pr := fp.dotPair pt
        let invOk :=
          match m with
          | 0 =>
            Nat.blt invI 4372 &&
            (match allMats.get invI with
             | some M' => checkMatMulEq64 M M' (if invK then J else SMat9.eye)
             | none => false)
          | _ => Nat.beq invI (d2ActIdx m inv0) && (invK == invK0)
        let conjOk :=
          match m with
          | 0 => true
          | _ => checkMatMulEq64 d (g0.mul d) M
        M.ltBound B16 && pt.ltBound B16 && r.ltBound B16 && rf.ltBound B16 &&
        Nat.blt 2 npp && Nat.blt npp B16 && Nat.blt nm B16 &&
        conjOk &&
        pt.eqv (M.mulVec p) &&
        r.eqv (pt.sub p) &&
        rf.eqv (SMat9.Q_UA7_M.mulVec r) &&
        Nat.beq (Nat.add pr.1 npp) pr.2 &&
        Nat.beq nm (Nat.mul 2 (Nat.sub npp 2)) &&
        rf.dotLtZero xi &&
        invOk
      | _, _, _, _, _, _, _ => false
    checkOne 0 && checkOne 1 && checkOne 2 && checkOne 3
  | _, _ => false

def checkFacetsRange (J S JS : SMat9) (p fp xi : SVec9)
    (allMats : BTree SMat9) (ptTree rTree rfTree : BTree SVec9)
    (negPpairTree normTree : BTree Nat) (invTree : BTree (Nat × Bool)) : Nat → Nat → Bool
  | _, 0 => true
  | k, count + 1 =>
    match checkFacetRep J S JS p fp xi allMats ptTree rTree rfTree negPpairTree normTree invTree k with
    | false => false
    | true =>
      checkFacetsRange J S JS p fp xi allMats ptTree rTree rfTree negPpairTree normTree invTree
        (Nat.add k 1) count

def checkPtsStrictInc (ptTree : BTree SVec9) : List Nat → Bool
  | [] => true
  | [_] => true
  | i :: j :: rest =>
    match ptTree.get i, ptTree.get j with
    | some pi, some pj =>
      match pi.lexLt pj with
      | false => false
      | true => checkPtsStrictInc ptTree (j :: rest)
    | _, _ => false

/-- Shardable strict lexicographic increase check on `sortedTree`: verifies
`ptTree[sortedTree[pos]] < ptTree[sortedTree[pos+1]]` for `pos ∈ [start, start + count)`. -/
def checkPtsStrictIncRange (ptTree : BTree SVec9) (sortedTree : BTree Nat) : Nat → Nat → Bool
  | _, 0 => true
  | pos, count + 1 =>
    match sortedTree.get pos, sortedTree.get (Nat.add pos 1) with
    | some i, some j =>
      match ptTree.get i, ptTree.get j with
      | some pi, some pj =>
        match pi.lexLt pj with
        | false => false
        | true => checkPtsStrictIncRange ptTree sortedTree (Nat.add pos 1) count
      | _, _ => false
    | _, _ => false

def checkNatListSync (tree : BTree Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: rest =>
    match tree.get i with
    | some xt =>
      match Nat.beq x xt with
      | false => false
      | true => checkNatListSync tree (Nat.add i 1) rest
    | none => false

/-! ### 5. Checker 2: GMP-SIMD Genuine Facet Witnesses (`4,778,596` Dot Products in ~5.5s!) -/

/-- Pack all `4,372` `rfTree[j]` into `(rfP, rfM)` in base `2^64`, stride `1088` bits. -/
def packTree64 (tree : BTree SVec9) : Nat × Nat :=
  (packShiftRange 1088 (fun j => match tree.get j with | some v => packNVec64 v.p | none => 0) 15 0 4372,
   packShiftRange 1088 (fun j => match tree.get j with | some v => packNVec64 v.m | none => 0) 15 0 4372)

/-- Pack all `4,372` scalar `Nat`s into dot-slot offsets `1088*j + 512`. -/
def packNatTree64 (tree : BTree Nat) : Nat :=
  Nat.shiftLeft
    (packShiftRange 1088 (fun j => match tree.get j with | some x => x | none => 0) 15 0 4372) 512

/-- Check one witness `(k, w)` against ALL `4,372` walls simultaneously in `4` `Nat.mul`s! -/
def checkGenuineRepOne (fp : SVec9) (rfTree : BTree SVec9)
    (rfP rfM slotMask oneMask highMask : Nat) (k : Nat) (w : SVec9) : Bool :=
  let target := Nat.mul 4 k
  match Nat.blt k 1093 && w.ltBound B42 && w.BLtZero w && w.dotLtZero fp, rfTree.get target with
  | true, some rfT =>
    match rfT.dotEqZero w with
    | false => false
    | true =>
      let wp := packNVec64Rev w.p
      let wm := packNVec64Rev w.m
      let Pd := Nat.land (Nat.add (Nat.mul rfP wp) (Nat.mul rfM wm)) slotMask
      let Nd := Nat.land (Nat.add (Nat.mul rfP wm) (Nat.mul rfM wp)) slotMask
      let tbit := lowBit4372 target
      let diff := Nat.sub (Nat.add Nd highMask) (Nat.add Pd (Nat.sub oneMask tbit))
      Nat.beq (Nat.land diff highMask) highMask
  | _, _ => false

def checkGenuineRepsLoop (fp : SVec9) (rfTree : BTree SVec9)
    (rfP rfM slotMask oneMask highMask : Nat) : List (Nat × SVec9) → Bool
  | [] => true
  | (k, w) :: rest =>
    match checkGenuineRepOne fp rfTree rfP rfM slotMask oneMask highMask k w with
    | false => false
    | true => checkGenuineRepsLoop fp rfTree rfP rfM slotMask oneMask highMask rest

/-- Top-level GMP-SIMD shard checker for `genuine_reps`. -/
def checkGenuineRepsSIMD (fp : SVec9) (rfTree : BTree SVec9) (shard : List (Nat × SVec9)) : Bool :=
  let rfPM := packTree64 rfTree
  checkGenuineRepsLoop fp rfTree rfPM.1 rfPM.2 slotMask4372 oneMask4372 highMask4372 shard

/-! ### 6. Checker 3: GMP-SIMD Side-Pairing Inclusions (`4,777,503` Implications!) -/

/-- Exact 19 linear tangent slopes `(num, den)` covering `99.895%` of all `4,637,176` 1-wall caps. -/
def capSlopes : List (Nat × Nat) :=
  [(1,4),(1,2),(3,4),(1,1),(3,2),(2,1),(3,1),(4,1),(6,1),(9,1),
   (13,1),(19,1),(28,1),(42,1),(64,1),(96,1),(144,1),(220,1),(340,1)]

/-- Compute the `4,372`-bit mask of targets `j` certified by linear tangent slope `(num, den)`:
`2 * num * den * ar_j ≥ num^2 * aa + 2 * den^2 * negPr_j`. -/
def capSlopeMask (Zp Zm nppPack oneMask highMask negPpi aa num den : Nat) : Nat :=
  let A := Nat.mul 2 (Nat.mul num den)
  let C := Nat.mul 2 (Nat.mul den den)
  let rhsConst := Nat.add (Nat.mul 2 A) (Nat.mul (Nat.mul num num) aa)
  let lhsConst := Nat.add (Nat.mul A negPpi) (Nat.mul 2 C)
  let lhsBase := Nat.add (Nat.mul lhsConst oneMask) highMask
  let rhsBase := Nat.add (Nat.mul A nppPack) (Nat.mul rhsConst oneMask)
  match Nat.ble C A with
  | true =>
    let D := Nat.sub A C
    let lhs := Nat.add (Nat.mul D Zm) lhsBase
    let rhs := Nat.add (Nat.mul D Zp) rhsBase
    Nat.land (Nat.sub lhs rhs) highMask
  | false =>
    let D := Nat.sub C A
    let lhs := Nat.add (Nat.mul D Zp) lhsBase
    let rhs := Nat.add (Nat.mul D Zm) rhsBase
    Nat.land (Nat.sub lhs rhs) highMask

def capSlopesMaskLoop (Zp Zm nppPack oneMask highMask negPpi aa acc : Nat) :
    List (Nat × Nat) → Nat
  | [] => acc
  | (num, den) :: rest =>
    let m := capSlopeMask Zp Zm nppPack oneMask highMask negPpi aa num den
    capSlopesMaskLoop Zp Zm nppPack oneMask highMask negPpi aa (Nat.lor acc m) rest

/-- Non-SIMD side-pairing certificate for target wall `j` at source rep `r = 4*k`. -/
inductive PairCert where
  | exist (t : Nat) : PairCert
  | exactCap : PairCert
  | farkas (D : Nat) (muPos : Bool) (muAbs : Nat) (terms : List (Nat × Nat)) : PairCert

/-- Accumulate `∑ (t, w) * r_t` in `B128` packed `PVec`, verifying `< 32` terms, `0 < w < 2^64`, `t < 4372`. -/
def sumTermsP128 (rTree : BTree SVec9) (fuel : Nat) (acc : PVec) : List (Nat × Nat) → Option PVec
  | [] => some acc
  | (t, w) :: rest =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match Nat.blt t 4372 && Nat.blt 0 w && Nat.blt w B64, rTree.get t with
      | true, some rt =>
        sumTermsP128 rTree fuel' (PVec.add acc (PVec.smul w (packSVec128 rt))) rest
      | _, _ => none

/-- Exact 1-wall cap check for the `4,851` linear-tangent misses. -/
def checkPairCapExact (invPm qj : SVec9) (negPpi aa negPpj : Nat) : Bool :=
  let zp := invPm.dotPair qj
  let zp2 := Nat.add zp.1 2
  match Nat.blt zp2 zp.2 with
  | false => false
  | true =>
    let negPr := Nat.sub zp.2 zp2
    let arPos := Nat.add negPpi negPr
    let arNeg := negPpj
    let linOk := Nat.blt arPos (Nat.add arNeg (Nat.mul 2 negPr))
    let arAbs := if Nat.ble arNeg arPos then Nat.sub arPos arNeg else Nat.sub arNeg arPos
    let quadOk := Nat.ble (Nat.mul (Nat.mul 2 aa) negPr) (Nat.mul arAbs arAbs)
    linOk && quadOk

/-- Check a single explicit `PairCert` at target `j` (`j < 4372`). -/
def checkPairCertOne (p fp : SVec9) (ptTree rTree : BTree SVec9) (negPpairTree : BTree Nat)
    (mr : SMat9) (r_rP : PVec) (invPm : SVec9) (negPpi aa : Nat)
    (j : Nat) (cert : PairCert) : Bool :=
  match Nat.blt j 4372, ptTree.get j with
  | true, some qj =>
    match cert with
    | .exist t =>
      match Nat.blt t 4372, ptTree.get t with
      | true, some pt => (mr.mulVec qj).eqv pt
      | _, _ => false
    | .exactCap =>
      match negPpairTree.get j with
      | some negPpj => checkPairCapExact invPm qj negPpi aa negPpj
      | none => false
    | .farkas D muPos muAbs terms =>
      match Nat.blt 0 D && Nat.blt D B64 && Nat.blt muAbs B64, sumTermsP128 rTree 31 (0, 0) terms with
      | true, some sP =>
        let vTgt := (mr.mulVec qj).sub p
        let vTgtP := packSVec128 vTgt
        let muP := PVec.signedSmul muPos muAbs r_rP
        let cP := PVec.sub (PVec.sub (PVec.smul D vTgtP) muP) sP
        match PVec.isZero cP with
        | true => true
        | false =>
          let cV := unpackSVec128 cP
          cV.QLeZero && cV.dotLtZero fp
      | _, _ => false
  | _, _ => false

/-- Check explicit `certs` and accumulate `certMask = OR_{j ∈ certs} highBit(j)`. -/
def checkPairCertsAccum (p fp : SVec9) (ptTree rTree : BTree SVec9) (negPpairTree : BTree Nat)
    (mr : SMat9) (r_rP : PVec) (invPm : SVec9) (negPpi aa : Nat) (maskAcc : Nat) :
    List (Nat × PairCert) → Option Nat
  | [] => some maskAcc
  | (j, cert) :: rest =>
    match checkPairCertOne p fp ptTree rTree negPpairTree mr r_rP invPm negPpi aa j cert with
    | false => none
    | true =>
      checkPairCertsAccum p fp ptTree rTree negPpairTree mr r_rP invPm negPpi aa
        (Nat.lor maskAcc (highBit4372 j)) rest

/-- Check chunked explicit `PairCert` lists (bounded stack depth ≤ 64 + #chunks). -/
def checkPairCertsChunks (p fp : SVec9) (ptTree rTree : BTree SVec9) (negPpairTree : BTree Nat)
    (mr : SMat9) (r_rP : PVec) (invPm : SVec9) (negPpi aa : Nat) (maskAcc : Nat) :
    List (List (Nat × PairCert)) → Option Nat
  | [] => some maskAcc
  | chunk :: rest =>
    match checkPairCertsAccum p fp ptTree rTree negPpairTree mr r_rP invPm negPpi aa maskAcc chunk with
    | none => none
    | some mask' =>
      checkPairCertsChunks p fp ptTree rTree negPpairTree mr r_rP invPm negPpi aa mask' rest

/-- Check one rep `k` (`r = 4*k`) across ALL `4,372` target facets via GMP-SIMD + chunked explicit certs! -/
def checkPairingOneRepSIMD (p fp : SVec9) (allMats : BTree SMat9) (ptTree rTree : BTree SVec9)
    (negPpairTree normTree : BTree Nat) (invTree : BTree (Nat × Bool))
    (ptsP ptsM nppPack slotMask oneMask highMask : Nat)
    (k : Nat) (certChunks : List (List (Nat × PairCert))) : Bool :=
  let r := Nat.mul 4 k
  match Nat.blt k 1093, allMats.get r, rTree.get r, negPpairTree.get r, normTree.get r, invTree.get r with
  | true, some mr, some r_r, some negPpi, some aa, some (invR, _) =>
    match ptTree.get invR with
    | some invP =>
      let invPm := SMat9.Q_UA7_M.mulVec invP
      let wp := packNVec64Rev invPm.p
      let wm := packNVec64Rev invPm.m
      let Zp := Nat.land (Nat.add (Nat.mul ptsP wp) (Nat.mul ptsM wm)) slotMask
      let Zm := Nat.land (Nat.add (Nat.mul ptsP wm) (Nat.mul ptsM wp)) slotMask
      let prMask := Nat.land (Nat.sub (Nat.add Zm highMask) (Nat.add Zp (Nat.mul 3 oneMask))) highMask
      let linMask := Nat.land (Nat.sub (Nat.add (Nat.add nppPack Zm) highMask)
                               (Nat.add Zp (Nat.mul (Nat.add negPpi 3) oneMask))) highMask
      let quadMask := capSlopesMaskLoop Zp Zm nppPack oneMask highMask negPpi aa 0 capSlopes
      let capMask := Nat.land (Nat.land prMask linMask) quadMask
      match checkPairCertsChunks p fp ptTree rTree negPpairTree mr (packSVec128 r_r) invPm negPpi aa
              (highBit4372 invR) certChunks with
      | some certMask => Nat.beq (Nat.lor capMask certMask) highMask
      | none => false
    | none => false
  | _, _, _, _, _, _ => false

def checkPairingsLoopSIMD (p fp : SVec9) (allMats : BTree SMat9) (ptTree rTree : BTree SVec9)
    (negPpairTree normTree : BTree Nat) (invTree : BTree (Nat × Bool))
    (ptsP ptsM nppPack slotMask oneMask highMask : Nat) :
    List (Nat × List (List (Nat × PairCert))) → Bool
  | [] => true
  | (k, certChunks) :: rest =>
    match checkPairingOneRepSIMD p fp allMats ptTree rTree negPpairTree normTree invTree
            ptsP ptsM nppPack slotMask oneMask highMask k certChunks with
    | false => false
    | true =>
      checkPairingsLoopSIMD p fp allMats ptTree rTree negPpairTree normTree invTree
        ptsP ptsM nppPack slotMask oneMask highMask rest

/-- Top-level GMP-SIMD shard checker for `pairings`. -/
def checkPairingsSIMD (p fp : SVec9) (allMats : BTree SMat9) (ptTree rTree : BTree SVec9)
    (negPpairTree normTree : BTree Nat) (invTree : BTree (Nat × Bool))
    (shard : List (Nat × List (List (Nat × PairCert)))) : Bool :=
  let ptsPM := packTree64 ptTree
  let nppPack := packNatTree64 negPpairTree
  checkPairingsLoopSIMD p fp allMats ptTree rTree negPpairTree normTree invTree
    ptsPM.1 ptsPM.2 nppPack slotMask4372 oneMask4372 highMask4372 shard

/-! ### 7. Checker 4: GMP-SIMD Exhaustive Ridge Classification (`2,389,000` Pairs!) -/

/-- Exact 21 AM-GM ratios `(m, n)` covering `99.996%` of all `2,318,772` non-posDef pairs:
`2 * m * n * (-g_ij) ≥ m^2 * norm_i + n^2 * norm_j`. -/
def ridgeRatios : List (Nat × Nat) :=
  [(1,1),(4,3),(3,4),(2,1),(1,2),(3,1),(1,3),(4,1),(1,4),(6,1),(1,6),
   (9,1),(1,9),(13,1),(1,13),(19,1),(1,19),(28,1),(1,28),(42,1),(1,42)]

def ridgeRatioMask (Gp Gm normPack oneMask highMask norm_i m n : Nat) : Nat :=
  let c2 := Nat.mul 2 (Nat.mul m n)
  let lhs := Nat.add (Nat.mul c2 Gm) highMask
  let rhs := Nat.add (Nat.mul c2 Gp)
              (Nat.add (Nat.mul (Nat.mul (Nat.mul m m) norm_i) oneMask)
                       (Nat.mul (Nat.mul n n) normPack))
  Nat.land (Nat.sub lhs rhs) highMask

def ridgeRatiosMaskLoop (Gp Gm normPack oneMask highMask norm_i acc : Nat) :
    List (Nat × Nat) → Nat
  | [] => acc
  | (m, n) :: rest =>
    let rm := ridgeRatioMask Gp Gm normPack oneMask highMask norm_i m n
    ridgeRatiosMaskLoop Gp Gm normPack oneMask highMask norm_i (Nat.lor acc rm) rest

/-- Explicit ridge certificate for a non-AM-GM pair `(i = 4*k, j > i)`. -/
inductive RidgeCert where
  | genuine : RidgeCert
  | exactNonPd : RidgeCert
  | kkt (cpPos : Bool) (cpAbs : Nat) (m1Pos : Bool) (m1Abs : Nat)
        (m2Pos : Bool) (m2Abs : Nat) (act : List (Nat × Nat)) : RidgeCert
  | farkas (m1Pos : Bool) (m1Abs : Nat) (m2Pos : Bool) (m2Abs : Nat)
           (ext : List (Nat × Nat)) : RidgeCert

def checkKktOrthP128 (rfTree : BTree SVec9) (zP : PVec) : List (Nat × Nat) → Bool
  | [] => true
  | (t, _) :: rest =>
    match Nat.blt t 4372, rfTree.get t with
    | true, some rft =>
      match PVec.dotEqZeroRev zP (packSVec128Rev rft) with
      | false => false
      | true => checkKktOrthP128 rfTree zP rest
    | _, _ => false

def sumExtTermsP128 (rTree : BTree SVec9) (i j fuel : Nat) (acc : PVec) :
    List (Nat × Nat) → Option PVec
  | [] => some acc
  | (t, w) :: rest =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match Nat.blt t 4372 && Nat.blt 0 w && Nat.blt w B64 && !Nat.beq t i && !Nat.beq t j,
            rTree.get t with
      | true, some rt =>
        sumExtTermsP128 rTree i j fuel' (PVec.add acc (PVec.smul w (packSVec128 rt))) rest
      | _, _ => none

/-- Check one chunk of explicit `(j, cert)` for `i = 4*k`, threading `(maskAcc, genJs)`. -/
def checkRidgeCertsAccum (pP fpRev : PVec) (rTree rfTree : BTree SVec9) (normTree : BTree Nat)
    (i : Nat) (r_iP rf_iRev : PVec) (rf_i : SVec9) (norm_i : Nat)
    (maskAcc : Nat) (genJs : List Nat) : List (Nat × RidgeCert) → Option (Nat × List Nat)
  | [] => some (maskAcc, genJs)
  | (j, cert) :: rest =>
    match Nat.blt i j && Nat.blt j 4372, rTree.get j, normTree.get j with
    | true, some r_j, some norm_j =>
      match cert with
      | .genuine =>
        match genJs with
        | jg :: restG =>
          let gp := rf_i.dotPair r_j
          let gAbs := if Nat.ble gp.2 gp.1 then Nat.sub gp.1 gp.2 else Nat.sub gp.2 gp.1
          match Nat.beq jg j && Nat.blt (Nat.mul gAbs gAbs) (Nat.mul norm_i norm_j) with
          | false => none
          | true =>
            checkRidgeCertsAccum pP fpRev rTree rfTree normTree i r_iP rf_iRev rf_i norm_i
              (Nat.lor maskAcc (highBit4372 j)) restG rest
        | [] => none
      | .exactNonPd =>
        let gp := rf_i.dotPair r_j
        let gAbs := if Nat.ble gp.2 gp.1 then Nat.sub gp.1 gp.2 else Nat.sub gp.2 gp.1
        match Nat.ble (Nat.mul norm_i norm_j) (Nat.mul gAbs gAbs) with
        | false => none
        | true =>
          checkRidgeCertsAccum pP fpRev rTree rfTree normTree i r_iP rf_iRev rf_i norm_i
            (Nat.lor maskAcc (highBit4372 j)) genJs rest
      | .kkt cpPos cpAbs m1Pos m1Abs m2Pos m2Abs act =>
        match Nat.blt cpAbs B64 && Nat.blt m1Abs B64 && Nat.blt m2Abs B64,
              rfTree.get j, sumTermsP128 rTree 31 (0, 0) act with
        | true, some rf_j, some sP =>
          let zP := PVec.sub (PVec.add (PVec.add (PVec.signedSmul cpPos cpAbs pP)
                                                 (PVec.signedSmul m1Pos m1Abs r_iP))
                                       (PVec.signedSmul m2Pos m2Abs (packSVec128 r_j))) sP
          let ok := PVec.dotLtZeroRev zP fpRev &&
                    PVec.dotEqZeroRev zP rf_iRev &&
                    PVec.dotEqZeroRev zP (packSVec128Rev rf_j) &&
                    checkKktOrthP128 rfTree zP act &&
                    (unpackSVec128 zP).QGeZero
          match ok with
          | false => none
          | true =>
            checkRidgeCertsAccum pP fpRev rTree rfTree normTree i r_iP rf_iRev rf_i norm_i
              (Nat.lor maskAcc (highBit4372 j)) genJs rest
        | _, _, _ => none
      | .farkas m1Pos m1Abs m2Pos m2Abs ext =>
        match ext with
        | [] => none
        | _ :: _ =>
          match Nat.blt m1Abs B64 && Nat.blt m2Abs B64, sumExtTermsP128 rTree i j 31 (0, 0) ext with
          | true, some sP =>
            let vP := PVec.add (PVec.add (PVec.signedSmul m1Pos m1Abs r_iP)
                                         (PVec.signedSmul m2Pos m2Abs (packSVec128 r_j))) sP
            match PVec.isZero vP with
            | false => none
            | true =>
              checkRidgeCertsAccum pP fpRev rTree rfTree normTree i r_iP rf_iRev rf_i norm_i
                (Nat.lor maskAcc (highBit4372 j)) genJs rest
          | _, _ => none
    | _, _, _ => none

/-- Check chunked explicit `RidgeCert` lists (bounded stack depth ≤ 64 + #chunks), requiring `genJs` exhausted. -/
def checkRidgeCertsChunks (pP fpRev : PVec) (rTree rfTree : BTree SVec9) (normTree : BTree Nat)
    (i : Nat) (r_iP rf_iRev : PVec) (rf_i : SVec9) (norm_i : Nat)
    (maskAcc : Nat) (genJs : List Nat) : List (List (Nat × RidgeCert)) → Option Nat
  | [] =>
    match genJs with
    | [] => some maskAcc
    | _ :: _ => none
  | chunk :: rest =>
    match checkRidgeCertsAccum pP fpRev rTree rfTree normTree i r_iP rf_iRev rf_i norm_i maskAcc genJs chunk with
    | none => none
    | some (mask', genJs') =>
      checkRidgeCertsChunks pP fpRev rTree rfTree normTree i r_iP rf_iRev rf_i norm_i mask' genJs' rest

def checkRidgeOneRepSIMD (pP fpRev : PVec) (rTree rfTree : BTree SVec9) (normTree : BTree Nat)
    (genuineAdj : BTree (List Nat)) (rrP rrM normPack slotMask oneMask highMask : Nat)
    (k : Nat) (certChunks : List (List (Nat × RidgeCert))) : Bool :=
  let i := Nat.mul 4 k
  match Nat.blt k 1093, rTree.get i, rfTree.get i, normTree.get i, genuineAdj.get k with
  | true, some r_i, some rf_i, some norm_i, some genJs =>
    let wp := packNVec64Rev rf_i.p
    let wm := packNVec64Rev rf_i.m
    let Gp := Nat.land (Nat.add (Nat.mul rrP wp) (Nat.mul rrM wm)) slotMask
    let Gm := Nat.land (Nat.add (Nat.mul rrP wm) (Nat.mul rrM wp)) slotMask
    let nonPdMask := ridgeRatiosMaskLoop Gp Gm normPack oneMask highMask norm_i 0 ridgeRatios
    let skipMask := Nat.land (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1088 (Nat.add i 1))) 1) highMask
    match checkRidgeCertsChunks pP fpRev rTree rfTree normTree i (packSVec128 r_i) (packSVec128Rev rf_i)
            rf_i norm_i 0 genJs certChunks with
    | some certMask => Nat.beq (Nat.lor (Nat.lor skipMask nonPdMask) certMask) highMask
    | none => false
  | _, _, _, _, _ => false

def checkRidgesLoopSIMD (pP fpRev : PVec) (rTree rfTree : BTree SVec9) (normTree : BTree Nat)
    (genuineAdj : BTree (List Nat)) (rrP rrM normPack slotMask oneMask highMask : Nat) :
    List (Nat × List (List (Nat × RidgeCert))) → Bool
  | [] => true
  | (k, certChunks) :: rest =>
    match checkRidgeOneRepSIMD pP fpRev rTree rfTree normTree genuineAdj
            rrP rrM normPack slotMask oneMask highMask k certChunks with
    | false => false
    | true =>
      checkRidgesLoopSIMD pP fpRev rTree rfTree normTree genuineAdj
        rrP rrM normPack slotMask oneMask highMask rest

/-- Top-level GMP-SIMD shard checker for `ridges`. -/
def checkRidgesSIMD (p fp : SVec9) (rTree rfTree : BTree SVec9) (normTree : BTree Nat)
    (genuineAdj : BTree (List Nat)) (shard : List (Nat × List (List (Nat × RidgeCert)))) : Bool :=
  let rrPM := packTree64 rTree
  let normPack := packNatTree64 normTree
  checkRidgesLoopSIMD (packSVec128 p) (packSVec128Rev fp) rTree rfTree normTree genuineAdj
    rrPM.1 rrPM.2 normPack slotMask4372 oneMask4372 highMask4372 shard

/-! ### 8. Checker 5: Single-Winding Ridge Cycles (`9,062` `D_2` Cycles) & Coverage -/

def sortPair (a b : Nat) : Nat × Nat :=
  match Nat.ble a b with
  | true => (a, b)
  | false => (b, a)

def minPair (x y : Nat × Nat) : Nat × Nat :=
  match Nat.blt x.1 y.1 with
  | true => x
  | false =>
    match Nat.beq x.1 y.1 && Nat.blt x.2 y.2 with
    | true => x
    | false => y

def canonD2Pair (a b : Nat) : Nat × Nat :=
  let p0 := sortPair a b
  let p1 := sortPair (d2ActIdx 1 a) (d2ActIdx 1 b)
  let p2 := sortPair (d2ActIdx 2 a) (d2ActIdx 2 b)
  let p3 := sortPair (d2ActIdx 3 a) (d2ActIdx 3 b)
  minPair (minPair p0 p1) (minPair p2 p3)

def isGenuineD2 (genuineAdj : BTree (List Nat)) (a b : Nat) : Bool :=
  Nat.blt a 4372 && Nat.blt b 4372 && !Nat.beq a b &&
  let uv := canonD2Pair a b
  match Nat.beq (Nat.mod uv.1 4) 0, genuineAdj.get (Nat.div uv.1 4) with
  | true, some lst => memNat uv.2 lst
  | _, _ => false

inductive CycleCert where
  | tri (a0 b0 : Nat) (k0 : Bool) (a1 b1 : Nat) (k1 : Bool) (a2 b2 : Nat) (k2 : Bool) : CycleCert
  | quad (a0 b0 : Nat) (k0 : Bool) (a1 b1 : Nat) (k1 : Bool)
         (a2 b2 : Nat) (k2 : Bool) (a3 b3 : Nat) (k3 : Bool) : CycleCert

def CycleCert.stepPair : CycleCert → Nat → Option (Nat × Nat)
  | .tri a0 b0 _ _ _ _ _ _ _, 0 => some (a0, b0)
  | .tri _ _ _ a1 b1 _ _ _ _, 1 => some (a1, b1)
  | .tri _ _ _ _ _ _ a2 b2 _, 2 => some (a2, b2)
  | .quad a0 b0 _ _ _ _ _ _ _ _ _ _, 0 => some (a0, b0)
  | .quad _ _ _ a1 b1 _ _ _ _ _ _ _, 1 => some (a1, b1)
  | .quad _ _ _ _ _ _ a2 b2 _ _ _ _, 2 => some (a2, b2)
  | .quad _ _ _ _ _ _ _ _ _ a3 b3 _, 3 => some (a3, b3)
  | _, _ => none

/-- Verify a single `CycleCert` using `B64` packed `9×9` matmul (`checkMatMulEq64`, `4` `Nat.mul`s!). -/
def checkCycleOne (p fp : SVec9) (allMats : BTree SMat9) (rTree rfTree : BTree SVec9)
    (invTree : BTree (Nat × Bool)) (genuineAdj : BTree (List Nat)) : CycleCert → Bool
  | .tri a0 b0 k0 a1 b1 k1 a2 b2 k2 =>
    isGenuineD2 genuineAdj a0 b0 &&
    isGenuineD2 genuineAdj a1 b1 &&
    isGenuineD2 genuineAdj a2 b2 &&
    (match invTree.get a0, invTree.get a1, invTree.get a2,
           allMats.get a0, allMats.get a1, allMats.get b0 with
     | some (inv0, _), some (inv1, _), some (inv2, invK2), some M0, some M1, some Mb0 =>
       let b1Ok := Nat.beq b1 (if k0 then d2ActIdx 1 inv0 else inv0)
       let b2Ok := Nat.beq b2 (if k1 then d2ActIdx 1 inv1 else inv1)
       let b0Ok := Nat.beq b0 (if k2 then d2ActIdx 1 inv2 else inv2)
       let A0 := mulKRightFast p fp k0 M0
       let A1 := mulKRightFast p fp k1 M1
       let rhs := mulKRightFast p fp (bxor k2 invK2) Mb0
       b1Ok && b2Ok && b0Ok && checkMatMulEq64 A0 A1 rhs
     | _, _, _, _, _, _ => false)
  | .quad a0 b0 k0 a1 b1 k1 a2 b2 k2 a3 b3 k3 =>
    isGenuineD2 genuineAdj a0 b0 &&
    isGenuineD2 genuineAdj a1 b1 &&
    isGenuineD2 genuineAdj a2 b2 &&
    isGenuineD2 genuineAdj a3 b3 &&
    (match invTree.get a0, invTree.get a1, invTree.get a2, invTree.get a3,
           allMats.get a0, allMats.get a1, allMats.get a2, allMats.get a3 with
     | some (inv0, _), some (inv1, _), some (inv2, _), some (inv3, _),
       some M0, some M1, some M2, some M3 =>
       let b1Ok := Nat.beq b1 (if k0 then d2ActIdx 1 inv0 else inv0)
       let b2Ok := Nat.beq b2 (if k1 then d2ActIdx 1 inv1 else inv1)
       let b3Ok := Nat.beq b3 (if k2 then d2ActIdx 1 inv2 else inv2)
       let b0Ok := Nat.beq b0 (if k3 then d2ActIdx 1 inv3 else inv3)
       let A0 := mulKRightFast p fp k0 M0
       let A1 := mulKRightFast p fp k1 M1
       let A2 := mulKRightFast p fp k2 M2
       let A3 := mulKRightFast p fp k3 M3
       let orthAndInc :=
         match rTree.get a0, rTree.get a1, rTree.get a2, rTree.get a3,
               rTree.get b0, rTree.get b1, rTree.get b2, rTree.get b3,
               rfTree.get a0, rfTree.get a1, rfTree.get a2, rfTree.get a3 with
         | some ra0, some ra1, some ra2, some ra3,
           some rb0, some rb1, some rb2, some rb3,
           some rfa0, some rfa1, some rfa2, some rfa3 =>
           rfa0.dotEqZero rb0 && rfa1.dotEqZero rb1 && rfa2.dotEqZero rb2 && rfa3.dotEqZero rb3 &&
           (A0.mulVec ra1).eqv rb0 && (A1.mulVec ra2).eqv rb1 &&
           (A2.mulVec ra3).eqv rb2 && (A3.mulVec ra0).eqv rb3
         | _, _, _, _, _, _, _, _, _, _, _, _ => false
       b1Ok && b2Ok && b3Ok && b0Ok && orthAndInc &&
       ((A0.mul A1).mul (A2.mul A3)).eqv SMat9.eye
     | _, _, _, _, _, _, _, _ => false)

def checkCyclesRange (p fp : SVec9) (allMats : BTree SMat9) (rTree rfTree : BTree SVec9)
    (invTree : BTree (Nat × Bool)) (genuineAdj : BTree (List Nat))
    (allCycles : BTree CycleCert) : Nat → Nat → Bool
  | _, 0 => true
  | c, count + 1 =>
    match allCycles.get c with
    | some cyc =>
      match checkCycleOne p fp allMats rTree rfTree invTree genuineAdj cyc with
      | false => false
      | true => checkCyclesRange p fp allMats rTree rfTree invTree genuineAdj allCycles (Nat.add c 1) count
    | none => false

structure CovWitness where
  dFwd : Nat
  cFwd : Nat
  posFwd : Nat
  dRev : Nat
  cRev : Nat
  posRev : Nat

def checkCovList (numCycles : Nat) (allCycles : BTree CycleCert) (i : Nat) :
    List Nat → List CovWitness → Option (List Nat)
  | genJs, [] => some genJs
  | j :: restJ, w :: restW =>
    let okFwd :=
      Nat.blt w.dFwd 4 && Nat.blt w.cFwd numCycles &&
      (match allCycles.get w.cFwd with
       | some cyc =>
         match cyc.stepPair w.posFwd with
         | some (a, b) =>
           Nat.beq a (d2ActIdx w.dFwd i) && Nat.beq b (d2ActIdx w.dFwd j)
         | none => false
       | none => false)
    let okRev :=
      Nat.blt w.dRev 4 && Nat.blt w.cRev numCycles &&
      (match allCycles.get w.cRev with
       | some cyc =>
         match cyc.stepPair w.posRev with
         | some (a, b) =>
           Nat.beq a (d2ActIdx w.dRev j) && Nat.beq b (d2ActIdx w.dRev i)
         | none => false
       | none => false)
    match okFwd && okRev with
    | false => none
    | true => checkCovList numCycles allCycles i restJ restW
  | [], _ :: _ => none

def checkCovChunks (numCycles : Nat) (allCycles : BTree CycleCert) (i : Nat)
    (genJs : List Nat) : List (List CovWitness) → Bool
  | [] =>
    match genJs with
    | [] => true
    | _ :: _ => false
  | chunk :: rest =>
    match checkCovList numCycles allCycles i genJs chunk with
    | none => false
    | some genJs' => checkCovChunks numCycles allCycles i genJs' rest

def checkCycleCoverageShard (numCycles : Nat) (genuineAdj : BTree (List Nat))
    (allCycles : BTree CycleCert) : List (Nat × List (List CovWitness)) → Bool
  | [] => true
  | (k, covChunks) :: rest =>
    match genuineAdj.get k with
    | some genJs =>
      match checkCovChunks numCycles allCycles (Nat.mul 4 k) genJs covChunks with
      | false => false
      | true => checkCycleCoverageShard numCycles genuineAdj allCycles rest
    | none => false

end HGM.Lorentzian.PoincareCertFast
