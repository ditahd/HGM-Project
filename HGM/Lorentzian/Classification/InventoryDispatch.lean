import HGM.Lorentzian.UniversalADE.UniformADEEngine
import HGM.Lorentzian.Separators.SeparatorCases
import HGM.Lorentzian.CuspData.CuspReflectionData
import HGM.Lorentzian.Congruence.CongruenceBarrier
import HGM.Lorentzian.Polyhedral.Barrier
import HGM.Lorentzian.Poincare.Barrier

/-!
# Part II: Exhaustive Residual-Box Dispatch (`5 ≤ n ≤ 17`, All 382 Admissible Origins)

This module closes the finite residual box complementary to `UniformADEEngine.uniform_ade_universal`:
every admissible `o : FiniteCoreOrigin` NOT above the uniform ADE escape threshold (`n ≥ 19`, or
`n ≥ 11` for pure `A/D` cores) belongs to an explicit 382-entry table (`100` generic `A` + `74`
generic `D` + `208` sporadic `A`–`Z`), and every one of those 382 origins is kernel-verified
(`decide +kernel`) to coincide — either directly or via spectral duality `T ↦ T^∨` with `|δ| ≥ 3`
— with an already-proved Lorentzian, Zariski-dense, thin triple in our proved thinness pool (the 139
canonical cyclotomic classes plus the unconditional low-rank `FMSParam` triples).

Combining `UniformADEEngine.uniform_ade_universal` with `residual_origin_thin` yields the fully
universal, `∀ (T : HGM.Triple)` Part II Theorem D (`theorem_D_universal` in `Main.lean`).
-/

open Polynomial

namespace HGM.Lorentzian

open HGM.Lorentzian.OrbitBridge
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.Classification
open HGM.Lorentzian.UniformGenericEngine

/-! ### 1. Shared `CycTripleThin` predicate and proved canonical cyclotomic lists -/

/-- Exact statement that a cyclotomic triple `(mp, mq, d)` is Lorentzian of signature `(1, d - 1)`,
Zariski dense in `O(Q)`, and thin in `O(Q)(ℤ)`. -/
def CycTripleThin (mp mq : List ℕ) (d : ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < d) (hdq : (mq.map Nat.totient).sum < d) : Prop :=
  let T := OrbitBridge.mkCycTriple mp mq d hp hq hdisj hdp hdq
  T.Lorentzian ∧
  HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
    HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
  HGM.CompanionCoordinates.Thin T (OrbitBridge.cycProdZ mp) (OrbitBridge.cycProdZ mq)
    (OrbitBridge.mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq)
    (OrbitBridge.mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq)

/-- Every cyclotomic triple `(mp, mq, d)` in `L` is admissible, Lorentzian, Zariski dense, and thin. -/
def AllCycTriplesThin (L : List (List ℕ × List ℕ × ℕ)) : Prop :=
  ∀ c ∈ L, ∃ hp hq hdisj hdp hdq, CycTripleThin c.1 c.2.1 c.2.2 hp hq hdisj hdp hdq

theorem allCycTriplesThin_nil : AllCycTriplesThin [] := by
  intro c hc; cases hc

theorem allCycTriplesThin_cons {mp mq : List ℕ} {d : ℕ}
    {hp : ∀ k ∈ mp, 3 ≤ k} {hq : ∀ k ∈ mq, 3 ≤ k} {hdisj : ∀ k ∈ mp, k ∉ mq}
    {hdp : (mp.map Nat.totient).sum < d} {hdq : (mq.map Nat.totient).sum < d}
    {L : List (List ℕ × List ℕ × ℕ)}
    (h1 : CycTripleThin mp mq d hp hq hdisj hdp hdq) (hL : AllCycTriplesThin L) :
    AllCycTriplesThin ((mp, mq, d) :: L) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hmem
  · exact ⟨hp, hq, hdisj, hdp, hdq, h1⟩
  · exact hL c hmem

theorem allCycTriplesThin_append {L₁ L₂ : List (List ℕ × List ℕ × ℕ)}
    (h1 : AllCycTriplesThin L₁) (h2 : AllCycTriplesThin L₂) :
    AllCycTriplesThin (L₁ ++ L₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

/-- The 20 doubled `E_6/E_7` minuscule star classes in degrees 13 and 15 (**Proposition 3.7(i)**). -/
def doubledE6E7List : List (List ℕ × List ℕ × ℕ) :=
  [([4, 20], [36], 13), ([4, 20], [12, 24], 13), ([4, 16], [36], 13), ([4, 16], [12, 24], 13),
   ([4, 16], [3, 6, 24], 13), ([4, 16], [9, 18], 13), ([4, 8, 12], [9, 18], 13),
   ([4, 5, 10], [3, 6, 24], 13), ([4, 5, 10], [9, 18], 13), ([3, 4, 6, 8], [36], 13),
   ([3, 6, 24], [4, 36], 15), ([3, 6, 24], [4, 28], 15), ([9, 18], [4, 28], 15),
   ([9, 18], [4, 12, 24], 15), ([9, 18], [4, 12, 20], 15), ([7, 14], [4, 36], 15),
   ([7, 14], [4, 12, 24], 15), ([7, 14], [4, 12, 20], 15), ([3, 5, 6, 10], [4, 36], 15),
   ([3, 5, 6, 10], [4, 28], 15)]

/-- The 3 generic degree-9 star classes `A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.24`, `A1.1.1.4.8_B2.20` (**Proposition 3.7(ii)**). -/
def genericDeg9StarList : List (List ℕ × List ℕ × ℕ) :=
  [([4, 12], [20], 9), ([4, 8], [20], 9), ([4, 8], [24], 9)]

/-- All 49 low-degree canonical separator classes (45 primary + 4 overlap, **Corollary 4.7**). -/
def separator49List : List (List ℕ × List ℕ × ℕ) :=
  [([6], [12], 5), ([6], [10], 5), ([6], [8], 5), ([4], [8], 5), ([4], [3, 6], 5),
   ([4], [6], 5), ([4], [5], 5), ([3], [6], 5), ([3], [5], 5), ([10], [18], 7),
   ([10], [14], 7), ([10], [6, 12], 7), ([10], [4, 12], 7), ([8], [4, 12], 7),
   ([8], [3, 12], 7), ([8], [10], 7), ([8], [9], 7), ([4, 6], [9], 7), ([3, 6], [10], 7),
   ([3, 6], [9], 7), ([3, 6], [4, 8], 7), ([3, 6], [7], 7), ([5], [7], 7), ([5], [4, 6], 7),
   ([3, 4], [7], 7), ([18], [30], 9), ([18], [24], 9), ([18], [20], 9), ([14], [24], 9),
   ([14], [20], 9), ([14], [6, 18], 9), ([14], [16], 9), ([14], [15], 9), ([6, 12], [20], 9),
   ([6, 12], [15], 9), ([4, 12], [16], 9), ([4, 12], [14], 9), ([3, 12], [18], 9),
   ([3, 12], [14], 9), ([6, 10], [15], 9), ([9], [14], 9), ([9], [6, 10], 9),
   ([4, 8], [14], 9), ([4, 8], [6, 10], 9), ([4, 8], [5, 10], 9), ([4, 8], [3, 9], 9),
   ([3, 8], [14], 9), ([7], [4, 10], 9), ([7], [3, 9], 9)]

/-- All 30 doubled-`E_8` degree-17 cusp-quotient classes (**Proposition 5.2**). -/
def doubledE8List : List (List ℕ × List ℕ × ℕ) :=
  [([4, 36], [60], 17), ([4, 36], [48], 17), ([4, 36], [40], 17), ([4, 28], [48], 17),
   ([4, 28], [40], 17), ([4, 28], [15, 30], 17), ([4, 12, 24], [40], 17),
   ([4, 12, 24], [15, 30], 17), ([4, 8, 24], [60], 17), ([4, 8, 24], [15, 30], 17),
   ([3, 4, 6, 24], [60], 17), ([3, 4, 6, 24], [40], 17), ([4, 12, 20], [15, 30], 17),
   ([4, 8, 20], [48], 17), ([4, 8, 20], [15, 30], 17), ([4, 9, 18], [48], 17),
   ([4, 9, 18], [40], 17), ([4, 9, 18], [15, 30], 17), ([4, 12, 16], [40], 17),
   ([4, 12, 16], [15, 30], 17), ([4, 8, 16], [60], 17), ([4, 8, 16], [15, 30], 17),
   ([3, 4, 6, 16], [60], 17), ([3, 4, 6, 16], [40], 17), ([4, 7, 14], [60], 17),
   ([4, 7, 14], [48], 17), ([4, 7, 14], [40], 17), ([4, 5, 8, 10], [60], 17),
   ([4, 5, 8, 10], [48], 17), ([3, 4, 5, 6, 10], [60], 17)]

/-- All 6 degree-9 cusp-quotient classes (**Corollary 5.6(ii)**). -/
def deg9CuspQuotientList : List (List ℕ × List ℕ × ℕ) :=
  [([4, 12], [24], 9), ([4, 12], [20], 9), ([6, 8], [20], 9),
   ([4, 8], [24], 9), ([4, 8], [20], 9), ([3, 4, 6], [24], 9)]

/-- All 25 Cartan reflection-path classes (24 in `L_0` + `A1.1.1.5_B2.3.12` in index-3 overlattice `L^+`,
**Corollary 5.6(i)**). -/
def cartanPath25List : List (List ℕ × List ℕ × ℕ) :=
  [([10], [6, 12], 7), ([8], [18], 7), ([8], [6, 12], 7), ([5], [9], 7), ([3, 4], [18], 7),
   ([18], [7], 7), ([18], [3, 5], 7), ([14], [3, 12], 7), ([14], [3, 5], 7), ([18], [30], 9),
   ([18], [24], 9), ([18], [20], 9), ([4, 12], [30], 9), ([4, 12], [15], 9), ([4, 10], [24], 9),
   ([4, 10], [15], 9), ([6, 8], [15], 9), ([4, 8], [30], 9), ([4, 8], [15], 9), ([3, 8], [30], 9),
   ([3, 8], [20], 9), ([4, 5], [30], 9), ([4, 5], [24], 9), ([7], [6, 10], 9), ([5], [3, 12], 7)]

/-- All 8 degree-9 `U ⊕ A_7` polyhedral ping-pong / automaton orbit-barrier classes
(**Theorem 6.7**, Table 9). -/
def deg9PolyhedralEightList : List (List ℕ × List ℕ × ℕ) :=
  [([3, 12], [30], 9), ([9], [24], 9), ([9], [20], 9), ([7], [30], 9),
   ([7], [24], 9), ([7], [20], 9), ([9], [15], 9), ([3, 12], [20], 9)]

/-- The 4 congruence-barrier classes (**Propositions 6.2–6.5**) and `A1.1.1.3.5_B2.30` (**Theorem 6.10**). -/
def congruenceAndPoincareList : List (List ℕ × List ℕ × ℕ) :=
  [([4], [12], 5), ([3], [12], 5), ([3], [8], 5), ([18], [3, 12], 7), ([3, 5], [30], 9)]

/-- Master concatenation of all proved canonical cyclotomic classes across Pillars 1–5. -/
def allProvedCycList : List (List ℕ × List ℕ × ℕ) :=
  doubledE6E7List ++ genericDeg9StarList ++ separator49List ++ doubledE8List ++
  deg9CuspQuotientList ++ cartanPath25List ++ deg9PolyhedralEightList ++ congruenceAndPoincareList

theorem allProvedCycList_thin :
    AllCycTriplesThin allProvedCycList := by
  refine allCycTriplesThin_append (allCycTriplesThin_append (allCycTriplesThin_append
    (allCycTriplesThin_append (allCycTriplesThin_append (allCycTriplesThin_append
      (allCycTriplesThin_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rcases UniversalADECases.star_witness_doubled_E6_E7 with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact allCycTriplesThin_cons h1 <| allCycTriplesThin_cons h2 <| allCycTriplesThin_cons h3 <|
      allCycTriplesThin_cons h4 <| allCycTriplesThin_cons h5 <| allCycTriplesThin_cons h6 <|
      allCycTriplesThin_cons h7 <| allCycTriplesThin_cons h8 <| allCycTriplesThin_cons h9 <|
      allCycTriplesThin_cons h10 <| allCycTriplesThin_cons h11 <| allCycTriplesThin_cons h12 <|
      allCycTriplesThin_cons h13 <| allCycTriplesThin_cons h14 <| allCycTriplesThin_cons h15 <|
      allCycTriplesThin_cons h16 <| allCycTriplesThin_cons h17 <| allCycTriplesThin_cons h18 <|
      allCycTriplesThin_cons h19 <| allCycTriplesThin_cons h20 allCycTriplesThin_nil
  · rcases UniversalADECases.star_witness_generic_deg9 with ⟨h1, h2, h3⟩
    exact allCycTriplesThin_cons h1 <| allCycTriplesThin_cons h2 <|
      allCycTriplesThin_cons h3 allCycTriplesThin_nil
  · rcases SeparatorCases.separator_49_thin with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
       h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
       h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49⟩
    exact allCycTriplesThin_cons h1.1 <| allCycTriplesThin_cons h2.1 <| allCycTriplesThin_cons h3.1 <|
      allCycTriplesThin_cons h4.1 <| allCycTriplesThin_cons h5.1 <| allCycTriplesThin_cons h6.1 <|
      allCycTriplesThin_cons h7.1 <| allCycTriplesThin_cons h8.1 <| allCycTriplesThin_cons h9.1 <|
      allCycTriplesThin_cons h10.1 <| allCycTriplesThin_cons h11.1 <| allCycTriplesThin_cons h12.1 <|
      allCycTriplesThin_cons h13.1 <| allCycTriplesThin_cons h14.1 <| allCycTriplesThin_cons h15.1 <|
      allCycTriplesThin_cons h16.1 <| allCycTriplesThin_cons h17.1 <| allCycTriplesThin_cons h18.1 <|
      allCycTriplesThin_cons h19.1 <| allCycTriplesThin_cons h20.1 <| allCycTriplesThin_cons h21.1 <|
      allCycTriplesThin_cons h22.1 <| allCycTriplesThin_cons h23.1 <| allCycTriplesThin_cons h24.1 <|
      allCycTriplesThin_cons h25.1 <| allCycTriplesThin_cons h26.1 <| allCycTriplesThin_cons h27.1 <|
      allCycTriplesThin_cons h28.1 <| allCycTriplesThin_cons h29.1 <| allCycTriplesThin_cons h30.1 <|
      allCycTriplesThin_cons h31.1 <| allCycTriplesThin_cons h32.1 <| allCycTriplesThin_cons h33.1 <|
      allCycTriplesThin_cons h34.1 <| allCycTriplesThin_cons h35.1 <| allCycTriplesThin_cons h36.1 <|
      allCycTriplesThin_cons h37.1 <| allCycTriplesThin_cons h38.1 <| allCycTriplesThin_cons h39.1 <|
      allCycTriplesThin_cons h40.1 <| allCycTriplesThin_cons h41.1 <| allCycTriplesThin_cons h42.1 <|
      allCycTriplesThin_cons h43.1 <| allCycTriplesThin_cons h44.1 <| allCycTriplesThin_cons h45.1 <|
      allCycTriplesThin_cons h46.1 <| allCycTriplesThin_cons h47.1 <| allCycTriplesThin_cons h48.1 <|
      allCycTriplesThin_cons h49.1 allCycTriplesThin_nil
  · rcases CuspReflectionData.doubled_E8_cusp with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
       h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩
    exact allCycTriplesThin_cons h1 <| allCycTriplesThin_cons h2 <| allCycTriplesThin_cons h3 <|
      allCycTriplesThin_cons h4 <| allCycTriplesThin_cons h5 <| allCycTriplesThin_cons h6 <|
      allCycTriplesThin_cons h7 <| allCycTriplesThin_cons h8 <| allCycTriplesThin_cons h9 <|
      allCycTriplesThin_cons h10 <| allCycTriplesThin_cons h11 <| allCycTriplesThin_cons h12 <|
      allCycTriplesThin_cons h13 <| allCycTriplesThin_cons h14 <| allCycTriplesThin_cons h15 <|
      allCycTriplesThin_cons h16 <| allCycTriplesThin_cons h17 <| allCycTriplesThin_cons h18 <|
      allCycTriplesThin_cons h19 <| allCycTriplesThin_cons h20 <| allCycTriplesThin_cons h21 <|
      allCycTriplesThin_cons h22 <| allCycTriplesThin_cons h23 <| allCycTriplesThin_cons h24 <|
      allCycTriplesThin_cons h25 <| allCycTriplesThin_cons h26 <| allCycTriplesThin_cons h27 <|
      allCycTriplesThin_cons h28 <| allCycTriplesThin_cons h29 <|
      allCycTriplesThin_cons h30 allCycTriplesThin_nil
  · rcases CuspReflectionData.deg9_cusp_quotients_thin with ⟨h1, h2, h3, h4, h5, h6⟩
    exact allCycTriplesThin_cons h1 <| allCycTriplesThin_cons h2 <| allCycTriplesThin_cons h3 <|
      allCycTriplesThin_cons h4 <| allCycTriplesThin_cons h5 <|
      allCycTriplesThin_cons h6 allCycTriplesThin_nil
  · rcases CuspReflectionData.cartan_path_25_thin with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
       h21, h22, h23, h24, h25⟩
    exact allCycTriplesThin_cons h1 <| allCycTriplesThin_cons h2 <| allCycTriplesThin_cons h3 <|
      allCycTriplesThin_cons h4 <| allCycTriplesThin_cons h5 <| allCycTriplesThin_cons h6 <|
      allCycTriplesThin_cons h7 <| allCycTriplesThin_cons h8 <| allCycTriplesThin_cons h9 <|
      allCycTriplesThin_cons h10 <| allCycTriplesThin_cons h11 <| allCycTriplesThin_cons h12 <|
      allCycTriplesThin_cons h13 <| allCycTriplesThin_cons h14 <| allCycTriplesThin_cons h15 <|
      allCycTriplesThin_cons h16 <| allCycTriplesThin_cons h17 <| allCycTriplesThin_cons h18 <|
      allCycTriplesThin_cons h19 <| allCycTriplesThin_cons h20 <| allCycTriplesThin_cons h21 <|
      allCycTriplesThin_cons h22 <| allCycTriplesThin_cons h23 <| allCycTriplesThin_cons h24 <|
      allCycTriplesThin_cons h25 allCycTriplesThin_nil
  · rcases PolyhedralBarrier.polyhedral_deg9_eight_thin with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact allCycTriplesThin_cons h1.1 <| allCycTriplesThin_cons h2.1 <| allCycTriplesThin_cons h3.1 <|
      allCycTriplesThin_cons h4.1 <| allCycTriplesThin_cons h5.1 <| allCycTriplesThin_cons h6.1 <|
      allCycTriplesThin_cons h7 <| allCycTriplesThin_cons h8 allCycTriplesThin_nil
  · exact allCycTriplesThin_cons CongruenceBarrier.congruence_barrier_A1_1_1_4_B2_12 <|
      allCycTriplesThin_cons CongruenceBarrier.congruence_barrier_A1_1_1_3_B2_12 <|
      allCycTriplesThin_cons CongruenceBarrier.congruence_barrier_M2_3_5 <|
      allCycTriplesThin_cons CongruenceBarrier.congruence_barrier_A1_18_B2_3_12 <|
      allCycTriplesThin_cons PoincareBarrier.poincare_A1_1_1_3_5_B2_30_thin allCycTriplesThin_nil

namespace InventoryDispatch

/-! ### 2. Computable `List ℤ` mirrors of `FiniteCoreOrigin`, `FMSParam`, and `mkCycTriple` -/

/-- Substitute `X ↦ X^ℓ` into a coefficient list (exact when `1 ≤ ℓ`). -/
def listCompPow : List ℤ → ℕ → List ℤ
  | [], _ => []
  | a :: as, ℓ => a :: (List.replicate (ℓ - 1) 0 ++ listCompPow as ℓ)

private theorem polyOfList_replicate_zero_append (k : ℕ) (bs : List ℤ) :
    polyOfList (List.replicate k 0 ++ bs) = X ^ k * polyOfList bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, polyOfList, map_zero, zero_add, ih,
      pow_succ', mul_assoc]

theorem polyOfList_listCompPow (as : List ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    polyOfList (listCompPow as ℓ) = (polyOfList as).comp (X ^ ℓ) := by
  induction as with
  | nil => simp [listCompPow, polyOfList]
  | cons a as ih =>
    rw [listCompPow, polyOfList, polyOfList_replicate_zero_append, ih, polyOfList,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp,
      ← mul_assoc, ← pow_succ', show ℓ - 1 + 1 = ℓ by omega]

def listGeomSum (m : ℕ) : List ℤ := List.replicate m 1
def listAltSum (m : ℕ) : List ℤ := listCompNeg (listGeomSum m)
def listBlockGeomSum (ℓ k : ℕ) : List ℤ := listCompPow (listGeomSum k) ℓ
def listBlockAltSum (ℓ k : ℕ) : List ℤ := listCompPow (listAltSum k) ℓ

def listXPowAddOne (m : ℕ) : List ℤ :=
  if m = 0 then [2] else 1 :: (List.replicate (m - 1) 0 ++ [1])

def listXPowSubOne (m : ℕ) : List ℤ :=
  if m = 0 then [0] else -1 :: (List.replicate (m - 1) 0 ++ [1])

theorem polyOfList_listGeomSum (m : ℕ) : polyOfList (listGeomSum m) = geomSum m := by
  induction m with
  | zero => simp [listGeomSum, polyOfList, geomSum]
  | succ m ih =>
    rw [listGeomSum, List.replicate_succ, polyOfList, ← listGeomSum, ih]
    simp only [geomSum]
    rw [Finset.sum_range_succ', pow_zero, add_comm, map_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']

theorem polyOfList_listAltSum (m : ℕ) : polyOfList (listAltSum m) = altSum m := by
  rw [listAltSum, polyOfList_listCompNeg, polyOfList_listGeomSum]
  unfold altSum geomSum
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.pow_comp, Polynomial.X_comp, neg_pow (X : ℤ[X]) i]; simp

theorem polyOfList_listBlockGeomSum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    polyOfList (listBlockGeomSum ℓ k) = blockGeomSum ℓ k := by
  rw [listBlockGeomSum, polyOfList_listCompPow _ hℓ, polyOfList_listGeomSum]
  unfold blockGeomSum geomSum
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]

theorem polyOfList_listBlockAltSum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    polyOfList (listBlockAltSum ℓ k) = blockAltSum ℓ k := by
  rw [listBlockAltSum, polyOfList_listCompPow _ hℓ, polyOfList_listAltSum]
  unfold blockAltSum altSum
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← pow_mul, mul_comm]

theorem polyOfList_listXPowAddOne (m : ℕ) : polyOfList (listXPowAddOne m) = X ^ m + 1 := by
  unfold listXPowAddOne
  split_ifs with hm
  · subst hm; simp [polyOfList]; ring
  · rw [polyOfList, polyOfList_replicate_zero_append, polyOfList, polyOfList]
    simp only [map_one, mul_zero, add_zero, mul_one, ← pow_succ',
      show m - 1 + 1 = m by omega]
    ring

theorem polyOfList_listXPowSubOne (m : ℕ) : polyOfList (listXPowSubOne m) = X ^ m - 1 := by
  unfold listXPowSubOne
  split_ifs with hm
  · subst hm; simp [polyOfList]
  · rw [polyOfList, polyOfList_replicate_zero_append, polyOfList, polyOfList]
    simp only [map_neg, map_one, mul_zero, add_zero, mul_one, ← pow_succ',
      show m - 1 + 1 = m by omega]
    ring

def genericRawList : GenericSeed → List ℤ × List ℤ
  | .A m j => (listGeomSum (m + 1), listMul (listXPowSubOne j) (listGeomSum (m + 1 - j)))
  | .D m j => (listXPowAddOne m, listMul (listXPowSubOne j) (listXPowAddOne (m - j)))

def listPreSign (m : ℕ) (P Q : List ℤ) : List ℤ × List ℤ :=
  let sgn : ℤ := if m % 2 = 0 then 1 else -1
  let Ps := listScale sgn (listCompNeg P)
  let Qs := listScale sgn (listCompNeg Q)
  if listEval Ps 1 = 0 then (Qs, Ps) else (Ps, Qs)

def seedPolyList : (GenericSeed ⊕ SporadicSeed) → Bool → List ℤ × List ℤ
  | .inl g, false => genericRawList g
  | .inl g, true  =>
      let (P, Q) := genericRawList g
      listPreSign g.rank P Q
  | .inr s, neg   =>
      let (pO, qO) := s.orders neg
      (listProd (pO.map cycList), listProd (qO.map cycList))

def originDilatedList (o : FiniteCoreOrigin) : List ℤ × List ℤ :=
  let (P, Q) := seedPolyList o.seed o.negSign
  (listCompPow P o.dilation, listCompPow Q o.dilation)

private theorem polyOfList_genericRawList (g : GenericSeed) :
    (polyOfList (genericRawList g).1, polyOfList (genericRawList g).2) = g.rawPair := by
  cases g with
  | A m j =>
    simp only [genericRawList, GenericSeed.rawPair, polyOfList_listGeomSum,
      polyOfList_listMul, polyOfList_listXPowSubOne]
  | D m j =>
    simp only [genericRawList, GenericSeed.rawPair, polyOfList_listXPowAddOne,
      polyOfList_listMul, polyOfList_listXPowSubOne]

private theorem polyOfList_listPreSign (m : ℕ) (P Q : List ℤ) :
    (polyOfList (listPreSign m P Q).1, polyOfList (listPreSign m P Q).2) =
      preSignPair m (polyOfList P) (polyOfList Q) := by
  unfold listPreSign preSignPair
  have hpar : (m % 2 = 0) ↔ Even m := by
    constructor
    · intro h; exact ⟨m / 2, by omega⟩
    · rintro ⟨r, rfl⟩; omega
  have hsgn : (if m % 2 = 0 then (1 : ℤ) else -1) = (if Even m then (1 : ℤ) else -1) := by
    by_cases h : m % 2 = 0
    · rw [if_pos h, if_pos (hpar.mp h)]
    · rw [if_neg h, if_neg (mt hpar.mpr h)]
  have hPs : polyOfList (listScale (if m % 2 = 0 then (1 : ℤ) else -1) (listCompNeg P)) =
      C (if Even m then (1 : ℤ) else -1) * (polyOfList P).comp (-X) := by
    rw [polyOfList_listScale, polyOfList_listCompNeg, hsgn]
  have hQs : polyOfList (listScale (if m % 2 = 0 then (1 : ℤ) else -1) (listCompNeg Q)) =
      C (if Even m then (1 : ℤ) else -1) * (polyOfList Q).comp (-X) := by
    rw [polyOfList_listScale, polyOfList_listCompNeg, hsgn]
  have hev : listEval (listScale (if m % 2 = 0 then (1 : ℤ) else -1) (listCompNeg P)) 1 =
      (C (if Even m then (1 : ℤ) else -1) * (polyOfList P).comp (-X)).eval 1 := by
    rw [← polyOfList_eval, hPs]
  dsimp only
  rw [hev]
  by_cases h0 : (C (if Even m then (1 : ℤ) else -1) * (polyOfList P).comp (-X)).eval 1 = 0
  · rw [if_pos h0, if_pos h0]; exact Prod.ext hQs hPs
  · rw [if_neg h0, if_neg h0]; exact Prod.ext hPs hQs

theorem polyOfList_originDilatedList (o : FiniteCoreOrigin) (hℓ : 1 ≤ o.dilation) :
    (polyOfList (originDilatedList o).1, polyOfList (originDilatedList o).2) = o.dilatedPair := by
  have hseed : (polyOfList (seedPolyList o.seed o.negSign).1,
      polyOfList (seedPolyList o.seed o.negSign).2) = seedPolyPair o.seed o.negSign := by
    cases o.seed with
    | inl g =>
      cases o.negSign
      · exact polyOfList_genericRawList g
      · dsimp only [seedPolyList, seedPolyPair]
        have h := polyOfList_genericRawList g
        have h1 : polyOfList (genericRawList g).1 = g.rawPair.1 := congrArg Prod.fst h
        have h2 : polyOfList (genericRawList g).2 = g.rawPair.2 := congrArg Prod.snd h
        rw [← h1, ← h2]
        exact polyOfList_listPreSign g.rank (genericRawList g).1 (genericRawList g).2
    | inr s => rfl
  have h1 : polyOfList (seedPolyList o.seed o.negSign).1 = (seedPolyPair o.seed o.negSign).1 :=
    congrArg Prod.fst hseed
  have h2 : polyOfList (seedPolyList o.seed o.negSign).2 = (seedPolyPair o.seed o.negSign).2 :=
    congrArg Prod.snd hseed
  dsimp only [originDilatedList, FiniteCoreOrigin.dilatedPair]
  rw [polyOfList_listCompPow _ hℓ, polyOfList_listCompPow _ hℓ, h1, h2]

/-- Computable admissibility checker for `FMSParam`. -/
def checkFMSAdmissible : FMSParam → Bool
  | .M1 j n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ j ∧ j < n ∧ j % 2 = 1)
  | .M2 j n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ j ∧ j < n - 1 ∧ (j / Nat.gcd j (n - 1)) % 2 = 1)
  | .M3 j n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ j ∧ j ≤ n - 2 ∧ j % 2 = 1)
  | .N1 j k n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ k ∧ n % k = 0 ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.gcd j (k + 1) = 1)
  | .N2 j k n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ k ∧ (n - 1) % k = 0 ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.gcd j (k + 1) = 1)
  | .N3 j k n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ k ∧ (n - 1) % k = 0 ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.gcd j (k + 1) = 1)
  | .N4 j k n => decide (n % 2 = 1 ∧ 5 ≤ n ∧ 1 ≤ k ∧ (n - 2) % k = 0 ∧ 1 ≤ j ∧ j ≤ k ∧ Nat.gcd j (k + 1) = 1)

theorem fmsAdmissible_of_check {F : FMSParam} (h : checkFMSAdmissible F = true) : F.Admissible := by
  have hodd : ∀ m : ℕ, m % 2 = 1 → Odd m := fun m hm => ⟨m / 2, by omega⟩
  cases F with
  | M1 j n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, h.2.2.2.1, hodd j h.2.2.2.2⟩
  | M2 j n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, h.2.2.2.1, hodd _ h.2.2.2.2⟩
  | M3 j n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, h.2.2.2.1, hodd j h.2.2.2.2⟩
  | N1 j k n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, Nat.dvd_of_mod_eq_zero h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | N2 j k n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, Nat.dvd_of_mod_eq_zero h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | N3 j k n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, Nat.dvd_of_mod_eq_zero h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | N4 j k n =>
    simp only [checkFMSAdmissible, decide_eq_true_eq] at h
    exact ⟨hodd n h.1, h.2.1, h.2.2.1, Nat.dvd_of_mod_eq_zero h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

def fmsPList : FMSParam → List ℤ
  | .M1 j n => listMul (listAltSum j) (listXPowAddOne (n - j))
  | .M2 j n =>
      if j % 2 = 1 then listMul (listGeomSum j) (listAltSum (n - 1 - j))
      else listMul (listBlockGeomSum 2 (j / 2)) (listXPowAddOne (n - 1 - j))
  | .M3 j n =>
      if j < n - 2 then listMul (listGeomSum j) (listXPowAddOne (n - 2 - j))
      else listGeomSum (n - 2)
  | .N1 j k n =>
      let ℓ := n / k
      let b := ℓ * (k + 1 - j)
      listMul (listBlockAltSum ℓ j) (listAltSum b)
  | .N2 _ k n =>
      let ℓ := (n - 1) / k
      listBlockGeomSum ℓ (k + 1)
  | .N3 j k n =>
      let ℓ := (n - 1) / k
      let b := ℓ * (k + 1 - j)
      if ℓ % 2 = 0 then listMul (listBlockGeomSum ℓ j) (listBlockGeomSum 2 (b / 2))
      else if j % 2 = 0 then listMul (listMul (listAltSum ℓ) (listBlockGeomSum (2 * ℓ) (j / 2))) (listGeomSum b)
      else listMul (listBlockGeomSum ℓ j) (listBlockGeomSum 2 (b / 2))
  | .N4 j k n =>
      let ℓ := (n - 2) / k
      let b := ℓ * (k + 1 - j)
      listMul (listBlockGeomSum ℓ j) (listGeomSum b)

def fmsQList : FMSParam → List ℤ
  | .M1 _ n => listGeomSum n
  | .M2 _ n => listXPowAddOne (n - 1)
  | .M3 _ n => listAltSum (n - 2)
  | .N1 _ k n =>
      let ℓ := n / k
      listMul (listGeomSum ℓ) (listBlockGeomSum (2 * ℓ) ((k + 1) / 2))
  | .N2 j k n =>
      let ℓ := (n - 1) / k
      let b := ℓ * (k + 1 - j)
      if ℓ % 2 = 0 then listMul (listBlockGeomSum ℓ j) (listBlockGeomSum 2 (b / 2))
      else if j % 2 = 0 then listMul (listMul (listAltSum ℓ) (listBlockGeomSum (2 * ℓ) (j / 2))) (listGeomSum b)
      else listMul (listBlockGeomSum ℓ j) (listBlockGeomSum 2 (b / 2))
  | .N3 _ k n =>
      let ℓ := (n - 1) / k
      listBlockGeomSum ℓ (k + 1)
  | .N4 _ k n =>
      let ℓ := (n - 2) / k
      listMul (listAltSum ℓ) (listBlockGeomSum (2 * ℓ) ((k + 1) / 2))

def fmsFGList (F : FMSParam) : List ℤ × List ℤ :=
  (listMul (listPow [-1, 1] F.kappa1) (fmsPList F),
   listMul (listPow [1, 1] F.kappa2) (fmsQList F))

private theorem polyOfList_fmsPList {F : FMSParam} (h : F.Admissible) :
    polyOfList (fmsPList F) = F.pInt := by
  have hodd_iff : ∀ m : ℕ, m % 2 = 1 ↔ Odd m := fun m =>
    ⟨fun hm => ⟨m / 2, by omega⟩, fun ⟨r, hr⟩ => by omega⟩
  have hev_iff : ∀ m : ℕ, m % 2 = 0 ↔ Even m := fun m =>
    ⟨fun hm => ⟨m / 2, by omega⟩, fun ⟨r, hr⟩ => by omega⟩
  cases F with
  | M1 j n =>
    simp [fmsPList, FMSParam.pInt, polyOfList_listMul, polyOfList_listAltSum, polyOfList_listXPowAddOne]
  | M2 j n =>
    dsimp only [fmsPList, FMSParam.pInt]
    by_cases hj : j % 2 = 1
    · rw [if_pos hj, if_pos ((hodd_iff j).mp hj), polyOfList_listMul, polyOfList_listGeomSum, polyOfList_listAltSum]
    · rw [if_neg hj, if_neg (mt (hodd_iff j).mpr hj), polyOfList_listMul,
        polyOfList_listBlockGeomSum (by decide), polyOfList_listXPowAddOne]; rfl
  | M3 j n =>
    dsimp only [fmsPList, FMSParam.pInt]
    split_ifs
    · rw [polyOfList_listMul, polyOfList_listGeomSum, polyOfList_listXPowAddOne]
    · rw [polyOfList_listGeomSum]
  | N1 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ n / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    simp only [fmsPList, FMSParam.pInt, polyOfList_listMul, polyOfList_listBlockAltSum hℓ, polyOfList_listAltSum]
  | N2 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ (n - 1) / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    exact polyOfList_listBlockGeomSum hℓ (k + 1)
  | N3 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ (n - 1) / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    dsimp only [fmsPList, FMSParam.pInt]
    by_cases he : ((n - 1) / k) % 2 = 0
    · rw [if_pos he, if_pos ((hev_iff _).mp he), polyOfList_listMul,
        polyOfList_listBlockGeomSum hℓ, polyOfList_listBlockGeomSum (by decide)]; rfl
    · rw [if_neg he, if_neg (mt (hev_iff _).mpr he)]
      by_cases hj : j % 2 = 0
      · rw [if_pos hj, if_pos ((hev_iff j).mp hj), polyOfList_listMul, polyOfList_listMul,
          polyOfList_listAltSum, polyOfList_listBlockGeomSum (by omega), polyOfList_listGeomSum]
      · rw [if_neg hj, if_neg (mt (hev_iff j).mpr hj), polyOfList_listMul,
          polyOfList_listBlockGeomSum hℓ, polyOfList_listBlockGeomSum (by decide)]; rfl
  | N4 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ (n - 2) / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    simp only [fmsPList, FMSParam.pInt, polyOfList_listMul, polyOfList_listBlockGeomSum hℓ, polyOfList_listGeomSum]

private theorem polyOfList_fmsQList {F : FMSParam} (h : F.Admissible) :
    polyOfList (fmsQList F) = F.qInt := by
  have hev_iff : ∀ m : ℕ, m % 2 = 0 ↔ Even m := fun m =>
    ⟨fun hm => ⟨m / 2, by omega⟩, fun ⟨r, hr⟩ => by omega⟩
  cases F with
  | M1 j n => exact polyOfList_listGeomSum n
  | M2 j n => exact polyOfList_listXPowAddOne (n - 1)
  | M3 j n => exact polyOfList_listAltSum (n - 2)
  | N1 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ n / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    simp only [fmsQList, FMSParam.qInt, polyOfList_listMul, polyOfList_listGeomSum,
      polyOfList_listBlockGeomSum (show 1 ≤ 2 * (n / k) by omega)]
  | N2 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ (n - 1) / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    dsimp only [fmsQList, FMSParam.qInt]
    by_cases he : ((n - 1) / k) % 2 = 0
    · rw [if_pos he, if_pos ((hev_iff _).mp he), polyOfList_listMul,
        polyOfList_listBlockGeomSum hℓ, polyOfList_listBlockGeomSum (by decide)]; rfl
    · rw [if_neg he, if_neg (mt (hev_iff _).mpr he)]
      by_cases hj : j % 2 = 0
      · rw [if_pos hj, if_pos ((hev_iff j).mp hj), polyOfList_listMul, polyOfList_listMul,
          polyOfList_listAltSum, polyOfList_listBlockGeomSum (by omega), polyOfList_listGeomSum]
      · rw [if_neg hj, if_neg (mt (hev_iff j).mpr hj), polyOfList_listMul,
          polyOfList_listBlockGeomSum hℓ, polyOfList_listBlockGeomSum (by decide)]; rfl
  | N3 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ (n - 1) / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    exact polyOfList_listBlockGeomSum hℓ (k + 1)
  | N4 j k n =>
    obtain ⟨_, hn5, hk1, hkdvd, _, _, _⟩ := h
    have hℓ : 1 ≤ (n - 2) / k := by
      have hm := Nat.div_mul_cancel hkdvd; by_contra h0
      rw [Nat.not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hm; omega
    simp only [fmsQList, FMSParam.qInt, polyOfList_listMul, polyOfList_listAltSum,
      polyOfList_listBlockGeomSum (show 1 ≤ 2 * ((n - 2) / k) by omega)]

theorem polyOfList_fmsFGList {F : FMSParam} (h : F.Admissible) :
    polyOfList (fmsFGList F).1 = F.fInt ∧ polyOfList (fmsFGList F).2 = F.gInt := by
  have hm1 : polyOfList [-1, 1] = X - 1 := by simp [polyOfList]; ring
  have hp1 : polyOfList [1, 1] = X + 1 := by simp [polyOfList]; ring
  constructor
  · rw [fmsFGList, polyOfList_listMul, polyOfList_listPow, hm1, polyOfList_fmsPList h]; rfl
  · rw [fmsFGList, polyOfList_listMul, polyOfList_listPow, hp1, polyOfList_fmsQList h]; rfl

def cycFGList (mp mq : List ℕ) (d : ℕ) : List ℤ × List ℤ :=
  let k1 := d - (mp.map Nat.totient).sum
  let k2 := d - (mq.map Nat.totient).sum
  (listMul (listPow [-1, 1] k1) (listProd (mp.map cycList)),
   listMul (listPow [1, 1] k2) (listProd (mq.map cycList)))

theorem polyOfList_cycFGList (mp mq : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ mp, 3 ≤ m) (hq3 : ∀ m ∈ mq, 3 ≤ m)
    (hdisj : ∀ m ∈ mp, m ∉ mq)
    (hdp : (mp.map Nat.totient).sum < d) (hdq : (mq.map Nat.totient).sum < d)
    (hpt : ∀ m ∈ mp, isTableOrder m = true) (hqt : ∀ m ∈ mq, isTableOrder m = true) :
    (polyOfList (cycFGList mp mq d).1).map (Int.castRingHom ℝ) =
      (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).f ∧
    (polyOfList (cycFGList mp mq d).2).map (Int.castRingHom ℝ) =
      (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).g := by
  have hm1 : polyOfList [-1, 1] = X - 1 := by simp [polyOfList]; ring
  have hp1 : polyOfList [1, 1] = X + 1 := by simp [polyOfList]; ring
  have hk1 : (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).kappa1 = d - (mp.map Nat.totient).sum := by
    simp [HGM.Triple.kappa1, mkCycTriple, cycProdDefect_natDegree]
  have hk2 : (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).kappa2 = d - (mq.map Nat.totient).sum := by
    simp [HGM.Triple.kappa2, mkCycTriple, cycProdDefect_natDegree]
  constructor
  · change (polyOfList (listMul (listPow [-1, 1] (d - (mp.map Nat.totient).sum))
        (listProd (mp.map cycList)))).map (Int.castRingHom ℝ) =
      (X - 1) ^ (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).kappa1 *
        (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).p.poly
    rw [polyOfList_listMul, polyOfList_listPow, hm1, ← cycProdZ_eq_polyOfList mp hpt,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, mkCycTriple_p_map, hk1]
  · change (polyOfList (listMul (listPow [1, 1] (d - (mq.map Nat.totient).sum))
        (listProd (mq.map cycList)))).map (Int.castRingHom ℝ) =
      (X + 1) ^ (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).kappa2 *
        (mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq).q.poly
    rw [polyOfList_listMul, polyOfList_listPow, hp1, ← cycProdZ_eq_polyOfList mq hqt,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, mkCycTriple_q_map, hk2]

/-! ### 3. Dispatch table, kernel verification, and residual-box completeness -/

inductive ResidualTarget where
  | cyc (mp mq : List ℕ) (d : ℕ)
  | fms (F : FMSParam)
  deriving DecidableEq, Repr

structure DispatchEntry where
  origin : FiniteCoreOrigin
  target : ResidualTarget
  isDual : Bool
  deriving DecidableEq, Repr

def targetFGList : ResidualTarget → List ℤ × List ℤ
  | .cyc mp mq d => cycFGList mp mq d
  | .fms F => fmsFGList F

def targetValid : ResidualTarget → Bool
  | .cyc mp mq d =>
      ((mp, mq, d) ∈ allProvedCycList) && mp.all isTableOrder && mq.all isTableOrder && (d % 2 == 1)
  | .fms F => checkFMSAdmissible F

def checkSurgeryList (s : EndpointSurgery) (P0 Q0 fL gL : List ℤ) : Bool :=
  match s with
  | .S0 =>
      listEq (listMul [1, 1] fL) (listMul [-1, 1] P0) &&
      listEq (listMul [-1, 1] gL) (listMul [1, 1] Q0)
  | .S2 =>
      listEq fL (listMul [1, -2, 1] Q0) &&
      listEq gL (listMul [1, 2, 1] P0)
  | .Splus =>
      listEq fL (listMul [-1, 1] P0) &&
      listEq (listMul [-1, 1] gL) (listMul [1, 2, 1] Q0)
  | .Sminus =>
      listEq (listMul [1, 1] fL) (listMul [1, -2, 1] Q0) &&
      listEq gL (listMul [1, 1] P0)

def checkDispatchEntry (e : DispatchEntry) : Bool :=
  (1 ≤ e.origin.dilation) &&
  targetValid e.target &&
  let (P0, Q0) := originDilatedList e.origin
  let (fL, gL) := targetFGList e.target
  if e.isDual then
    checkSurgeryList e.origin.surgery P0 Q0 (listNeg (listCompNeg gL)) (listNeg (listCompNeg fL)) &&
    (2 < (listCoeff gL 1 + listCoeff fL 1).natAbs)
  else
    checkSurgeryList e.origin.surgery P0 Q0 fL gL

def residualDispatchA : List DispatchEntry := [
  ⟨⟨.inl (.A 1 1), false, 3, .S2⟩, .cyc [3] [6] 5, false⟩,
  ⟨⟨.inl (.A 1 1), true, 3, .S2⟩, .cyc [3] [6] 5, false⟩,
  ⟨⟨.inl (.A 1 1), false, 4, .Splus⟩, .fms (.N2 1 1 5), false⟩,
  ⟨⟨.inl (.A 1 1), true, 4, .Splus⟩, .fms (.N2 1 1 5), false⟩,
  ⟨⟨.inl (.A 1 1), false, 4, .Sminus⟩, .cyc [4] [8] 5, false⟩,
  ⟨⟨.inl (.A 1 1), true, 4, .Sminus⟩, .cyc [4] [8] 5, false⟩,
  ⟨⟨.inl (.A 1 1), false, 5, .S0⟩, .fms (.N1 1 1 5), false⟩,
  ⟨⟨.inl (.A 1 1), true, 5, .S0⟩, .fms (.N1 1 1 5), false⟩,
  ⟨⟨.inl (.A 1 1), false, 5, .S2⟩, .fms (.M3 5 7), false⟩,
  ⟨⟨.inl (.A 1 1), true, 5, .S2⟩, .fms (.M3 5 7), false⟩,
  ⟨⟨.inl (.A 1 1), false, 6, .Splus⟩, .fms (.N2 1 1 7), false⟩,
  ⟨⟨.inl (.A 1 1), true, 6, .Splus⟩, .fms (.N2 1 1 7), false⟩,
  ⟨⟨.inl (.A 1 1), false, 6, .Sminus⟩, .fms (.M2 3 7), false⟩,
  ⟨⟨.inl (.A 1 1), true, 6, .Sminus⟩, .fms (.M2 3 7), false⟩,
  ⟨⟨.inl (.A 1 1), false, 7, .S0⟩, .fms (.N1 1 1 7), false⟩,
  ⟨⟨.inl (.A 1 1), true, 7, .S0⟩, .fms (.N1 1 1 7), false⟩,
  ⟨⟨.inl (.A 1 1), false, 7, .S2⟩, .fms (.M3 7 9), false⟩,
  ⟨⟨.inl (.A 1 1), true, 7, .S2⟩, .fms (.M3 7 9), false⟩,
  ⟨⟨.inl (.A 1 1), false, 8, .Splus⟩, .fms (.N2 1 1 9), false⟩,
  ⟨⟨.inl (.A 1 1), true, 8, .Splus⟩, .fms (.N2 1 1 9), false⟩,
  ⟨⟨.inl (.A 1 1), false, 8, .Sminus⟩, .fms (.M2 4 9), false⟩,
  ⟨⟨.inl (.A 1 1), true, 8, .Sminus⟩, .fms (.M2 4 9), false⟩,
  ⟨⟨.inl (.A 1 1), false, 9, .S0⟩, .fms (.N1 1 1 9), false⟩,
  ⟨⟨.inl (.A 1 1), true, 9, .S0⟩, .fms (.N1 1 1 9), false⟩,
  ⟨⟨.inl (.A 2 1), false, 2, .Splus⟩, .fms (.N2 1 2 5), false⟩,
  ⟨⟨.inl (.A 2 1), true, 2, .Splus⟩, .cyc [4] [12] 5, true⟩,
  ⟨⟨.inl (.A 2 1), false, 2, .Sminus⟩, .cyc [4] [3, 6] 5, false⟩,
  ⟨⟨.inl (.A 2 1), true, 2, .Sminus⟩, .cyc [4] [12] 5, false⟩,
  ⟨⟨.inl (.A 2 1), false, 3, .Splus⟩, .fms (.N2 1 2 7), false⟩,
  ⟨⟨.inl (.A 2 1), true, 3, .Splus⟩, .cyc [3, 6] [9] 7, true⟩,
  ⟨⟨.inl (.A 2 1), false, 3, .Sminus⟩, .cyc [3, 6] [9] 7, false⟩,
  ⟨⟨.inl (.A 2 1), true, 3, .Sminus⟩, .fms (.N2 1 2 7), true⟩,
  ⟨⟨.inl (.A 2 1), false, 4, .Splus⟩, .fms (.N2 1 2 9), false⟩,
  ⟨⟨.inl (.A 2 1), true, 4, .Splus⟩, .cyc [4, 8] [24] 9, true⟩,
  ⟨⟨.inl (.A 2 1), false, 4, .Sminus⟩, .fms (.N3 1 2 9), false⟩,
  ⟨⟨.inl (.A 2 1), true, 4, .Sminus⟩, .cyc [4, 8] [24] 9, false⟩,
  ⟨⟨.inl (.A 3 1), false, 1, .S2⟩, .fms (.N4 1 3 5), false⟩,
  ⟨⟨.inl (.A 3 1), true, 1, .S2⟩, .cyc [4] [6] 5, false⟩,
  ⟨⟨.inl (.A 3 1), false, 2, .Splus⟩, .fms (.N2 1 3 7), false⟩,
  ⟨⟨.inl (.A 3 1), true, 2, .Splus⟩, .cyc [8] [4, 12] 7, true⟩,
  ⟨⟨.inl (.A 3 1), false, 2, .Sminus⟩, .cyc [3, 6] [4, 8] 7, false⟩,
  ⟨⟨.inl (.A 3 1), true, 2, .Sminus⟩, .cyc [8] [4, 12] 7, false⟩,
  ⟨⟨.inl (.A 3 1), false, 3, .S0⟩, .fms (.M1 3 9), false⟩,
  ⟨⟨.inl (.A 3 1), true, 3, .S0⟩, .fms (.N1 1 3 9), false⟩,
  ⟨⟨.inl (.A 4 1), false, 1, .Splus⟩, .fms (.N2 1 4 5), false⟩,
  ⟨⟨.inl (.A 4 1), true, 1, .Splus⟩, .cyc [4] [5] 5, true⟩,
  ⟨⟨.inl (.A 4 1), false, 1, .Sminus⟩, .cyc [4] [5] 5, false⟩,
  ⟨⟨.inl (.A 4 1), true, 1, .Sminus⟩, .fms (.N2 1 4 5), true⟩,
  ⟨⟨.inl (.A 4 1), false, 2, .Splus⟩, .fms (.N2 1 4 9), false⟩,
  ⟨⟨.inl (.A 4 1), true, 2, .Splus⟩, .cyc [4, 8] [20] 9, true⟩,
  ⟨⟨.inl (.A 4 1), false, 2, .Sminus⟩, .cyc [4, 8] [5, 10] 9, false⟩,
  ⟨⟨.inl (.A 4 1), true, 2, .Sminus⟩, .cyc [4, 8] [20] 9, false⟩,
  ⟨⟨.inl (.A 4 2), false, 1, .Splus⟩, .fms (.N2 2 4 5), false⟩,
  ⟨⟨.inl (.A 4 2), true, 1, .Splus⟩, .cyc [3] [5] 5, true⟩,
  ⟨⟨.inl (.A 4 2), false, 1, .Sminus⟩, .cyc [3] [5] 5, false⟩,
  ⟨⟨.inl (.A 4 2), true, 1, .Sminus⟩, .cyc [6] [10] 5, false⟩,
  ⟨⟨.inl (.A 4 2), false, 2, .Splus⟩, .fms (.N2 2 4 9), false⟩,
  ⟨⟨.inl (.A 4 2), true, 2, .Splus⟩, .cyc [4, 12] [20] 9, true⟩,
  ⟨⟨.inl (.A 4 2), false, 2, .Sminus⟩, .fms (.N3 2 4 9), false⟩,
  ⟨⟨.inl (.A 4 2), true, 2, .Sminus⟩, .cyc [4, 12] [20] 9, false⟩,
  ⟨⟨.inl (.A 5 1), false, 1, .S0⟩, .fms (.N1 1 5 5), true⟩,
  ⟨⟨.inl (.A 5 1), true, 1, .S0⟩, .fms (.N1 1 5 5), false⟩,
  ⟨⟨.inl (.A 5 1), false, 1, .S2⟩, .fms (.N4 1 5 7), false⟩,
  ⟨⟨.inl (.A 5 1), true, 1, .S2⟩, .cyc [3, 6] [10] 7, false⟩,
  ⟨⟨.inl (.A 6 1), false, 1, .Splus⟩, .fms (.N2 1 6 7), false⟩,
  ⟨⟨.inl (.A 6 1), true, 1, .Splus⟩, .cyc [3, 6] [7] 7, true⟩,
  ⟨⟨.inl (.A 6 1), false, 1, .Sminus⟩, .cyc [3, 6] [7] 7, false⟩,
  ⟨⟨.inl (.A 6 1), true, 1, .Sminus⟩, .fms (.N2 1 6 7), true⟩,
  ⟨⟨.inl (.A 6 2), false, 1, .Splus⟩, .fms (.N2 2 6 7), false⟩,
  ⟨⟨.inl (.A 6 2), true, 1, .Splus⟩, .cyc [5] [7] 7, true⟩,
  ⟨⟨.inl (.A 6 2), false, 1, .Sminus⟩, .cyc [5] [7] 7, false⟩,
  ⟨⟨.inl (.A 6 2), true, 1, .Sminus⟩, .cyc [10] [14] 7, false⟩,
  ⟨⟨.inl (.A 6 3), false, 1, .Splus⟩, .fms (.N2 3 6 7), false⟩,
  ⟨⟨.inl (.A 6 3), true, 1, .Splus⟩, .cyc [3, 4] [7] 7, true⟩,
  ⟨⟨.inl (.A 6 3), false, 1, .Sminus⟩, .cyc [3, 4] [7] 7, false⟩,
  ⟨⟨.inl (.A 6 3), true, 1, .Sminus⟩, .fms (.N2 3 6 7), true⟩,
  ⟨⟨.inl (.A 7 1), false, 1, .S0⟩, .fms (.N1 1 7 7), true⟩,
  ⟨⟨.inl (.A 7 1), true, 1, .S0⟩, .fms (.N1 1 7 7), false⟩,
  ⟨⟨.inl (.A 7 1), false, 1, .S2⟩, .fms (.N4 1 7 9), false⟩,
  ⟨⟨.inl (.A 7 1), true, 1, .S2⟩, .cyc [4, 8] [14] 9, false⟩,
  ⟨⟨.inl (.A 7 3), false, 1, .S0⟩, .fms (.N1 3 7 7), true⟩,
  ⟨⟨.inl (.A 7 3), true, 1, .S0⟩, .fms (.N1 3 7 7), false⟩,
  ⟨⟨.inl (.A 7 3), false, 1, .S2⟩, .fms (.N4 3 7 9), false⟩,
  ⟨⟨.inl (.A 7 3), true, 1, .S2⟩, .cyc [4, 8] [6, 10] 9, false⟩,
  ⟨⟨.inl (.A 8 1), false, 1, .Splus⟩, .fms (.N2 1 8 9), false⟩,
  ⟨⟨.inl (.A 8 1), true, 1, .Splus⟩, .cyc [4, 8] [3, 9] 9, true⟩,
  ⟨⟨.inl (.A 8 1), false, 1, .Sminus⟩, .cyc [4, 8] [3, 9] 9, false⟩,
  ⟨⟨.inl (.A 8 1), true, 1, .Sminus⟩, .fms (.N2 1 8 9), true⟩,
  ⟨⟨.inl (.A 8 2), false, 1, .Splus⟩, .fms (.N2 2 8 9), false⟩,
  ⟨⟨.inl (.A 8 2), true, 1, .Splus⟩, .cyc [7] [3, 9] 9, true⟩,
  ⟨⟨.inl (.A 8 2), false, 1, .Sminus⟩, .cyc [7] [3, 9] 9, false⟩,
  ⟨⟨.inl (.A 8 2), true, 1, .Sminus⟩, .cyc [14] [6, 18] 9, false⟩,
  ⟨⟨.inl (.A 8 4), false, 1, .Splus⟩, .fms (.N2 4 8 9), false⟩,
  ⟨⟨.inl (.A 8 4), true, 1, .Splus⟩, .fms (.N3 4 8 9), true⟩,
  ⟨⟨.inl (.A 8 4), false, 1, .Sminus⟩, .fms (.N3 4 8 9), false⟩,
  ⟨⟨.inl (.A 8 4), true, 1, .Sminus⟩, .fms (.N2 4 8 9), true⟩,
  ⟨⟨.inl (.A 9 1), false, 1, .S0⟩, .fms (.N1 1 9 9), true⟩,
  ⟨⟨.inl (.A 9 1), true, 1, .S0⟩, .fms (.N1 1 9 9), false⟩,
  ⟨⟨.inl (.A 9 3), false, 1, .S0⟩, .fms (.N1 3 9 9), true⟩,
  ⟨⟨.inl (.A 9 3), true, 1, .S0⟩, .fms (.N1 3 9 9), false⟩
]

def residualDispatchD : List DispatchEntry := [
  ⟨⟨.inl (.D 3 1), false, 1, .S2⟩, .cyc [4] [6] 5, false⟩,
  ⟨⟨.inl (.D 3 1), true, 1, .S2⟩, .fms (.N4 1 3 5), false⟩,
  ⟨⟨.inl (.D 3 1), false, 2, .Splus⟩, .cyc [8] [4, 12] 7, true⟩,
  ⟨⟨.inl (.D 3 1), true, 2, .Splus⟩, .fms (.N2 1 3 7), false⟩,
  ⟨⟨.inl (.D 3 1), false, 2, .Sminus⟩, .cyc [8] [4, 12] 7, false⟩,
  ⟨⟨.inl (.D 3 1), true, 2, .Sminus⟩, .cyc [3, 6] [4, 8] 7, false⟩,
  ⟨⟨.inl (.D 3 1), false, 3, .S0⟩, .fms (.N1 1 3 9), false⟩,
  ⟨⟨.inl (.D 3 1), true, 3, .S0⟩, .fms (.M1 3 9), false⟩,
  ⟨⟨.inl (.D 4 1), false, 1, .Splus⟩, .cyc [3] [8] 5, true⟩,
  ⟨⟨.inl (.D 4 1), true, 1, .Splus⟩, .cyc [6] [8] 5, true⟩,
  ⟨⟨.inl (.D 4 1), false, 1, .Sminus⟩, .cyc [6] [8] 5, false⟩,
  ⟨⟨.inl (.D 4 1), true, 1, .Sminus⟩, .cyc [3] [8] 5, false⟩,
  ⟨⟨.inl (.D 4 1), false, 2, .Splus⟩, .cyc [4, 12] [16] 9, true⟩,
  ⟨⟨.inl (.D 4 1), true, 2, .Splus⟩, .fms (.M2 6 9), true⟩,
  ⟨⟨.inl (.D 4 1), false, 2, .Sminus⟩, .cyc [4, 12] [16] 9, false⟩,
  ⟨⟨.inl (.D 4 1), true, 2, .Sminus⟩, .fms (.M2 6 9), false⟩,
  ⟨⟨.inl (.D 4 3), false, 1, .Splus⟩, .cyc [6] [8] 5, true⟩,
  ⟨⟨.inl (.D 4 3), true, 1, .Splus⟩, .cyc [3] [8] 5, true⟩,
  ⟨⟨.inl (.D 4 3), false, 1, .Sminus⟩, .cyc [3] [8] 5, false⟩,
  ⟨⟨.inl (.D 4 3), true, 1, .Sminus⟩, .cyc [6] [8] 5, false⟩,
  ⟨⟨.inl (.D 4 3), false, 2, .Splus⟩, .fms (.M2 6 9), true⟩,
  ⟨⟨.inl (.D 4 3), true, 2, .Splus⟩, .cyc [4, 12] [16] 9, true⟩,
  ⟨⟨.inl (.D 4 3), false, 2, .Sminus⟩, .fms (.M2 6 9), false⟩,
  ⟨⟨.inl (.D 4 3), true, 2, .Sminus⟩, .cyc [4, 12] [16] 9, false⟩,
  ⟨⟨.inl (.D 5 1), false, 1, .S0⟩, .fms (.M1 1 5), true⟩,
  ⟨⟨.inl (.D 5 1), true, 1, .S0⟩, .fms (.M1 1 5), false⟩,
  ⟨⟨.inl (.D 5 1), false, 1, .S2⟩, .cyc [8] [10] 7, false⟩,
  ⟨⟨.inl (.D 5 1), true, 1, .S2⟩, .cyc [8] [10] 7, true⟩,
  ⟨⟨.inl (.D 5 3), false, 1, .S0⟩, .fms (.M1 3 5), true⟩,
  ⟨⟨.inl (.D 5 3), true, 1, .S0⟩, .fms (.M1 3 5), false⟩,
  ⟨⟨.inl (.D 5 3), false, 1, .S2⟩, .fms (.M3 3 7), false⟩,
  ⟨⟨.inl (.D 5 3), true, 1, .S2⟩, .cyc [5] [4, 6] 7, false⟩,
  ⟨⟨.inl (.D 6 1), false, 1, .Splus⟩, .fms (.M2 5 7), true⟩,
  ⟨⟨.inl (.D 6 1), true, 1, .Splus⟩, .cyc [10] [4, 12] 7, true⟩,
  ⟨⟨.inl (.D 6 1), false, 1, .Sminus⟩, .cyc [10] [4, 12] 7, false⟩,
  ⟨⟨.inl (.D 6 1), true, 1, .Sminus⟩, .fms (.M2 5 7), false⟩,
  ⟨⟨.inl (.D 6 5), false, 1, .Splus⟩, .cyc [10] [4, 12] 7, true⟩,
  ⟨⟨.inl (.D 6 5), true, 1, .Splus⟩, .fms (.M2 5 7), true⟩,
  ⟨⟨.inl (.D 6 5), false, 1, .Sminus⟩, .fms (.M2 5 7), false⟩,
  ⟨⟨.inl (.D 6 5), true, 1, .Sminus⟩, .cyc [10] [4, 12] 7, false⟩,
  ⟨⟨.inl (.D 7 1), false, 1, .S0⟩, .fms (.M1 1 7), true⟩,
  ⟨⟨.inl (.D 7 1), true, 1, .S0⟩, .fms (.M1 1 7), false⟩,
  ⟨⟨.inl (.D 7 1), false, 1, .S2⟩, .cyc [4, 12] [14] 9, false⟩,
  ⟨⟨.inl (.D 7 1), true, 1, .S2⟩, .cyc [4, 12] [14] 9, true⟩,
  ⟨⟨.inl (.D 7 3), false, 1, .S0⟩, .fms (.M1 3 7), true⟩,
  ⟨⟨.inl (.D 7 3), true, 1, .S0⟩, .fms (.M1 3 7), false⟩,
  ⟨⟨.inl (.D 7 3), false, 1, .S2⟩, .cyc [3, 8] [14] 9, false⟩,
  ⟨⟨.inl (.D 7 3), true, 1, .S2⟩, .cyc [3, 8] [14] 9, true⟩,
  ⟨⟨.inl (.D 7 5), false, 1, .S0⟩, .fms (.M1 5 7), true⟩,
  ⟨⟨.inl (.D 7 5), true, 1, .S0⟩, .fms (.M1 5 7), false⟩,
  ⟨⟨.inl (.D 7 5), false, 1, .S2⟩, .fms (.M3 5 9), false⟩,
  ⟨⟨.inl (.D 7 5), true, 1, .S2⟩, .cyc [7] [4, 10] 9, false⟩,
  ⟨⟨.inl (.D 8 1), false, 1, .Splus⟩, .fms (.M2 7 9), true⟩,
  ⟨⟨.inl (.D 8 1), true, 1, .Splus⟩, .cyc [14] [16] 9, true⟩,
  ⟨⟨.inl (.D 8 1), false, 1, .Sminus⟩, .cyc [14] [16] 9, false⟩,
  ⟨⟨.inl (.D 8 1), true, 1, .Sminus⟩, .fms (.M2 7 9), false⟩,
  ⟨⟨.inl (.D 8 3), false, 1, .Splus⟩, .fms (.M2 5 9), true⟩,
  ⟨⟨.inl (.D 8 3), true, 1, .Splus⟩, .fms (.M2 3 9), true⟩,
  ⟨⟨.inl (.D 8 3), false, 1, .Sminus⟩, .fms (.M2 3 9), false⟩,
  ⟨⟨.inl (.D 8 3), true, 1, .Sminus⟩, .fms (.M2 5 9), false⟩,
  ⟨⟨.inl (.D 8 5), false, 1, .Splus⟩, .fms (.M2 3 9), true⟩,
  ⟨⟨.inl (.D 8 5), true, 1, .Splus⟩, .fms (.M2 5 9), true⟩,
  ⟨⟨.inl (.D 8 5), false, 1, .Sminus⟩, .fms (.M2 5 9), false⟩,
  ⟨⟨.inl (.D 8 5), true, 1, .Sminus⟩, .fms (.M2 3 9), false⟩,
  ⟨⟨.inl (.D 8 7), false, 1, .Splus⟩, .cyc [14] [16] 9, true⟩,
  ⟨⟨.inl (.D 8 7), true, 1, .Splus⟩, .fms (.M2 7 9), true⟩,
  ⟨⟨.inl (.D 8 7), false, 1, .Sminus⟩, .fms (.M2 7 9), false⟩,
  ⟨⟨.inl (.D 8 7), true, 1, .Sminus⟩, .cyc [14] [16] 9, false⟩,
  ⟨⟨.inl (.D 9 1), false, 1, .S0⟩, .fms (.M1 1 9), true⟩,
  ⟨⟨.inl (.D 9 1), true, 1, .S0⟩, .fms (.M1 1 9), false⟩,
  ⟨⟨.inl (.D 9 5), false, 1, .S0⟩, .fms (.M1 5 9), true⟩,
  ⟨⟨.inl (.D 9 5), true, 1, .S0⟩, .fms (.M1 5 9), false⟩,
  ⟨⟨.inl (.D 9 7), false, 1, .S0⟩, .fms (.M1 7 9), true⟩,
  ⟨⟨.inl (.D 9 7), true, 1, .S0⟩, .fms (.M1 7 9), false⟩
]

def residualDispatchS : List DispatchEntry := [
  ⟨⟨.inr .A, false, 1, .Splus⟩, .cyc [6] [12] 5, true⟩,
  ⟨⟨.inr .A, true, 1, .Splus⟩, .cyc [3] [12] 5, true⟩,
  ⟨⟨.inr .A, false, 1, .Sminus⟩, .cyc [3] [12] 5, false⟩,
  ⟨⟨.inr .A, true, 1, .Sminus⟩, .cyc [6] [12] 5, false⟩,
  ⟨⟨.inr .A, false, 2, .Splus⟩, .cyc [3, 4, 6] [24] 9, true⟩,
  ⟨⟨.inr .A, true, 2, .Splus⟩, .cyc [4, 12] [24] 9, true⟩,
  ⟨⟨.inr .A, false, 2, .Sminus⟩, .cyc [3, 4, 6] [24] 9, false⟩,
  ⟨⟨.inr .A, true, 2, .Sminus⟩, .cyc [4, 12] [24] 9, false⟩,
  ⟨⟨.inr .B, false, 1, .Splus⟩, .cyc [8] [6, 12] 7, true⟩,
  ⟨⟨.inr .B, true, 1, .Splus⟩, .cyc [8] [3, 12] 7, true⟩,
  ⟨⟨.inr .B, false, 1, .Sminus⟩, .cyc [8] [3, 12] 7, false⟩,
  ⟨⟨.inr .B, true, 1, .Sminus⟩, .cyc [8] [6, 12] 7, false⟩,
  ⟨⟨.inr .B, false, 2, .Splus⟩, .cyc [4, 16] [3, 6, 24] 13, true⟩,
  ⟨⟨.inr .B, true, 2, .Splus⟩, .cyc [4, 16] [12, 24] 13, true⟩,
  ⟨⟨.inr .B, false, 2, .Sminus⟩, .cyc [4, 16] [3, 6, 24] 13, false⟩,
  ⟨⟨.inr .B, true, 2, .Sminus⟩, .cyc [4, 16] [12, 24] 13, false⟩,
  ⟨⟨.inr .C, false, 1, .Splus⟩, .cyc [10] [6, 12] 7, true⟩,
  ⟨⟨.inr .C, true, 1, .Splus⟩, .cyc [5] [3, 12] 7, true⟩,
  ⟨⟨.inr .C, false, 1, .Sminus⟩, .cyc [5] [3, 12] 7, false⟩,
  ⟨⟨.inr .C, true, 1, .Sminus⟩, .cyc [10] [6, 12] 7, false⟩,
  ⟨⟨.inr .C, false, 2, .Splus⟩, .cyc [4, 5, 10] [3, 6, 24] 13, true⟩,
  ⟨⟨.inr .C, true, 2, .Splus⟩, .cyc [4, 20] [12, 24] 13, true⟩,
  ⟨⟨.inr .C, false, 2, .Sminus⟩, .cyc [4, 5, 10] [3, 6, 24] 13, false⟩,
  ⟨⟨.inr .C, true, 2, .Sminus⟩, .cyc [4, 20] [12, 24] 13, false⟩,
  ⟨⟨.inr .D, false, 1, .Splus⟩, .cyc [3, 4] [18] 7, true⟩,
  ⟨⟨.inr .D, true, 1, .Splus⟩, .cyc [4, 6] [9] 7, true⟩,
  ⟨⟨.inr .D, false, 1, .Sminus⟩, .cyc [4, 6] [9] 7, false⟩,
  ⟨⟨.inr .D, true, 1, .Sminus⟩, .cyc [3, 4] [18] 7, false⟩,
  ⟨⟨.inr .D, false, 2, .Splus⟩, .cyc [4, 8, 12] [9, 18] 13, true⟩,
  ⟨⟨.inr .D, true, 2, .Splus⟩, .cyc [3, 4, 6, 8] [36] 13, true⟩,
  ⟨⟨.inr .D, false, 2, .Sminus⟩, .cyc [4, 8, 12] [9, 18] 13, false⟩,
  ⟨⟨.inr .D, true, 2, .Sminus⟩, .cyc [3, 4, 6, 8] [36] 13, false⟩,
  ⟨⟨.inr .E, false, 1, .Splus⟩, .cyc [8] [18] 7, true⟩,
  ⟨⟨.inr .E, true, 1, .Splus⟩, .cyc [8] [9] 7, true⟩,
  ⟨⟨.inr .E, false, 1, .Sminus⟩, .cyc [8] [9] 7, false⟩,
  ⟨⟨.inr .E, true, 1, .Sminus⟩, .cyc [8] [18] 7, false⟩,
  ⟨⟨.inr .E, false, 2, .Splus⟩, .cyc [4, 16] [9, 18] 13, true⟩,
  ⟨⟨.inr .E, true, 2, .Splus⟩, .cyc [4, 16] [36] 13, true⟩,
  ⟨⟨.inr .E, false, 2, .Sminus⟩, .cyc [4, 16] [9, 18] 13, false⟩,
  ⟨⟨.inr .E, true, 2, .Sminus⟩, .cyc [4, 16] [36] 13, false⟩,
  ⟨⟨.inr .F, false, 1, .Splus⟩, .cyc [10] [18] 7, true⟩,
  ⟨⟨.inr .F, true, 1, .Splus⟩, .cyc [5] [9] 7, true⟩,
  ⟨⟨.inr .F, false, 1, .Sminus⟩, .cyc [5] [9] 7, false⟩,
  ⟨⟨.inr .F, true, 1, .Sminus⟩, .cyc [10] [18] 7, false⟩,
  ⟨⟨.inr .F, false, 2, .Splus⟩, .cyc [4, 5, 10] [9, 18] 13, true⟩,
  ⟨⟨.inr .F, true, 2, .Splus⟩, .cyc [4, 20] [36] 13, true⟩,
  ⟨⟨.inr .F, false, 2, .Sminus⟩, .cyc [4, 5, 10] [9, 18] 13, false⟩,
  ⟨⟨.inr .F, true, 2, .Sminus⟩, .cyc [4, 20] [36] 13, false⟩,
  ⟨⟨.inr .G, false, 1, .S0⟩, .cyc [18] [3, 12] 7, false⟩,
  ⟨⟨.inr .G, true, 1, .S0⟩, .cyc [18] [3, 12] 7, true⟩,
  ⟨⟨.inr .G, false, 1, .S2⟩, .cyc [3, 12] [18] 9, false⟩,
  ⟨⟨.inr .G, true, 1, .S2⟩, .cyc [3, 12] [18] 9, true⟩,
  ⟨⟨.inr .G, false, 2, .Splus⟩, .cyc [3, 6, 24] [4, 36] 15, true⟩,
  ⟨⟨.inr .G, true, 2, .Splus⟩, .cyc [9, 18] [4, 12, 24] 15, true⟩,
  ⟨⟨.inr .G, false, 2, .Sminus⟩, .cyc [3, 6, 24] [4, 36] 15, false⟩,
  ⟨⟨.inr .G, true, 2, .Sminus⟩, .cyc [9, 18] [4, 12, 24] 15, false⟩,
  ⟨⟨.inr .H, false, 1, .S0⟩, .cyc [18] [3, 5] 7, false⟩,
  ⟨⟨.inr .H, true, 1, .S0⟩, .cyc [18] [3, 5] 7, true⟩,
  ⟨⟨.inr .H, false, 1, .S2⟩, .cyc [9] [6, 10] 9, true⟩,
  ⟨⟨.inr .H, true, 1, .S2⟩, .cyc [9] [6, 10] 9, false⟩,
  ⟨⟨.inr .H, false, 2, .Splus⟩, .cyc [3, 5, 6, 10] [4, 36] 15, true⟩,
  ⟨⟨.inr .H, true, 2, .Splus⟩, .cyc [9, 18] [4, 12, 20] 15, true⟩,
  ⟨⟨.inr .H, false, 2, .Sminus⟩, .cyc [3, 5, 6, 10] [4, 36] 15, false⟩,
  ⟨⟨.inr .H, true, 2, .Sminus⟩, .cyc [9, 18] [4, 12, 20] 15, false⟩,
  ⟨⟨.inr .I, false, 1, .S0⟩, .cyc [18] [7] 7, false⟩,
  ⟨⟨.inr .I, true, 1, .S0⟩, .cyc [18] [7] 7, true⟩,
  ⟨⟨.inr .I, false, 1, .S2⟩, .cyc [9] [14] 9, true⟩,
  ⟨⟨.inr .I, true, 1, .S2⟩, .cyc [9] [14] 9, false⟩,
  ⟨⟨.inr .I, false, 2, .Splus⟩, .cyc [7, 14] [4, 36] 15, true⟩,
  ⟨⟨.inr .I, true, 2, .Splus⟩, .cyc [9, 18] [4, 28] 15, true⟩,
  ⟨⟨.inr .I, false, 2, .Sminus⟩, .cyc [7, 14] [4, 36] 15, false⟩,
  ⟨⟨.inr .I, true, 2, .Sminus⟩, .cyc [9, 18] [4, 28] 15, false⟩,
  ⟨⟨.inr .J, false, 1, .S0⟩, .cyc [14] [3, 12] 7, false⟩,
  ⟨⟨.inr .J, true, 1, .S0⟩, .cyc [14] [3, 12] 7, true⟩,
  ⟨⟨.inr .J, false, 1, .S2⟩, .cyc [3, 12] [14] 9, false⟩,
  ⟨⟨.inr .J, true, 1, .S2⟩, .cyc [3, 12] [14] 9, true⟩,
  ⟨⟨.inr .J, false, 2, .Splus⟩, .cyc [3, 6, 24] [4, 28] 15, true⟩,
  ⟨⟨.inr .J, true, 2, .Splus⟩, .cyc [7, 14] [4, 12, 24] 15, true⟩,
  ⟨⟨.inr .J, false, 2, .Sminus⟩, .cyc [3, 6, 24] [4, 28] 15, false⟩,
  ⟨⟨.inr .J, true, 2, .Sminus⟩, .cyc [7, 14] [4, 12, 24] 15, false⟩,
  ⟨⟨.inr .K, false, 1, .S0⟩, .cyc [14] [3, 5] 7, false⟩,
  ⟨⟨.inr .K, true, 1, .S0⟩, .cyc [14] [3, 5] 7, true⟩,
  ⟨⟨.inr .K, false, 1, .S2⟩, .cyc [7] [6, 10] 9, true⟩,
  ⟨⟨.inr .K, true, 1, .S2⟩, .cyc [7] [6, 10] 9, false⟩,
  ⟨⟨.inr .K, false, 2, .Splus⟩, .cyc [3, 5, 6, 10] [4, 28] 15, true⟩,
  ⟨⟨.inr .K, true, 2, .Splus⟩, .cyc [7, 14] [4, 12, 20] 15, true⟩,
  ⟨⟨.inr .K, false, 2, .Sminus⟩, .cyc [3, 5, 6, 10] [4, 28] 15, false⟩,
  ⟨⟨.inr .K, true, 2, .Sminus⟩, .cyc [7, 14] [4, 12, 20] 15, false⟩,
  ⟨⟨.inr .L, false, 1, .Splus⟩, .cyc [9] [15] 9, true⟩,
  ⟨⟨.inr .L, true, 1, .Splus⟩, .cyc [18] [30] 9, true⟩,
  ⟨⟨.inr .L, false, 1, .Sminus⟩, .cyc [18] [30] 9, false⟩,
  ⟨⟨.inr .L, true, 1, .Sminus⟩, .cyc [9] [15] 9, false⟩,
  ⟨⟨.inr .L, false, 2, .Splus⟩, .cyc [4, 36] [60] 17, true⟩,
  ⟨⟨.inr .L, true, 2, .Splus⟩, .cyc [4, 9, 18] [15, 30] 17, true⟩,
  ⟨⟨.inr .L, false, 2, .Sminus⟩, .cyc [4, 36] [60] 17, false⟩,
  ⟨⟨.inr .L, true, 2, .Sminus⟩, .cyc [4, 9, 18] [15, 30] 17, false⟩,
  ⟨⟨.inr .M, false, 1, .Splus⟩, .cyc [6, 12] [15] 9, true⟩,
  ⟨⟨.inr .M, true, 1, .Splus⟩, .cyc [3, 12] [30] 9, true⟩,
  ⟨⟨.inr .M, false, 1, .Sminus⟩, .cyc [3, 12] [30] 9, false⟩,
  ⟨⟨.inr .M, true, 1, .Sminus⟩, .cyc [6, 12] [15] 9, false⟩,
  ⟨⟨.inr .M, false, 2, .Splus⟩, .cyc [3, 4, 6, 24] [60] 17, true⟩,
  ⟨⟨.inr .M, true, 2, .Splus⟩, .cyc [4, 12, 24] [15, 30] 17, true⟩,
  ⟨⟨.inr .M, false, 2, .Sminus⟩, .cyc [3, 4, 6, 24] [60] 17, false⟩,
  ⟨⟨.inr .M, true, 2, .Sminus⟩, .cyc [4, 12, 24] [15, 30] 17, false⟩,
  ⟨⟨.inr .N, false, 1, .Splus⟩, .cyc [6, 8] [15] 9, true⟩,
  ⟨⟨.inr .N, true, 1, .Splus⟩, .cyc [3, 8] [30] 9, true⟩,
  ⟨⟨.inr .N, false, 1, .Sminus⟩, .cyc [3, 8] [30] 9, false⟩,
  ⟨⟨.inr .N, true, 1, .Sminus⟩, .cyc [6, 8] [15] 9, false⟩,
  ⟨⟨.inr .N, false, 2, .Splus⟩, .cyc [3, 4, 6, 16] [60] 17, true⟩,
  ⟨⟨.inr .N, true, 2, .Splus⟩, .cyc [4, 12, 16] [15, 30] 17, true⟩,
  ⟨⟨.inr .N, false, 2, .Sminus⟩, .cyc [3, 4, 6, 16] [60] 17, false⟩,
  ⟨⟨.inr .N, true, 2, .Sminus⟩, .cyc [4, 12, 16] [15, 30] 17, false⟩,
  ⟨⟨.inr .O, false, 1, .Splus⟩, .cyc [4, 10] [15] 9, true⟩,
  ⟨⟨.inr .O, true, 1, .Splus⟩, .cyc [4, 5] [30] 9, true⟩,
  ⟨⟨.inr .O, false, 1, .Sminus⟩, .cyc [4, 5] [30] 9, false⟩,
  ⟨⟨.inr .O, true, 1, .Sminus⟩, .cyc [4, 10] [15] 9, false⟩,
  ⟨⟨.inr .O, false, 2, .Splus⟩, .cyc [4, 5, 8, 10] [60] 17, true⟩,
  ⟨⟨.inr .O, true, 2, .Splus⟩, .cyc [4, 8, 20] [15, 30] 17, true⟩,
  ⟨⟨.inr .O, false, 2, .Sminus⟩, .cyc [4, 5, 8, 10] [60] 17, false⟩,
  ⟨⟨.inr .O, true, 2, .Sminus⟩, .cyc [4, 8, 20] [15, 30] 17, false⟩,
  ⟨⟨.inr .P, false, 1, .Splus⟩, .cyc [6, 10] [15] 9, true⟩,
  ⟨⟨.inr .P, true, 1, .Splus⟩, .cyc [3, 5] [30] 9, true⟩,
  ⟨⟨.inr .P, false, 1, .Sminus⟩, .cyc [3, 5] [30] 9, false⟩,
  ⟨⟨.inr .P, true, 1, .Sminus⟩, .cyc [6, 10] [15] 9, false⟩,
  ⟨⟨.inr .P, false, 2, .Splus⟩, .cyc [3, 4, 5, 6, 10] [60] 17, true⟩,
  ⟨⟨.inr .P, true, 2, .Splus⟩, .cyc [4, 12, 20] [15, 30] 17, true⟩,
  ⟨⟨.inr .P, false, 2, .Sminus⟩, .cyc [3, 4, 5, 6, 10] [60] 17, false⟩,
  ⟨⟨.inr .P, true, 2, .Sminus⟩, .cyc [4, 12, 20] [15, 30] 17, false⟩,
  ⟨⟨.inr .Q, false, 1, .Splus⟩, .cyc [14] [15] 9, true⟩,
  ⟨⟨.inr .Q, true, 1, .Splus⟩, .cyc [7] [30] 9, true⟩,
  ⟨⟨.inr .Q, false, 1, .Sminus⟩, .cyc [7] [30] 9, false⟩,
  ⟨⟨.inr .Q, true, 1, .Sminus⟩, .cyc [14] [15] 9, false⟩,
  ⟨⟨.inr .Q, false, 2, .Splus⟩, .cyc [4, 7, 14] [60] 17, true⟩,
  ⟨⟨.inr .Q, true, 2, .Splus⟩, .cyc [4, 28] [15, 30] 17, true⟩,
  ⟨⟨.inr .Q, false, 2, .Sminus⟩, .cyc [4, 7, 14] [60] 17, false⟩,
  ⟨⟨.inr .Q, true, 2, .Sminus⟩, .cyc [4, 28] [15, 30] 17, false⟩,
  ⟨⟨.inr .R, false, 1, .Splus⟩, .cyc [4, 12] [15] 9, true⟩,
  ⟨⟨.inr .R, true, 1, .Splus⟩, .cyc [4, 12] [30] 9, true⟩,
  ⟨⟨.inr .R, false, 1, .Sminus⟩, .cyc [4, 12] [30] 9, false⟩,
  ⟨⟨.inr .R, true, 1, .Sminus⟩, .cyc [4, 12] [15] 9, false⟩,
  ⟨⟨.inr .R, false, 2, .Splus⟩, .cyc [4, 8, 24] [60] 17, true⟩,
  ⟨⟨.inr .R, true, 2, .Splus⟩, .cyc [4, 8, 24] [15, 30] 17, true⟩,
  ⟨⟨.inr .R, false, 2, .Sminus⟩, .cyc [4, 8, 24] [60] 17, false⟩,
  ⟨⟨.inr .R, true, 2, .Sminus⟩, .cyc [4, 8, 24] [15, 30] 17, false⟩,
  ⟨⟨.inr .S, false, 1, .Splus⟩, .cyc [4, 8] [15] 9, true⟩,
  ⟨⟨.inr .S, true, 1, .Splus⟩, .cyc [4, 8] [30] 9, true⟩,
  ⟨⟨.inr .S, false, 1, .Sminus⟩, .cyc [4, 8] [30] 9, false⟩,
  ⟨⟨.inr .S, true, 1, .Sminus⟩, .cyc [4, 8] [15] 9, false⟩,
  ⟨⟨.inr .S, false, 2, .Splus⟩, .cyc [4, 8, 16] [60] 17, true⟩,
  ⟨⟨.inr .S, true, 2, .Splus⟩, .cyc [4, 8, 16] [15, 30] 17, true⟩,
  ⟨⟨.inr .S, false, 2, .Sminus⟩, .cyc [4, 8, 16] [60] 17, false⟩,
  ⟨⟨.inr .S, true, 2, .Sminus⟩, .cyc [4, 8, 16] [15, 30] 17, false⟩,
  ⟨⟨.inr .T, false, 1, .Splus⟩, .cyc [6, 12] [20] 9, true⟩,
  ⟨⟨.inr .T, true, 1, .Splus⟩, .cyc [3, 12] [20] 9, true⟩,
  ⟨⟨.inr .T, false, 1, .Sminus⟩, .cyc [3, 12] [20] 9, false⟩,
  ⟨⟨.inr .T, true, 1, .Sminus⟩, .cyc [6, 12] [20] 9, false⟩,
  ⟨⟨.inr .T, false, 2, .Splus⟩, .cyc [3, 4, 6, 24] [40] 17, true⟩,
  ⟨⟨.inr .T, true, 2, .Splus⟩, .cyc [4, 12, 24] [40] 17, true⟩,
  ⟨⟨.inr .T, false, 2, .Sminus⟩, .cyc [3, 4, 6, 24] [40] 17, false⟩,
  ⟨⟨.inr .T, true, 2, .Sminus⟩, .cyc [4, 12, 24] [40] 17, false⟩,
  ⟨⟨.inr .U, false, 1, .Splus⟩, .cyc [6, 8] [20] 9, true⟩,
  ⟨⟨.inr .U, true, 1, .Splus⟩, .cyc [3, 8] [20] 9, true⟩,
  ⟨⟨.inr .U, false, 1, .Sminus⟩, .cyc [3, 8] [20] 9, false⟩,
  ⟨⟨.inr .U, true, 1, .Sminus⟩, .cyc [6, 8] [20] 9, false⟩,
  ⟨⟨.inr .U, false, 2, .Splus⟩, .cyc [3, 4, 6, 16] [40] 17, true⟩,
  ⟨⟨.inr .U, true, 2, .Splus⟩, .cyc [4, 12, 16] [40] 17, true⟩,
  ⟨⟨.inr .U, false, 2, .Sminus⟩, .cyc [3, 4, 6, 16] [40] 17, false⟩,
  ⟨⟨.inr .U, true, 2, .Sminus⟩, .cyc [4, 12, 16] [40] 17, false⟩,
  ⟨⟨.inr .V, false, 1, .Splus⟩, .cyc [14] [20] 9, true⟩,
  ⟨⟨.inr .V, true, 1, .Splus⟩, .cyc [7] [20] 9, true⟩,
  ⟨⟨.inr .V, false, 1, .Sminus⟩, .cyc [7] [20] 9, false⟩,
  ⟨⟨.inr .V, true, 1, .Sminus⟩, .cyc [14] [20] 9, false⟩,
  ⟨⟨.inr .V, false, 2, .Splus⟩, .cyc [4, 7, 14] [40] 17, true⟩,
  ⟨⟨.inr .V, true, 2, .Splus⟩, .cyc [4, 28] [40] 17, true⟩,
  ⟨⟨.inr .V, false, 2, .Sminus⟩, .cyc [4, 7, 14] [40] 17, false⟩,
  ⟨⟨.inr .V, true, 2, .Sminus⟩, .cyc [4, 28] [40] 17, false⟩,
  ⟨⟨.inr .W, false, 1, .Splus⟩, .cyc [18] [20] 9, true⟩,
  ⟨⟨.inr .W, true, 1, .Splus⟩, .cyc [9] [20] 9, true⟩,
  ⟨⟨.inr .W, false, 1, .Sminus⟩, .cyc [9] [20] 9, false⟩,
  ⟨⟨.inr .W, true, 1, .Sminus⟩, .cyc [18] [20] 9, false⟩,
  ⟨⟨.inr .W, false, 2, .Splus⟩, .cyc [4, 9, 18] [40] 17, true⟩,
  ⟨⟨.inr .W, true, 2, .Splus⟩, .cyc [4, 36] [40] 17, true⟩,
  ⟨⟨.inr .W, false, 2, .Sminus⟩, .cyc [4, 9, 18] [40] 17, false⟩,
  ⟨⟨.inr .W, true, 2, .Sminus⟩, .cyc [4, 36] [40] 17, false⟩,
  ⟨⟨.inr .X, false, 1, .Splus⟩, .cyc [4, 10] [24] 9, true⟩,
  ⟨⟨.inr .X, true, 1, .Splus⟩, .cyc [4, 5] [24] 9, true⟩,
  ⟨⟨.inr .X, false, 1, .Sminus⟩, .cyc [4, 5] [24] 9, false⟩,
  ⟨⟨.inr .X, true, 1, .Sminus⟩, .cyc [4, 10] [24] 9, false⟩,
  ⟨⟨.inr .X, false, 2, .Splus⟩, .cyc [4, 5, 8, 10] [48] 17, true⟩,
  ⟨⟨.inr .X, true, 2, .Splus⟩, .cyc [4, 8, 20] [48] 17, true⟩,
  ⟨⟨.inr .X, false, 2, .Sminus⟩, .cyc [4, 5, 8, 10] [48] 17, false⟩,
  ⟨⟨.inr .X, true, 2, .Sminus⟩, .cyc [4, 8, 20] [48] 17, false⟩,
  ⟨⟨.inr .Y, false, 1, .Splus⟩, .cyc [14] [24] 9, true⟩,
  ⟨⟨.inr .Y, true, 1, .Splus⟩, .cyc [7] [24] 9, true⟩,
  ⟨⟨.inr .Y, false, 1, .Sminus⟩, .cyc [7] [24] 9, false⟩,
  ⟨⟨.inr .Y, true, 1, .Sminus⟩, .cyc [14] [24] 9, false⟩,
  ⟨⟨.inr .Y, false, 2, .Splus⟩, .cyc [4, 7, 14] [48] 17, true⟩,
  ⟨⟨.inr .Y, true, 2, .Splus⟩, .cyc [4, 28] [48] 17, true⟩,
  ⟨⟨.inr .Y, false, 2, .Sminus⟩, .cyc [4, 7, 14] [48] 17, false⟩,
  ⟨⟨.inr .Y, true, 2, .Sminus⟩, .cyc [4, 28] [48] 17, false⟩,
  ⟨⟨.inr .Z, false, 1, .Splus⟩, .cyc [18] [24] 9, true⟩,
  ⟨⟨.inr .Z, true, 1, .Splus⟩, .cyc [9] [24] 9, true⟩,
  ⟨⟨.inr .Z, false, 1, .Sminus⟩, .cyc [9] [24] 9, false⟩,
  ⟨⟨.inr .Z, true, 1, .Sminus⟩, .cyc [18] [24] 9, false⟩,
  ⟨⟨.inr .Z, false, 2, .Splus⟩, .cyc [4, 9, 18] [48] 17, true⟩,
  ⟨⟨.inr .Z, true, 2, .Splus⟩, .cyc [4, 36] [48] 17, true⟩,
  ⟨⟨.inr .Z, false, 2, .Sminus⟩, .cyc [4, 9, 18] [48] 17, false⟩,
  ⟨⟨.inr .Z, true, 2, .Sminus⟩, .cyc [4, 36] [48] 17, false⟩
]

theorem residualDispatchA_ok : residualDispatchA.all checkDispatchEntry = true := by decide +kernel
theorem residualDispatchD_ok : residualDispatchD.all checkDispatchEntry = true := by decide +kernel
theorem residualDispatchS_ok : residualDispatchS.all checkDispatchEntry = true := by decide +kernel

/-- Computable residual-box admissibility test on `FiniteCoreOrigin`. -/
def checkResidualOrigin (o : FiniteCoreOrigin) : Bool :=
  let okSeed : Bool := match o.seed with
    | .inl (.A m j) => decide (1 ≤ m ∧ 1 ≤ j ∧ 2 * j ≤ m + 1 ∧ Nat.gcd j (m + 1) = 1)
    | .inl (.D m j) => decide (3 ≤ m ∧ 1 ≤ j ∧ j < m ∧ Nat.gcd j (2 * m) = 1)
    | .inr _ => true
  let okPar : Bool := match o.surgery with
    | .S0 | .S2 => o.coreRank % 2 == 1
    | .Splus | .Sminus => o.coreRank % 2 == 0
  let okRes : Bool := if o.isPureAD then o.degree ≤ 10 else o.degree ≤ 18
  okSeed && decide (1 ≤ o.dilation) && okPar && decide (5 ≤ o.degree) && okRes

private def originsA : List FiniteCoreOrigin := residualDispatchA.map DispatchEntry.origin
private def originsD : List FiniteCoreOrigin := residualDispatchD.map DispatchEntry.origin
private def originsS : List FiniteCoreOrigin := residualDispatchS.map DispatchEntry.origin

private def allSurgeries : List EndpointSurgery := [.S0, .S2, .Splus, .Sminus]
private def allBools : List Bool := [false, true]

private theorem mem_allSurgeries (s : EndpointSurgery) : s ∈ allSurgeries := by
  cases s <;> decide

private theorem mem_allBools (b : Bool) : b ∈ allBools := by
  cases b <;> decide

private theorem mem_allSporadicSeeds (s : SporadicSeed) : s ∈ allSporadicSeeds := by
  cases s <;> decide

private theorem forall_A_mem_bool :
    ((List.range 10).all fun m =>
      (List.range 6).all fun j =>
        allBools.all fun neg =>
          (List.range 10).all fun ℓ =>
            allSurgeries.all fun surg =>
              let o : FiniteCoreOrigin := ⟨.inl (.A m j), neg, ℓ, surg⟩
              !checkResidualOrigin o || decide (o ∈ originsA)) = true := by
  decide +kernel

private theorem forall_D_mem_bool :
    ((List.range 10).all fun m =>
      (List.range 10).all fun j =>
        allBools.all fun neg =>
          (List.range 10).all fun ℓ =>
            allSurgeries.all fun surg =>
              let o : FiniteCoreOrigin := ⟨.inl (.D m j), neg, ℓ, surg⟩
              !checkResidualOrigin o || decide (o ∈ originsD)) = true := by
  decide +kernel

private theorem forall_S_mem_bool :
    (allSporadicSeeds.all fun sp =>
      allBools.all fun neg =>
        (List.range 5).all fun ℓ =>
          allSurgeries.all fun surg =>
            let o : FiniteCoreOrigin := ⟨.inr sp, neg, ℓ, surg⟩
            !checkResidualOrigin o || decide (o ∈ originsS)) = true := by
  decide +kernel

private theorem forall_A_mem (m j ℓ : ℕ) (hm : m < 10) (hj : j < 6) (hℓ : ℓ < 10)
    (neg : Bool) (surg : EndpointSurgery)
    (hchk : checkResidualOrigin ⟨.inl (.A m j), neg, ℓ, surg⟩ = true) :
    (⟨.inl (.A m j), neg, ℓ, surg⟩ : FiniteCoreOrigin) ∈ originsA := by
  have h1 := List.all_eq_true.mp forall_A_mem_bool m (List.mem_range.mpr hm)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  have h3 := List.all_eq_true.mp h2 neg (mem_allBools neg)
  have h4 := List.all_eq_true.mp h3 ℓ (List.mem_range.mpr hℓ)
  have h5 := List.all_eq_true.mp h4 surg (mem_allSurgeries surg)
  simp only [hchk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h5
  exact h5

private theorem forall_D_mem (m j ℓ : ℕ) (hm : m < 10) (hj : j < 10) (hℓ : ℓ < 10)
    (neg : Bool) (surg : EndpointSurgery)
    (hchk : checkResidualOrigin ⟨.inl (.D m j), neg, ℓ, surg⟩ = true) :
    (⟨.inl (.D m j), neg, ℓ, surg⟩ : FiniteCoreOrigin) ∈ originsD := by
  have h1 := List.all_eq_true.mp forall_D_mem_bool m (List.mem_range.mpr hm)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  have h3 := List.all_eq_true.mp h2 neg (mem_allBools neg)
  have h4 := List.all_eq_true.mp h3 ℓ (List.mem_range.mpr hℓ)
  have h5 := List.all_eq_true.mp h4 surg (mem_allSurgeries surg)
  simp only [hchk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h5
  exact h5

private theorem forall_S_mem (sp : SporadicSeed) (ℓ : ℕ) (hℓ : ℓ < 5)
    (neg : Bool) (surg : EndpointSurgery)
    (hchk : checkResidualOrigin ⟨.inr sp, neg, ℓ, surg⟩ = true) :
    (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin) ∈ originsS := by
  have h1 := List.all_eq_true.mp forall_S_mem_bool sp (mem_allSporadicSeeds sp)
  have h2 := List.all_eq_true.mp h1 neg (mem_allBools neg)
  have h3 := List.all_eq_true.mp h2 ℓ (List.mem_range.mpr hℓ)
  have h4 := List.all_eq_true.mp h3 surg (mem_allSurgeries surg)
  simp only [hchk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h4
  exact h4

theorem exists_dispatch_entry (o : FiniteCoreOrigin) (ho : o.Admissible)
    (hres : ¬ (19 ≤ o.degree ∨ (o.isPureAD = true ∧ 11 ≤ o.degree))) :
    ∃ e : DispatchEntry, e.origin = o ∧ checkDispatchEntry e = true := by
  obtain ⟨hseed, hℓ1, hpar, hdeg5⟩ := ho
  have hokPar : (match o.surgery with
      | .S0 | .S2 => o.coreRank % 2 == 1
      | .Splus | .Sminus => o.coreRank % 2 == 0) = true := by
    cases hsu : o.surgery <;> simp only [hsu] at hpar ⊢
    · obtain ⟨r, hr⟩ := hpar; simp only [beq_iff_eq]; omega
    · obtain ⟨r, hr⟩ := hpar; simp only [beq_iff_eq]; omega
    · obtain ⟨r, hr⟩ := hpar; simp only [beq_iff_eq]; omega
    · obtain ⟨r, hr⟩ := hpar; simp only [beq_iff_eq]; omega
  rcases o with ⟨seed, neg, ℓ, surg⟩
  cases seed with
  | inl g =>
    cases g with
    | A m j =>
      obtain ⟨hm1, hj1, h2j, hcop⟩ := hseed
      have hdeg10 : (⟨.inl (.A m j), neg, ℓ, surg⟩ : FiniteCoreOrigin).degree ≤ 10 := by
        by_contra h11; apply hres; exact Or.inr ⟨rfl, by omega⟩
      have hM_le : m * ℓ ≤ 10 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at hdeg10
        cases surg <;> simp only at hdeg10 <;> omega
      have hM_ne10 : m * ℓ ≤ 9 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at hdeg10 hpar
        cases surg <;> simp only at hdeg10 hpar
        · obtain ⟨r, hr⟩ := hpar; omega
        · omega
        · omega
        · omega
      have hm10 : m < 10 := by nlinarith
      have hj6 : j < 6 := by omega
      have hℓ10 : ℓ < 10 := by nlinarith
      have hchk : checkResidualOrigin ⟨.inl (.A m j), neg, ℓ, surg⟩ = true := by
        simp only [checkResidualOrigin, FiniteCoreOrigin.isPureAD, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨hm1, hj1, h2j, hcop.gcd_eq_one⟩, hℓ1⟩, hokPar⟩, hdeg5⟩, hdeg10⟩
      have hmem := forall_A_mem m j ℓ hm10 hj6 hℓ10 neg surg hchk
      obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hmem
      exact ⟨e, he_eq, List.all_eq_true.mp residualDispatchA_ok e he_mem⟩
    | D m j =>
      obtain ⟨hm3, hj1, hjm, hcop⟩ := hseed
      have hdeg10 : (⟨.inl (.D m j), neg, ℓ, surg⟩ : FiniteCoreOrigin).degree ≤ 10 := by
        by_contra h11; apply hres; exact Or.inr ⟨rfl, by omega⟩
      have hM_ne10 : m * ℓ ≤ 9 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at hdeg10 hpar
        cases surg <;> simp only at hdeg10 hpar
        · obtain ⟨r, hr⟩ := hpar; omega
        · omega
        · omega
        · omega
      have hm10 : m < 10 := by nlinarith
      have hj10 : j < 10 := by omega
      have hℓ10 : ℓ < 10 := by nlinarith
      have hchk : checkResidualOrigin ⟨.inl (.D m j), neg, ℓ, surg⟩ = true := by
        simp only [checkResidualOrigin, FiniteCoreOrigin.isPureAD, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨hm3, hj1, hjm, hcop.gcd_eq_one⟩, hℓ1⟩, hokPar⟩, hdeg5⟩, hdeg10⟩
      have hmem := forall_D_mem m j ℓ hm10 hj10 hℓ10 neg surg hchk
      obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hmem
      exact ⟨e, he_eq, List.all_eq_true.mp residualDispatchD_ok e he_mem⟩
  | inr sp =>
    have hdeg18 : (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin).degree ≤ 18 := by
      by_contra h19; apply hres; exact Or.inl (by omega)
    have hres_ok : (if (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin).isPureAD = true
        then (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin).degree ≤ 10
        else (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin).degree ≤ 18) := by
      by_cases hp : (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin).isPureAD = true
      · rw [if_pos hp]; by_contra h11; apply hres; exact Or.inr ⟨hp, by omega⟩
      · rw [if_neg hp]; exact hdeg18
    have hrank4 : 4 ≤ sp.rank := by cases sp <;> decide
    have hM_le : sp.rank * ℓ ≤ 18 := by
      dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at hdeg18
      cases surg <;> simp only at hdeg18 <;> omega
    have hℓ5 : ℓ < 5 := by nlinarith
    have hchk : checkResidualOrigin ⟨.inr sp, neg, ℓ, surg⟩ = true := by
      simp only [checkResidualOrigin, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨trivial, hℓ1⟩, hokPar⟩, hdeg5⟩, ?_⟩
      by_cases hp : (⟨.inr sp, neg, ℓ, surg⟩ : FiniteCoreOrigin).isPureAD = true
      · simp only [hp, ↓reduceIte, decide_eq_true_eq]; simpa [hp] using hres_ok
      · simp only [Bool.not_eq_true] at hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact hdeg18
    have hmem := forall_S_mem sp ℓ hℓ5 neg surg hchk
    obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hmem
    exact ⟨e, he_eq, List.all_eq_true.mp residualDispatchS_ok e he_mem⟩

/-! ### 4. Generic soundness and universal residual-box theorem -/

private theorem surgeryRel_of_checkSurgeryList (o : FiniteCoreOrigin) (hℓ : 1 ≤ o.dilation)
    (T : HGM.Triple) (fL gL : List ℤ)
    (hf : (polyOfList fL).map (Int.castRingHom ℝ) = T.f)
    (hg : (polyOfList gL).map (Int.castRingHom ℝ) = T.g)
    (hchk : checkSurgeryList o.surgery (originDilatedList o).1 (originDilatedList o).2 fL gL = true) :
    RealizesOrigin o T := by
  have hdil := polyOfList_originDilatedList o hℓ
  have hP0 : polyOfList (originDilatedList o).1 = o.dilatedPair.1 := congrArg Prod.fst hdil
  have hQ0 : polyOfList (originDilatedList o).2 = o.dilatedPair.2 := congrArg Prod.snd hdil
  have hm1 : polyOfList [-1, 1] = X - 1 := by simp [polyOfList]; ring
  have hp1 : polyOfList [1, 1] = X + 1 := by simp [polyOfList]; ring
  have hmsq : polyOfList [1, -2, 1] = (X - 1) ^ 2 := by simp [polyOfList]; ring
  have hpsq : polyOfList [1, 2, 1] = (X + 1) ^ 2 := by simp [polyOfList]; ring
  have hmap : ∀ {A B : ℤ[X]}, A = B → A.map (Int.castRingHom ℝ) = B.map (Int.castRingHom ℝ) :=
    fun h => congrArg (Polynomial.map (Int.castRingHom ℝ)) h
  dsimp only [RealizesOrigin]
  cases hsu : o.surgery <;> simp only [checkSurgeryList, hsu, Bool.and_eq_true] at hchk
  · obtain ⟨h1, h2⟩ := hchk
    have e1 := polyOfList_eq_of_listEq h1
    have e2 := polyOfList_eq_of_listEq h2
    rw [polyOfList_listMul, polyOfList_listMul, hp1, hm1, hP0] at e1
    rw [polyOfList_listMul, polyOfList_listMul, hm1, hp1, hQ0] at e2
    constructor
    · simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, hf] using hmap e1
    · simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, hg] using hmap e2
  · obtain ⟨h1, h2⟩ := hchk
    have e1 := polyOfList_eq_of_listEq h1
    have e2 := polyOfList_eq_of_listEq h2
    rw [polyOfList_listMul, hmsq, hQ0] at e1
    rw [polyOfList_listMul, hpsq, hP0] at e2
    constructor
    · simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, hf] using hmap e1
    · simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, hg] using hmap e2
  · obtain ⟨h1, h2⟩ := hchk
    have e1 := polyOfList_eq_of_listEq h1
    have e2 := polyOfList_eq_of_listEq h2
    rw [polyOfList_listMul, hm1, hP0] at e1
    rw [polyOfList_listMul, polyOfList_listMul, hm1, hpsq, hQ0] at e2
    constructor
    · simpa [Polynomial.map_mul, Polynomial.map_sub, hf] using hmap e1
    · simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, hg] using hmap e2
  · obtain ⟨h1, h2⟩ := hchk
    have e1 := polyOfList_eq_of_listEq h1
    have e2 := polyOfList_eq_of_listEq h2
    rw [polyOfList_listMul, polyOfList_listMul, hp1, hmsq, hQ0] at e1
    rw [polyOfList_listMul, hp1, hP0] at e2
    constructor
    · simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, hf] using hmap e1
    · simpa [Polynomial.map_mul, Polynomial.map_add, hg] using hmap e2

private theorem dual_eq_of_eq_dual {T T_tgt : HGM.Triple} (ha : T.Admissible)
    (ha_tgt : T_tgt.Admissible) (hodd : Odd T_tgt.d) (h : T = T_tgt.dual ha_tgt) :
    T.dual ha = T_tgt := by
  subst h
  have hnu : T_tgt.nu = -1 := hodd.neg_one_pow
  have hnud : (T_tgt.dual ha_tgt).nu = -1 := hodd.neg_one_pow
  apply HGM.Triple.ext_of_f_g
  · rw [(T_tgt.dual ha_tgt).dual_f ha, T_tgt.dual_g ha_tgt, hnu, hnud, map_neg, map_one,
      neg_one_mul, neg_one_mul, Polynomial.neg_comp, neg_neg, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  · rw [(T_tgt.dual ha_tgt).dual_g ha, T_tgt.dual_f ha_tgt, hnu, hnud, map_neg, map_one,
      neg_one_mul, neg_one_mul, Polynomial.neg_comp, neg_neg, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]

private theorem thin_cast {T₁ T₂ : HGM.Triple} (hT : T₁ = T₂)
    {P₁ Q₁ P₂ Q₂ : ℤ[X]}
    (hP₁ : P₁.map (Int.castRingHom ℝ) = T₁.p.poly)
    (hQ₁ : Q₁.map (Int.castRingHom ℝ) = T₁.q.poly)
    (hP₂ : P₂.map (Int.castRingHom ℝ) = T₂.p.poly)
    (hQ₂ : Q₂.map (Int.castRingHom ℝ) = T₂.q.poly)
    (hThin : HGM.CompanionCoordinates.Thin T₂ P₂ Q₂ hP₂ hQ₂) :
    HGM.CompanionCoordinates.Thin T₁ P₁ Q₁ hP₁ hQ₁ := by
  subst hT
  have hPeq : P₁ = P₂ := Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (hP₁.trans hP₂.symm)
  have hQeq : Q₁ = Q₂ := Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (hQ₁.trans hQ₂.symm)
  subst hPeq; subst hQeq
  exact hThin

/-- **Residual-Box Universal Dispatch Theorem**:
For EVERY admissible `o : FiniteCoreOrigin` below the uniform ADE escape threshold
(`¬ (19 ≤ o.degree ∨ (o.isPureAD = true ∧ 11 ≤ o.degree))`), any admissible odd-degree triple `T`
realizing `o` is **Lorentzian**, **Zariski dense** in `O(Q)`, and **thin**. -/
theorem residual_origin_thin
    (hSeven : ∀ {F : FMSParam} (h : F.Admissible),
      (FMSParam.toTriple h).Lorentzian ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ ∧
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h))
    (o : FiniteCoreOrigin) (ho : o.Admissible)
    (hres : ¬ (19 ≤ o.degree ∨ (o.isPureAD = true ∧ 11 ≤ o.degree)))
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d)
    (P Q : ℤ[X]) (hreal : RealizesOrigin o T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  obtain ⟨e, he_orig, he_ok⟩ := exists_dispatch_entry o ho hres
  subst he_orig
  simp only [checkDispatchEntry, Bool.and_eq_true, decide_eq_true_eq] at he_ok
  obtain ⟨⟨hℓ1, htv⟩, hmatch⟩ := he_ok
  -- Unpack the proved target triple `T_tgt` matching `(fL, gL) = targetFGList e.target`!
  have htarget : ∃ (T_tgt : HGM.Triple) (ha_tgt : T_tgt.Admissible) (hodd_tgt : Odd T_tgt.d)
      (P_tgt Q_tgt : ℤ[X])
      (hP_tgt : P_tgt.map (Int.castRingHom ℝ) = T_tgt.p.poly)
      (hQ_tgt : Q_tgt.map (Int.castRingHom ℝ) = T_tgt.q.poly),
      (polyOfList (targetFGList e.target).1).map (Int.castRingHom ℝ) = T_tgt.f ∧
      (polyOfList (targetFGList e.target).2).map (Int.castRingHom ℝ) = T_tgt.g ∧
      T_tgt.Lorentzian ∧
      HGM.Zariski.linearClosure T_tgt.modelComplexBasis T_tgt.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T_tgt.complexQ ∧
      HGM.CompanionCoordinates.Thin T_tgt P_tgt Q_tgt hP_tgt hQ_tgt := by
    cases ht : e.target with
    | cyc mp mq d =>
      rw [ht] at htv
      simp only [targetValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at htv
      obtain ⟨⟨⟨hmem, hpt⟩, hqt⟩, hd_odd⟩ := htv
      obtain ⟨hp3, hq3, hdisj, hdp, hdq, hL, hZ, hTh⟩ :=
        allProvedCycList_thin (mp, mq, d) hmem
      have ⟨hf_eq, hg_eq⟩ := polyOfList_cycFGList mp mq d hp3 hq3 hdisj hdp hdq hpt hqt
      exact ⟨mkCycTriple mp mq d hp3 hq3 hdisj hdp hdq,
        mkCycTriple_admissible mp mq d hp3 hq3 hdisj hdp hdq,
        show Odd d from ⟨d / 2, by omega⟩, cycProdZ mp, cycProdZ mq,
        mkCycTriple_p_map mp mq d hp3 hq3 hdisj hdp hdq,
        mkCycTriple_q_map mp mq d hp3 hq3 hdisj hdp hdq,
        hf_eq, hg_eq, hL, hZ, hTh⟩
    | fms F =>
      rw [ht] at htv
      have hF : F.Admissible := fmsAdmissible_of_check htv
      obtain ⟨hL, hZ, hTh⟩ := hSeven hF
      have ⟨hf_eq, hg_eq⟩ := polyOfList_fmsFGList hF
      exact ⟨F.toTriple hF, FMSParam.toTriple_admissible hF, hF.odd_dim, F.pInt, F.qInt,
        FMSParam.toTriple_p_map hF, FMSParam.toTriple_q_map hF,
        by dsimp only [targetFGList]; rw [hf_eq, ← FMSParam.toTriple_f_eq_map hF],
        by dsimp only [targetFGList]; rw [hg_eq, ← FMSParam.toTriple_g_eq_map hF],
        hL, hZ, hTh⟩
  obtain ⟨T_tgt, ha_tgt, hodd_tgt, P_tgt, Q_tgt, hP_tgt, hQ_tgt, hf_tgt, hg_tgt, hL_tgt, hZ_tgt, hTh_tgt⟩ := htarget
  cases hd : e.isDual
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hmatch
    have hreal_tgt : RealizesOrigin e.origin T_tgt :=
      surgeryRel_of_checkSurgeryList e.origin hℓ1 T_tgt _ _ hf_tgt hg_tgt hmatch
    have hTeq : T = T_tgt := realizesOrigin_unique hreal hreal_tgt
    refine ⟨hTeq ▸ hL_tgt, ?_, thin_cast hTeq hP hQ hP_tgt hQ_tgt hTh_tgt⟩
    subst hTeq; exact hZ_tgt
  · simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hmatch
    obtain ⟨hsurg, hδ_chk⟩ := hmatch
    have hnu : T_tgt.nu = -1 := hodd_tgt.neg_one_pow
    have hf_dual : (polyOfList (listNeg (listCompNeg (targetFGList e.target).2))).map (Int.castRingHom ℝ) =
        (T_tgt.dual ha_tgt).f := by
      rw [polyOfList_listNeg, polyOfList_listCompNeg, Polynomial.map_neg, Polynomial.map_comp,
        Polynomial.map_neg, Polynomial.map_X, hg_tgt, T_tgt.dual_f ha_tgt, hnu, map_neg, map_one,
        neg_one_mul]
    have hg_dual : (polyOfList (listNeg (listCompNeg (targetFGList e.target).1))).map (Int.castRingHom ℝ) =
        (T_tgt.dual ha_tgt).g := by
      rw [polyOfList_listNeg, polyOfList_listCompNeg, Polynomial.map_neg, Polynomial.map_comp,
        Polynomial.map_neg, Polynomial.map_X, hf_tgt, T_tgt.dual_g ha_tgt, hnu, map_neg, map_one,
        neg_one_mul]
    have hreal_dual : RealizesOrigin e.origin (T_tgt.dual ha_tgt) :=
      surgeryRel_of_checkSurgeryList e.origin hℓ1 (T_tgt.dual ha_tgt) _ _ hf_dual hg_dual hsurg
    have hTeq : T = T_tgt.dual ha_tgt := realizesOrigin_unique hreal hreal_dual
    have hTd_eq : T.dual hadm = T_tgt := dual_eq_of_eq_dual hadm ha_tgt hodd_tgt hTeq
    have hδ_tgt : 2 < |T_tgt.traceDifference| := by
      rw [T_tgt.traceDifference_eq_low_coeff, hnu, neg_one_mul, sub_neg_eq_add, ← hf_tgt, ← hg_tgt,
        Polynomial.coeff_map, Polynomial.coeff_map, UniversalADECases.polyOfList_coeff,
        UniversalADECases.polyOfList_coeff]
      simp only [Int.coe_castRingHom]
      rw [← Int.cast_add, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast hδ_chk
    exact transfer_from_dual T hadm hodd P Q hP hQ (hTd_eq ▸ hL_tgt) (hTd_eq ▸ hδ_tgt)
      (thin_cast hTd_eq (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP) hP_tgt hQ_tgt hTh_tgt)

end InventoryDispatch

end HGM.Lorentzian
