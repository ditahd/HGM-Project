import HGM.Lorentzian.UniversalADE.Basic
import HGM.Lorentzian.Separators.SeparatorCert
import HGM.Lorentzian.CuspData.LowRankStars

/-!
# Part II, §8.4: Explicit Universal ADE Star Witnesses (Proposition 8.7(i)–(iii))

This module proves **Proposition 8.7 (`prop:star-witnesses`)** unconditionally
(zero external axioms, zero `native_decide`, pure kernel `decide +kernel`):

1. **Concrete simply-laced root systems** `E_6` (72 roots in `ℝ^8`), `E_7` (126 roots in `ℝ^8`),
   `A_4` (20 roots in `ℝ^5`), and `A_2` (6 roots in `ℝ^3`) constructed via balanced-BST root
   lookup and simple-reflection BFS words (`mkRootSystemData`), together with orthogonal `ℓ`-fold
   direct sums `RootSystemData.pow`.
2. **Even-dilation vertical thinness engine (`even_dilated_vertical_thin_2`,
   `even_dilated_vertical_thin_4`)**: proves thinness of any `ℓ`-dilated (`ℓ ∈ {2, 4}`)
   simply-laced seed realization inside `RS₀^ℓ` with minuscule diagonal star witness
   `y = (w, ..., w) ∈ S ∩ K_{RS₀^ℓ}` (`‖y‖² = ℓ ‖w‖² > 2`), transferring back from the spectral
   dual via `SeparatorCert.dual_transfer_cyc`.
3. **Proposition 3.7(i)** (`star_witness_doubled_E6_E7`): all 20 doubled `E_6`/`E_7` classes
   (`n = 13`: 10 classes with `R²(E_6^2) = 8/3 > 2`; `n = 15`: 10 classes with `R²(E_7^2) = 3 > 2`).
4. **Proposition 3.7(ii)** (`star_witness_generic_deg9`): the 3 generic degree-9 classes
   `A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.20` (`A_4^2`, `R² = 12/5 > 2`), and `A1.1.1.4.8_B2.24` (`A_2^4`, `R² = 8/3 > 2`).
5. **Proposition 3.7(iii)** (`star_witness_low_rank_stars`): re-export of all 5 named low-rank
   star witnesses `M_3(5,7)`, `M_3(7,9)`, `N_3(4,8,9)`, `N_2(2,4,9)`, `N_2(1,2,9)`.
-/

noncomputable section

open Polynomial
open Classical in
open HGM.Lorentzian
open HGM.Lorentzian.OrbitBridge
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.SeparatorCert
open HGM.Lorentzian.UniversalADE

namespace HGM.Lorentzian.UniversalADECases

/-! ### 1. Balanced BST root lookup & `mkRootSystemData` builder -/

/-- Lexicographic comparison on integer lists for `O(log |Φ|)` kernel root lookup. -/
def listIntCmp : List ℤ → List ℤ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => listIntCmp as bs
    | o => o

/-- Balanced binary search tree of scaled integer root vectors. -/
inductive IntListTree where
  | leaf : IntListTree
  | node : List ℤ → IntListTree → IntListTree → IntListTree
  deriving DecidableEq

/-- `O(log |Φ|)` membership lookup in `IntListTree`. -/
def IntListTree.mem (x : List ℤ) : IntListTree → Bool
  | .leaf => false
  | .node v l r =>
    match listIntCmp x v with
    | .eq => true
    | .lt => l.mem x
    | .gt => r.mem x

/-- Inorder traversal of `IntListTree`. -/
def IntListTree.toList : IntListTree → List (List ℤ)
  | .leaf => []
  | .node v l r => l.toList ++ [v] ++ r.toList

theorem listIntCmp_eq_iff : ∀ u v : List ℤ, listIntCmp u v = .eq ↔ u = v
  | [], [] => by simp [listIntCmp]
  | [], _ :: _ => by simp [listIntCmp]
  | _ :: _, [] => by simp [listIntCmp]
  | a :: as, b :: bs => by
    simp only [listIntCmp]
    cases h : compare a b with
    | lt =>
      simp only [reduceCtorEq, false_iff, List.cons.injEq, not_and]
      intro hab; subst hab; simp at h
    | gt =>
      simp only [reduceCtorEq, false_iff, List.cons.injEq, not_and]
      intro hab; subst hab; simp at h
    | eq =>
      have hab : a = b := compare_eq_iff_eq.mp h
      rw [listIntCmp_eq_iff as bs, hab]
      simp

theorem IntListTree.mem_toList_of_mem :
    ∀ {t : IntListTree} {x : List ℤ}, t.mem x = true → x ∈ t.toList
  | .leaf, _, h => by simp [IntListTree.mem] at h
  | .node v l r, x, h => by
    simp only [IntListTree.mem] at h
    simp only [IntListTree.toList, List.mem_append, List.mem_singleton]
    cases hc : listIntCmp x v with
    | eq =>
      left; right; exact (listIntCmp_eq_iff x v).mp hc
    | lt =>
      rw [hc] at h; left; left; exact IntListTree.mem_toList_of_mem h
    | gt =>
      rw [hc] at h; right; exact IntListTree.mem_toList_of_mem h

/-- Fast integer dot product on lists. -/
def listDot (u v : List ℤ) : ℤ :=
  (List.zipWith (· * ·) u v).sum

/-- Scaled Euclidean vector `v / scale` in `EuclideanSpace ℝ (Fin N)`. -/
def vecOfIntList (N scale : ℕ) (v : List ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => ((v.getD i.val 0 : ℤ) : ℝ) / (scale : ℝ)

theorem listDot_eq_fin_sum :
    ∀ {N : ℕ} (u v : List ℤ), u.length = N → v.length = N →
      listDot u v = ∑ i : Fin N, u.getD i.val 0 * v.getD i.val 0
  | 0, u, v, hu, hv => by
    rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
    simp [listDot]
  | N + 1, u, v, hu, hv => by
    rcases u with _ | ⟨a, us⟩
    · simp at hu
    rcases v with _ | ⟨b, vs⟩
    · simp at hv
    simp only [listDot, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    congr 1
    exact listDot_eq_fin_sum us vs (by simpa using hu) (by simpa using hv)

theorem inner_vecOfIntList {N scale : ℕ} (u v : List ℤ)
    (hu : u.length = N) (hv : v.length = N) :
    inner ℝ (vecOfIntList N scale u) (vecOfIntList N scale v) =
      (listDot u v : ℝ) / ((scale * scale : ℕ) : ℝ) := by
  rw [PiLp.inner_apply, listDot_eq_fin_sum u v hu hv]
  simp only [vecOfIntList, RCLike.inner_apply, conj_trivial, Int.cast_sum, Int.cast_mul,
    Finset.sum_div, Nat.cast_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem vecOfIntList_neg {N scale : ℕ} (u : List ℤ) (hu : u.length = N) :
    vecOfIntList N scale (u.map (-·)) = -vecOfIntList N scale u := by
  ext i
  simp only [vecOfIntList, PiLp.neg_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
  have hi : i.val < u.length := by omega
  simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Int.cast_neg, neg_div]

/-- Integer reflection `v - ((v · a) / scale²) * a`. -/
def reflInt (scale2 : ℤ) (v a : List ℤ) : List ℤ :=
  let k := listDot v a / scale2
  List.zipWith (fun x y => x - k * y) v a

theorem reflInt_length {scale2 : ℤ} {v a : List ℤ} {N : ℕ}
    (hv : v.length = N) (ha : a.length = N) : (reflInt scale2 v a).length = N := by
  simp [reflInt, hv, ha]

theorem vecOfIntList_reflInt {N scale : ℕ} (hs : scale ≠ 0) (v a : List ℤ)
    (hv : v.length = N) (ha : a.length = N)
    (ha2 : inner ℝ (vecOfIntList N scale a) (vecOfIntList N scale a) = 2)
    (hdiv : listDot v a % ((scale * scale : ℕ) : ℤ) = 0) :
    vecOfIntList N scale (reflInt ((scale * scale : ℕ) : ℤ) v a) =
      reflEuc (vecOfIntList N scale a) ha2 (vecOfIntList N scale v) := by
  have hsR : (scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have hs2R : ((scale * scale : ℕ) : ℝ) ≠ 0 := by simp [hsR]
  have hk_int : (listDot v a / ((scale * scale : ℕ) : ℤ)) * ((scale * scale : ℕ) : ℤ) =
      listDot v a := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hdiv)
  have hk_real : ((listDot v a / ((scale * scale : ℕ) : ℤ) : ℤ) : ℝ) =
      inner ℝ (vecOfIntList N scale v) (vecOfIntList N scale a) := by
    rw [inner_vecOfIntList v a hv ha, eq_div_iff hs2R]
    exact_mod_cast hk_int
  ext i
  have hi_v : i.val < v.length := by omega
  have hi_a : i.val < a.length := by omega
  have hzip_get : (reflInt ((scale * scale : ℕ) : ℤ) v a).getD i.val 0 =
      v.getD i.val 0 - (listDot v a / ((scale * scale : ℕ) : ℤ)) * a.getD i.val 0 := by
    have hi_z : i.val < (List.zipWith (fun x y => x - (listDot v a / ((scale * scale : ℕ) : ℤ)) * y) v a).length := by
      simp [hv, ha, i.isLt]
    simp only [reflInt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_z,
      List.getElem?_eq_getElem hi_v, List.getElem?_eq_getElem hi_a, Option.getD_some,
      List.getElem_zipWith]
  rw [reflEuc_apply, ← hk_real]
  change ((reflInt ((scale * scale : ℕ) : ℤ) v a).getD i.val 0 : ℝ) / (scale : ℝ) =
    (v.getD i.val 0 : ℝ) / (scale : ℝ) -
      ((listDot v a / ((scale * scale : ℕ) : ℤ) : ℤ) : ℝ) * ((a.getD i.val 0 : ℝ) / (scale : ℝ))
  rw [hzip_get]; push_cast; ring

/-- Apply a simple-reflection word `w` (rightmost-first) to an integer vector. -/
def applyWordInt (scale2 : ℤ) (simple : List (List ℤ)) (w : List ℕ) (v : List ℤ) : List ℤ :=
  w.foldr (fun i cur => reflInt scale2 cur (simple.getD i [])) v

/-- Decidable kernel certificate for an arbitrary simply-laced root system. -/
def checkRootSystem (N scale : ℕ) (tree : IntListTree) (simple : List (List ℤ))
    (highest weyl : List ℤ) (words : List (List ℕ)) (wordH : List ℕ) : Bool :=
  let s2 : ℤ := (scale * scale : ℕ)
  let roots := tree.toList
  decide (0 < scale) && decide (0 < simple.length) &&
  (highest.length == N) && (weyl.length == N) &&
  (words.length == roots.length) &&
  tree.mem highest &&
  (roots.all fun r => r.length == N && listDot r r == 2 * s2 && tree.mem (r.map (-·))) &&
  (simple.all fun a =>
    a.length == N && tree.mem a && decide (0 < listDot weyl a) &&
    (listDot a highest == 0 || listDot a highest == s2)) &&
  ((List.range simple.length).all fun i =>
    (List.range simple.length).all fun j =>
      i == j ||
      (let ip := listDot (simple.getD i []) (simple.getD j [])
       ip == 0 || ip == -s2)) &&
  (roots.all fun r =>
    simple.all fun a =>
      listDot r a % s2 == 0 && tree.mem (reflInt s2 r a)) &&
  ((roots.zip words).all fun ⟨r, w⟩ =>
    w.all (· < simple.length) &&
    applyWordInt s2 simple w (simple.getD 0 []) == r) &&
  wordH.all (· < simple.length) &&
  (applyWordInt s2 simple wordH (simple.getD 0 []) == highest)

private theorem checkRootSystem_spec (N scale : ℕ) (tree : IntListTree) (simple : List (List ℤ))
    (highest weyl : List ℤ) (words : List (List ℕ)) (wordH : List ℕ)
    (hok : checkRootSystem N scale tree simple highest weyl words wordH = true) :
    let Rfin : Finset (EuclideanSpace ℝ (Fin N)) := (tree.toList.map (vecOfIntList N scale)).toFinset
    let simpVec : Fin simple.length → EuclideanSpace ℝ (Fin N) :=
      fun i => vecOfIntList N scale (simple.getD i.val [])
    (∀ α ∈ Rfin, inner ℝ α α = 2) ∧
    (∀ α ∈ Rfin, -α ∈ Rfin) ∧
    (∀ α ∈ Rfin, ∀ β ∈ Rfin, β - inner ℝ β α • α ∈ Rfin) ∧
    (∀ i : Fin simple.length, simpVec i ∈ Rfin) ∧
    (∀ i j : Fin simple.length, i ≠ j → inner ℝ (simpVec i) (simpVec j) = 0 ∨ inner ℝ (simpVec i) (simpVec j) = -1) ∧
    (vecOfIntList N scale highest ∈ Rfin) ∧
    (∀ i : Fin simple.length, inner ℝ (simpVec i) (vecOfIntList N scale highest) = 0 ∨
      inner ℝ (simpVec i) (vecOfIntList N scale highest) = 1) ∧
    (∀ i : Fin simple.length, 0 < inner ℝ (vecOfIntList N scale weyl) (simpVec i)) ∧
    (∀ (hnorm : ∀ α ∈ Rfin, inner ℝ α α = 2) (hsm : ∀ i, simpVec i ∈ Rfin),
      let W0 : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
        Subgroup.closure (Set.range fun i : Fin simple.length => reflEuc (simpVec i) (hnorm _ (hsm i)))
      (∀ α ∈ Rfin, ∃ w ∈ W0, ∃ i : Fin simple.length, w (simpVec i) = α) ∧
      (∀ α ∈ Rfin, ∃ w ∈ W0, w (vecOfIntList N scale highest) = α)) := by
  classical
  have h1 : 0 < scale ∧ 0 < simple.length ∧ highest.length = N ∧ weyl.length = N ∧
      words.length = tree.toList.length ∧ tree.mem highest = true ∧
      (∀ r ∈ tree.toList, r.length = N ∧ listDot r r = 2 * ((scale * scale : ℕ) : ℤ) ∧
        tree.mem (r.map (-·)) = true) ∧
      (∀ a ∈ simple, a.length = N ∧ tree.mem a = true ∧ 0 < listDot weyl a ∧
        (listDot a highest = 0 ∨ listDot a highest = ((scale * scale : ℕ) : ℤ))) ∧
      (∀ i < simple.length, ∀ j < simple.length, i ≠ j →
        listDot (simple.getD i []) (simple.getD j []) = 0 ∨
        listDot (simple.getD i []) (simple.getD j []) = -((scale * scale : ℕ) : ℤ)) ∧
      (∀ r ∈ tree.toList, ∀ a ∈ simple,
        listDot r a % ((scale * scale : ℕ) : ℤ) = 0 ∧
        tree.mem (reflInt ((scale * scale : ℕ) : ℤ) r a) = true) ∧
      (∀ p ∈ tree.toList.zip words,
        (∀ i ∈ p.2, i < simple.length) ∧
        applyWordInt ((scale * scale : ℕ) : ℤ) simple p.2 (simple.getD 0 []) = p.1) ∧
      (∀ i ∈ wordH, i < simple.length) ∧
      applyWordInt ((scale * scale : ℕ) : ℤ) simple wordH (simple.getD 0 []) = highest := by
    simp only [checkRootSystem, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true, List.mem_range] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hsl⟩, hhl⟩, hwl⟩, hwlen⟩, hhm⟩, hroots⟩, hsimp⟩, hoff⟩, hrc⟩, hwords⟩, hwh1⟩, hwh2⟩
    refine ⟨hs, hsl, hhl, hwl, hwlen, hhm, ?_, ?_, ?_, ?_, ?_, hwh1, hwh2⟩
    · intro r hr; obtain ⟨⟨a, b⟩, c⟩ := hroots r hr; exact ⟨a, b, c⟩
    · intro a ha; obtain ⟨⟨⟨b, c⟩, d⟩, e⟩ := hsimp a ha; exact ⟨b, c, d, e⟩
    · intro i hi j hj hij
      rcases hoff i hi j hj with heq | hres
      · exact absurd heq hij
      · exact hres
    · intro r hr a ha; exact hrc r hr a ha
    · intro p hp; exact hwords p hp
  obtain ⟨hs_pos, hsl_pos, hhl, hwl, hwlen, hhm, hroots, hsimp, hoff, hrc, hwords, hwh1, hwh2⟩ := h1
  have hs_ne : scale ≠ 0 := by omega
  have hs2_pos : (0 : ℝ) < ((scale * scale : ℕ) : ℝ) := by positivity
  have hs2_ne : ((scale * scale : ℕ) : ℝ) ≠ 0 := hs2_pos.ne'
  let Rfin : Finset (EuclideanSpace ℝ (Fin N)) :=
    (tree.toList.map (vecOfIntList N scale)).toFinset
  have hmem_R : ∀ r, tree.mem r = true → vecOfIntList N scale r ∈ Rfin := fun r hr =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, IntListTree.mem_toList_of_mem hr, rfl⟩)
  have hnorm_R : ∀ α ∈ Rfin, inner ℝ α α = 2 := by
    intro α hα
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
    obtain ⟨hrlen, hr2, _⟩ := hroots r hr
    rw [inner_vecOfIntList r r hrlen hrlen, hr2]
    push_cast; field_simp [hs2_ne]
  let simpVec : Fin simple.length → EuclideanSpace ℝ (Fin N) :=
    fun i => vecOfIntList N scale (simple.getD i.val [])
  have hsimp_mem_list : ∀ i : Fin simple.length, simple.getD i.val [] ∈ simple := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    exact List.getElem_mem i.isLt
  have hsimp_mem : ∀ i : Fin simple.length, simpVec i ∈ Rfin := fun i =>
    hmem_R _ (hsimp _ (hsimp_mem_list i)).2.1
  let W0 : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
    Subgroup.closure (Set.range fun i : Fin simple.length =>
      reflEuc (simpVec i) (hnorm_R _ (hsimp_mem i)))
  have hW0_isom : ∀ w ∈ W0, ∀ u v, inner ℝ (w u) (w v) = inner ℝ u v := by
    intro w hw u v
    induction hw using Subgroup.closure_induction generalizing u v with
    | mem _ hg => obtain ⟨i, rfl⟩ := hg; exact reflEuc_isom _ _ u v
    | one => rfl
    | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
    | inv a _ ha =>
      have h1 := ha (a⁻¹ u) (a⁻¹ v)
      have hinv : ∀ x, a (a⁻¹ x) = x := fun x => by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      rw [hinv, hinv] at h1; exact h1.symm
  have hsimp_refl_R : ∀ i : Fin simple.length, ∀ β ∈ Rfin,
      reflEuc (simpVec i) (hnorm_R _ (hsimp_mem i)) β ∈ Rfin := by
    intro i β hβ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hβ)
    obtain ⟨hrlen, _, _⟩ := hroots r hr
    have hai := hsimp _ (hsimp_mem_list i)
    have hri := hrc r hr _ (hsimp_mem_list i)
    rw [← vecOfIntList_reflInt hs_ne r (simple.getD i.val []) hrlen hai.1 (hnorm_R _ (hsimp_mem i)) hri.1]
    exact hmem_R _ hri.2
  have hW0_pres : ∀ w ∈ W0, ∀ β ∈ Rfin, w β ∈ Rfin := by
    intro w hw β hβ
    induction hw using Subgroup.closure_induction generalizing β with
    | mem _ hg => obtain ⟨i, rfl⟩ := hg; exact hsimp_refl_R i β hβ
    | one => exact hβ
    | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply]; exact ha _ (hb β hβ)
    | inv a _ ih =>
      have hsub : Rfin.image a ⊆ Rfin := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact ih y hy
      have heq : Rfin.image a = Rfin :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ a.injective])
      obtain ⟨γ, hγ, hγ_eq⟩ := Finset.mem_image.mp (heq.symm ▸ hβ)
      have : a⁻¹ β = γ := by rw [← hγ_eq]; exact a.symm_apply_apply γ
      rw [this]; exact hγ
  have hword_lift : ∀ (w : List ℕ), (∀ i ∈ w, i < simple.length) →
      ∀ (r : List ℤ), r ∈ tree.toList →
      ∃ g ∈ W0, applyWordInt ((scale * scale : ℕ) : ℤ) simple w r ∈ tree.toList ∧
        g (vecOfIntList N scale r) =
          vecOfIntList N scale (applyWordInt ((scale * scale : ℕ) : ℤ) simple w r) := by
    intro w hw r hr
    induction w with
    | nil => exact ⟨1, W0.one_mem, hr, rfl⟩
    | cons i ws ih =>
      have hi : i < simple.length := hw i (List.mem_cons_self ..)
      have hws : ∀ j ∈ ws, j < simple.length := fun j hj => hw j (List.mem_cons_of_mem i hj)
      obtain ⟨g, hgW, hcur_mem, hcur_eq⟩ := ih hws
      let iF : Fin simple.length := ⟨i, hi⟩
      let s_i := reflEuc (simpVec iF) (hnorm_R _ (hsimp_mem iF))
      have hcur_len := (hroots _ hcur_mem).1
      have hai := hsimp _ (hsimp_mem_list iF)
      have hri := hrc _ hcur_mem _ (hsimp_mem_list iF)
      refine ⟨s_i * g, W0.mul_mem (Subgroup.subset_closure ⟨iF, rfl⟩) hgW,
        IntListTree.mem_toList_of_mem hri.2, ?_⟩
      simp only [LinearEquiv.mul_apply, hcur_eq, applyWordInt, List.foldr_cons]
      exact (vecOfIntList_reflInt hs_ne _ (simple.getD i []) hcur_len hai.1
        (hnorm_R _ (hsimp_mem iF)) hri.1).symm
  have h0_mem : simple.getD 0 [] ∈ tree.toList :=
    IntListTree.mem_toList_of_mem (hsimp _ (hsimp_mem_list ⟨0, hsl_pos⟩)).2.1
  have horb0 : ∀ α ∈ Rfin, ∃ w ∈ W0, w (simpVec ⟨0, hsl_pos⟩) = α := by
    intro α hα
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hr
    let w := words[idx]'(by omega)
    have hpair_mem : (r, w) ∈ tree.toList.zip words := by
      have : (tree.toList.zip words)[idx]'(by simp; omega) = (r, w) := by
        simp [List.getElem_zip, hidx_eq, w]
      rw [← this]; exact List.getElem_mem _
    obtain ⟨hw_lt, hw_eq⟩ := hwords (r, w) hpair_mem
    obtain ⟨g, hgW, _, hg_eq⟩ := hword_lift w hw_lt _ h0_mem
    exact ⟨g, hgW, by rw [hg_eq, hw_eq]⟩
  refine ⟨hnorm_R, ?_, ?_, hsimp_mem, ?_, hmem_R highest hhm, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
    obtain ⟨hrlen, _, hneg⟩ := hroots r hr
    rw [← vecOfIntList_neg r hrlen]; exact hmem_R _ hneg
  · intro α hα β hβ
    obtain ⟨w, hwW, hw0⟩ := horb0 α hα
    have hconj := liftEuc_conj_reflEuc (hW0_isom w hwW) (simpVec ⟨0, hsl_pos⟩)
      (hnorm_R _ (hsimp_mem ⟨0, hsl_pos⟩))
    have hsα : reflEuc α (hnorm_R α hα) =
        w * reflEuc (simpVec ⟨0, hsl_pos⟩) (hnorm_R _ (hsimp_mem ⟨0, hsl_pos⟩)) * w⁻¹ := by
      rw [hconj]; apply LinearEquiv.ext; intro u; simp [hw0]
    change reflEuc α (hnorm_R α hα) β ∈ Rfin
    rw [hsα, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    exact hW0_pres w hwW _ (hsimp_refl_R ⟨0, hsl_pos⟩ _ (hW0_pres w⁻¹ (W0.inv_mem hwW) β hβ))
  · intro i j hij
    have hi := hsimp _ (hsimp_mem_list i)
    have hj := hsimp _ (hsimp_mem_list j)
    rw [inner_vecOfIntList _ _ hi.1 hj.1]
    rcases hoff i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij) with h0 | hneg
    · left; rw [h0]; simp
    · right; rw [hneg]; push_cast; field_simp [hs2_ne]
  · intro i
    have hi := hsimp _ (hsimp_mem_list i)
    rw [inner_vecOfIntList _ _ hi.1 hhl]
    rcases hi.2.2.2 with h0 | h1
    · left; rw [h0]; simp
    · right; rw [h1]; push_cast; field_simp [hs2_ne]
  · intro i
    have hi := hsimp _ (hsimp_mem_list i)
    rw [inner_vecOfIntList _ _ hwl hi.1]
    exact div_pos (Int.cast_pos.mpr hi.2.2.1) hs2_pos
  · intro _ _
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · obtain ⟨w, hwW, hw0⟩ := horb0 α hα; exact ⟨w, hwW, ⟨0, hsl_pos⟩, hw0⟩
    · obtain ⟨gH, hgHW, _, hgH_eq⟩ := hword_lift wordH hwh1 _ h0_mem
      rw [hwh2] at hgH_eq
      obtain ⟨w, hwW, hw0⟩ := horb0 α hα
      refine ⟨w * gH⁻¹, W0.mul_mem hwW (W0.inv_mem hgHW), ?_⟩
      rw [LinearEquiv.mul_apply, ← hgH_eq]
      have hinv : gH⁻¹ (gH (vecOfIntList N scale (simple.getD 0 []))) =
          vecOfIntList N scale (simple.getD 0 []) := gH.symm_apply_apply _
      rw [hinv]; exact hw0

/-- Build a verified `RootSystemData N` from a kernel-checked `checkRootSystem` certificate. -/
def mkRootSystemData (N scale : ℕ) (tree : IntListTree) (simple : List (List ℤ))
    (highest weyl : List ℤ) (words : List (List ℕ)) (wordH : List ℕ)
    (hok : checkRootSystem N scale tree simple highest weyl words wordH = true) :
    RootSystemData N :=
  let h := checkRootSystem_spec N scale tree simple highest weyl words wordH hok
  { roots := (tree.toList.map (vecOfIntList N scale)).toFinset
    roots_norm := h.1
    roots_neg := h.2.1
    roots_refl_closed := h.2.2.1
    ιS := Fin simple.length
    simple := fun i => vecOfIntList N scale (simple.getD i.val [])
    simple_mem := h.2.2.2.1
    simple_off := h.2.2.2.2.1
    ιH := Unit
    highest := fun () => vecOfIntList N scale highest
    highest_mem := fun () => h.2.2.2.2.2.1
    highest_off := fun () () hne => (hne rfl).elim
    simple_highest := fun i () => h.2.2.2.2.2.2.1 i
    weylVec := vecOfIntList N scale weyl
    weylVec_pos := h.2.2.2.2.2.2.2.1
    orbit_simple := (h.2.2.2.2.2.2.2.2 h.1 h.2.2.2.1).1
    orbit_highest := fun α hα =>
      let ⟨w, hw, hweq⟩ := (h.2.2.2.2.2.2.2.2 h.1 h.2.2.2.1).2 α hα
      ⟨w, hw, (), hweq⟩ }

theorem mkRootSystemData_roots (N scale : ℕ) (tree : IntListTree) (simple : List (List ℤ))
    (highest weyl : List ℤ) (words : List (List ℕ)) (wordH : List ℕ)
    (hok : checkRootSystem N scale tree simple highest weyl words wordH = true) :
    (mkRootSystemData N scale tree simple highest weyl words wordH hok).roots =
      (tree.toList.map (vecOfIntList N scale)).toFinset := rfl

/-! ### 2. Orthogonal `ℓ`-fold direct sum `RootSystemData.pow` -/

/-- Block injection `ℝ^{N₀} →ₗ[ℝ] ℝ^{ℓ * N₀}` into block `j : Fin ℓ`. -/
def injBlock {ℓ N₀ : ℕ} (j : Fin ℓ) :
    EuclideanSpace ℝ (Fin N₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀)) where
  toFun u := WithLp.toLp 2 fun idx =>
    if (finProdFinEquiv.symm idx).1 = j then u.ofLp (finProdFinEquiv.symm idx).2 else 0
  map_add' u v := by ext idx; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c u := by ext idx; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Block projection `ℝ^{ℓ * N₀} →ₗ[ℝ] ℝ^{N₀}` from block `j : Fin ℓ`. -/
def projBlock {ℓ N₀ : ℕ} (j : Fin ℓ) :
    EuclideanSpace ℝ (Fin (ℓ * N₀)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N₀) where
  toFun v := WithLp.toLp 2 fun k => v.ofLp (finProdFinEquiv (j, k))
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

theorem projBlock_injBlock {ℓ N₀ : ℕ} (j k : Fin ℓ) (u : EuclideanSpace ℝ (Fin N₀)) :
    projBlock j (injBlock k u) = if j = k then u else 0 := by
  ext m
  simp only [projBlock, injBlock, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem inner_injBlock_right {ℓ N₀ : ℕ} (j : Fin ℓ) (v : EuclideanSpace ℝ (Fin (ℓ * N₀)))
    (u : EuclideanSpace ℝ (Fin N₀)) :
    inner ℝ v (injBlock j u) = inner ℝ (projBlock j v) u := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [injBlock, projBlock, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem inner_injBlock {ℓ N₀ : ℕ} (j k : Fin ℓ) (u v : EuclideanSpace ℝ (Fin N₀)) :
    inner ℝ (injBlock j u) (injBlock k v) = if j = k then inner ℝ u v else 0 := by
  rw [inner_injBlock_right, projBlock_injBlock]
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, inner_zero_left]

theorem sum_injBlock_projBlock {ℓ N₀ : ℕ} (v : EuclideanSpace ℝ (Fin (ℓ * N₀))) :
    ∑ j : Fin ℓ, injBlock j (projBlock j v) = v := by
  ext idx
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).1]
  · simp only [injBlock, projBlock, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Prod.mk.eta,
      Equiv.apply_symm_apply]
  · intro b _ hb
    simp only [injBlock, LinearMap.coe_mk, AddHom.coe_mk, if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lift an orthogonal map `g` on `ℝ^{N₀}` to act on block `j` and fix all other blocks. -/
def liftBlock {ℓ N₀ : ℕ} (j : Fin ℓ)
    (g : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)) :
    EuclideanSpace ℝ (Fin (ℓ * N₀)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀)) where
  toFun v := WithLp.toLp 2 fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = j then (g (projBlock j v)).ofLp p.2 else v.ofLp idx
  invFun v := WithLp.toLp 2 fun idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = j then (g.symm (projBlock j v)).ofLp p.2 else v.ofLp idx
  left_inv v := by
    ext idx
    have hproj : projBlock j (WithLp.toLp 2 fun i =>
        if (finProdFinEquiv.symm i).1 = j then (g (projBlock j v)).ofLp (finProdFinEquiv.symm i).2
        else v.ofLp i) = g (projBlock j v) := by
      ext k; simp only [projBlock, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, ↓reduceIte]
    dsimp only
    split_ifs with h
    · rw [hproj, g.symm_apply_apply]
      change v.ofLp (finProdFinEquiv (j, (finProdFinEquiv.symm idx).2)) = v.ofLp idx
      rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
    · rfl
  right_inv v := by
    ext idx
    have hproj : projBlock j (WithLp.toLp 2 fun i =>
        if (finProdFinEquiv.symm i).1 = j then (g.symm (projBlock j v)).ofLp (finProdFinEquiv.symm i).2
        else v.ofLp i) = g.symm (projBlock j v) := by
      ext k; simp only [projBlock, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, ↓reduceIte]
    dsimp only
    split_ifs with h
    · rw [hproj, g.apply_symm_apply]
      change v.ofLp (finProdFinEquiv (j, (finProdFinEquiv.symm idx).2)) = v.ofLp idx
      rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
    · rfl
  map_add' u v := by
    ext idx; simp only [PiLp.add_apply]; split_ifs <;> simp [map_add]
  map_smul' c u := by
    ext idx; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [map_smul]

theorem liftBlock_one {ℓ N₀ : ℕ} (j : Fin ℓ) :
    liftBlock j (1 : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)) = 1 := by
  apply LinearEquiv.ext; intro v; ext idx
  simp only [liftBlock, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_one,
    id_eq, projBlock]
  split_ifs with h
  · rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · rfl

theorem liftBlock_mul {ℓ N₀ : ℕ} (j : Fin ℓ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)) :
    liftBlock j (g₁ * g₂) = liftBlock j g₁ * liftBlock j g₂ := by
  apply LinearEquiv.ext; intro v; ext idx
  have hproj : projBlock j (liftBlock j g₂ v) = g₂ (projBlock j v) := by
    ext k
    simp only [projBlock, liftBlock, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply, ↓reduceIte]
  change (if (finProdFinEquiv.symm idx).1 = j then (g₁ (g₂ (projBlock j v))).ofLp (finProdFinEquiv.symm idx).2
      else v.ofLp idx) =
    (if (finProdFinEquiv.symm idx).1 = j then (g₁ (projBlock j (liftBlock j g₂ v))).ofLp (finProdFinEquiv.symm idx).2
      else (liftBlock j g₂ v).ofLp idx)
  split_ifs with h
  · rw [hproj]
  · simp only [liftBlock, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, if_neg h]

theorem liftBlock_inv {ℓ N₀ : ℕ} (j : Fin ℓ)
    (g : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)) :
    liftBlock j g⁻¹ = (liftBlock j g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← liftBlock_mul, inv_mul_cancel, liftBlock_one]

theorem liftBlock_injBlock {ℓ N₀ : ℕ} (j : Fin ℓ)
    (g : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀))
    (u : EuclideanSpace ℝ (Fin N₀)) :
    liftBlock j g (injBlock j u) = injBlock j (g u) := by
  ext idx
  have hproj : projBlock j (injBlock j u) = u := by rw [projBlock_injBlock, if_pos rfl]
  simp only [liftBlock, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hproj]
  simp only [injBlock, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl

theorem liftBlock_reflEuc {ℓ N₀ : ℕ} (j : Fin ℓ) (α : EuclideanSpace ℝ (Fin N₀))
    (hα : inner ℝ α α = 2) :
    have hαj : inner ℝ (injBlock j α) (injBlock j α) = 2 := by rw [inner_injBlock, if_pos rfl, hα]
    liftBlock j (reflEuc α hα) = reflEuc (injBlock j α) hαj := by
  intro hαj; apply LinearEquiv.ext; intro v; ext idx
  simp only [liftBlock, reflEuc_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_injBlock_right]
  change (if (finProdFinEquiv.symm idx).1 = j then
      (projBlock j v).ofLp (finProdFinEquiv.symm idx).2 -
        inner ℝ (projBlock j v) α * α.ofLp (finProdFinEquiv.symm idx).2
      else v.ofLp idx) =
    v.ofLp idx - inner ℝ (projBlock j v) α *
      (if (finProdFinEquiv.symm idx).1 = j then α.ofLp (finProdFinEquiv.symm idx).2 else 0)
  split_ifs with h
  · change v.ofLp (finProdFinEquiv (j, (finProdFinEquiv.symm idx).2)) - _ = _
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]
  · ring

/-- Orthogonal `ℓ`-fold direct sum `RS₀^ℓ` as a `RootSystemData (ℓ * N₀)`. -/
def powRootSystem {N₀ : ℕ} (RS₀ : RootSystemData N₀) (ℓ : ℕ) :
    RootSystemData (ℓ * N₀) := by
  classical
  let Rpow : Finset (EuclideanSpace ℝ (Fin (ℓ * N₀))) :=
    Finset.univ.biUnion fun j : Fin ℓ => RS₀.roots.image (injBlock j)
  have hnorm : ∀ α ∈ Rpow, inner ℝ α α = 2 := by
    intro α hα
    obtain ⟨j, _, hmem⟩ := Finset.mem_biUnion.mp hα
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    rw [inner_injBlock, if_pos rfl, RS₀.roots_norm r hr]
  let simpP : (Fin ℓ × RS₀.ιS) → EuclideanSpace ℝ (Fin (ℓ * N₀)) :=
    fun p => injBlock p.1 (RS₀.simple p.2)
  have hsimp_mem : ∀ p, simpP p ∈ Rpow := fun p =>
    Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_image_of_mem _ (RS₀.simple_mem p.2)⟩
  let Wpow : Subgroup (EuclideanSpace ℝ (Fin (ℓ * N₀)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀))) :=
    Subgroup.closure (Set.range fun p : Fin ℓ × RS₀.ιS =>
      reflEuc (simpP p) (hnorm _ (hsimp_mem p)))
  have hlift_W : ∀ (j : Fin ℓ) (w : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)),
      w ∈ RS₀.W0Euc → liftBlock j w ∈ Wpow := by
    intro j w hw
    induction hw using Subgroup.closure_induction with
    | mem _ hg =>
      obtain ⟨i, rfl⟩ := hg
      rw [liftBlock_reflEuc]
      exact Subgroup.subset_closure ⟨(j, i), rfl⟩
    | one => rw [liftBlock_one]; exact Wpow.one_mem
    | mul a b _ _ ha hb => rw [liftBlock_mul]; exact Wpow.mul_mem ha hb
    | inv a _ ha => rw [liftBlock_inv]; exact Wpow.inv_mem ha
  exact
    { roots := Rpow
      roots_norm := hnorm
      roots_neg := by
        intro α hα
        obtain ⟨j, _, hmem⟩ := Finset.mem_biUnion.mp hα
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
        rw [← map_neg]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image_of_mem _ (RS₀.roots_neg r hr)⟩
      roots_refl_closed := by
        intro α hα β hβ
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hβ
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
        rw [inner_injBlock]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos rfl, ← map_smul, ← map_sub]
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (RS₀.roots_refl_closed r hr s hs)⟩
        · rw [if_neg hkj, zero_smul, sub_zero]
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩
      ιS := Fin ℓ × RS₀.ιS
      simple := simpP
      simple_mem := hsimp_mem
      simple_off := by
        rintro ⟨j, i⟩ ⟨k, i'⟩ hne
        simp only [simpP, inner_injBlock]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl]
          exact RS₀.simple_off i i' (fun h => hne (by rw [h]))
        · left; exact if_neg hjk
      ιH := Fin ℓ × RS₀.ιH
      highest := fun p => injBlock p.1 (RS₀.highest p.2)
      highest_mem := fun p =>
        Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
          Finset.mem_image_of_mem _ (RS₀.highest_mem p.2)⟩
      highest_off := by
        rintro ⟨j, k⟩ ⟨j', k'⟩ hne
        rw [inner_injBlock]
        by_cases hjj : j = j'
        · subst hjj; rw [if_pos rfl]; exact RS₀.highest_off k k' (fun h => hne (by rw [h]))
        · exact if_neg hjj
      simple_highest := by
        rintro ⟨j, i⟩ ⟨k, l⟩
        simp only [simpP, inner_injBlock]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl]; exact RS₀.simple_highest i l
        · left; exact if_neg hjk
      weylVec := ∑ j : Fin ℓ, injBlock j RS₀.weylVec
      weylVec_pos := by
        rintro ⟨j, i⟩
        simp only [simpP, sum_inner, inner_injBlock]
        rw [Finset.sum_eq_single j]
        · rw [if_pos rfl]; exact RS₀.weylVec_pos i
        · intro b _ hbj; exact if_neg hbj
        · intro h; exact absurd (Finset.mem_univ j) h
      orbit_simple := by
        intro α hα
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨w, hwW, i, hwi⟩ := RS₀.orbit_simple r hr
        exact ⟨liftBlock j w, hlift_W j w hwW, (j, i), by rw [liftBlock_injBlock, hwi]⟩
      orbit_highest := by
        intro α hα
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨w, hwW, k, hwk⟩ := RS₀.orbit_highest r hr
        exact ⟨liftBlock j w, hlift_W j w hwW, (j, k), by rw [liftBlock_injBlock, hwk]⟩ }

/-- Diagonal vector `(w, w, ..., w) ∈ ℝ^{ℓ * N₀}`. -/
def diagVec {ℓ N₀ : ℕ} (w : EuclideanSpace ℝ (Fin N₀)) : EuclideanSpace ℝ (Fin (ℓ * N₀)) :=
  ∑ j : Fin ℓ, injBlock j w

theorem diagVec_mem_KStar {N₀ ℓ : ℕ} {RS₀ : RootSystemData N₀}
    {w : EuclideanSpace ℝ (Fin N₀)} (hw : w ∈ RS₀.KStar) :
    diagVec (ℓ := ℓ) w ∈ (powRootSystem RS₀ ℓ).KStar := by
  intro α hα
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
  simp only [diagVec, sum_inner, inner_injBlock]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]; exact hw r hr
  · intro b _ hbj; exact if_neg hbj
  · intro h; exact absurd (Finset.mem_univ j) h

theorem inner_diagVec {ℓ N₀ : ℕ} (w : EuclideanSpace ℝ (Fin N₀)) :
    inner ℝ (diagVec (ℓ := ℓ) w) (diagVec (ℓ := ℓ) w) = (ℓ : ℝ) * inner ℝ w w := by
  simp only [diagVec, sum_inner, inner_sum, inner_injBlock]
  have : ∀ j : Fin ℓ, (∑ k : Fin ℓ, if k = j then inner ℝ w w else 0) = inner ℝ w w := fun j => by
    rw [Finset.sum_eq_single j]
    · exact if_pos rfl
    · intro k _ hkj; exact if_neg hkj
    · intro h; exact absurd (Finset.mem_univ j) h
  exact (Finset.sum_congr rfl fun j _ => this j).trans (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-! ### 3. Even-dilation (`ℓ = 2` and `ℓ = 4`) vertical ADE thinness engine -/

/-- Matrix-vector product `(M * v)` on integer lists of length `N₀`. -/
def matVecInt (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map fun row => listDot row v

/-- Integer matrix product `A * B` on `N₀ × N₀` row lists. -/
def matMulInt (N₀ : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  A.map fun row =>
    (List.range N₀).map fun j =>
      ((List.range N₀).map fun k => row.getD k 0 * (B.getD k []).getD j 0).sum

/-- Top-level helper for exact scaled integer matrix power check `R_0^ordR = I`. -/
def checkMatPowIdLoop (N₀ : ℕ) (D_R : ℤ) (M : List (List ℤ)) : ℕ → List (List ℤ) → Bool
  | 0, cur =>
    let eyeD := (List.range N₀).map fun i => (List.range N₀).map fun j => if i == j then D_R else 0
    cur == eyeD
  | k + 1, cur =>
    let prod := matMulInt N₀ M cur
    prod.all (fun row => row.all fun x => x % D_R == 0) &&
    checkMatPowIdLoop N₀ D_R M k (prod.map fun row => row.map (· / D_R))

/-- Exact scaled integer power check `R_0^ordR = I` (with common denominator `D_R`). -/
def checkMatPowId (N₀ : ℕ) (D_R : ℤ) (ordR : ℕ) (M : List (List ℤ)) : Bool :=
  let eyeD := (List.range N₀).map fun i => (List.range N₀).map fun j => if i == j then D_R else 0
  checkMatPowIdLoop N₀ D_R M ordR eyeD

/-- Dilate a polynomial coefficient list `P(x)` to `P(x^ℓ)`. -/
def listDilate (ℓ : ℕ) (P : List ℤ) : List ℤ :=
  if P.isEmpty then []
  else (List.range ((P.length - 1) * ℓ + 1)).map fun k =>
    if k % ℓ == 0 then P.getD (k / ℓ) 0 else 0

/-- Top-level helper for `evalPolyMatVecInt`. -/
def evalPolyMatVecGo (D_R : ℤ) (M : List (List ℤ)) : List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | [], _, acc => some acc
  | c :: cs, cur, acc =>
    let acc' := List.zipWith (fun a x => a + c * x) acc cur
    if cs.isEmpty then some acc'
    else
      let nxt := matVecInt M cur
      if nxt.all (· % D_R == 0) then evalPolyMatVecGo D_R M cs (nxt.map (· / D_R)) acc' else none

/-- Evaluate integer polynomial `q` at `R_0 = M / D_R` applied to scaled vector `v`. -/
def evalPolyMatVecInt (D_R : ℤ) (M : List (List ℤ)) (q : List ℤ) (v : List ℤ) : Option (List ℤ) :=
  evalPolyMatVecGo D_R M q v (v.map fun _ => 0)

theorem listCoeff_eq_getD : ∀ (L : List ℤ) (k : ℕ), listCoeff L k = L.getD k 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: as, k + 1 => listCoeff_eq_getD as k

private theorem cycProdZ_monic : ∀ L : List ℕ, (cycProdZ L).Monic
  | [] => by simp [cycProdZ]
  | k :: ks => by
    simp only [cycProdZ, List.map_cons, List.prod_cons]
    exact (Polynomial.cyclotomic.monic k ℤ).mul (cycProdZ_monic ks)

theorem polyOfList_coeff (P : List ℤ) (k : ℕ) : (polyOfList P).coeff k = listCoeff P k := by
  induction P generalizing k with
  | nil => simp [polyOfList, listCoeff]
  | cons a as ih =>
    rcases k with _ | k
    · simp [polyOfList, listCoeff]
    · simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, listCoeff]

theorem polyOfList_map_mul (c : ℤ) (L : List ℤ) :
    polyOfList (L.map (c * ·)) = Polynomial.C c * polyOfList L := by
  ext j
  rw [polyOfList_coeff, Polynomial.coeff_C_mul, polyOfList_coeff, listCoeff_eq_getD, listCoeff_eq_getD,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[j]? <;> simp

theorem list_map_mul_ediv_cancel (D : ℤ) :
    ∀ l : List ℤ, (∀ x ∈ l, x % D = 0) → l.map (fun x => D * (x / D)) = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (h x (List.mem_cons_self ..))),
      list_map_mul_ediv_cancel D xs fun y hy => h y (List.mem_cons_of_mem x hy)⟩

/-- Decidable kernel certificate for an even-dilated (`ℓ ∈ {2, 4}`) universal ADE star witness. -/
def checkAdeCase (N₀ scale ℓ m D_R ordR w_den D_w : ℕ)
    (tree : IntListTree) (R0_int : List (List ℤ)) (emb : List (List ℤ))
    (w_int w_coeffs P_seed Q_seed q1 c_seq : List ℤ)
    (p_core q_core : List ℕ) (sgn_P : ℤ) : Bool :=
  let D : ℤ := D_R
  let s2 : ℤ := (scale * scale : ℕ)
  let roots := tree.toList
  decide (0 < scale) && decide (0 < D_R) && decide (0 < ordR) && decide (0 < w_den) &&
  decide (0 < D_w) && decide (0 < m) &&
  (R0_int.length == N₀) && (R0_int.all fun r => r.length == N₀) &&
  (emb.length == m) && (emb.all fun v => v.length == N₀ && tree.mem v) &&
  (w_int.length == N₀) && (w_coeffs.length == m) &&
  (P_seed.length == m + 1) && (Q_seed.length == m + 1) && (q1.length == m) &&
  (c_seq.length == m + 1) &&
  -- (1) R_0 is orthogonal: R0_intᵀ * R0_int = D² I
  ((List.range N₀).all fun i =>
    (List.range N₀).all fun j =>
      let ip := ((List.range N₀).map fun k =>
        (R0_int.getD k []).getD i 0 * (R0_int.getD k []).getD j 0).sum
      ip == if i == j then D * D else 0) &&
  -- (2) R_0 preserves all roots in `tree`
  (roots.all fun r =>
    let mv := matVecInt R0_int r
    mv.all (· % D == 0) && tree.mem (mv.map (· / D))) &&
  -- (3) R_0^ordR = I
  checkMatPowId N₀ D ordR R0_int &&
  -- (4) Cyclic action on `emb`: R_0 (emb k) = emb (k+1), and R_0 (emb (m-1)) = -∑ Q_seed_j emb_j
  ((List.range (m - 1)).all fun k =>
    matVecInt R0_int (emb.getD k []) == (emb.getD (k + 1) []).map (D * ·)) &&
  (let last := emb.getD (m - 1) []
   let mv := matVecInt R0_int last
   let rhs := (List.range N₀).map fun j =>
     -(((List.range m).map fun k => Q_seed.getD k 0 * (emb.getD k []).getD j 0).sum)
   mv == rhs.map (D * ·) && Q_seed.getD m 0 == 1) &&
  -- (5) Q_seed(x) = (x - 1) * q1(x), anti-palindromic Q_seed, and v_fix = q1(R_0) a_0 ≠ 0
  listEq Q_seed (listMul [-1, 1] q1) &&
  ((List.range (m + 1)).all fun i => Q_seed.getD (m - i) 0 == -Q_seed.getD i 0) &&
  (match evalPolyMatVecInt D R0_int q1 (emb.getD 0 []) with
   | none => false
   | some vfix =>
     vfix.any (· != 0) &&
     (List.range m).all fun k => evalPolyMatVecInt D R0_int q1 (emb.getD k []) == some vfix) &&
  -- (6) Exact moments c_seq[k] = ⟨a_0, R_0^k a_0⟩ for k = 0..m (using emb_k for k < m, and R_0 emb_{m-1} for k = m)
  ((List.range m).all fun k =>
    listDot (emb.getD 0 []) (emb.getD k []) == c_seq.getD k 0 * s2) &&
  (let a_m := (List.range N₀).map fun j =>
     -(((List.range m).map fun k => Q_seed.getD k 0 * (emb.getD k []).getD j 0).sum)
   listDot (emb.getD 0 []) a_m == c_seq.getD m 0 * s2) &&
  -- (7) Exact initial convolution Q_seed * (c_seq - δ_0) = -P_seed (for k = 0..m)
  ((List.range (m + 1)).all fun k =>
    let lhs := ((List.range (k + 1)).map fun j =>
      let f0 := c_seq.getD (k - j) 0 - if k - j == 0 then 1 else 0
      Q_seed.getD j 0 * f0).sum
    lhs == -P_seed.getD k 0) &&
  -- (8) Minuscule star witness w = w_int / (scale * w_den) ∈ span(emb) ∩ K_{RS₀} with ℓ * ‖w‖² > 2
  ((List.range N₀).all fun j =>
    (D_w : ℤ) * w_int.getD j 0 ==
      (w_den : ℤ) * ((List.range m).map fun k => w_coeffs.getD k 0 * (emb.getD k []).getD j 0).sum) &&
  (roots.all fun r => |listDot w_int r| ≤ (w_den : ℤ) * s2) &&
  decide (2 * ((w_den * w_den : ℕ) : ℤ) * s2 < (ℓ : ℤ) * listDot w_int w_int) &&
  -- (9) Dilated polynomial identities matching (p_core, q_core)
  (let f_orig := listProd ([1, 1, 1] ++ p_core |>.map cycList)
   let g_orig := listProd ([2] ++ q_core |>.map cycList)
   let P_dil := listDilate ℓ P_seed
   let Q_dil := listDilate ℓ Q_seed
   (sgn_P == 1 || sgn_P == -1) &&
   listEq (listMul P_dil [1, 1]) (g_orig.map (sgn_P * ·)) &&
   listEq (listMul Q_dil [1, -2, 1]) ((listMul [1, 1] f_orig).map (sgn_P * ·)))

/-- Linear equivalence on `ℝ^{N₀}` from an exact scaled orthogonal integer matrix `R0_int / D_R`. -/
def matEquivOfInt {N₀ : ℕ} (D_R : ℕ) (hD : 0 < D_R) (M : List (List ℤ))
    (horth : ∀ i j : Fin N₀,
      (∑ k : Fin N₀, ((M.getD k.val []).getD i.val 0 : ℝ) * ((M.getD k.val []).getD j.val 0 : ℝ)) =
        if i = j then ((D_R : ℝ) * (D_R : ℝ)) else 0) :
    EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀) := by
  let L : EuclideanSpace ℝ (Fin N₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin N₀) :=
    { toFun := fun v => WithLp.toLp 2 fun i =>
        (∑ j : Fin N₀, ((M.getD i.val []).getD j.val 0 : ℝ) * v.ofLp j) / (D_R : ℝ)
      map_add' := fun u v => by
        ext i; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun c u => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
  have hL_isom : ∀ u v, inner ℝ (L u) (L v) = inner ℝ u v := by
    intro u v
    have hD_ne : (D_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    have hexp :
        (∑ i : Fin N₀,
          ((∑ j : Fin N₀, ((M.getD i.val []).getD j.val 0 : ℝ) * v.ofLp j) / (D_R : ℝ)) *
          ((∑ k : Fin N₀, ((M.getD i.val []).getD k.val 0 : ℝ) * u.ofLp k) / (D_R : ℝ))) =
        (∑ j : Fin N₀, ∑ k : Fin N₀,
          (∑ i : Fin N₀, ((M.getD i.val []).getD j.val 0 : ℝ) * ((M.getD i.val []).getD k.val 0 : ℝ)) *
            (v.ofLp j * u.ofLp k)) / ((D_R : ℝ) * (D_R : ℝ)) := by
      simp_rw [div_mul_div_comm, ← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexp]
    simp_rw [horth]
    have hdiag :
        (∑ j : Fin N₀, ∑ k : Fin N₀,
          (if j = k then (D_R : ℝ) * (D_R : ℝ) else 0) * (v.ofLp j * u.ofLp k)) =
        ((D_R : ℝ) * (D_R : ℝ)) * ∑ j : Fin N₀, v.ofLp j * u.ofLp j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdiag, mul_div_cancel_left₀ _ (mul_ne_zero hD_ne hD_ne)]
  have hL_inj : Function.Injective L := fun u v huv => by
    have h0 : inner ℝ (u - v) (u - v) = 0 := by
      rw [← hL_isom (u - v) (u - v), map_sub, huv, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  exact LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩

theorem matEquivOfInt_isom {N₀ : ℕ} (D_R : ℕ) (hD : 0 < D_R) (M : List (List ℤ))
    (horth : ∀ i j : Fin N₀,
      (∑ k : Fin N₀, ((M.getD k.val []).getD i.val 0 : ℝ) * ((M.getD k.val []).getD j.val 0 : ℝ)) =
        if i = j then ((D_R : ℝ) * (D_R : ℝ)) else 0)
    (u v : EuclideanSpace ℝ (Fin N₀)) :
    inner ℝ (matEquivOfInt D_R hD M horth u) (matEquivOfInt D_R hD M horth v) = inner ℝ u v := by
  have hD_ne : (D_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [matEquivOfInt, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial]
  have hexp :
      (∑ i : Fin N₀,
        ((∑ j : Fin N₀, ((M.getD i.val []).getD j.val 0 : ℝ) * v.ofLp j) / (D_R : ℝ)) *
        ((∑ k : Fin N₀, ((M.getD i.val []).getD k.val 0 : ℝ) * u.ofLp k) / (D_R : ℝ))) =
      (∑ j : Fin N₀, ∑ k : Fin N₀,
        (∑ i : Fin N₀, ((M.getD i.val []).getD j.val 0 : ℝ) * ((M.getD i.val []).getD k.val 0 : ℝ)) *
          (v.ofLp j * u.ofLp k)) / ((D_R : ℝ) * (D_R : ℝ)) := by
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp]; simp_rw [horth]
  have hdiag :
      (∑ j : Fin N₀, ∑ k : Fin N₀,
        (if j = k then (D_R : ℝ) * (D_R : ℝ) else 0) * (v.ofLp j * u.ofLp k)) =
      ((D_R : ℝ) * (D_R : ℝ)) * ∑ j : Fin N₀, v.ofLp j * u.ofLp j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hdiag, mul_div_cancel_left₀ _ (mul_ne_zero hD_ne hD_ne)]

/-- Cyclic block-shift operator `R(u_0, ..., u_{ℓ-1}) = (R_0 u_{ℓ-1}, u_0, ..., u_{ℓ-2})` on `ℝ^{ℓ * N₀}`. -/
def blockShiftEquiv {N₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (R₀ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)) :
    EuclideanSpace ℝ (Fin (ℓ * N₀)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀)) where
  toFun v := ∑ j : Fin ℓ,
    if hj : j.val = 0 then injBlock j (R₀ (projBlock ⟨ℓ - 1, by omega⟩ v))
    else injBlock j (projBlock ⟨j.val - 1, by omega⟩ v)
  invFun v := ∑ j : Fin ℓ,
    if hj : j.val + 1 = ℓ then injBlock j (R₀.symm (projBlock ⟨0, hℓ⟩ v))
    else injBlock j (projBlock ⟨j.val + 1, by omega⟩ v)
  left_inv v := by
    dsimp only
    have hproj : ∀ k : Fin ℓ, projBlock k (∑ j : Fin ℓ,
        if hj : j.val = 0 then injBlock j (R₀ (projBlock ⟨ℓ - 1, by omega⟩ v))
        else injBlock j (projBlock ⟨j.val - 1, by omega⟩ v)) =
        if hk : k.val = 0 then R₀ (projBlock ⟨ℓ - 1, by omega⟩ v)
        else projBlock ⟨k.val - 1, by omega⟩ v := by
      intro k; rw [map_sum, Finset.sum_eq_single k]
      · split_ifs <;> simp [projBlock_injBlock]
      · intro b _ hbk; split_ifs <;> simp [projBlock_injBlock, Ne.symm hbk]
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_rhs => rw [← sum_injBlock_projBlock v]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hproj ⟨0, hℓ⟩, dif_pos rfl, R₀.symm_apply_apply]
      have hjeq : (⟨ℓ - 1, by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp only; omega)
      rw [hjeq]
    · rw [hproj ⟨j.val + 1, by omega⟩, dif_neg (by dsimp only; omega)]
      have hjeq : (⟨j.val + 1 - 1, by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp only; omega)
      rw [hjeq]
  right_inv v := by
    dsimp only
    have hproj : ∀ k : Fin ℓ, projBlock k (∑ j : Fin ℓ,
        if hj : j.val + 1 = ℓ then injBlock j (R₀.symm (projBlock ⟨0, hℓ⟩ v))
        else injBlock j (projBlock ⟨j.val + 1, by omega⟩ v)) =
        if hk : k.val + 1 = ℓ then R₀.symm (projBlock ⟨0, hℓ⟩ v)
        else projBlock ⟨k.val + 1, by omega⟩ v := by
      intro k; rw [map_sum, Finset.sum_eq_single k]
      · split_ifs <;> simp [projBlock_injBlock]
      · intro b _ hbk; split_ifs <;> simp [projBlock_injBlock, Ne.symm hbk]
      · intro h; exact absurd (Finset.mem_univ k) h
    conv_rhs => rw [← sum_injBlock_projBlock v]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hproj ⟨ℓ - 1, by omega⟩, dif_pos (by dsimp only; omega), R₀.apply_symm_apply]
      have hjeq : (⟨0, hℓ⟩ : Fin ℓ) = j := Fin.ext (by dsimp only; omega)
      rw [hjeq]
    · rw [hproj ⟨j.val - 1, by omega⟩, dif_neg (by dsimp only; omega)]
      have hjeq : (⟨j.val - 1 + 1, by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp only; omega)
      rw [hjeq]
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_add]
  map_smul' c u := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_smul]

theorem blockShiftEquiv_injBlock {N₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (R₀ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀))
    (k : Fin ℓ) (u : EuclideanSpace ℝ (Fin N₀)) :
    blockShiftEquiv hℓ R₀ (injBlock k u) =
      if hk : k.val + 1 = ℓ then injBlock ⟨0, hℓ⟩ (R₀ u)
      else injBlock ⟨k.val + 1, by omega⟩ u := by
  simp only [blockShiftEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨0, hℓ⟩ : Fin ℓ)]
    · rw [dif_pos rfl, projBlock_injBlock, if_pos (Fin.ext (by dsimp only; omega))]
    · intro b _ hb0
      have hb_ne : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
      rw [dif_neg hb_ne, projBlock_injBlock, if_neg (by intro h; have hv : b.val - 1 = k.val := congrArg Fin.val h; omega), map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (⟨k.val + 1, by omega⟩ : Fin ℓ)]
    · rw [dif_neg (by dsimp only; omega), projBlock_injBlock, if_pos (Fin.ext (by dsimp only; omega))]
    · intro b _ hbk
      split_ifs with hb0
      · rw [projBlock_injBlock, if_neg (by intro h; have hv : ℓ - 1 = k.val := congrArg Fin.val h; omega), map_zero, map_zero]
      · rw [projBlock_injBlock, if_neg (by intro h; apply hbk; have hv : b.val - 1 = k.val := congrArg Fin.val h; exact Fin.ext (show b.val = k.val + 1 by omega)), map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem blockShiftEquiv_isom {N₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (R₀ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀))
    (hR₀ : ∀ u v, inner ℝ (R₀ u) (R₀ v) = inner ℝ u v)
    (u v : EuclideanSpace ℝ (Fin (ℓ * N₀))) :
    inner ℝ (blockShiftEquiv hℓ R₀ u) (blockShiftEquiv hℓ R₀ v) = inner ℝ u v := by
  have hu := sum_injBlock_projBlock u
  have hv := sum_injBlock_projBlock v
  conv_lhs => rw [← hu, ← hv, map_sum, map_sum]
  conv_rhs => rw [← hu, ← hv]
  simp only [sum_inner, inner_sum, blockShiftEquiv_injBlock]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val + 1 = ℓ <;> by_cases hk : k.val + 1 = ℓ
  · rw [dif_pos hj, dif_pos hk]
    have hjk : j = k := Fin.ext (by omega)
    rw [inner_injBlock, if_pos rfl, hR₀, inner_injBlock, if_pos hjk]
  · rw [dif_pos hj, dif_neg hk]
    rw [inner_injBlock, if_neg (by intro h; have hv : 0 = k.val + 1 := congrArg Fin.val h; omega),
      inner_injBlock, if_neg (by intro h; subst h; exact hk hj)]
  · rw [dif_neg hj, dif_pos hk]
    rw [inner_injBlock, if_neg (by intro h; have hv : j.val + 1 = 0 := congrArg Fin.val h; omega),
      inner_injBlock, if_neg (by intro h; subst h; exact hj hk)]
  · rw [dif_neg hj, dif_neg hk, inner_injBlock, inner_injBlock]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [if_neg (by intro h; apply hjk; exact Fin.ext (by have hv : j.val + 1 = k.val + 1 := congrArg Fin.val h; omega)),
        if_neg hjk]

theorem blockShiftEquiv_pow_injBlock_zero {N₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (R₀ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀))
    (u : EuclideanSpace ℝ (Fin N₀)) :
    ∀ k : ℕ, (blockShiftEquiv hℓ R₀ ^ k) (injBlock ⟨0, hℓ⟩ u) =
      injBlock ⟨k % ℓ, Nat.mod_lt k hℓ⟩ ((R₀ ^ (k / ℓ)) u)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', LinearEquiv.mul_apply, blockShiftEquiv_pow_injBlock_zero hℓ R₀ u k,
      blockShiftEquiv_injBlock]
    have hdm := Nat.div_add_mod k ℓ
    have hlt := Nat.mod_lt k hℓ
    split_ifs with h
    · dsimp only at h
      have hk1 : k + 1 = ℓ * (k / ℓ + 1) := by linarith
      have hmod : (k + 1) % ℓ = 0 := by rw [hk1, Nat.mul_mod_right]
      have hdiv : (k + 1) / ℓ = k / ℓ + 1 := by rw [hk1, Nat.mul_div_cancel_left _ hℓ]
      have hidx : (⟨0, hℓ⟩ : Fin ℓ) = ⟨(k + 1) % ℓ, Nat.mod_lt (k + 1) hℓ⟩ :=
        Fin.ext hmod.symm
      rw [hdiv, pow_succ', LinearEquiv.mul_apply, hidx]
    · dsimp only at h
      have hk1 : k + 1 = ℓ * (k / ℓ) + (k % ℓ + 1) := by linarith
      have hmod : (k + 1) % ℓ = k % ℓ + 1 := by
        rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (k + 1) / ℓ = k / ℓ := by
        have hzero : (k % ℓ + 1) / ℓ = 0 := Nat.div_eq_of_lt (by omega)
        rw [hk1, Nat.mul_add_div hℓ, hzero, add_zero]
      have hidx : (⟨k % ℓ + 1, by omega⟩ : Fin ℓ) = ⟨(k + 1) % ℓ, Nat.mod_lt (k + 1) hℓ⟩ :=
        Fin.ext hmod.symm
      rw [hdiv, hidx]

theorem blockShiftEquiv_pow_ell {N₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (R₀ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀)) :
    ∀ v : EuclideanSpace ℝ (Fin (ℓ * N₀)),
      (blockShiftEquiv hℓ R₀ ^ ℓ) v = ∑ j : Fin ℓ, injBlock j (R₀ (projBlock j v)) := by
  intro v
  have h1 : ∀ (k : Fin ℓ) (u : EuclideanSpace ℝ (Fin N₀)),
      (blockShiftEquiv hℓ R₀ ^ ℓ) (injBlock k u) = injBlock k (R₀ u) := by
    intro k u
    have hshift : injBlock k u = (blockShiftEquiv hℓ R₀ ^ k.val) (injBlock ⟨0, hℓ⟩ u) := by
      rw [blockShiftEquiv_pow_injBlock_zero, Nat.div_eq_of_lt k.isLt, pow_zero]
      have hidx : (⟨k.val % ℓ, Nat.mod_lt k.val hℓ⟩ : Fin ℓ) = k :=
        Fin.ext (Nat.mod_eq_of_lt k.isLt)
      rw [hidx]; rfl
    rw [hshift, ← LinearEquiv.mul_apply, ← pow_add, blockShiftEquiv_pow_injBlock_zero]
    have hmod : (ℓ + k.val) % ℓ = k.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
    have hdiv : (ℓ + k.val) / ℓ = 1 := by
      have := Nat.add_div_left k.val hℓ; rw [Nat.div_eq_of_lt k.isLt] at this; omega
    have hidx : (⟨(ℓ + k.val) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = k := Fin.ext hmod
    rw [hdiv, pow_one, hidx]
  conv_lhs => rw [← sum_injBlock_projBlock v, map_sum]
  exact Finset.sum_congr rfl fun j _ => h1 j (projBlock j v)

/-- Helper: subgroup `⟨R, -I⟩` is finite whenever `R ^ M = 1` (`M > 0`). -/
theorem closure_finite_of_pow_eq_one {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    {M : ℕ} (hM : 0 < M) (hpow : R ^ M = 1) :
    (Subgroup.closure ({R, LinearEquiv.neg ℝ} : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))).Finite := by
  let S : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
    Set.range fun p : Bool × Fin M => if p.1 then (LinearEquiv.neg ℝ) * R ^ p.2.val else R ^ p.2.val
  have hS_fin : S.Finite := Set.finite_range _
  have hcomm : LinearEquiv.neg ℝ * R = R * LinearEquiv.neg ℝ := by
    apply LinearEquiv.ext; intro x; simp [LinearEquiv.mul_apply, map_neg]
  have hcomm_pow : ∀ k : ℕ, LinearEquiv.neg ℝ * R ^ k = R ^ k * LinearEquiv.neg ℝ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc]
  have hneg_sq : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) *
      LinearEquiv.neg ℝ = 1 := by
    apply LinearEquiv.ext; intro x; simp [LinearEquiv.mul_apply]
  have hpow_mod : ∀ k : ℕ, R ^ k = R ^ (k % M) := fun k => by
    have hdiv := Nat.div_add_mod k M
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]
  let H : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
    { carrier := S
      one_mem' := ⟨(false, ⟨0, hM⟩), by simp⟩
      mul_mem' := by
        rintro _ _ ⟨⟨b1, k1⟩, rfl⟩ ⟨⟨b2, k2⟩, rfl⟩
        refine ⟨(if b1 == b2 then false else true, ⟨(k1.val + k2.val) % M, Nat.mod_lt _ hM⟩), ?_⟩
        cases b1 <;> cases b2 <;> simp only [beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        · rw [← pow_add, ← hpow_mod]
        · rw [← mul_assoc, ← hcomm_pow, mul_assoc, ← pow_add, ← hpow_mod]
        · rw [mul_assoc, ← pow_add, ← hpow_mod]
        · rw [mul_assoc, ← mul_assoc (R ^ k1.val), ← hcomm_pow, ← mul_assoc, ← mul_assoc,
            hneg_sq, one_mul, ← pow_add, ← hpow_mod]
      inv_mem' := by
        rintro _ ⟨⟨b, k⟩, rfl⟩
        refine ⟨(b, ⟨(M - k.val) % M, Nat.mod_lt _ hM⟩), ?_⟩
        have hinv_R : (R ^ k.val)⁻¹ = R ^ ((M - k.val) % M) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← hpow_mod, ← pow_add, Nat.add_sub_of_le (le_of_lt k.isLt), hpow]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hinv_R.symm
        · rw [mul_inv_rev, hinv_R, show (LinearEquiv.neg ℝ)⁻¹ = LinearEquiv.neg ℝ by
            exact inv_eq_of_mul_eq_one_right hneg_sq, hcomm_pow] }
  have hle : Subgroup.closure ({R, LinearEquiv.neg ℝ} : Set _) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨(false, ⟨1 % M, Nat.mod_lt _ hM⟩), by simp [← hpow_mod]⟩
    · exact ⟨(true, ⟨0, hM⟩), by simp⟩
  exact hS_fin.subset hle

/-- Lifting `(R - I) p_S(R) = 0` on `S` to `(XHatR - I)^3 * p_S(XHatR) = 0` on `ℝ × S × ℝ`. -/
theorem aeval_XHatR_cube_mul_eq_zero {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (β : EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hβ_S : β ∈ S) (hR_S : ∀ u ∈ S, R u ∈ S)
    (pS : ℝ[X]) (hpS : ∀ u ∈ S, Polynomial.aeval R.toLinearMap ((X - 1) * pS) u = 0)
    (v : HatR N) (hv : v.2.1 ∈ S) :
    Polynomial.aeval (XHatR R hR β).toLinearMap ((X - 1) ^ 3 * pS) v = 0 := by
  let Xop := (XHatR R hR β).toLinearMap
  have h1 : ∀ w : HatR N, w.2.2 = 0 → ∀ (P : ℝ[X]),
      (Polynomial.aeval Xop P w).2.2 = 0 ∧
      (Polynomial.aeval Xop P w).2.1 = Polynomial.aeval R.toLinearMap P w.2.1 := by
    intro w hw P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, Prod.snd_add, Prod.fst_add, hp.1, hq.1, add_zero,
        hp.2, hq.2, true_and]
    | monomial k c =>
      have hpow : ∀ n : ℕ, ((Xop ^ n) w).2.2 = 0 ∧ ((Xop ^ n) w).2.1 = (R.toLinearMap ^ n) w.2.1 := by
        intro n
        induction n with
        | zero => simp [hw]
        | succ n ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          refine ⟨by change ((Xop ^ n) w).2.2 = 0; exact ih.1, ?_⟩
          change R ((Xop ^ n) w).2.1 + ((Xop ^ n) w).2.2 • β = R ((R.toLinearMap ^ n) w.2.1)
          rw [ih.1, zero_smul, add_zero, ih.2]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, Prod.smul_snd,
        Prod.smul_fst, (hpow k).1, (hpow k).2, smul_zero, true_and]
  have hstep1 : (Polynomial.aeval Xop (X - 1 : ℝ[X]) v).2.2 = 0 ∧
      (Polynomial.aeval Xop (X - 1 : ℝ[X]) v).2.1 ∈ S := by
    simp only [map_sub, map_one, Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply]
    refine ⟨by change v.2.2 - v.2.2 = 0; ring, ?_⟩
    change (R v.2.1 + v.2.2 • β) - v.2.1 ∈ S
    exact S.sub_mem (S.add_mem (hR_S v.2.1 hv) (S.smul_mem v.2.2 hβ_S)) hv
  have hstep2 := h1 _ hstep1.1 ((X - 1 : ℝ[X]) * pS)
  have hzero_u : (Polynomial.aeval Xop ((X - 1 : ℝ[X]) * pS) (Polynomial.aeval Xop (X - 1 : ℝ[X]) v)).2.1 = 0 := by
    rw [hstep2.2]; exact hpS _ hstep1.2
  have hzero_t : (Polynomial.aeval Xop ((X - 1 : ℝ[X]) * pS) (Polynomial.aeval Xop (X - 1 : ℝ[X]) v)).2.2 = 0 :=
    hstep2.1
  have hfac : ((X - 1 : ℝ[X]) ^ 3 * pS) = (X - 1) * (((X - 1) * pS) * (X - 1)) := by ring
  rw [hfac, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  set w := Polynomial.aeval Xop ((X - 1 : ℝ[X]) * pS) (Polynomial.aeval Xop (X - 1 : ℝ[X]) v)
  simp only [map_sub, map_one, Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply]
  have hw_eq : Xop w = w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change w.1 + 2 * inner ℝ β (R w.2.1) + inner ℝ β β * w.2.2 = w.1
      rw [hzero_u, hzero_t, map_zero, inner_zero_right]; ring
    · change R w.2.1 + w.2.2 • β = w.2.1
      rw [hzero_u, hzero_t, map_zero, zero_smul, add_zero]
  rw [hw_eq, sub_self]

set_option maxHeartbeats 1200000 in
/-- **Master Even-Dilation Universal ADE Thinness Theorem** (`ℓ = 2` or `ℓ = 4`):
From a single `decide +kernel` call on `checkAdeCase`, certifies unconditionally that the
original triple `T_orig = (p_core, q_core, n)` is **Lorentzian**, **Zariski dense**, and **thin**! -/
theorem even_dilated_ade_thin
    {N₀ scale ℓ m D_R ordR w_den D_w : ℕ}
    (hℓ_case : ℓ = 2 ∨ ℓ = 4)
    (tree : IntListTree) (simple : List (List ℤ)) (highest weyl : List ℤ)
    (words : List (List ℕ)) (wordH : List ℕ)
    (hRS_ok : checkRootSystem N₀ scale tree simple highest weyl words wordH = true)
    (R0_int : List (List ℤ)) (emb : List (List ℤ))
    (w_int w_coeffs P_seed Q_seed q1 c_seq : List ℤ)
    (p_core q_core p_dual q_dual : List ℕ) (sgn_P : ℤ)
    (hcase : checkAdeCase N₀ scale ℓ m D_R ordR w_den D_w tree R0_int emb
      w_int w_coeffs P_seed Q_seed q1 c_seq p_core q_core sgn_P = true)
    (n : ℕ) (hn_eq : n = ℓ * m + 1) (hodd : Odd n) (hn5 : 5 ≤ n)
    (hp1 : ∀ k ∈ p_core, 3 ≤ k) (hq1 : ∀ k ∈ q_core, 3 ≤ k) (hd1 : ∀ k ∈ p_core, k ∉ q_core)
    (hdp1 : (p_core.map Nat.totient).sum < n) (hdq1 : (q_core.map Nat.totient).sum < n)
    (hp2 : ∀ k ∈ p_dual, 3 ≤ k) (hq2 : ∀ k ∈ q_dual, 3 ≤ k) (hd2 : ∀ k ∈ p_dual, k ∉ q_dual)
    (hdp2 : (p_dual.map Nat.totient).sum < n) (hdq2 : (q_dual.map Nat.totient).sum < n)
    (htp1 : ∀ k ∈ p_core, isTableOrder k = true) (htq1 : ∀ k ∈ q_core, isTableOrder k = true)
    (htp2 : ∀ k ∈ p_dual, isTableOrder k = true) (htq2 : ∀ k ∈ q_dual, isTableOrder k = true)
    (hp_dual_eq : listEq (listProd (p_core.map cycList)) (listCompNeg (listProd (q_dual.map cycList))) = true)
    (hq_dual_eq : listEq (listProd (q_core.map cycList)) (listCompNeg (listProd (p_dual.map cycList))) = true)
    (hk2_dual : n - (q_dual.map Nat.totient).sum = 3)
    (hk1_dual : n - (p_dual.map Nat.totient).sum = 1) :
    let T1 := mkCycTriple p_core q_core n hp1 hq1 hd1 hdp1 hdq1
    T1.Lorentzian ∧
    HGM.Zariski.linearClosure T1.modelComplexBasis T1.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T1.complexQ ∧
    HGM.CompanionCoordinates.Thin T1 (cycProdZ p_core) (cycProdZ q_core)
      (mkCycTriple_p_map p_core q_core n hp1 hq1 hd1 hdp1 hdq1)
      (mkCycTriple_q_map p_core q_core n hp1 hq1 hd1 hdp1 hdq1) := by
  classical
  -- Unpack `checkAdeCase`
  simp only [checkAdeCase, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range] at hcase
  rcases hcase with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_pos, hDR_pos⟩, hord_pos⟩, hwden_pos⟩, hDw_pos⟩, hm_pos⟩,
      hR0_len⟩, hR0_row⟩, hemb_len⟩, hemb_all⟩, hwint_len⟩, hwcoeff_len⟩,
      hPs_len⟩, hQs_len⟩, hq1_len⟩, hcseq_len⟩, horth_chk⟩, hR0_roots⟩, hR0_pow⟩,
      hcyc_step⟩, ⟨hcyc_last, hQs_monic⟩⟩, hQs_fac⟩, hQs_antipal⟩, hvfix_chk⟩,
      hcmom_lt⟩, hcmom_m⟩, hconv_init⟩, hw_span⟩, hw_K⟩, hw_norm⟩, ⟨⟨hsgn_pm, hPdil_eq⟩, hQdil_eq⟩⟩
  have hℓ_pos : 0 < ℓ := by rcases hℓ_case with rfl | rfl <;> omega
  have hDR_ne : (D_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs2_pos : (0 : ℝ) < ((scale * scale : ℕ) : ℝ) := by positivity
  have hs2_ne : ((scale * scale : ℕ) : ℝ) ≠ 0 := hs2_pos.ne'
  have hwden_ne : (w_den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDw_ne : (D_w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Build `RS₀` and `RS = RS₀^ℓ`
  let RS₀ : RootSystemData N₀ := mkRootSystemData N₀ scale tree simple highest weyl words wordH hRS_ok
  let RS : RootSystemData (ℓ * N₀) := powRootSystem RS₀ ℓ
  -- Helper: `List.sum` over `List.range K` equals `∑ i : Fin K`
  have hrange_sum : ∀ (K : ℕ) (f : ℕ → ℤ),
      ((List.range K).map f).sum = ∑ i : Fin K, f i.val := fun K f => by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]; rfl
  -- Orthogonality of `R0_int / D_R`
  have horthR : ∀ i j : Fin N₀,
      (∑ k : Fin N₀, ((R0_int.getD k.val []).getD i.val 0 : ℝ) *
        ((R0_int.getD k.val []).getD j.val 0 : ℝ)) =
      if i = j then ((D_R : ℝ) * (D_R : ℝ)) else 0 := by
    intro i j
    have hZ := horth_chk i.val i.isLt j.val j.isLt
    rw [hrange_sum] at hZ
    have hR : ((∑ k : Fin N₀, (R0_int.getD k.val []).getD i.val 0 *
        (R0_int.getD k.val []).getD j.val 0 : ℤ) : ℝ) =
      ((if i.val = j.val then (D_R : ℤ) * (D_R : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
    push_cast at hR
    by_cases hij : i = j
    · subst hij; simpa using hR
    · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij
      simpa [hij, hv] using hR
  let R₀ : EuclideanSpace ℝ (Fin N₀) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N₀) :=
    matEquivOfInt D_R hDR_pos R0_int horthR
  have hR₀_isom : ∀ u v, inner ℝ (R₀ u) (R₀ v) = inner ℝ u v :=
    matEquivOfInt_isom D_R hDR_pos R0_int horthR
  -- Action of `R₀` on `vecOfIntList`
  have hR₀_vec : ∀ (u : List ℤ), u.length = N₀ →
      ∀ (w : List ℤ), w.length = N₀ → matVecInt R0_int u = w.map ((D_R : ℤ) * ·) →
      R₀ (vecOfIntList N₀ scale u) = vecOfIntList N₀ scale w := by
    intro u hu w hw heq
    ext i
    simp only [R₀, matEquivOfInt, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk,
      vecOfIntList]
    have hrow_len : (R0_int.getD i.val []).length = N₀ := by
      have hi : i.val < R0_int.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hR0_row _ (List.getElem_mem hi)
    have hget : (matVecInt R0_int u).getD i.val 0 = (D_R : ℤ) * w.getD i.val 0 := by
      rw [heq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i.val < w.length), Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < w.length),
        Option.getD_some]
    have hmv : (matVecInt R0_int u).getD i.val 0 = listDot (R0_int.getD i.val []) u := by
      have hi : i.val < R0_int.length := by omega
      simp only [matVecInt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [hmv, listDot_eq_fin_sum _ _ hrow_len hu] at hget
    have hsumR : (∑ j : Fin N₀, ((R0_int.getD i.val []).getD j.val 0 : ℝ) *
        (((u.getD j.val 0 : ℤ) : ℝ) / (scale : ℝ))) =
        ((D_R : ℝ) * ((w.getD i.val 0 : ℤ) : ℝ)) / (scale : ℝ) := by
      have hcast : (∑ j : Fin N₀, ((R0_int.getD i.val []).getD j.val 0 : ℝ) *
          ((u.getD j.val 0 : ℤ) : ℝ)) = (D_R : ℝ) * ((w.getD i.val 0 : ℤ) : ℝ) := by
        exact_mod_cast hget
      rw [← hcast, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsumR]; field_simp [hDR_ne, hs_ne]
  -- `R₀` preserves `RS₀.roots`
  have hR₀_roots : ∀ α ∈ RS₀.roots, R₀ α ∈ RS₀.roots := by
    intro α hα
    rw [mkRootSystemData_roots] at hα ⊢
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
    have hroots_ok : r.length = N₀ := by
      simp only [checkRootSystem, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hRS_ok
      exact (hRS_ok.1.1.1.1.1.1.2 r hr).1.1
    obtain ⟨hdiv, hmem⟩ := hR0_roots r hr
    let w := (matVecInt R0_int r).map (· / (D_R : ℤ))
    have hw_len : w.length = N₀ := by simp [w, matVecInt, hR0_len]
    have heq : matVecInt R0_int r = w.map ((D_R : ℤ) * ·) := by
      simp only [w, List.map_map]
      exact (list_map_mul_ediv_cancel (D_R : ℤ) (matVecInt R0_int r) hdiv).symm
    rw [hR₀_vec r hroots_ok w hw_len heq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, IntListTree.mem_toList_of_mem hmem, rfl⟩)
  -- `R₀ ^ ordR = 1` from `checkMatPowId`
  have hR₀_pow : R₀ ^ ordR = 1 := by
    have hloop : ∀ (k : ℕ) (cur : List (List ℤ)),
        cur.length = N₀ → (∀ row ∈ cur, row.length = N₀) →
        checkMatPowIdLoop N₀ (D_R : ℤ) R0_int k cur = true →
        ∀ (j : Fin N₀),
          (R₀ ^ k) (WithLp.toLp 2 fun i : Fin N₀ => ((cur.getD i.val []).getD j.val 0 : ℝ) / (D_R : ℝ)) =
            EuclideanSpace.single j (1 : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro cur _ _ hcur j
        simp only [checkMatPowIdLoop, beq_iff_eq] at hcur
        rw [pow_zero, LinearEquiv.coe_one, id_eq]
        ext i
        have hi : i.val < N₀ := i.isLt
        have hj : j.val < N₀ := j.isLt
        have hget : (cur.getD i.val []).getD j.val 0 = if i.val = j.val then (D_R : ℤ) else 0 := by
          rw [hcur]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
            List.getElem?_range hj, Option.map_some, Option.getD_some]
        simp only [EuclideanSpace.single_apply, hget]
        by_cases hij : i = j
        · subst hij; simp [hDR_ne]
        · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij
          simp [hij, hv]
      | succ k ih =>
        intro cur hcl hcr hcur j
        simp only [checkMatPowIdLoop, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcur
        obtain ⟨hdiv, hnext⟩ := hcur
        let prod := matMulInt N₀ R0_int cur
        let nxt := prod.map fun row => row.map (· / (D_R : ℤ))
        have hnxt_len : nxt.length = N₀ := by simp [nxt, prod, matMulInt, hR0_len]
        have hnxt_row : ∀ row ∈ nxt, row.length = N₀ := by
          intro row hrow
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
          simp
        have hstep : R₀ (WithLp.toLp 2 fun i : Fin N₀ => ((cur.getD i.val []).getD j.val 0 : ℝ) / (D_R : ℝ)) =
            WithLp.toLp 2 fun i : Fin N₀ => ((nxt.getD i.val []).getD j.val 0 : ℝ) / (D_R : ℝ) := by
          ext i
          simp only [R₀, matEquivOfInt, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk]
          have hi : i.val < R0_int.length := by omega
          have hp_get : (prod.getD i.val []).getD j.val 0 =
              ∑ t : Fin N₀, (R0_int.getD i.val []).getD t.val 0 * (cur.getD t.val []).getD j.val 0 := by
            simp only [prod, matMulInt, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hi, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
            exact hrange_sum N₀ _
          have hpl : prod.length = N₀ := by simp [prod, matMulInt, hR0_len]
          have hi_p : i.val < prod.length := by omega
          have hrl : prod[i.val].length = N₀ := by simp [prod, matMulInt]
          have hj_r : j.val < prod[i.val].length := by omega
          have hp_row_eq : prod.getD i.val [] = prod[i.val] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p, Option.getD_some]
          have hp_mem : (prod.getD i.val []).getD j.val 0 ∈ prod.getD i.val [] := by
            rw [hp_row_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_r, Option.getD_some]
            exact List.getElem_mem hj_r
          have hprow_mem : prod.getD i.val [] ∈ prod := by
            rw [hp_row_eq]; exact List.getElem_mem hi_p
          have hmod0 : ((prod.getD i.val []).getD j.val 0) % (D_R : ℤ) = 0 :=
            hdiv _ hprow_mem _ hp_mem
          have hnxt_get : (nxt.getD i.val []).getD j.val 0 =
              ((prod.getD i.val []).getD j.val 0) / (D_R : ℤ) := by
            simp only [nxt, hp_row_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hi_p, List.getElem?_eq_getElem hj_r,
              Option.map_some, Option.getD_some]
          have hmul_div : ((nxt.getD i.val []).getD j.val 0 : ℝ) * (D_R : ℝ) =
              ((prod.getD i.val []).getD j.val 0 : ℝ) := by
            rw [hnxt_get]; exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod0)
          have hsum_eq : (∑ t : Fin N₀, ((R0_int.getD i.val []).getD t.val 0 : ℝ) *
              (((cur.getD t.val []).getD j.val 0 : ℝ) / (D_R : ℝ))) =
              ((prod.getD i.val []).getD j.val 0 : ℝ) / (D_R : ℝ) := by
            rw [hp_get, Int.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => ?_; push_cast; ring
          rw [hsum_eq, ← hmul_div]; field_simp [hDR_ne]
        rw [pow_succ, LinearEquiv.mul_apply, hstep]
        exact ih nxt hnxt_len hnxt_row hnext j
    let eyeD := (List.range N₀).map fun i => (List.range N₀).map fun j => if i == j then (D_R : ℤ) else 0
    have heye_len : eyeD.length = N₀ := by simp [eyeD]
    have heye_row : ∀ r ∈ eyeD, r.length = N₀ := by
      intro r hr; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; simp
    have hbasis : ∀ j : Fin N₀, (R₀ ^ ordR) (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.single j (1 : ℝ) := fun j => by
      have hvec : (WithLp.toLp 2 fun i : Fin N₀ => ((eyeD.getD i.val []).getD j.val 0 : ℝ) / (D_R : ℝ)) =
          EuclideanSpace.single j (1 : ℝ) := by
        ext i
        have hget : (eyeD.getD i.val []).getD j.val 0 = if i.val = j.val then (D_R : ℤ) else 0 := by
          simp only [eyeD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range i.isLt, List.getElem?_range j.isLt,
            Option.map_some, Option.getD_some, beq_iff_eq]
        simp only [EuclideanSpace.single_apply, hget]
        by_cases hij : i = j
        · subst hij; simp [hDR_ne]
        · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simp [hij, hv]
      conv_lhs => rw [← hvec]
      exact hloop ordR eyeD heye_len heye_row hR0_pow j
    apply LinearEquiv.ext; intro v
    have hv : v = ∑ j : Fin N₀, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    conv_rhs => rw [hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hbasis j]
  -- Define `R = blockShiftEquiv hℓ_pos R₀`, `H_euc = ⟨R, -I⟩`, and `a = injBlock 0 (emb 0)`
  let R : EuclideanSpace ℝ (Fin (ℓ * N₀)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀)) :=
    blockShiftEquiv hℓ_pos R₀
  have hR_isom : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v := blockShiftEquiv_isom hℓ_pos R₀ hR₀_isom
  have hR_roots : ∀ α ∈ RS.roots, R α ∈ RS.roots := by
    intro α hα
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    dsimp only [R]; rw [blockShiftEquiv_injBlock]
    split_ifs with h
    · exact Finset.mem_biUnion.mpr ⟨⟨0, hℓ_pos⟩, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (hR₀_roots r hr)⟩
    · exact Finset.mem_biUnion.mpr ⟨⟨j.val + 1, by omega⟩, Finset.mem_univ _,
        Finset.mem_image_of_mem _ hr⟩
  have hR_pow : R ^ (ℓ * ordR) = 1 := by
    rw [pow_mul]
    have hpow_ell : ∀ k : ℕ, ∀ v, ((R ^ ℓ) ^ k) v = ∑ j : Fin ℓ, injBlock j ((R₀ ^ k) (projBlock j v)) := by
      intro k; induction k with
      | zero => intro v; simp [sum_injBlock_projBlock]
      | succ k ih =>
        intro v
        dsimp only [R] at ih ⊢; rw [pow_succ', LinearEquiv.mul_apply, ih, blockShiftEquiv_pow_ell]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.sum_eq_single j]
        · rw [projBlock_injBlock, if_pos rfl, pow_succ', LinearEquiv.mul_apply]
        · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
        · intro h; exact absurd (Finset.mem_univ j) h
    apply LinearEquiv.ext; intro v
    rw [hpow_ell ordR v, hR₀_pow]; simp [sum_injBlock_projBlock]
  let H_euc : Subgroup (EuclideanSpace ℝ (Fin (ℓ * N₀)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀))) :=
    Subgroup.closure ({R, LinearEquiv.neg ℝ} : Set _)
  have hH_fin : (H_euc : Set (EuclideanSpace ℝ (Fin (ℓ * N₀)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * N₀)))).Finite :=
    closure_finite_of_pow_eq_one R (Nat.mul_pos hℓ_pos hord_pos) hR_pow
  have hH_isom : ∀ g ∈ H_euc, ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v := by
    intro g hg u v
    induction hg using Subgroup.closure_induction generalizing u v with
    | mem _ hmem => rcases hmem with rfl | rfl; exact hR_isom u v; simp
    | one => rfl
    | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
    | inv a _ ha =>
      have h1 := ha (a⁻¹ u) (a⁻¹ v)
      have hinv : ∀ x, a (a⁻¹ x) = x := fun x => by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      rw [hinv, hinv] at h1; exact h1.symm
  have hH_roots : ∀ g ∈ H_euc, ∀ α ∈ RS.roots, g α ∈ RS.roots := by
    intro g hg α hα
    induction hg using Subgroup.closure_induction generalizing α with
    | mem _ hmem => rcases hmem with rfl | rfl; exact hR_roots α hα; exact RS.roots_neg α hα
    | one => exact hα
    | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply]; exact ha _ (hb α hα)
    | inv a _ ih =>
      have hsub : RS.roots.image a ⊆ RS.roots := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact ih y hy
      have heq : RS.roots.image a = RS.roots :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ a.injective])
      obtain ⟨γ, hγ, hγ_eq⟩ := Finset.mem_image.mp (heq.symm ▸ hα)
      have : a⁻¹ α = γ := by rw [← hγ_eq]; exact a.symm_apply_apply γ
      rw [this]; exact hγ
  -- Embedded basis vectors `embVec k`, subspace `E₀ = span(embVec)`, cyclic action & `v_fix`
  let embVec : Fin m → EuclideanSpace ℝ (Fin N₀) :=
    fun k => vecOfIntList N₀ scale (emb.getD k.val [])
  have hemb_len_k : ∀ k : Fin m, (emb.getD k.val []).length = N₀ := fun k => by
    have hk : k.val < emb.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact (hemb_all _ (List.getElem_mem hk)).1
  have hemb_mem_k : ∀ k : Fin m, embVec k ∈ RS₀.roots := fun k => by
    rw [mkRootSystemData_roots]
    have hk : k.val < emb.length := by omega
    have hm := (hemb_all _ (List.getElem_mem hk)).2
    have hget : emb.getD k.val [] = emb[k.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨emb.getD k.val [],
      IntListTree.mem_toList_of_mem (hget ▸ hm), rfl⟩)
  have hR₀_emb_step : ∀ k : Fin m, (hk : k.val + 1 < m) →
      R₀ (embVec k) = embVec ⟨k.val + 1, hk⟩ := fun k hk =>
    hR₀_vec _ (hemb_len_k k) _ (hemb_len_k ⟨k.val + 1, hk⟩) (hcyc_step k.val (by omega))
  have hR₀_emb_last : R₀ (embVec ⟨m - 1, by omega⟩) =
      -∑ k : Fin m, ((Q_seed.getD k.val 0 : ℤ) : ℝ) • embVec k := by
    let rhs_list := (List.range N₀).map fun j =>
      -(((List.range m).map fun k => Q_seed.getD k 0 * (emb.getD k []).getD j 0).sum)
    have hrhs_len : rhs_list.length = N₀ := by simp [rhs_list]
    rw [hR₀_vec _ (hemb_len_k ⟨m - 1, by omega⟩) rhs_list hrhs_len hcyc_last]
    ext j
    have hget : rhs_list.getD j.val 0 =
        -∑ k : Fin m, Q_seed.getD k.val 0 * (emb.getD k.val []).getD j.val 0 := by
      simp only [rhs_list, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      congr 1; exact hrange_sum m _
    simp only [embVec, vecOfIntList, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, hget, Int.cast_neg, Int.cast_sum, Int.cast_mul, neg_div, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hR₀_pow_emb : ∀ k : Fin m, (R₀ ^ k.val) (embVec ⟨0, hm_pos⟩) = embVec k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih (by omega), hR₀_emb_step ⟨k, by omega⟩ hk]
  have hQseed_ann_a0 :
      Polynomial.aeval R₀.toLinearMap ((polyOfList Q_seed).map (Int.castRingHom ℝ))
        (embVec ⟨0, hm_pos⟩) = 0 := by
    have haeval : ∀ (P : List ℤ) (v : EuclideanSpace ℝ (Fin N₀)),
        Polynomial.aeval R₀.toLinearMap ((polyOfList P).map (Int.castRingHom ℝ)) v =
          ∑ k : Fin P.length, ((P.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) v := by
      intro P v
      have hP_eq : polyOfList P = ∑ k : Fin P.length, Polynomial.monomial k.val (P.getD k.val 0) := by
        ext j
        rw [polyOfList_coeff, Polynomial.finset_sum_coeff]
        by_cases hj : j < P.length
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp only [Polynomial.coeff_monomial, ↓reduceIte, listCoeff_eq_getD]
          · intro b _ hbj; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hbj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero (fun b _ => by
            simp [Polynomial.coeff_monomial]; omega)]
          have hnone : P[j]? = none := List.getElem?_eq_none (by omega)
          rw [listCoeff_eq_getD, List.getD_eq_getElem?_getD, hnone]; rfl
      rw [hP_eq, Polynomial.map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      simp [LinearMap.smul_apply, linearEquiv_toLinearMap_pow_apply]
    rw [haeval]
    have hsum_split :
        (∑ k : Fin Q_seed.length, ((Q_seed.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) (embVec ⟨0, hm_pos⟩)) =
        (∑ k : Fin m, ((Q_seed.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) (embVec ⟨0, hm_pos⟩)) +
        ((Q_seed.getD m 0 : ℤ) : ℝ) • (R₀ ^ m) (embVec ⟨0, hm_pos⟩) := by
      have h1 : (∑ k : Fin Q_seed.length, ((Q_seed.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) (embVec ⟨0, hm_pos⟩)) =
          ∑ k : Fin (m + 1), ((Q_seed.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) (embVec ⟨0, hm_pos⟩) :=
        Fintype.sum_equiv (finCongr hQs_len) _ _ fun _ => rfl
      rw [h1, Fin.sum_univ_castSucc]; rfl
    rw [hsum_split, hQs_monic, Int.cast_one, one_smul]
    have hm_pow : (R₀ ^ m) (embVec ⟨0, hm_pos⟩) = R₀ (embVec ⟨m - 1, by omega⟩) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h1 : R₀ ^ m = R₀ * R₀ ^ (m - 1) := by conv_lhs => rw [hm1, pow_succ']
      rw [h1, LinearEquiv.mul_apply, hR₀_pow_emb ⟨m - 1, by omega⟩]
    rw [hm_pow, hR₀_emb_last]
    have hsum_emb : (∑ k : Fin m, ((Q_seed.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) (embVec ⟨0, hm_pos⟩)) =
        ∑ k : Fin m, ((Q_seed.getD k.val 0 : ℤ) : ℝ) • embVec k :=
      Finset.sum_congr rfl fun k _ => by rw [hR₀_pow_emb k]
    rw [hsum_emb, add_neg_cancel]
  -- Subspace `E₀ = span (range embVec)` is `R₀`-invariant with `finrank ℝ E₀ ≤ m`
  let E₀ : Submodule ℝ (EuclideanSpace ℝ (Fin N₀)) := Submodule.span ℝ (Set.range embVec)
  have hE₀_dim : Module.finrank ℝ E₀ ≤ m := by
    calc Module.finrank ℝ E₀ ≤ (Set.range embVec).toFinset.card := finrank_span_le_card (Set.range embVec)
      _ = Fintype.card (Set.range embVec) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin m) := Fintype.card_range_le embVec
      _ = m := Fintype.card_fin m
  have hR₀_E₀ : ∀ u ∈ E₀, R₀ u ∈ E₀ := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact E₀.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact E₀.smul_mem c hx) hu
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.val + 1 < m
    · rw [hR₀_emb_step k hk]; exact Submodule.subset_span ⟨⟨k.val + 1, hk⟩, rfl⟩
    · have hkm : k = ⟨m - 1, by omega⟩ := Fin.ext (show k.val = m - 1 by omega)
      rw [hkm, hR₀_emb_last]
      exact E₀.neg_mem (E₀.sum_mem fun j _ => E₀.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  have hR₀_inv_E₀ : ∀ u ∈ E₀, R₀.symm u ∈ E₀ := by
    intro u hu
    have hpow_symm : R₀.symm = R₀ ^ (ordR - 1) := by
      apply LinearEquiv.ext; intro x
      have h1 : (R₀ * R₀ ^ (ordR - 1)) x = x := by
        rw [← pow_succ', show ordR - 1 + 1 = ordR by omega, hR₀_pow]; rfl
      have h2 := congrArg (⇑R₀.symm) h1
      simpa [LinearEquiv.mul_apply] using h2.symm
    rw [hpow_symm]
    have hpow_E₀ : ∀ k : ℕ, ∀ v ∈ E₀, (R₀ ^ k) v ∈ E₀ := fun k => by
      induction k with
      | zero => intro v hv; exact hv
      | succ k ih => intro v hv; rw [pow_succ', LinearEquiv.mul_apply]; exact hR₀_E₀ _ (ih v hv)
    exact hpow_E₀ (ordR - 1) u hu
  -- Evaluate `q1(R₀)` and prove `v_fix ≠ 0`, `R₀ v_fix = v_fix`, and `∀ u ∈ E₀, q1(R₀) u ∈ ℝ • v_fix`
  let q1R : ℝ[X] := (polyOfList q1).map (Int.castRingHom ℝ)
  let v_fix : EuclideanSpace ℝ (Fin N₀) := Polynomial.aeval R₀.toLinearMap q1R (embVec ⟨0, hm_pos⟩)
  have hq1_eval_sound : ∀ (q_l v_l res : List ℤ), v_l.length = N₀ →
      evalPolyMatVecInt (D_R : ℤ) R0_int q_l v_l = some res →
      res.length = N₀ ∧
      Polynomial.aeval R₀.toLinearMap ((polyOfList q_l).map (Int.castRingHom ℝ))
        (vecOfIntList N₀ scale v_l) = vecOfIntList N₀ scale res := by
    intro q_l v_l res hvlen hev
    have hgo : ∀ (qs cur acc out : List ℤ), cur.length = N₀ → acc.length = N₀ →
        evalPolyMatVecGo (D_R : ℤ) R0_int qs cur acc = some out →
        out.length = N₀ ∧
        vecOfIntList N₀ scale acc +
          Polynomial.aeval R₀.toLinearMap ((polyOfList qs).map (Int.castRingHom ℝ))
            (vecOfIntList N₀ scale cur) = vecOfIntList N₀ scale out := by
      intro qs
      induction qs with
      | nil =>
        intro cur acc out _ haccl hgo
        simp only [evalPolyMatVecGo, Option.some.injEq] at hgo
        subst hgo
        exact ⟨haccl, by simp [polyOfList]⟩
      | cons c cs ih =>
        intro cur acc out hcurl haccl hgo
        simp only [evalPolyMatVecGo] at hgo
        let acc' := List.zipWith (fun a x => a + c * x) acc cur
        have hacc'_len : acc'.length = N₀ := by simp [acc', haccl, hcurl]
        have hacc'_vec : vecOfIntList N₀ scale acc' =
            vecOfIntList N₀ scale acc + (c : ℝ) • vecOfIntList N₀ scale cur := by
          ext i
          have h1 : i.val < acc.length := by omega
          have h2 : i.val < cur.length := by omega
          have h3 : i.val < acc'.length := by omega
          simp only [vecOfIntList, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
            List.getElem?_eq_getElem h3, Option.getD_some, acc', List.getElem_zipWith]
          push_cast; ring
        have hpoly_cons : (polyOfList (c :: cs)).map (Int.castRingHom ℝ) =
            Polynomial.C (c : ℝ) + ((polyOfList cs).map (Int.castRingHom ℝ)) * Polynomial.X := by
          simp [polyOfList, mul_comm]
        split_ifs at hgo with hcs hdiv
        · simp only [Option.some.injEq] at hgo; subst hgo
          have hcs_nil : cs = [] := List.isEmpty_iff.mp hcs
          subst hcs_nil
          refine ⟨hacc'_len, ?_⟩
          rw [hpoly_cons, hacc'_vec]
          simp only [polyOfList, Polynomial.map_zero, zero_mul, add_zero, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
        · let nxt := (matVecInt R0_int cur).map (· / (D_R : ℤ))
          have hnxt_len : nxt.length = N₀ := by simp [nxt, matVecInt, hR0_len]
          have hnxt_eq : matVecInt R0_int cur = nxt.map ((D_R : ℤ) * ·) := by
            simp only [nxt, List.map_map]
            have hdiv' : ∀ x ∈ matVecInt R0_int cur, x % (D_R : ℤ) = 0 := by
              simp only [List.all_eq_true, beq_iff_eq] at hdiv; exact hdiv
            exact (list_map_mul_ediv_cancel (D_R : ℤ) (matVecInt R0_int cur) hdiv').symm
          have hR_cur : R₀ (vecOfIntList N₀ scale cur) = vecOfIntList N₀ scale nxt :=
            hR₀_vec cur hcurl nxt hnxt_len hnxt_eq
          obtain ⟨hout_len, hout_vec⟩ := ih nxt acc' out hnxt_len hacc'_len hgo
          refine ⟨hout_len, ?_⟩
          rw [hpoly_cons, map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
            Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
            LinearMap.smul_apply, Module.End.one_apply]
          change vecOfIntList N₀ scale acc + ((c : ℝ) • vecOfIntList N₀ scale cur +
            Polynomial.aeval R₀.toLinearMap ((polyOfList cs).map (Int.castRingHom ℝ))
              (R₀ (vecOfIntList N₀ scale cur))) = _
          rw [hR_cur, ← add_assoc, ← hacc'_vec]; exact hout_vec
    have h0_len : (v_l.map fun _ : ℤ => (0 : ℤ)).length = N₀ := by simp [hvlen]
    have h0_vec : vecOfIntList N₀ scale (v_l.map fun _ : ℤ => (0 : ℤ)) = 0 := by
      ext i; simp [vecOfIntList, List.getD_eq_getElem?_getD]
    obtain ⟨hlen, hvec⟩ := hgo q_l v_l (v_l.map fun _ => 0) res hvlen h0_len hev
    rw [h0_vec, zero_add] at hvec
    exact ⟨hlen, hvec⟩
  have hvfix_props : v_fix ≠ 0 ∧ (∀ k : Fin m, Polynomial.aeval R₀.toLinearMap q1R (embVec k) = v_fix) := by
    cases hmatch : evalPolyMatVecInt (D_R : ℤ) R0_int q1 (emb.getD 0 []) with
    | none => rw [hmatch] at hvfix_chk; simp at hvfix_chk
    | some vfix_l =>
      rw [hmatch] at hvfix_chk
      simp only [Bool.and_eq_true, List.any_eq_true, bne_iff_ne, List.all_eq_true,
        List.mem_range, beq_iff_eq] at hvfix_chk
      obtain ⟨⟨x0, hx0_mem, hx0_ne⟩, hall_k⟩ := hvfix_chk
      obtain ⟨hvfix_len, hvfix_vec⟩ := hq1_eval_sound q1 _ vfix_l (hemb_len_k ⟨0, hm_pos⟩) hmatch
      have hv_ne : v_fix ≠ 0 := by
        intro h0
        change Polynomial.aeval R₀.toLinearMap q1R (vecOfIntList N₀ scale (emb.getD 0 [])) = 0 at h0
        rw [hvfix_vec] at h0
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hx0_mem
        have hc := congrArg (fun v : EuclideanSpace ℝ (Fin N₀) => v.ofLp ⟨idx, by omega⟩) h0
        simp only [vecOfIntList, PiLp.zero_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq, div_eq_zero_iff,
          Int.cast_eq_zero, hs_ne, or_false] at hc
        exact hx0_ne hc
      refine ⟨hv_ne, fun k => ?_⟩
      have hk_ev := hall_k k.val k.isLt
      obtain ⟨_, hk_vec⟩ := hq1_eval_sound q1 _ vfix_l (hemb_len_k k) hk_ev
      change Polynomial.aeval R₀.toLinearMap q1R (vecOfIntList N₀ scale (emb.getD k.val [])) = v_fix
      rw [hk_vec, ← hvfix_vec]
  have hR₀_vfix : R₀ v_fix = v_fix := by
    have hfacZ : polyOfList Q_seed = (X - 1) * polyOfList q1 := by
      have h1 := polyOfList_eq_of_listEq hQs_fac
      rw [polyOfList_listMul] at h1
      have h2 : polyOfList [-1, 1] = X - 1 := by
        simp [polyOfList]; ring
      rwa [h2] at h1
    have hfacR : (polyOfList Q_seed).map (Int.castRingHom ℝ) = (X - 1) * q1R := by
      rw [hfacZ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    have h0 := hQseed_ann_a0
    rw [hfacR, map_mul, Module.End.mul_apply] at h0
    simp only [map_sub, map_one, Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply] at h0
    exact sub_eq_zero.mp h0
  have hvfix_mem_E₀ : v_fix ∈ E₀ := by
    have haeval_E₀ : ∀ (P : ℝ[X]), ∀ u ∈ E₀, Polynomial.aeval R₀.toLinearMap P u ∈ E₀ := by
      intro P u hu
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply]; exact E₀.add_mem hp hq
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, linearEquiv_toLinearMap_pow_apply]
        have hpow_E₀ : ∀ t : ℕ, ∀ w ∈ E₀, (R₀ ^ t) w ∈ E₀ := fun t => by
          induction t with
          | zero => intro w hw; exact hw
          | succ t ih => intro w hw; rw [pow_succ', LinearEquiv.mul_apply]; exact hR₀_E₀ _ (ih w hw)
        exact E₀.smul_mem c (hpow_E₀ k u hu)
    exact haeval_E₀ q1R _ (Submodule.subset_span ⟨⟨0, hm_pos⟩, rfl⟩)
  have hq1_E₀_span : ∀ u ∈ E₀, ∃ c : ℝ, Polynomial.aeval R₀.toLinearMap q1R u = c • v_fix := by
    intro u hu
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩; exact ⟨1, by rw [one_smul]; exact hvfix_props.2 k⟩
    · rintro x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩
      exact ⟨cx + cy, by rw [map_add, hx, hy, add_smul]⟩
    · rintro r x _ ⟨cx, hx⟩
      exact ⟨r * cx, by rw [map_smul, hx, mul_smul]⟩
  have hq1_inner_vfix : ∀ u : EuclideanSpace ℝ (Fin N₀),
      inner ℝ (Polynomial.aeval R₀.toLinearMap q1R u) v_fix =
        q1R.eval 1 * inner ℝ u v_fix := by
    intro u
    have hpow_vfix : ∀ k : ℕ, inner ℝ ((R₀ ^ k) u) v_fix = inner ℝ u v_fix := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        calc inner ℝ ((R₀ ^ (k + 1)) u) v_fix
            = inner ℝ (R₀ ((R₀ ^ k) u)) (R₀ v_fix) := by rw [pow_succ', LinearEquiv.mul_apply, hR₀_vfix]
          _ = inner ℝ ((R₀ ^ k) u) v_fix := hR₀_isom _ _
          _ = inner ℝ u v_fix := ih
    have hgen : ∀ (P : ℝ[X]),
        inner ℝ (Polynomial.aeval R₀.toLinearMap P u) v_fix = P.eval 1 * inner ℝ u v_fix := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply, inner_add_left, Polynomial.eval_add, add_mul, hp, hq]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, linearEquiv_toLinearMap_pow_apply,
          real_inner_smul_left, hpow_vfix k, Polynomial.eval_monomial, one_pow, mul_one]
    exact hgen q1R
  -- Define `S = {u ∈ E₀^ℓ | ∑ (-1)^j ⟨u_j, v_fix⟩ = 0}` and check invariance + dimension
  let altSign : Fin ℓ → ℝ := fun j => (-1 : ℝ) ^ j.val
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (ℓ * N₀))) :=
    { carrier := {u | (∀ j : Fin ℓ, projBlock j u ∈ E₀) ∧
        (∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j u) v_fix) = 0}
      add_mem' := fun hx hy => ⟨fun j => by rw [map_add]; exact E₀.add_mem (hx.1 j) (hy.1 j), by
        simp only [map_add, inner_add_left, mul_add, Finset.sum_add_distrib, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨fun _ => by simp, by simp⟩
      smul_mem' := fun c _ hx => ⟨fun j => by rw [map_smul]; exact E₀.smul_mem c (hx.1 j), by
        simp only [map_smul, real_inner_smul_left]
        rw [show (∑ j : Fin ℓ, altSign j * (c * inner ℝ (projBlock j _) v_fix)) =
            c * ∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j _) v_fix by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring, hx.2, mul_zero]⟩ }
  have hS_dim : Module.finrank ℝ S + 2 ≤ n := by
    let Efull : Submodule ℝ (EuclideanSpace ℝ (Fin (ℓ * N₀))) :=
      { carrier := {u | ∀ j : Fin ℓ, projBlock j u ∈ E₀}
        add_mem' := fun hx hy j => by rw [map_add]; exact E₀.add_mem (hx j) (hy j)
        zero_mem' := fun _ => by simp
        smul_mem' := fun c _ hx j => by rw [map_smul]; exact E₀.smul_mem c (hx j) }
    let eFull : Efull ≃ₗ[ℝ] (Fin ℓ → E₀) :=
      { toFun := fun u j => ⟨projBlock j u.val, u.property j⟩
        invFun := fun f => ⟨∑ j : Fin ℓ, injBlock j (f j).val, fun j => by
          rw [map_sum, Finset.sum_eq_single j]
          · rw [projBlock_injBlock, if_pos rfl]; exact (f j).property
          · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
          · intro h; exact absurd (Finset.mem_univ j) h⟩
        left_inv := fun u => Subtype.ext (sum_injBlock_projBlock u.val)
        right_inv := fun f => by
          funext j; apply Subtype.ext
          dsimp only; rw [map_sum, Finset.sum_eq_single j]
          · rw [projBlock_injBlock, if_pos rfl]
          · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
          · intro h; exact absurd (Finset.mem_univ j) h
        map_add' := fun _ _ => by funext j; rfl
        map_smul' := fun _ _ => by funext j; rfl }
    have hEfull_dim : Module.finrank ℝ Efull ≤ ℓ * m := by
      rw [eFull.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_left ℓ hE₀_dim
    let φ : Efull →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j u.val) v_fix
        map_add' := fun u v => by
          change (∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j (u.val + v.val)) v_fix) = _
          simp only [map_add, inner_add_left, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          change (∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j (c • u.val)) v_fix) =
            c * ∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j u.val) v_fix
          simp only [map_smul, real_inner_smul_left]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring }
    have hφ_ne : φ ≠ 0 := by
      intro h0
      let u0 : Efull := ⟨injBlock ⟨0, hℓ_pos⟩ v_fix, fun j => by
        rw [projBlock_injBlock]; split_ifs; exact hvfix_mem_E₀; exact E₀.zero_mem⟩
      have hu0 : φ u0 = inner ℝ v_fix v_fix := by
        simp only [φ, u0, LinearMap.coe_mk, AddHom.coe_mk, projBlock_injBlock]
        rw [Finset.sum_eq_single (⟨0, hℓ_pos⟩ : Fin ℓ)]
        · simp [altSign]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpos : 0 < inner ℝ v_fix v_fix := real_inner_self_pos.mpr hvfix_props.1
      have := LinearMap.congr_fun h0 u0
      rw [hu0, LinearMap.zero_apply] at this; linarith
    have hrange_pos : 1 ≤ Module.finrank ℝ (LinearMap.range φ) := by
      have hne : LinearMap.range φ ≠ ⊥ := by
        intro hbot; apply hφ_ne; ext u
        have hmem : φ u ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self φ u
        exact hmem
      exact Nat.pos_of_ne_zero (fun h0 => hne (Submodule.finrank_eq_zero.mp h0))
    have hS_ker : Module.finrank ℝ S = Module.finrank ℝ (LinearMap.ker φ) := by
      let eSK : S ≃ₗ[ℝ] LinearMap.ker φ :=
        { toFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
          invFun := fun u => ⟨u.val.val, ⟨u.val.property, u.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eSK.finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    omega
  -- Check `a`, `β = a + R a`, `R(S) ⊆ S`, `R⁻¹(S) ⊆ S`, and `S`-annihilation
  let a : EuclideanSpace ℝ (Fin (ℓ * N₀)) := injBlock ⟨0, hℓ_pos⟩ (embVec ⟨0, hm_pos⟩)
  have ha_mem : a ∈ RS.roots :=
    Finset.mem_biUnion.mpr ⟨⟨0, hℓ_pos⟩, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (hemb_mem_k ⟨0, hm_pos⟩)⟩
  have hRa_eq : R a = injBlock ⟨1, by rcases hℓ_case with rfl | rfl <;> omega⟩ (embVec ⟨0, hm_pos⟩) := by
    dsimp only [R, a]
    rw [blockShiftEquiv_injBlock, dif_neg (show (0 : ℕ) + 1 ≠ ℓ by rcases hℓ_case with rfl | rfl <;> omega)]
  have hβ_ne : a + R a ≠ 0 := by
    intro h0
    have hproj := congrArg (projBlock ⟨0, hℓ_pos⟩) h0
    rw [map_add, map_zero, hRa_eq, projBlock_injBlock, projBlock_injBlock, if_pos rfl,
      if_neg (by intro h; have hv : 0 = 1 := congrArg Fin.val h; omega), add_zero] at hproj
    have h2 := RS₀.roots_norm _ (hemb_mem_k ⟨0, hm_pos⟩)
    rw [hproj, inner_zero_left] at h2; norm_num at h2
  have hβ_S : a + R a ∈ S := by
    refine ⟨fun j => ?_, ?_⟩
    · rw [map_add, hRa_eq, projBlock_injBlock, projBlock_injBlock]
      split_ifs <;>
        (first
          | exact E₀.add_mem (Submodule.subset_span ⟨⟨0, hm_pos⟩, rfl⟩) (Submodule.subset_span ⟨⟨0, hm_pos⟩, rfl⟩)
          | exact E₀.add_mem (Submodule.subset_span ⟨⟨0, hm_pos⟩, rfl⟩) E₀.zero_mem
          | exact E₀.add_mem E₀.zero_mem (Submodule.subset_span ⟨⟨0, hm_pos⟩, rfl⟩)
          | exact E₀.add_mem E₀.zero_mem E₀.zero_mem)
    · simp only [a, map_add, hRa_eq, inner_add_left, mul_add, Finset.sum_add_distrib, projBlock_injBlock]
      have h0 : (∑ j : Fin ℓ, altSign j * inner ℝ (if j = ⟨0, hℓ_pos⟩ then embVec ⟨0, hm_pos⟩ else 0) v_fix) =
          inner ℝ (embVec ⟨0, hm_pos⟩) v_fix := by
        rw [Finset.sum_eq_single (⟨0, hℓ_pos⟩ : Fin ℓ)]
        · simp [altSign]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : (∑ j : Fin ℓ, altSign j * inner ℝ (if j = ⟨1, by rcases hℓ_case with rfl | rfl <;> omega⟩ then embVec ⟨0, hm_pos⟩ else 0) v_fix) =
          -inner ℝ (embVec ⟨0, hm_pos⟩) v_fix := by
        rw [Finset.sum_eq_single (⟨1, by rcases hℓ_case with rfl | rfl <;> omega⟩ : Fin ℓ)]
        · simp [altSign]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, h1]; ring
  have hproj_R : ∀ u (j : Fin ℓ), projBlock j (R u) =
      if hj : j.val = 0 then R₀ (projBlock ⟨ℓ - 1, by omega⟩ u)
      else projBlock ⟨j.val - 1, by omega⟩ u := fun u j => by
    simp only [R, blockShiftEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.sum_eq_single j]
    · split_ifs <;> simp [projBlock_injBlock]
    · intro b _ hbj; split_ifs <;> simp [projBlock_injBlock, Ne.symm hbj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hproj_Rsymm : ∀ u (j : Fin ℓ), projBlock j (R.symm u) =
      if hj : j.val + 1 = ℓ then R₀.symm (projBlock ⟨0, hℓ_pos⟩ u)
      else projBlock ⟨j.val + 1, by omega⟩ u := fun u j => by
    simp only [R, blockShiftEquiv, LinearEquiv.coe_symm_mk]
    rw [map_sum, Finset.sum_eq_single j]
    · split_ifs <;> simp [projBlock_injBlock]
    · intro b _ hbj; split_ifs <;> simp [projBlock_injBlock, Ne.symm hbj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR_S : ∀ u ∈ S, R u ∈ S := by
    intro u hu
    refine ⟨fun j => ?_, ?_⟩
    · rw [hproj_R]; split_ifs; exact hR₀_E₀ _ (hu.1 _); exact hu.1 _
    · have hsum_neg : (∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j (R u)) v_fix) =
          -(∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j u) v_fix) := by
        have hR₀_ip : ∀ w, inner ℝ (R₀ w) v_fix = inner ℝ w v_fix := fun w => by
          calc inner ℝ (R₀ w) v_fix = inner ℝ (R₀ w) (R₀ v_fix) := by rw [hR₀_vfix]
            _ = inner ℝ w v_fix := hR₀_isom _ _
        rcases hℓ_case with rfl | rfl
        · simp only [Fin.sum_univ_two, hproj_R, altSign, Fin.val_zero, Fin.val_one,
            ↓reduceDIte, Nat.one_ne_zero, hR₀_ip]
          change (-1) ^ 0 * inner ℝ (projBlock 1 u) v_fix + (-1) ^ 1 * inner ℝ (projBlock 0 u) v_fix = _
          ring
        · simp only [Fin.sum_univ_four, hproj_R, altSign, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 from rfl, ↓reduceDIte, Nat.one_ne_zero,
            show (2 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega, hR₀_ip]
          change (-1) ^ 0 * inner ℝ (projBlock 3 u) v_fix + (-1) ^ 1 * inner ℝ (projBlock 0 u) v_fix +
            (-1) ^ 2 * inner ℝ (projBlock 1 u) v_fix + (-1) ^ 3 * inner ℝ (projBlock 2 u) v_fix = _
          ring
      rw [hsum_neg, hu.2, neg_zero]
  have hR_inv_S : ∀ u ∈ S, R.symm u ∈ S := by
    intro u hu
    refine ⟨fun j => ?_, ?_⟩
    · rw [hproj_Rsymm]; split_ifs; exact hR₀_inv_E₀ _ (hu.1 _); exact hu.1 _
    · have hR₀_symm_vfix : R₀.symm v_fix = v_fix := by
        have := congrArg (⇑R₀.symm) hR₀_vfix; simpa using this.symm
      have hR₀_symm_ip : ∀ w, inner ℝ (R₀.symm w) v_fix = inner ℝ w v_fix := fun w => by
        have h := hR₀_isom (R₀.symm w) v_fix
        rw [R₀.apply_symm_apply, hR₀_vfix] at h
        exact h.symm
      have hsum_neg : (∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j (R.symm u)) v_fix) =
          -(∑ j : Fin ℓ, altSign j * inner ℝ (projBlock j u) v_fix) := by
        rcases hℓ_case with rfl | rfl
        · simp only [Fin.sum_univ_two, hproj_Rsymm, altSign, Fin.val_zero, Fin.val_one,
            show (0 : ℕ) + 1 ≠ 2 by omega, show (1 : ℕ) + 1 = 2 by omega, ↓reduceDIte, hR₀_symm_ip]
          change (-1) ^ 0 * inner ℝ (projBlock 1 u) v_fix + (-1) ^ 1 * inner ℝ (projBlock 0 u) v_fix = _
          ring
        · simp only [Fin.sum_univ_four, hproj_Rsymm, altSign, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 4).val = 3 from rfl, show (0 : ℕ) + 1 ≠ 4 by omega,
            show (1 : ℕ) + 1 ≠ 4 by omega, show (2 : ℕ) + 1 ≠ 4 by omega,
            show (3 : ℕ) + 1 = 4 by omega, ↓reduceDIte, hR₀_symm_ip]
          change (-1) ^ 0 * inner ℝ (projBlock 1 u) v_fix + (-1) ^ 1 * inner ℝ (projBlock 2 u) v_fix +
            (-1) ^ 2 * inner ℝ (projBlock 3 u) v_fix + (-1) ^ 3 * inner ℝ (projBlock 0 u) v_fix = _
          ring
      rw [hsum_neg, hu.2, neg_zero]
  -- Construct `T_dual` and prove `hann`, `hmom`, and star witness `y = diagVec w`
  let T2 := mkCycTriple p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2
  have hT2_adm : T2.Admissible := mkCycTriple_admissible p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2
  have hT2_uc : T2.UnitCircle := mkCycTriple_unitCircle p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2
  -- Exact polynomial expressions for `T2.delta` and `-(T2.f.comp (-X))` in terms of `f_orig, g_orig`
  have hf_orig_eq : (polyOfList (listProd (([1, 1, 1] ++ p_core).map cycList))).map (Int.castRingHom ℝ) =
      -T2.delta := by
    have hq_comp : (cycProdZ q_dual).comp (-X) = cycProdZ p_core := by
      rw [cycProdZ_eq_polyOfList p_core htp1, cycProdZ_eq_polyOfList q_dual htq2,
        ← polyOfList_listCompNeg]
      exact (polyOfList_eq_of_listEq hp_dual_eq).symm
    have hdel : T2.delta = -((X - 1 : ℝ[X]) ^ 3 * (cycProdZ p_core).map (Int.castRingHom ℝ)) := by
      have hk2 : T2.kappa2 = 3 := by
        change n - T2.q.poly.natDegree = 3
        rw [← mkCycTriple_q_map p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2]
        rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective)]
        have hdeg : (cycProdZ q_dual).natDegree = (q_dual.map Nat.totient).sum := by
          clear * -
          induction q_dual with
          | nil => simp [cycProdZ]
          | cons k ks ih =>
            have hm1 : (Polynomial.cyclotomic k ℤ).Monic := Polynomial.cyclotomic.monic k ℤ
            have hm2 : (cycProdZ ks).Monic := cycProdZ_monic ks
            simp only [cycProdZ, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
            rw [Polynomial.natDegree_mul' (by unfold cycProdZ at hm2; rw [hm1.leadingCoeff, hm2.leadingCoeff, mul_one]; exact one_ne_zero),
              Polynomial.natDegree_cyclotomic, ih]
        rw [hdeg]; exact hk2_dual
      have hq_map_comp : ((cycProdZ q_dual).map (Int.castRingHom ℝ)).comp (-X) =
          (cycProdZ p_core).map (Int.castRingHom ℝ) := by
        rw [← Polynomial.map_X (Int.castRingHom ℝ), ← Polynomial.map_neg, ← Polynomial.map_comp, hq_comp]
      change ((X + 1) ^ T2.kappa2 * T2.q.poly).comp (-X) = _
      rw [hk2, ← mkCycTriple_q_map p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, hq_map_comp]
      ring
    rw [hdel, neg_neg]
    have hprod : polyOfList (listProd (([1, 1, 1] ++ p_core).map cycList)) =
        (X - 1) ^ 3 * cycProdZ p_core := by
      simp only [List.cons_append, List.nil_append, List.map_cons, listProd, polyOfList_listMul,
        ← cycProdZ_eq_polyOfList p_core htp1]
      have h1 : polyOfList (cycList 1) = X - 1 := by simp [cycList, polyOfList]; ring
      rw [h1]; ring
    rw [hprod, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one]
  have hg_orig_eq : (polyOfList (listProd (([2] ++ q_core).map cycList))).map (Int.castRingHom ℝ) =
      -(T2.f.comp (-X)) := by
    have hp_comp : (cycProdZ p_dual).comp (-X) = cycProdZ q_core := by
      rw [cycProdZ_eq_polyOfList q_core htq1, cycProdZ_eq_polyOfList p_dual htp2,
        ← polyOfList_listCompNeg]
      exact (polyOfList_eq_of_listEq hq_dual_eq).symm
    have hf : -(T2.f.comp (-X)) = (X + 1 : ℝ[X]) * (cycProdZ q_core).map (Int.castRingHom ℝ) := by
      have hk1 : T2.kappa1 = 1 := by
        change n - T2.p.poly.natDegree = 1
        rw [← mkCycTriple_p_map p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2]
        rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective)]
        have hdeg : (cycProdZ p_dual).natDegree = (p_dual.map Nat.totient).sum := by
          clear * -
          induction p_dual with
          | nil => simp [cycProdZ]
          | cons k ks ih =>
            have hm1 : (Polynomial.cyclotomic k ℤ).Monic := Polynomial.cyclotomic.monic k ℤ
            have hm2 : (cycProdZ ks).Monic := cycProdZ_monic ks
            simp only [cycProdZ, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
            rw [Polynomial.natDegree_mul' (by unfold cycProdZ at hm2; rw [hm1.leadingCoeff, hm2.leadingCoeff, mul_one]; exact one_ne_zero),
              Polynomial.natDegree_cyclotomic, ih]
        rw [hdeg]; exact hk1_dual
      have hp_map_comp : ((cycProdZ p_dual).map (Int.castRingHom ℝ)).comp (-X) =
          (cycProdZ q_core).map (Int.castRingHom ℝ) := by
        rw [← Polynomial.map_X (Int.castRingHom ℝ), ← Polynomial.map_neg, ← Polynomial.map_comp, hp_comp]
      change -(((X - 1) ^ T2.kappa1 * T2.p.poly).comp (-X)) = _
      rw [hk1, pow_one, ← mkCycTriple_p_map p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2,
        Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, hp_map_comp]
      ring
    rw [hf]
    have hprod : polyOfList (listProd (([2] ++ q_core).map cycList)) =
        (X + 1) * cycProdZ q_core := by
      simp only [List.cons_append, List.nil_append, List.map_cons, listProd, polyOfList_listMul,
        ← cycProdZ_eq_polyOfList q_core htq1]
      have h2 : polyOfList (cycList 2) = X + 1 := by simp [cycList, polyOfList]; ring
      rw [h2]
    rw [hprod, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  -- Helper: `polyOfList (listDilate ℓ P) = (polyOfList P).comp (X ^ ℓ)`
  have hpoly_dil : ∀ P : List ℤ, polyOfList (listDilate ℓ P) = (polyOfList P).comp (X ^ ℓ) := by
    have hℓ_24 := hℓ_case
    clear * - hℓ_24
    intro P
    cases hP_empty : P.isEmpty
    · ext k
      rw [polyOfList_coeff, listCoeff_eq_getD]
      have hcomp : ((polyOfList P).comp (X ^ ℓ)).coeff k =
          if k % ℓ = 0 then P.getD (k / ℓ) 0 else 0 := by
        have hP_sum : polyOfList P = ∑ i ∈ Finset.range P.length, Polynomial.monomial i (P.getD i 0) := by
          ext j; rw [polyOfList_coeff, listCoeff_eq_getD, Polynomial.finset_sum_coeff]
          by_cases hj : j < P.length
          · rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [Polynomial.coeff_monomial, hbj]
            · intro h; exact absurd (Finset.mem_range.mpr hj) h
          · rw [Finset.sum_eq_zero (fun b hb => by
              simp [Polynomial.coeff_monomial]; have := Finset.mem_range.mp hb; omega)]
            simp [List.getElem?_eq_none (by omega : P.length ≤ j)]
        rw [hP_sum, Polynomial.sum_comp, Polynomial.finset_sum_coeff]
        split_ifs with hmod
        · by_cases hlt : k / ℓ < P.length
          · rw [Finset.sum_eq_single (k / ℓ)]
            · simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow]
              rw [if_pos (by rcases hℓ_24 with rfl | rfl <;> omega), mul_one]
            · intro b _ hbk
              simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow]
              rw [if_neg (by rcases hℓ_24 with rfl | rfl <;> omega), mul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr hlt) h
          · rw [Finset.sum_eq_zero]
            · simp [List.getElem?_eq_none (by omega : P.length ≤ k / ℓ)]
            · intro b hb
              simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow]
              rw [if_neg (by have := Finset.mem_range.mp hb; rcases hℓ_24 with rfl | rfl <;> omega), mul_zero]
        · refine Finset.sum_eq_zero fun b _ => ?_
          simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          rw [if_neg (by rcases hℓ_24 with rfl | rfl <;> omega), mul_zero]
      rw [hcomp]
      simp only [listDilate, hP_empty, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k < (P.length - 1) * ℓ + 1
      · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
      · have hnone : (List.range ((P.length - 1) * ℓ + 1))[k]? = none := by
          rw [List.getElem?_eq_none_iff, List.length_range]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hnone, Option.map_none,
          Option.getD_none]
        split_ifs with hmod
        · symm
          have hP_pos : 0 < P.length := by
            cases P with
            | nil => simp at hP_empty
            | cons _ _ => simp
          have hge : P.length ≤ k / ℓ := by rcases hℓ_24 with rfl | rfl <;> omega
          simp [List.getElem?_eq_none hge]
        · rfl
    · have hnil : P = [] := List.isEmpty_iff.mp hP_empty
      subst hnil; simp [listDilate, polyOfList]
  -- (A) Annihilation `hann`: `T2.delta` annihilates `XHatR` on `V = ℝ × S × ℝ`!
  have hann : ∀ v : HatR (ℓ * N₀), v.2.1 ∈ S →
      Polynomial.aeval (XHatR R hR_isom (a + R a)).toLinearMap T2.delta v = 0 := by
    let pS : ℝ[X] := if ℓ = 2 then q1R.comp (X ^ 2) else (X ^ 2 + 1) * q1R.comp (X ^ 4)
    have hpS_S : ∀ u ∈ S, Polynomial.aeval R.toLinearMap ((X - 1) * pS) u = 0 := by
      intro u hu
      have hq1_pow : ∀ u ∈ S, Polynomial.aeval R.toLinearMap (q1R.comp (X ^ ℓ)) u =
          ∑ j : Fin ℓ, injBlock j (Polynomial.aeval R₀.toLinearMap q1R (projBlock j u)) := by
        intro u _
        have hcomp_pow : ∀ P : ℝ[X],
            Polynomial.aeval R.toLinearMap (P.comp (X ^ ℓ)) u =
              ∑ j : Fin ℓ, injBlock j (Polynomial.aeval R₀.toLinearMap P (projBlock j u)) := by
          intro P
          induction P using Polynomial.induction_on' with
          | add p q hp hq =>
            simp only [Polynomial.add_comp, map_add, LinearMap.add_apply, hp, hq,
              Finset.sum_add_distrib]
          | monomial k c =>
            simp only [Polynomial.monomial_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_monomial,
              Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
              Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
              ← pow_mul, linearEquiv_toLinearMap_pow_apply]
            rw [pow_mul]
            have hpow_ell : ∀ t : ℕ, ((R ^ ℓ) ^ t) u =
                ∑ j : Fin ℓ, injBlock j ((R₀ ^ t) (projBlock j u)) := fun t => by
              induction t with
              | zero => simp [sum_injBlock_projBlock]
              | succ t ih =>
                dsimp only [R] at ih ⊢; rw [pow_succ', LinearEquiv.mul_apply, ih, blockShiftEquiv_pow_ell]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_sum, Finset.sum_eq_single j]
                · rw [projBlock_injBlock, if_pos rfl, pow_succ', LinearEquiv.mul_apply]
                · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
                · intro h; exact absurd (Finset.mem_univ j) h
            rw [hpow_ell k, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => (map_smul (injBlock j) c _).symm
        exact hcomp_pow q1R
      -- Each block `q1(R₀)(u_j) = c_j • v_fix` with `∑ (-1)^j c_j = 0`!
      have hcoeff : ∀ j : Fin ℓ, ∃ cj : ℝ,
          Polynomial.aeval R₀.toLinearMap q1R (projBlock j u) = cj • v_fix :=
        fun j => hq1_E₀_span _ (hu.1 j)
      choose cvec hcvec using hcoeff
      have halt_c : ∑ j : Fin ℓ, altSign j * cvec j = 0 := by
        have hv2_pos : 0 < inner ℝ v_fix v_fix := real_inner_self_pos.mpr hvfix_props.1
        have hmul : (∑ j : Fin ℓ, altSign j * cvec j) * inner ℝ v_fix v_fix = 0 := by
          rw [Finset.sum_mul]
          have hterm : ∀ j : Fin ℓ, altSign j * cvec j * inner ℝ v_fix v_fix =
              q1R.eval 1 * (altSign j * inner ℝ (projBlock j u) v_fix) := fun j => by
            have := hq1_inner_vfix (projBlock j u)
            rw [hcvec j, real_inner_smul_left] at this
            linear_combination altSign j * this
          simp_rw [hterm, ← Finset.mul_sum, hu.2, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_right hv2_pos.ne'
      rcases hℓ_case with rfl | rfl
      · simp only [pS, ↓reduceIte, map_mul, Module.End.mul_apply, hq1_pow u hu]
        simp only [hcvec, Fin.sum_univ_two, altSign, Fin.val_zero, Fin.val_one] at halt_c ⊢
        have hc01 : cvec 0 = cvec 1 := by linarith
        simp only [map_sub, map_one, Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply]
        change R (injBlock 0 (cvec 0 • v_fix) + injBlock 1 (cvec 1 • v_fix)) -
          (injBlock 0 (cvec 0 • v_fix) + injBlock 1 (cvec 1 • v_fix)) = 0
        dsimp only [R]; rw [map_add, blockShiftEquiv_injBlock, blockShiftEquiv_injBlock,
          dif_neg (by decide), dif_pos (by decide), map_smul R₀, hR₀_vfix, hc01]
        change (injBlock 1 (cvec 1 • v_fix) + injBlock 0 (cvec 1 • v_fix)) -
          (injBlock 0 (cvec 1 • v_fix) + injBlock 1 (cvec 1 • v_fix)) = 0
        abel
      · simp only [pS, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, map_mul,
          Module.End.mul_apply, hq1_pow u hu]
        simp only [hcvec, Fin.sum_univ_four, altSign, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl] at halt_c ⊢
        have hs02 : cvec 0 + cvec 2 = cvec 1 + cvec 3 := by linarith
        set s := cvec 0 + cvec 2
        have hR2 : Polynomial.aeval R.toLinearMap (X ^ 2 + 1 : ℝ[X])
            (injBlock 0 (cvec 0 • v_fix) + injBlock 1 (cvec 1 • v_fix) +
             injBlock 2 (cvec 2 • v_fix) + injBlock 3 (cvec 3 • v_fix)) =
            injBlock 0 (s • v_fix) + injBlock 1 (s • v_fix) +
            injBlock 2 (s • v_fix) + injBlock 3 (s • v_fix) := by
          have hR2_j : ∀ j : Fin 4, ∀ w : EuclideanSpace ℝ (Fin N₀),
              R₀ w = w → (R ^ 2) (injBlock j w) =
                injBlock ⟨(j.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ w := by
            intro j w hw
            fin_cases j <;>
              simp only [R, pow_two, LinearEquiv.mul_apply, blockShiftEquiv_injBlock,
                ↓reduceDIte, show (0 : ℕ) + 1 ≠ 4 by decide, show (1 : ℕ) + 1 ≠ 4 by decide,
                show (2 : ℕ) + 1 ≠ 4 by decide, show (3 : ℕ) + 1 = 4 by decide, hw]
          simp only [map_add, map_pow, map_one, Polynomial.aeval_X, LinearMap.add_apply,
            Module.End.one_apply, linearEquiv_toLinearMap_pow_apply]
          rw [hR2_j 0 _ (by rw [map_smul, hR₀_vfix]),
            hR2_j 1 _ (by rw [map_smul, hR₀_vfix]),
            hR2_j 2 _ (by rw [map_smul, hR₀_vfix]),
            hR2_j 3 _ (by rw [map_smul, hR₀_vfix])]
          change (injBlock 2 (cvec 0 • v_fix) + injBlock 0 (cvec 0 • v_fix)) +
              (injBlock 3 (cvec 1 • v_fix) + injBlock 1 (cvec 1 • v_fix)) +
              (injBlock 0 (cvec 2 • v_fix) + injBlock 2 (cvec 2 • v_fix)) +
              (injBlock 1 (cvec 3 • v_fix) + injBlock 3 (cvec 3 • v_fix)) = _
          have hadd : ∀ (j : Fin 4) (a b : ℝ),
              injBlock j (a • v_fix) + injBlock j (b • v_fix) = injBlock j ((a + b) • v_fix) :=
            fun j a b => by rw [← map_add, ← add_smul]
          have h13 : cvec 1 + cvec 3 = s := hs02.symm
          have h31 : cvec 3 + cvec 1 = s := by linarith
          have h20 : cvec 2 + cvec 0 = s := by linarith
          calc (injBlock 2 (cvec 0 • v_fix) + injBlock 0 (cvec 0 • v_fix)) +
              (injBlock 3 (cvec 1 • v_fix) + injBlock 1 (cvec 1 • v_fix)) +
              (injBlock 0 (cvec 2 • v_fix) + injBlock 2 (cvec 2 • v_fix)) +
              (injBlock 1 (cvec 3 • v_fix) + injBlock 3 (cvec 3 • v_fix))
            _ = (injBlock 0 (cvec 2 • v_fix) + injBlock 0 (cvec 0 • v_fix)) +
                (injBlock 1 (cvec 3 • v_fix) + injBlock 1 (cvec 1 • v_fix)) +
                (injBlock 2 (cvec 0 • v_fix) + injBlock 2 (cvec 2 • v_fix)) +
                (injBlock 3 (cvec 1 • v_fix) + injBlock 3 (cvec 3 • v_fix)) := by abel
            _ = injBlock 0 (s • v_fix) + injBlock 1 (s • v_fix) +
                injBlock 2 (s • v_fix) + injBlock 3 (s • v_fix) := by
              rw [hadd, hadd, hadd, hadd, h20, h31, h13]
        rw [hR2]
        simp only [map_sub, map_one, Polynomial.aeval_X, LinearMap.sub_apply, Module.End.one_apply]
        change R (injBlock 0 (s • v_fix) + injBlock 1 (s • v_fix) +
            injBlock 2 (s • v_fix) + injBlock 3 (s • v_fix)) -
          (injBlock 0 (s • v_fix) + injBlock 1 (s • v_fix) +
            injBlock 2 (s • v_fix) + injBlock 3 (s • v_fix)) = 0
        dsimp only [R]; rw [map_add, map_add, map_add, blockShiftEquiv_injBlock, blockShiftEquiv_injBlock,
          blockShiftEquiv_injBlock, blockShiftEquiv_injBlock,
          dif_neg (by decide), dif_neg (by decide), dif_neg (by decide), dif_pos (by decide),
          map_smul R₀, hR₀_vfix]
        change (injBlock 1 (s • v_fix) + injBlock 2 (s • v_fix) + injBlock 3 (s • v_fix) + injBlock 0 (s • v_fix)) -
          (injBlock 0 (s • v_fix) + injBlock 1 (s • v_fix) + injBlock 2 (s • v_fix) + injBlock 3 (s • v_fix)) = 0
        abel
    -- Relate `T2.delta` to `(X - 1)^3 * pS` via `hQdil_eq` and `hQs_fac`!
    have hdel_eq : T2.delta = -((sgn_P : ℝ) • ((X - 1 : ℝ[X]) ^ 3 * pS)) := by
      have hQs_Z : polyOfList Q_seed = (X - 1) * polyOfList q1 := by
        have h1 := polyOfList_eq_of_listEq hQs_fac
        rw [polyOfList_listMul] at h1
        have h2 : polyOfList [-1, 1] = X - 1 := by simp [polyOfList]; ring
        rwa [h2] at h1
      have hQdil_Z : (polyOfList Q_seed).comp (X ^ ℓ) * (1 - X) ^ 2 =
          C sgn_P * ((1 + X) * polyOfList (listProd (([1, 1, 1] ++ p_core).map cycList))) := by
        have h1 := polyOfList_eq_of_listEq hQdil_eq
        rw [polyOfList_listMul, hpoly_dil,
          show polyOfList [1, -2, 1] = (1 - X : ℤ[X]) ^ 2 by simp [polyOfList]; ring] at h1
        rw [polyOfList_map_mul, polyOfList_listMul, show polyOfList [1, 1] = 1 + X by simp [polyOfList]] at h1
        exact h1
      have hQdil_R := congrArg (Polynomial.map (Int.castRingHom ℝ)) hQdil_Z
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.map_comp,
        Int.coe_castRingHom, hf_orig_eq] at hQdil_R
      have hQs_R : (polyOfList Q_seed).map (Int.castRingHom ℝ) = (X - 1) * q1R := by
        rw [hQs_Z, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
      rw [hQs_R, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp] at hQdil_R
      have hfac_lhs : ((X ^ ℓ - 1 : ℝ[X]) * q1R.comp (X ^ ℓ)) * (1 - X) ^ 2 =
          (1 + X) * ((X - 1) ^ 3 * pS) := by
        rcases hℓ_case with rfl | rfl
        · simp only [pS, ↓reduceIte]; ring
        · simp only [pS, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]; ring
      rw [hfac_lhs] at hQdil_R
      have h1X_ne : (1 + X : ℝ[X]) ≠ 0 := by
        intro h0; have := congrArg (fun p : ℝ[X] => p.eval 0) h0; simp at this
      have hcancel : (X - 1 : ℝ[X]) ^ 3 * pS = C (sgn_P : ℝ) * (-T2.delta) := by
        apply mul_left_cancel₀ h1X_ne
        calc (1 + X) * ((X - 1) ^ 3 * pS) = C (sgn_P : ℝ) * ((1 + X) * -T2.delta) := hQdil_R
          _ = (1 + X) * (C (sgn_P : ℝ) * -T2.delta) := by ring
      have hsgn_sq : (sgn_P : ℝ) * (sgn_P : ℝ) = 1 := by
        rcases hsgn_pm with rfl | rfl <;> norm_num
      have hmul : C (sgn_P : ℝ) * ((X - 1 : ℝ[X]) ^ 3 * pS) =
          C (sgn_P : ℝ) * (C (sgn_P : ℝ) * -T2.delta) := congrArg (C (sgn_P : ℝ) * ·) hcancel
      conv_rhs at hmul => rw [← mul_assoc, ← map_mul, hsgn_sq, map_one, one_mul]
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      linear_combination hmul
    intro v hv
    rw [hdel_eq, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      aeval_XHatR_cube_mul_eq_zero R hR_isom (a + R a) S hβ_S hR_S pS hpS_S v hv, smul_zero, neg_zero]
  -- (B) Moment matching `hmom`: `Q2R e (X^k e) = coeff k (1 + T2.functionSeries)`!
  have hmom : ∀ k : ℕ,
      Q2R (ℓ * N₀) (eHatR (ℓ * N₀)) (((XHatR R hR_isom (a + R a)) ^ k) (eHatR (ℓ * N₀))) =
        PowerSeries.coeff k (1 + T2.functionSeries) := by
    let c_amb : ℕ → ℝ := fun k => inner ℝ a ((R ^ k) a)
    let c_0 : ℕ → ℝ := fun j => inner ℝ (embVec ⟨0, hm_pos⟩) ((R₀ ^ j) (embVec ⟨0, hm_pos⟩))
    have hc_amb_eq : ∀ k : ℕ, c_amb k = if k % ℓ = 0 then c_0 (k / ℓ) else 0 := fun k => by
      simp only [c_amb, c_0, R, a, blockShiftEquiv_pow_injBlock_zero, inner_injBlock]
      by_cases hmod : k % ℓ = 0
      · rw [if_pos (Fin.ext (by dsimp only; omega)), if_pos hmod]
      · rw [if_neg (by intro h; apply hmod; exact (congrArg Fin.val h).symm), if_neg hmod]
    have hc0_init : ∀ k : ℕ, k ≤ m → c_0 k = (c_seq.getD k 0 : ℝ) := by
      intro k hk
      by_cases hlt : k < m
      · have h1 := hcmom_lt k hlt
        simp only [c_0, hR₀_pow_emb ⟨k, hlt⟩, embVec]
        rw [inner_vecOfIntList _ _ (hemb_len_k ⟨0, hm_pos⟩) (hemb_len_k ⟨k, hlt⟩), h1]
        push_cast; field_simp [hs2_ne]
      · have hkm : k = m := by omega
        subst k
        have hR_m : (R₀ ^ m) (embVec ⟨0, hm_pos⟩) = R₀ (embVec ⟨m - 1, by omega⟩) := by
          rw [← hR₀_pow_emb ⟨m - 1, by omega⟩, ← LinearEquiv.mul_apply, ← pow_succ',
            Nat.sub_add_cancel hm_pos]
        simp only [c_0, hR_m, hR₀_emb_last, inner_neg_right, inner_sum]
        have hterm : ∀ j : Fin m,
            inner ℝ (embVec ⟨0, hm_pos⟩) (((Q_seed.getD j.val 0 : ℤ) : ℝ) • embVec j) =
              ((Q_seed.getD j.val 0 * listDot (emb.getD 0 []) (emb.getD j.val []) : ℤ) : ℝ) /
                ((scale * scale : ℕ) : ℝ) := fun j => by
          rw [real_inner_smul_right, inner_vecOfIntList _ _ (hemb_len_k ⟨0, hm_pos⟩) (hemb_len_k j)]
          push_cast; ring
        simp_rw [hterm, ← Finset.sum_div, ← neg_div]
        have hdot_eq : listDot (emb.getD 0 [])
            ((List.range N₀).map fun j =>
              -(((List.range m).map fun t => Q_seed.getD t 0 * (emb.getD t []).getD j 0).sum)) =
            -∑ t : Fin m, Q_seed.getD t.val 0 * listDot (emb.getD 0 []) (emb.getD t.val []) := by
          rw [listDot_eq_fin_sum _ _ (hemb_len_k ⟨0, hm_pos⟩) (by simp)]
          have hstep : ∀ i : Fin N₀, ((List.range N₀).map fun j =>
              -(((List.range m).map fun t => Q_seed.getD t 0 * (emb.getD t []).getD j 0).sum)).getD i.val 0 =
              -∑ t : Fin m, Q_seed.getD t.val 0 * (emb.getD t.val []).getD i.val 0 := fun i => by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range i.isLt, Option.map_some, Option.getD_some, hrange_sum m]
          simp_rw [hstep]
          simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          rw [listDot_eq_fin_sum _ _ (hemb_len_k ⟨0, hm_pos⟩) (hemb_len_k t), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        rw [hdot_eq] at hcmom_m
        have hcast : -(∑ t : Fin m, ((Q_seed.getD t.val 0 * listDot (emb.getD 0 []) (emb.getD t.val []) : ℤ) : ℝ)) =
            (c_seq.getD m 0 : ℝ) * ((scale * scale : ℕ) : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hcmom_m
          push_cast at this ⊢; exact this
        rw [hcast]; field_simp [hs2_ne]
    -- Recurrence `∑_{j=0}^m Q_seed_j * c_0(k - j) = 0` for all `k ≥ m`!
    have hc0_rec : ∀ k : ℕ, m ≤ k →
        ∑ j : Fin (m + 1), ((Q_seed.getD j.val 0 : ℤ) : ℝ) * c_0 (k - j.val) = 0 := by
      intro k hk
      have hrev : (∑ j : Fin (m + 1), ((Q_seed.getD j.val 0 : ℤ) : ℝ) * c_0 (k - j.val)) =
          -(∑ r : Fin (m + 1), ((Q_seed.getD r.val 0 : ℤ) : ℝ) * c_0 (k - m + r.val)) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_
        have hj_ant : Q_seed.getD (m - j.val) 0 = -Q_seed.getD j.val 0 := hQs_antipal j.val j.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev, Nat.succ_sub_succ]
        have hsub : k - m + (m - j.val) = k - j.val := by omega
        rw [hj_ant, hsub]; push_cast; ring
      rw [hrev, neg_eq_zero]
      have hQ_R_pow : Polynomial.aeval R₀.toLinearMap ((polyOfList Q_seed).map (Int.castRingHom ℝ))
          ((R₀ ^ (k - m)) (embVec ⟨0, hm_pos⟩)) = 0 := by
        have hcomm : ∀ P : ℝ[X],
            Polynomial.aeval R₀.toLinearMap P ((R₀ ^ (k - m)) (embVec ⟨0, hm_pos⟩)) =
              (R₀ ^ (k - m)) (Polynomial.aeval R₀.toLinearMap P (embVec ⟨0, hm_pos⟩)) := fun P => by
          induction P using Polynomial.induction_on' with
          | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
          | monomial d c =>
            simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
              LinearMap.smul_apply, Module.End.one_apply, linearEquiv_toLinearMap_pow_apply, map_smul,
              ← LinearEquiv.mul_apply, ← pow_add, add_comm d (k - m)]
        rw [hcomm, hQseed_ann_a0, map_zero]
      have hip0 : inner ℝ (embVec ⟨0, hm_pos⟩)
          (Polynomial.aeval R₀.toLinearMap ((polyOfList Q_seed).map (Int.castRingHom ℝ))
            ((R₀ ^ (k - m)) (embVec ⟨0, hm_pos⟩))) = 0 := by rw [hQ_R_pow, inner_zero_right]
      have hexp : Polynomial.aeval R₀.toLinearMap ((polyOfList Q_seed).map (Int.castRingHom ℝ))
          ((R₀ ^ (k - m)) (embVec ⟨0, hm_pos⟩)) =
          ∑ r : Fin (m + 1), ((Q_seed.getD r.val 0 : ℤ) : ℝ) • (R₀ ^ (k - m + r.val)) (embVec ⟨0, hm_pos⟩) := by
        have hP_eq : polyOfList Q_seed = ∑ r : Fin (m + 1), Polynomial.monomial r.val (Q_seed.getD r.val 0) := by
          ext j; rw [polyOfList_coeff, Polynomial.finset_sum_coeff]
          by_cases hj : j < m + 1
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp only [Polynomial.coeff_monomial, ↓reduceIte, listCoeff_eq_getD]
            · intro b _ hbj; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hbj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero (fun b _ => by simp [Polynomial.coeff_monomial]; omega)]
            have hnone : Q_seed[j]? = none := List.getElem?_eq_none (by omega)
            rw [listCoeff_eq_getD, List.getD_eq_getElem?_getD, hnone]; rfl
        rw [hP_eq, Polynomial.map_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
        simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          Int.coe_castRingHom, linearEquiv_toLinearMap_pow_apply, ← LinearEquiv.mul_apply,
          ← pow_add, add_comm r.val (k - m)]
      rw [hexp, inner_sum] at hip0
      simpa only [real_inner_smul_right, c_0] using hip0
    -- Power series identity `Q_seed(t) * F_seed(t) = -P_seed(t)`
    let F_seed : PowerSeries ℝ := PowerSeries.mk c_0 - 1
    let QsR : ℝ[X] := (polyOfList Q_seed).map (Int.castRingHom ℝ)
    let PsR : ℝ[X] := (polyOfList P_seed).map (Int.castRingHom ℝ)
    have hQ_Fseed : (QsR : PowerSeries ℝ) * F_seed = -(PsR : PowerSeries ℝ) := by
      ext k
      rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe]
      have hQ_c : ∀ j : ℕ, PowerSeries.coeff j (QsR : PowerSeries ℝ) =
          if j ≤ m then ((Q_seed.getD j 0 : ℤ) : ℝ) else 0 := fun j => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD]
        simp only [Int.coe_castRingHom]
        split_ifs with hj
        · rfl
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : Q_seed.length ≤ j)]
      have hP_c : ∀ j : ℕ, PsR.coeff j = if j ≤ m then ((P_seed.getD j 0 : ℤ) : ℝ) else 0 := fun j => by
        rw [Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD]
        simp only [Int.coe_castRingHom]
        split_ifs with hj
        · rfl
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : P_seed.length ≤ j)]
      have hF_c : ∀ j : ℕ, PowerSeries.coeff j F_seed = c_0 j - if j = 0 then 1 else 0 := fun j => by
        simp [F_seed, PowerSeries.coeff_one]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (QsR : PowerSeries ℝ) * PowerSeries.coeff j F_seed) k]
      by_cases hk : k ≤ m
      · rw [hP_c k, if_pos hk]
        have hconv := hconv_init k (by omega)
        rw [hrange_sum (k + 1)] at hconv
        have hcast : (∑ j : Fin (k + 1),
            ((Q_seed.getD j.val 0 : ℤ) : ℝ) *
              ((c_seq.getD (k - j.val) 0 : ℝ) - if k - j.val = 0 then 1 else 0)) =
            -((P_seed.getD k 0 : ℤ) : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hconv
          push_cast at this
          exact this
        rw [← hcast, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hQ_c j.val, if_pos (by omega), hF_c (k - j.val), hc0_init (k - j.val) (by omega)]
      · rw [hP_c k, if_neg hk, neg_zero]
        have hsplit : (∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (QsR : PowerSeries ℝ) * PowerSeries.coeff (k - i) F_seed) =
            ∑ i : Fin (m + 1), ((Q_seed.getD i.val 0 : ℤ) : ℝ) * c_0 (k - i.val) := by
          rw [← Finset.sum_subset (Finset.range_mono (show m + 1 ≤ k + 1 by omega))]
          · rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hQ_c j.val, if_pos (by omega), hF_c (k - j.val), if_neg (by omega), sub_zero]
          · intro i _ hi
            rw [hQ_c i, if_neg (by simp at hi; omega), zero_mul]
        rw [hsplit, hc0_rec k (by omega)]
    -- Dilate `t ↦ t^ℓ`: `Q_seed(t^ℓ) * F_0(t) = -P_seed(t^ℓ)`!
    let F0 : PowerSeries ℝ := PowerSeries.mk c_amb - 1
    let QdilR : ℝ[X] := (polyOfList (listDilate ℓ Q_seed)).map (Int.castRingHom ℝ)
    let PdilR : ℝ[X] := (polyOfList (listDilate ℓ P_seed)).map (Int.castRingHom ℝ)
    have hQdil_F0 : (QdilR : PowerSeries ℝ) * F0 = -(PdilR : PowerSeries ℝ) := by
      ext k
      rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe]
      have hQd_c : ∀ j : ℕ, PowerSeries.coeff j (QdilR : PowerSeries ℝ) =
          if j % ℓ = 0 then PowerSeries.coeff (j / ℓ) (QsR : PowerSeries ℝ) else 0 := fun j => by
        rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_map,
          hpoly_dil]
        have hcomp_c : ∀ (P : ℤ[X]), (P.comp (X ^ ℓ)).coeff j = if j % ℓ = 0 then P.coeff (j / ℓ) else 0 := by
          intro P
          induction P using Polynomial.induction_on' with
          | add p q hp hq => simp [Polynomial.add_comp, hp, hq]; split_ifs <;> simp
          | monomial d c =>
            simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
            split_ifs with h1 h2 h3
            · rw [mul_one]
            · exfalso; apply h3; rcases hℓ_case with rfl | rfl <;> omega
            · exfalso; apply h2; rw [h1]; exact Nat.mul_mod_right ℓ d
            · exfalso; apply h1; rcases hℓ_case with rfl | rfl <;> omega
            · ring
            · ring
        rw [hcomp_c]; split_ifs <;> simp
      have hPd_c : ∀ j : ℕ, PdilR.coeff j =
          if j % ℓ = 0 then PsR.coeff (j / ℓ) else 0 := fun j => by
        rw [Polynomial.coeff_map, Polynomial.coeff_map, hpoly_dil]
        have hcomp_c : ∀ (P : ℤ[X]), (P.comp (X ^ ℓ)).coeff j = if j % ℓ = 0 then P.coeff (j / ℓ) else 0 := by
          intro P
          induction P using Polynomial.induction_on' with
          | add p q hp hq => simp [Polynomial.add_comp, hp, hq]; split_ifs <;> simp
          | monomial d c =>
            simp only [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
            split_ifs with h1 h2 h3
            · rw [mul_one]
            · exfalso; apply h3; rcases hℓ_case with rfl | rfl <;> omega
            · exfalso; apply h2; rw [h1]; exact Nat.mul_mod_right ℓ d
            · exfalso; apply h1; rcases hℓ_case with rfl | rfl <;> omega
            · ring
            · ring
        rw [hcomp_c]; split_ifs <;> simp
      have hF0_c : ∀ j : ℕ, PowerSeries.coeff j F0 =
          if j % ℓ = 0 then PowerSeries.coeff (j / ℓ) F_seed else 0 := fun j => by
        simp only [F0, F_seed, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, hc_amb_eq]
        by_cases hj : j = 0
        · subst hj; simp
        · by_cases hm : j % ℓ = 0
          · have hdiv0 : j / ℓ ≠ 0 := by rcases hℓ_case with rfl | rfl <;> omega
            simp [hj, hm, hdiv0]
          · simp [hj, hm]
      rw [hPd_c k, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (QdilR : PowerSeries ℝ) * PowerSeries.coeff j F0) k]
      by_cases hk : k % ℓ = 0
      · rw [if_pos hk]
        have hsum_div : (∑ i ∈ Finset.range (k + 1),
            PowerSeries.coeff i (QdilR : PowerSeries ℝ) * PowerSeries.coeff (k - i) F0) =
            ∑ q ∈ Finset.range (k / ℓ + 1),
              PowerSeries.coeff q (QsR : PowerSeries ℝ) * PowerSeries.coeff (k / ℓ - q) F_seed := by
          rw [← Finset.sum_filter_of_ne (p := fun i => i % ℓ = 0) (fun i _ hne => by
            by_contra hmod; rw [hQd_c i, if_neg hmod, zero_mul] at hne; exact hne rfl)]
          symm
          refine Finset.sum_nbij' (fun q => ℓ * q) (fun i => i / ℓ) ?_ ?_ ?_ ?_ ?_
          · intro q hq
            rw [Finset.mem_filter, Finset.mem_range]
            rw [Finset.mem_range] at hq
            exact ⟨by dsimp only; rcases hℓ_case with rfl | rfl <;> omega, Nat.mul_mod_right ℓ q⟩
          · intro i hi
            rw [Finset.mem_filter, Finset.mem_range] at hi
            rw [Finset.mem_range]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hi.1))
          · intro q _; exact Nat.mul_div_cancel_left q hℓ_pos
          · intro i hi
            rw [Finset.mem_filter] at hi
            dsimp only; rcases hℓ_case with rfl | rfl <;> omega
          · intro q _
            rw [hQd_c (ℓ * q), if_pos (Nat.mul_mod_right ℓ q), Nat.mul_div_cancel_left q hℓ_pos,
              hF0_c (k - ℓ * q)]
            have hk_eq : k = ℓ * (k / ℓ) := by have := Nat.div_add_mod k ℓ; omega
            have hsub : k - ℓ * q = ℓ * (k / ℓ - q) := by rw [Nat.mul_sub_left_distrib, ← hk_eq]
            rw [hsub, if_pos (Nat.mul_mod_right ℓ _), Nat.mul_div_cancel_left _ hℓ_pos]
        rw [hsum_div]
        have hmul := congrArg (PowerSeries.coeff (k / ℓ)) hQ_Fseed
        rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            PowerSeries.coeff i (QsR : PowerSeries ℝ) * PowerSeries.coeff j F_seed)] at hmul
        exact hmul
      · rw [if_neg hk, neg_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hQd_c i, hF0_c (k - i)]
        by_cases hm1 : i % ℓ = 0
        · have hm2 : (k - i) % ℓ ≠ 0 := by
            have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            intro h2; apply hk
            have : k = ℓ * (i / ℓ + (k - i) / ℓ) := by rcases hℓ_case with rfl | rfl <;> omega
            rw [this]; exact Nat.mul_mod_right ℓ _
          rw [if_neg hm2, mul_zero]
        · rw [if_neg hm1, zero_mul]
    -- Apply Theorem 3.2(a) (`universal_ade_moment_series`) + `functionSeries_eq_of_poly_mul`!
    let Wamb : PowerSeries ℝ :=
      PowerSeries.mk (fun k => Q2R (ℓ * N₀) (eHatR (ℓ * N₀))
        (((XHatR R hR_isom (a + R a)) ^ k) (eHatR (ℓ * N₀)))) - 1
    have hW_rel := universal_ade_moment_series R hR_isom a (RS.roots_norm a ha_mem)
    have hD_W : ((QdilR * (1 - X) ^ 2 : ℝ[X]) : PowerSeries ℝ) * Wamb =
        (-((1 + X) ^ 2 * PdilR : ℝ[X]) : PowerSeries ℝ) := by
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
        Polynomial.coe_one, Polynomial.coe_X]
      calc (QdilR : PowerSeries ℝ) * (1 - PowerSeries.X) ^ 2 * Wamb
          = (QdilR : PowerSeries ℝ) * ((1 - PowerSeries.X) ^ 2 * Wamb) := by ring
        _ = (QdilR : PowerSeries ℝ) * ((1 + PowerSeries.X) ^ 2 * F0) := by rw [hW_rel]
        _ = (1 + PowerSeries.X) ^ 2 * ((QdilR : PowerSeries ℝ) * F0) := by ring
        _ = (1 + PowerSeries.X) ^ 2 * -(PdilR : PowerSeries ℝ) := by rw [hQdil_F0]
        _ = -((1 + PowerSeries.X) ^ 2 * (PdilR : PowerSeries ℝ)) := by ring
    have hQdil_R_eq : QdilR * (1 - X) ^ 2 = C (sgn_P : ℝ) * ((1 + X) * -T2.delta) := by
      have hQ_Z := polyOfList_eq_of_listEq hQdil_eq
      rw [polyOfList_listMul, polyOfList_map_mul, polyOfList_listMul,
        show polyOfList [1, -2, 1] = (1 - X : ℤ[X]) ^ 2 by simp [polyOfList]; ring,
        show polyOfList [1, 1] = 1 + X by simp [polyOfList]] at hQ_Z
      have hQ_R := congrArg (Polynomial.map (Int.castRingHom ℝ)) hQ_Z
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
        hf_orig_eq] at hQ_R
      exact hQ_R
    have hpoly_W : (QdilR * (1 - X) ^ 2) * (-(T2.f.comp (-X))) =
        (-((1 + X) ^ 2 * PdilR)) * T2.delta := by
      have hP_Z := polyOfList_eq_of_listEq hPdil_eq
      rw [polyOfList_listMul, polyOfList_map_mul, show polyOfList [1, 1] = 1 + X by simp [polyOfList]] at hP_Z
      have hP_R := congrArg (Polynomial.map (Int.castRingHom ℝ)) hP_Z
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.map_C, Int.coe_castRingHom, hg_orig_eq] at hP_R
      have h2 : PdilR * (1 + X) = C (sgn_P : ℝ) * (-(T2.f.comp (-X))) := hP_R
      calc (QdilR * (1 - X) ^ 2) * (-(T2.f.comp (-X)))
          = (C (sgn_P : ℝ) * ((1 + X) * -T2.delta)) * (-(T2.f.comp (-X))) := by rw [hQdil_R_eq]
        _ = -((1 + X) * (C (sgn_P : ℝ) * (-(T2.f.comp (-X))))) * T2.delta := by ring
        _ = -((1 + X) * (PdilR * (1 + X))) * T2.delta := by rw [← h2]
        _ = (-((1 + X) ^ 2 * PdilR)) * T2.delta := by ring
    have hD0_unit : (QdilR * (1 - X) ^ 2).coeff 0 = -(sgn_P : ℝ) := by
      have hc0 := congrArg (fun p : ℝ[X] => p.coeff 0) hQdil_R_eq
      dsimp only at hc0
      rw [hc0, Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
        Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, add_zero, one_mul,
        Polynomial.coeff_neg, T2.delta_coeff_zero]; ring
    have hD0_scaled : (C (-(sgn_P : ℝ)) * (QdilR * (1 - X) ^ 2)).coeff 0 = 1 := by
      rw [Polynomial.coeff_C_mul, hD0_unit]
      rcases hsgn_pm with rfl | rfl <;> norm_num
    have hW_eq : Wamb = T2.functionSeries := by
      apply functionSeries_eq_of_poly_mul T2 hodd Wamb
        (C (-(sgn_P : ℝ)) * (QdilR * (1 - X) ^ 2))
        (C (-(sgn_P : ℝ)) * (-((1 + X) ^ 2 * PdilR))) hD0_scaled
      · rw [Polynomial.coe_mul, mul_assoc, hD_W]; simp only [Polynomial.coe_mul, Polynomial.coe_neg]
      · rw [mul_assoc, hpoly_W]; ring
    intro k
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa [Wamb] using hc
  -- (C) Minuscule diagonal star witness `y = diagVec w ∈ S ∩ RS.KStar` with `‖y‖² > 2`!
  let wVec : EuclideanSpace ℝ (Fin N₀) :=
    WithLp.toLp 2 fun j => ((w_int.getD j.val 0 : ℤ) : ℝ) / ((scale * w_den : ℕ) : ℝ)
  have hw_E₀ : wVec ∈ E₀ := by
    have heq : wVec = ∑ k : Fin m, (((w_coeffs.getD k.val 0 : ℤ) : ℝ) / (D_w : ℝ)) • embVec k := by
      ext j
      have hspan := hw_span j.val j.isLt
      rw [hrange_sum m] at hspan
      have hcast : (D_w : ℝ) * ((w_int.getD j.val 0 : ℤ) : ℝ) =
          (w_den : ℝ) * ∑ k : Fin m, ((w_coeffs.getD k.val 0 : ℤ) : ℝ) *
            ((emb.getD k.val []).getD j.val 0 : ℝ) := by
        exact_mod_cast hspan
      simp only [wVec, embVec, vecOfIntList, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, Nat.cast_mul]
      rw [show (∑ k : Fin m, ((w_coeffs.getD k.val 0 : ℤ) : ℝ) / (D_w : ℝ) *
          ((((emb.getD k.val []).getD j.val 0 : ℤ) : ℝ) / (scale : ℝ))) =
          (∑ k : Fin m, ((w_coeffs.getD k.val 0 : ℤ) : ℝ) *
            ((emb.getD k.val []).getD j.val 0 : ℝ)) / ((D_w : ℝ) * (scale : ℝ)) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; ring]
      field_simp [hs_ne, hwden_ne, hDw_ne]
      linarith
    rw [heq]
    exact E₀.sum_mem fun k _ => E₀.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  have hw_K₀ : wVec ∈ RS₀.KStar := by
    intro α hα
    rw [mkRootSystemData_roots] at hα
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hα)
    have hrlen : r.length = N₀ := by
      simp only [checkRootSystem, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hRS_ok
      exact (hRS_ok.1.1.1.1.1.1.2 r hr).1.1
    have hip : inner ℝ wVec (vecOfIntList N₀ scale r) =
        (listDot w_int r : ℝ) / ((w_den : ℝ) * ((scale * scale : ℕ) : ℝ)) := by
      rw [PiLp.inner_apply, listDot_eq_fin_sum w_int r hwint_len hrlen]
      simp only [wVec, vecOfIntList, RCLike.inner_apply, conj_trivial, Int.cast_sum, Int.cast_mul,
        Nat.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hip, abs_div, abs_of_pos (mul_pos (Nat.cast_pos.mpr hwden_pos) hs2_pos),
      div_le_one (mul_pos (Nat.cast_pos.mpr hwden_pos) hs2_pos)]
    have hbd : (|listDot w_int r| : ℝ) ≤ (w_den : ℝ) * ((scale * scale : ℕ) : ℝ) := by
      exact_mod_cast hw_K r hr
    simpa [Int.cast_abs] using hbd
  have hw_norm_eq : inner ℝ wVec wVec =
      (listDot w_int w_int : ℝ) / (((w_den * w_den : ℕ) : ℝ) * ((scale * scale : ℕ) : ℝ)) := by
    rw [PiLp.inner_apply, listDot_eq_fin_sum w_int w_int hwint_len hwint_len]
    simp only [wVec, RCLike.inner_apply, conj_trivial, Int.cast_sum, Int.cast_mul,
      Nat.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  let y : EuclideanSpace ℝ (Fin (ℓ * N₀)) := diagVec wVec
  have hproj_y : ∀ j : Fin ℓ, projBlock j y = wVec := fun j => by
    dsimp only [y, diagVec]
    rw [map_sum, Finset.sum_eq_single j]
    · rw [projBlock_injBlock, if_pos rfl]
    · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hy_S : y ∈ S := by
    refine ⟨fun j => by rw [hproj_y j]; exact hw_E₀, ?_⟩
    simp_rw [hproj_y]
    rcases hℓ_case with rfl | rfl
    · simp [Fin.sum_univ_two, altSign]
    · simp [Fin.sum_univ_four, altSign]; ring
  have hy_K : y ∈ RS.KStar := diagVec_mem_KStar hw_K₀
  have hy_2 : 2 < inner ℝ y y := by
    rw [inner_diagVec, hw_norm_eq]
    have hden_pos : (0 : ℝ) < ((w_den * w_den : ℕ) : ℝ) * ((scale * scale : ℕ) : ℝ) := by positivity
    rw [← mul_div_assoc, lt_div_iff₀ hden_pos]
    have hnormR : ((2 * (w_den * w_den) * (scale * scale) : ℕ) : ℝ) < (ℓ : ℝ) * (listDot w_int w_int : ℝ) := by
      exact_mod_cast hw_norm
    push_cast at hnormR ⊢; linarith
  -- (D) Apply `universal_ade_vertical_thin` to `T2`, then transfer to `T1` via `dual_transfer_cyc`!
  have ⟨hT2_lor, _, hT2_thin⟩ := RS.universal_ade_vertical_thin T2 hT2_adm hodd hn5 hT2_uc
    (cycProdZ p_dual) (cycProdZ q_dual)
    (mkCycTriple_p_map p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2)
    (mkCycTriple_q_map p_dual q_dual n hp2 hq2 hd2 hdp2 hdq2)
    H_euc hH_fin hH_isom hH_roots
    (Subgroup.subset_closure (Or.inr rfl))
    R (Subgroup.subset_closure (Or.inl rfl))
    a ha_mem hβ_ne S hβ_S hR_S hR_inv_S hS_dim hann hmom y hy_S hy_K hy_2
  have hT2_delta : 2 < |T2.traceDifference| := by
    have h1 := hmom 1
    rw [pow_one, map_add, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add,
      T2.functionSeries_coeff_one] at h1
    have h2 := Q2R_eHatR_XHatR_pow R hR_isom (a + R a) 1
    simp only [pow_one, betaPowR, Finset.sum_range_one, pow_zero, LinearEquiv.coe_one, id_eq] at h2
    have hpos : 0 < inner ℝ (a + R a) (a + R a) := real_inner_self_pos.mpr hβ_ne
    rw [← h1, h2, abs_of_pos (by linarith)]; linarith
  have ⟨hLor1, hZar1, hThin1⟩ := dual_transfer_cyc p_core q_core p_dual q_dual n
    hp1 hq1 hd1 hdp1 hdq1 hp2 hq2 hd2 hdp2 hdq2 hodd htp1 htq1 htp2 htq2 hp_dual_eq hq_dual_eq
  exact ⟨hLor1 hT2_lor, hZar1 hT2_delta, hThin1 hT2_thin⟩

/-! ### 4. Concrete root systems `E_6`, `E_7`, `A_4`, `A_2` -/


private def E6_tree : IntListTree :=
  (.node [0, 0, 0, 2, -2, 0, 0, 0] (.node [-1, 1, -1, 1, -1, 1, 1, -1] (.node [-1, -1, -1, -1, 1, -1, -1, 1] (.node [-2, 0, 0, 0, 2, 0, 0, 0] (.node [-2, 0, 0, -2, 0, 0, 0, 0] (.node [-2, 0, -2, 0, 0, 0, 0, 0] (.node [-2, -2, 0, 0, 0, 0, 0, 0] .leaf .leaf) .leaf) (.node [-2, 0, 0, 0, -2, 0, 0, 0] .leaf .leaf)) (.node [-2, 2, 0, 0, 0, 0, 0, 0] (.node [-2, 0, 2, 0, 0, 0, 0, 0] (.node [-2, 0, 0, 2, 0, 0, 0, 0] .leaf .leaf) .leaf) (.node [-1, -1, -1, -1, -1, 1, 1, -1] .leaf .leaf))) (.node [-1, -1, 1, 1, -1, 1, 1, -1] (.node [-1, -1, 1, -1, -1, -1, -1, 1] (.node [-1, -1, -1, 1, 1, 1, 1, -1] (.node [-1, -1, -1, 1, -1, -1, -1, 1] .leaf .leaf) .leaf) (.node [-1, -1, 1, -1, 1, 1, 1, -1] .leaf .leaf)) (.node [-1, 1, -1, -1, -1, -1, -1, 1] (.node [-1, -1, 1, 1, 1, -1, -1, 1] .leaf .leaf) (.node [-1, 1, -1, -1, 1, 1, 1, -1] .leaf .leaf)))) (.node [0, -2, 0, 0, 2, 0, 0, 0] (.node [-1, 1, 1, 1, 1, 1, 1, -1] (.node [-1, 1, 1, -1, 1, -1, -1, 1] (.node [-1, 1, 1, -1, -1, 1, 1, -1] (.node [-1, 1, -1, 1, 1, -1, -1, 1] .leaf .leaf) .leaf) (.node [-1, 1, 1, 1, -1, -1, -1, 1] .leaf .leaf)) (.node [0, -2, 0, -2, 0, 0, 0, 0] (.node [0, -2, -2, 0, 0, 0, 0, 0] .leaf .leaf) (.node [0, -2, 0, 0, -2, 0, 0, 0] .leaf .leaf))) (.node [0, 0, -2, 0, 2, 0, 0, 0] (.node [0, 0, -2, -2, 0, 0, 0, 0] (.node [0, -2, 2, 0, 0, 0, 0, 0] (.node [0, -2, 0, 2, 0, 0, 0, 0] .leaf .leaf) .leaf) (.node [0, 0, -2, 0, -2, 0, 0, 0] .leaf .leaf)) (.node [0, 0, 0, -2, -2, 0, 0, 0] (.node [0, 0, -2, 2, 0, 0, 0, 0] .leaf .leaf) (.node [0, 0, 0, -2, 2, 0, 0, 0] .leaf .leaf))))) (.node [1, -1, 1, 1, -1, -1, -1, 1] (.node [0, 2, 0, 0, 2, 0, 0, 0] (.node [0, 0, 2, 2, 0, 0, 0, 0] (.node [0, 0, 2, 0, -2, 0, 0, 0] (.node [0, 0, 2, -2, 0, 0, 0, 0] (.node [0, 0, 0, 2, 2, 0, 0, 0] .leaf .leaf) .leaf) (.node [0, 0, 2, 0, 2, 0, 0, 0] .leaf .leaf)) (.node [0, 2, 0, -2, 0, 0, 0, 0] (.node [0, 2, -2, 0, 0, 0, 0, 0] .leaf .leaf) (.node [0, 2, 0, 0, -2, 0, 0, 0] .leaf .leaf))) (.node [1, -1, -1, 1, -1, 1, 1, -1] (.node [1, -1, -1, -1, -1, -1, -1, 1] (.node [0, 2, 2, 0, 0, 0, 0, 0] (.node [0, 2, 0, 2, 0, 0, 0, 0] .leaf .leaf) .leaf) (.node [1, -1, -1, -1, 1, 1, 1, -1] .leaf .leaf)) (.node [1, -1, 1, -1, -1, 1, 1, -1] (.node [1, -1, -1, 1, 1, -1, -1, 1] .leaf .leaf) (.node [1, -1, 1, -1, 1, -1, -1, 1] .leaf .leaf)))) (.node [1, 1, 1, 1, 1, -1, -1, 1] (.node [1, 1, -1, 1, 1, 1, 1, -1] (.node [1, 1, -1, -1, 1, -1, -1, 1] (.node [1, 1, -1, -1, -1, 1, 1, -1] (.node [1, -1, 1, 1, 1, 1, 1, -1] .leaf .leaf) .leaf) (.node [1, 1, -1, 1, -1, -1, -1, 1] .leaf .leaf)) (.node [1, 1, 1, -1, 1, 1, 1, -1] (.node [1, 1, 1, -1, -1, -1, -1, 1] .leaf .leaf) (.node [1, 1, 1, 1, -1, 1, 1, -1] .leaf .leaf))) (.node [2, 0, 0, 0, 2, 0, 0, 0] (.node [2, 0, 0, -2, 0, 0, 0, 0] (.node [2, 0, -2, 0, 0, 0, 0, 0] (.node [2, -2, 0, 0, 0, 0, 0, 0] .leaf .leaf) .leaf) (.node [2, 0, 0, 0, -2, 0, 0, 0] .leaf .leaf)) (.node [2, 0, 2, 0, 0, 0, 0, 0] (.node [2, 0, 0, 2, 0, 0, 0, 0] .leaf .leaf) (.node [2, 2, 0, 0, 0, 0, 0, 0] .leaf .leaf))))))

private def E6_simple : List (List ℤ) :=
  [[1, -1, -1, -1, -1, -1, -1, 1], [2, 2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0], [0, 0, -2, 2, 0, 0, 0, 0], [0, 0, 0, -2, 2, 0, 0, 0]]

private def E6_highest : List ℤ := [1, 1, 1, 1, 1, -1, -1, 1]
private def E6_weyl : List ℤ := [0, 4, 8, 12, 16, -16, -16, 16]
private def E6_words : List (List ℕ) :=
  [[3, 2, 1, 3, 0, 2, 0], [2, 1, 3, 0, 2, 0], [4, 2, 1, 3, 0, 2, 0], [5, 4, 2, 1, 3, 0, 2, 0], [5, 4, 3, 0, 2], [4, 3, 0, 2], [3, 0, 2], [0, 2], [1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 4, 3, 2], [4, 3, 2], [1, 3, 2, 0], [3, 2], [4, 1, 3, 2, 0], [5, 4, 1, 3, 2, 0], [3, 4, 5, 2, 3, 4, 1, 3, 2], [2], [3, 4, 1, 3, 2, 0], [5, 3, 4, 1, 3, 2, 0], [4, 5, 2, 3, 4, 1, 3, 2], [4, 5, 3, 4, 1, 3, 2, 0], [5, 2, 3, 4, 1, 3, 2], [2, 3, 4, 1, 3, 2], [0], [1, 3, 0, 2, 0], [4, 1, 3, 0, 2, 0], [5, 4, 1, 3, 0, 2, 0], [5, 4, 2, 3, 0, 2], [4, 2, 3, 0, 2], [2, 3, 0, 2], [3, 4, 1, 3, 0, 2, 0], [5, 3, 4, 1, 3, 0, 2, 0], [5, 3, 4, 2, 3, 0, 2], [3, 4, 2, 3, 0, 2], [4, 5, 3, 4, 1, 3, 0, 2, 0], [4, 5, 3, 4, 2, 3, 0, 2], [4, 5, 3, 4, 2, 3, 0, 2, 0], [4, 5, 3, 4, 1, 3, 0, 2], [3, 4, 2, 3, 0, 2, 0], [5, 3, 4, 2, 3, 0, 2, 0], [5, 3, 4, 1, 3, 0, 2], [3, 4, 1, 3, 0, 2], [2, 3, 0, 2, 0], [4, 2, 3, 0, 2, 0], [5, 4, 2, 3, 0, 2, 0], [5, 4, 1, 3, 0, 2], [4, 1, 3, 0, 2], [1, 3, 0, 2], [], [2, 3, 4, 1, 3, 2, 0], [5, 2, 3, 4, 1, 3, 2, 0], [4, 5, 3, 4, 1, 3, 2], [4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 3, 4, 1, 3, 2], [3, 4, 1, 3, 2], [2, 0], [3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 4, 1, 3, 2], [4, 1, 3, 2], [3, 2, 0], [1, 3, 2], [4, 3, 2, 0], [5, 4, 3, 2, 0], [1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [0, 2, 0], [3, 0, 2, 0], [4, 3, 0, 2, 0], [5, 4, 3, 0, 2, 0], [5, 4, 2, 1, 3, 0, 2], [4, 2, 1, 3, 0, 2], [2, 1, 3, 0, 2], [3, 2, 1, 3, 0, 2]]
private def E6_wordH : List ℕ := [1, 3, 4, 5, 2, 3, 4, 1, 3, 2]

private theorem E6_ok :
    checkRootSystem 8 2 E6_tree E6_simple E6_highest E6_weyl
      E6_words E6_wordH = true := by
  decide +kernel

/-- Concrete simply-laced root system `E6` as a `RootSystemData 8`. -/
def E6_rootSystem : RootSystemData 8 :=
  mkRootSystemData 8 2 E6_tree E6_simple E6_highest E6_weyl
    E6_words E6_wordH E6_ok


private def E7_tree : IntListTree :=
  (.node [0, 0, 0, 0, 0, 0, 2, -2] (.node [-1, 1, -1, 1, -1, 1, 1, -1] (.node [-1, -1, -1, 1, -1, -1, 1, -1] (.node [-2, 0, 0, 2, 0, 0, 0, 0] (.node [-2, 0, 0, 0, -2, 0, 0, 0] (.node [-2, 0, -2, 0, 0, 0, 0, 0] (.node [-2, -2, 0, 0, 0, 0, 0, 0] .leaf .leaf) (.node [-2, 0, 0, -2, 0, 0, 0, 0] .leaf .leaf)) (.node [-2, 0, 0, 0, 0, 2, 0, 0] (.node [-2, 0, 0, 0, 0, -2, 0, 0] .leaf .leaf) (.node [-2, 0, 0, 0, 2, 0, 0, 0] .leaf .leaf))) (.node [-1, -1, -1, -1, -1, 1, 1, -1] (.node [-2, 2, 0, 0, 0, 0, 0, 0] (.node [-2, 0, 2, 0, 0, 0, 0, 0] .leaf .leaf) (.node [-1, -1, -1, -1, -1, 1, -1, 1] .leaf .leaf)) (.node [-1, -1, -1, -1, 1, -1, 1, -1] (.node [-1, -1, -1, -1, 1, -1, -1, 1] .leaf .leaf) (.node [-1, -1, -1, 1, -1, -1, -1, 1] .leaf .leaf)))) (.node [-1, -1, 1, 1, -1, 1, 1, -1] (.node [-1, -1, 1, -1, -1, -1, 1, -1] (.node [-1, -1, -1, 1, 1, 1, 1, -1] (.node [-1, -1, -1, 1, 1, 1, -1, 1] .leaf .leaf) (.node [-1, -1, 1, -1, -1, -1, -1, 1] .leaf .leaf)) (.node [-1, -1, 1, -1, 1, 1, 1, -1] (.node [-1, -1, 1, -1, 1, 1, -1, 1] .leaf .leaf) (.node [-1, -1, 1, 1, -1, 1, -1, 1] .leaf .leaf))) (.node [-1, 1, -1, -1, -1, -1, 1, -1] (.node [-1, -1, 1, 1, 1, -1, 1, -1] (.node [-1, -1, 1, 1, 1, -1, -1, 1] .leaf .leaf) (.node [-1, 1, -1, -1, -1, -1, -1, 1] .leaf .leaf)) (.node [-1, 1, -1, -1, 1, 1, 1, -1] (.node [-1, 1, -1, -1, 1, 1, -1, 1] .leaf .leaf) (.node [-1, 1, -1, 1, -1, 1, -1, 1] .leaf .leaf))))) (.node [0, -2, 0, 0, 2, 0, 0, 0] (.node [-1, 1, 1, 1, -1, -1, 1, -1] (.node [-1, 1, 1, -1, -1, 1, 1, -1] (.node [-1, 1, -1, 1, 1, -1, 1, -1] (.node [-1, 1, -1, 1, 1, -1, -1, 1] .leaf .leaf) (.node [-1, 1, 1, -1, -1, 1, -1, 1] .leaf .leaf)) (.node [-1, 1, 1, -1, 1, -1, 1, -1] (.node [-1, 1, 1, -1, 1, -1, -1, 1] .leaf .leaf) (.node [-1, 1, 1, 1, -1, -1, -1, 1] .leaf .leaf))) (.node [0, -2, 0, -2, 0, 0, 0, 0] (.node [-1, 1, 1, 1, 1, 1, 1, -1] (.node [-1, 1, 1, 1, 1, 1, -1, 1] .leaf .leaf) (.node [0, -2, -2, 0, 0, 0, 0, 0] .leaf .leaf)) (.node [0, -2, 0, 0, 0, -2, 0, 0] (.node [0, -2, 0, 0, -2, 0, 0, 0] .leaf .leaf) (.node [0, -2, 0, 0, 0, 2, 0, 0] .leaf .leaf)))) (.node [0, 0, -2, 2, 0, 0, 0, 0] (.node [0, 0, -2, 0, -2, 0, 0, 0] (.node [0, -2, 2, 0, 0, 0, 0, 0] (.node [0, -2, 0, 2, 0, 0, 0, 0] .leaf .leaf) (.node [0, 0, -2, -2, 0, 0, 0, 0] .leaf .leaf)) (.node [0, 0, -2, 0, 0, 2, 0, 0] (.node [0, 0, -2, 0, 0, -2, 0, 0] .leaf .leaf) (.node [0, 0, -2, 0, 2, 0, 0, 0] .leaf .leaf))) (.node [0, 0, 0, -2, 2, 0, 0, 0] (.node [0, 0, 0, -2, 0, -2, 0, 0] (.node [0, 0, 0, -2, -2, 0, 0, 0] .leaf .leaf) (.node [0, 0, 0, -2, 0, 2, 0, 0] .leaf .leaf)) (.node [0, 0, 0, 0, -2, 2, 0, 0] (.node [0, 0, 0, 0, -2, -2, 0, 0] .leaf .leaf) (.node [0, 0, 0, 0, 0, 0, -2, 2] .leaf .leaf)))))) (.node [1, -1, 1, -1, 1, -1, 1, -1] (.node [0, 2, 0, 0, 0, -2, 0, 0] (.node [0, 0, 2, 0, -2, 0, 0, 0] (.node [0, 0, 0, 2, 0, -2, 0, 0] (.node [0, 0, 0, 0, 2, 2, 0, 0] (.node [0, 0, 0, 0, 2, -2, 0, 0] .leaf .leaf) (.node [0, 0, 0, 2, -2, 0, 0, 0] .leaf .leaf)) (.node [0, 0, 0, 2, 2, 0, 0, 0] (.node [0, 0, 0, 2, 0, 2, 0, 0] .leaf .leaf) (.node [0, 0, 2, -2, 0, 0, 0, 0] .leaf .leaf))) (.node [0, 0, 2, 2, 0, 0, 0, 0] (.node [0, 0, 2, 0, 0, 2, 0, 0] (.node [0, 0, 2, 0, 0, -2, 0, 0] .leaf .leaf) (.node [0, 0, 2, 0, 2, 0, 0, 0] .leaf .leaf)) (.node [0, 2, 0, -2, 0, 0, 0, 0] (.node [0, 2, -2, 0, 0, 0, 0, 0] .leaf .leaf) (.node [0, 2, 0, 0, -2, 0, 0, 0] .leaf .leaf)))) (.node [1, -1, -1, -1, 1, 1, 1, -1] (.node [0, 2, 2, 0, 0, 0, 0, 0] (.node [0, 2, 0, 0, 2, 0, 0, 0] (.node [0, 2, 0, 0, 0, 2, 0, 0] .leaf .leaf) (.node [0, 2, 0, 2, 0, 0, 0, 0] .leaf .leaf)) (.node [1, -1, -1, -1, -1, -1, 1, -1] (.node [1, -1, -1, -1, -1, -1, -1, 1] .leaf .leaf) (.node [1, -1, -1, -1, 1, 1, -1, 1] .leaf .leaf))) (.node [1, -1, -1, 1, 1, -1, 1, -1] (.node [1, -1, -1, 1, -1, 1, 1, -1] (.node [1, -1, -1, 1, -1, 1, -1, 1] .leaf .leaf) (.node [1, -1, -1, 1, 1, -1, -1, 1] .leaf .leaf)) (.node [1, -1, 1, -1, -1, 1, 1, -1] (.node [1, -1, 1, -1, -1, 1, -1, 1] .leaf .leaf) (.node [1, -1, 1, -1, 1, -1, -1, 1] .leaf .leaf))))) (.node [1, 1, 1, -1, 1, 1, 1, -1] (.node [1, 1, -1, -1, 1, -1, 1, -1] (.node [1, -1, 1, 1, 1, 1, 1, -1] (.node [1, -1, 1, 1, -1, -1, 1, -1] (.node [1, -1, 1, 1, -1, -1, -1, 1] .leaf .leaf) (.node [1, -1, 1, 1, 1, 1, -1, 1] .leaf .leaf)) (.node [1, 1, -1, -1, -1, 1, 1, -1] (.node [1, 1, -1, -1, -1, 1, -1, 1] .leaf .leaf) (.node [1, 1, -1, -1, 1, -1, -1, 1] .leaf .leaf))) (.node [1, 1, -1, 1, 1, 1, 1, -1] (.node [1, 1, -1, 1, -1, -1, 1, -1] (.node [1, 1, -1, 1, -1, -1, -1, 1] .leaf .leaf) (.node [1, 1, -1, 1, 1, 1, -1, 1] .leaf .leaf)) (.node [1, 1, 1, -1, -1, -1, 1, -1] (.node [1, 1, 1, -1, -1, -1, -1, 1] .leaf .leaf) (.node [1, 1, 1, -1, 1, 1, -1, 1] .leaf .leaf)))) (.node [2, 0, 0, 0, -2, 0, 0, 0] (.node [1, 1, 1, 1, 1, -1, 1, -1] (.node [1, 1, 1, 1, -1, 1, 1, -1] (.node [1, 1, 1, 1, -1, 1, -1, 1] .leaf .leaf) (.node [1, 1, 1, 1, 1, -1, -1, 1] .leaf .leaf)) (.node [2, 0, -2, 0, 0, 0, 0, 0] (.node [2, -2, 0, 0, 0, 0, 0, 0] .leaf .leaf) (.node [2, 0, 0, -2, 0, 0, 0, 0] .leaf .leaf))) (.node [2, 0, 0, 2, 0, 0, 0, 0] (.node [2, 0, 0, 0, 0, 2, 0, 0] (.node [2, 0, 0, 0, 0, -2, 0, 0] .leaf .leaf) (.node [2, 0, 0, 0, 2, 0, 0, 0] .leaf .leaf)) (.node [2, 2, 0, 0, 0, 0, 0, 0] (.node [2, 0, 2, 0, 0, 0, 0, 0] .leaf .leaf) .leaf))))))

private def E7_simple : List (List ℤ) :=
  [[1, -1, -1, -1, -1, -1, -1, 1], [2, 2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0], [0, 0, -2, 2, 0, 0, 0, 0], [0, 0, 0, -2, 2, 0, 0, 0], [0, 0, 0, 0, -2, 2, 0, 0]]

private def E7_highest : List ℤ := [0, 0, 0, 0, 0, 0, -2, 2]
private def E7_weyl : List ℤ := [0, 4, 8, 12, 16, 20, -34, 34]
private def E7_words : List (List ℕ) :=
  [[3, 2, 1, 3, 0, 2, 0], [2, 1, 3, 0, 2, 0], [4, 2, 1, 3, 0, 2, 0], [5, 4, 2, 1, 3, 0, 2, 0], [6, 5, 4, 2, 1, 3, 0, 2, 0], [6, 5, 4, 3, 0, 2], [5, 4, 3, 0, 2], [4, 3, 0, 2], [3, 0, 2], [0, 2], [6, 5, 4, 3, 2], [1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 4, 3, 2], [6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [4, 3, 2], [5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [4, 5, 6, 3, 4, 5, 2, 3, 4, 1, 3, 2], [1, 3, 2, 0], [3, 2], [4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 6, 3, 4, 5, 2, 3, 4, 1, 3, 2], [4, 1, 3, 2, 0], [6, 3, 4, 5, 2, 3, 4, 1, 3, 2], [5, 4, 1, 3, 2, 0], [3, 4, 5, 2, 3, 4, 1, 3, 2], [6, 5, 4, 1, 3, 2, 0], [2], [3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 6, 4, 5, 2, 3, 4, 1, 3, 2], [3, 4, 1, 3, 2, 0], [6, 4, 5, 2, 3, 4, 1, 3, 2], [5, 3, 4, 1, 3, 2, 0], [4, 5, 2, 3, 4, 1, 3, 2], [6, 5, 3, 4, 1, 3, 2, 0], [6, 5, 2, 3, 4, 1, 3, 2], [4, 5, 3, 4, 1, 3, 2, 0], [5, 2, 3, 4, 1, 3, 2], [6, 4, 5, 3, 4, 1, 3, 2, 0], [2, 3, 4, 1, 3, 2], [5, 6, 4, 5, 3, 4, 1, 3, 2, 0], [2, 3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [0], [1, 3, 0, 2, 0], [4, 1, 3, 0, 2, 0], [5, 4, 1, 3, 0, 2, 0], [6, 5, 4, 1, 3, 0, 2, 0], [6, 5, 4, 2, 3, 0, 2], [5, 4, 2, 3, 0, 2], [4, 2, 3, 0, 2], [2, 3, 0, 2], [3, 4, 1, 3, 0, 2, 0], [5, 3, 4, 1, 3, 0, 2, 0], [6, 5, 3, 4, 1, 3, 0, 2, 0], [6, 5, 3, 4, 2, 3, 0, 2], [5, 3, 4, 2, 3, 0, 2], [3, 4, 2, 3, 0, 2], [4, 5, 3, 4, 1, 3, 0, 2, 0], [6, 4, 5, 3, 4, 1, 3, 0, 2, 0], [6, 4, 5, 3, 4, 2, 3, 0, 2], [4, 5, 3, 4, 2, 3, 0, 2], [5, 6, 4, 5, 3, 4, 1, 3, 0, 2, 0], [5, 6, 4, 5, 3, 4, 2, 3, 0, 2], [0, 2, 3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [0, 2, 3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 6, 4, 5, 3, 4, 2, 3, 0, 2, 0], [5, 6, 4, 5, 3, 4, 1, 3, 0, 2], [4, 5, 3, 4, 2, 3, 0, 2, 0], [6, 4, 5, 3, 4, 2, 3, 0, 2, 0], [6, 4, 5, 3, 4, 1, 3, 0, 2], [4, 5, 3, 4, 1, 3, 0, 2], [3, 4, 2, 3, 0, 2, 0], [5, 3, 4, 2, 3, 0, 2, 0], [6, 5, 3, 4, 2, 3, 0, 2, 0], [6, 5, 3, 4, 1, 3, 0, 2], [5, 3, 4, 1, 3, 0, 2], [3, 4, 1, 3, 0, 2], [2, 3, 0, 2, 0], [4, 2, 3, 0, 2, 0], [5, 4, 2, 3, 0, 2, 0], [6, 5, 4, 2, 3, 0, 2, 0], [6, 5, 4, 1, 3, 0, 2], [5, 4, 1, 3, 0, 2], [4, 1, 3, 0, 2], [1, 3, 0, 2], [], [2, 3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 6, 4, 5, 3, 4, 1, 3, 2], [2, 3, 4, 1, 3, 2, 0], [6, 4, 5, 3, 4, 1, 3, 2], [5, 2, 3, 4, 1, 3, 2, 0], [4, 5, 3, 4, 1, 3, 2], [6, 5, 2, 3, 4, 1, 3, 2, 0], [6, 5, 3, 4, 1, 3, 2], [4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 3, 4, 1, 3, 2], [6, 4, 5, 2, 3, 4, 1, 3, 2, 0], [3, 4, 1, 3, 2], [5, 6, 4, 5, 2, 3, 4, 1, 3, 2, 0], [3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [2, 0], [6, 5, 4, 1, 3, 2], [3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 4, 1, 3, 2], [6, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [4, 1, 3, 2], [5, 6, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [3, 2, 0], [1, 3, 2], [4, 5, 6, 3, 4, 5, 2, 3, 4, 1, 3, 2, 0], [5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [4, 3, 2, 0], [6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [5, 4, 3, 2, 0], [1, 3, 4, 5, 2, 3, 4, 1, 3, 2], [6, 5, 4, 3, 2, 0], [0, 2, 0], [3, 0, 2, 0], [4, 3, 0, 2, 0], [5, 4, 3, 0, 2, 0], [6, 5, 4, 3, 0, 2, 0], [6, 5, 4, 2, 1, 3, 0, 2], [5, 4, 2, 1, 3, 0, 2], [4, 2, 1, 3, 0, 2], [2, 1, 3, 0, 2], [3, 2, 1, 3, 0, 2]]
private def E7_wordH : List ℕ := [0, 2, 3, 4, 5, 6, 1, 3, 4, 5, 2, 3, 4, 1, 3, 2]

private theorem E7_ok :
    checkRootSystem 8 2 E7_tree E7_simple E7_highest E7_weyl
      E7_words E7_wordH = true := by
  decide +kernel

/-- Concrete simply-laced root system `E7` as a `RootSystemData 8`. -/
def E7_rootSystem : RootSystemData 8 :=
  mkRootSystemData 8 2 E7_tree E7_simple E7_highest E7_weyl
    E7_words E7_wordH E7_ok


private def A4_tree : IntListTree :=
  (.node [0, 0, 0, 1, -1] (.node [0, -1, 0, 1, 0] (.node [-1, 0, 1, 0, 0] (.node [-1, 0, 0, 1, 0] (.node [-1, 0, 0, 0, 1] .leaf .leaf) .leaf) (.node [0, -1, 0, 0, 1] (.node [-1, 1, 0, 0, 0] .leaf .leaf) .leaf)) (.node [0, 0, -1, 1, 0] (.node [0, 0, -1, 0, 1] (.node [0, -1, 1, 0, 0] .leaf .leaf) .leaf) (.node [0, 0, 0, -1, 1] .leaf .leaf))) (.node [0, 1, 0, 0, -1] (.node [0, 1, -1, 0, 0] (.node [0, 0, 1, 0, -1] (.node [0, 0, 1, -1, 0] .leaf .leaf) .leaf) (.node [0, 1, 0, -1, 0] .leaf .leaf)) (.node [1, 0, 0, -1, 0] (.node [1, 0, -1, 0, 0] (.node [1, -1, 0, 0, 0] .leaf .leaf) .leaf) (.node [1, 0, 0, 0, -1] .leaf .leaf))))

private def A4_simple : List (List ℤ) :=
  [[1, -1, 0, 0, 0], [0, 1, -1, 0, 0], [0, 0, 1, -1, 0], [0, 0, 0, 1, -1]]

private def A4_highest : List ℤ := [1, 0, 0, 0, -1]
private def A4_weyl : List ℤ := [2, 1, 0, -1, -2]
private def A4_words : List (List ℕ) :=
  [[3, 2, 1, 0], [2, 1, 0], [1, 0], [0], [3, 2, 0, 1, 0], [2, 0, 1, 0], [0, 1, 0], [3, 1, 2, 0, 1, 0], [1, 2, 0, 1, 0], [2, 3, 1, 2, 0, 1, 0], [2, 3, 1, 2, 0, 1], [1, 2, 0, 1], [3, 1, 2, 0, 1], [0, 1], [2, 0, 1], [3, 2, 0, 1], [], [1], [2, 1], [3, 2, 1]]
private def A4_wordH : List ℕ := [3, 2, 1]

private theorem A4_ok :
    checkRootSystem 5 1 A4_tree A4_simple A4_highest A4_weyl
      A4_words A4_wordH = true := by
  decide +kernel

/-- Concrete simply-laced root system `A4` as a `RootSystemData 5`. -/
def A4_rootSystem : RootSystemData 5 :=
  mkRootSystemData 5 1 A4_tree A4_simple A4_highest A4_weyl
    A4_words A4_wordH A4_ok


private def A2_tree : IntListTree :=
  (.node [0, 1, -1] (.node [-1, 1, 0] (.node [-1, 0, 1] .leaf .leaf) (.node [0, -1, 1] .leaf .leaf)) (.node [1, 0, -1] (.node [1, -1, 0] .leaf .leaf) .leaf))

private def A2_simple : List (List ℤ) :=
  [[1, -1, 0], [0, 1, -1]]

private def A2_highest : List ℤ := [1, 0, -1]
private def A2_weyl : List ℤ := [1, 0, -1]
private def A2_words : List (List ℕ) :=
  [[1, 0], [0], [0, 1, 0], [0, 1], [], [1]]
private def A2_wordH : List ℕ := [1]

private theorem A2_ok :
    checkRootSystem 3 1 A2_tree A2_simple A2_highest A2_weyl
      A2_words A2_wordH = true := by
  decide +kernel

/-- Concrete simply-laced root system `A2` as a `RootSystemData 3`. -/
def A2_rootSystem : RootSystemData 3 :=
  mkRootSystemData 3 1 A2_tree A2_simple A2_highest A2_weyl
    A2_words A2_wordH A2_ok


/-! ### 5. Proposition 3.7(i)–(ii): All 20 doubled `E_6`/`E_7` classes and 3 generic degree-9 classes -/


private theorem A1_1_1_4_20_B2_36_check :
    checkAdeCase 8 2 2 6 12 10 3 3
      E6_tree [[9, 3, 3, 3, 3, 3, 3, -3], [-3, 3, 3, -9, 3, 3, 3, -3], [3, 9, -3, -3, -3, -3, -3, 3], [3, -3, 9, -3, -3, -3, -3, 3], [3, -3, -3, -3, 9, -3, -3, 3], [-3, 3, 3, 3, 3, 7, -5, 5], [-3, 3, 3, 3, 3, -5, 7, 5], [3, -3, -3, -3, -3, 5, 5, 7]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, 1, -1], [0, 2, 0, 0, -2, 0, 0, 0]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, -2, 2, 1, -4, 2]
      [1, 0, 0, -1, 0, 0, 1] [-1, 1, 0, 0, 0, -1, 1]
      [1, 0, 0, 0, 0, 1] [2, 1, 1, 0, 0, -1, 0]
      [4, 20] [36] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.20_B2.36` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_20_B2_36 :
    let T := mkCycTriple [4, 20] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 20]) (cycProdZ [36])
      (mkCycTriple_p_map [4, 20] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 20] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[9, 3, 3, 3, 3, 3, 3, -3], [-3, 3, 3, -9, 3, 3, 3, -3], [3, 9, -3, -3, -3, -3, -3, 3], [3, -3, 9, -3, -3, -3, -3, 3], [3, -3, -3, -3, 9, -3, -3, 3], [-3, 3, 3, 3, 3, 7, -5, 5], [-3, 3, 3, 3, 3, -5, 7, 5], [3, -3, -3, -3, -3, 5, 5, 7]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, 1, -1], [0, 2, 0, 0, -2, 0, 0, 0]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, -2, 2, 1, -4, 2]
    [1, 0, 0, -1, 0, 0, 1] [-1, 1, 0, 0, 0, -1, 1]
    [1, 0, 0, 0, 0, 1] [2, 1, 1, 0, 0, -1, 0]
    [4, 20] [36] [36] [4, 20] (1) A1_1_1_4_20_B2_36_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_20_B2_12_24_check :
    checkAdeCase 8 2 2 6 12 10 3 3
      E6_tree [[6, 6, 6, 0, 6, 0, 0, 0], [-6, -6, 6, 0, 6, 0, 0, 0], [6, -6, 6, 0, -6, 0, 0, 0], [6, -6, -6, 0, 6, 0, 0, 0], [0, 0, 0, 6, 0, -6, -6, 6], [0, 0, 0, 6, 0, 10, -2, 2], [0, 0, 0, 6, 0, -2, 10, 2], [0, 0, 0, -6, 0, 2, 2, 10]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, -1, -1, 1, -1, -1, -1, 1], [-2, 0, 0, 0, 2, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0]]
      [0, 0, 0, 0, 0, -4, -4, 4] [-5, 1, 2, 4, 2, -4]
      [1, -1, 0, 1, 0, -1, 1] [-1, 1, 0, 0, 0, -1, 1]
      [1, 0, 0, 0, 0, 1] [2, 0, 0, 1, 1, -1, 1]
      [4, 20] [12, 24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.20_B2.12.24` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_20_B2_12_24 :
    let T := mkCycTriple [4, 20] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 20]) (cycProdZ [12, 24])
      (mkCycTriple_p_map [4, 20] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 20] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[6, 6, 6, 0, 6, 0, 0, 0], [-6, -6, 6, 0, 6, 0, 0, 0], [6, -6, 6, 0, -6, 0, 0, 0], [6, -6, -6, 0, 6, 0, 0, 0], [0, 0, 0, 6, 0, -6, -6, 6], [0, 0, 0, 6, 0, 10, -2, 2], [0, 0, 0, 6, 0, -2, 10, 2], [0, 0, 0, -6, 0, 2, 2, 10]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, -1, -1, 1, -1, -1, -1, 1], [-2, 0, 0, 0, 2, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0]]
    [0, 0, 0, 0, 0, -4, -4, 4] [-5, 1, 2, 4, 2, -4]
    [1, -1, 0, 1, 0, -1, 1] [-1, 1, 0, 0, 0, -1, 1]
    [1, 0, 0, 0, 0, 1] [2, 0, 0, 1, 1, -1, 1]
    [4, 20] [12, 24] [12, 24] [4, 20] (1) A1_1_1_4_20_B2_12_24_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_16_B2_36_check :
    checkAdeCase 8 2 2 6 12 8 3 3
      E6_tree [[9, 3, -3, 3, -3, 3, 3, -3], [-3, -9, -3, 3, -3, 3, 3, -3], [3, -3, 3, 9, 3, -3, -3, 3], [3, -3, 3, -3, -9, -3, -3, 3], [3, -3, -9, -3, 3, -3, -3, 3], [-3, 3, -3, 3, -3, 7, -5, 5], [-3, 3, -3, 3, -3, -5, 7, 5], [3, -3, 3, -3, 3, 5, 5, 7]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, 1, -1], [0, 2, -2, 0, 0, 0, 0, 0], [1, -1, -1, -1, 1, 1, 1, -1], [1, 1, -1, -1, 1, -1, -1, 1]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, -1, 0, 0, -2, 2]
      [1, 0, 0, -1, 0, 0, 1] [-1, 0, 1, 0, -1, 0, 1]
      [1, 1, 0, 0, 1, 1] [2, 0, 1, -1, 0, -1, 1]
      [4, 16] [36] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.16_B2.36` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_16_B2_36 :
    let T := mkCycTriple [4, 16] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [36])
      (mkCycTriple_p_map [4, 16] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 16] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[9, 3, -3, 3, -3, 3, 3, -3], [-3, -9, -3, 3, -3, 3, 3, -3], [3, -3, 3, 9, 3, -3, -3, 3], [3, -3, 3, -3, -9, -3, -3, 3], [3, -3, -9, -3, 3, -3, -3, 3], [-3, 3, -3, 3, -3, 7, -5, 5], [-3, 3, -3, 3, -3, -5, 7, 5], [3, -3, 3, -3, 3, 5, 5, 7]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, 1, -1], [0, 2, -2, 0, 0, 0, 0, 0], [1, -1, -1, -1, 1, 1, 1, -1], [1, 1, -1, -1, 1, -1, -1, 1]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, -1, 0, 0, -2, 2]
    [1, 0, 0, -1, 0, 0, 1] [-1, 0, 1, 0, -1, 0, 1]
    [1, 1, 0, 0, 1, 1] [2, 0, 1, -1, 0, -1, 1]
    [4, 16] [36] [36] [4, 16] (1) A1_1_1_4_16_B2_36_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_16_B2_12_24_check :
    checkAdeCase 8 2 2 6 12 8 3 3
      E6_tree [[6, -6, 6, 0, -6, 0, 0, 0], [-6, -6, -6, 0, -6, 0, 0, 0], [6, 6, -6, 0, -6, 0, 0, 0], [6, -6, -6, 0, 6, 0, 0, 0], [0, 0, 0, 6, 0, -6, -6, 6], [0, 0, 0, 6, 0, 10, -2, 2], [0, 0, 0, 6, 0, -2, 10, 2], [0, 0, 0, -6, 0, 2, 2, 10]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [-2, 0, 2, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, 1, 1, 1, -1, -1, -1, 1], [0, 0, 0, -2, 2, 0, 0, 0]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, -1, -3, 0, 4, 2]
      [1, -1, 0, 1, 0, -1, 1] [-1, 0, 1, 0, -1, 0, 1]
      [1, 1, 0, 0, 1, 1] [2, -1, 1, 0, 0, 0, 1]
      [4, 16] [12, 24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.16_B2.12.24` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_16_B2_12_24 :
    let T := mkCycTriple [4, 16] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [12, 24])
      (mkCycTriple_p_map [4, 16] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 16] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[6, -6, 6, 0, -6, 0, 0, 0], [-6, -6, -6, 0, -6, 0, 0, 0], [6, 6, -6, 0, -6, 0, 0, 0], [6, -6, -6, 0, 6, 0, 0, 0], [0, 0, 0, 6, 0, -6, -6, 6], [0, 0, 0, 6, 0, 10, -2, 2], [0, 0, 0, 6, 0, -2, 10, 2], [0, 0, 0, -6, 0, 2, 2, 10]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [-2, 0, 2, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, 1, 1, 1, -1, -1, -1, 1], [0, 0, 0, -2, 2, 0, 0, 0]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, -1, -3, 0, 4, 2]
    [1, -1, 0, 1, 0, -1, 1] [-1, 0, 1, 0, -1, 0, 1]
    [1, 1, 0, 0, 1, 1] [2, -1, 1, 0, 0, 0, 1]
    [4, 16] [12, 24] [12, 24] [4, 16] (1) A1_1_1_4_16_B2_12_24_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_16_B2_3_6_24_check :
    checkAdeCase 8 2 2 6 4 8 3 3
      E6_tree [[3, 1, 1, 1, -1, -1, -1, 1], [-1, 1, 1, -3, -1, -1, -1, 1], [1, 3, -1, -1, 1, 1, 1, -1], [1, -1, 3, -1, 1, 1, 1, -1], [1, -1, -1, -1, -3, 1, 1, -1], [-1, 1, 1, 1, -1, 3, -1, 1], [-1, 1, 1, 1, -1, -1, 3, 1], [1, -1, -1, -1, 1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, 1, -1], [-1, 1, 1, 1, 1, 1, 1, -1]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, -2, 0, 3, -2, -2]
      [1, 1, 0, -1, 0, 1, 1] [-1, 0, 1, 0, -1, 0, 1]
      [1, 1, 0, 0, 1, 1] [2, 1, 1, 0, 0, 0, 1]
      [4, 16] [3, 6, 24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.16_B2.3.6.24` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_16_B2_3_6_24 :
    let T := mkCycTriple [4, 16] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [3, 6, 24])
      (mkCycTriple_p_map [4, 16] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 16] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[3, 1, 1, 1, -1, -1, -1, 1], [-1, 1, 1, -3, -1, -1, -1, 1], [1, 3, -1, -1, 1, 1, 1, -1], [1, -1, 3, -1, 1, 1, 1, -1], [1, -1, -1, -1, -3, 1, 1, -1], [-1, 1, 1, 1, -1, 3, -1, 1], [-1, 1, 1, 1, -1, -1, 3, 1], [1, -1, -1, -1, 1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, 1, -1], [-1, 1, 1, 1, 1, 1, 1, -1]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, -2, 0, 3, -2, -2]
    [1, 1, 0, -1, 0, 1, 1] [-1, 0, 1, 0, -1, 0, 1]
    [1, 1, 0, 0, 1, 1] [2, 1, 1, 0, 0, 0, 1]
    [4, 16] [3, 6, 24] [3, 6, 24] [4, 16] (1) A1_1_1_4_16_B2_3_6_24_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_16_B2_9_18_check :
    checkAdeCase 8 2 2 6 4 8 3 3
      E6_tree [[3, 1, -1, 1, 1, -1, -1, 1], [-1, -3, -1, 1, 1, -1, -1, 1], [1, -1, 1, 3, -1, 1, 1, -1], [1, -1, 1, -1, 3, 1, 1, -1], [1, -1, -3, -1, -1, 1, 1, -1], [-1, 1, -1, 1, 1, 3, -1, 1], [-1, 1, -1, 1, 1, -1, 3, 1], [1, -1, 1, -1, -1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, 1, -1], [-2, 0, 0, 0, 2, 0, 0, 0], [-1, 1, -1, 1, -1, 1, 1, -1], [-1, -1, 1, -1, 1, 1, 1, -1]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, 1, 0, 0, -2, -2]
      [1, 0, 0, 1, 0, 0, 1] [-1, 0, 1, 0, -1, 0, 1]
      [1, 1, 0, 0, 1, 1] [2, 0, 1, 1, 0, 1, 1]
      [4, 16] [9, 18] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.16_B2.9.18` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_16_B2_9_18 :
    let T := mkCycTriple [4, 16] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [9, 18])
      (mkCycTriple_p_map [4, 16] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 16] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[3, 1, -1, 1, 1, -1, -1, 1], [-1, -3, -1, 1, 1, -1, -1, 1], [1, -1, 1, 3, -1, 1, 1, -1], [1, -1, 1, -1, 3, 1, 1, -1], [1, -1, -3, -1, -1, 1, 1, -1], [-1, 1, -1, 1, 1, 3, -1, 1], [-1, 1, -1, 1, 1, -1, 3, 1], [1, -1, 1, -1, -1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, 1, -1], [-2, 0, 0, 0, 2, 0, 0, 0], [-1, 1, -1, 1, -1, 1, 1, -1], [-1, -1, 1, -1, 1, 1, 1, -1]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, 1, 0, 0, -2, -2]
    [1, 0, 0, 1, 0, 0, 1] [-1, 0, 1, 0, -1, 0, 1]
    [1, 1, 0, 0, 1, 1] [2, 0, 1, 1, 0, 1, 1]
    [4, 16] [9, 18] [9, 18] [4, 16] (1) A1_1_1_4_16_B2_9_18_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_8_12_B2_9_18_check :
    checkAdeCase 8 2 2 6 4 12 3 3
      E6_tree [[3, 1, 1, -1, 1, -1, -1, 1], [-1, 1, -3, -1, 1, -1, -1, 1], [1, 3, -1, 1, -1, 1, 1, -1], [1, -1, -1, 1, 3, 1, 1, -1], [1, -1, -1, -3, -1, 1, 1, -1], [-1, 1, 1, -1, 1, 3, -1, 1], [-1, 1, 1, -1, 1, -1, 3, 1], [1, -1, -1, 1, -1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, 1, -1], [-1, -1, 1, -1, 1, 1, 1, -1], [-1, -1, -1, 1, 1, 1, 1, -1]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, 0, 1, -2, 0, -2]
      [1, 0, 0, 1, 0, 0, 1] [-1, 1, -1, 0, 1, -1, 1]
      [1, 0, 1, 1, 0, 1] [2, 1, 0, 0, 1, 1, 1]
      [4, 8, 12] [9, 18] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.8.12_B2.9.18` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_8_12_B2_9_18 :
    let T := mkCycTriple [4, 8, 12] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 12]) (cycProdZ [9, 18])
      (mkCycTriple_p_map [4, 8, 12] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8, 12] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[3, 1, 1, -1, 1, -1, -1, 1], [-1, 1, -3, -1, 1, -1, -1, 1], [1, 3, -1, 1, -1, 1, 1, -1], [1, -1, -1, 1, 3, 1, 1, -1], [1, -1, -1, -3, -1, 1, 1, -1], [-1, 1, 1, -1, 1, 3, -1, 1], [-1, 1, 1, -1, 1, -1, 3, 1], [1, -1, -1, 1, -1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, 1, -1], [-1, -1, 1, -1, 1, 1, 1, -1], [-1, -1, -1, 1, 1, 1, 1, -1]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, 0, 1, -2, 0, -2]
    [1, 0, 0, 1, 0, 0, 1] [-1, 1, -1, 0, 1, -1, 1]
    [1, 0, 1, 1, 0, 1] [2, 1, 0, 0, 1, 1, 1]
    [4, 8, 12] [9, 18] [9, 18] [4, 8, 12] (1) A1_1_1_4_8_12_B2_9_18_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_5_10_B2_3_6_24_check :
    checkAdeCase 8 2 2 6 4 10 3 3
      E6_tree [[2, 2, 0, -2, 2, 0, 0, 0], [-2, -2, 0, -2, 2, 0, 0, 0], [2, -2, 0, 2, 2, 0, 0, 0], [2, -2, 0, -2, -2, 0, 0, 0], [0, 0, 2, 0, 0, 2, 2, -2], [0, 0, 2, 0, 0, 2, -2, 2], [0, 0, 2, 0, 0, -2, 2, 2], [0, 0, -2, 0, 0, 2, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [1, 1, -1, 1, -1, -1, -1, 1], [0, -2, 0, 0, -2, 0, 0, 0], [-2, 0, 0, 2, 0, 0, 0, 0]]
      [0, 0, 0, 0, 0, -4, -4, 4] [5, 1, -2, 4, -2, -4]
      [1, 1, 0, -1, 0, 1, 1] [-1, -1, 0, 0, 0, 1, 1]
      [1, 2, 2, 2, 2, 1] [2, 0, 0, -1, 1, 1, 1]
      [4, 5, 10] [3, 6, 24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.5.10_B2.3.6.24` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_5_10_B2_3_6_24 :
    let T := mkCycTriple [4, 5, 10] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 10]) (cycProdZ [3, 6, 24])
      (mkCycTriple_p_map [4, 5, 10] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 5, 10] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[2, 2, 0, -2, 2, 0, 0, 0], [-2, -2, 0, -2, 2, 0, 0, 0], [2, -2, 0, 2, 2, 0, 0, 0], [2, -2, 0, -2, -2, 0, 0, 0], [0, 0, 2, 0, 0, 2, 2, -2], [0, 0, 2, 0, 0, 2, -2, 2], [0, 0, 2, 0, 0, -2, 2, 2], [0, 0, -2, 0, 0, 2, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [1, 1, -1, 1, -1, -1, -1, 1], [0, -2, 0, 0, -2, 0, 0, 0], [-2, 0, 0, 2, 0, 0, 0, 0]]
    [0, 0, 0, 0, 0, -4, -4, 4] [5, 1, -2, 4, -2, -4]
    [1, 1, 0, -1, 0, 1, 1] [-1, -1, 0, 0, 0, 1, 1]
    [1, 2, 2, 2, 2, 1] [2, 0, 0, -1, 1, 1, 1]
    [4, 5, 10] [3, 6, 24] [3, 6, 24] [4, 5, 10] (1) A1_1_1_4_5_10_B2_3_6_24_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_5_10_B2_9_18_check :
    checkAdeCase 8 2 2 6 4 10 3 3
      E6_tree [[2, -2, 2, 0, 2, 0, 0, 0], [-2, -2, -2, 0, 2, 0, 0, 0], [2, 2, -2, 0, 2, 0, 0, 0], [2, -2, -2, 0, -2, 0, 0, 0], [0, 0, 0, 2, 0, 2, 2, -2], [0, 0, 0, 2, 0, 2, -2, 2], [0, 0, 0, 2, 0, -2, 2, 2], [0, 0, 0, -2, 0, 2, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [-2, 0, 2, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, 1, 1, 1, -1, -1, -1, 1], [-1, -1, -1, -1, -1, 1, 1, -1]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, -1, -1, 2, 2, -2]
      [1, 0, 0, 1, 0, 0, 1] [-1, -1, 0, 0, 0, 1, 1]
      [1, 2, 2, 2, 2, 1] [2, -1, 1, 0, 0, 1, 0]
      [4, 5, 10] [9, 18] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.5.10_B2.9.18` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_4_5_10_B2_9_18 :
    let T := mkCycTriple [4, 5, 10] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 10]) (cycProdZ [9, 18])
      (mkCycTriple_p_map [4, 5, 10] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 5, 10] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[2, -2, 2, 0, 2, 0, 0, 0], [-2, -2, -2, 0, 2, 0, 0, 0], [2, 2, -2, 0, 2, 0, 0, 0], [2, -2, -2, 0, -2, 0, 0, 0], [0, 0, 0, 2, 0, 2, 2, -2], [0, 0, 0, 2, 0, 2, -2, 2], [0, 0, 0, 2, 0, -2, 2, 2], [0, 0, 0, -2, 0, 2, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [-2, 0, 2, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, 1, 1, 1, -1, -1, -1, 1], [-1, -1, -1, -1, -1, 1, 1, -1]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, -1, -1, 2, 2, -2]
    [1, 0, 0, 1, 0, 0, 1] [-1, -1, 0, 0, 0, 1, 1]
    [1, 2, 2, 2, 2, 1] [2, -1, 1, 0, 0, 1, 0]
    [4, 5, 10] [9, 18] [9, 18] [4, 5, 10] (1) A1_1_1_4_5_10_B2_9_18_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_3_4_6_8_B2_36_check :
    checkAdeCase 8 2 2 6 12 12 3 3
      E6_tree [[3, -3, -3, -3, 9, -3, -3, 3], [-9, -3, -3, -3, -3, -3, -3, 3], [3, 9, -3, -3, -3, -3, -3, 3], [3, -3, 9, -3, -3, -3, -3, 3], [3, -3, -3, 9, -3, -3, -3, 3], [-3, 3, 3, 3, 3, 7, -5, 5], [-3, 3, 3, 3, 3, -5, 7, 5], [3, -3, -3, -3, -3, 5, 5, 7]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [0, 0, 0, 2, -2, 0, 0, 0], [-2, 0, 0, 0, 2, 0, 0, 0], [1, 1, -1, -1, -1, 1, 1, -1]]
      [0, 0, 0, 0, 0, -4, -4, 4] [1, 3, 1, -1, -3, -4]
      [1, 0, 0, -1, 0, 0, 1] [-1, -1, -1, 0, 1, 1, 1]
      [1, 2, 3, 3, 2, 1] [2, -1, 0, 0, 1, -1, 1]
      [3, 4, 6, 8] [36] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.3.4.6.8_B2.36` (`E6^2`, `n = 13`). -/
theorem ade_thin_A1_1_1_3_4_6_8_B2_36 :
    let T := mkCycTriple [3, 4, 6, 8] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 8]) (cycProdZ [36])
      (mkCycTriple_p_map [3, 4, 6, 8] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 4, 6, 8] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E6_tree E6_simple E6_highest E6_weyl E6_words E6_wordH E6_ok
    [[3, -3, -3, -3, 9, -3, -3, 3], [-9, -3, -3, -3, -3, -3, -3, 3], [3, 9, -3, -3, -3, -3, -3, 3], [3, -3, 9, -3, -3, -3, -3, 3], [3, -3, -3, 9, -3, -3, -3, 3], [-3, 3, 3, 3, 3, 7, -5, 5], [-3, 3, 3, 3, 3, -5, 7, 5], [3, -3, -3, -3, -3, 5, 5, 7]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [0, 0, 0, 2, -2, 0, 0, 0], [-2, 0, 0, 0, 2, 0, 0, 0], [1, 1, -1, -1, -1, 1, 1, -1]]
    [0, 0, 0, 0, 0, -4, -4, 4] [1, 3, 1, -1, -3, -4]
    [1, 0, 0, -1, 0, 0, 1] [-1, -1, -1, 0, 1, 1, 1]
    [1, 2, 3, 3, 2, 1] [2, -1, 0, 0, 1, -1, 1]
    [3, 4, 6, 8] [36] [36] [3, 4, 6, 8] (1) A1_1_1_3_4_6_8_B2_36_check
    13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_3_6_24_B2_4_36_check :
    checkAdeCase 8 2 2 7 4 12 1 2
      E7_tree [[3, 1, 1, 1, 1, 1, 1, -1], [-1, 1, 1, 1, -3, 1, 1, -1], [1, 3, -1, -1, -1, -1, -1, 1], [1, -1, 3, -1, -1, -1, -1, 1], [1, -1, -1, 3, -1, -1, -1, 1], [-1, 1, 1, 1, 1, -3, 1, -1], [1, -1, -1, -1, -1, -1, 3, 1], [-1, 1, 1, 1, 1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 0, 0, 0, -2, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1], [-1, 1, 1, 1, -1, -1, -1, 1]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 1, -2, -1, 0, 3, -1]
      [1, 1, 0, -1, -1, 0, 1, 1] [-1, 0, 1, 1, -1, -1, 0, 1]
      [1, 1, 0, -1, 0, 1, 1] [2, 1, 1, 1, 0, 0, 0, 0]
      [3, 6, 24] [4, 36] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.3.6.24_B2.4.36` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_3_6_24_B2_4_36 :
    let T := mkCycTriple [3, 6, 24] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 6, 24]) (cycProdZ [4, 36])
      (mkCycTriple_p_map [3, 6, 24] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 6, 24] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[3, 1, 1, 1, 1, 1, 1, -1], [-1, 1, 1, 1, -3, 1, 1, -1], [1, 3, -1, -1, -1, -1, -1, 1], [1, -1, 3, -1, -1, -1, -1, 1], [1, -1, -1, 3, -1, -1, -1, 1], [-1, 1, 1, 1, 1, -3, 1, -1], [1, -1, -1, -1, -1, -1, 3, 1], [-1, 1, 1, 1, 1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 0, 0, 0, -2, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1], [-1, 1, 1, 1, -1, -1, -1, 1]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 1, -2, -1, 0, 3, -1]
    [1, 1, 0, -1, -1, 0, 1, 1] [-1, 0, 1, 1, -1, -1, 0, 1]
    [1, 1, 0, -1, 0, 1, 1] [2, 1, 1, 1, 0, 0, 0, 0]
    [3, 6, 24] [4, 36] [4, 36] [3, 6, 24] (1) A1_1_1_3_6_24_B2_4_36_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_3_6_24_B2_4_28_check :
    checkAdeCase 8 2 2 7 4 12 1 2
      E7_tree [[3, 1, -1, 1, 1, -1, 1, -1], [-1, -3, -1, 1, 1, -1, 1, -1], [1, -1, 1, 3, -1, 1, -1, 1], [1, -1, 1, -1, 3, 1, -1, 1], [1, -1, 1, -1, -1, -3, -1, 1], [-1, 1, 3, 1, 1, -1, 1, -1], [1, -1, 1, -1, -1, 1, 3, 1], [-1, 1, -1, 1, 1, -1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, -1, 1], [-2, 0, 0, 0, 0, -2, 0, 0], [-1, 1, -1, -1, 1, 1, -1, 1], [-1, -1, -1, 1, -1, -1, -1, 1], [-1, 1, 1, -1, 1, -1, -1, 1]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 1, 0, -3, 0, 1, 1]
      [1, 0, 0, 0, 0, 0, 0, 1] [-1, 0, 1, 1, -1, -1, 0, 1]
      [1, 1, 0, -1, 0, 1, 1] [2, 0, 1, 1, 0, 1, 0, 1]
      [3, 6, 24] [4, 28] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.3.6.24_B2.4.28` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_3_6_24_B2_4_28 :
    let T := mkCycTriple [3, 6, 24] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 6, 24]) (cycProdZ [4, 28])
      (mkCycTriple_p_map [3, 6, 24] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 6, 24] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[3, 1, -1, 1, 1, -1, 1, -1], [-1, -3, -1, 1, 1, -1, 1, -1], [1, -1, 1, 3, -1, 1, -1, 1], [1, -1, 1, -1, 3, 1, -1, 1], [1, -1, 1, -1, -1, -3, -1, 1], [-1, 1, 3, 1, 1, -1, 1, -1], [1, -1, 1, -1, -1, 1, 3, 1], [-1, 1, -1, 1, 1, -1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, -1, 1], [-2, 0, 0, 0, 0, -2, 0, 0], [-1, 1, -1, -1, 1, 1, -1, 1], [-1, -1, -1, 1, -1, -1, -1, 1], [-1, 1, 1, -1, 1, -1, -1, 1]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 1, 0, -3, 0, 1, 1]
    [1, 0, 0, 0, 0, 0, 0, 1] [-1, 0, 1, 1, -1, -1, 0, 1]
    [1, 1, 0, -1, 0, 1, 1] [2, 0, 1, 1, 0, 1, 0, 1]
    [3, 6, 24] [4, 28] [4, 28] [3, 6, 24] (1) A1_1_1_3_6_24_B2_4_28_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_9_18_B2_4_28_check :
    checkAdeCase 8 2 2 7 4 9 1 2
      E7_tree [[3, 1, 1, 1, -1, -1, 1, -1], [-1, 1, 1, -3, -1, -1, 1, -1], [1, 3, -1, -1, 1, 1, -1, 1], [1, -1, 3, -1, 1, 1, -1, 1], [1, -1, -1, -1, 1, -3, -1, 1], [-1, 1, 1, 1, 3, -1, 1, -1], [1, -1, -1, -1, 1, 1, 3, 1], [-1, 1, 1, 1, -1, -1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1], [-1, 1, 1, 1, -1, -1, -1, 1], [0, 0, 0, 0, 0, 0, -2, 2]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, -2, 1, 2, -2, 1]
      [1, 0, 0, 0, 0, 0, 0, 1] [-1, 1, 0, -1, 1, 0, -1, 1]
      [1, 0, 0, 1, 0, 0, 1] [2, 1, 1, 0, 0, 0, 0, 1]
      [9, 18] [4, 28] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.9.18_B2.4.28` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_9_18_B2_4_28 :
    let T := mkCycTriple [9, 18] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [9, 18]) (cycProdZ [4, 28])
      (mkCycTriple_p_map [9, 18] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [9, 18] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[3, 1, 1, 1, -1, -1, 1, -1], [-1, 1, 1, -3, -1, -1, 1, -1], [1, 3, -1, -1, 1, 1, -1, 1], [1, -1, 3, -1, 1, 1, -1, 1], [1, -1, -1, -1, 1, -3, -1, 1], [-1, 1, 1, 1, 3, -1, 1, -1], [1, -1, -1, -1, 1, 1, 3, 1], [-1, 1, 1, 1, -1, -1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 0, 0, -2, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1], [-1, 1, 1, 1, -1, -1, -1, 1], [0, 0, 0, 0, 0, 0, -2, 2]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, -2, 1, 2, -2, 1]
    [1, 0, 0, 0, 0, 0, 0, 1] [-1, 1, 0, -1, 1, 0, -1, 1]
    [1, 0, 0, 1, 0, 0, 1] [2, 1, 1, 0, 0, 0, 0, 1]
    [9, 18] [4, 28] [4, 28] [9, 18] (1) A1_1_1_9_18_B2_4_28_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_9_18_B2_4_12_24_check :
    checkAdeCase 8 2 2 7 4 9 1 2
      E7_tree [[3, 1, 1, -1, 1, -1, 1, -1], [-1, 1, -3, -1, 1, -1, 1, -1], [1, 3, -1, 1, -1, 1, -1, 1], [1, -1, -1, 1, 3, 1, -1, 1], [1, -1, -1, 1, -1, -3, -1, 1], [-1, 1, 1, 3, 1, -1, 1, -1], [1, -1, -1, 1, -1, 1, 3, 1], [-1, 1, 1, -1, 1, -1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1], [-1, -1, 1, -1, -1, -1, -1, 1], [-1, -1, -1, -1, 1, -1, -1, 1], [-1, 1, -1, 1, 1, -1, -1, 1]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, -2, 3, -2, 0, 1]
      [1, 0, -1, 1, 1, -1, 0, 1] [-1, 1, 0, -1, 1, 0, -1, 1]
      [1, 0, 0, 1, 0, 0, 1] [2, 1, 0, 0, 1, 1, 0, 0]
      [9, 18] [4, 12, 24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.9.18_B2.4.12.24` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_9_18_B2_4_12_24 :
    let T := mkCycTriple [9, 18] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [9, 18]) (cycProdZ [4, 12, 24])
      (mkCycTriple_p_map [9, 18] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [9, 18] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[3, 1, 1, -1, 1, -1, 1, -1], [-1, 1, -3, -1, 1, -1, 1, -1], [1, 3, -1, 1, -1, 1, -1, 1], [1, -1, -1, 1, 3, 1, -1, 1], [1, -1, -1, 1, -1, -3, -1, 1], [-1, 1, 1, 3, 1, -1, 1, -1], [1, -1, -1, 1, -1, 1, 3, 1], [-1, 1, 1, -1, 1, -1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1], [-1, -1, 1, -1, -1, -1, -1, 1], [-1, -1, -1, -1, 1, -1, -1, 1], [-1, 1, -1, 1, 1, -1, -1, 1]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, -2, 3, -2, 0, 1]
    [1, 0, -1, 1, 1, -1, 0, 1] [-1, 1, 0, -1, 1, 0, -1, 1]
    [1, 0, 0, 1, 0, 0, 1] [2, 1, 0, 0, 1, 1, 0, 0]
    [9, 18] [4, 12, 24] [4, 12, 24] [9, 18] (1) A1_1_1_9_18_B2_4_12_24_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_9_18_B2_4_12_20_check :
    checkAdeCase 8 2 2 7 4 9 1 2
      E7_tree [[3, 1, -1, -1, 1, 1, 1, -1], [-1, -3, -1, -1, 1, 1, 1, -1], [1, -1, 1, 1, 3, -1, -1, 1], [1, -1, 1, 1, -1, 3, -1, 1], [1, -1, 1, -3, -1, -1, -1, 1], [-1, 1, 3, -1, 1, 1, 1, -1], [1, -1, 1, 1, -1, -1, 3, 1], [-1, 1, -1, -1, 1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, -1, 1], [-1, 1, -1, 1, 1, -1, -1, 1], [-1, -1, 1, -1, -1, -1, -1, 1], [-2, 0, 0, 0, 2, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, -2, 0, 1, -2, 0, 3]
      [1, -1, 1, 0, 0, 1, -1, 1] [-1, 1, 0, -1, 1, 0, -1, 1]
      [1, 0, 0, 1, 0, 0, 1] [2, 0, 1, 0, 1, 1, 0, 1]
      [9, 18] [4, 12, 20] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.9.18_B2.4.12.20` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_9_18_B2_4_12_20 :
    let T := mkCycTriple [9, 18] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [9, 18]) (cycProdZ [4, 12, 20])
      (mkCycTriple_p_map [9, 18] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [9, 18] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[3, 1, -1, -1, 1, 1, 1, -1], [-1, -3, -1, -1, 1, 1, 1, -1], [1, -1, 1, 1, 3, -1, -1, 1], [1, -1, 1, 1, -1, 3, -1, 1], [1, -1, 1, -3, -1, -1, -1, 1], [-1, 1, 3, -1, 1, 1, 1, -1], [1, -1, 1, 1, -1, -1, 3, 1], [-1, 1, -1, -1, 1, 1, 1, 3]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [-1, -1, -1, -1, -1, 1, -1, 1], [-1, 1, -1, 1, 1, -1, -1, 1], [-1, -1, 1, -1, -1, -1, -1, 1], [-2, 0, 0, 0, 2, 0, 0, 0], [-1, 1, 1, -1, -1, 1, -1, 1]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, -2, 0, 1, -2, 0, 3]
    [1, -1, 1, 0, 0, 1, -1, 1] [-1, 1, 0, -1, 1, 0, -1, 1]
    [1, 0, 0, 1, 0, 0, 1] [2, 0, 1, 0, 1, 1, 0, 1]
    [9, 18] [4, 12, 20] [4, 12, 20] [9, 18] (1) A1_1_1_9_18_B2_4_12_20_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_7_14_B2_4_36_check :
    checkAdeCase 8 2 2 7 4 7 1 2
      E7_tree [[2, 2, 2, 0, 2, 0, 0, 0], [-2, 2, -2, 0, 2, 0, 0, 0], [2, 2, -2, 0, -2, 0, 0, 0], [2, -2, -2, 0, 2, 0, 0, 0], [0, 0, 0, 2, 0, -2, 2, -2], [0, 0, 0, 2, 0, -2, -2, 2], [0, 0, 0, 2, 0, 2, 2, 2], [0, 0, 0, -2, 0, -2, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, 2, 0, -2, 0, 0, 0, 0], [1, 1, 1, -1, -1, -1, -1, 1], [1, -1, 1, -1, -1, 1, -1, 1], [0, -2, 0, 0, -2, 0, 0, 0]]
      [0, 0, 0, 0, 0, 2, -1, 1] [-1, 1, 1, -1, -1, 3, -1]
      [1, 1, 0, -1, -1, 0, 1, 1] [-1, 0, 0, 0, 0, 0, 0, 1]
      [1, 1, 1, 1, 1, 1, 1] [2, 1, 0, -1, -1, 0, 1, 2]
      [7, 14] [4, 36] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.7.14_B2.4.36` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_7_14_B2_4_36 :
    let T := mkCycTriple [7, 14] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7, 14]) (cycProdZ [4, 36])
      (mkCycTriple_p_map [7, 14] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7, 14] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[2, 2, 2, 0, 2, 0, 0, 0], [-2, 2, -2, 0, 2, 0, 0, 0], [2, 2, -2, 0, -2, 0, 0, 0], [2, -2, -2, 0, 2, 0, 0, 0], [0, 0, 0, 2, 0, -2, 2, -2], [0, 0, 0, 2, 0, -2, -2, 2], [0, 0, 0, 2, 0, 2, 2, 2], [0, 0, 0, -2, 0, -2, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 0, -2, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, 2, 0, -2, 0, 0, 0, 0], [1, 1, 1, -1, -1, -1, -1, 1], [1, -1, 1, -1, -1, 1, -1, 1], [0, -2, 0, 0, -2, 0, 0, 0]]
    [0, 0, 0, 0, 0, 2, -1, 1] [-1, 1, 1, -1, -1, 3, -1]
    [1, 1, 0, -1, -1, 0, 1, 1] [-1, 0, 0, 0, 0, 0, 0, 1]
    [1, 1, 1, 1, 1, 1, 1] [2, 1, 0, -1, -1, 0, 1, 2]
    [7, 14] [4, 36] [4, 36] [7, 14] (1) A1_1_1_7_14_B2_4_36_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_7_14_B2_4_12_24_check :
    checkAdeCase 8 2 2 7 4 7 1 2
      E7_tree [[1, 3, 1, 1, -1, -1, 1, -1], [-3, -1, 1, 1, -1, -1, 1, -1], [1, -1, 1, 1, 3, -1, 1, -1], [1, -1, 1, 1, -1, 3, 1, -1], [1, -1, 1, -3, -1, -1, 1, -1], [-1, 1, 3, -1, 1, 1, -1, 1], [1, -1, 1, 1, -1, -1, 1, 3], [-1, 1, -1, -1, 1, 1, 3, 1]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, -1, 1, -1, 1], [0, -2, -2, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, -2, 0, 0], [0, 2, 0, -2, 0, 0, 0, 0], [1, -1, -1, -1, 1, 1, -1, 1]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 1, 1, -1, -1, -1, 1]
      [1, 0, -1, 1, 1, -1, 0, 1] [-1, 0, 0, 0, 0, 0, 0, 1]
      [1, 1, 1, 1, 1, 1, 1] [2, 0, -1, 1, 1, -1, 0, 2]
      [7, 14] [4, 12, 24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.7.14_B2.4.12.24` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_7_14_B2_4_12_24 :
    let T := mkCycTriple [7, 14] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7, 14]) (cycProdZ [4, 12, 24])
      (mkCycTriple_p_map [7, 14] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7, 14] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[1, 3, 1, 1, -1, -1, 1, -1], [-3, -1, 1, 1, -1, -1, 1, -1], [1, -1, 1, 1, 3, -1, 1, -1], [1, -1, 1, 1, -1, 3, 1, -1], [1, -1, 1, -3, -1, -1, 1, -1], [-1, 1, 3, -1, 1, 1, -1, 1], [1, -1, 1, 1, -1, -1, 1, 3], [-1, 1, -1, -1, 1, 1, 3, 1]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, -1, 1, -1, 1], [0, -2, -2, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0, -2, 0, 0], [0, 2, 0, -2, 0, 0, 0, 0], [1, -1, -1, -1, 1, 1, -1, 1]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 1, 1, -1, -1, -1, 1]
    [1, 0, -1, 1, 1, -1, 0, 1] [-1, 0, 0, 0, 0, 0, 0, 1]
    [1, 1, 1, 1, 1, 1, 1] [2, 0, -1, 1, 1, -1, 0, 2]
    [7, 14] [4, 12, 24] [4, 12, 24] [7, 14] (1) A1_1_1_7_14_B2_4_12_24_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_7_14_B2_4_12_20_check :
    checkAdeCase 8 2 2 7 4 7 1 2
      E7_tree [[2, -2, 2, 0, 0, 2, 0, 0], [-2, -2, -2, 0, 0, 2, 0, 0], [2, 2, -2, 0, 0, 2, 0, 0], [2, -2, -2, 0, 0, -2, 0, 0], [0, 0, 0, 2, 2, 0, 2, -2], [0, 0, 0, 2, 2, 0, -2, 2], [0, 0, 0, 2, -2, 0, 2, 2], [0, 0, 0, -2, 2, 0, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [-2, 0, 2, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, 1, 1, 1, -1, -1, -1, 1], [-1, -1, -1, -1, -1, 1, 1, -1], [0, 2, 0, 0, 0, -2, 0, 0]]
      [0, 0, 0, 0, 0, 2, -1, 1] [-1, 1, 1, 1, 1, -1, -3]
      [1, -1, 1, 0, 0, 1, -1, 1] [-1, 0, 0, 0, 0, 0, 0, 1]
      [1, 1, 1, 1, 1, 1, 1] [2, -1, 1, 0, 0, 1, -1, 2]
      [7, 14] [4, 12, 20] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.7.14_B2.4.12.20` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_7_14_B2_4_12_20 :
    let T := mkCycTriple [7, 14] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [7, 14]) (cycProdZ [4, 12, 20])
      (mkCycTriple_p_map [7, 14] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [7, 14] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[2, -2, 2, 0, 0, 2, 0, 0], [-2, -2, -2, 0, 0, 2, 0, 0], [2, 2, -2, 0, 0, 2, 0, 0], [2, -2, -2, 0, 0, -2, 0, 0], [0, 0, 0, 2, 2, 0, 2, -2], [0, 0, 0, 2, 2, 0, -2, 2], [0, 0, 0, 2, -2, 0, 2, 2], [0, 0, 0, -2, 2, 0, 2, 2]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [-2, 0, 2, 0, 0, 0, 0, 0], [0, 0, -2, -2, 0, 0, 0, 0], [-1, 1, 1, 1, -1, -1, -1, 1], [-1, -1, -1, -1, -1, 1, 1, -1], [0, 2, 0, 0, 0, -2, 0, 0]]
    [0, 0, 0, 0, 0, 2, -1, 1] [-1, 1, 1, 1, 1, -1, -3]
    [1, -1, 1, 0, 0, 1, -1, 1] [-1, 0, 0, 0, 0, 0, 0, 1]
    [1, 1, 1, 1, 1, 1, 1] [2, -1, 1, 0, 0, 1, -1, 2]
    [7, 14] [4, 12, 20] [4, 12, 20] [7, 14] (1) A1_1_1_7_14_B2_4_12_20_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_3_5_6_10_B2_4_36_check :
    checkAdeCase 8 2 2 7 4 15 1 2
      E7_tree [[1, 3, 1, -1, -1, 1, 1, -1], [-3, -1, 1, -1, -1, 1, 1, -1], [1, -1, 1, 3, -1, 1, 1, -1], [1, -1, 1, -1, 3, 1, 1, -1], [1, -1, 1, -1, -1, -3, 1, -1], [-1, 1, 3, 1, 1, -1, -1, 1], [1, -1, 1, -1, -1, 1, 1, 3], [-1, 1, -1, 1, 1, -1, 3, 1]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, -1, 1, -1, 1], [1, -1, -1, -1, -1, -1, 1, -1], [0, 0, 0, 0, 2, -2, 0, 0], [-1, -1, -1, 1, 1, 1, -1, 1], [-2, 0, 0, 0, -2, 0, 0, 0]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, 1, -1, -1, 0, -1]
      [1, 1, 0, -1, -1, 0, 1, 1] [-1, -1, -1, 0, 0, 1, 1, 1]
      [1, 2, 3, 3, 3, 2, 1] [2, 0, -1, 0, 0, 1, 1, -1]
      [3, 5, 6, 10] [4, 36] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.3.5.6.10_B2.4.36` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_3_5_6_10_B2_4_36 :
    let T := mkCycTriple [3, 5, 6, 10] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5, 6, 10]) (cycProdZ [4, 36])
      (mkCycTriple_p_map [3, 5, 6, 10] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 5, 6, 10] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[1, 3, 1, -1, -1, 1, 1, -1], [-3, -1, 1, -1, -1, 1, 1, -1], [1, -1, 1, 3, -1, 1, 1, -1], [1, -1, 1, -1, 3, 1, 1, -1], [1, -1, 1, -1, -1, -3, 1, -1], [-1, 1, 3, 1, 1, -1, -1, 1], [1, -1, 1, -1, -1, 1, 1, 3], [-1, 1, -1, 1, 1, -1, 3, 1]] [[-2, -2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [1, 1, -1, -1, -1, 1, -1, 1], [1, -1, -1, -1, -1, -1, 1, -1], [0, 0, 0, 0, 2, -2, 0, 0], [-1, -1, -1, 1, 1, 1, -1, 1], [-2, 0, 0, 0, -2, 0, 0, 0]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, 1, -1, -1, 0, -1]
    [1, 1, 0, -1, -1, 0, 1, 1] [-1, -1, -1, 0, 0, 1, 1, 1]
    [1, 2, 3, 3, 3, 2, 1] [2, 0, -1, 0, 0, 1, 1, -1]
    [3, 5, 6, 10] [4, 36] [4, 36] [3, 5, 6, 10] (1) A1_1_1_3_5_6_10_B2_4_36_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_3_5_6_10_B2_4_28_check :
    checkAdeCase 8 2 2 7 4 15 1 2
      E7_tree [[1, -1, -1, 3, 1, 1, 1, -1], [-3, -1, -1, -1, 1, 1, 1, -1], [1, 3, -1, -1, 1, 1, 1, -1], [1, -1, 3, -1, 1, 1, 1, -1], [1, -1, -1, -1, 1, -3, 1, -1], [-1, 1, 1, 1, 3, -1, -1, 1], [1, -1, -1, -1, 1, 1, 1, 3], [-1, 1, 1, 1, -1, -1, 3, 1]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [-2, 0, 0, 2, 0, 0, 0, 0], [1, 1, -1, -1, -1, 1, -1, 1], [-1, -1, 1, -1, -1, -1, 1, -1], [-1, 1, -1, 1, 1, -1, -1, 1]]
      [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, 1, 1, 1, -2, -1]
      [1, 0, 0, 0, 0, 0, 0, 1] [-1, -1, -1, 0, 0, 1, 1, 1]
      [1, 2, 3, 3, 3, 2, 1] [2, -1, 0, 1, -1, 1, 0, 0]
      [3, 5, 6, 10] [4, 28] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.3.5.6.10_B2.4.28` (`E7^2`, `n = 15`). -/
theorem ade_thin_A1_1_1_3_5_6_10_B2_4_28 :
    let T := mkCycTriple [3, 5, 6, 10] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5, 6, 10]) (cycProdZ [4, 28])
      (mkCycTriple_p_map [3, 5, 6, 10] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 5, 6, 10] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    E7_tree E7_simple E7_highest E7_weyl E7_words E7_wordH E7_ok
    [[1, -1, -1, 3, 1, 1, 1, -1], [-3, -1, -1, -1, 1, 1, 1, -1], [1, 3, -1, -1, 1, 1, 1, -1], [1, -1, 3, -1, 1, 1, 1, -1], [1, -1, -1, -1, 1, -3, 1, -1], [-1, 1, 1, 1, 3, -1, -1, 1], [1, -1, -1, -1, 1, 1, 1, 3], [-1, 1, 1, 1, -1, -1, 3, 1]] [[-2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [-2, 0, 0, 2, 0, 0, 0, 0], [1, 1, -1, -1, -1, 1, -1, 1], [-1, -1, 1, -1, -1, -1, 1, -1], [-1, 1, -1, 1, 1, -1, -1, 1]]
    [0, 0, 0, 0, 0, 2, -1, 1] [1, 0, 1, 1, 1, -2, -1]
    [1, 0, 0, 0, 0, 0, 0, 1] [-1, -1, -1, 0, 0, 1, 1, 1]
    [1, 2, 3, 3, 3, 2, 1] [2, -1, 0, 1, -1, 1, 0, 0]
    [3, 5, 6, 10] [4, 28] [4, 28] [3, 5, 6, 10] (1) A1_1_1_3_5_6_10_B2_4_28_check
    15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_12_B2_20_check :
    checkAdeCase 5 1 2 4 5 6 5 5
      A4_tree [[2, 2, 2, -3, 2], [2, 2, 2, 2, -3], [2, -3, 2, 2, 2], [-3, 2, 2, 2, 2], [2, 2, -3, 2, 2]] [[-1, 0, 0, 0, 1], [0, -1, 0, 1, 0], [-1, 0, 1, 0, 0], [0, 0, 0, 1, -1]]
      [3, 3, -2, -2, -2] [-1, -3, -2, 1]
      [1, -1, 1, -1, 1] [-1, 1, 0, -1, 1]
      [1, 0, 0, 1] [2, 0, 1, -1, 1]
      [4, 12] [20] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.12_B2.20` (`A4^2`, `n = 9`). -/
theorem ade_thin_A1_1_1_4_12_B2_20 :
    let T := mkCycTriple [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [20])
      (mkCycTriple_p_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    A4_tree A4_simple A4_highest A4_weyl A4_words A4_wordH A4_ok
    [[2, 2, 2, -3, 2], [2, 2, 2, 2, -3], [2, -3, 2, 2, 2], [-3, 2, 2, 2, 2], [2, 2, -3, 2, 2]] [[-1, 0, 0, 0, 1], [0, -1, 0, 1, 0], [-1, 0, 1, 0, 0], [0, 0, 0, 1, -1]]
    [3, 3, -2, -2, -2] [-1, -3, -2, 1]
    [1, -1, 1, -1, 1] [-1, 1, 0, -1, 1]
    [1, 0, 0, 1] [2, 0, 1, -1, 1]
    [4, 12] [20] [20] [4, 12] (1) A1_1_1_4_12_B2_20_check
    9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_8_B2_20_check :
    checkAdeCase 5 1 2 4 5 4 5 5
      A4_tree [[2, 2, -3, 2, 2], [2, 2, 2, -3, 2], [2, -3, 2, 2, 2], [-3, 2, 2, 2, 2], [2, 2, 2, 2, -3]] [[-1, 0, 0, 0, 1], [0, 0, 0, 1, -1], [0, -1, 0, 0, 1], [0, 0, 1, 0, -1]]
      [3, 3, -2, -2, -2] [-3, -2, -3, -2]
      [1, -1, 1, -1, 1] [-1, 0, 0, 0, 1]
      [1, 1, 1, 1] [2, -1, 1, -1, 2]
      [4, 8] [20] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.8_B2.20` (`A4^2`, `n = 9`). -/
theorem ade_thin_A1_1_1_4_8_B2_20 :
    let T := mkCycTriple [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [20])
      (mkCycTriple_p_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inl rfl)
    A4_tree A4_simple A4_highest A4_weyl A4_words A4_wordH A4_ok
    [[2, 2, -3, 2, 2], [2, 2, 2, -3, 2], [2, -3, 2, 2, 2], [-3, 2, 2, 2, 2], [2, 2, 2, 2, -3]] [[-1, 0, 0, 0, 1], [0, 0, 0, 1, -1], [0, -1, 0, 0, 1], [0, 0, 1, 0, -1]]
    [3, 3, -2, -2, -2] [-3, -2, -3, -2]
    [1, -1, 1, -1, 1] [-1, 0, 0, 0, 1]
    [1, 1, 1, 1] [2, -1, 1, -1, 2]
    [4, 8] [20] [20] [4, 8] (1) A1_1_1_4_8_B2_20_check
    9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


private theorem A1_1_1_4_8_B2_24_check :
    checkAdeCase 3 1 4 2 3 2 3 3
      A2_tree [[2, -1, 2], [-1, 2, 2], [2, 2, -1]] [[-1, 0, 1], [0, 1, -1]]
      [2, -1, -1] [-2, -1]
      [1, -1, 1] [-1, 0, 1]
      [1, 1] [2, -1, 2]
      [4, 8] [24] (1) = true := by
  decide +kernel

/-- Unconditional universal ADE star-witness thinness for `A1.1.1.4.8_B2.24` (`A2^4`, `n = 9`). -/
theorem ade_thin_A1_1_1_4_8_B2_24 :
    let T := mkCycTriple [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [24])
      (mkCycTriple_p_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  even_dilated_ade_thin (Or.inr rfl)
    A2_tree A2_simple A2_highest A2_weyl A2_words A2_wordH A2_ok
    [[2, -1, 2], [-1, 2, 2], [2, 2, -1]] [[-1, 0, 1], [0, 1, -1]]
    [2, -1, -1] [-2, -1]
    [1, -1, 1] [-1, 0, 1]
    [1, 1] [2, -1, 2]
    [4, 8] [24] [24] [4, 8] (1) A1_1_1_4_8_B2_24_check
    9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)


/-- **Proposition 8.7(i) (`prop:star-witnesses`)** (unconditional):
All 20 doubled `E_6` (`n = 13`, 10 classes) and doubled `E_7` (`n = 15`, 10 classes) Lorentzian
hypergeometric groups are Lorentzian, Zariski dense, and thin via universal ADE minuscule star
witnesses (`R²(E_6^2) = 8/3 > 2`, `R²(E_7^2) = 3 > 2`). -/
theorem star_witness_doubled_E6_E7 :
    (let T := mkCycTriple [4, 20] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 20]) (cycProdZ [36]) (mkCycTriple_p_map [4, 20] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 20] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 20] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 20]) (cycProdZ [12, 24]) (mkCycTriple_p_map [4, 20] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 20] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 16] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [36]) (mkCycTriple_p_map [4, 16] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 16] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 16] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [12, 24]) (mkCycTriple_p_map [4, 16] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 16] [12, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 16] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [3, 6, 24]) (mkCycTriple_p_map [4, 16] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 16] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 16] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 16]) (cycProdZ [9, 18]) (mkCycTriple_p_map [4, 16] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 16] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 8, 12] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8, 12]) (cycProdZ [9, 18]) (mkCycTriple_p_map [4, 8, 12] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 8, 12] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 5, 10] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 10]) (cycProdZ [3, 6, 24]) (mkCycTriple_p_map [4, 5, 10] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 5, 10] [3, 6, 24] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 5, 10] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 5, 10]) (cycProdZ [9, 18]) (mkCycTriple_p_map [4, 5, 10] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 5, 10] [9, 18] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [3, 4, 6, 8] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 4, 6, 8]) (cycProdZ [36]) (mkCycTriple_p_map [3, 4, 6, 8] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [3, 4, 6, 8] [36] 13 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [3, 6, 24] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 6, 24]) (cycProdZ [4, 36]) (mkCycTriple_p_map [3, 6, 24] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [3, 6, 24] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [3, 6, 24] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 6, 24]) (cycProdZ [4, 28]) (mkCycTriple_p_map [3, 6, 24] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [3, 6, 24] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [9, 18] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [9, 18]) (cycProdZ [4, 28]) (mkCycTriple_p_map [9, 18] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [9, 18] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [9, 18] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [9, 18]) (cycProdZ [4, 12, 24]) (mkCycTriple_p_map [9, 18] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [9, 18] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [9, 18] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [9, 18]) (cycProdZ [4, 12, 20]) (mkCycTriple_p_map [9, 18] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [9, 18] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [7, 14] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7, 14]) (cycProdZ [4, 36]) (mkCycTriple_p_map [7, 14] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [7, 14] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [7, 14] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7, 14]) (cycProdZ [4, 12, 24]) (mkCycTriple_p_map [7, 14] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [7, 14] [4, 12, 24] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [7, 14] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7, 14]) (cycProdZ [4, 12, 20]) (mkCycTriple_p_map [7, 14] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [7, 14] [4, 12, 20] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [3, 5, 6, 10] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5, 6, 10]) (cycProdZ [4, 36]) (mkCycTriple_p_map [3, 5, 6, 10] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [3, 5, 6, 10] [4, 36] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [3, 5, 6, 10] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5, 6, 10]) (cycProdZ [4, 28]) (mkCycTriple_p_map [3, 5, 6, 10] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [3, 5, 6, 10] [4, 28] 15 (by decide) (by decide) (by decide) (by decide) (by decide))) :=
  ⟨ade_thin_A1_1_1_4_20_B2_36, ade_thin_A1_1_1_4_20_B2_12_24, ade_thin_A1_1_1_4_16_B2_36, ade_thin_A1_1_1_4_16_B2_12_24, ade_thin_A1_1_1_4_16_B2_3_6_24, ade_thin_A1_1_1_4_16_B2_9_18, ade_thin_A1_1_1_4_8_12_B2_9_18, ade_thin_A1_1_1_4_5_10_B2_3_6_24, ade_thin_A1_1_1_4_5_10_B2_9_18, ade_thin_A1_1_1_3_4_6_8_B2_36, ade_thin_A1_1_1_3_6_24_B2_4_36, ade_thin_A1_1_1_3_6_24_B2_4_28, ade_thin_A1_1_1_9_18_B2_4_28, ade_thin_A1_1_1_9_18_B2_4_12_24, ade_thin_A1_1_1_9_18_B2_4_12_20, ade_thin_A1_1_1_7_14_B2_4_36, ade_thin_A1_1_1_7_14_B2_4_12_24, ade_thin_A1_1_1_7_14_B2_4_12_20, ade_thin_A1_1_1_3_5_6_10_B2_4_36, ade_thin_A1_1_1_3_5_6_10_B2_4_28⟩

/-- **Proposition 8.7(ii) (`prop:star-witnesses`)** (unconditional):
The three generic degree-9 classes `A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.20` (`A_4^2`, `R² = 12/5 > 2`), and `A1.1.1.4.8_B2.24`
(`A_2^4`, `R² = 8/3 > 2`) are Lorentzian, Zariski dense, and thin directly in the universal ADE
root-system model. -/
theorem star_witness_generic_deg9 :
    (let T := mkCycTriple [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [20]) (mkCycTriple_p_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [20]) (mkCycTriple_p_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    (let T := mkCycTriple [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide); T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [24]) (mkCycTriple_p_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) (mkCycTriple_q_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) :=
  ⟨ade_thin_A1_1_1_4_12_B2_20, ade_thin_A1_1_1_4_8_B2_20, ade_thin_A1_1_1_4_8_B2_24⟩

/-- **Proposition 8.7(iii) (`prop:star-witnesses`)** (unconditional):
Re-export of the 5 named low-rank star-witness groups `M_3(5, 7)`, `M_3(7, 9)`, `N_3(4, 8, 9)`,
`N_2(2, 4, 9)`, and `N_2(1, 2, 9)` from `HGM.Lorentzian.LowRankStars`. -/
def star_witness_low_rank_stars := HGM.Lorentzian.proposition_5_6_low_rank_stars

end HGM.Lorentzian.UniversalADECases
