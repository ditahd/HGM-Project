import HGM.Lorentzian.IntrinsicADE.CompanionADE
import HGM.Lorentzian.UniversalADE.UniformADEEngineData
import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar

/-!
# Intrinsic Coxeter Star & Corollary 8.4 (`cor:star-witness`) on `RationalCore.Model`

This module wires the intrinsic `RationalCore.Model` (Proposition 8.1 and Theorem 8.2) directly
to `UniversalADE.RootSystemData` / `CoxeterStarData` (`CoxeterTits` + `CollarThinness`), establishing
**Corollary 8.4 (`cor:star-witness`)** directly on the intrinsic Euclidean orbit space `M.space`:

1. `CartanRootData m K`: pure integer root-system package on `(Fin m → ℤ, BZ K)` constructed
   uniformly for every irreducible simply-laced ADE Cartan matrix `IsADECartan m K` with `m ≥ 2`
   (`A_m` for `m ≥ 2`, `D_m` for `m ≥ 4`, `E_6`, `E_7`, `E_8`).
2. `Model.exists_coxeterStarData`: for EVERY `M : RationalCore.Model D b a` with
   `ADEDecomposition D b a M.form` (including `A_1^ℓ` when `m = 1` as well as every `m ≥ 2` ADE
   type), constructs an unconditional `cs : CoxeterStarData D.m` directly in `M.space` whose
   open star cone `cs.C_star` matches the intrinsic alcove star
   `M.alcoveStar = {y | ∀ α ∈ M.realRoots, |⟨y, α⟩| ≤ 1}`, whose reflection group `cs.Δ` contains
   every root translation `transHatR α` (`α ∈ M.realRoots`) and the hemisphere reflection
   `ADE.sphere D.m`, and which is normalized by every root-preserving orthogonal symmetry.
3. **Corollary 8.4 (`Model.intrinsic_vertical`, `Model.intrinsic_hemisphere`,
   `Model.intrinsic_star_witness`)**: for any odd-degree (`n ≥ 5`) integral Lorentzian triple `T`
   realized by `M : RationalCore.Model D (firstCore r) a`, if the intrinsic `(n - 2)`-dimensional
   transverse subspace `T_M` (`S` when `1 ∈ spec R`, `S ∩ z₀^⊥` when `1 ∉ spec R`) contains any
   star witness `y ∈ T_M ∩ M.alcoveStar` with `‖y‖² > 2`, then `T` is Lorentzian, Zariski dense,
   and thin.
-/

noncomputable section

namespace HGM.Lorentzian.IntrinsicCoxeterStar

open Polynomial Matrix Finset
open HGM.Core.RootLatticeADE HGM.Core.CoxeterTits
open HGM.Lorentzian HGM.Lorentzian.RationalCore
open HGM.Lorentzian.Classification HGM.Lorentzian.ClassificationBridge HGM.Lorentzian.McKeeSmyth
open HGM.Lorentzian.UniversalADE HGM.Lorentzian.UniversalADECases
open HGM.Lorentzian.UniformADEEngineData
open scoped BigOperators

/-! ### 1. Pure integer Cartan root-system package `CartanRootData` (`m ≥ 2`) -/

/-- Integer simple reflection `s_i(v) = v - BZ K v (e_i) • e_i` in Cartan coordinates. -/
def cartanRefl {m : ℕ} (K : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) (v : Fin m → ℤ) : Fin m → ℤ :=
  v - BZ K v (Pi.single i 1) • Pi.single i 1

/-- Apply a word of simple reflections (rightmost-first) in Cartan coordinates. -/
def applyCartanWord {m : ℕ} (K : Matrix (Fin m) (Fin m) ℤ) (w : List (Fin m)) (v : Fin m → ℤ) :
    Fin m → ℤ :=
  w.foldr (cartanRefl K) v

theorem applyCartanWord_nil {m : ℕ} (K : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) :
    applyCartanWord K [] v = v := rfl

theorem applyCartanWord_cons {m : ℕ} (K : Matrix (Fin m) (Fin m) ℤ) (i : Fin m)
    (w : List (Fin m)) (v : Fin m → ℤ) :
    applyCartanWord K (i :: w) v = cartanRefl K i (applyCartanWord K w v) := rfl

theorem applyCartanWord_append {m : ℕ} (K : Matrix (Fin m) (Fin m) ℤ) (w₁ w₂ : List (Fin m))
    (v : Fin m → ℤ) :
    applyCartanWord K (w₁ ++ w₂) v = applyCartanWord K w₁ (applyCartanWord K w₂ v) := by
  induction w₁ with
  | nil => rfl
  | cons i ws ih => simp [applyCartanWord]

theorem cartanRefl_invol {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ} (hdiag : ∀ i, K i i = 2)
    (i : Fin m) (v : Fin m → ℤ) :
    cartanRefl K i (cartanRefl K i v) = v := by
  simp only [cartanRefl, BZ_sub_left, BZ_smul_left, BZ_single_single, hdiag i]
  ext k; simp; ring

theorem applyCartanWord_reverse_cancel {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hdiag : ∀ i, K i i = 2) (w : List (Fin m)) (v : Fin m → ℤ) :
    applyCartanWord K w.reverse (applyCartanWord K w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons i ws ih =>
    rw [List.reverse_cons, applyCartanWord_append, applyCartanWord_cons,
      applyCartanWord_cons, applyCartanWord_nil, cartanRefl_invol hdiag, ih]

/-- Pure integer root-system data for an irreducible simply-laced Cartan matrix `K` (`m ≥ 2`). -/
structure CartanRootData (m : ℕ) (K : Matrix (Fin m) (Fin m) ℤ) where
  K_symm : K.transpose = K
  K_diag : ∀ i, K i i = 2
  K_off : ∀ i j, i ≠ j → K i j = 0 ∨ K i j = -1
  K_pos : ∀ v : Fin m → ℤ, v ≠ 0 → 0 < BZ K v v
  highest : Fin m → ℤ
  highest_norm : BZ K highest highest = 2
  simple_highest : ∀ i, BZ K (Pi.single i 1) highest = 0 ∨ BZ K (Pi.single i 1) highest = 1
  weyl : Fin m → ℝ
  weyl_pos : ∀ i, 0 < ∑ j : Fin m, weyl j * (K j i : ℝ)
  orbit_simple : ∀ α : Fin m → ℤ, BZ K α α = 2 →
    ∃ (w : List (Fin m)) (i : Fin m), applyCartanWord K w (Pi.single i 1) = α
  orbit_highest : ∀ α : Fin m → ℤ, BZ K α α = 2 →
    ∃ w : List (Fin m), applyCartanWord K w highest = α

theorem CartanRootData.BZ_even {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (C : CartanRootData m K) (v : Fin m → ℤ) : Even (BZ K v v) := by
  obtain ⟨n, hn⟩ := BZ_even_of_diag_two C.K_symm C.K_diag v
  exact ⟨n, hn⟩

theorem CartanRootData.BZ_ge_two_of_ne_zero {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (C : CartanRootData m K) {v : Fin m → ℤ} (hv : v ≠ 0) : 2 ≤ BZ K v v := by
  have hpos := C.K_pos v hv
  obtain ⟨k, hk⟩ := C.BZ_even v
  omega

/-! ### 2. `CartanRootData` for `A_m` (`m ≥ 2`) and `D_m` (`m ≥ 4`) -/

private theorem stdDot_self_pos {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) : 0 < stdDot x x := by
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra! hall; apply hx; ext i; exact hall i
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩

private theorem stdDot_eq_two_exists {d : ℕ} {x : Fin d → ℤ} (hx : stdDot x x = 2) :
    ∃ (i j : Fin d), i ≠ j ∧ (x i = 1 ∨ x i = -1) ∧ (x j = 1 ∨ x j = -1) ∧
      ∀ k : Fin d, k ≠ i → k ≠ j → x k = 0 := by
  have hsq : ∀ k : Fin d, x k * x k ≤ 2 := fun k => by
    have hle : x k * x k ≤ ∑ t : Fin d, x t * x t :=
      Finset.single_le_sum (fun t _ => mul_self_nonneg (x t)) (Finset.mem_univ k)
    change ∑ t : Fin d, x t * x t = 2 at hx
    linarith
  have hval : ∀ k : Fin d, x k = 0 ∨ x k = 1 ∨ x k = -1 := fun k => by
    have := hsq k
    have h1 : x k ≤ 1 := by nlinarith
    have h2 : -1 ≤ x k := by nlinarith
    omega
  have hcard : (Finset.univ.filter fun k : Fin d => x k ≠ 0).card = 2 := by
    have hsum : ∑ k : Fin d, x k * x k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => x k ≠ 0), (1 : ℤ) := by
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin d => x k ≠ 0)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hne : x k ≠ 0 := (Finset.mem_filter.mp hk).2
        rcases hval k with h | h | h
        · exact (hne h).elim
        · rw [h]; norm_num
        · rw [h]; norm_num
      · intro k _ hne; exact fun h0 => hne (by simp [h0])
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    change ∑ k : Fin d, x k * x k = 2 at hx
    omega
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.mp hcard
  have hi_mem : i ∈ Finset.univ.filter (fun k : Fin d => x k ≠ 0) := by rw [hset]; simp
  have hj_mem : j ∈ Finset.univ.filter (fun k : Fin d => x k ≠ 0) := by rw [hset]; simp
  have hi : x i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  have hj : x j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
  refine ⟨i, j, hij, ?_, ?_, ?_⟩
  · rcases hval i with h | h | h; exact (hi h).elim; exact Or.inl h; exact Or.inr h
  · rcases hval j with h | h | h; exact (hj h).elim; exact Or.inl h; exact Or.inr h
  · intro k hki hkj
    by_contra hk
    have hm : k ∈ ({i, j} : Finset (Fin d)) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    simp [hki, hkj] at hm

/-- Adjacent-swap action on `Fin (m + 1) → ℤ`: `swapAdj i` swaps coordinates `i` and `i + 1`. -/
private def swapAdj {m : ℕ} (i : Fin m) (x : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  fun k => x (Equiv.swap i.castSucc i.succ k)

private theorem AM_root_basis_dot (m : ℕ) (u v : Fin m → ℤ) :
    stdDot (AM_root_basis m u).val (AM_root_basis m v).val = BZ (aCartan m) u v := by
  have hexp : ∀ x : Fin m → ℤ, x = ∑ i : Fin m, x i • Pi.single i (1 : ℤ) := fun x => by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hexp u, hexp v]
  conv_rhs => rw [hexp u, hexp v]
  simp only [map_sum, Submodule.coe_sum, stdDot_sum_left, BZ_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stdDot_sum_right, BZ_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, Submodule.coe_smul, stdDot_smul_left, stdDot_smul_right,
    BZ_smul_left, BZ_smul_right, AM_root_basis_single, AM_root_dot, BZ_single_single, aCartan]

private theorem AM_root_basis_cartanRefl (m : ℕ) (i : Fin m) (u : Fin m → ℤ) :
    (AM_root_basis m (cartanRefl (aCartan m) i u)).val =
      swapAdj i (AM_root_basis m u).val := by
  have h1 : (AM_root_basis m (cartanRefl (aCartan m) i u)).val =
      (AM_root_basis m u).val - stdDot (AM_root_basis m u).val (AM_root m i).val • (AM_root m i).val := by
    simp only [cartanRefl, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul,
      AM_root_basis_single, ← AM_root_basis_dot, AM_root_basis_single]
  rw [h1]
  have hdot : stdDot (AM_root_basis m u).val (AM_root m i).val =
      (AM_root_basis m u).val i.castSucc - (AM_root_basis m u).val i.succ := by
    simp only [stdDot, AM_root, Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdot]
  ext k
  simp only [swapAdj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, AM_root, Pi.single_apply]
  by_cases h1k : k = i.castSucc
  · subst h1k
    have hne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [hne]
  · by_cases h2k : k = i.succ
    · subst h2k
      have hne : i.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      simp [hne]
    · simp [h1k, h2k, Equiv.swap_apply_of_ne_of_ne h1k h2k]

/-- Word of adjacent swaps in `Fin m` sending `a` to `b` via `swapAdj` (in fact swapping `a` and `b`). -/
private theorem exists_adjSwap_word_swap {m : ℕ} (a b : Fin (m + 1)) :
    ∃ w : List (Fin m), ∀ x : Fin (m + 1) → ℤ,
      w.foldr swapAdj x = fun k => x (Equiv.swap a b k) := by
  suffices h : ∀ d : ℕ, ∀ a b : Fin (m + 1), a.val ≤ b.val → b.val - a.val = d →
      ∃ w : List (Fin m), ∀ x : Fin (m + 1) → ℤ,
        w.foldr swapAdj x = fun k => x (Equiv.swap a b k) by
    rcases le_total a.val b.val with hab | hba
    · exact h (b.val - a.val) a b hab rfl
    · obtain ⟨w, hw⟩ := h (a.val - b.val) b a hba rfl
      exact ⟨w, fun x => by rw [hw x]; ext k; rw [Equiv.swap_comm]⟩
  intro d
  induction d with
  | zero =>
    intro a b hab hd
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨[], fun x => by ext k; simp⟩
  | succ d ih =>
    intro a b hab hd
    by_cases hd0 : d = 0
    · subst hd0
      let i : Fin m := ⟨a.val, by omega⟩
      have hia : i.castSucc = a := Fin.ext rfl
      have hib : i.succ = b := Fin.ext (by dsimp [i]; omega)
      exact ⟨[i], fun x => by ext k; simp only [List.foldr_cons, List.foldr_nil, swapAdj, hia, hib]⟩
    · let b' : Fin (m + 1) := ⟨b.val - 1, by omega⟩
      let j : Fin m := ⟨b.val - 1, by omega⟩
      have hjb' : j.castSucc = b' := Fin.ext rfl
      have hjb : j.succ = b := Fin.ext (by dsimp [j]; omega)
      obtain ⟨w', hw'⟩ := ih a b' (by dsimp [b']; omega) (by dsimp [b']; omega)
      refine ⟨[j] ++ w' ++ [j], fun x => ?_⟩
      simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, hw']
      ext k
      simp only [swapAdj, hjb', hjb]
      have hab' : a ≠ b' := fun h => by have := congrArg Fin.val h; dsimp [b'] at this; omega
      have hab_ne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
      have hbb' : b' ≠ b := fun h => by have := congrArg Fin.val h; dsimp [b'] at this; omega
      congr 1
      by_cases hk1 : k = a
      · rw [hk1, Equiv.swap_apply_of_ne_of_ne hab' hab_ne, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hk2 : k = b
        · rw [hk2, Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hab' hab_ne, Equiv.swap_apply_right]
        · by_cases hk3 : k = b'
          · rw [hk3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab_ne.symm hbb'.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab'.symm hbb']
          · rw [Equiv.swap_apply_of_ne_of_ne hk3 hk2,
              Equiv.swap_apply_of_ne_of_ne hk1 hk3,
              Equiv.swap_apply_of_ne_of_ne hk3 hk2,
              Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Any `A_m` root `e_a - e_b` (`a ≠ b`) is in the `S_{m+1}`-orbit of `e_p - e_q` (`p ≠ q`). -/
private theorem exists_adjSwap_word_root {m : ℕ} (p q a b : Fin (m + 1)) (hpq : p ≠ q) (hab : a ≠ b) :
    ∃ w : List (Fin m), w.foldr swapAdj (Pi.single p (1 : ℤ) - Pi.single q 1) =
      Pi.single a (1 : ℤ) - Pi.single b 1 := by
  have hsingle : ∀ (u v c : Fin (m + 1)),
      (fun k => (Pi.single c (1 : ℤ) : Fin (m + 1) → ℤ) (Equiv.swap u v k)) =
        Pi.single (Equiv.swap u v c) 1 := fun u v c => by
    ext k; simp only [Pi.single_apply]
    by_cases h : Equiv.swap u v k = c
    · have hk : k = Equiv.swap u v c := by rw [← h, Equiv.swap_apply_self]
      simp [hk]
    · have hk : k ≠ Equiv.swap u v c := fun heq => h (by rw [heq, Equiv.swap_apply_self])
      simp [h, hk]
  have hswap : ∀ (u v r s : Fin (m + 1)),
      (fun k => (Pi.single r (1 : ℤ) - Pi.single s 1 : Fin (m + 1) → ℤ) (Equiv.swap u v k)) =
        Pi.single (Equiv.swap u v r) 1 - Pi.single (Equiv.swap u v s) 1 := fun u v r s => by
    ext k; simp only [Pi.sub_apply]
    have h1 := congrFun (hsingle u v r) k
    have h2 := congrFun (hsingle u v s) k
    exact congrArg₂ (· - ·) h1 h2
  obtain ⟨w₁, hw₁⟩ := exists_adjSwap_word_swap p a
  let q' := Equiv.swap p a q
  have hq'_ne : q' ≠ a := fun h => hpq (by
    have := congrArg (Equiv.swap p a) h
    simpa [q'] using this.symm)
  obtain ⟨w₂, hw₂⟩ := exists_adjSwap_word_swap q' b
  refine ⟨w₂ ++ w₁, ?_⟩
  rw [List.foldr_append, hw₁, hswap, Equiv.swap_apply_left, hw₂, hswap,
    Equiv.swap_apply_of_ne_of_ne hq'_ne.symm hab, Equiv.swap_apply_left]

private theorem AM_highest_val (m : ℕ) (hm : 2 ≤ m) :
    (AM_root_basis m (fun _ => 1)).val =
      Pi.single (0 : Fin (m + 1)) 1 - Pi.single (Fin.last m) 1 := by
  ext k
  simp only [AM_root_basis, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
    Submodule.coe_sum, Finset.sum_apply, AM_root, Pi.sub_apply, Pi.single_apply]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin m, if k = i.castSucc then (1 : ℤ) else 0) = if k.val < m then 1 else 0 := by
    by_cases hk : k.val < m
    · rw [if_pos hk, Finset.sum_eq_single ⟨k.val, hk⟩]
      · simp
      · intro b _ hb; rw [if_neg]; intro heq; apply hb; exact Fin.ext (congrArg Fin.val heq).symm
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hk]; apply Finset.sum_eq_zero; intro b _
      rw [if_neg]; intro heq; have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hv; omega
  have h2 : (∑ i : Fin m, if k = i.succ then (1 : ℤ) else 0) = if 0 < k.val then 1 else 0 := by
    by_cases hk : 0 < k.val
    · rw [if_pos hk, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · rw [if_pos (Fin.ext (by simp; omega))]
      · intro b _ hb; rw [if_neg]; intro heq; apply hb
        have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; exact Fin.ext (by dsimp; omega)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hk]; apply Finset.sum_eq_zero; intro b _
      rw [if_neg]; intro heq; have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; omega
  rw [h1, h2]
  by_cases h0 : k = 0
  · subst h0; have : (0 : Fin (m + 1)) ≠ Fin.last m := Fin.ne_of_val_ne (by simp; omega)
    simp [this, show 0 < m by omega]
  · by_cases hl : k = Fin.last m
    · subst hl; have : Fin.last m ≠ (0 : Fin (m + 1)) := Fin.ne_of_val_ne (by simp; omega)
      simp [this, show 0 < m by omega]
    · have hk1 : 0 < k.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
      have hk2 : k.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h => hl (Fin.ext h)
      simp [h0, hl, hk1, hk2]

/-- `CartanRootData` for `A_m` (`m ≥ 2`). -/
def aCartan_rootData (m : ℕ) (hm : 2 ≤ m) : CartanRootData m (aCartan m) where
  K_symm := by
    ext i j; simp only [Matrix.transpose_apply, aCartan]; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, or_comm]
  K_diag i := by simp [aCartan]
  K_off i j hij := by simp only [aCartan, if_neg hij]; split_ifs <;> simp
  K_pos v hv := by
    rw [← AM_root_basis_dot]
    apply stdDot_self_pos
    intro h0; apply hv
    exact (AM_root_basis m).injective
      (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (AM_root_basis m)).symm)))
  highest := fun _ => 1
  highest_norm := by
    rw [← AM_root_basis_dot, AM_highest_val m hm]
    have h0l : (0 : Fin (m + 1)) ≠ Fin.last m := Fin.ne_of_val_ne (by simp; omega)
    have hm0 : m ≠ 0 := by omega
    simp [stdDot, Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, h0l, hm0]
  simple_highest i := by
    rw [← AM_root_basis_dot, AM_root_basis_single, AM_highest_val m hm]
    have hdot : stdDot (AM_root m i).val (Pi.single (0 : Fin (m + 1)) 1 - Pi.single (Fin.last m) 1) =
        (if i.val = 0 then (1 : ℤ) else 0) + (if i.val + 1 = m then 1 else 0) := by
      simp only [stdDot, AM_root, Pi.sub_apply, Pi.single_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      have h1 : (0 : Fin (m + 1)) = i.castSucc ↔ i.val = 0 := by
        constructor <;> intro h <;> [exact (congrArg Fin.val h).symm; exact Fin.ext h.symm]
      have h2 : (0 : Fin (m + 1)) = i.succ ↔ False := by
        simp [Fin.ext_iff]
      have h3 : Fin.last m = i.castSucc ↔ False := by
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc, iff_false]; omega
      have h4 : Fin.last m = i.succ ↔ i.val + 1 = m := by
        simp only [Fin.ext_iff, Fin.val_last, Fin.val_succ, eq_comm]
      simp only [h1, h2, h3, h4, ↓reduceIte]; ring
    rw [hdot]
    by_cases h0 : i.val = 0
    · right; simp [h0, show ¬ (1 = m) by omega]
    · by_cases hm1 : i.val + 1 = m
      · right; simp [h0, hm1]
      · left; simp [h0, hm1]
  weyl i := ((i.val + 1 : ℕ) : ℝ) * ((m - i.val : ℕ) : ℝ) / 2
  weyl_pos i := by
    let w : Fin m → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) * ((m - j.val : ℕ) : ℝ) / 2
    have hval : ∑ j : Fin m, w j * (aCartan m j i : ℝ) = 1 := by
      have hterm : ∀ j : Fin m, w j * (aCartan m j i : ℝ) =
          (if j = i then 2 * w i else 0) +
          (if j.val + 1 = i.val then -w j else 0) +
          (if i.val + 1 = j.val then -w j else 0) := fun j => by
        by_cases hji : j = i
        · subst hji; simp [aCartan]; ring
        · by_cases h1 : j.val + 1 = i.val
          · have h2 : ¬ i.val + 1 = j.val := by omega
            simp [aCartan, hji, h1, h2]
          · by_cases h2 : i.val + 1 = j.val
            · simp [aCartan, hji, h1, h2]
            · simp [aCartan, hji, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : (∑ j : Fin m, if j = i then 2 * w i else 0) = 2 * w i := by simp
      have hs2 : (∑ j : Fin m, if j.val + 1 = i.val then -w j else 0) =
          if h : 0 < i.val then -w ⟨i.val - 1, by omega⟩ else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · rw [if_pos (by dsimp; omega)]
          · intro b _ hb; rw [if_neg]; intro h; apply hb; exact Fin.ext (by dsimp; omega)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega
      have hs3 : (∑ j : Fin m, if i.val + 1 = j.val then -w j else 0) =
          if h : i.val + 1 < m then -w ⟨i.val + 1, h⟩ else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
          · rw [if_pos rfl]
          · intro b _ hb; rw [if_neg]; intro h; apply hb; exact Fin.ext h.symm
          · intro h; exact (h (Finset.mem_univ _)).elim
        · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega
      rw [hs1, hs2, hs3]
      dsimp only [w]
      have hmi : ((m - i.val : ℕ) : ℝ) = (m : ℝ) - (i.val : ℝ) := Nat.cast_sub i.isLt.le
      split_ifs with h0 h1
      · have h_1 : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; norm_num
        have h_2 : ((m - (i.val - 1) : ℕ) : ℝ) = (m : ℝ) - ((i.val : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega : i.val - 1 ≤ m), h_1]
        have h_3 : ((m - (i.val + 1) : ℕ) : ℝ) = (m : ℝ) - ((i.val : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega : i.val + 1 ≤ m)]; push_cast; ring
        push_cast; rw [hmi, h_1, h_2, h_3]; ring
      · have hi_last : i.val + 1 = m := by omega
        have h_1 : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; norm_num
        have h_2 : ((m - (i.val - 1) : ℕ) : ℝ) = (m : ℝ) - ((i.val : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega : i.val - 1 ≤ m), h_1]
        have hmR : (m : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hi_last.symm
        push_cast; rw [hmi, h_1, h_2, hmR]; ring
      · have hi0 : i.val = 0 := by omega
        have h_3 : ((m - (i.val + 1) : ℕ) : ℝ) = (m : ℝ) - ((i.val : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega : i.val + 1 ≤ m)]; push_cast; ring
        have hi0R : (i.val : ℝ) = 0 := by exact_mod_cast hi0
        push_cast; rw [hmi, h_3, hi0R]; ring
      · omega
    change 0 < ∑ j : Fin m, w j * (aCartan m j i : ℝ)
    rw [hval]; norm_num
  orbit_simple α hα := by
    have hdot : stdDot (AM_root_basis m α).val (AM_root_basis m α).val = 2 := by
      rw [AM_root_basis_dot, hα]
    obtain ⟨a, b, hab, ha, hb, hzero⟩ := stdDot_eq_two_exists hdot
    have hsum0 : ∑ k : Fin (m + 1), (AM_root_basis m α).val k = 0 := (AM_root_basis m α).property
    have hsum_ab : (AM_root_basis m α).val a + (AM_root_basis m α).val b = 0 := by
      rw [← hsum0]
      have hpair : ∑ k : Fin (m + 1), (AM_root_basis m α).val k =
          ∑ k ∈ ({a, b} : Finset (Fin (m + 1))), (AM_root_basis m α).val k := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro c _ hc; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hzero c hc.1 hc.2
      rw [hpair, Finset.sum_pair hab]
    have hform : ∃ p q : Fin (m + 1), p ≠ q ∧
        (AM_root_basis m α).val = Pi.single p 1 - Pi.single q 1 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · omega
      · refine ⟨a, b, hab, ?_⟩
        ext k; simp only [Pi.sub_apply, Pi.single_apply]
        by_cases hka : k = a
        · subst hka; simp [hab, ha]
        · by_cases hkb : k = b
          · subst hkb; simp [hab.symm, hb]
          · simp [hka, hkb, hzero k hka hkb]
      · refine ⟨b, a, hab.symm, ?_⟩
        ext k; simp only [Pi.sub_apply, Pi.single_apply]
        by_cases hkb : k = b
        · subst hkb; simp [hab.symm, hb]
        · by_cases hka : k = a
          · subst hka; simp [hab, ha]
          · simp [hka, hkb, hzero k hka hkb]
      · omega
    obtain ⟨p, q, hpq, hval⟩ := hform
    let i0 : Fin m := ⟨0, by omega⟩
    have h01 : i0.castSucc ≠ i0.succ := Fin.ne_of_val_ne (by simp [i0])
    obtain ⟨w, hw⟩ := exists_adjSwap_word_root i0.castSucc i0.succ p q h01 hpq
    refine ⟨w, i0, ?_⟩
    apply (AM_root_basis m).injective; apply Subtype.ext
    have hword : ∀ (ws : List (Fin m)) (u : Fin m → ℤ),
        (AM_root_basis m (applyCartanWord (aCartan m) ws u)).val =
          ws.foldr swapAdj (AM_root_basis m u).val := by
      intro ws; induction ws with
      | nil => intro u; rfl
      | cons i ws ih =>
        intro u; rw [applyCartanWord_cons, AM_root_basis_cartanRefl, ih]; rfl
    rw [hword, AM_root_basis_single, hval]
    exact hw
  orbit_highest α hα := by
    have hdot : stdDot (AM_root_basis m α).val (AM_root_basis m α).val = 2 := by
      rw [AM_root_basis_dot, hα]
    obtain ⟨a, b, hab, ha, hb, hzero⟩ := stdDot_eq_two_exists hdot
    have hsum0 : ∑ k : Fin (m + 1), (AM_root_basis m α).val k = 0 := (AM_root_basis m α).property
    have hsum_ab : (AM_root_basis m α).val a + (AM_root_basis m α).val b = 0 := by
      rw [← hsum0]
      have hpair : ∑ k : Fin (m + 1), (AM_root_basis m α).val k =
          ∑ k ∈ ({a, b} : Finset (Fin (m + 1))), (AM_root_basis m α).val k := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro c _ hc; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hzero c hc.1 hc.2
      rw [hpair, Finset.sum_pair hab]
    have hform : ∃ p q : Fin (m + 1), p ≠ q ∧
        (AM_root_basis m α).val = Pi.single p 1 - Pi.single q 1 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · omega
      · refine ⟨a, b, hab, ?_⟩
        ext k; simp only [Pi.sub_apply, Pi.single_apply]
        by_cases hka : k = a
        · subst hka; simp [hab, ha]
        · by_cases hkb : k = b
          · subst hkb; simp [hab.symm, hb]
          · simp [hka, hkb, hzero k hka hkb]
      · refine ⟨b, a, hab.symm, ?_⟩
        ext k; simp only [Pi.sub_apply, Pi.single_apply]
        by_cases hkb : k = b
        · subst hkb; simp [hab.symm, hb]
        · by_cases hka : k = a
          · subst hka; simp [hab, ha]
          · simp [hka, hkb, hzero k hka hkb]
      · omega
    obtain ⟨p, q, hpq, hval⟩ := hform
    have h0l : (0 : Fin (m + 1)) ≠ Fin.last m := Fin.ne_of_val_ne (by simp; omega)
    obtain ⟨w, hw⟩ := exists_adjSwap_word_root (0 : Fin (m + 1)) (Fin.last m) p q h0l hpq
    refine ⟨w, ?_⟩
    apply (AM_root_basis m).injective; apply Subtype.ext
    have hword : ∀ (ws : List (Fin m)) (u : Fin m → ℤ),
        (AM_root_basis m (applyCartanWord (aCartan m) ws u)).val =
          ws.foldr swapAdj (AM_root_basis m u).val := by
      intro ws; induction ws with
      | nil => intro u; rfl
      | cons i ws ih =>
        intro u; rw [applyCartanWord_cons, AM_root_basis_cartanRefl, ih]; rfl
    rw [hword, AM_highest_val m hm, hval]
    exact hw

private theorem DM_root_basis_dot (m : ℕ) (hm : 4 ≤ m) (u v : Fin m → ℤ) :
    stdDot (DM_root_basis m hm u).val (DM_root_basis m hm v).val = BZ (dCartan m) u v := by
  have hexp : ∀ x : Fin m → ℤ, x = ∑ i : Fin m, x i • Pi.single i (1 : ℤ) := fun x => by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hexp u, hexp v]
  conv_rhs => rw [hexp u, hexp v]
  simp only [map_sum, Submodule.coe_sum, stdDot_sum_left, BZ_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stdDot_sum_right, BZ_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, Submodule.coe_smul, stdDot_smul_left, stdDot_smul_right,
    BZ_smul_left, BZ_smul_right, DM_root_basis_single, DM_root_dot, BZ_single_single, dCartan]

/-- Simple reflection action of `D_m` (`m ≥ 4`) on `Fin m → ℤ`:
for `i < m - 1`, swap `(i, i + 1)`; for `i = m - 1`, swap `(m - 2, m - 1)` and negate both. -/
private def dReflAct (m : ℕ) (hm : 4 ≤ m) (i : Fin m) (x : Fin m → ℤ) : Fin m → ℤ :=
  if h : i.val < m - 1 then
    fun k => x (Equiv.swap i ⟨i.val + 1, by omega⟩ k)
  else
    fun k =>
      if k = ⟨m - 2, by omega⟩ then -x ⟨m - 1, by omega⟩
      else if k = ⟨m - 1, by omega⟩ then -x ⟨m - 2, by omega⟩
      else x k

private theorem DM_root_basis_cartanRefl (m : ℕ) (hm : 4 ≤ m) (i : Fin m) (u : Fin m → ℤ) :
    (DM_root_basis m hm (cartanRefl (dCartan m) i u)).val =
      dReflAct m hm i (DM_root_basis m hm u).val := by
  have h1 : (DM_root_basis m hm (cartanRefl (dCartan m) i u)).val =
      (DM_root_basis m hm u).val -
        stdDot (DM_root_basis m hm u).val (DM_root m hm i).val • (DM_root m hm i).val := by
    have hbz : BZ (dCartan m) u (Pi.single i 1) =
        stdDot (DM_root_basis m hm u).val (DM_root m hm i).val := by
      rw [← DM_root_basis_dot m hm, DM_root_basis_single]
    simp only [cartanRefl, hbz, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul,
      DM_root_basis_single]
  rw [h1]
  dsimp only [dReflAct]
  split_ifs with hilt
  · have hdot : stdDot (DM_root_basis m hm u).val (DM_root m hm i).val =
        (DM_root_basis m hm u).val i - (DM_root_basis m hm u).val ⟨i.val + 1, by omega⟩ := by
      simp only [stdDot, DM_root, dif_pos hilt, Pi.sub_apply, Pi.single_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [hdot]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, DM_root, dif_pos hilt, Pi.single_apply]
    have hne : i ≠ ⟨i.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    by_cases hk1 : k = i
    · rw [hk1]; simp [hne]
    · by_cases hk2 : k = ⟨i.val + 1, by omega⟩
      · rw [hk2]; simp [hne.symm]
      · simp [hk1, hk2, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  · have hdot : stdDot (DM_root_basis m hm u).val (DM_root m hm i).val =
        (DM_root_basis m hm u).val ⟨m - 2, by omega⟩ + (DM_root_basis m hm u).val ⟨m - 1, by omega⟩ := by
      simp only [stdDot, DM_root, dif_neg hilt, Pi.add_apply, Pi.single_apply, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [hdot]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, DM_root, dif_neg hilt, Pi.add_apply,
      Pi.single_apply]
    have hne : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    by_cases hk1 : k = ⟨m - 2, by omega⟩
    · rw [hk1]; simp [hne]
    · by_cases hk2 : k = ⟨m - 1, by omega⟩
      · rw [hk2]; simp [hne.symm]
      · simp [hk1, hk2]

private theorem exists_dRefl_swap {m : ℕ} (hm : 4 ≤ m) (a b : Fin m) :
    ∃ w : List (Fin m), ∀ x : Fin m → ℤ,
      w.foldr (dReflAct m hm) x = fun k => x (Equiv.swap a b k) := by
  let m' := m - 1
  have hm' : m = m' + 1 := by omega
  let e : Fin m ≃ Fin (m' + 1) := finCongr hm'
  obtain ⟨w, hw⟩ := exists_adjSwap_word_swap (m := m') (e a) (e b)
  let liftI : Fin m' → Fin m := fun i => ⟨i.val, by omega⟩
  let wD : List (Fin m) := w.map liftI
  refine ⟨wD, fun x => ?_⟩
  have hstep : ∀ (ws : List (Fin m')) (y : Fin (m' + 1) → ℤ),
      (ws.map liftI).foldr (dReflAct m hm) (fun k => y (e k)) = fun k => (ws.foldr swapAdj y) (e k) := by
    intro ws; induction ws with
    | nil => intro y; rfl
    | cons i ws ih =>
      intro y
      simp only [List.map_cons, List.foldr_cons, ih]
      ext k
      have hilt : i.val < m - 1 := by omega
      simp only [liftI, dReflAct, dif_pos hilt, swapAdj]
      have h1 : e ⟨i.val, by omega⟩ = i.castSucc := Fin.ext rfl
      have h2 : e ⟨i.val + 1, by omega⟩ = i.succ := Fin.ext rfl
      by_cases hk1 : k = ⟨i.val, by omega⟩
      · rw [hk1, Equiv.swap_apply_left, h1, h2, Equiv.swap_apply_left]
      · by_cases hk2 : k = ⟨i.val + 1, by omega⟩
        · rw [hk2, Equiv.swap_apply_right, h1, h2, Equiv.swap_apply_right]
        · have he1 : e k ≠ i.castSucc := fun h => hk1 (e.injective (h.trans h1.symm))
          have he2 : e k ≠ i.succ := fun h => hk2 (e.injective (h.trans h2.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne he1 he2]
  have hx_eq : x = fun k => (fun t => x (e.symm t)) (e k) := by ext k; simp
  dsimp only [wD]
  conv_lhs => rw [hx_eq]
  rw [hstep w (fun t => x (e.symm t)), hw]
  ext k
  have hsw : Equiv.swap (e a) (e b) (e k) = e (Equiv.swap a b k) := by
    by_cases h1 : k = a
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : k = b
      · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · have he1 : e k ≠ e a := fun h => h1 (e.injective h)
        have he2 : e k ≠ e b := fun h => h2 (e.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne he1 he2]
  dsimp only
  rw [hsw, Equiv.symm_apply_apply]

/-- Every `D_m` root `s₁ • e_a + s₂ • e_b` (`a ≠ b`, `s₁, s₂ ∈ {±1}`) is in the `W(D_m)`-orbit of
any other `D_m` root `t₁ • e_p + t₂ • e_q` (`p ≠ q`, `t₁, t₂ ∈ {±1}`). -/
private theorem exists_dRefl_word_root {m : ℕ} (hm : 4 ≤ m)
    (p q a b : Fin m) (hpq : p ≠ q) (hab : a ≠ b)
    (t₁ t₂ s₁ s₂ : ℤ) (ht₁ : t₁ = 1 ∨ t₁ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    ∃ w : List (Fin m), w.foldr (dReflAct m hm) (t₁ • Pi.single p 1 + t₂ • Pi.single q 1) =
      s₁ • Pi.single a 1 + s₂ • Pi.single b 1 := by
  -- Helper: flip signs on ANY two distinct indices `{u, v}` (leaving all other coordinates fixed)!
  have hflip_pair : ∀ (u v : Fin m), u ≠ v →
      ∃ w : List (Fin m), ∀ (x : Fin m → ℤ),
        w.foldr (dReflAct m hm) x = fun k => if k = u ∨ k = v then -x k else x k := by
    intro u v huv
    let n2 : Fin m := ⟨m - 2, by omega⟩
    let n1 : Fin m := ⟨m - 1, by omega⟩
    have hn21 : n2 ≠ n1 := Fin.ne_of_val_ne (by dsimp [n2, n1]; omega)
    obtain ⟨w₁, hw₁⟩ := exists_dRefl_swap hm u n2
    let v' := Equiv.swap u n2 v
    have hv'_ne : v' ≠ n2 := fun h => huv (by
      have := congrArg (Equiv.swap u n2) h; simpa [v'] using this.symm)
    obtain ⟨w₂, hw₂⟩ := exists_dRefl_swap hm v' n1
    obtain ⟨w₃, hw₃⟩ := exists_dRefl_swap hm n2 n1
    refine ⟨w₁ ++ w₂ ++ w₃ ++ [n1] ++ w₂ ++ w₁, fun x => ?_⟩
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, hw₁, hw₂, hw₃]
    let π : Equiv.Perm (Fin m) := Equiv.swap v' n1 * Equiv.swap u n2
    have hπv : π u = n2 := by simp [π, Equiv.swap_apply_of_ne_of_ne hv'_ne.symm hn21]
    have hπc : π v = n1 := by simp [π, v']
    have hπ_apply : ∀ k, Equiv.swap v' n1 (Equiv.swap u n2 k) = π k := fun _ => rfl
    have hπ_symm : ∀ t, Equiv.swap u n2 (Equiv.swap v' n1 t) = π.symm t := fun t => by
      simp [π, Equiv.Perm.mul_def]
    have hnot : ¬ n1.val < m - 1 := by dsimp [n1]; omega
    ext k
    change dReflAct m hm n1 (fun t => x (π.symm t)) (Equiv.swap n2 n1 (π k)) = _
    simp only [dReflAct, dif_neg hnot]
    by_cases hku : k = u
    · rw [hku, hπv, Equiv.swap_apply_left, if_neg hn21.symm, if_pos rfl, if_pos (Or.inl rfl)]
      have : π.symm n2 = u := by rw [← hπv, Equiv.symm_apply_apply]
      rw [this]
    · by_cases hkv : k = v
      · rw [hkv, hπc, Equiv.swap_apply_right, if_pos rfl, if_pos (Or.inr rfl)]
        have : π.symm n1 = v := by rw [← hπc, Equiv.symm_apply_apply]
        rw [this]
      · have hne1 : π k ≠ n2 := fun h => hku (π.injective (h.trans hπv.symm))
        have hne2 : π k ≠ n1 := fun h => hkv (π.injective (h.trans hπc.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, if_neg hne1, if_neg hne2,
          Equiv.symm_apply_apply, if_neg (by tauto)]
  have hflip : ∀ (u v : Fin m), u ≠ v →
      ∃ w : List (Fin m), ∀ (c₁ c₂ : ℤ),
        w.foldr (dReflAct m hm) (c₁ • Pi.single u 1 + c₂ • Pi.single v 1) =
          (-c₁) • Pi.single u 1 + (-c₂) • Pi.single v 1 := fun u v huv => by
    obtain ⟨w, hw⟩ := hflip_pair u v huv
    refine ⟨w, fun c₁ c₂ => ?_⟩
    rw [hw]; ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h1 : k = u
    · rw [h1]; simp [huv]
    · by_cases h2 : k = v
      · rw [h2]; simp [huv.symm]
      · simp [h1, h2]
  have hflip_one : ∀ (u v : Fin m), u ≠ v →
      ∃ w : List (Fin m), ∀ (c₁ c₂ : ℤ),
        w.foldr (dReflAct m hm) (c₁ • Pi.single u 1 + c₂ • Pi.single v 1) =
          c₁ • Pi.single u 1 + (-c₂) • Pi.single v 1 := fun u v huv => by
    have hex : ∃ c : Fin m, c ≠ u ∧ c ≠ v := by
      have hcard : ({u, v} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ ({u, v} : Finset (Fin m))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, hc⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hc
      exact ⟨c, hc.1, hc.2⟩
    obtain ⟨c, hcu, hcv⟩ := hex
    obtain ⟨w, hw⟩ := hflip_pair v c hcv.symm
    refine ⟨w, fun c₁ c₂ => ?_⟩
    rw [hw]; ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h1 : k = u
    · rw [h1]; simp [huv, hcu.symm]
    · by_cases h2 : k = v
      · rw [h2]; simp [huv.symm]
      · by_cases h3 : k = c
        · rw [h3]; simp [hcu, hcv]
        · simp [h1, h2, h3]
  obtain ⟨w₁, hw₁⟩ := exists_dRefl_swap hm p a
  let q' := Equiv.swap p a q
  have hq'_ne : q' ≠ a := fun h => hpq (by
    have := congrArg (Equiv.swap p a) h; simpa [q'] using this.symm)
  obtain ⟨w₂, hw₂⟩ := exists_dRefl_swap hm q' b
  have hsw : ∀ (r s t : Fin m) (c : ℤ),
      (fun k => (c • Pi.single t (1 : ℤ) : Fin m → ℤ) (Equiv.swap r s k)) =
        c • Pi.single (Equiv.swap r s t) 1 := fun r s t c => by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : Equiv.swap r s k = t
    · have hk : k = Equiv.swap r s t := by rw [← h, Equiv.swap_apply_self]
      simp [hk]
    · have hk : k ≠ Equiv.swap r s t := fun heq => h (by rw [heq, Equiv.swap_apply_self])
      simp [h, hk]
  have hsw2 : ∀ (r s t₁ t₂ : Fin m) (c₁ c₂ : ℤ),
      (fun k => (c₁ • Pi.single t₁ (1 : ℤ) + c₂ • Pi.single t₂ 1 : Fin m → ℤ) (Equiv.swap r s k)) =
        c₁ • Pi.single (Equiv.swap r s t₁) 1 + c₂ • Pi.single (Equiv.swap r s t₂) 1 := fun r s t₁ t₂ c₁ c₂ => by
    ext k; simp only [Pi.add_apply]
    exact congrArg₂ (· + ·) (congrFun (hsw r s t₁ c₁) k) (congrFun (hsw r s t₂ c₂) k)
  have hmove : (w₂ ++ w₁).foldr (dReflAct m hm) (t₁ • Pi.single p 1 + t₂ • Pi.single q 1) =
      t₁ • Pi.single a 1 + t₂ • Pi.single b 1 := by
    rw [List.foldr_append, hw₁, hsw2, Equiv.swap_apply_left, show Equiv.swap p a q = q' from rfl,
      hw₂, hsw2, Equiv.swap_apply_of_ne_of_ne hq'_ne.symm hab, Equiv.swap_apply_left]
  obtain ⟨wf, hwf⟩ := hflip a b hab
  obtain ⟨wfb, hwfb⟩ := hflip_one a b hab
  obtain ⟨wfa, hwfa⟩ := hflip_one b a hab.symm
  have hfa : ∀ c₁ c₂ : ℤ, wfa.foldr (dReflAct m hm) (c₁ • Pi.single a 1 + c₂ • Pi.single b 1) =
      (-c₁) • Pi.single a 1 + c₂ • Pi.single b 1 := fun c₁ c₂ => by
    rw [add_comm, hwfa c₂ c₁, add_comm]
  by_cases h1 : t₁ = s₁
  · subst h1
    by_cases h2 : t₂ = s₂
    · subst h2; exact ⟨w₂ ++ w₁, hmove⟩
    · have h2' : -t₂ = s₂ := by rcases ht₂ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
      exact ⟨wfb ++ (w₂ ++ w₁), by rw [List.foldr_append, hmove, hwfb, h2']⟩
  · have h1' : -t₁ = s₁ := by rcases ht₁ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> omega
    by_cases h2 : t₂ = s₂
    · subst h2
      exact ⟨wfa ++ (w₂ ++ w₁), by rw [List.foldr_append, hmove, hfa, h1']⟩
    · have h2' : -t₂ = s₂ := by rcases ht₂ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
      exact ⟨wf ++ (w₂ ++ w₁), by rw [List.foldr_append, hmove, hwf, h1', h2']⟩

/-- `CartanRootData` for `D_m` (`m ≥ 4`). -/
def dCartan_rootData (m : ℕ) (hm : 4 ≤ m) : CartanRootData m (dCartan m) :=
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let θ_lat : DM_lat m :=
    ⟨Pi.single i0 (1 : ℤ) + Pi.single i1 1, by
      change Even (∑ k : Fin m, (Pi.single i0 (1 : ℤ) + Pi.single i1 (1 : ℤ) : Fin m → ℤ) k)
      simp [Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib]⟩
  let θ : Fin m → ℤ := (DM_root_basis m hm).symm θ_lat
  have hθ_val : (DM_root_basis m hm θ).val = Pi.single i0 (1 : ℤ) + Pi.single i1 1 := by
    simp [θ, θ_lat]
  { K_symm := by
      ext i j; simp only [Matrix.transpose_apply, dCartan]; by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (Ne.symm hij)]
        have hiff : ((j.val + 1 = i.val ∧ i.val ≤ m - 2) ∨ (i.val + 1 = j.val ∧ j.val ≤ m - 2) ∨
            (j.val = m - 3 ∧ i.val = m - 1) ∨ (j.val = m - 1 ∧ i.val = m - 3)) ↔
            ((i.val + 1 = j.val ∧ j.val ≤ m - 2) ∨ (j.val + 1 = i.val ∧ i.val ≤ m - 2) ∨
            (i.val = m - 3 ∧ j.val = m - 1) ∨ (i.val = m - 1 ∧ j.val = m - 3)) := by tauto
        simp [hiff]
    K_diag i := by simp [dCartan]
    K_off i j hij := by simp only [dCartan, if_neg hij]; split_ifs <;> simp
    K_pos v hv := by
      rw [← DM_root_basis_dot m hm]
      apply stdDot_self_pos
      intro h0; apply hv
      exact (DM_root_basis m hm).injective
        (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (DM_root_basis m hm)).symm)))
    highest := θ
    highest_norm := by
      rw [← DM_root_basis_dot m hm, hθ_val]
      have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 1; decide)
      have h10 : i1 ≠ i0 := h01.symm
      simp [stdDot, Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, h01, h10]
    simple_highest i := by
      rw [← DM_root_basis_dot m hm, DM_root_basis_single, hθ_val]
      dsimp only [DM_root]
      split_ifs with hilt
      · have hdot : stdDot (Pi.single i (1 : ℤ) - Pi.single ⟨i.val + 1, by omega⟩ 1)
            (Pi.single i0 (1 : ℤ) + Pi.single i1 1) =
            (if i = i0 then (1 : ℤ) else 0) + (if i = i1 then 1 else 0) -
            (if (⟨i.val + 1, by omega⟩ : Fin m) = i0 then 1 else 0) -
            (if (⟨i.val + 1, by omega⟩ : Fin m) = i1 then 1 else 0) := by
          simp only [stdDot, Pi.sub_apply, Pi.add_apply, Pi.single_apply,
            mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eq_comm]
          ring
        rw [hdot]
        by_cases h0 : i.val = 0
        · have hi0 : i = i0 := Fin.ext h0
          have hi1 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
          have h10 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
          have h11 : (⟨i.val + 1, by omega⟩ : Fin m) = i1 := Fin.ext (by dsimp [i1]; omega)
          left; rw [if_pos hi0, if_neg hi1, if_neg h10, if_pos h11]; norm_num
        · by_cases h1 : i.val = 1
          · have hi0 : i ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
            have hi1 : i = i1 := Fin.ext h1
            have h10 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
            have h11 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
            right; rw [if_neg hi0, if_pos hi1, if_neg h10, if_neg h11]; norm_num
          · have hi0 : i ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
            have hi1 : i ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
            have h10 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
            have h11 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ i1 := Fin.ne_of_val_ne (by dsimp [i1]; omega)
            left; rw [if_neg hi0, if_neg hi1, if_neg h10, if_neg h11]; norm_num
      · have hdot : stdDot (Pi.single (⟨m - 2, by omega⟩ : Fin m) (1 : ℤ) +
            Pi.single (⟨m - 1, by omega⟩ : Fin m) 1) (Pi.single i0 (1 : ℤ) + Pi.single i1 1) = 0 := by
          have h1 : i0 ≠ ⟨m - 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp [i0]; omega)
          have h2 : i1 ≠ ⟨m - 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp [i1]; omega)
          have h3 : i0 ≠ ⟨m - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp [i0]; omega)
          have h4 : i1 ≠ ⟨m - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp [i1]; omega)
          simp only [stdDot, Pi.add_apply, Pi.single_apply, mul_add,
            Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, h1, h2, h3, h4]
          norm_num
        left; exact hdot
    weyl i :=
      if i.val ≤ m - 3 then ((i.val + 1 : ℕ) : ℝ) * ((2 * m - 2 - i.val : ℕ) : ℝ) / 2
      else ((m : ℝ) * ((m : ℝ) - 1)) / 4
    weyl_pos i := by
      let w : Fin m → ℝ := fun j =>
        if j.val ≤ m - 3 then ((j.val + 1 : ℕ) : ℝ) * ((2 * m - 2 - j.val : ℕ) : ℝ) / 2
        else ((m : ℝ) * ((m : ℝ) - 1)) / 4
      have hval : ∑ j : Fin m, w j * (dCartan m j i : ℝ) = 1 := by
        have hterm : ∀ j : Fin m, w j * (dCartan m j i : ℝ) =
            (if j = i then 2 * w i else 0) +
            (if j.val + 1 = i.val ∧ i.val ≤ m - 2 then -w j else 0) +
            (if i.val + 1 = j.val ∧ j.val ≤ m - 2 then -w j else 0) +
            (if j.val = m - 3 ∧ i.val = m - 1 then -w j else 0) +
            (if j.val = m - 1 ∧ i.val = m - 3 then -w j else 0) := fun j => by
          by_cases hji : j = i
          · subst hji
            have h1 : ¬ (j.val = m - 3 ∧ j.val = m - 1) := by omega
            have h2 : ¬ (j.val = m - 1 ∧ j.val = m - 3) := by omega
            simp [dCartan, h1, h2]; ring
          · dsimp only [dCartan]; rw [if_neg hji, if_neg hji]
            by_cases c1 : j.val + 1 = i.val ∧ i.val ≤ m - 2
            · have nc2 : ¬ (i.val + 1 = j.val ∧ j.val ≤ m - 2) := by omega
              have nc3 : ¬ (j.val = m - 3 ∧ i.val = m - 1) := by omega
              have nc4 : ¬ (j.val = m - 1 ∧ i.val = m - 3) := by omega
              rw [if_pos (Or.inl c1), if_pos c1, if_neg nc2, if_neg nc3, if_neg nc4]; push_cast; ring
            · by_cases c2 : i.val + 1 = j.val ∧ j.val ≤ m - 2
              · have nc3 : ¬ (j.val = m - 3 ∧ i.val = m - 1) := by omega
                have nc4 : ¬ (j.val = m - 1 ∧ i.val = m - 3) := by omega
                rw [if_pos (Or.inr (Or.inl c2)), if_neg c1, if_pos c2, if_neg nc3, if_neg nc4]; push_cast; ring
              · by_cases c3 : j.val = m - 3 ∧ i.val = m - 1
                · have nc4 : ¬ (j.val = m - 1 ∧ i.val = m - 3) := by omega
                  rw [if_pos (Or.inr (Or.inr (Or.inl c3))), if_neg c1, if_neg c2, if_pos c3, if_neg nc4]; push_cast; ring
                · by_cases c4 : j.val = m - 1 ∧ i.val = m - 3
                  · rw [if_pos (Or.inr (Or.inr (Or.inr c4))), if_neg c1, if_neg c2, if_neg c3, if_pos c4]; push_cast; ring
                  · have hnone : ¬ ((j.val + 1 = i.val ∧ i.val ≤ m - 2) ∨ (i.val + 1 = j.val ∧ j.val ≤ m - 2) ∨
                        (j.val = m - 3 ∧ i.val = m - 1) ∨ (j.val = m - 1 ∧ i.val = m - 3)) := by tauto
                    rw [if_neg hnone, if_neg c1, if_neg c2, if_neg c3, if_neg c4]; push_cast; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have s0 : (∑ j : Fin m, if j = i then 2 * w i else 0) = 2 * w i := by simp
        have s1 : (∑ j : Fin m, if j.val + 1 = i.val ∧ i.val ≤ m - 2 then -w j else 0) =
            if h : 0 < i.val ∧ i.val ≤ m - 2 then -w ⟨i.val - 1, by omega⟩ else 0 := by
          split_ifs with hi
          · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
            · rw [if_pos ⟨by dsimp; omega, hi.2⟩]
            · intro b _ hb; rw [if_neg]; rintro ⟨h1, _⟩; apply hb; exact Fin.ext (by dsimp; omega)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega
        have s2 : (∑ j : Fin m, if i.val + 1 = j.val ∧ j.val ≤ m - 2 then -w j else 0) =
            if h : i.val + 1 ≤ m - 2 then -w ⟨i.val + 1, by omega⟩ else 0 := by
          split_ifs with hi
          · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
            · rw [if_pos ⟨rfl, hi⟩]
            · intro b _ hb; rw [if_neg]; rintro ⟨h1, _⟩; apply hb; exact Fin.ext h1.symm
            · intro h; exact (h (Finset.mem_univ _)).elim
          · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega
        have s3 : (∑ j : Fin m, if j.val = m - 3 ∧ i.val = m - 1 then -w j else 0) =
            if i.val = m - 1 then -w ⟨m - 3, by omega⟩ else 0 := by
          split_ifs with hi
          · rw [Finset.sum_eq_single ⟨m - 3, by omega⟩]
            · rw [if_pos ⟨rfl, hi⟩]
            · intro b _ hb; rw [if_neg]; rintro ⟨h1, _⟩; apply hb; exact Fin.ext h1
            · intro h; exact (h (Finset.mem_univ _)).elim
          · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega
        have s4 : (∑ j : Fin m, if j.val = m - 1 ∧ i.val = m - 3 then -w j else 0) =
            if i.val = m - 3 then -w ⟨m - 1, by omega⟩ else 0 := by
          split_ifs with hi
          · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
            · rw [if_pos ⟨rfl, hi⟩]
            · intro b _ hb; rw [if_neg]; rintro ⟨h1, _⟩; apply hb; exact Fin.ext h1
            · intro h; exact (h (Finset.mem_univ _)).elim
          · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; omega
        rw [s0, s1, s2, s3, s4]
        have hw_le : ∀ (k : Fin m), k.val ≤ m - 3 →
            w k = ((k.val : ℝ) + 1) * (2 * (m : ℝ) - 2 - (k.val : ℝ)) / 2 := fun k hk => by
          dsimp only [w]; rw [if_pos hk]
          have hsub : ((2 * m - 2 - k.val : ℕ) : ℝ) = 2 * (m : ℝ) - 2 - (k.val : ℝ) := by
            rw [Nat.cast_sub (by omega : k.val ≤ 2 * m - 2), Nat.cast_sub (by omega : 2 ≤ 2 * m)]
            push_cast; ring
          push_cast; rw [hsub]
        have hw_gt : ∀ (k : Fin m), ¬ k.val ≤ m - 3 →
            w k = (m : ℝ) * ((m : ℝ) - 1) / 4 := fun k hk => by
          dsimp only [w]; rw [if_neg hk]
        by_cases hm1 : i.val = m - 1
        · have c1 : ¬ (0 < i.val ∧ i.val ≤ m - 2) := by omega
          have c2 : ¬ (i.val + 1 ≤ m - 2) := by omega
          have c4 : i.val ≠ m - 3 := by omega
          rw [dif_neg c1, dif_neg c2, if_pos hm1, if_neg c4,
            hw_gt i (by omega), hw_le ⟨m - 3, by omega⟩ (by dsimp; omega)]
          have hm3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega : 3 ≤ m)
          dsimp only; rw [hm3]; ring
        · by_cases hm2 : i.val = m - 2
          · have c1 : 0 < i.val ∧ i.val ≤ m - 2 := by omega
            have c2 : ¬ (i.val + 1 ≤ m - 2) := by omega
            have c4 : i.val ≠ m - 3 := by omega
            rw [dif_pos c1, dif_neg c2, if_neg hm1, if_neg c4,
              hw_gt i (by omega), hw_le ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
            have hm3 : ((i.val - 1 : ℕ) : ℝ) = (m : ℝ) - 3 := by
              rw [show i.val - 1 = m - 3 by omega, Nat.cast_sub (by omega : 3 ≤ m)]; norm_num
            dsimp only; rw [hm3]; ring
          · by_cases hm3 : i.val = m - 3
            · have c2 : i.val + 1 ≤ m - 2 := by omega
              have c1 : 0 < i.val ∧ i.val ≤ m - 2 := by omega
              rw [dif_pos c1, dif_pos c2, if_neg hm1, if_pos hm3,
                hw_le i (by omega), hw_le ⟨i.val - 1, by omega⟩ (by dsimp; omega),
                hw_gt ⟨i.val + 1, by omega⟩ (by dsimp; omega),
                hw_gt ⟨m - 1, by omega⟩ (by dsimp; omega)]
              have hiR : (i.val : ℝ) = (m : ℝ) - 3 := by rw [hm3, Nat.cast_sub (by omega : 3 ≤ m)]; norm_num
              have hi1R : ((i.val - 1 : ℕ) : ℝ) = (m : ℝ) - 4 := by
                rw [show i.val - 1 = m - 4 by omega, Nat.cast_sub (by omega : 4 ≤ m)]; norm_num
              dsimp only; rw [hiR, hi1R]; ring
            · have hilt : i.val < m - 3 := by omega
              have c2 : i.val + 1 ≤ m - 2 := by omega
              by_cases h0 : i.val = 0
              · have c1 : ¬ (0 < i.val ∧ i.val ≤ m - 2) := by omega
                rw [dif_neg c1, dif_pos c2, if_neg hm1, if_neg hm3,
                  hw_le i (by omega), hw_le ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
                have hi0 : (i.val : ℝ) = 0 := by exact_mod_cast h0
                dsimp only; push_cast; rw [hi0]; ring
              · have c1 : 0 < i.val ∧ i.val ≤ m - 2 := by omega
                rw [dif_pos c1, dif_pos c2, if_neg hm1, if_neg hm3,
                  hw_le i (by omega), hw_le ⟨i.val - 1, by omega⟩ (by dsimp; omega),
                  hw_le ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
                have hi1 : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; norm_num
                dsimp only; push_cast; rw [hi1]; ring
      change 0 < ∑ j : Fin m, w j * (dCartan m j i : ℝ)
      rw [hval]; norm_num
    orbit_simple α hα := by
      have hdot : stdDot (DM_root_basis m hm α).val (DM_root_basis m hm α).val = 2 := by
        rw [DM_root_basis_dot m hm, hα]
      obtain ⟨a, b, hab, ha, hb, hzero⟩ := stdDot_eq_two_exists hdot
      have hval : (DM_root_basis m hm α).val =
          (DM_root_basis m hm α).val a • Pi.single a 1 +
            (DM_root_basis m hm α).val b • Pi.single b 1 := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hka : k = a
        · subst hka; simp [hab]
        · by_cases hkb : k = b
          · subst hkb; simp [hab.symm]
          · simp [hka, hkb, hzero k hka hkb]
      have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 1; decide)
      obtain ⟨w, hw⟩ := exists_dRefl_word_root hm i0 i1 a b h01 hab 1 (-1)
        ((DM_root_basis m hm α).val a) ((DM_root_basis m hm α).val b)
        (Or.inl rfl) (Or.inr rfl) ha hb
      refine ⟨w, i0, ?_⟩
      apply (DM_root_basis m hm).injective; apply Subtype.ext
      have hword : ∀ (ws : List (Fin m)) (u : Fin m → ℤ),
          (DM_root_basis m hm (applyCartanWord (dCartan m) ws u)).val =
            ws.foldr (dReflAct m hm) (DM_root_basis m hm u).val := by
        intro ws; induction ws with
        | nil => intro u; rfl
        | cons i ws ih =>
          intro u; rw [applyCartanWord_cons, DM_root_basis_cartanRefl, ih]; rfl
      have hr0 : (DM_root_basis m hm (Pi.single i0 1)).val =
          (1 : ℤ) • Pi.single i0 1 + (-1 : ℤ) • Pi.single i1 1 := by
        rw [DM_root_basis_single]; dsimp only [DM_root]; rw [dif_pos (by dsimp [i0]; omega)]
        ext k; simp [i0, i1, sub_eq_add_neg]
      rw [hword, hr0, hval]; exact hw
    orbit_highest α hα := by
      have hdot : stdDot (DM_root_basis m hm α).val (DM_root_basis m hm α).val = 2 := by
        rw [DM_root_basis_dot m hm, hα]
      obtain ⟨a, b, hab, ha, hb, hzero⟩ := stdDot_eq_two_exists hdot
      have hval : (DM_root_basis m hm α).val =
          (DM_root_basis m hm α).val a • Pi.single a 1 +
            (DM_root_basis m hm α).val b • Pi.single b 1 := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hka : k = a
        · subst hka; simp [hab]
        · by_cases hkb : k = b
          · subst hkb; simp [hab.symm]
          · simp [hka, hkb, hzero k hka hkb]
      have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by show (0 : ℕ) ≠ 1; decide)
      obtain ⟨w, hw⟩ := exists_dRefl_word_root hm i0 i1 a b h01 hab 1 1
        ((DM_root_basis m hm α).val a) ((DM_root_basis m hm α).val b)
        (Or.inl rfl) (Or.inl rfl) ha hb
      refine ⟨w, ?_⟩
      apply (DM_root_basis m hm).injective; apply Subtype.ext
      have hword : ∀ (ws : List (Fin m)) (u : Fin m → ℤ),
          (DM_root_basis m hm (applyCartanWord (dCartan m) ws u)).val =
            ws.foldr (dReflAct m hm) (DM_root_basis m hm u).val := by
        intro ws; induction ws with
        | nil => intro u; rfl
        | cons i ws ih =>
          intro u; rw [applyCartanWord_cons, DM_root_basis_cartanRefl, ih]; rfl
      have hθ' : (DM_root_basis m hm θ).val = (1 : ℤ) • Pi.single i0 1 + (1 : ℤ) • Pi.single i1 1 := by
        rw [hθ_val]; simp [i0, i1]
      rw [hword, hθ', hval]; exact hw }

/-! ### 3. `CartanRootData` for `E_6`, `E_7`, `E_8` via `UniformADEEngineData` -/

/-- Map Cartan coordinates `Fin m → ℤ` to scaled `ℝ^8` coordinates (`scale = 2`) using `E8_simple`. -/
private def eEmbed (m : ℕ) (v : Fin m → ℤ) : Fin 8 → ℤ :=
  fun k => ∑ i : Fin m, v i * (E8_simple.getD i.val []).getD k.val 0

private theorem eEmbed_dot_eq (m : ℕ) (hm : m = 6 ∨ m = 7 ∨ m = 8) (u v : Fin m → ℤ) :
    stdDot (eEmbed m u) (eEmbed m v) = 4 * BZ (eCartan m) u v := by
  have hgram : ∀ i j : Fin m,
      (∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 * (E8_simple.getD j.val []).getD k.val 0) =
        4 * eCartan m i j := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  simp only [stdDot, eEmbed, BZ, dotProduct, Matrix.mulVec]
  have h1 : ∀ k : Fin 8,
      (∑ i : Fin m, u i * (E8_simple.getD i.val []).getD k.val 0) *
        (∑ j : Fin m, v j * (E8_simple.getD j.val []).getD k.val 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        u i * v j * ((E8_simple.getD i.val []).getD k.val 0 * (E8_simple.getD j.val []).getD k.val 0) := by
    intro k
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ i : Fin m, ∑ j : Fin m,
      u i * v j * ∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 * (E8_simple.getD j.val []).getD k.val 0
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
  · simp_rw [hgram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem eEmbed_inj (m : ℕ) (hm : m = 6 ∨ m = 7 ∨ m = 8) :
    Function.Injective (eEmbed m) := by
  let B : Matrix (Fin m) (Fin 8) ℤ :=
    Matrix.of fun i k => ((rootBasisInv .E8).2.getD k.val []).getD i.val 0
  have hB : ∀ i j : Fin m,
      (∑ k : Fin 8, B i k * (E8_simple.getD j.val []).getD k.val 0) = if i = j then 4 else 0 := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  intro u v huv
  ext i
  have h1 : ∑ k : Fin 8, B i k * eEmbed m u k = ∑ k : Fin 8, B i k * eEmbed m v k := by
    rw [huv]
  have hmul : ∀ w : Fin m → ℤ, ∑ k : Fin 8, B i k * eEmbed m w k = 4 * w i := fun w => by
    simp only [eEmbed, Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ j : Fin m, w j * ∑ k : Fin 8, B i k * (E8_simple.getD j.val []).getD k.val 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [hB, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  rw [hmul u, hmul v] at h1; omega

private theorem finset_sum_emod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (n : ℤ) :
    (∑ i ∈ s, f i) % n = (∑ i ∈ s, f i % n) % n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, ih]
    conv_rhs => rw [Int.add_emod, Int.emod_emod]

/-- Every `v : Fin m → ℤ` with `BZ (eCartan m) v v = 2` maps under `eEmbed m` to an element of
`E6_tree` / `E7_tree` / `E8_tree`. -/
private theorem eEmbed_mem_tree (m : ℕ) (hm : m = 6 ∨ m = 7 ∨ m = 8)
    (v : Fin m → ℤ) (hv : BZ (eCartan m) v v = 2) :
    let rt : SporadicRootType := if m = 6 then .E6 else if m = 7 then .E7 else .E8
    (rootTree rt).mem (List.ofFn (eEmbed m v)) = true := by
  intro rt
  have hdot : stdDot (eEmbed m v) (eEmbed m v) = 8 := by rw [eEmbed_dot_eq m hm, hv]; norm_num
  have hmod_all : ∀ (k : Fin 8) (i : Fin m),
      ((E8_simple.getD i.val []).getD k.val 0) % 2 = if i.val = 0 then 1 else 0 := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  have hpar : ∀ k : Fin 8, (eEmbed m v k) % 2 = (v ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩) % 2 := by
    intro k
    simp only [eEmbed]
    rw [finset_sum_emod]
    have hsplit : ∑ i : Fin m, v i * (E8_simple.getD i.val []).getD k.val 0 % 2 =
        v ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩ % 2 := by
      rw [Finset.sum_eq_single ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩]
      · rw [Int.mul_emod, hmod_all k ⟨0, _⟩]; simp
      · intro b _ hb
        have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
        rw [Int.mul_emod, hmod_all k b, if_neg hb0]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit, Int.emod_emod]
  have hsum4 : (∑ k : Fin 8, eEmbed m v k) % 4 = 0 := by
    have hrow4 : ∀ i : Fin m, (∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0) % 4 = 0 := by
      rcases hm with rfl | rfl | rfl <;> decide +kernel
    simp only [eEmbed]
    rw [Finset.sum_comm]
    have hfac : ∑ i : Fin m, ∑ k : Fin 8, v i * (E8_simple.getD i.val []).getD k.val 0 =
        ∑ i : Fin m, v i * ∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 := by
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [hfac, finset_sum_emod]
    have hz : ∑ i : Fin m, v i * (∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0) % 4 = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [Int.mul_emod, hrow4 i]; simp
    rw [hz]; rfl
  -- Orthogonality to `rootPerp rt`:
  have hperp : ∀ p ∈ rootPerp rt, (∑ k : Fin 8, eEmbed m v k * p.getD k.val 0) = 0 := by
    intro p hp
    have hrowp : ∀ i : Fin m, (∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 * p.getD k.val 0) = 0 := by
      rcases hm with rfl | rfl | rfl
      · simp only [rt, ↓reduceIte, rootPerp, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide +kernel
      · simp only [rt, show ¬ (7 = 6) by decide, ↓reduceIte, rootPerp, List.mem_singleton] at hp
        subst hp; decide +kernel
      · simp only [rt, show ¬ (8 = 6) by decide, show ¬ (8 = 7) by decide, ↓reduceIte, rootPerp,
          List.not_mem_nil] at hp
    simp only [eEmbed, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    have h1 : ∑ k : Fin 8, v i * (E8_simple.getD i.val []).getD k.val 0 * p.getD k.val 0 =
        v i * ∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 * p.getD k.val 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hrowp i, mul_zero]
  -- Every `u : Fin 8 → ℤ` with `stdDot u u = 8`, constant parity, `sum % 4 = 0`, and perp to `rootPerp`
  -- has `|u k| ≤ 2`, so either all `u k ∈ {-1, 1}` (128 cases) or two `u k ∈ {-2, 2}` & six `0`s (112 cases)!
  let u := eEmbed m v
  have hle2 : ∀ k : Fin 8, -2 ≤ u k ∧ u k ≤ 2 := fun k => by
    have hsq : u k * u k ≤ 8 := by
      have h1 : u k * u k ≤ ∑ t : Fin 8, u t * u t :=
        Finset.single_le_sum (fun t _ => mul_self_nonneg (u t)) (Finset.mem_univ k)
      change ∑ t : Fin 8, u t * u t = 8 at hdot
      linarith
    constructor <;> nlinarith
  have hcase : (∀ k : Fin 8, u k = 1 ∨ u k = -1) ∨
      (∃ i j : Fin 8, i ≠ j ∧ (u i = 2 ∨ u i = -2) ∧ (u j = 2 ∨ u j = -2) ∧
        ∀ k : Fin 8, k ≠ i → k ≠ j → u k = 0) := by
    by_cases hev : (v ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩) % 2 = 0
    · right
      have hu_ev : ∀ k : Fin 8, u k = 0 ∨ u k = 2 ∨ u k = -2 := fun k => by
        have hp : u k % 2 = 0 := by simpa [u, hev] using hpar k
        have ⟨h1, h2⟩ := hle2 k; omega
      let half : Fin 8 → ℤ := fun k => u k / 2
      have hhalf_sq : stdDot half half = 2 := by
        have hmul : ∀ k : Fin 8, u k = 2 * half k := fun k => by
          rcases hu_ev k with h | h | h <;> simp [half, h]
        have h4 : 4 * stdDot half half = stdDot u u := by
          simp only [stdDot, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [hmul k]; ring
        linarith
      obtain ⟨i, j, hij, hi, hj, hzero⟩ := stdDot_eq_two_exists hhalf_sq
      refine ⟨i, j, hij, ?_, ?_, ?_⟩
      · rcases hu_ev i with h | h | h
        · simp [half, h] at hi
        · exact Or.inl h
        · exact Or.inr h
      · rcases hu_ev j with h | h | h
        · simp [half, h] at hj
        · exact Or.inl h
        · exact Or.inr h
      · intro k hki hkj
        have hz := hzero k hki hkj
        rcases hu_ev k with h | h | h
        · exact h
        · simp [half, h] at hz
        · simp [half, h] at hz
    · left
      intro k
      have hp : u k % 2 = (v ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩) % 2 := hpar k
      have ⟨h1, h2⟩ := hle2 k
      have hmod1 : u k % 2 = 1 := by omega
      omega
  -- Check all 128 odd-type vectors and all 112 even-type vectors directly by `decide +kernel`!
  have hcheck_odd : ∀ (rt' : SporadicRootType) (s : Fin 8 → Bool),
      let w : List ℤ := List.ofFn fun k : Fin 8 => if s k then (1 : ℤ) else -1
      ((w.sum % 4 == 0) && (rootPerp rt').all fun p => UniversalADECases.listDot w p == 0) →
      (rootTree rt').mem w = true := by
    intro rt'; cases rt' <;> decide +kernel
  have hcheck_even : ∀ (rt' : SporadicRootType) (i j : Fin 8) (si sj : Bool),
      i ≠ j →
      let w : List ℤ := List.ofFn fun k : Fin 8 =>
        if k = i then (if si then (2 : ℤ) else -2)
        else if k = j then (if sj then 2 else -2) else 0
      ((rootPerp rt').all fun p => UniversalADECases.listDot w p == 0) →
      (rootTree rt').mem w = true := by
    intro rt'; cases rt' <;> decide +kernel
  have hlist_sum : (List.ofFn u).sum = ∑ k : Fin 8, u k := by rw [Fin.sum_ofFn]
  have hlist_dot : ∀ p : List ℤ, p.length = 8 →
      UniversalADECases.listDot (List.ofFn u) p = ∑ k : Fin 8, u k * p.getD k.val 0 := by
    intro p hp
    rw [listDot_eq_fin_sum (N := 8) (List.ofFn u) p (List.length_ofFn ..) hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (List.ofFn u).getD k.val 0 = u k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl
    rw [hk]
  have hperp_all : ((rootPerp rt).all fun p => UniversalADECases.listDot (List.ofFn u) p == 0) = true := by
    rw [List.all_eq_true]
    intro p hp
    have hplen : p.length = 8 := by
      rcases hm with rfl | rfl | rfl <;>
        simp only [rt, rootPerp, ↓reduceIte, show ¬ (7 = 6) by decide, show ¬ (8 = 6) by decide,
          show ¬ (8 = 7) by decide, List.mem_cons, List.not_mem_nil, or_false] at hp
      · rcases hp with rfl | rfl <;> rfl
      · subst hp; rfl
    rw [beq_iff_eq, hlist_dot p hplen]
    exact hperp p hp
  rcases hcase with hodd | ⟨i, j, hij, hi, hj, hzero⟩
  · let s : Fin 8 → Bool := fun k => decide (u k = 1)
    have hu_eq : u = fun k => if s k then (1 : ℤ) else -1 := by
      ext k; rcases hodd k with h | h <;> simp [s, h]
    rw [show List.ofFn (eEmbed m v) = List.ofFn fun k : Fin 8 => if s k then (1 : ℤ) else -1 from
      congrArg List.ofFn hu_eq]
    apply hcheck_odd rt s
    rw [Bool.and_eq_true, beq_iff_eq, ← congrArg List.ofFn hu_eq, hlist_sum]
    exact ⟨hsum4, hperp_all⟩
  · let si : Bool := decide (u i = 2)
    let sj : Bool := decide (u j = 2)
    have hu_eq : u = fun k =>
        if k = i then (if si then (2 : ℤ) else -2)
        else if k = j then (if sj then 2 else -2) else 0 := by
      ext k
      by_cases hki : k = i
      · subst hki; rcases hi with h | h <;> simp [si, h]
      · by_cases hkj : k = j
        · subst hkj; rcases hj with h | h <;> simp [sj, hki, h]
        · simp [hki, hkj, hzero k hki hkj]
    rw [show List.ofFn (eEmbed m v) = List.ofFn fun k : Fin 8 =>
        if k = i then (if si then (2 : ℤ) else -2)
        else if k = j then (if sj then 2 else -2) else 0 from congrArg List.ofFn hu_eq]
    apply hcheck_even rt i j si sj hij
    rw [← congrArg List.ofFn hu_eq]
    exact hperp_all

private theorem eEmbed_cartanRefl (m : ℕ) (hm : m = 6 ∨ m = 7 ∨ m = 8) (i : Fin m) (v : Fin m → ℤ) :
    List.ofFn (eEmbed m (cartanRefl (eCartan m) i v)) =
      reflInt 4 (List.ofFn (eEmbed m v)) (E8_simple.getD i.val []) := by
  have hsi_len_all : ∀ j : Fin m, (E8_simple.getD j.val []).length = 8 := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  have hsi_len : (E8_simple.getD i.val []).length = 8 := hsi_len_all i
  have hsi_eq : eEmbed m (Pi.single i 1) = fun k => (E8_simple.getD i.val []).getD k.val 0 := by
    ext k; simp [eEmbed, Pi.single_apply]
  have hdot : UniversalADECases.listDot (List.ofFn (eEmbed m v)) (E8_simple.getD i.val []) =
      4 * BZ (eCartan m) v (Pi.single i 1) := by
    rw [listDot_eq_fin_sum (N := 8) _ _ (List.length_ofFn ..) hsi_len, ← eEmbed_dot_eq m hm, hsi_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (List.ofFn (eEmbed m v)).getD k.val 0 = eEmbed m v k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl
    rw [hk]
  have hdiv : UniversalADECases.listDot (List.ofFn (eEmbed m v)) (E8_simple.getD i.val []) / 4 =
      BZ (eCartan m) v (Pi.single i 1) := by
    rw [hdot]; omega
  let row : List ℤ := E8_simple.getD i.val []
  have hrow_len : row.length = 8 := hsi_len
  have hzip : reflInt 4 (List.ofFn (eEmbed m v)) row =
      List.zipWith (fun x y => x - BZ (eCartan m) v (Pi.single i 1) * y) (List.ofFn (eEmbed m v)) row := by
    simp only [reflInt, row, hdiv]
  change List.ofFn (eEmbed m (cartanRefl (eCartan m) i v)) = reflInt 4 (List.ofFn (eEmbed m v)) row
  rw [hzip]
  apply List.ext_getElem
  · simp only [List.length_zipWith, List.length_ofFn, hrow_len, min_self]
  · intro k hk1 hk2
    have hk8 : k < 8 := by simp at hk1; exact hk1
    simp only [List.getElem_ofFn, List.getElem_zipWith]
    have hrow_k : row[k]'(by omega) = (E8_simple.getD i.val []).getD k 0 := by
      change row[k]'(by omega) = row.getD k 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < row.length)]; rfl
    rw [hrow_k]
    simp only [cartanRefl, eEmbed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- `CartanRootData` for `E_6`, `E_7`, `E_8`. -/
def eCartan_rootData (m : ℕ) (hm : m = 6 ∨ m = 7 ∨ m = 8) : CartanRootData m (eCartan m) := by
  let rt : SporadicRootType := if m = 6 then .E6 else if m = 7 then .E7 else .E8
  let simpleL : List (List ℤ) := rootSimple rt
  let highestL : List ℤ := if m = 6 then E6_highest else if m = 7 then E7_highest else E8_highest
  let wordsL : List (List ℕ) := if m = 6 then E6_words else if m = 7 then E7_words else E8_words
  let wordHL : List ℕ := if m = 6 then E6_wordH else if m = 7 then E7_wordH else E8_wordH
  let θ_list : List ℤ :=
    if m = 6 then [1, 2, 2, 3, 2, 1]
    else if m = 7 then [2, 2, 3, 4, 3, 2, 1]
    else [2, 3, 4, 6, 5, 4, 3, 2]
  let θ : Fin m → ℤ := fun i => θ_list.getD i.val 0
  let w_list : List ℤ :=
    if m = 6 then [8, 11, 15, 21, 15, 8]
    else if m = 7 then [34, 49, 66, 96, 75, 52, 27]
    else [92, 136, 182, 270, 220, 168, 114, 58]
  have hθ_emb : List.ofFn (eEmbed m θ) = highestL := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  have hsimple_eq : ∀ i : Fin m, simpleL.getD i.val [] = E8_simple.getD i.val [] := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  have hword_emb : ∀ (w : List (Fin m)) (v : Fin m → ℤ),
      List.ofFn (eEmbed m (applyCartanWord (eCartan m) w v)) =
        applyWordInt 4 simpleL (w.map Fin.val) (List.ofFn (eEmbed m v)) := by
    intro w; induction w with
    | nil => intro v; rfl
    | cons i ws ih =>
      intro v
      simp only [applyCartanWord_cons, List.map_cons, applyWordInt, List.foldr_cons]
      rw [eEmbed_cartanRefl m hm, ih, hsimple_eq i]; rfl
  have hok_mem : ∀ r ∈ (rootTree rt).toList,
      ∃ w : List (Fin m), applyWordInt 4 simpleL (w.map Fin.val) (simpleL.getD 0 []) = r := by
    have hzip : ((rootTree rt).toList.zip wordsL).all (fun p =>
        p.2.all (· < m) && (applyWordInt 4 simpleL p.2 (simpleL.getD 0 []) == p.1)) = true ∧
        wordsL.length = (rootTree rt).toList.length := by
      rcases hm with rfl | rfl | rfl <;> decide +kernel
    intro r hr
    obtain ⟨idx, hidx, hr_eq⟩ := List.getElem_of_mem hr
    have hidx_z : idx < ((rootTree rt).toList.zip wordsL).length := by
      rw [List.length_zip, hzip.2, min_self]; exact hidx
    have hmem_z := List.getElem_mem hidx_z
    have hall := List.all_eq_true.mp hzip.1 _ hmem_z
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.getElem_zip] at hall
    rw [hr_eq] at hall
    let w_nat : List ℕ := wordsL[idx]'(by omega)
    let w_fin : List (Fin m) := w_nat.pmap (fun k hk => ⟨k, hk⟩) hall.1
    refine ⟨w_fin, ?_⟩
    have hmap : w_fin.map Fin.val = w_nat := by
      simp [w_fin, List.map_pmap]
    rw [hmap]; exact hall.2
  have hok_H : ∃ wH : List (Fin m), applyWordInt 4 simpleL (wH.map Fin.val) (simpleL.getD 0 []) = highestL := by
    have hH : wordHL.all (· < m) = true ∧
        applyWordInt 4 simpleL wordHL (simpleL.getD 0 []) = highestL := by
      rcases hm with rfl | rfl | rfl <;> decide +kernel
    let wH : List (Fin m) := wordHL.pmap (fun k hk => ⟨k, hk⟩)
      (fun k hk => decide_eq_true_eq.mp (List.all_eq_true.mp hH.1 k hk))
    refine ⟨wH, ?_⟩
    have hmap : wH.map Fin.val = wordHL := by simp [wH, List.map_pmap]
    rw [hmap]; exact hH.2
  have h0_emb : List.ofFn (eEmbed m (Pi.single ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩ 1)) =
      simpleL.getD 0 [] := by
    dsimp only [simpleL, rt]
    rcases hm with rfl | rfl | rfl
    · exact (by decide +kernel : List.ofFn (eEmbed 6 (Pi.single (0 : Fin 6) 1)) = (rootSimple .E6).getD 0 [])
    · exact (by decide +kernel : List.ofFn (eEmbed 7 (Pi.single (0 : Fin 7) 1)) = (rootSimple .E7).getD 0 [])
    · exact (by decide +kernel : List.ofFn (eEmbed 8 (Pi.single (0 : Fin 8) 1)) = (rootSimple .E8).getD 0 [])
  have hKdiag : ∀ i : Fin m, eCartan m i i = 2 := by
    rcases hm with rfl | rfl | rfl <;> decide +kernel
  exact
    { K_symm := by rcases hm with rfl | rfl | rfl <;> decide +kernel
      K_diag := hKdiag
      K_off := by rcases hm with rfl | rfl | rfl <;> decide +kernel
      K_pos := fun v hv => by
        have hpos : 0 < stdDot (eEmbed m v) (eEmbed m v) :=
          stdDot_self_pos fun h0 => hv (eEmbed_inj m hm (h0.trans (by ext k; simp [eEmbed])))
        rw [eEmbed_dot_eq m hm] at hpos; omega
      highest := θ
      highest_norm := by rcases hm with rfl | rfl | rfl <;> decide +kernel
      simple_highest := by rcases hm with rfl | rfl | rfl <;> decide +kernel
      weyl := fun i => (w_list.getD i.val 0 : ℝ)
      weyl_pos := by
        have hint : ∀ i : Fin m, 0 < ∑ j : Fin m, w_list.getD j.val 0 * eCartan m j i := by
          rcases hm with rfl | rfl | rfl <;> decide +kernel
        intro i
        have hR : (0 : ℝ) < ((∑ j : Fin m, w_list.getD j.val 0 * eCartan m j i : ℤ) : ℝ) := by
          exact_mod_cast hint i
        simpa [Int.cast_sum, Int.cast_mul] using hR
      orbit_simple := fun α hα => by
        have hmem := IntListTree.mem_toList_of_mem (eEmbed_mem_tree m hm α hα)
        obtain ⟨w, hw⟩ := hok_mem (List.ofFn (eEmbed m α)) hmem
        refine ⟨w, ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩, ?_⟩
        apply eEmbed_inj m hm
        apply List.ofFn_injective
        rw [hword_emb, h0_emb]; exact hw
      orbit_highest := fun α hα => by
        have hmem := IntListTree.mem_toList_of_mem (eEmbed_mem_tree m hm α hα)
        obtain ⟨w, hw⟩ := hok_mem (List.ofFn (eEmbed m α)) hmem
        obtain ⟨wH, hwH⟩ := hok_H
        have hθ_eq : applyCartanWord (eCartan m) wH
            (Pi.single ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩ 1) = θ := by
          apply eEmbed_inj m hm; apply List.ofFn_injective
          rw [hword_emb, h0_emb, hwH, ← hθ_emb]
        have hα_eq : applyCartanWord (eCartan m) w
            (Pi.single ⟨0, by rcases hm with rfl | rfl | rfl <;> omega⟩ 1) = α := by
          apply eEmbed_inj m hm; apply List.ofFn_injective
          rw [hword_emb, h0_emb]; exact hw
        refine ⟨w ++ wH.reverse, ?_⟩
        rw [applyCartanWord_append, ← hθ_eq, applyCartanWord_reverse_cancel hKdiag, hα_eq] }

/-- Unified `CartanRootData` for EVERY `IsADECartan m K` with `2 ≤ m`. -/
def cartanRootData_of_isADECartan {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (h : IsADECartan m K) (hm2 : 2 ≤ m) : CartanRootData m K := by
  classical
  by_cases hA : K = aCartan m
  · subst hA; exact aCartan_rootData m hm2
  · by_cases hD : 4 ≤ m ∧ K = dCartan m
    · rcases hD with ⟨hm4, rfl⟩; exact dCartan_rootData m hm4
    · have hE : (m = 6 ∨ m = 7 ∨ m = 8) ∧ K = eCartan m := by
        rcases h with ⟨_, rfl⟩ | ⟨hm4, rfl⟩ | hE
        · exact (hA rfl).elim
        · exact (hD ⟨hm4, rfl⟩).elim
        · exact hE
      rcases hE with ⟨hmE, rfl⟩
      exact eCartan_rootData m hmE

/-! ### 4. Building `CoxeterStarData D.m` directly on `RationalCore.Model` (ALL ADE types) -/

/-- Intrinsic alcove star `K_Λ = {y ∈ ℝ^{D.m} | ∀ α ∈ M.realRoots, |⟨y, α⟩| ≤ 1}` of a
`RationalCore.Model`. -/
def _root_.HGM.Lorentzian.RationalCore.Model.alcoveStar {P Q : ℤ[X]} {D : InterlacingData P Q}
    {b : Bool} {a : E D} (M : Model D b a) : Set (EuclideanSpace ℝ (Fin D.m)) :=
  {y | ∀ α ∈ M.realRoots, |inner ℝ y α| ≤ 1}

/-- Direct `RootSystemData D.m` on `M.space` for any `ADEDecomposition` with component rank `m ≥ 2`. -/
def _root_.HGM.Lorentzian.RationalCore.Model.rootSystemData_of_ge_two {P Q : ℤ[X]}
    {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a) {m ℓ : ℕ}
    {K : Matrix (Fin m) (Fin m) ℤ} (hADE_K : IsADECartan m K) (hm2 : 2 ≤ m)
    (hCS : CartanSum D b a M.form m ℓ K) :
    { RS : RootSystemData D.m // ∀ α, α ∈ RS.roots ↔ α ∈ M.realRoots } := by
  classical
  let C : CartanRootData m K := cartanRootData_of_isADECartan hADE_K hm2
  let F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ) := Classical.choose hCS
  have hF_pair : ∀ x y : lattice D b a, M.form x.val y.val = ((∑ r, BZ K (F x r) (F y r) : ℤ) : ℚ) :=
    (Classical.choose_spec hCS).1
  have hF_roots : F '' {x : lattice D b a | x.val ∈ roots D b a M.form} =
      {u | ∑ r, BZ K (u r) (u r) = 2} :=
    (Classical.choose_spec hCS).2
  let embL : (Fin ℓ → Fin m → ℤ) → EuclideanSpace ℝ (Fin D.m) :=
    fun u => M.space.emb (F.symm u).val
  have hembL_add : ∀ u v, embL (u + v) = embL u + embL v := fun u v => by
    simp [embL, map_add]
  have hembL_sub : ∀ u v, embL (u - v) = embL u - embL v := fun u v => by
    simp [embL, map_sub]
  have hembL_neg : ∀ u, embL (-u) = -embL u := fun u => by
    simp [embL, map_neg]
  have hembL_smul : ∀ (c : ℤ) u, embL (c • u) = (c : ℝ) • embL u := fun c u => by
    simp only [embL, map_smul, Submodule.coe_smul]
    rw [map_zsmul]
    exact (Int.cast_smul_eq_zsmul ℝ c (M.space.emb (F.symm u).val)).symm
  have hembL_inner : ∀ u v, inner ℝ (embL u) (embL v) = ∑ r : Fin ℓ, (BZ K (u r) (v r) : ℝ) := fun u v => by
    simp only [embL, M.space.pairing, hF_pair, LinearEquiv.apply_symm_apply]
    push_cast; rfl
  have hembL_root : ∀ u, embL u ∈ M.realRoots ↔ ∑ r : Fin ℓ, BZ K (u r) (u r) = 2 := fun u => by
    rw [M.realRoots_eq_image]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have hx_eq : x = (F.symm u).val := M.space.injective hxe
      have hy_mem : (F.symm u).val ∈ roots D b a M.form := hx_eq ▸ hx
      have hmem : F (F.symm u) ∈ F '' {y : lattice D b a | y.val ∈ roots D b a M.form} :=
        ⟨F.symm u, hy_mem, rfl⟩
      rw [hF_roots] at hmem
      simpa using hmem
    · intro hu
      have hmem : u ∈ F '' {y : lattice D b a | y.val ∈ roots D b a M.form} := hF_roots.symm ▸ hu
      obtain ⟨y, hy, hyu⟩ := hmem
      refine ⟨y.val, hy, ?_⟩
      change M.space.emb y.val = M.space.emb (F.symm u).val
      rw [← hyu, LinearEquiv.symm_apply_apply]
  have hsingle_block : ∀ u : Fin ℓ → Fin m → ℤ, (∑ r : Fin ℓ, BZ K (u r) (u r) = 2) →
      ∃ (r₀ : Fin ℓ) (α : Fin m → ℤ), BZ K α α = 2 ∧ u = Pi.single r₀ α := by
    intro u hu
    have hnn : ∀ r : Fin ℓ, 0 ≤ BZ K (u r) (u r) := fun r => by
      by_cases h0 : u r = 0
      · rw [h0, BZ_zero_left]
      · exact (C.K_pos (u r) h0).le
    have hne : ∃ r₀ : Fin ℓ, u r₀ ≠ 0 := by
      by_contra! hall
      have h0 : ∑ r : Fin ℓ, BZ K (u r) (u r) = 0 := Finset.sum_eq_zero fun r _ => by rw [hall r, BZ_zero_left]
      omega
    obtain ⟨r₀, hr₀⟩ := hne
    have hge2 : 2 ≤ BZ K (u r₀) (u r₀) := C.BZ_ge_two_of_ne_zero hr₀
    have hother : ∀ r : Fin ℓ, r ≠ r₀ → u r = 0 := by
      intro r hne_r
      by_contra hnz
      have hge2' : 2 ≤ BZ K (u r) (u r) := C.BZ_ge_two_of_ne_zero hnz
      have hle : BZ K (u r₀) (u r₀) + BZ K (u r) (u r) ≤ ∑ t : Fin ℓ, BZ K (u t) (u t) := by
        have hpair : BZ K (u r₀) (u r₀) + BZ K (u r) (u r) =
            ∑ t ∈ ({r₀, r} : Finset (Fin ℓ)), BZ K (u t) (u t) :=
          (Finset.sum_pair (f := fun t => BZ K (u t) (u t)) hne_r.symm).symm
        rw [hpair]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hnn t
      omega
    have heq2 : BZ K (u r₀) (u r₀) = 2 := by
      rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [hother r hr, BZ_zero_left])
        (fun h => (h (Finset.mem_univ r₀)).elim)] at hu
      exact hu
    refine ⟨r₀, u r₀, heq2, ?_⟩
    ext r j; simp only [Pi.single_apply]
    by_cases hrr : r = r₀
    · subst hrr; simp
    · simp [hrr, hother r hrr]
  let Rfin : Finset (EuclideanSpace ℝ (Fin D.m)) := M.realRoots_finite.toFinset
  have hRfin_iff : ∀ α, α ∈ Rfin ↔ α ∈ M.realRoots := fun α => Set.Finite.mem_toFinset _
  let simpVec : Fin ℓ × Fin m → EuclideanSpace ℝ (Fin D.m) :=
    fun p => embL (Pi.single p.1 (Pi.single p.2 1))
  let highVec : Fin ℓ → EuclideanSpace ℝ (Fin D.m) :=
    fun r => embL (Pi.single r C.highest)
  have hsimp_mem : ∀ p : Fin ℓ × Fin m, simpVec p ∈ Rfin := fun p => by
    rw [hRfin_iff, hembL_root]
    rw [Finset.sum_eq_single p.1]
    · simp [BZ_single_single, C.K_diag]
    · intro r _ hr; simp [hr, BZ_zero_left]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hhigh_mem : ∀ r : Fin ℓ, highVec r ∈ Rfin := fun r => by
    rw [hRfin_iff, hembL_root]
    rw [Finset.sum_eq_single r]
    · simp [C.highest_norm]
    · intro r' _ hr'; simp [hr', BZ_zero_left]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hroots_norm : ∀ α ∈ Rfin, inner ℝ α α = 2 := fun α hα => ((hRfin_iff α).mp hα).2
  -- Action of simple reflections `reflEuc (simpVec (r, i))` on `embL (Pi.single r v)`!
  have hrefl_emb : ∀ (r : Fin ℓ) (i : Fin m) (v : Fin m → ℤ),
      reflEuc (simpVec (r, i)) (hroots_norm _ (hsimp_mem (r, i))) (embL (Pi.single r v)) =
        embL (Pi.single r (cartanRefl K i v)) := fun r i v => by
    rw [reflEuc_apply, hembL_inner]
    have hip : ∑ t : Fin ℓ,
        (BZ K ((Pi.single r v : Fin ℓ → Fin m → ℤ) t)
          ((Pi.single r (Pi.single i (1 : ℤ)) : Fin ℓ → Fin m → ℤ) t) : ℝ) =
        (BZ K v (Pi.single i 1) : ℝ) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro t _ ht; simp [ht, BZ_zero_left]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hip]
    dsimp only [simpVec, cartanRefl]
    rw [Pi.single_sub, Pi.single_smul, hembL_sub, hembL_smul]
  have hword_W0 : ∀ (r : Fin ℓ) (w : List (Fin m)),
      ∃ g ∈ Subgroup.closure (Set.range fun p : Fin ℓ × Fin m =>
        reflEuc (simpVec p) (hroots_norm _ (hsimp_mem p))),
      ∀ v : Fin m → ℤ, g (embL (Pi.single r v)) = embL (Pi.single r (applyCartanWord K w v)) := by
    intro r w; induction w with
    | nil => exact ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
    | cons i ws ih =>
      obtain ⟨g, hg, hgv⟩ := ih
      refine ⟨reflEuc (simpVec (r, i)) (hroots_norm _ (hsimp_mem (r, i))) * g,
        Subgroup.mul_mem _ (Subgroup.subset_closure ⟨(r, i), rfl⟩) hg, fun v => ?_⟩
      rw [LinearEquiv.mul_apply, hgv, hrefl_emb, applyCartanWord_cons]
  let weylV : EuclideanSpace ℝ (Fin D.m) :=
    ∑ r : Fin ℓ, ∑ j : Fin m, C.weyl j • simpVec (r, j)
  refine ⟨
    { roots := Rfin
      roots_norm := hroots_norm
      roots_neg := fun α hα => by
        rw [hRfin_iff] at hα ⊢
        exact ⟨M.realLattice.neg_mem hα.1, by rw [inner_neg_left, inner_neg_right, neg_neg, hα.2]⟩
      roots_refl_closed := fun α hα β hβ => by
        rw [hRfin_iff, M.realRoots_eq_image] at hα hβ ⊢
        obtain ⟨x, hx, rfl⟩ := hα
        obtain ⟨y, hy, rfl⟩ := hβ
        refine ⟨y - M.form x y • x, M.orbit.reflect x hx y hy, ?_⟩
        rw [map_sub, map_smul, M.space.pairing, M.normalized.symm.eq x y, Rat.cast_smul_eq_qsmul]
      ιS := Fin ℓ × Fin m
      simple := simpVec
      simple_mem := hsimp_mem
      simple_off := fun p q hpq => by
        dsimp only [simpVec]; rw [hembL_inner]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
          rw [h1, Finset.sum_eq_single q.1]
          · simp only [Pi.single_eq_same, BZ_single_single]
            rcases C.K_off p.2 q.2 h2 with h | h <;> [left; right] <;> exact_mod_cast h
          · intro r _ hr; simp [hr, BZ_zero_left]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · left; apply Finset.sum_eq_zero; intro r _
          by_cases hr : r = p.1
          · subst hr; simp [Ne.symm h1, BZ_zero_right]
          · simp [hr, BZ_zero_left]
      ιH := Fin ℓ
      highest := highVec
      highest_mem := hhigh_mem
      highest_off := fun r s hrs => by
        dsimp only [highVec]; rw [hembL_inner]
        apply Finset.sum_eq_zero; intro t _
        by_cases ht : t = r
        · subst ht; simp [Ne.symm hrs, BZ_zero_right]
        · simp [ht, BZ_zero_left]
      simple_highest := fun p s => by
        dsimp only [simpVec, highVec]; rw [hembL_inner]
        by_cases h1 : p.1 = s
        · rw [h1, Finset.sum_eq_single s]
          · simp only [Pi.single_eq_same]
            rcases C.simple_highest p.2 with h | h <;> [left; right] <;> exact_mod_cast h
          · intro t _ ht; simp [ht, BZ_zero_left]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · left; apply Finset.sum_eq_zero; intro t _
          by_cases ht : t = p.1
          · subst ht; simp [Ne.symm h1, BZ_zero_right]
          · simp [ht, BZ_zero_left]
      weylVec := weylV
      weylVec_pos := fun p => by
        dsimp only [weylV]
        rw [sum_inner, Finset.sum_eq_single p.1]
        · rw [sum_inner]
          have hterm : ∀ j : Fin m, inner ℝ (C.weyl j • simpVec (p.1, j)) (simpVec p) =
              C.weyl j * (K j p.2 : ℝ) := fun j => by
            rw [real_inner_smul_left]; dsimp only [simpVec]; rw [hembL_inner]
            rw [Finset.sum_eq_single p.1]
            · simp [BZ_single_single]
            · intro t _ ht; simp [ht, BZ_zero_left]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hterm]; exact C.weyl_pos p.2
        · intro r _ hr
          rw [sum_inner]; apply Finset.sum_eq_zero; intro j _
          rw [real_inner_smul_left]; dsimp only [simpVec]; rw [hembL_inner]
          have h0 : ∑ t : Fin ℓ,
              (BZ K ((Pi.single r (Pi.single j (1 : ℤ)) : Fin ℓ → Fin m → ℤ) t)
                ((Pi.single p.1 (Pi.single p.2 (1 : ℤ)) : Fin ℓ → Fin m → ℤ) t) : ℝ) = 0 := by
            apply Finset.sum_eq_zero; intro t _
            by_cases ht : t = r
            · subst ht; simp [hr, BZ_zero_right]
            · simp [ht, BZ_zero_left]
          rw [h0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      orbit_simple := fun α hα => by
        have hmem : α ∈ M.realRoots := (hRfin_iff α).mp hα
        obtain ⟨x, hxL, rfl⟩ := hmem.1
        change M.space.emb x ∈ M.realRoots at hmem
        let u := F ⟨x, hxL⟩
        have hu_eq : M.space.emb x = embL u := by
          change M.space.emb x = M.space.emb (F.symm (F ⟨x, hxL⟩)).val
          rw [LinearEquiv.symm_apply_apply]
        rw [hu_eq] at hmem
        obtain ⟨r₀, β, hβ2, hu_single⟩ := hsingle_block u ((hembL_root u).mp hmem)
        obtain ⟨w, i, hwi⟩ := C.orbit_simple β hβ2
        obtain ⟨g, hg, hgv⟩ := hword_W0 r₀ w
        refine ⟨g, hg, (r₀, i), ?_⟩
        change g (simpVec (r₀, i)) = M.space.emb x
        rw [hu_eq, show simpVec (r₀, i) = embL (Pi.single r₀ (Pi.single i 1)) from rfl,
          hgv, hwi, ← hu_single]
      orbit_highest := fun α hα => by
        have hmem : α ∈ M.realRoots := (hRfin_iff α).mp hα
        obtain ⟨x, hxL, rfl⟩ := hmem.1
        change M.space.emb x ∈ M.realRoots at hmem
        let u := F ⟨x, hxL⟩
        have hu_eq : M.space.emb x = embL u := by
          change M.space.emb x = M.space.emb (F.symm (F ⟨x, hxL⟩)).val
          rw [LinearEquiv.symm_apply_apply]
        rw [hu_eq] at hmem
        obtain ⟨r₀, β, hβ2, hu_single⟩ := hsingle_block u ((hembL_root u).mp hmem)
        obtain ⟨w, hw⟩ := C.orbit_highest β hβ2
        obtain ⟨g, hg, hgv⟩ := hword_W0 r₀ w
        refine ⟨g, hg, r₀, ?_⟩
        change g (highVec r₀) = M.space.emb x
        rw [hu_eq, show highVec r₀ = embL (Pi.single r₀ C.highest) from rfl,
          hgv, hw, ← hu_single] },
    hRfin_iff⟩

/-- Direct `CoxeterStarData D.m` on `M.space` for the `m = 1` (`A_1^ℓ`) case (`K = aCartan 1`). -/
private theorem exists_coxeterStarData_A1 {P Q : ℤ[X]} {D : InterlacingData P Q}
    {b : Bool} {a : E D} (M : Model D b a) {ℓ : ℕ}
    (hCS : CartanSum D b a M.form 1 ℓ (aCartan 1)) :
    ∃ cs : CoxeterStarData D.m,
      cs.C_star = {x : HatR D.m | 0 < x.2.2 ∧ (∀ α ∈ M.realRoots, |inner ℝ x.2.1 α| < x.2.2) ∧ 2 * x.2.2 < x.1} ∧
      (∀ α ∈ M.realRoots, transHatR α ∈ cs.Δ) ∧
      ADE.sphere D.m ∈ cs.Δ ∧
      (∀ g : EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m),
        (∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) →
        (∀ α ∈ M.realRoots, g α ∈ M.realRoots) →
        ∀ δ ∈ cs.Δ, liftEuc g * δ * (liftEuc g)⁻¹ ∈ cs.Δ) := by
  classical
  let F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin 1 → ℤ) := Classical.choose hCS
  have hF_pair : ∀ x y : lattice D b a, M.form x.val y.val = ((∑ r, BZ (aCartan 1) (F x r) (F y r) : ℤ) : ℚ) :=
    (Classical.choose_spec hCS).1
  have hF_roots : F '' {x : lattice D b a | x.val ∈ roots D b a M.form} =
      {u | ∑ r, BZ (aCartan 1) (u r) (u r) = 2} :=
    (Classical.choose_spec hCS).2
  have hBZ1 : ∀ u v : Fin 1 → ℤ, BZ (aCartan 1) u v = 2 * u 0 * v 0 := fun u v => by
    simp [BZ, dotProduct, Matrix.mulVec, aCartan]; ring
  let embL : (Fin ℓ → Fin 1 → ℤ) → EuclideanSpace ℝ (Fin D.m) :=
    fun u => M.space.emb (F.symm u).val
  have hembL_inner : ∀ u v, inner ℝ (embL u) (embL v) = ∑ r : Fin ℓ, 2 * (u r 0 : ℝ) * (v r 0 : ℝ) := fun u v => by
    simp only [embL, M.space.pairing, hF_pair, LinearEquiv.apply_symm_apply, hBZ1]
    push_cast; rfl
  let e : Fin ℓ → EuclideanSpace ℝ (Fin D.m) := fun r => embL (Pi.single r (fun _ => 1))
  have he_inner : ∀ r s : Fin ℓ, inner ℝ (e r) (e s) = if r = s then 2 else 0 := fun r s => by
    dsimp only [e]; rw [hembL_inner]
    by_cases hrs : r = s
    · subst hrs; rw [if_pos rfl, Finset.sum_eq_single r]
      · simp
      · intro t _ ht; simp [ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hrs]; apply Finset.sum_eq_zero; intro t _
      by_cases ht : t = r
      · subst ht; simp [Ne.symm hrs]
      · simp [ht]
  have he_norm : ∀ r, inner ℝ (e r) (e r) = 2 := fun r => by rw [he_inner r r, if_pos rfl]
  have hroots_eq : ∀ α : EuclideanSpace ℝ (Fin D.m),
      α ∈ M.realRoots ↔ ∃ r : Fin ℓ, α = e r ∨ α = -e r := by
    intro α
    constructor
    · intro hα
      obtain ⟨x, hxL, rfl⟩ := hα.1
      change M.space.emb x ∈ M.realRoots at hα
      have hroot : x ∈ roots D b a M.form := by
        refine ⟨hxL, ?_⟩
        have h2 : inner ℝ (M.space.emb x) (M.space.emb x) = 2 := hα.2
        rw [M.space.pairing] at h2; exact_mod_cast h2
      have hmem : F ⟨x, hxL⟩ ∈ {u | ∑ r, BZ (aCartan 1) (u r) (u r) = 2} :=
        hF_roots ▸ ⟨⟨x, hxL⟩, hroot, rfl⟩
      simp only [Set.mem_setOf_eq, hBZ1] at hmem
      have hsum1 : ∑ r : Fin ℓ, (F ⟨x, hxL⟩ r 0) * (F ⟨x, hxL⟩ r 0) = 1 := by
        have : 2 * ∑ r : Fin ℓ, F ⟨x, hxL⟩ r 0 * F ⟨x, hxL⟩ r 0 = 2 := by
          rw [Finset.mul_sum]; convert hmem using 2 with r; ring
        omega
      have hex : ∃ r₀ : Fin ℓ, F ⟨x, hxL⟩ r₀ 0 ≠ 0 := by
        by_contra! h0
        have : ∑ r : Fin ℓ, F ⟨x, hxL⟩ r 0 * F ⟨x, hxL⟩ r 0 = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [h0 r]
        omega
      obtain ⟨r₀, hr₀⟩ := hex
      have hsq1 : F ⟨x, hxL⟩ r₀ 0 * F ⟨x, hxL⟩ r₀ 0 = 1 ∧
          ∀ r : Fin ℓ, r ≠ r₀ → F ⟨x, hxL⟩ r 0 = 0 := by
        have hge : 1 ≤ F ⟨x, hxL⟩ r₀ 0 * F ⟨x, hxL⟩ r₀ 0 := by
          have := mul_self_pos.mpr hr₀; omega
        have hle : F ⟨x, hxL⟩ r₀ 0 * F ⟨x, hxL⟩ r₀ 0 ≤ 1 := by
          rw [← hsum1]
          exact Finset.single_le_sum (f := fun r : Fin ℓ => F ⟨x, hxL⟩ r 0 * F ⟨x, hxL⟩ r 0)
            (fun r _ => mul_self_nonneg _) (Finset.mem_univ r₀)
        refine ⟨by omega, fun r hr => ?_⟩
        by_contra hnz
        have hge2 : 1 ≤ F ⟨x, hxL⟩ r 0 * F ⟨x, hxL⟩ r 0 := by
          have := mul_self_pos.mpr hnz; omega
        have hpair : F ⟨x, hxL⟩ r₀ 0 * F ⟨x, hxL⟩ r₀ 0 + F ⟨x, hxL⟩ r 0 * F ⟨x, hxL⟩ r 0 ≤ 1 := by
          have hpair_eq : F ⟨x, hxL⟩ r₀ 0 * F ⟨x, hxL⟩ r₀ 0 + F ⟨x, hxL⟩ r 0 * F ⟨x, hxL⟩ r 0 =
              ∑ t ∈ ({r₀, r} : Finset (Fin ℓ)), F ⟨x, hxL⟩ t 0 * F ⟨x, hxL⟩ t 0 :=
            (Finset.sum_pair (f := fun t => F ⟨x, hxL⟩ t 0 * F ⟨x, hxL⟩ t 0) hr.symm).symm
          rw [← hsum1, hpair_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => mul_self_nonneg _
        omega
      have hpm : F ⟨x, hxL⟩ r₀ 0 = 1 ∨ F ⟨x, hxL⟩ r₀ 0 = -1 := by
        have : (F ⟨x, hxL⟩ r₀ 0 - 1) * (F ⟨x, hxL⟩ r₀ 0 + 1) = 0 := by linarith [hsq1.1]
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
      have hFx_eq : M.space.emb x = embL (F ⟨x, hxL⟩) := by
        change M.space.emb x = M.space.emb (F.symm (F ⟨x, hxL⟩)).val
        rw [LinearEquiv.symm_apply_apply]
      change ∃ r, M.space.emb x = e r ∨ M.space.emb x = -e r
      rw [hFx_eq]
      refine ⟨r₀, ?_⟩
      rcases hpm with h1 | h1
      · left
        have heq : F ⟨x, hxL⟩ = Pi.single r₀ (fun _ => 1) := by
          ext r j; fin_cases j; simp only [Pi.single_apply]
          by_cases hr : r = r₀
          · subst hr; simp [h1]
          · simp [hr, hsq1.2 r hr]
        rw [heq]
      · right
        have heq : F ⟨x, hxL⟩ = -Pi.single r₀ (fun _ => 1) := by
          ext r j; fin_cases j; simp only [Pi.neg_apply, Pi.single_apply]
          by_cases hr : r = r₀
          · subst hr; simp [h1]
          · simp [hr, hsq1.2 r hr]
        rw [heq]; simp [embL, e, map_neg]
    · rintro ⟨r, rfl | rfl⟩
      · exact ⟨⟨(F.symm (Pi.single r (fun _ => 1))).val, (F.symm _).property, rfl⟩, he_norm r⟩
      · exact ⟨M.realLattice.neg_mem ⟨(F.symm (Pi.single r (fun _ => 1))).val, (F.symm _).property, rfl⟩,
          by rw [inner_neg_left, inner_neg_right, neg_neg, he_norm r]⟩
  let wallR : (Fin ℓ ⊕ Fin ℓ ⊕ Unit) → HatR D.m
    | Sum.inl r => (0, -e r, 0)
    | Sum.inr (Sum.inl r) => (2, e r, 0)
    | Sum.inr (Sum.inr ()) => (-2, 0, 1)
  have hwall_diag : ∀ idx, Q2R D.m (wallR idx) (wallR idx) = -2 := by
    rintro (r | r | ⟨⟩)
    · simp only [wallR, Q2R_apply, inner_neg_left, inner_neg_right, neg_neg, he_norm]; norm_num
    · simp only [wallR, Q2R_apply, he_norm]; norm_num
    · simp only [wallR, Q2R_apply, inner_zero_right]; norm_num
  have hwall_off : ∀ x y, x ≠ y →
      Q2R D.m (wallR x) (wallR y) = 0 ∨ Q2R D.m (wallR x) (wallR y) = 1 ∨ 2 ≤ Q2R D.m (wallR x) (wallR y) := by
    rintro (r | r | ⟨⟩) (s | s | ⟨⟩) hxy
    · have hrs : r ≠ s := fun h => hxy (by rw [h])
      left; simp only [wallR, Q2R_apply, inner_neg_left, inner_neg_right, neg_neg, he_inner, if_neg hrs]; norm_num
    · by_cases hrs : r = s
      · subst hrs; right; right; simp only [wallR, Q2R_apply, inner_neg_left, he_norm]; norm_num
      · left; simp only [wallR, Q2R_apply, inner_neg_left, he_inner, if_neg hrs]; norm_num
    · left; simp only [wallR, Q2R_apply, inner_zero_right]; norm_num
    · by_cases hrs : r = s
      · subst hrs; right; right; simp only [wallR, Q2R_apply, inner_neg_right, he_norm]; norm_num
      · left; simp only [wallR, Q2R_apply, inner_neg_right, he_inner, if_neg hrs]; norm_num
    · have hrs : r ≠ s := fun h => hxy (by rw [h])
      left; simp only [wallR, Q2R_apply, he_inner, if_neg hrs]; norm_num
    · right; left; simp only [wallR, Q2R_apply, inner_zero_right]; norm_num
    · left; simp only [wallR, Q2R_apply, inner_zero_left]; norm_num
    · right; left; simp only [wallR, Q2R_apply, inner_zero_left]; norm_num
    · exact (hxy rfl).elim
  let W0Euc : Subgroup (EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m)) :=
    Subgroup.closure (Set.range fun r : Fin ℓ => reflEuc (e r) (he_norm r))
  -- Every `s : Fin ℓ → Bool` defines a product `flipOf s ∈ W0Euc` flipping `e r` iff `s r = true`!
  let flipOf : (Fin ℓ → Bool) → (EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m)) :=
    fun s => (List.finRange ℓ).foldr (fun r acc => if s r then reflEuc (e r) (he_norm r) * acc else acc) 1
  have hflip_mem : ∀ s, flipOf s ∈ W0Euc := fun s => by
    have hgo : ∀ L : List (Fin ℓ),
        L.foldr (fun r acc => if s r then reflEuc (e r) (he_norm r) * acc else acc) 1 ∈ W0Euc := by
      intro L; induction L with
      | nil => exact W0Euc.one_mem
      | cons r rs ih =>
        dsimp only [List.foldr_cons]; split_ifs
        · exact W0Euc.mul_mem (Subgroup.subset_closure ⟨r, rfl⟩) ih
        · exact ih
    exact hgo _
  have hflip_inner : ∀ (s : Fin ℓ → Bool) (r : Fin ℓ) (u : EuclideanSpace ℝ (Fin D.m)),
      inner ℝ (flipOf s u) (e r) = if s r then -inner ℝ u (e r) else inner ℝ u (e r) := by
    intro s r u
    have hgo : ∀ (L : List (Fin ℓ)), L.Nodup → ∀ v,
        inner ℝ ((L.foldr (fun t acc => if s t then reflEuc (e t) (he_norm t) * acc else acc) 1) v) (e r) =
          if r ∈ L ∧ s r then -inner ℝ v (e r) else inner ℝ v (e r) := by
      intro L hnd; induction L with
      | nil => intro v; simp
      | cons t ts ih =>
        rw [List.nodup_cons] at hnd
        intro v
        dsimp only [List.foldr_cons]
        by_cases hrt : r = t
        · subst hrt
          have hnot : r ∉ ts := hnd.1
          by_cases hsr : s r = true
          · rw [if_pos hsr, if_pos ⟨List.mem_cons_self, hsr⟩, LinearEquiv.mul_apply, reflEuc_apply,
              inner_sub_left, real_inner_smul_left, he_norm r, ih hnd.2 v, if_neg (by simp [hnot])]; ring
          · rw [if_neg hsr, if_neg (by simp [hsr]), ih hnd.2 v, if_neg (by simp [hnot])]
        · have hmem : (r ∈ t :: ts ∧ s r) ↔ (r ∈ ts ∧ s r) := by simp [hrt]
          rw [if_congr hmem rfl rfl]
          by_cases hst : s t = true
          · rw [if_pos hst, LinearEquiv.mul_apply, reflEuc_apply, inner_sub_left, real_inner_smul_left,
              he_inner t r, if_neg (Ne.symm hrt), mul_zero, sub_zero, ih hnd.2 v]
          · rw [if_neg hst, ih hnd.2 v]
    have h := hgo (List.finRange ℓ) (List.nodup_finRange ℓ) u
    simpa [flipOf, List.mem_finRange] using h
  have hW0_isom : ∀ w ∈ W0Euc, ∀ u v, inner ℝ (w u) (w v) = inner ℝ u v := by
    intro w hw; induction hw using Subgroup.closure_induction with
    | mem _ h => obtain ⟨t, rfl⟩ := h; exact reflEuc_isom _ _
    | one => exact fun _ _ => rfl
    | mul a b _ _ ha hb => exact fun u v => (ha _ _).trans (hb u v)
    | inv a _ ha => intro u v; have := ha (a.symm u) (a.symm v); simpa using this.symm
  have hflip_apply_e : ∀ (s : Fin ℓ → Bool) (r : Fin ℓ),
      flipOf s (e r) = if s r then -e r else e r := fun s r => by
    have h0 : inner ℝ (flipOf s (e r) - (if s r then -e r else e r))
        (flipOf s (e r) - (if s r then -e r else e r)) = 0 := by
      have hfi : inner ℝ (flipOf s (e r)) (e r) = if s r then -2 else 2 := by
        rw [hflip_inner s r (e r), he_norm r]
      have hfi' : inner ℝ (e r) (flipOf s (e r)) = if s r then -2 else 2 := by
        rw [real_inner_comm, hfi]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hW0_isom _ (hflip_mem s)]
      cases hsr : s r
      · simp only [Bool.false_eq_true, ↓reduceIte, hfi, hfi', hsr, he_norm]; ring
      · simp only [↓reduceIte, inner_neg_left, inner_neg_right, neg_neg, hfi, hfi', hsr, he_norm]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hW0_fin : (W0Euc : Set (EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m))).Finite := by
    have hsub : (W0Euc : Set _) ⊆ Set.range flipOf := by
      intro g hg
      have hact : ∀ w ∈ W0Euc, ∃ s : Fin ℓ → Bool, ∀ r : Fin ℓ, w (e r) = if s r then -e r else e r := by
        intro w hw; induction hw using Subgroup.closure_induction with
        | mem _ h =>
          obtain ⟨r₀, rfl⟩ := h
          refine ⟨fun r => decide (r = r₀), fun r => ?_⟩
          rw [reflEuc_apply, he_inner r r₀]
          by_cases hrr : r = r₀
          · subst hrr; simp; module
          · simp [hrr]
        | one => exact ⟨fun _ => false, fun _ => by simp⟩
        | mul a b _ _ ha hb =>
          obtain ⟨sa, hsa⟩ := ha; obtain ⟨sb, hsb⟩ := hb
          refine ⟨fun r => xor (sa r) (sb r), fun r => ?_⟩
          rw [LinearEquiv.mul_apply, hsb r]
          cases ha' : sa r <;> cases hb' : sb r <;> simp [hsa r, ha', hb', map_neg]
        | inv a _ ha =>
          obtain ⟨sa, hsa⟩ := ha
          refine ⟨sa, fun r => ?_⟩
          apply a.injective
          change a (a.symm (e r)) = a (if sa r then -e r else e r)
          rw [a.apply_symm_apply]
          cases h : sa r <;> simp [hsa r, h, map_neg]
      obtain ⟨s, hs⟩ := hact g hg
      refine ⟨s, ?_⟩
      apply LinearEquiv.toLinearMap_injective
      apply LinearMap.ext_on M.realRoots_spanning
      intro α hα
      obtain ⟨r, rfl | rfl⟩ := (hroots_eq α).mp hα
      · change flipOf s (e r) = g (e r)
        rw [hflip_apply_e s r, hs r]
      · change flipOf s (-e r) = g (-e r)
        rw [map_neg, map_neg, hflip_apply_e s r, hs r]
    exact (Set.finite_range flipOf).subset hsub
  let cs : CoxeterStarData D.m :=
    { ι := Fin ℓ ⊕ Fin ℓ ⊕ Unit
      r := wallR
      r_diag := hwall_diag
      r_off := hwall_off
      W0 := liftEuc '' (W0Euc : Set _)
      W0_finite := hW0_fin.image _
      W0_sub_Δ := by
        rintro _ ⟨w, hw, rfl⟩
        induction hw using Subgroup.closure_induction with
        | mem _ h =>
          obtain ⟨r, rfl⟩ := h
          rw [liftEuc_reflEuc]
          exact Subgroup.subset_closure ⟨Sum.inl r, rfl⟩
        | one => rw [liftEuc_one]; exact Subgroup.one_mem _
        | mul a b _ _ ha hb => rw [liftEuc_mul]; exact Subgroup.mul_mem _ ha hb
        | inv a _ ha => rw [liftEuc_inv]; exact Subgroup.inv_mem _ ha
      C_star := {x : HatR D.m | 0 < x.2.2 ∧ (∀ α ∈ M.realRoots, |inner ℝ x.2.1 α| < x.2.2) ∧ 2 * x.2.2 < x.1}
      C_star_open := by
        have h1 : IsOpen {x : HatR D.m | 0 < x.2.2} :=
          isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
        have h2 : IsOpen {x : HatR D.m | 2 * x.2.2 < x.1} :=
          isOpen_lt (continuous_const.mul (continuous_snd.comp continuous_snd)) continuous_fst
        have h3 : IsOpen {x : HatR D.m | ∀ α ∈ M.realRoots, |inner ℝ x.2.1 α| < x.2.2} := by
          have : {x : HatR D.m | ∀ α ∈ M.realRoots, |inner ℝ x.2.1 α| < x.2.2} =
              ⋂ α : M.realRoots_finite.toFinset, {x : HatR D.m | |inner ℝ x.2.1 α.val| < x.2.2} := by
            ext x; simp
          rw [this]
          refine isOpen_iInter_of_finite fun α =>
            isOpen_lt (((continuous_fst.comp continuous_snd).inner continuous_const).abs)
              (continuous_snd.comp continuous_snd)
        exact h1.inter (h3.inter h2)
      C_star_cone := fun c hc x hx =>
        ⟨mul_pos hc hx.1,
         fun α hα => by
           change |inner ℝ (c • x.2.1) α| < c * x.2.2
           rw [real_inner_smul_left, abs_mul, abs_of_pos hc]
           exact mul_lt_mul_of_pos_left (hx.2.1 α hα) hc,
         by change 2 * (c * x.2.2) < c * x.1; nlinarith [hx.2.2]⟩
      C_star_future := fun x hx => by
        change 0 < (x.1 + x.2.2) / 2; linarith [hx.1, hx.2.2]
      walls := M.realRoots_finite.toFinset.image fun α =>
        { toFun := fun x => inner ℝ x.2.1 α
          map_add' := fun u v => inner_add_left u.2.1 v.2.1 α
          map_smul' := fun c u => real_inner_smul_left u.2.1 α c }
      walls_ne_zero := by
        intro f hf
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
        intro h0
        have hev := LinearMap.congr_fun h0 (0, α, 0)
        have h2 : inner ℝ α α = 2 := ((Set.Finite.mem_toFinset _).mp hα).2
        change inner ℝ α α = 0 at hev
        linarith
      chamber_cover := fun x hx hoff => by
        let s : Fin ℓ → Bool := fun r => decide (inner ℝ x.2.1 (e r) < 0)
        refine ⟨liftEuc (flipOf s), ⟨flipOf s, hflip_mem s, rfl⟩, ?_⟩
        rintro (r | r | ⟨⟩)
        · change 0 < Q2R D.m (x.1, flipOf s x.2.1, x.2.2) (0, -e r, 0)
          simp only [Q2R_apply, inner_neg_right, mul_zero, add_zero, zero_sub, hflip_inner]
          have hne : inner ℝ x.2.1 (e r) ≠ 0 := by
            apply hoff _ (Finset.mem_image.mpr ⟨e r,
              (Set.Finite.mem_toFinset _).mpr ((hroots_eq _).mpr ⟨r, Or.inl rfl⟩), rfl⟩)
          by_cases hlt : inner ℝ x.2.1 (e r) < 0
          · have hs : s r = true := decide_eq_true hlt
            rw [if_pos hs]; linarith
          · have hs : s r = false := decide_eq_false hlt
            have hpos : 0 < inner ℝ x.2.1 (e r) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
            rw [if_neg (by simp [hs])]; linarith
        · change 0 < Q2R D.m (x.1, flipOf s x.2.1, x.2.2) (2, e r, 0)
          simp only [Q2R_apply, mul_zero, zero_add, hflip_inner]
          have hlt := hx.2.1 (e r) ((hroots_eq _).mpr ⟨r, Or.inl rfl⟩)
          have habs := abs_lt.mp hlt
          dsimp only [s]; split_ifs <;> linarith
        · change 0 < Q2R D.m (x.1, flipOf s x.2.1, x.2.2) (-2, 0, 1)
          simp only [Q2R_apply, inner_zero_right]; linarith [hx.2.2] }
  have htrans : ∀ α ∈ M.realRoots, transHatR α ∈ cs.Δ := by
    intro α hα
    obtain ⟨r, rfl | rfl⟩ := (hroots_eq α).mp hα
    · rw [← rootRefl_aff_mul_reflEuc_eq_transHatR (e r) (he_norm r)]
      exact cs.Δ.mul_mem (Subgroup.subset_closure ⟨Sum.inr (Sum.inl r), rfl⟩)
        (cs.W0_sub_Δ ⟨_, Subgroup.subset_closure ⟨r, rfl⟩, rfl⟩)
    · have hinv : transHatR (-e r) = (transHatR (e r))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← transHatR_add, neg_add_cancel]; apply LinearEquiv.ext; intro x; simp [transHatR, XHatR]
      rw [hinv]
      exact cs.Δ.inv_mem (by
        rw [← rootRefl_aff_mul_reflEuc_eq_transHatR (e r) (he_norm r)]
        exact cs.Δ.mul_mem (Subgroup.subset_closure ⟨Sum.inr (Sum.inl r), rfl⟩)
          (cs.W0_sub_Δ ⟨_, Subgroup.subset_closure ⟨r, rfl⟩, rfl⟩))
  refine ⟨cs, rfl, htrans, Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩, ?_⟩
  intro g hg_isom hg_roots δ hδ
  induction hδ using Subgroup.closure_induction with
  | mem _ hmem =>
    obtain ⟨idx, rfl⟩ := hmem
    have hconj_refl : ∀ (v : HatR D.m) (hv : Q2R D.m v v = -2),
        liftEuc g * rootReflEquiv (Q2R D.m) v hv * (liftEuc g)⁻¹ =
          rootReflEquiv (Q2R D.m) (liftEuc g v) (by rw [liftEuc_isom hg_isom, hv]) := by
      intro v hv; apply LinearEquiv.ext; intro x
      simp only [LinearEquiv.mul_apply, rootReflEquiv_apply, map_add, map_smul]
      have h1 : liftEuc g ((liftEuc g)⁻¹ x) = x := by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      have h2 : Q2R D.m ((liftEuc g)⁻¹ x) v = Q2R D.m x (liftEuc g v) := by
        rw [← liftEuc_isom hg_isom, h1]
      rw [h1, h2]
    rw [hconj_refl]
    rcases idx with r | r | ⟨⟩
    · have hgr : g (e r) ∈ M.realRoots := hg_roots _ ((hroots_eq _).mpr ⟨r, Or.inl rfl⟩)
      obtain ⟨s, hgs | hgs⟩ := (hroots_eq _).mp hgr
      · have heq : rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inl r)))
            (by rw [liftEuc_isom hg_isom]; exact hwall_diag (Sum.inl r)) =
            rootReflEquiv (Q2R D.m) (wallR (Sum.inl s)) (hwall_diag (Sum.inl s)) := by
          apply LinearEquiv.ext; intro x; simp [wallR, rootReflEquiv_apply, hgs]
        change rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inl r))) _ ∈ cs.Δ
        rw [heq]; exact Subgroup.subset_closure ⟨Sum.inl s, rfl⟩
      · have heq : rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inl r)))
            (by rw [liftEuc_isom hg_isom]; exact hwall_diag (Sum.inl r)) =
            rootReflEquiv (Q2R D.m) (wallR (Sum.inl s)) (hwall_diag (Sum.inl s)) := by
          apply LinearEquiv.ext; intro x
          simp only [wallR, liftEuc_apply, map_neg, hgs, neg_neg, rootReflEquiv_apply, Q2R_apply,
            inner_neg_right, mul_zero, add_zero, zero_sub, Prod.smul_mk, smul_zero, smul_neg]
          refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
          simp only [Prod.snd_add, Prod.fst_add]
          have h1 : -(2 * inner ℝ x.2.1 (e s)) / 2 = -inner ℝ x.2.1 (e s) := by ring
          have h2 : -(2 * -inner ℝ x.2.1 (e s)) / 2 = inner ℝ x.2.1 (e s) := by ring
          rw [h1, h2]; module
        change rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inl r))) _ ∈ cs.Δ
        rw [heq]; exact Subgroup.subset_closure ⟨Sum.inl s, rfl⟩
    · have hgr : g (e r) ∈ M.realRoots := hg_roots _ ((hroots_eq _).mpr ⟨r, Or.inl rfl⟩)
      have haff_eq : rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inr (Sum.inl r))))
          (by rw [liftEuc_isom hg_isom]; exact hwall_diag (Sum.inr (Sum.inl r))) =
          transHatR (g (e r)) * liftEuc (reflEuc (g (e r)) hgr.2) := by
        have hmul := rootRefl_aff_mul_reflEuc_eq_transHatR (g (e r)) hgr.2
        have hsq : liftEuc (reflEuc (g (e r)) hgr.2) * liftEuc (reflEuc (g (e r)) hgr.2) = 1 := by
          rw [← liftEuc_mul, reflEuc_sq, liftEuc_one]
        have h1 : rootReflEquiv (Q2R D.m) (2, g (e r), 0)
            (by simp only [Q2R_apply, hgr.2]; norm_num) =
            transHatR (g (e r)) * liftEuc (reflEuc (g (e r)) hgr.2) := by
          rw [← hmul, mul_assoc, hsq, mul_one]
        rw [← h1]; apply LinearEquiv.ext; intro x; simp [wallR, rootReflEquiv_apply]
      change rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inr (Sum.inl r)))) _ ∈ cs.Δ
      rw [haff_eq]
      obtain ⟨s, hgs | hgs⟩ := (hroots_eq _).mp hgr
      · have hre : reflEuc (g (e r)) hgr.2 = reflEuc (e s) (he_norm s) := by
          apply LinearEquiv.ext; intro u; simp [reflEuc_apply, hgs]
        rw [hre]
        exact cs.Δ.mul_mem (htrans _ hgr) (cs.W0_sub_Δ ⟨_, Subgroup.subset_closure ⟨s, rfl⟩, rfl⟩)
      · have hre : reflEuc (g (e r)) hgr.2 = reflEuc (e s) (he_norm s) := by
          apply LinearEquiv.ext; intro u; simp [reflEuc_apply, hgs]
        rw [hre]
        exact cs.Δ.mul_mem (htrans _ hgr) (cs.W0_sub_Δ ⟨_, Subgroup.subset_closure ⟨s, rfl⟩, rfl⟩)
    · have heq : rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inr (Sum.inr ()))))
          (by rw [liftEuc_isom hg_isom]; exact hwall_diag (Sum.inr (Sum.inr ()))) =
          rootReflEquiv (Q2R D.m) (wallR (Sum.inr (Sum.inr ()))) (hwall_diag (Sum.inr (Sum.inr ()))) := by
        apply LinearEquiv.ext; intro x; simp [wallR, liftEuc, rootReflEquiv_apply]
      change rootReflEquiv (Q2R D.m) (liftEuc g (wallR (Sum.inr (Sum.inr ())))) _ ∈ cs.Δ
      rw [heq]; exact Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : liftEuc g * (a * b) * (liftEuc g)⁻¹ =
        (liftEuc g * a * (liftEuc g)⁻¹) * (liftEuc g * b * (liftEuc g)⁻¹) := by group
    rw [this]; exact cs.Δ.mul_mem ha hb
  | inv a _ ha =>
    have : liftEuc g * a⁻¹ * (liftEuc g)⁻¹ = (liftEuc g * a * (liftEuc g)⁻¹)⁻¹ := by group
    rw [this]; exact cs.Δ.inv_mem ha

/-- **Universal Intrinsic Coxeter Star Theorem on `RationalCore.Model`**:
For EVERY `M : RationalCore.Model D b a` with `ADEDecomposition D b a M.form` (covering ALL ADE
types `A_m` (`m ≥ 1`), `D_m` (`m ≥ 4`), `E_6, E_7, E_8` and every dilation `ℓ ≥ 1`), constructs
`cs : CoxeterStarData D.m` directly on `M.space` with exact open star cone `cs.C_star` matching
`M.alcoveStar`, containing all root translations and hemisphere reflection, and normalized by
every root-preserving orthogonal symmetry. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.exists_coxeterStarData {P Q : ℤ[X]}
    {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) (hADE : ADEDecomposition D b a M.form) :
    ∃ cs : CoxeterStarData D.m,
      cs.C_star = {x : HatR D.m | 0 < x.2.2 ∧ (∀ α ∈ M.realRoots, |inner ℝ x.2.1 α| < x.2.2) ∧ 2 * x.2.2 < x.1} ∧
      (∀ α ∈ M.realRoots, transHatR α ∈ cs.Δ) ∧
      ADE.sphere D.m ∈ cs.Δ ∧
      (∀ g : EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m),
        (∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) →
        (∀ α ∈ M.realRoots, g α ∈ M.realRoots) →
        ∀ δ ∈ cs.Δ, liftEuc g * δ * (liftEuc g)⁻¹ ∈ cs.Δ) := by
  obtain ⟨m, ℓ, K, _, _, hK, hCS⟩ := hADE
  by_cases hm1 : m = 1
  · subst hm1
    have hK1 : K = aCartan 1 := by
      rcases hK with ⟨_, rfl⟩ | ⟨h4, _⟩ | ⟨hE, _⟩
      · rfl
      · omega
      · omega
    subst hK1
    exact exists_coxeterStarData_A1 M hCS
  · have hm2 : 2 ≤ m := by
      rcases hK with ⟨h1, _⟩ | ⟨h4, _⟩ | ⟨hE, _⟩ <;> omega
    obtain ⟨RS, hRS⟩ := M.rootSystemData_of_ge_two hK hm2 hCS
    refine ⟨RS.toCoxeterStarData, ?_, ?_, ?_, ?_⟩
    · ext x; simp [RootSystemData.toCoxeterStarData, RootSystemData.CStar, hRS]
    · intro α hα; exact RS.transHatR_root_mem_Δ ((hRS α).mpr hα)
    · exact Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩
    · intro g hg_isom hg_roots δ hδ
      exact RS.aut_normalizes_Δ hg_isom (fun α hα => (hRS _).mpr (hg_roots α ((hRS α).mp hα))) hδ

/-! ### 5. Corollary 8.4 (`cor:star-witness`) directly on `RationalCore.Model` -/

private theorem alcoveStar_scale {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) (y : EuclideanSpace ℝ (Fin D.m))
    (hy : y ∈ M.alcoveStar) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • y ∈ interior M.alcoveStar := by
  let U : Set (EuclideanSpace ℝ (Fin D.m)) := {u | ∀ α ∈ M.realRoots, |inner ℝ u α| < 1}
  have hU_open : IsOpen U := by
    have : U = ⋂ α : M.realRoots_finite.toFinset, {u : EuclideanSpace ℝ (Fin D.m) | |inner ℝ u α.val| < 1} := by
      ext u; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun α => isOpen_lt ((continuous_id.inner continuous_const).abs) continuous_const
  have hU_sub : U ⊆ M.alcoveStar := fun u hu α hα => (hu α hα).le
  have ht_mem : t • y ∈ U := fun α hα => by
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg ht0]; nlinarith [hy α hα]
  exact interior_maximal hU_sub hU_open ht_mem

private theorem alcoveStar_interior_sub {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) :
    interior M.alcoveStar ⊆ {u : EuclideanSpace ℝ (Fin D.m) | ∀ α ∈ M.realRoots, |inner ℝ u α| < 1} := by
  intro u hu α hα
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  let s : ℝ := if 0 ≤ inner ℝ u α then 1 else -1
  let v : EuclideanSpace ℝ (Fin D.m) := u + (ε / 4) • (s • α)
  have hα_norm : ‖α‖ ≤ 2 := by
    have hsq : ‖α‖ ^ 2 = 2 := by rw [← real_inner_self_eq_norm_sq, hα.2]
    nlinarith [norm_nonneg α]
  have hv_dist : dist v u < ε := by
    rw [dist_eq_norm, show v - u = (ε / 4) • (s • α) by simp [v],
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    rw [hs, one_mul]; nlinarith
  have hv_le := interior_subset (hball hv_dist) α hα
  have hv_ip : inner ℝ v α = inner ℝ u α + (ε / 2) * s := by
    simp only [v, inner_add_left, real_inner_smul_left, hα.2]; ring
  rw [hv_ip] at hv_le; dsimp [s] at hv_le
  split_ifs at hv_le with hnn
  · rw [abs_of_nonneg hnn]; rw [abs_of_nonneg (by linarith)] at hv_le; linarith
  · have hneg : inner ℝ u α < 0 := lt_of_not_ge hnn
    rw [abs_of_neg hneg]; rw [abs_of_neg (by linarith)] at hv_le; linarith

private theorem alcoveStar_convex {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) : Convex ℝ M.alcoveStar := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum α hα
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc |c₁ * inner ℝ x α + c₂ * inner ℝ y α|
      ≤ |c₁ * inner ℝ x α| + |c₂ * inner ℝ y α| := abs_add_le _ _
    _ = c₁ * |inner ℝ x α| + c₂ * |inner ℝ y α| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
    _ ≤ c₁ * 1 + c₂ * 1 := by nlinarith [hx α hα, hy α hα]
    _ = 1 := by linarith

/-- Shared core engine for **Corollary 8.4 (`cor:star-witness`)** on `RationalCore.Model`:
from ANY boundary witness `y' ∈ interior M.alcoveStar` with `‖y'‖² > 2` and `bdryHat y' ∈ M.space.vertical.orbitSpan`,
deduces Lorentzian signature, Zariski density, and thinness of `T`. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.thin_of_boundary_star_witness {P Q : ℤ[X]}
    {D : InterlacingData P Q}
    {r : EndpointSurgery} {a : E D} (M : Model D (firstCore r) a)
    (hADE : ADEDecomposition D (firstCore r) a M.form)
    (T : HGM.Triple) (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (y' : EuclideanSpace ℝ (Fin D.m))
    (hy'_V : bdryHat y' ∈ M.space.vertical.orbitSpan)
    (hy'_int : y' ∈ interior M.alcoveStar) (hy'_2 : 2 < inner ℝ y' y') :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T p q hp hq := by
  have hU : UniversalConclusion M T := M.universal_conclusion hs ho hd
  obtain ⟨cs, hCstar, htrans, hsphere, hnorm⟩ := M.exists_coxeterStarData hADE
  have hβ_ne : M.space.vertical.β ≠ 0 := by
    intro hz
    have hδ := hU.shape.positive_gap
    rw [hU.shape.realization.traceFormula, hz, inner_zero_left] at hδ
    linarith
  have hadm : T.Admissible := hU.lorentzian.1
  let V := M.space.vertical.orbitSpan
  have he_mem : eHatR D.m ∈ V := M.space.vertical.orbitE.property
  have hX_inv : ∀ v ∈ V, XHatR M.space.R M.space.hR M.space.vertical.β v ∈ V := fun v hv => by
    exact (M.space.vertical.orbitX ⟨v, hv⟩).property
  have hX_inv_symm : ∀ v ∈ V, (XHatR M.space.R M.space.hR M.space.vertical.β).symm v ∈ V := fun v hv => by
    exact (M.space.vertical.orbitX.symm ⟨v, hv⟩).property
  have hann : ∀ v ∈ V, Polynomial.aeval (XHatR M.space.R M.space.hR M.space.vertical.β).toLinearMap T.delta v = 0 := by
    obtain ⟨F, _, _, hFX, _, _⟩ := hU.embedding
    intro v hv
    let u := F.symm ⟨v, hv⟩
    have hv_eq : v = (F u).val := congrArg Subtype.val (F.apply_symm_apply ⟨v, hv⟩).symm
    have hpow : ∀ k : ℕ, ((XHatR M.space.R M.space.hR M.space.vertical.β).toLinearMap ^ k) (F u).val =
        (F ((T.system.X.toLinearMap ^ k) u)).val := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        exact (congrArg Subtype.val (hFX ((T.system.X.toLinearMap ^ k) u))).symm
    have haeval : ∀ P : ℝ[X],
        Polynomial.aeval (XHatR M.space.R M.space.hR M.space.vertical.β).toLinearMap P (F u).val =
          (F (Polynomial.aeval T.system.X.toLinearMap P u)).val := fun P => by
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | monomial k c =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, map_smul, Submodule.coe_smul, hpow]
    rw [hv_eq, haeval, HGM.Lorentzian.aeval_X_delta_eq_zero T, LinearMap.zero_apply, map_zero]; rfl
  have hmom : ∀ k : ℕ,
      Q2R D.m (eHatR D.m) (((XHatR M.space.R M.space.hR M.space.vertical.β) ^ k) (eHatR D.m)) =
        PowerSeries.coeff k (1 + T.functionSeries) := by
    intro k
    have hser := hU.series.2
    have hm := hU.shape.realization.moments k
    exact hm
  have hV_dim : Module.finrank ℝ V ≤ T.d := by
    rw [hU.shape.realization.dimension]
  -- Subgroup `H_hat = M.rotations` (generated by `lift M.space.R` and `lift (-I)`):
  have hH_fin : (M.rotations : Set (HatR D.m ≃ₗ[ℝ] HatR D.m)).Finite := M.rotations_finite
  have hrot_lift : ∀ g ∈ M.rotations,
      ∃ A : EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m),
        (∀ u v, inner ℝ (A u) (A v) = inner ℝ u v) ∧
        (∀ α ∈ M.realRoots, A α ∈ M.realRoots) ∧
        g = liftEuc A := by
    intro g hg
    have hle : M.rotations ≤
        { carrier := {x | ∃ A : EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m),
            (∀ u v, inner ℝ (A u) (A v) = inner ℝ u v) ∧
            (∀ α ∈ M.realRoots, A α ∈ M.realRoots) ∧ x = liftEuc A}
          one_mem' := ⟨1, fun _ _ => rfl, fun _ h => h, liftEuc_one.symm⟩
          mul_mem' := by
            rintro _ _ ⟨A, hAi, hAr, rfl⟩ ⟨B, hBi, hBr, rfl⟩
            exact ⟨A * B, fun u v => (hAi _ _).trans (hBi u v), fun α h => hAr _ (hBr α h),
              (liftEuc_mul A B).symm⟩
          inv_mem' := by
            rintro _ ⟨A, hAi, hAr, rfl⟩
            have hsub : M.realRoots_finite.toFinset.image A ⊆ M.realRoots_finite.toFinset := by
              intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
              exact (Set.Finite.mem_toFinset _).mpr (hAr z ((Set.Finite.mem_toFinset _).mp hz))
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ A.injective])
            refine ⟨A⁻¹, fun u v => ?_, fun α hα => ?_, (liftEuc_inv A).symm⟩
            · have := hAi (A.symm u) (A.symm v); simpa using this.symm
            · have hm : α ∈ M.realRoots_finite.toFinset.image A := heq.symm ▸ (Set.Finite.mem_toFinset _).mpr hα
              obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp hm
              change A.symm α ∈ M.realRoots
              rw [← hβeq, A.symm_apply_apply]; exact (Set.Finite.mem_toFinset _).mp hβ } := by
      refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
      · exact ⟨M.space.R, M.space.hR, fun α h => (M.rotation_mem_realRoots α).mpr h, rfl⟩
      · exact ⟨LinearEquiv.neg ℝ, fun u v => by simp,
          fun α h => ⟨M.realLattice.neg_mem h.1,
            by change inner ℝ (-α) (-α) = 2; rw [inner_neg_left, inner_neg_right, neg_neg, h.2]⟩, rfl⟩
    exact hle hg
  have hX_mem : XHatR M.space.R M.space.hR M.space.vertical.β ∈
      Subgroup.closure ((cs.Δ : Set _) ∪ (M.rotations : Set _) ∪ {LinearEquiv.neg ℝ}) := by
    have ha_root : M.space.emb a ∈ M.realRoots :=
      ⟨⟨a, base_mem D (firstCore r) a, rfl⟩, M.space.ha⟩
    rw [XHatR_eq_transHatR_mul_liftEuc, show M.space.vertical.β = M.space.emb a + M.space.R (M.space.emb a) from rfl,
      transHatR_add]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.subset_closure (Or.inl (Or.inl (htrans _ ha_root)))
    · exact Subgroup.subset_closure (Or.inl (Or.inl (htrans _ ((M.rotation_mem_realRoots _).mpr ha_root))))
    · exact Subgroup.subset_closure (Or.inl (Or.inr (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))))
  have hJ_mem : JHatR D.m ∈
      Subgroup.closure ((cs.Δ : Set _) ∪ (M.rotations : Set _) ∪ {LinearEquiv.neg ℝ}) := by
    rw [JHatR_eq_liftEuc_neg_mul_hemisphere]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl (Or.inr (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))))
      (Subgroup.subset_closure (Or.inl (Or.inl hsphere)))
  have hy'_star : bdryHat y' ∈ cs.C_star := by
    rw [hCstar]
    exact ⟨one_pos, alcoveStar_interior_sub M hy'_int, by change 2 * 1 < inner ℝ y' y'; linarith⟩
  exact star_restriction_thin T hadm ho hd huc p q hp hq
    M.space.R M.space.hR M.space.vertical.β hβ_ne V he_mem hX_inv hX_inv_symm hann hmom
    cs M.rotations hH_fin
    (fun h hh δ hδ => by
      obtain ⟨A, hAi, hAr, rfl⟩ := hrot_lift h hh
      exact hnorm A hAi hAr δ hδ)
    (fun h hh x hx => by
      obtain ⟨A, hAi, hAr, rfl⟩ := hrot_lift h hh
      rw [hCstar] at hx ⊢
      have hsub : M.realRoots_finite.toFinset.image A ⊆ M.realRoots_finite.toFinset := by
        intro w hw; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        exact (Set.Finite.mem_toFinset _).mpr (hAr z ((Set.Finite.mem_toFinset _).mp hz))
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ A.injective])
      refine ⟨hx.1, fun α hα => ?_, hx.2.2⟩
      have hm : α ∈ M.realRoots_finite.toFinset.image A := heq.symm ▸ (Set.Finite.mem_toFinset _).mpr hα
      obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp hm
      have hip : inner ℝ (A x.2.1) α = inner ℝ x.2.1 β := by rw [← hβeq, hAi]
      change |inner ℝ (A x.2.1) α| < x.2.2
      rw [hip]; exact hx.2.1 β ((Set.Finite.mem_toFinset _).mp hβ))
    (fun h hh x hx => by
      obtain ⟨A, hAi, _, rfl⟩ := hrot_lift h hh
      exact liftEuc_preserves_futureTimelike hAi x hx)
    hX_mem hJ_mem (bdryHat y') hy'_V hy'_star
    (bdryHat_null y') (bdryHat_ne_zero y') (bdryHat_eHatR_nonneg y') hV_dim

/-- **Corollary 8.4 (`cor:star-witness`) — Intrinsic Vertical Case**:
For ANY `M : RationalCore.Model D (firstCore r) a` realizing an odd-degree (`n ≥ 5`) integral
Lorentzian triple `T` with `1 ∈ spec M.space.R`, if there exists `y ∈ M.space.vertical.S ∩ M.alcoveStar`
with `‖y‖² > 2`, then `T` is Lorentzian, Zariski dense, and thin. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.intrinsic_vertical {P Q : ℤ[X]}
    {D : InterlacingData P Q}
    {r : EndpointSurgery} {a : E D} (M : Model D (firstCore r) a)
    (hADE : ADEDecomposition D (firstCore r) a M.form)
    (T : HGM.Triple) (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (h1 : Module.End.HasEigenvalue M.space.R.toLinearMap 1)
    (y : EuclideanSpace ℝ (Fin D.m))
    (hyS : y ∈ M.space.vertical.S) (hyK : y ∈ M.alcoveStar) (hy2 : 2 < inner ℝ y y) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T p q hp hq := by
  have hU : UniversalConclusion M T := M.universal_conclusion hs ho hd
  obtain ⟨y', hy'S, hy'_int, hy'_2⟩ := star_witness_vertical (alcoveStar_scale M) hyS hyK hy2
  have hy'_V : bdryHat y' ∈ M.space.vertical.orbitSpan := by
    have hsect := (hU.sections.vertical h1).2.2
    have hbdry := hU.sections.boundary
    have hy'_mem : y' ∈ HalfSpace.finiteBoundary M.space.vertical.orbitSpan := by
      rw [hsect]; exact hy'S
    show y' ∈ {y | bdryHat y ∈ M.space.vertical.orbitSpan}
    exact hbdry ▸ hy'_mem
  exact M.thin_of_boundary_star_witness hADE T hs ho hd huc p q hp hq y' hy'_V hy'_int hy'_2

/-- **Corollary 8.4 (`cor:star-witness`) — Intrinsic Hemisphere Case**:
For ANY `M : RationalCore.Model D (firstCore r) a` realizing an odd-degree (`n ≥ 5`) integral
Lorentzian triple `T` with `1 ∉ spec M.space.R` and hemisphere shift `z₀` (`z₀ - R z₀ = β`),
if there exists `y ∈ M.space.vertical.S ∩ z₀^⊥ ∩ M.alcoveStar` with `‖y‖² > 2`, then `T` is
Lorentzian, Zariski dense, and thin. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.intrinsic_hemisphere {P Q : ℤ[X]}
    {D : InterlacingData P Q}
    {r : EndpointSurgery} {a : E D} (M : Model D (firstCore r) a)
    (hADE : ADEDecomposition D (firstCore r) a M.form)
    (T : HGM.Triple) (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (hno1 : ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1)
    (z₀ : EuclideanSpace ℝ (Fin D.m)) (hz₀ : z₀ - M.space.R z₀ = M.space.vertical.β)
    (y : EuclideanSpace ℝ (Fin D.m))
    (hyS : y ∈ M.space.vertical.S) (hy_ort : inner ℝ z₀ y = 0)
    (hyK : y ∈ M.alcoveStar) (hy2 : 2 < inner ℝ y y) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T p q hp hq := by
  have hU : UniversalConclusion M T := M.universal_conclusion hs ho hd
  obtain ⟨z, hzShape, _, hbdry_hem⟩ := hU.sections.hemisphere hno1
  have hz_eq : z₀ = z := hzShape.unique z₀ hz₀
  subst hz_eq
  have h0_int : (0 : EuclideanSpace ℝ (Fin D.m)) ∈ interior M.alcoveStar := by
    have h0 : (0 : EuclideanSpace ℝ (Fin D.m)) ∈ M.alcoveStar := fun α _ => by simp
    simpa using alcoveStar_scale M 0 h0 0 le_rfl one_pos
  obtain ⟨y'', hy''S, hy''_int, hy''_2, hy''_hem⟩ :=
    star_witness_hemisphere hzShape.in_span hzShape.nonzero (alcoveStar_scale M)
      (alcoveStar_convex M).interior h0_int hyS hy_ort hyK hy2
  have hy''_V : bdryHat y'' ∈ M.space.vertical.orbitSpan := by
    have hmem : y'' ∈ HalfSpace.finiteBoundary M.space.vertical.orbitSpan := by
      rw [hbdry_hem]
      refine ⟨hy''S, ?_⟩
      rw [← real_inner_self_eq_norm_sq]; linarith [hy''_hem]
    show y'' ∈ {y | bdryHat y ∈ M.space.vertical.orbitSpan}
    exact hU.sections.boundary ▸ hmem
  exact M.thin_of_boundary_star_witness hADE T hs ho hd huc p q hp hq y'' hy''_V hy''_int hy''_2

/-- **Corollary 8.4 (`cor:star-witness`, unified vertical + hemisphere statement)**:
Let `T_M` be the `(n - 2)`-dimensional transverse subspace (`S` in the vertical case `1 ∈ spec R`,
and `S ∩ z₀^⊥` in the hemisphere case `1 ∉ spec R`). If there exists `y ∈ T_M ∩ M.alcoveStar`
with `‖y‖² > 2`, then `T` is Lorentzian, Zariski dense, and thin. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.intrinsic_star_witness {P Q : ℤ[X]}
    {D : InterlacingData P Q}
    {r : EndpointSurgery} {a : E D} (M : Model D (firstCore r) a)
    (hADE : ADEDecomposition D (firstCore r) a M.form)
    (T : HGM.Triple) (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (hwit :
      (Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
        ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ 2 < inner ℝ y y) ∨
      (¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
        ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
          ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ 2 < inner ℝ y y)) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T p q hp hq := by
  rcases hwit with ⟨h1, y, hyS, hyK, hy2⟩ | ⟨hno1, z₀, hz₀, y, hyS, hy_ort, hyK, hy2⟩
  · exact M.intrinsic_vertical hADE T hs ho hd huc p q hp hq h1 y hyS hyK hy2
  · exact M.intrinsic_hemisphere hADE T hs ho hd huc p q hp hq hno1 z₀ hz₀ y hyS hy_ort hyK hy2

end HGM.Lorentzian.IntrinsicCoxeterStar
