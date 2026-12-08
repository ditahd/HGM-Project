import HGM.Core.Signature.Symmetry

/-!
# The sign sum under symmetric splitting of repeated red roots

This module supplies the finite sign calculation in a symmetric root
deformation. If the red zero-root multiplicity is `1 + 2 * z`, splitting
leaves a single zero root and moves `z` positive roots off zero. These roots
and their reflected partners change the constant contribution from `-1`
to `-(-1)^z`. All other signs acquire the same factor `(-1)^z` because
their one-based ranks decrease by `z`.

The count function `N` retains blue-root multiplicities. The sole local
hypothesis is that the new positive roots near zero have blue count zero.
No distinctness of same-color roots is needed for this finite calculation.
The geometric construction of a deformation and invariance of the actual
form's inertia are separate obligations.
-/

noncomputable section
open scoped BigOperators

namespace HGM.Core.SignatureSplitSigns

/-- The original sign sum: the odd zero cluster contributes `-1`, and every
positive interior root has a reflected partner of the same sign. -/
def oldTotal {n : ℕ} (z : ℕ) (N : Fin n → ℕ) : ℤ :=
  -1 + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n => z ≤ i.val),
    Blocks.rootSign (i.val + z + 2) (N i)

/-- The split sign sum, with a sole zero root and all positive roots paired
with their reflections. -/
def newTotal {n : ℕ} (N : Fin n → ℕ) : ℤ :=
  -1 + 2 * ∑ i : Fin n, Blocks.rootSign (i.val + 2) (N i)

/-- The initial odd zero cluster contributes exactly `-1`. -/
theorem zero_cluster_total (z : ℕ) :
    (∑ j : Fin (1 + 2 * z), Blocks.rootSign (j.val + 1) 0) = -1 := by
  rw [Blocks.sum_rootSign_no_crossings]
  have hz : Odd (1 + 2 * z) := ⟨z, by omega⟩
  rw [if_neg (Nat.not_even_iff_odd.mpr hz)]

/-- Shifting an interior root's rank by `z` multiplies its sign by `(-1)^z`.
The identity is written in the direction used after splitting. -/
theorem rootSign_index_shift (i z N : ℕ) :
    Blocks.rootSign (i + 2) N =
      (-1 : ℤ) ^ z * Blocks.rootSign (i + z + 2) N := by
  unfold Blocks.rootSign
  rw [← pow_add]
  apply neg_one_pow_congr
  simp only [Nat.even_iff]
  omega

/-- The sole zero root and the `z` new reflected pairs have signed sum
`-(-1)^z`. This is the correction at the cyclic cut. -/
theorem endpoint_cluster_total (z : ℕ) :
    -1 + 2 * (∑ j : Fin z, Blocks.rootSign (j.val + 2) 0) =
      -(-1 : ℤ) ^ z := by
  have hsum : (∑ j : Fin z, Blocks.rootSign (j.val + 2) 0) =
      ∑ j : Fin z, (-1 : ℤ) ^ j.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp [Blocks.rootSign, pow_add]
  rw [hsum, Fin.sum_neg_one_pow]
  split_ifs with hz
  · rw [hz.neg_one_pow]
    norm_num
  · rw [(Nat.not_even_iff_odd.mp hz).neg_one_pow]
    norm_num

/-- Reindexing the initial `z` entries of a `Fin n` list, retaining their
actual zero-based ranks. -/
theorem sum_initial_eq {n z : ℕ} (hz : z ≤ n) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < z), f i.val) =
      ∑ j : Fin z, f j.val := by
  classical
  apply Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin z))
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact Fin.ext (congrArg (fun k : Fin z => k.val) hij)
  · intro j _
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hz⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact j.isLt
    · rfl
  · intro i hi
    rfl

/-- The new cluster correction inside the full `Fin n` list, assuming no
blue roots cross its small neighborhood of zero. -/
theorem endpoint_cluster_total_of_no_crossings {n z : ℕ} (hz : z ≤ n)
    (N : Fin n → ℕ) (hN : ∀ i, i.val < z → N i = 0) :
    -1 + 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < z),
      Blocks.rootSign (i.val + 2) (N i)) = -(-1 : ℤ) ^ z := by
  classical
  have hs : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < z),
      Blocks.rootSign (i.val + 2) (N i)) =
      ∑ j : Fin z, Blocks.rootSign (j.val + 2) 0 := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < z),
          Blocks.rootSign (i.val + 2) 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hN i (Finset.mem_filter.mp hi).2]
      _ = _ := sum_initial_eq hz (fun i => Blocks.rootSign (i + 2) 0)
  rw [hs]
  exact endpoint_cluster_total z

/-- Symmetric splitting multiplies the complete signed sum by the single
global sign `(-1)^z`, including the correction at zero. -/
theorem newTotal_eq_sign_mul_oldTotal {n z : ℕ} (hz : z ≤ n)
    (N : Fin n → ℕ) (hN : ∀ i, i.val < z → N i = 0) :
    newTotal N = (-1 : ℤ) ^ z * oldTotal z N := by
  classical
  have hsum : (∑ i : Fin n, Blocks.rootSign (i.val + 2) (N i)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < z),
        Blocks.rootSign (i.val + 2) (N i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => z ≤ i.val),
        Blocks.rootSign (i.val + 2) (N i) := by
    simpa only [not_lt] using
      (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun i : Fin n => i.val < z) (fun i => Blocks.rootSign (i.val + 2) (N i))).symm
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => z ≤ i.val),
        Blocks.rootSign (i.val + 2) (N i)) =
      (-1 : ℤ) ^ z * ∑ i ∈ Finset.univ.filter (fun i : Fin n => z ≤ i.val),
        Blocks.rootSign (i.val + z + 2) (N i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact rootSign_index_shift i.val z (N i)
  have hcluster := endpoint_cluster_total_of_no_crossings hz N hN
  unfold newTotal oldTotal
  rw [hsum, htail]
  linear_combination hcluster

/-- The absolute signed-root sum survives symmetric splitting of all
repeated roots, with the initial odd zero cluster handled explicitly. -/
theorem abs_newTotal_eq_abs_oldTotal {n z : ℕ} (hz : z ≤ n)
    (N : Fin n → ℕ) (hN : ∀ i, i.val < z → N i = 0) :
    |newTotal N| = |oldTotal z N| := by
  rw [newTotal_eq_sign_mul_oldTotal hz N hN, abs_mul, abs_pow]
  norm_num

/-- A distinguished zero root and `n` reflected pairs. -/
abbrev PairedRootIndex (n : ℕ) := Option (Fin n × Bool)

/-- Zero-based sorted ranks before splitting. The repeated zero roots use
the consecutive ranks `0,...,2z`; interior pairs use their actual ranks. -/
def oldRankNat {n : ℕ} (z : ℕ) : PairedRootIndex n → ℕ
  | none => 0
  | some (i, false) => if i.val < z then 2 * i.val + 1 else i.val + z + 1
  | some (i, true) => if i.val < z then 2 * i.val + 2 else 2 * n - i.val + z

theorem oldRankNat_lt {n z : ℕ} (_hz : z ≤ n) (k : PairedRootIndex n) :
    oldRankNat z k < 2 * n + 1 := by
  rcases k with _ | ⟨i, b⟩
  · simp [oldRankNat]
  · have hi := i.isLt
    cases b <;> simp only [oldRankNat] <;> split_ifs <;> omega

/-- The ranks define a bijection to the complete finite list, with
multiplicities represented by separate indices even at zero. -/
def oldRank {n z : ℕ} (hz : z ≤ n) (k : PairedRootIndex n) : Fin (2 * n + 1) :=
  ⟨oldRankNat z k, oldRankNat_lt hz k⟩

theorem oldRank_injective {n z : ℕ} (hz : z ≤ n) :
    Function.Injective (oldRank hz) := by
  intro x y hxy
  have hv : oldRankNat z x = oldRankNat z y := congrArg Fin.val hxy
  rcases x with _ | ⟨i, bi⟩ <;> rcases y with _ | ⟨j, bj⟩
  · rfl
  · have hj := j.isLt
    cases bj <;> simp only [oldRankNat] at hv <;> split_ifs at hv; omega
  · have hi := i.isLt
    cases bi <;> simp only [oldRankNat] at hv <;> split_ifs at hv; omega
  · have hi := i.isLt
    have hj := j.isLt
    cases bi <;> cases bj
    all_goals simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff,
      Bool.false_eq_true, Bool.true_eq_false, and_true, and_false]
    all_goals simp only [oldRankNat] at hv
    all_goals split_ifs at hv <;> omega

/-- Enumeration of the sorted old red list. -/
def oldOrderEquiv {n z : ℕ} (hz : z ≤ n) : PairedRootIndex n ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (oldRank hz)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨oldRank_injective hz, by simp [PairedRootIndex]; omega⟩)

@[simp] theorem oldOrderEquiv_val {n z : ℕ} (hz : z ≤ n) (k : PairedRootIndex n) :
    ((oldOrderEquiv hz) k).val = oldRankNat z k := rfl

/-- Sorted ranks of the split root list, with its sole zero root. -/
def newRank {n : ℕ} : PairedRootIndex n → Fin (2 * n + 1) :=
  oldRank (Nat.zero_le n)

/-- The split rank permutation. This is the `z=0` instance of the old
permutation and can be used directly to sort the split angle list. -/
def newRankEquiv (n : ℕ) : PairedRootIndex n ≃ Fin (2 * n + 1) :=
  oldOrderEquiv (Nat.zero_le n)

@[simp] theorem newRankEquiv_none (n : ℕ) :
    ((newRankEquiv n) none).val = 0 := rfl

@[simp] theorem newRankEquiv_positive {n : ℕ} (i : Fin n) :
    ((newRankEquiv n) (some (i, false))).val = i.val + 1 := by
  simp [newRankEquiv, oldOrderEquiv, oldRank, oldRankNat]

@[simp] theorem newRankEquiv_reflected {n : ℕ} (i : Fin n) :
    ((newRankEquiv n) (some (i, true))).val = 2 * n - i.val := by
  simp [newRankEquiv, oldOrderEquiv, oldRank, oldRankNat]

/-- Old cumulative blue-root counts. Reflected interior roots have
complementary counts. Both representatives of a repeated zero root have
count zero. -/
def oldBlueCount {n : ℕ} (z : ℕ) (N : Fin n → ℕ) : PairedRootIndex n → ℕ
  | none => 0
  | some (i, false) => if i.val < z then 0 else N i
  | some (i, true) => if i.val < z then 0 else 2 * n + 1 - N i

/-- Old blue counts as a function on the sorted red-root list. -/
def oldSortedCount {n z : ℕ} (hz : z ≤ n) (N : Fin n → ℕ)
    (j : Fin (2 * n + 1)) : ℕ :=
  oldBlueCount z N ((oldOrderEquiv hz).symm j)

/-- The reflected root in an interior pair has the same sign, retaining
both the rank shift caused by zero multiplicity and blue multiplicities. -/
theorem rootSign_reflected_rank {n : ℕ} (z : ℕ) (i : Fin n) (N : ℕ)
    (hN : N ≤ 2 * n + 1) :
    Blocks.rootSign (2 * n - i.val + z + 1) (2 * n + 1 - N) =
      Blocks.rootSign (i.val + z + 2) N := by
  have hi := i.isLt
  unfold Blocks.rootSign
  apply neg_one_pow_congr
  simp only [Nat.even_iff]
  omega

/-- Every repeated-zero pair cancels; every nonzero reflected pair
contributes twice its positive-root sign. -/
theorem old_pair_rootSign_sum {n : ℕ} (z : ℕ) (N : Fin n → ℕ) (i : Fin n)
    (hN : N i ≤ 2 * n + 1) :
    Blocks.rootSign (oldRankNat z (some (i, false)) + 1)
        (oldBlueCount z N (some (i, false))) +
      Blocks.rootSign (oldRankNat z (some (i, true)) + 1)
        (oldBlueCount z N (some (i, true))) =
      if i.val < z then 0 else 2 * Blocks.rootSign (i.val + z + 2) (N i) := by
  by_cases hi : i.val < z
  · simp only [oldRankNat, oldBlueCount, if_pos hi]
    have he : Even (2 * i.val + 1 + 1 + 0) := ⟨i.val + 1, by omega⟩
    have ho : Odd (2 * i.val + 2 + 1 + 0) := ⟨i.val + 1, by omega⟩
    simp only [Blocks.rootSign, he.neg_one_pow, ho.neg_one_pow]
    norm_num
  · simp only [oldRankNat, oldBlueCount, if_neg hi]
    rw [rootSign_reflected_rank z i (N i) hN]
    change Blocks.rootSign (i.val + z + 2) (N i) +
      Blocks.rootSign (i.val + z + 2) (N i) = _
    ring

/-- The actual full sorted-rank sign sum is the half-list formula
`oldTotal`. The old zero cluster is explicitly represented in the rank
permutation and is not assumed to have a prescribed total. -/
theorem sum_oldSortedCount_eq_oldTotal {n z : ℕ} (hz : z ≤ n)
    (N : Fin n → ℕ) (hN : ∀ i, N i ≤ 2 * n + 1) :
    (∑ j : Fin (2 * n + 1), Blocks.rootSign (j.val + 1)
      (oldSortedCount hz N j)) = oldTotal z N := by
  classical
  rw [← (oldOrderEquiv hz).sum_comp]
  have hsum : (∑ k : PairedRootIndex n,
      Blocks.rootSign (((oldOrderEquiv hz) k).val + 1)
        (oldSortedCount hz N ((oldOrderEquiv hz) k))) =
      ∑ k : PairedRootIndex n,
        Blocks.rootSign (oldRankNat z k + 1) (oldBlueCount z N k) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [oldSortedCount, Equiv.symm_apply_apply]
    rfl
  rw [hsum]
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  have hnone : Blocks.rootSign (oldRankNat z (none : PairedRootIndex n) + 1)
      (oldBlueCount z N none) = -1 := by
    norm_num [oldRankNat, oldBlueCount, Blocks.rootSign]
  rw [hnone]
  unfold oldTotal
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, old_pair_rootSign_sum z N i (hN i)]
  by_cases hi : i.val < z
  · simp [hi, not_le.mpr hi]
  · simp [hi, le_of_not_gt hi]

/-- After splitting, every positive root has rank `i+1` and every
reflected root has rank `2n-i`; the sole zero root has rank zero. -/
def newSortedCount {n : ℕ} (N : Fin n → ℕ) : Fin (2 * n + 1) → ℕ :=
  oldSortedCount (Nat.zero_le n) N

theorem sum_newSortedCount_eq_newTotal {n : ℕ} (N : Fin n → ℕ)
    (hN : ∀ i, N i ≤ 2 * n + 1) :
    (∑ j : Fin (2 * n + 1), Blocks.rootSign (j.val + 1)
      (newSortedCount N j)) = newTotal N := by
  rw [newSortedCount, sum_oldSortedCount_eq_oldTotal (Nat.zero_le n) N hN]
  simp [oldTotal, newTotal]

/-- Complete sorted-list sign identity for symmetric splitting. Both old
and new rank enumerations are proved permutations of all `2n+1` roots. -/
theorem sum_newSortedCount_eq_sign_mul_sum_oldSortedCount {n z : ℕ} (hz : z ≤ n)
    (N : Fin n → ℕ) (hN : ∀ i, N i ≤ 2 * n + 1)
    (hzero : ∀ i, i.val < z → N i = 0) :
    (∑ j : Fin (2 * n + 1), Blocks.rootSign (j.val + 1) (newSortedCount N j)) =
      (-1 : ℤ) ^ z * ∑ j : Fin (2 * n + 1), Blocks.rootSign (j.val + 1)
        (oldSortedCount hz N j) := by
  rw [sum_newSortedCount_eq_newTotal N hN,
    sum_oldSortedCount_eq_oldTotal hz N hN]
  exact newTotal_eq_sign_mul_oldTotal hz N hzero

/-- The absolute value of the complete sorted-list sign sum is unchanged
under symmetric splitting, including repeated roots at the cyclic cut. -/
theorem abs_sum_newSortedCount_eq_abs_sum_oldSortedCount {n z : ℕ} (hz : z ≤ n)
    (N : Fin n → ℕ) (hN : ∀ i, N i ≤ 2 * n + 1)
    (hzero : ∀ i, i.val < z → N i = 0) :
    |∑ j : Fin (2 * n + 1), Blocks.rootSign (j.val + 1) (newSortedCount N j)| =
      |∑ j : Fin (2 * n + 1), Blocks.rootSign (j.val + 1)
        (oldSortedCount hz N j)| := by
  rw [sum_newSortedCount_eq_newTotal N hN,
    sum_oldSortedCount_eq_oldTotal hz N hN]
  exact abs_newTotal_eq_abs_oldTotal hz N hzero

end HGM.Core.SignatureSplitSigns
