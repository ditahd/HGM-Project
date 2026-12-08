import HGM.Monoid.Heights.Blocks
import HGM.Core.FreeGroups.FunctionGroup
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Filter

/-! Construction of the exact sorted root word from angle multiplicities.
The up and down subwords retain their prescribed multiplicities. -/

noncomputable section

namespace HGM.Height

open FunctionGroup

/-- The joint root word in nondecreasing angle order, including multiplicities. -/
def rootWord (n m : Angle →₀ ℕ) : List Angle :=
  ((n + m).toMultiset).sort (· ≤ ·)

/-- Coprime defects give disjoint positive angle multiplicities. -/
def DisjointMultiplicities (n m : Angle →₀ ℕ) : Prop :=
  ∀ θ, n θ = 0 ∨ m θ = 0

def rootDirection (n : Angle →₀ ℕ) (θ : Angle) : Bool := decide (n θ ≠ 0)

@[simp] theorem rootWord_multiset (n m : Angle →₀ ℕ) :
    (rootWord n m : Multiset Angle) = (n + m).toMultiset :=
  Multiset.sort_eq _ _

theorem rootWord_sorted (n m : Angle →₀ ℕ) :
    (rootWord n m).Pairwise (fun (θ φ : Angle) => (θ : ℝ) ≤ (φ : ℝ)) := by
  change (rootWord n m).Pairwise (· ≤ ·)
  exact Multiset.pairwise_sort _ _

theorem rootWord_angle_color (n m : Angle →₀ ℕ) :
    ∀ θ ∈ rootWord n m, ∀ φ ∈ rootWord n m,
      (θ : ℝ) = (φ : ℝ) → rootDirection n θ = rootDirection n φ := by
  intro θ _ φ _ h
  exact congrArg (rootDirection n) (Subtype.ext h)

theorem rootWord_interior (n m : Angle →₀ ℕ) :
    ∀ θ ∈ rootWord n m, 0 < (θ : ℝ) ∧ (θ : ℝ) < Real.pi := by
  intro θ _
  exact θ.property

/-- The `a` subword is exactly the numerator root multiset. -/
theorem rootWord_up_multiset (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m) :
    ((rootWord n m).filter (rootDirection n) : Multiset Angle) = n.toMultiset := by
  classical
  change (((rootWord n m).filter fun θ => decide (n θ ≠ 0)) : Multiset Angle) = n.toMultiset
  rw [← Multiset.filter_coe, rootWord_multiset]
  ext θ
  simp only [Multiset.count_filter, Finsupp.count_toMultiset, Finsupp.add_apply]
  by_cases hn : n θ = 0
  · simp [hn]
  · have hm : m θ = 0 := (hd θ).resolve_left hn
    simp [hn, hm]

/-- The `b` subword is exactly the denominator root multiset. -/
theorem rootWord_down_multiset (n m : Angle →₀ ℕ) (hd : DisjointMultiplicities n m) :
    ((rootWord n m).filter (fun θ => !(rootDirection n θ)) : Multiset Angle) =
      m.toMultiset := by
  classical
  simp only [rootDirection, ← decide_not, not_not]
  rw [← Multiset.filter_coe, rootWord_multiset]
  ext θ
  simp only [Multiset.count_filter, Finsupp.count_toMultiset, Finsupp.add_apply]
  by_cases hn : n θ = 0
  · simp [hn]
  · have hm : m θ = 0 := (hd θ).resolve_left hn
    simp [hn, hm]

/-- The root word is empty exactly for the pair of constant defects. -/
theorem rootWord_eq_nil_iff (n m : Angle →₀ ℕ) :
    rootWord n m = [] ↔ n = 0 ∧ m = 0 := by
  constructor
  · intro hw
    have hm : (n + m).toMultiset = 0 := by rw [← rootWord_multiset, hw]; rfl
    have hn : n + m = 0 := by
      have h := congrArg Multiset.toFinsupp hm
      simpa using h
    constructor
    · ext θ
      change n θ = 0
      have h : n θ + m θ = 0 := by simpa using congrArg (fun f : Angle →₀ ℕ => f θ) hn
      omega
    · ext θ
      change m θ = 0
      have h : n θ + m θ = 0 := by simpa using congrArg (fun f : Angle →₀ ℕ => f θ) hn
      omega
  · rintro ⟨rfl, rfl⟩
    simp [rootWord]

/-- Explicit blocks for all level chains of the sorted root word. -/
def rootWordBlock (n m : Angle →₀ ℕ) (k : ℤ)
    (hk : k ∈ chainEdges (rootDirection n) (rootWord n m)) :
    Blocks.AngleBlock
      (complete (decide (0 ≤ k))
        ((crossings (rootDirection n) k 0 (rootWord n m)).map Subtype.val)).length :=
  crossingAngleBlock (rootDirection n) Subtype.val (rootWord n m)
    (rootWord_sorted n m) (rootWord_angle_color n m) (rootWord_interior n m) k hk

end HGM.Height
