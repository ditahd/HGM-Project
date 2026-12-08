import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! # Actual finite subdivisions subordinate to open path covers

The subdivision is obtained from the Lebesgue-number lemma on the compact
unit interval. Each piece is the original path composed with an affine
parameter segment. Its finite concatenation is homotopic to the original
path through a homotopy fixing both endpoints.
-/

noncomputable section

namespace HGM.Extras.PathSubdivision

open Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The affine path between two parameters in the unit interval. -/
def parameterSegment (a b : I) : Path a b where
  toFun := Set.Icc.convexCombo a b
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun s : I => (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ))
    fun_prop
  source' := Set.Icc.convexCombo_zero a b
  target' := Set.Icc.convexCombo_one a b

/-- The actual restriction of a path to an affine parameter segment. -/
def subpath (p : Path x y) (a b : I) : Path (p a) (p b) :=
  (parameterSegment a b).map p.continuous

@[simp] theorem subpath_apply (p : Path x y) (a b s : I) :
    subpath p a b s = p (Set.Icc.convexCombo a b s) := rfl

@[simp] theorem subpath_self (p : Path x y) (a : I) :
    subpath p a a = Path.refl (p a) := by
  ext s
  change p (Set.Icc.convexCombo a a s) = p a
  congr 1
  apply Subtype.ext
  simp only [Set.Icc.coe_convexCombo]
  ring

/-- The full parameter subpath is the original path, with its actual
source and target identified by the path endpoint equalities. -/
theorem subpath_zero_one_cast (p : Path x y) :
    (subpath p 0 1).cast p.source.symm p.target.symm = p := by
  ext s
  change p (Set.Icc.convexCombo (0 : I) 1 s) = p s
  congr 1
  apply Subtype.ext
  simp

/-- Convex interpolation of parameter paths fixes their common endpoints. -/
def parameterHomotopy {a b : I} (p q : Path a b) : p.Homotopy q where
  toFun z := Set.Icc.convexCombo (p z.2) (q z.2) z.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : I × I =>
      (1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ))
    fun_prop
  map_zero_left s := by simp
  map_one_left s := by simp
  prop' t s hs := by
    rcases hs with hs | hs
    · subst s
      change Set.Icc.convexCombo (p 0) (q 0) t = p 0
      rw [p.source, q.source]
      apply Subtype.ext
      change (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (a : ℝ) = (a : ℝ)
      ring
    · have hs' : s = 1 := Set.mem_singleton_iff.mp hs
      subst s
      change Set.Icc.convexCombo (p 1) (q 1) t = p 1
      rw [p.target, q.target]
      apply Subtype.ext
      change (1 - (t : ℝ)) * (b : ℝ) + (t : ℝ) * (b : ℝ) = (b : ℝ)
      ring

/-- Joining consecutive actual subpaths does not change the path class. -/
theorem subpath_trans (p : Path x y) (a b c : I) :
    ((subpath p a b).trans (subpath p b c)).Homotopic (subpath p a c) := by
  have h : ((parameterSegment a b).trans (parameterSegment b c)).Homotopic
      (parameterSegment a c) := ⟨parameterHomotopy _ _⟩
  simpa only [subpath, Path.map_trans] using h.map p.toContinuousMap

/-- Left-associated concatenation of the first `n` actual subpaths. -/
def concatSubpaths (p : Path x y) (t : ℕ → I) : (n : ℕ) → Path (p (t 0)) (p (t n))
  | 0 => Path.refl _
  | n + 1 => (concatSubpaths p t n).trans (subpath p (t n) (t (n + 1)))

theorem concatSubpaths_homotopic (p : Path x y) (t : ℕ → I) (n : ℕ) :
    (concatSubpaths p t n).Homotopic (subpath p (t 0) (t n)) := by
  induction n with
  | zero => simpa only [concatSubpaths, subpath_self] using
      (Path.Homotopic.refl (Path.refl (p (t 0))))
  | succ n ih =>
    exact ((ih.hcomp (Path.Homotopic.refl (subpath p (t n) (t (n + 1))))).trans
      (subpath_trans p (t 0) (t n) (t (n + 1))))

/-- A finite ordered subdivision whose actual subpaths lie in cover members.
The index type of the cover may be arbitrary; compactness makes the path
decomposition finite. -/
structure OpenSubdivision (p : Path x y) {ι : Type*} (U : ι → Set X) where
  n : ℕ
  n_pos : 0 < n
  point : ℕ → I
  point_zero : point 0 = 0
  monotone : Monotone point
  point_one : point n = 1
  subordinate : ∀ k < n, ∃ i, Set.range (subpath p (point k) (point (k + 1))) ⊆ U i

/-- Every open cover of a continuous path image admits an actual finite
ordered subdivision subordinate to that cover. -/
theorem exists_openSubdivision (p : Path x y) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : Set.range p ⊆ ⋃ i, U i) :
    Nonempty (OpenSubdivision p U) := by
  have hopen : ∀ i, IsOpen (p ⁻¹' U i) := fun i => (hU i).preimage p.continuous
  have hfull : Set.univ ⊆ ⋃ i, p ⁻¹' U i := by
    intro s _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_range_self s))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, hzero, hmono, ⟨N, hN⟩, hsmall⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hfull
  refine ⟨⟨N + 1, by omega, t, hzero, hmono, hN (N + 1) (by omega), ?_⟩⟩
  intro k _
  obtain ⟨i, hi⟩ := hsmall k
  refine ⟨i, ?_⟩
  rintro _ ⟨s, rfl⟩
  change p (Set.Icc.convexCombo (t k) (t (k + 1)) s) ∈ U i
  exact hi ⟨Set.Icc.le_convexCombo (hmono (Nat.le_succ k)) s,
    Set.Icc.convexCombo_le (hmono (Nat.le_succ k)) s⟩

namespace OpenSubdivision

variable {p : Path x y} {ι : Type*} {U : ι → Set X}

/-- The finite concatenation, with its endpoints identified with the
original path's source and target. -/
def assembled (S : OpenSubdivision p U) : Path x y :=
  (concatSubpaths p S.point S.n).cast
    (by rw [S.point_zero]; exact p.source.symm)
    (by rw [S.point_one]; exact p.target.symm)

/-- The finite concatenation is path-homotopic to the original path,
with both endpoints fixed throughout the homotopy. -/
theorem assembled_homotopic (S : OpenSubdivision p U) : S.assembled.Homotopic p := by
  have hx : x = p (S.point 0) := by rw [S.point_zero]; exact p.source.symm
  have hy : y = p (S.point S.n) := by rw [S.point_one]; exact p.target.symm
  have h := (concatSubpaths_homotopic p S.point S.n).pathCast
    hx hy
  have heq : (subpath p (S.point 0) (S.point S.n)).cast hx hy = p := by
    ext s
    change p (Set.Icc.convexCombo (S.point 0) (S.point S.n) s) = p s
    rw [S.point_zero, S.point_one]
    congr 1
    apply Subtype.ext
    simp
  simpa only [heq] using h

end OpenSubdivision

end HGM.Extras.PathSubdivision
