import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Lie-algebra calculation in `prop:density`

These results formalize the rank-one and bivector calculations and propagation
along consecutive vectors in the proof of `prop:density` in Part I.
They do not assert the Zariski-density conclusion: the algebraic-group/Lie-algebra
closure bridge and its application to the sequence model remain separate obligations.
-/

noncomputable section

namespace HGM.Density

open LinearMap (BilinForm)
open Module
open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The operator `x ↦ B(v,x)u`. -/
def rankOne (B : BilinForm K V) (u v : V) : Module.End K V :=
  (B v).smulRight u

/-- The infinitesimal transvection in `prop:density`. -/
def transvection (B : BilinForm K V) (u : V) : Module.End K V :=
  rankOne B u u

/-- The polarized infinitesimal transvection `N_{u,v}`. -/
def symPair (B : BilinForm K V) (u v : V) : Module.End K V :=
  rankOne B u v + rankOne B v u

/-- The bivector endomorphism `u ∧ v` for a symmetric bilinear form. -/
def wedge (B : BilinForm K V) (u v : V) : Module.End K V :=
  rankOne B u v - rankOne B v u

@[simp] theorem rankOne_apply (B : BilinForm K V) (u v x : V) :
    rankOne B u v x = B v x • u := rfl

@[simp] theorem transvection_apply (B : BilinForm K V) (u x : V) :
    transvection B u x = B u x • u := rfl

@[simp] theorem symPair_apply (B : BilinForm K V) (u v x : V) :
    symPair B u v x = B v x • u + B u x • v := rfl

@[simp] theorem wedge_apply (B : BilinForm K V) (u v x : V) :
    wedge B u v x = B v x • u - B u x • v := rfl

@[simp] theorem symPair_comm (B : BilinForm K V) (u v : V) :
    symPair B u v = symPair B v u := add_comm _ _

@[simp] theorem symPair_self (B : BilinForm K V) (u : V) :
    symPair B u u = (2 : K) • transvection B u := by
  ext x
  simp [symPair, transvection, two_smul]

@[simp] theorem wedge_self (B : BilinForm K V) (u : V) :
    wedge B u u = 0 := sub_self _

theorem wedge_swap (B : BilinForm K V) (u v : V) :
    wedge B v u = -wedge B u v := by simp [wedge, neg_sub]

/-- The rank-one symplectic generators square to zero. -/
theorem transvection_sq_zero (B : BilinForm K V) (hB : B.IsAlt) (u : V) :
    transvection B u * transvection B u = 0 := by
  ext x
  simp [Module.End.mul_apply, hB.self_eq_zero u]

/-- First displayed commutator in the symplectic proof of `prop:density`. -/
theorem transvection_bracket (B : BilinForm K V) (hB : B.IsAlt) (u v : V) :
    ⁅transvection B u, transvection B v⁆ = B u v • symPair B u v := by
  ext x
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_apply,
    LinearMap.sub_apply, transvection_apply, LinearMap.map_smul, LinearMap.smul_apply,
    symPair_apply, smul_add, smul_smul]
  rw [← hB.neg_eq u v]
  module

/-- Second displayed commutator in the symplectic proof of `prop:density`. -/
theorem symPair_bracket_transvection (B : BilinForm K V) (hB : B.IsAlt)
    (u v w : V) :
    ⁅symPair B u v, transvection B w⁆ =
      B v w • symPair B u w + B u w • symPair B v w := by
  ext x
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, symPair_apply, transvection_apply,
    LinearMap.map_smul, LinearMap.map_add, LinearMap.smul_apply, smul_add, smul_smul,
    ]
  rw [← hB.neg_eq w u, ← hB.neg_eq w v]
  module

/-- The displayed commutator in the orthogonal proof of `prop:density`. -/
theorem wedge_bracket_wedge (B : BilinForm K V) (hB : B.IsSymm) (u v w : V) :
    ⁅wedge B u v, wedge B v w⁆ =
      B v v • wedge B u w - B u v • wedge B v w - B v w • wedge B u v := by
  ext x
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_apply,
    LinearMap.sub_apply, wedge_apply, LinearMap.map_smul, LinearMap.map_sub,
    LinearMap.smul_apply, smul_sub, smul_smul]
  rw [hB.eq w v, hB.eq w u, hB.eq v u]
  module

/-- Each polarized generator is infinitesimally symplectic. -/
theorem symPair_skew (B : BilinForm K V) (hB : B.IsAlt) (u v x y : V) :
    B (symPair B u v x) y + B x (symPair B u v y) = 0 := by
  simp only [symPair_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [← hB.neg_eq x u, ← hB.neg_eq x v]
  ring

/-- Each bivector is infinitesimally orthogonal. -/
theorem wedge_skew (B : BilinForm K V) (hB : B.IsSymm) (u v x y : V) :
    B (wedge B u v x) y + B x (wedge B u v y) = 0 := by
  simp only [wedge_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hB.eq x u, hB.eq x v]
  ring

/-- A nonzero scalar multiple in a Lie subalgebra can be divided by its scalar. -/
theorem of_smul_mem (L : LieSubalgebra K (Module.End K V)) {a : K}
    {T : Module.End K V} (ha : a ≠ 0) (hT : a • T ∈ L) : T ∈ L := by
  have h := L.smul_mem a⁻¹ hT
  simpa [smul_smul, ha] using h

/-- Consecutive transvections give the polarized generator joining them. -/
theorem symPair_mem_of_transvections (B : BilinForm K V) (hB : B.IsAlt)
    (L : LieSubalgebra K (Module.End K V)) {u v : V}
    (hu : transvection B u ∈ L) (hv : transvection B v ∈ L)
    (huv : B u v ≠ 0) : symPair B u v ∈ L := by
  apply of_smul_mem L huv
  rw [← transvection_bracket B hB]
  exact L.lie_mem hu hv

/-- The inductive step in the symplectic part of `prop:density`. -/
theorem symPair_mem_step (B : BilinForm K V) (hB : B.IsAlt)
    (L : LieSubalgebra K (Module.End K V)) {u v w : V}
    (huv : symPair B u v ∈ L) (hw : transvection B w ∈ L)
    (hvw : symPair B v w ∈ L) (hpair : B v w ≠ 0) : symPair B u w ∈ L := by
  apply of_smul_mem L hpair
  have h := L.sub_mem (L.lie_mem huv hw) (L.smul_mem (B u w) hvw)
  rwa [symPair_bracket_transvection B hB, add_sub_cancel_right] at h

/-- All polarized generators follow from the transvections in an ordered list
whose consecutive pairings are nonzero. This is the symplectic induction in
`prop:density`; no equal-pairing hypothesis is needed. -/
theorem symPairs_mem_of_consecutive (B : BilinForm K V) (hB : B.IsAlt)
    (L : LieSubalgebra K (Module.End K V)) (v : ℕ → V) (n : ℕ)
    (hgen : ∀ i < n, transvection B (v i) ∈ L)
    (hconsec : ∀ i, i + 1 < n → B (v i) (v (i + 1)) ≠ 0) :
    ∀ j < n, ∀ i ≤ j, symPair B (v i) (v j) ∈ L := by
  intro j
  induction j with
  | zero =>
      intro hj i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      rw [symPair_self]
      exact L.smul_mem 2 (hgen 0 hj)
  | succ j ih =>
      intro hj i hi
      by_cases heq : i = j + 1
      · subst i
        rw [symPair_self]
        exact L.smul_mem 2 (hgen (j + 1) hj)
      have hij : i ≤ j := by omega
      by_cases heq' : i = j
      · subst i
        exact symPair_mem_of_transvections B hB L
          (hgen j (by omega)) (hgen (j + 1) hj) (hconsec j hj)
      exact symPair_mem_step B hB L (ih (by omega) i hij)
        (hgen (j + 1) hj)
        (symPair_mem_of_transvections B hB L
          (hgen j (by omega)) (hgen (j + 1) hj) (hconsec j hj))
        (hconsec j hj)

/-- The inductive step in the orthogonal part of `prop:density`. -/
theorem wedge_mem_step (B : BilinForm K V) (hB : B.IsSymm)
    (L : LieSubalgebra K (Module.End K V)) {u v w : V}
    (huv : wedge B u v ∈ L) (hvw : wedge B v w ∈ L)
    (hv : B v v ≠ 0) : wedge B u w ∈ L := by
  apply of_smul_mem L hv
  have h := L.add_mem (L.add_mem (L.lie_mem huv hvw)
    (L.smul_mem (B u v) hvw)) (L.smul_mem (B v w) huv)
  rw [wedge_bracket_wedge B hB] at h
  convert h using 1
  abel

/-- All bivectors follow from the consecutive ones when the intermediate
vectors have nonzero norm. This is precisely the orthogonal induction in
`prop:density` (where every norm is `2`). -/
theorem wedges_mem_of_consecutive (B : BilinForm K V) (hB : B.IsSymm)
    (L : LieSubalgebra K (Module.End K V)) (v : ℕ → V) (n : ℕ)
    (hnorm : ∀ i < n, B (v i) (v i) ≠ 0)
    (hconsec : ∀ i, i + 1 < n → wedge B (v i) (v (i + 1)) ∈ L) :
    ∀ j < n, ∀ i ≤ j, wedge B (v i) (v j) ∈ L := by
  intro j
  induction j with
  | zero =>
      intro hj i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      simp
  | succ j ih =>
      intro hj i hi
      by_cases heq : i = j + 1
      · subst i
        simp
      have hij : i ≤ j := by omega
      by_cases heq' : i = j
      · subst i
        exact hconsec j hj
      exact wedge_mem_step B hB L (ih (by omega) i hij) (hconsec j hj)
        (hnorm j (by omega))

/-- Polarization is bilinear in its two vectors. -/
def symPairBilin (B : BilinForm K V) : V →ₗ[K] V →ₗ[K] Module.End K V where
  toFun u :=
    { toFun := symPair B u
      map_add' := by
        intro v w
        ext x
        simp [symPair_apply, map_add, add_smul]
        module
      map_smul' := by
        intro a v
        ext x
        simp [symPair_apply, map_smul, smul_add, smul_smul]
        module }
  map_add' := by
    intro u v
    ext w x
    simp [symPair_apply, map_add, add_smul]
    module
  map_smul' := by
    intro a u
    ext v x
    simp [symPair_apply, map_smul, smul_add, smul_smul]
    module

/-- The endomorphism-valued wedge is bilinear in its two vectors. -/
def wedgeBilin (B : BilinForm K V) : V →ₗ[K] V →ₗ[K] Module.End K V where
  toFun u :=
    { toFun := wedge B u
      map_add' := by
        intro v w
        ext x
        simp [wedge_apply, map_add, add_smul]
        module
      map_smul' := by
        intro a v
        ext x
        simp [wedge_apply, map_smul, smul_sub, smul_smul]
        module }
  map_add' := by
    intro u v
    ext w x
    simp [wedge_apply, map_add, add_smul]
    module
  map_smul' := by
    intro a u
    ext v x
    simp [wedge_apply, map_smul, smul_sub, smul_smul]
    module

/-- A bilinear image is contained in a subspace as soon as all its basis
values are. This supplies the basis-to-all-vectors step in `prop:density`. -/
theorem bilin_mem_of_basis {W ι : Type*} [AddCommGroup W] [Module K W]
    [Fintype ι] (b : Basis ι K V) (f : V →ₗ[K] V →ₗ[K] W)
    (S : Submodule K W) (hb : ∀ i j, f (b i) (b j) ∈ S) (u v : V) :
    f u v ∈ S := by
  classical
  have h : ∀ i, f (b i) v ∈ S := by
    intro i
    rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
    exact S.sum_mem fun j _ => S.smul_mem _ (hb i j)
  rw [← b.sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

/-- The concrete skew-adjointness condition defining the symplectic and
orthogonal Lie algebras. -/
def Skew (B : BilinForm K V) (T : Module.End K V) : Prop :=
  ∀ x y, B (T x) y + B x (T y) = 0

/-- Explicit spanning identity for the symplectic Lie algebra. The dual
basis removes the need to appeal to dimensions of a symmetric power. -/
theorem sum_symPair_eq_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BilinForm K V) (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (b : Basis ι K V) (T : Module.End K V) (hT : Skew B T) :
    ∑ i, symPair B (T (b i)) (B.dualBasis hnd b i) = (2 : K) • T := by
  classical
  letI := b.finiteDimensional_of_finite
  ext x
  have hc (i : ι) : B (T (b i)) x = B (T x) (b i) := by
    have h := hT (b i) x
    rw [← hB.neg_eq (T x) (b i)] at h
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  simp only [LinearMap.sum_apply, symPair_apply, Finset.sum_add_distrib,
    LinearMap.smul_apply]
  have hfirst : (∑ i, B (B.dualBasis hnd b i) x • T (b i)) = T x := by
    have hcoord (i : ι) : B (B.dualBasis hnd b i) x = b.repr x i := by
      simp [LinearMap.BilinForm.dualBasis, Basis.map_apply,
        LinearMap.BilinForm.apply_toDual_symm_apply]
    simp_rw [hcoord, ← map_smul, ← map_sum, b.sum_repr]
  have hsecond : (∑ i, B (T (b i)) x • B.dualBasis hnd b i) = T x := by
    simp_rw [hc, ← LinearMap.BilinForm.dualBasis_repr_apply hnd b]
    exact (B.dualBasis hnd b).sum_repr (T x)
  rw [hfirst, hsecond, two_smul]

/-- Explicit spanning identity for the orthogonal Lie algebra. -/
theorem sum_wedge_eq_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (b : Basis ι K V) (T : Module.End K V) (hT : Skew B T) :
    ∑ i, wedge B (T (b i)) (B.dualBasis hnd b i) = (2 : K) • T := by
  classical
  letI := b.finiteDimensional_of_finite
  ext x
  have hc (i : ι) : B (T (b i)) x = -B (T x) (b i) := by
    have h := hT (b i) x
    rw [hB.eq (b i) (T x)] at h
    exact eq_neg_of_add_eq_zero_left h
  simp only [LinearMap.sum_apply, wedge_apply, Finset.sum_sub_distrib,
    LinearMap.smul_apply]
  have hfirst : (∑ i, B (B.dualBasis hnd b i) x • T (b i)) = T x := by
    have hcoord (i : ι) : B (B.dualBasis hnd b i) x = b.repr x i := by
      simp [LinearMap.BilinForm.dualBasis, Basis.map_apply,
        LinearMap.BilinForm.apply_toDual_symm_apply]
    simp_rw [hcoord, ← map_smul, ← map_sum, b.sum_repr]
  have hsecond : (∑ i, B (T (b i)) x • B.dualBasis hnd b i) = -(T x) := by
    simp_rw [hc, neg_smul, Finset.sum_neg_distrib,
      ← LinearMap.BilinForm.dualBasis_repr_apply hnd b]
    rw [(B.dualBasis hnd b).sum_repr]
  rw [hfirst, hsecond, sub_neg_eq_add, two_smul]

/-- Any Lie subalgebra containing every polarized basis generator contains
the entire symplectic Lie algebra, in characteristic different from two. -/
theorem skew_mem_of_symPairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BilinForm K V) (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (b : Basis ι K V) (L : LieSubalgebra K (Module.End K V))
    (h2 : (2 : K) ≠ 0) (hb : ∀ i j, symPair B (b i) (b j) ∈ L)
    (T : Module.End K V) (hT : Skew B T) : T ∈ L := by
  apply of_smul_mem L h2
  rw [← sum_symPair_eq_two_smul B hB hnd b T hT]
  apply L.sum_mem
  intro i _
  exact bilin_mem_of_basis b (symPairBilin B) L.toSubmodule hb _ _

/-- Any Lie subalgebra containing every basis bivector contains the entire
orthogonal Lie algebra, in characteristic different from two. -/
theorem skew_mem_of_wedges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (b : Basis ι K V) (L : LieSubalgebra K (Module.End K V))
    (h2 : (2 : K) ≠ 0) (hb : ∀ i j, wedge B (b i) (b j) ∈ L)
    (T : Module.End K V) (hT : Skew B T) : T ∈ L := by
  apply of_smul_mem L h2
  rw [← sum_wedge_eq_two_smul B hB hnd b T hT]
  apply L.sum_mem
  intro i _
  exact bilin_mem_of_basis b (wedgeBilin B) L.toSubmodule hb _ _

/-- Extending a finite basis by zero allows the consecutive-vector induction
above to apply without a separate treatment of zero dimension. -/
def basisSequence {n : ℕ} (b : Basis (Fin n) K V) (i : ℕ) : V :=
  if hi : i < n then b ⟨i, hi⟩ else 0

@[simp] theorem basisSequence_coe {n : ℕ} (b : Basis (Fin n) K V) (i : Fin n) :
    basisSequence b i = b i := by simp [basisSequence, i.isLt]

/-- The complete linear-algebraic generation statement used in the
symplectic proof of `prop:density`: consecutive pairings connect the
rank-one infinitesimal generators to every infinitesimal isometry. -/
theorem symplectic_generation {n : ℕ} (B : BilinForm K V) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (b : Basis (Fin n) K V)
    (L : LieSubalgebra K (Module.End K V)) (h2 : (2 : K) ≠ 0)
    (hgen : ∀ i, transvection B (b i) ∈ L)
    (hconsec : ∀ i j : Fin n, i.val + 1 = j.val → B (b i) (b j) ≠ 0)
    (T : Module.End K V) (hT : Skew B T) : T ∈ L := by
  have hgen' : ∀ i < n, transvection B (basisSequence b i) ∈ L := by
    intro i hi
    simpa only [basisSequence, dif_pos hi] using hgen ⟨i, hi⟩
  have hconsec' : ∀ i, i + 1 < n →
      B (basisSequence b i) (basisSequence b (i + 1)) ≠ 0 := by
    intro i hi
    have hi' : i < n := by omega
    simpa only [basisSequence, dif_pos hi, dif_pos hi'] using
      hconsec ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl
  have hp := symPairs_mem_of_consecutive B hB L (basisSequence b) n hgen' hconsec'
  apply skew_mem_of_symPairs B hB hnd b L h2 _ T hT
  intro i j
  by_cases hij : i.val ≤ j.val
  · simpa only [basisSequence_coe] using hp j.val j.isLt i.val hij
  · rw [symPair_comm]
    simpa only [basisSequence_coe] using hp i.val i.isLt j.val (by omega)

/-- The complete linear-algebraic generation statement used in the
orthogonal proof of `prop:density`. The proof applies to any nonzero
basis norms, including the manuscript's norm-two cyclic vectors. -/
theorem orthogonal_generation {n : ℕ} (B : BilinForm K V) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (b : Basis (Fin n) K V)
    (L : LieSubalgebra K (Module.End K V)) (h2 : (2 : K) ≠ 0)
    (hnorm : ∀ i, B (b i) (b i) ≠ 0)
    (hconsec : ∀ i j : Fin n, i.val + 1 = j.val → wedge B (b i) (b j) ∈ L)
    (T : Module.End K V) (hT : Skew B T) : T ∈ L := by
  have hnorm' : ∀ i < n, B (basisSequence b i) (basisSequence b i) ≠ 0 := by
    intro i hi
    simpa only [basisSequence, dif_pos hi] using hnorm ⟨i, hi⟩
  have hconsec' : ∀ i, i + 1 < n →
      wedge B (basisSequence b i) (basisSequence b (i + 1)) ∈ L := by
    intro i hi
    have hi' : i < n := by omega
    simpa only [basisSequence, dif_pos hi, dif_pos hi'] using
      hconsec ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl
  have hp := wedges_mem_of_consecutive B hB L (basisSequence b) n hnorm' hconsec'
  apply skew_mem_of_wedges B hB hnd b L h2 _ T hT
  intro i j
  by_cases hij : i.val ≤ j.val
  · simpa only [basisSequence_coe] using hp j.val j.isLt i.val hij
  · have hji := hp i.val i.isLt j.val (by omega)
    simp only [basisSequence_coe] at hji
    rw [wedge_swap]
    exact L.neg_mem hji

/-- The one-parameter rank-one subgroup preserves an alternating form. -/
theorem transvection_parameter_preserves (B : BilinForm K V) (hB : B.IsAlt)
    (u x y : V) (t : K) :
    B (x + t • transvection B u x) (y + t • transvection B u y) = B x y := by
  simp only [transvection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hB.self_eq_zero u, ← hB.neg_eq u x]
  ring

/-- Natural powers of an infinitesimal transvection lie on its
one-parameter line, as used before the first commutator calculation. -/
theorem transvection_add_one_pow (B : BilinForm K V) (hB : B.IsAlt)
    (u : V) (n : ℕ) :
    (1 + transvection B u) ^ n = 1 + (n : K) • transvection B u := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      simp only [add_mul, mul_add, mul_one, one_mul, Algebra.smul_mul_assoc,
        transvection_sq_zero B hB, smul_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

/-- Conjugating a rank-one infinitesimal generator by an isometry conjugates
its direction vector, as used for the cyclic vectors `A^i e`. -/
theorem transvection_conjugate (B : BilinForm K V) (A : V ≃ₗ[K] V)
    (hA : ∀ x y, B (A x) (A y) = B x y) (u : V) :
    A.toLinearMap * transvection B u * A.symm.toLinearMap = transvection B (A u) := by
  ext x
  have hp : B u (A.symm x) = B (A u) x := by
    simpa only [A.apply_symm_apply] using (hA u (A.symm x)).symm
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe, transvection_apply,
    map_smul, hp]

end HGM.Density
