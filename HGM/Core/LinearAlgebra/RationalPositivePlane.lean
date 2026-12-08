import HGM.Core.Lattices.Arithmetic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Descent of two positive directions to a rational plane

Positive index at least two is used through its intrinsic meaning: there is a
real subspace of dimension at least two on which the form is positive definite.
The rational plane is obtained by density and openness of the positive Gram
conditions; it is not an extra hypothesis.
-/

noncomputable section

open LinearMap (BilinForm)
open Submodule Module

namespace HGM

/-- The positive index of a real bilinear form: the largest dimension of a
subspace on which its quadratic pairing is positive definite. For a symmetric
form of signature `(a,b)`, this is the `a` in the manuscript's convention. -/
def realPositiveIndex {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : BilinForm ℝ V) : ℕ :=
  sSup {n : ℕ | ∃ P : Submodule ℝ V, Module.finrank ℝ P = n ∧
    ∀ x ∈ P, x ≠ 0 → 0 < B x x}

/-- Finite dimensionality makes the positive index attain its defining
maximum. -/
theorem exists_positive_subspace_of_positiveIndex_ge_two {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : BilinForm ℝ V) (hindex : 2 ≤ realPositiveIndex B) :
    ∃ P : Submodule ℝ V, 2 ≤ Module.finrank ℝ P ∧
      ∀ x ∈ P, x ≠ 0 → 0 < B x x := by
  let S : Set ℕ := {n | ∃ P : Submodule ℝ V, Module.finrank ℝ P = n ∧
    ∀ x ∈ P, x ≠ 0 → 0 < B x x}
  have hfinite : S.Finite := (Set.finite_Iic (Module.finrank ℝ V)).subset (by
    rintro n ⟨P, rfl, _⟩
    exact Submodule.finrank_le P)
  have hnonempty : S.Nonempty := by
    refine ⟨0, ⊥, by simp, ?_⟩
    intro x hx hx0
    exact False.elim (hx0 (by simpa using hx))
  obtain ⟨P, hdim, hpos⟩ := hnonempty.csSup_mem hfinite
  refine ⟨P, ?_, hpos⟩
  rw [hdim]
  exact hindex

/-- A real positive definite subspace of dimension at least two supplies a pair
with positive leading Gram entry and positive Gram determinant. -/
theorem real_positive_subspace_has_positive_gram {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : BilinForm ℝ V) (P : Submodule ℝ V)
    (hdim : 2 ≤ Module.finrank ℝ P) (hpos : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    ∃ u v : V, 0 < B u u ∧ 0 < B u u * B v v - (B u v) ^ 2 := by
  have huP : ∃ u : P, u ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp (by omega)
  obtain ⟨u, hu⟩ := huP
  have huV : (u : V) ≠ 0 := by
    intro h
    exact hu (Subtype.ext h)
  let f : P →ₗ[ℝ] ℝ := (B (u : V)).comp P.subtype
  have hker := f.finrank_range_add_finrank_ker
  have hrange : Module.finrank ℝ f.range ≤ 1 := by
    simpa using Submodule.finrank_le f.range
  have hkerpos : 0 < Module.finrank ℝ f.ker := by omega
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hkerpos
  have hvV : (v.1 : V) ≠ 0 := by
    intro h
    exact hv (Subtype.ext (Subtype.ext h))
  have huv : B (u : V) (v.1 : V) = 0 := v.2
  refine ⟨u, v.1, hpos _ u.2 huV, ?_⟩
  rw [huv, zero_pow (by decide), sub_zero]
  exact mul_pos (hpos _ u.2 huV) (hpos _ v.1.2 hvV)

/-- Sylvester's two-dimensional criterion, with rational coefficients, produces
an actual positive definite rational plane. -/
theorem rational_positive_plane_of_positive_gram {W : Type*}
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (q : BilinForm ℚ W) (hq : q.IsSymm) (u v : W)
    (hu : 0 < q u u) (hdet : 0 < q u u * q v v - (q u v) ^ 2) :
    ∃ P : Submodule ℚ W, 2 ≤ Module.finrank ℚ P ∧
      ∀ x ∈ P, x ≠ 0 → 0 < q x x := by
  let A := q u u
  let b := q u v
  let C := q v v
  let D := A*C-b^2
  have hA : 0 < A := hu
  have hD : 0 < D := hdet
  have hcomb (r s : ℚ) (hrs : r ≠ 0 ∨ s ≠ 0) :
      0 < q (r • u + s • v) (r • u + s • v) := by
    have hid : A * q (r • u + s • v) (r • u + s • v) =
        (A*r+b*s)^2 + D*s^2 := by
      simp only [BilinForm.add_left, BilinForm.add_right,
        BilinForm.smul_left, BilinForm.smul_right]
      rw [hq.eq v u]
      dsimp [A, b, C, D]
      ring
    by_cases hs : s = 0
    · have hr : r ≠ 0 := hrs.resolve_right (fun h => h hs)
      simp only [hs, zero_smul, add_zero, BilinForm.smul_left, BilinForm.smul_right]
      simpa only [pow_two, mul_assoc] using mul_pos (sq_pos_of_ne_zero hr) hu
    · have hterm : 0 < D*s^2 := mul_pos hD (sq_pos_of_ne_zero hs)
      have hprod : 0 < A * q (r • u + s • v) (r • u + s • v) := by
        rw [hid]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) hterm
      exact (mul_pos_iff_of_pos_left hA).mp hprod
  have hind (r s : ℚ) (h : r • u + s • v = 0) : r = 0 ∧ s = 0 := by
    by_contra hn
    have hrs : r ≠ 0 ∨ s ≠ 0 := by
      by_cases hr : r = 0
      · right
        intro hs
        exact hn ⟨hr, hs⟩
      · exact Or.inl hr
    have hp := hcomb r s hrs
    simp [h] at hp
  let P : Submodule ℚ W := Submodule.span ℚ {u, v}
  have huP : u ∈ P := Submodule.subset_span (by simp)
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  have hv0 : v ≠ 0 := by
    intro hv
    exact one_ne_zero (hind 0 1 (by simp [hv])).2
  have hli : LinearIndependent ℚ ![(⟨u, huP⟩ : P), ⟨v, hvP⟩] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, ?_⟩
    · intro h
      exact hv0 (congrArg Subtype.val h)
    · intro a h
      have he : u + (-a) • v = 0 := by
        have he := congrArg Subtype.val h
        change a • v = u at he
        rw [← he]
        module
      exact one_ne_zero (hind 1 (-a) (by simpa using he)).1
  refine ⟨P, ?_, ?_⟩
  · simpa using hli.fintype_card_le_finrank
  · intro x hx hx0
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hx
    have hne : r ≠ 0 ∨ s ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx0 (by rw [← hrs, h.1, h.2]; simp)
    rw [← hrs]
    exact hcomb r s hne

/-- Density of a rational structure descends positive index at least two to a
positive definite rational plane. The real input is a real positive definite
subspace, which is precisely the intrinsic positive-index condition. -/
theorem rational_positive_plane_of_dense_real_positive_subspace
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : BilinForm ℝ V) (q : BilinForm ℚ W) (hq : q.IsSymm)
    (ι : W → V) (hdense : DenseRange ι)
    (hcast : ∀ x y : W, (q x y : ℝ) = B (ι x) (ι y))
    (P : Submodule ℝ V) (hdim : 2 ≤ Module.finrank ℝ P)
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < B x x) :
    ∃ R : Submodule ℚ W, 2 ≤ Module.finrank ℚ R ∧
      ∀ x ∈ R, x ≠ 0 → 0 < q x x := by
  obtain ⟨u, v, hu, huv⟩ := real_positive_subspace_has_positive_gram B P hdim hpos
  haveI : IsModuleTopology ℝ V :=
    isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := V)
  have hB : Continuous (fun p : V × V => B p.1 p.2) :=
    IsModuleTopology.continuous_bilinear_of_finite_left B
  have hdiag : Continuous (fun x : V => B x x) :=
    hB.comp (continuous_id.prodMk continuous_id)
  let U : Set (V × V) := {p | 0 < B p.1 p.1 ∧
    0 < B p.1 p.1 * B p.2 p.2 - (B p.1 p.2)^2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (hdiag.comp continuous_fst)).inter
      (isOpen_lt continuous_const
        (((hdiag.comp continuous_fst).mul (hdiag.comp continuous_snd)).sub (hB.pow 2)))
  have hd : DenseRange (Prod.map ι ι) := hdense.prodMap hdense
  obtain ⟨_, ⟨⟨x, y⟩, rfl⟩, hxy⟩ :=
    Dense.exists_mem_open hd hU ⟨(u, v), hu, huv⟩
  have hx : 0 < q x x := by
    have h := hxy.1
    change 0 < B (ι x) (ι x) at h
    rw [← hcast x x] at h
    exact_mod_cast h
  have hdxy : 0 < q x x * q y y - (q x y)^2 := by
    have h := hxy.2
    change 0 < B (ι x) (ι x) * B (ι y) (ι y) - (B (ι x) (ι y))^2 at h
    rw [← hcast x x, ← hcast y y, ← hcast x y] at h
    exact_mod_cast h
  exact rational_positive_plane_of_positive_gram q hq x y hx hdxy

/-- Numerical positive index at least two descends to a positive rational
plane; this is the signature-to-rational-plane step in `lem:eichler`(b). -/
theorem rational_positive_plane_of_positiveIndex_ge_two
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : BilinForm ℝ V) (q : BilinForm ℚ W) (hq : q.IsSymm)
    (ι : W → V) (hdense : DenseRange ι)
    (hcast : ∀ x y : W, (q x y : ℝ) = B (ι x) (ι y))
    (hindex : 2 ≤ realPositiveIndex B) :
    ∃ R : Submodule ℚ W, 2 ≤ Module.finrank ℚ R ∧
      ∀ x ∈ R, x ≠ 0 → 0 < q x x := by
  obtain ⟨P, hdim, hpos⟩ := exists_positive_subspace_of_positiveIndex_ge_two B hindex
  exact rational_positive_plane_of_dense_real_positive_subspace B q hq ι hdense hcast P hdim hpos

/-- Lemma `lem:eichler`(b) with its real positive-index assumption represented
intrinsically by a real positive subspace of dimension at least two. The
rational-plane construction is proved above, not assumed. -/
theorem orthogonal_index_eq_zero_of_real_positive_subspace
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : BilinForm ℝ V) (q : BilinForm ℚ W) (hq : q.IsSymm) (hnd : q.Nondegenerate)
    (ι : W → V) (hdense : DenseRange ι)
    (hcast : ∀ x y : W, (q x y : ℝ) = B (ι x) (ι y))
    (P : Submodule ℝ V) (hdim : 2 ≤ Module.finrank ℝ P)
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < B x x)
    (Λ : Submodule ℤ W) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set W) = ⊤)
    (u₀ : W) (hu₀ : u₀ ≠ 0) (hiso : q u₀ u₀ = 0)
    (e : W) (H : Subgroup (integralFormGroup q Λ))
    (hpositive : ∀ g ∈ H, 0 < q e (g.val e)) : H.index = 0 := by
  obtain ⟨R, hRdim, hRpos⟩ :=
    rational_positive_plane_of_dense_real_positive_subspace B q hq ι hdense hcast P hdim hpos
  exact orthogonal_index_eq_zero_of_positive_plane q hq hnd Λ hfg hspan
    u₀ hu₀ hiso R hRdim hRpos e H hpositive

/-- The numerical positive-index version of `lem:eichler`(b), with all
rational-positive-plane and lattice steps proved. -/
theorem orthogonal_index_eq_zero_of_positiveIndex_ge_two
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (B : BilinForm ℝ V) (q : BilinForm ℚ W) (hq : q.IsSymm) (hnd : q.Nondegenerate)
    (ι : W → V) (hdense : DenseRange ι)
    (hcast : ∀ x y : W, (q x y : ℝ) = B (ι x) (ι y))
    (hindex : 2 ≤ realPositiveIndex B)
    (Λ : Submodule ℤ W) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set W) = ⊤)
    (u₀ : W) (hu₀ : u₀ ≠ 0) (hiso : q u₀ u₀ = 0)
    (e : W) (H : Subgroup (integralFormGroup q Λ))
    (hpositive : ∀ g ∈ H, 0 < q e (g.val e)) : H.index = 0 := by
  obtain ⟨R, hRdim, hRpos⟩ :=
    rational_positive_plane_of_positiveIndex_ge_two B q hq ι hdense hcast hindex
  exact orthogonal_index_eq_zero_of_positive_plane q hq hnd Λ hfg hspan
    u₀ hu₀ hiso R hRdim hRpos e H hpositive

end HGM
