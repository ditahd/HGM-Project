import HGM.Core.Zariski.Linear
import HGM.Core.LinearAlgebra.SymplecticGeneration
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Propagation of transvection directions in a Zariski closure -/

noncomputable section

namespace HGM.Zariski

open Module
open LinearMap (BilinForm)
open Polynomial
open HGM.SymplecticGeneration

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]

/-- All parameters of a vector transvection belong to the actual Zariski closure. -/
def Available (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt) (u : V) : Prop :=
  ∀ t, transvectionEquiv B hB u t ∈ linearClosure b Γ

theorem available_zero (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt) : Available b Γ B hB 0 := by
  intro t
  have h : transvectionEquiv B hB 0 t = 1 := by ext x; simp
  rw [h]
  exact (linearClosure b Γ).one_mem

theorem available_smul (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt) {u : V} (hu : Available b Γ B hB u)
    (c : K) : Available b Γ B hB (c • u) := by
  intro t
  have h : transvectionEquiv B hB (c • u) t = transvectionEquiv B hB u (t * c * c) := by
    ext x
    simp only [transvectionEquiv_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_smul]
    module
  rw [h]
  exact hu _

/-- Conjugation adds two available directions when their pairing is nonzero. -/
theorem available_add_of_pair_ne_zero (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt) {u v : V}
    (hu : Available b Γ B hB u) (hv : Available b Γ B hB v) (huv : B u v ≠ 0) :
    Available b Γ B hB (u + v) := by
  intro t
  have hs : transvectionEquiv B hB u (B u v)⁻¹ v = u + v := by
    rw [transvectionEquiv_apply, inv_mul_cancel₀ huv, one_smul, add_comm]
  rw [← hs, ← transvectionEquiv_conjugate B hB
    (transvectionEquiv B hB u (B u v)⁻¹)
    (transvectionEquiv_isometry B hB u (B u v)⁻¹)]
  exact (linearClosure b Γ).mul_mem
    ((linearClosure b Γ).mul_mem (hu _) (hv t)) ((linearClosure b Γ).inv_mem (hu _))

/-- Quadratic coordinate polynomials of a transvection whose direction runs
along the affine line `u+s v`. -/
def directionPolys (b : Basis n K V) (B : BilinForm K V) (u v : V) (t : K) :
    Bool × n × n → K[X]
  | (flag, i, j) =>
    Polynomial.C (b.repr (b j) i) +
      Polynomial.C (if flag then -t else t) *
      (Polynomial.C (B u (b j)) + Polynomial.X * Polynomial.C (B v (b j))) *
      (Polynomial.C (b.repr u i) + Polynomial.X * Polynomial.C (b.repr v i))

theorem linearCoord_direction (b : Basis n K V) (B : BilinForm K V) (hB : B.IsAlt)
    (u v : V) (s t : K) (i : Bool × n × n) :
    linearCoord b (transvectionEquiv B hB (u + s • v) t) i =
      Polynomial.eval s (directionPolys b B u v t i) := by
  rcases i with ⟨flag, i, j⟩
  cases flag <;>
    simp [directionPolys, transvectionEquiv_symm, transvectionEquiv_apply,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  all_goals ring

/-- Specialization fills any finite exceptional set of direction parameters. -/
theorem available_of_cofinite_direction [Infinite K]
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (B : BilinForm K V) (hB : B.IsAlt)
    (u v : V) (bad : Set K) (hbad : bad.Finite)
    (h : ∀ s, s ∉ bad → Available b Γ B hB (u + s • v)) (s : K) :
    Available b Γ B hB (u + s • v) := by
  intro t
  apply (mem_linearClosure_iff b Γ _).mpr
  apply curve_mem_closure_of_cofinite (linearCoord b) (Γ : Set _)
    (fun s => transvectionEquiv B hB (u + s • v) t)
    (directionPolys b B u v t) (fun s i => linearCoord_direction b B hB u v s t i)
    bad hbad
  intro c hc
  exact (mem_linearClosure_iff b Γ _).mp (h c hc t)

/-- If all directions of a subspace are available, adding a direction paired
nontrivially with that subspace gives every affine sum with that direction.
The zero-pairing locus is filled by an actual polynomial specialization. -/
theorem available_add_subspace [Infinite K]
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (B : BilinForm K V) (hB : B.IsAlt)
    (W : Submodule K V) (hW : ∀ u ∈ W, Available b Γ B hB u)
    {v w : V} (hv : Available b Γ B hB v) (hw : w ∈ W) (hwv : B w v ≠ 0)
    {u : V} (hu : u ∈ W) : Available b Γ B hB (u + v) := by
  by_cases huv : B u v = 0
  · have hgeneric : ∀ s : K, s ∉ ({0} : Set K) →
        Available b Γ B hB ((u + v) + s • w) := by
      intro s hs
      have hs0 : s ≠ 0 := by simpa only [Set.mem_singleton_iff] using hs
      have hpair : B (u + s • w) v ≠ 0 := by
        simpa [huv, smul_eq_mul] using mul_ne_zero hs0 hwv
      have h := available_add_of_pair_ne_zero b Γ B hB
        (hW _ (W.add_mem hu (W.smul_mem s hw))) hv hpair
      convert h using 1
      abel
    have h := available_of_cofinite_direction b Γ B hB (u + v) w {0}
      (Set.finite_singleton 0) hgeneric 0
    simpa using h
  · exact available_add_of_pair_ne_zero b Γ B hB (hW u hu) hv huv

/-- One connected direction enlarges an entire available subspace. -/
theorem available_sup_span [Infinite K]
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (B : BilinForm K V) (hB : B.IsAlt)
    (W : Submodule K V) (hW : ∀ u ∈ W, Available b Γ B hB u)
    {v w : V} (hv : Available b Γ B hB v) (hw : w ∈ W) (hwv : B w v ≠ 0) :
    ∀ u ∈ W ⊔ Submodule.span K {v}, Available b Γ B hB u := by
  intro z hz
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  by_cases hc : c = 0
  · subst c
    simpa using hW u hu
  have h := available_add_subspace b Γ B hB W hW hv hw hwv
    (u := c⁻¹ • u) (W.smul_mem c⁻¹ hu)
  have h' := available_smul b Γ B hB h c
  convert h' using 1
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Coordinate direction of a fixed transvection parameter line. -/
def transvectionDirection (b : Basis n K V) (B : BilinForm K V) (u : V) :
    Bool × n × n → K
  | (false, i, j) => B u (b j) * b.repr u i
  | (true, i, j) => -(B u (b j) * b.repr u i)

theorem linearCoord_transvection_parameter (b : Basis n K V) (B : BilinForm K V)
    (hB : B.IsAlt) (u : V) (t : K) (i : Bool × n × n) :
    linearCoord b (transvectionEquiv B hB u t) i =
      linearCoord b 1 i + t * transvectionDirection b B u i := by
  have hone : (1 : V ≃ₗ[K] V).symm = 1 := rfl
  rcases i with ⟨flag, i, j⟩
  cases flag <;>
    simp [transvectionDirection, transvectionEquiv_symm, transvectionEquiv_apply,
      map_add, map_smul, smul_eq_mul, hone]
  all_goals ring

theorem transvectionEquiv_mul_parameter (B : BilinForm K V) (hB : B.IsAlt)
    (u : V) (s t : K) :
    transvectionEquiv B hB u s * transvectionEquiv B hB u t =
      transvectionEquiv B hB u (s + t) := by
  ext x
  simp only [LinearEquiv.mul_apply, transvectionEquiv_apply, map_add, map_smul,
    hB.self_eq_zero, mul_zero]
  module

theorem transvectionEquiv_one_pow (B : BilinForm K V) (hB : B.IsAlt)
    (u : V) (k : ℕ) :
    transvectionEquiv B hB u 1 ^ k = transvectionEquiv B hB u (k : K) := by
  induction k with
  | zero => ext x; simp
  | succ k ih => rw [pow_succ, ih, transvectionEquiv_mul_parameter, Nat.cast_add, Nat.cast_one]

/-- A single integral-parameter transvection in the subgroup supplies its
entire parameter line in the Zariski closure, by infinitely many powers. -/
theorem available_of_mem [CharZero K]
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (B : BilinForm K V) (hB : B.IsAlt)
    (u : V) (hgen : transvectionEquiv B hB u 1 ∈ Γ) : Available b Γ B hB u := by
  intro t
  apply (mem_linearClosure_iff b Γ _).mpr
  apply line_mem_closure (linearCoord b) (Γ : Set _) (transvectionEquiv B hB u)
    (linearCoord b 1) (transvectionDirection b B u)
    (linearCoord_transvection_parameter b B hB u)
  intro k
  apply (mem_linearClosure_iff b Γ _).mp
  apply le_linearClosure b Γ
  rw [← transvectionEquiv_one_pow]
  exact Γ.pow_mem hgen k

/-- Successive spans of an ordered vector sequence. -/
def prefixSpace (v : ℕ → V) : ℕ → Submodule K V
  | 0 => ⊥
  | k + 1 => prefixSpace v k ⊔ Submodule.span K {v k}

theorem mem_prefixSpace (v : ℕ → V) {i k : ℕ} (hi : i < k) :
    v i ∈ prefixSpace (K := K) v k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hik : i = k
      · subst i
        exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      · exact Submodule.mem_sup_left (ih (by omega))

/-- Every vector in a prefix span becomes available from consecutive
nonzero pairings. The proof enlarges spans and fills the exceptional
zero-pairing locus by polynomial specialization. -/
theorem available_prefixSpace [Infinite K]
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (B : BilinForm K V) (hB : B.IsAlt)
    (v : ℕ → V) (N : ℕ)
    (hgen : ∀ i < N, Available b Γ B hB (v i))
    (hpair : ∀ i, i + 1 < N → B (v i) (v (i + 1)) ≠ 0) :
    ∀ k ≤ N, ∀ u ∈ prefixSpace (K := K) v k, Available b Γ B hB u := by
  intro k
  induction k with
  | zero =>
      intro hk u hu
      have hu0 : u = 0 := hu
      subst u
      exact available_zero b Γ B hB
  | succ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst k
        intro u hu
        have hu' : u ∈ Submodule.span K {v 0} := by simpa [prefixSpace] using hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu'
        exact available_smul b Γ B hB (hgen 0 (by omega)) c
      · exact available_sup_span b Γ B hB (prefixSpace v k) (ih (by omega))
          (hgen k (by omega)) (mem_prefixSpace v (i := k - 1) (by omega))
          (by have h := hpair (k - 1) (by omega)
              simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h)

/-- From a connected basis of integral-parameter transvections, the actual
Zariski closure contains every vector transvection. -/
theorem all_available_of_connected_basis [CharZero K]
    {N : ℕ} (b : Basis (Fin N) K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt)
    (hgen : ∀ i, transvectionEquiv B hB (b i) 1 ∈ Γ)
    (hpair : ∀ i j : Fin N, i.val + 1 = j.val → B (b i) (b j) ≠ 0) :
    ∀ u, Available b Γ B hB u := by
  let v : ℕ → V := fun i => if hi : i < N then b ⟨i, hi⟩ else 0
  have hv (i : Fin N) : v i = b i := by simp [v, i.isLt]
  have hg : ∀ i < N, Available b Γ B hB (v i) := by
    intro i hi
    simpa only [v, dif_pos hi] using available_of_mem b Γ B hB (b ⟨i, hi⟩) (hgen _)
  have hp : ∀ i, i + 1 < N → B (v i) (v (i + 1)) ≠ 0 := by
    intro i hi
    have hi' : i < N := by omega
    simpa only [v, dif_pos hi, dif_pos hi'] using hpair ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl
  have htop : prefixSpace (K := K) v N = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro u ⟨i, rfl⟩
    rw [← hv i]
    exact mem_prefixSpace v i.isLt
  intro u
  exact available_prefixSpace b Γ B hB v N hg hp N le_rfl u (by rw [htop]; exact Submodule.mem_top)

/-- The symplectic inclusion in `prop:density`, proved using polynomial
closure and constructive transvection generation, without a Lie-connectedness
axiom or assumed density theorem. -/
theorem isometry_mem_linearClosure_of_connected_basis [CharZero K]
    {N : ℕ} (b : Basis (Fin N) K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hgen : ∀ i, transvectionEquiv B hB (b i) 1 ∈ Γ)
    (hpair : ∀ i j : Fin N, i.val + 1 = j.val → B (b i) (b j) ≠ 0)
    (g : V ≃ₗ[K] V) (hg : Isometry B g) : g ∈ linearClosure b Γ := by
  letI := b.finiteDimensional_of_finite
  exact isometry_mem_of_transvections B hB hnd (linearClosure b Γ)
    (all_available_of_connected_basis b Γ B hB hgen hpair) g hg

/-- The abstract symplectic density theorem underlying `prop:density`:
a form-preserving subgroup containing the transvections of a consecutively
paired basis has exactly the full symplectic group as its Zariski closure. -/
theorem linearClosure_eq_symplecticGroup_of_connected_basis [CharZero K]
    {N : ℕ} (b : Basis (Fin N) K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hΓ : ∀ g ∈ Γ, ∀ x y, B (g x) (g y) = B x y)
    (hgen : ∀ i, transvectionEquiv B hB (b i) 1 ∈ Γ)
    (hpair : ∀ i j : Fin N, i.val + 1 = j.val → B (b i) (b j) ≠ 0) :
    linearClosure b Γ = symplecticGroup B := by
  apply Subgroup.ext
  intro g
  constructor
  · exact linearClosure_preserves_bilinear b Γ B hΓ
  · exact isometry_mem_linearClosure_of_connected_basis b Γ B hB hnd hgen hpair g

end HGM.Zariski
