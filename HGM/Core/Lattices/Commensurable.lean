import HGM.Core.Lattices.Basic
import HGM.Core.Zariski.Transport
import Mathlib.Algebra.Module.RingHom
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat

/-! # Rationally commensurable lattices in a real vector space

The rational span may be a proper subset of the real vector space.  None of
the arguments below replaces that span by the whole real space over `ℚ`.
-/

noncomputable section

namespace HGM.Core.Lattices

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The canonical restriction of real scalars to rational scalars. -/
abbrev rationalModule (V : Type*) [AddCommGroup V] [Module ℝ V] : Module ℚ V :=
  Module.compHom V (Rat.castHom ℝ)

local instance : Module ℚ V := rationalModule V

def rationalSpan (M : Submodule ℤ V) : Submodule ℚ V := Submodule.span ℚ (M : Set V)

/-- A single denominator clears every element of one finitely generated
integral module into any other module containing its rational span. -/
theorem exists_common_denominator (M N : Submodule ℤ V) (hfg : M.FG)
    (hspan : rationalSpan M ≤ rationalSpan N) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ x ∈ M, (n : ℚ) • x ∈ N := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hfinite : ∀ t : Finset V, (∀ x ∈ t, x ∈ M) → ∃ n : ℤ, n ≠ 0 ∧
      ∀ x ∈ t, (n : ℚ) • x ∈ N := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_ne_zero, by simp⟩
    | @insert x t hxt ih =>
      intro ht
      obtain ⟨n, hn, hnt⟩ := ih (fun y hy => ht y (Finset.mem_insert_of_mem hy))
      obtain ⟨m, hm, hmx⟩ := HGM.exists_int_smul_mem_of_mem_span N x
        (hspan (Submodule.subset_span (ht x (Finset.mem_insert_self x t))))
      refine ⟨n*m, mul_ne_zero hn hm, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simpa only [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul] using N.smul_mem n hmx
      · have hh := N.smul_mem m (hnt y hy)
        simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_mul, mul_comm] using hh
  obtain ⟨n, hn, hns⟩ := hfinite s (by
    intro x hx
    rw [← hs]
    exact Submodule.subset_span hx)
  refine ⟨n, hn, ?_⟩
  intro x hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hns y hy
  | zero => simp
  | add y z hy hz ihy ihz => simpa only [smul_add] using N.add_mem ihy ihz
  | smul a y hy ih =>
    have hh := N.smul_mem a ih
    simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm] using hh

theorem exists_positive_denominator (M N : Submodule ℤ V) (hfg : M.FG)
    (hspan : rationalSpan M ≤ rationalSpan N) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ M, (n : ℚ) • x ∈ N := by
  obtain ⟨z, hz, hzx⟩ := exists_common_denominator M N hfg hspan
  refine ⟨z.natAbs, Int.natAbs_pos.mpr hz, ?_⟩
  intro x hx
  have h := N.smul_mem (Int.sign z) (hzx x hx)
  simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← Int.cast_mul,
    Int.sign_mul_self, Int.cast_natCast] using h

/-- The same positive integer works on both sides of the lattice sandwich. -/
theorem exists_sandwich (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℚ) • M ≤ N ∧ N ≤ (n : ℚ)⁻¹ • M := by
  obtain ⟨a, ha, hax⟩ := exists_positive_denominator M N hM hspan.le
  obtain ⟨b, hb, hbx⟩ := exists_positive_denominator N M hN hspan.ge
  refine ⟨a*b, Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have h := N.smul_mem (b : ℤ) (hax y hy)
    simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
      Nat.cast_mul, mul_comm] using h
  · intro x hx
    apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    refine ⟨((a*b : ℕ) : ℚ) • x, ?_, ?_⟩
    · have h := M.smul_mem (a : ℤ) (hbx x hx)
      simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
        Nat.cast_mul] using h
    · rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast
        (Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt hb))), one_smul]

theorem rationalSpan_smul (M : Submodule ℤ V) (q : ℚ) (hq : q ≠ 0) :
    rationalSpan (q • M) = rationalSpan M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (rationalSpan M).smul_mem q (Submodule.subset_span hy)
  · apply Submodule.span_le.mpr
    intro x hx
    have hh : q • x ∈ rationalSpan (q • M) :=
      Submodule.subset_span (Submodule.smul_mem_pointwise_smul x q M hx)
    simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using
      (rationalSpan (q • M)).smul_mem q⁻¹ hh

theorem finite_quotient (K L : Submodule ℤ V) (hfg : L.FG)
    (hspan : rationalSpan L ≤ rationalSpan K) : Finite (L ⧸ K.comap L.subtype) := by
  letI : Module.Finite ℤ L := Module.Finite.iff_fg.mpr hfg
  apply Module.finite_of_fg_torsion
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨n, hn, hnx⟩ := HGM.exists_int_smul_mem_of_mem_span K (x : V)
      (hspan (Submodule.subset_span x.property))
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change n • ((K.comap L.subtype).mkQ x) = 0
    rw [← map_smul]
    change n • x ∈ LinearMap.ker (K.comap L.subtype).mkQ
    rw [Submodule.ker_mkQ]
    change n • (x : V) ∈ K
    simpa only [Int.cast_smul_eq_zsmul ℚ] using hnx

theorem finite_interval (K L : Submodule ℤ V) (hfg : L.FG)
    (hspan : rationalSpan L ≤ rationalSpan K) : Finite (Set.Icc K L) := by
  let K' := K.comap L.subtype
  haveI : Finite (L ⧸ K') := finite_quotient K L hfg hspan
  haveI : Finite (Submodule ℤ (L ⧸ K')) :=
    Finite.of_injective (fun N : Submodule ℤ (L ⧸ K') => (N : Set (L ⧸ K')))
      SetLike.coe_injective
  haveI : Finite (Set.Ici K') :=
    Finite.of_equiv (Submodule ℤ (L ⧸ K')) (Submodule.comapMkQRelIso K').toEquiv
  let f : Set.Icc K L → Set.Ici K' := fun N =>
    ⟨N.val.comap L.subtype, Submodule.comap_mono N.property.1⟩
  apply Finite.of_injective f
  intro N M h
  apply Subtype.ext
  have hh : N.val.comap L.subtype = M.val.comap L.subtype := congrArg Subtype.val h
  have hm := congrArg (Submodule.map L.subtype) hh
  simpa only [Submodule.map_comap_subtype, inf_eq_right.mpr N.property.2,
    inf_eq_right.mpr M.property.2] using hm

/-- Real-linear automorphisms preserving the literal integer module. -/
def latticeStabilizer (M : Submodule ℤ V) : Subgroup (V ≃ₗ[ℝ] V) :=
  MulAction.stabilizer (V ≃ₗ[ℝ] V) M

@[simp] theorem mem_latticeStabilizer (M : Submodule ℤ V) (g : V ≃ₗ[ℝ] V) :
    g ∈ latticeStabilizer M ↔ ∀ x, g x ∈ M ↔ x ∈ M := by
  change g • M = M ↔ _
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact g.injective hxy ▸ hy
    · intro hx
      rw [← h]
      exact Submodule.smul_mem_pointwise_smul x g M hx
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact (h y).mpr hy
    · intro hx
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨g.symm x, (h _).mp (by simpa using hx), by simp⟩

theorem linear_smul_comm (g : V ≃ₗ[ℝ] V) (q : ℚ) (M : Submodule ℤ V) :
    g • (q • M) = q • (g • M) := by
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨g z, ⟨z, hz, rfl⟩, (g.map_smul (q : ℝ) z).symm⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨q • z, ⟨z, hz, rfl⟩, g.map_smul (q : ℝ) z⟩

theorem finite_lattice_orbit (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N) :
    Finite (MulAction.orbit (latticeStabilizer M) N) := by
  obtain ⟨n, hn, hbounds⟩ := exists_sandwich M N hM hN hspan
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let K : Submodule ℤ V := (n : ℚ) • M
  let L : Submodule ℤ V := (n : ℚ)⁻¹ • M
  have hLfg : L.FG := hM.map _
  have hKL : rationalSpan L ≤ rationalSpan K := by
    dsimp only [L, K]
    rw [rationalSpan_smul M _ (inv_ne_zero hnq), rationalSpan_smul M _ hnq]
  haveI : Finite (Set.Icc K L) := finite_interval K L hLfg hKL
  have horbit : ∀ P ∈ MulAction.orbit (latticeStabilizer M) N, K ≤ P ∧ P ≤ L := by
    intro P hP
    obtain ⟨g, rfl⟩ := hP
    have hg : (g : V ≃ₗ[ℝ] V) • M = M := g.property
    have hK : (g : V ≃ₗ[ℝ] V) • K = K := by
      dsimp only [K]; rw [linear_smul_comm, hg]
    have hL : (g : V ≃ₗ[ℝ] V) • L = L := by
      dsimp only [L]; rw [linear_smul_comm, hg]
    constructor
    · have h : (g : V ≃ₗ[ℝ] V) • K ≤ (g : V ≃ₗ[ℝ] V) • N :=
        Submodule.map_mono hbounds.1
      simpa only [hK] using h
    · have h : (g : V ≃ₗ[ℝ] V) • N ≤ (g : V ≃ₗ[ℝ] V) • L :=
        Submodule.map_mono hbounds.2
      simpa only [hL] using h
  exact Finite.of_injective
    (fun P : MulAction.orbit (latticeStabilizer M) N =>
      (⟨P.val, horbit P.val P.property⟩ : Set.Icc K L))
    (fun P Q h => Subtype.ext (congrArg (fun R : Set.Icc K L => (R : Submodule ℤ V)) h))

theorem stabilizers_commensurable (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N) :
    (latticeStabilizer M).Commensurable (latticeStabilizer N) := by
  have hindex (A B : Submodule ℤ V) (hA : A.FG) (hB : B.FG)
      (hs : rationalSpan A = rationalSpan B) :
      (latticeStabilizer B).relIndex (latticeStabilizer A) ≠ 0 := by
    haveI := finite_lattice_orbit A B hA hB hs
    haveI : Finite ((latticeStabilizer A) ⧸ MulAction.stabilizer (latticeStabilizer A) B) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (latticeStabilizer A) B)
    have hh : (latticeStabilizer B).subgroupOf (latticeStabilizer A) =
        MulAction.stabilizer (latticeStabilizer A) B := by ext g; rfl
    rw [Subgroup.relIndex, hh]
    exact Subgroup.finiteIndex_of_finite_quotient.index_ne_zero
  exact ⟨hindex N M hN hM hspan.symm, hindex M N hM hN hspan⟩

/-- In particular the stabilizers are commensurable inside any actual
ambient algebraic group, since no closedness assumption on `S` is needed. -/
theorem restricted_stabilizers_commensurable (M N : Submodule ℤ V)
    (hM : M.FG) (hN : N.FG) (hspan : rationalSpan M = rationalSpan N)
    (S : Subgroup (V ≃ₗ[ℝ] V)) :
    (S ⊓ latticeStabilizer M).Commensurable (S ⊓ latticeStabilizer N) := by
  simpa only [inf_comm S] using HGM.Core.LatticeIndex.commensurable_inf_right
    (stabilizers_commensurable M N hM hN hspan) S

end HGM.Core.Lattices
