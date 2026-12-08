import HGM.Core.Lattices.Arithmetic
import HGM.Core.Lattices.Index
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.GroupTheory.Commensurable
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Commensurability of rational lattice stabilizers

Full finitely generated integral modules in a rational vector space define
commensurable stabilizers. No topology or algebraic group hypothesis is needed.
-/

namespace HGM.Core.Lattice

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The rational linear automorphisms preserving an integral lattice. -/
def latticeStabilizer (Λ : Submodule ℤ V) : Subgroup (V ≃ₗ[ℚ] V) :=
  MulAction.stabilizer (V ≃ₗ[ℚ] V) Λ

@[simp] theorem mem_latticeStabilizer (Λ : Submodule ℤ V) (g : V ≃ₗ[ℚ] V) :
    g ∈ latticeStabilizer Λ ↔ ∀ x, g x ∈ Λ ↔ x ∈ Λ := by
  change g • Λ = Λ ↔ _
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact g.injective hxy ▸ hy
    · intro hx
      rw [← h]
      exact Submodule.smul_mem_pointwise_smul x g Λ hx
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact (h y).mpr hy
    · intro hx
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨g.symm x, (h _).mp (by simpa using hx), by simp⟩

/-- A single nonzero integer clears the denominators of an entire finitely
 generated lattice into any full rational lattice. -/
theorem exists_common_denominator (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg : Λ₁.FG) (hspan : Submodule.span ℚ (Λ₂ : Set V) = ⊤) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ x ∈ Λ₁, (n : ℚ) • x ∈ Λ₂ := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hfinite : ∀ t : Finset V, ∃ n : ℤ, n ≠ 0 ∧
      ∀ x ∈ t, (n : ℚ) • x ∈ Λ₂ := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert x t hxt ih =>
      obtain ⟨n, hn, hnt⟩ := ih
      obtain ⟨m, hm, hmx⟩ := HGM.exists_int_smul_mem_of_mem_span Λ₂ x (by rw [hspan]; trivial)
      refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simpa only [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul] using
          Λ₂.smul_mem n hmx
      · have hh := Λ₂.smul_mem m (hnt y hy)
        simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_mul, mul_comm] using hh
  obtain ⟨n, hn, hns⟩ := hfinite s
  refine ⟨n, hn, ?_⟩
  intro x hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hns y hy
  | zero => simp
  | add y z hy hz ihy ihz => simpa only [smul_add] using Λ₂.add_mem ihy ihz
  | smul a y hy ih =>
      have hh := Λ₂.smul_mem a ih
      simpa only [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm] using hh

/-- A full sublattice has finite quotient in every finitely generated containing
 lattice. -/
theorem finite_quotient (K L : Submodule ℤ V) (hfg : L.FG)
    (hspan : Submodule.span ℚ (K : Set V) = ⊤) :
    Finite (L ⧸ K.comap L.subtype) := by
  letI : Module.Finite ℤ L := Module.Finite.iff_fg.mpr hfg
  apply Module.finite_of_fg_torsion
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨n, hn, hnx⟩ := HGM.exists_int_smul_mem_of_mem_span K (x : V)
      (by rw [hspan]; trivial)
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change n • ((K.comap L.subtype).mkQ x) = 0
    rw [← map_smul]
    change n • x ∈ LinearMap.ker (K.comap L.subtype).mkQ
    rw [Submodule.ker_mkQ]
    change n • (x : V) ∈ K
    simpa only [Int.cast_smul_eq_zsmul ℚ] using hnx

/-- There are only finitely many intermediate lattices between a full lattice
 and a finitely generated containing lattice. -/
theorem finite_interval (K L : Submodule ℤ V) (hfg : L.FG)
    (hspan : Submodule.span ℚ (K : Set V) = ⊤) :
    Finite (Set.Icc K L) := by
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

/-- Scalar rescaling does not change the rational span of a full lattice. -/
theorem span_smul_eq_top (Λ : Submodule ℤ V)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤) (q : ℚ) (hq : q ≠ 0) :
    Submodule.span ℚ ((q • Λ : Submodule ℤ V) : Set V) = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  intro x hx
  have hh : q • x ∈ Submodule.span ℚ ((q • Λ : Submodule ℤ V) : Set V) :=
    Submodule.subset_span (Submodule.smul_mem_pointwise_smul x q Λ hx)
  have h := (Submodule.span ℚ ((q • Λ : Submodule ℤ V) : Set V)).smul_mem q⁻¹ hh
  simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using h

/-- Rational linear maps commute with rational rescaling of integral modules. -/
theorem linear_smul_comm (g : V ≃ₗ[ℚ] V) (q : ℚ) (Λ : Submodule ℤ V) :
    g • (q • Λ) = q • (g • Λ) := by
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨g z, ⟨z, hz, rfl⟩, ?_⟩
    exact (g.map_smul q z).symm
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨q • z, ⟨z, hz, rfl⟩, ?_⟩
    exact g.map_smul q z

/-- Every lattice has finite orbit under the stabilizer of another full
 finitely generated rational lattice. -/
theorem finite_lattice_orbit (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set V) = ⊤)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set V) = ⊤) :
    Finite (MulAction.orbit (latticeStabilizer Λ₁) Λ₂) := by
  obtain ⟨n, hn, hnl⟩ := exists_common_denominator Λ₁ Λ₂ hfg₁ hspan₂
  obtain ⟨m, hm, hml⟩ := exists_common_denominator Λ₂ Λ₁ hfg₂ hspan₁
  let K : Submodule ℤ V := (n : ℚ) • Λ₁
  let L : Submodule ℤ V := (m : ℚ)⁻¹ • Λ₁
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hK₂ : K ≤ Λ₂ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact hnl y hy
  have h₂L : Λ₂ ≤ L := by
    intro x hx
    apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    exact ⟨(m : ℚ) • x, hml x hx, by simp [hmq]⟩
  have hLfg : L.FG := hfg₁.map _
  have hKspan : Submodule.span ℚ (K : Set V) = ⊤ := span_smul_eq_top Λ₁ hspan₁ _ hnq
  haveI : Finite (Set.Icc K L) := finite_interval K L hLfg hKspan
  have hbounds : ∀ N ∈ MulAction.orbit (latticeStabilizer Λ₁) Λ₂, K ≤ N ∧ N ≤ L := by
    intro N hN
    obtain ⟨g, rfl⟩ := hN
    have hg : (g : V ≃ₗ[ℚ] V) • Λ₁ = Λ₁ := g.property
    have hK : (g : V ≃ₗ[ℚ] V) • K = K := by
      dsimp only [K]
      rw [linear_smul_comm, hg]
    have hL : (g : V ≃ₗ[ℚ] V) • L = L := by
      dsimp only [L]
      rw [linear_smul_comm, hg]
    constructor
    · have h : (g : V ≃ₗ[ℚ] V) • K ≤ (g : V ≃ₗ[ℚ] V) • Λ₂ :=
        Submodule.map_mono hK₂
      simpa only [hK] using h
    · have h : (g : V ≃ₗ[ℚ] V) • Λ₂ ≤ (g : V ≃ₗ[ℚ] V) • L :=
        Submodule.map_mono h₂L
      simpa only [hL] using h
  exact Finite.of_injective
    (fun N : MulAction.orbit (latticeStabilizer Λ₁) Λ₂ =>
      (⟨N.val, hbounds N.val N.property⟩ : Set.Icc K L))
    (fun N M h => Subtype.ext
      (congrArg (fun P : Set.Icc K L => (P : Submodule ℤ V)) h))

/-- Full finitely generated rational lattices have commensurable rational
 linear stabilizers. This also applies without a finite-dimensional assumption. -/
theorem latticeStabilizer_commensurable (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set V) = ⊤)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set V) = ⊤) :
    (latticeStabilizer Λ₁).Commensurable (latticeStabilizer Λ₂) := by
  have hindex (A B : Submodule ℤ V) (hA : A.FG)
      (hsA : Submodule.span ℚ (A : Set V) = ⊤) (hB : B.FG)
      (hsB : Submodule.span ℚ (B : Set V) = ⊤) :
      (latticeStabilizer B).relIndex (latticeStabilizer A) ≠ 0 := by
    haveI := finite_lattice_orbit A B hA hsA hB hsB
    haveI : Finite ((latticeStabilizer A) ⧸ MulAction.stabilizer (latticeStabilizer A) B) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (latticeStabilizer A) B)
    have hh : (latticeStabilizer B).subgroupOf (latticeStabilizer A) =
        MulAction.stabilizer (latticeStabilizer A) B := by
      ext g
      rfl
    rw [Subgroup.relIndex, hh]
    exact Subgroup.finiteIndex_of_finite_quotient.index_ne_zero
  exact ⟨hindex Λ₂ Λ₁ hfg₂ hspan₂ hfg₁ hspan₁,
    hindex Λ₁ Λ₂ hfg₁ hspan₁ hfg₂ hspan₂⟩


/-- The same commensurability holds inside any fixed rational linear group,
 in particular the rational points of an algebraic matrix group. -/
theorem restricted_stabilizers_commensurable (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set V) = ⊤)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set V) = ⊤)
    (S : Subgroup (V ≃ₗ[ℚ] V)) :
    (latticeStabilizer Λ₁ ⊓ S).Commensurable (latticeStabilizer Λ₂ ⊓ S) :=
  HGM.Core.LatticeIndex.commensurable_inf_right
    (latticeStabilizer_commensurable Λ₁ Λ₂ hfg₁ hspan₁ hfg₂ hspan₂) S

/-- Infinite index is independent of the choice of full finitely generated
 integral lattice in a fixed rational linear group. -/
theorem lattice_index_eq_zero_iff (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set V) = ⊤)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set V) = ⊤)
    (S Γ : Subgroup (V ≃ₗ[ℚ] V)) :
    Γ.relIndex (latticeStabilizer Λ₁ ⊓ S) = 0 ↔
      Γ.relIndex (latticeStabilizer Λ₂ ⊓ S) = 0 :=
  HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
    (restricted_stabilizers_commensurable Λ₁ Λ₂ hfg₁ hspan₁ hfg₂ hspan₂ S)

/-- Existing arithmetic groups are precisely the lattice stabilizers inside
 the rational group preserving the form. -/
theorem integralFormGroup_eq_inf (Q : LinearMap.BilinForm ℚ V) (Λ : Submodule ℤ V) :
    HGM.integralFormGroup Q Λ = latticeStabilizer Λ ⊓ HGM.integralFormGroup Q ⊤ := by
  ext g
  simp only [HGM.integralFormGroup, Subgroup.mem_mk,
    Subgroup.mem_inf, mem_latticeStabilizer, Submodule.mem_top, iff_self, implies_true,
    and_true]
  exact and_comm

/-- Orthogonal and symplectic integral groups for two full rational lattices
 are commensurable, without any hypothesis on the form. -/
theorem integralFormGroup_commensurable (Q : LinearMap.BilinForm ℚ V)
    (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set V) = ⊤)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set V) = ⊤) :
    (HGM.integralFormGroup Q Λ₁).Commensurable (HGM.integralFormGroup Q Λ₂) := by
  rw [integralFormGroup_eq_inf Q Λ₁, integralFormGroup_eq_inf Q Λ₂]
  exact restricted_stabilizers_commensurable Λ₁ Λ₂ hfg₁ hspan₁ hfg₂ hspan₂ _

/-- The exact arithmetic index-transfer interface. When the group Γ preserves
 both lattices these are the indices of the same Γ in the two integral groups. -/
theorem integralFormGroup_index_eq_zero_iff (Q : LinearMap.BilinForm ℚ V)
    (Λ₁ Λ₂ : Submodule ℤ V)
    (hfg₁ : Λ₁.FG) (hspan₁ : Submodule.span ℚ (Λ₁ : Set V) = ⊤)
    (hfg₂ : Λ₂.FG) (hspan₂ : Submodule.span ℚ (Λ₂ : Set V) = ⊤)
    (Γ : Subgroup (V ≃ₗ[ℚ] V)) :
    Γ.relIndex (HGM.integralFormGroup Q Λ₁) = 0 ↔
      Γ.relIndex (HGM.integralFormGroup Q Λ₂) = 0 :=
  HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
    (integralFormGroup_commensurable Q Λ₁ Λ₂ hfg₁ hspan₁ hfg₂ hspan₂)

end HGM.Core.Lattice
