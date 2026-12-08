import HGM.Core.Zariski.Transport
import Mathlib.GroupTheory.Index

/-! # Finite-index subgroups and their actual polynomial closures -/

noncomputable section

namespace HGM.Core.Lattices

variable {K α σ ι : Type*} [Field K]

@[simp] theorem polynomialClosure_empty (coord : α → σ → K) :
    HGM.Zariski.closure coord ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := hx 1 (by simp)
  simp at h

theorem polynomialClosure_finite_iUnion (coord : α → σ → K) (s : Finset ι)
    (A : ι → Set α) :
    HGM.Zariski.closure coord (⋃ i ∈ s, A i) =
      ⋃ i ∈ s, HGM.Zariski.closure coord (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have heq : (⋃ j ∈ insert i s, A j) = A i ∪ (⋃ j ∈ s, A j) := by ext x; simp
    rw [heq, HGM.Zariski.closure_union, ih]
    ext x
    simp

variable {V n : Type*} [AddCommGroup V] [Module K V] [Fintype n] [DecidableEq n]

theorem linearClosure_mono (b : Module.Basis n K V)
    {Γ Δ : Subgroup (V ≃ₗ[K] V)} (h : Γ ≤ Δ) :
    HGM.Zariski.linearClosure b Γ ≤ HGM.Zariski.linearClosure b Δ := by
  intro g hg
  apply (HGM.Zariski.mem_linearClosure_iff b Δ g).mpr
  exact HGM.Zariski.closure_mono (HGM.Zariski.linearCoord b) h
    ((HGM.Zariski.mem_linearClosure_iff b Γ g).mp hg)

/-- A finite number of cosets remains a finite number of cosets after
actual polynomial closure. No connectedness or density hypothesis is used. -/
theorem linearClosure_relIndex_ne_zero (b : Module.Basis n K V)
    (Δ Γ : Subgroup (V ≃ₗ[K] V)) (hindex : Δ.relIndex Γ ≠ 0) :
    (HGM.Zariski.linearClosure b Δ).relIndex (HGM.Zariski.linearClosure b Γ) ≠ 0 := by
  classical
  let Q := Γ ⧸ Δ.subgroupOf Γ
  letI : (Δ.subgroupOf Γ).FiniteIndex := (Subgroup.finiteIndex_iff).mpr hindex
  letI : Fintype Q := Fintype.ofFinite Q
  let r : Q → (V ≃ₗ[K] V) := fun q => (Quotient.out q : Γ)
  have hcover : (Γ : Set (V ≃ₗ[K] V)) ⊆
      ⋃ q ∈ (Finset.univ : Finset Q), (fun h => r q * h) '' (Δ : Set _) := by
    intro g hg
    let a : Γ := ⟨g,hg⟩
    let q : Q := QuotientGroup.mk a
    have heq : (QuotientGroup.mk (Quotient.out q) : Q) = QuotientGroup.mk a :=
      Quotient.out_eq' q
    have hmΓ : (Quotient.out q)⁻¹ * a ∈ Δ.subgroupOf Γ := QuotientGroup.eq.mp heq
    have hm : (r q)⁻¹ * g ∈ Δ := hmΓ
    apply Set.mem_iUnion.mpr
    refine ⟨q, Set.mem_iUnion.mpr ⟨Finset.mem_univ q, ?_⟩⟩
    exact ⟨(r q)⁻¹ * g, hm, by simp⟩
  have hclcover := HGM.Zariski.closure_mono (HGM.Zariski.linearCoord b) hcover
  rw [polynomialClosure_finite_iUnion] at hclcover
  let C := HGM.Zariski.linearClosure b Γ
  let D := HGM.Zariski.linearClosure b Δ
  let f : Q → C ⧸ D.subgroupOf C := fun q =>
    QuotientGroup.mk ⟨r q, HGM.Zariski.le_linearClosure b Γ (Quotient.out q).property⟩
  haveI : Finite (C ⧸ D.subgroupOf C) := by
    apply Finite.of_surjective f
    intro q'
    refine Quotient.inductionOn q' ?_
    intro g
    have hg := hclcover ((HGM.Zariski.mem_linearClosure_iff b Γ g).mp g.property)
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hg
    obtain ⟨_, hq⟩ := Set.mem_iUnion.mp hq
    rw [HGM.Zariski.closure_image_left_mul] at hq
    obtain ⟨h, hh, hgh⟩ := hq
    refine ⟨q, QuotientGroup.eq.mpr ?_⟩
    change (r q)⁻¹ * (g : V ≃ₗ[K] V) ∈ D
    rw [← hgh]
    simpa only [inv_mul_cancel_left] using
      (HGM.Zariski.mem_linearClosure_iff b Δ h).mpr hh
  exact Subgroup.finiteIndex_of_finite_quotient.index_ne_zero

theorem linearClosures_commensurable (b : Module.Basis n K V)
    {Γ Δ : Subgroup (V ≃ₗ[K] V)} (h : Γ.Commensurable Δ) :
    (HGM.Zariski.linearClosure b Γ).Commensurable (HGM.Zariski.linearClosure b Δ) :=
  ⟨linearClosure_relIndex_ne_zero b Γ Δ h.1,
    linearClosure_relIndex_ne_zero b Δ Γ h.2⟩

/-- For a literal finite-index inclusion the closure inclusion is also
literal, and its quotient is finite. -/
theorem finiteIndex_linearClosure_subgroupOf (b : Module.Basis n K V)
    (Δ Γ : Subgroup (V ≃ₗ[K] V)) (hΔΓ : Δ ≤ Γ) (hindex : Δ.relIndex Γ ≠ 0) :
    HGM.Zariski.linearClosure b Δ ≤ HGM.Zariski.linearClosure b Γ ∧
      ((HGM.Zariski.linearClosure b Δ).subgroupOf
        (HGM.Zariski.linearClosure b Γ)).FiniteIndex :=
  ⟨linearClosure_mono b hΔΓ,
    (Subgroup.finiteIndex_iff).mpr (linearClosure_relIndex_ne_zero b Δ Γ hindex)⟩

end HGM.Core.Lattices
