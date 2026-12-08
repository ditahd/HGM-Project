import HGM.Core.Lattices.Commensurable
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Integral matrix groups are discrete in their actual real matrix topology -/

noncomputable section

namespace HGM.Core.Lattices

open Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

def integerMatrices : Set (Matrix n n ℝ) :=
  Set.range (fun A : Matrix n n ℤ => fun i j => (A i j : ℝ))

omit [Fintype n] [DecidableEq n] in
theorem mem_integerMatrices (A : Matrix n n ℝ) :
    A ∈ integerMatrices ↔ ∀ i j, ∃ z : ℤ, (z : ℝ) = A i j := by
  classical
  constructor
  · rintro ⟨B,rfl⟩ i j
    exact ⟨B i j,rfl⟩
  · intro h
    refine ⟨(fun i j => Classical.choose (h i j)), ?_⟩
    ext i j
    exact Classical.choose_spec (h i j)

omit [DecidableEq n] in
theorem integerMatrices_discrete : DiscreteTopology (integerMatrices (n := n)) := by
  let f : Matrix n n ℤ → Matrix n n ℝ := fun A i j => (A i j : ℝ)
  have hf : IsEmbedding f :=
    IsEmbedding.piMap (fun _ : n =>
      IsEmbedding.piMap (fun _ : n => Int.isClosedEmbedding_coe_real.isEmbedding))
  exact hf.toHomeomorph.symm.isEmbedding.discreteTopology

/-- The topology here is the actual subgroup topology inherited from
units of real matrices, including their forward and inverse entries. -/
theorem matrixGroup_discrete_of_integral (Γ : Subgroup (Matrix.GeneralLinearGroup n ℝ))
    (hΓ : ∀ g ∈ Γ, ∀ i j, ∃ z : ℤ, (z : ℝ) = g.val i j) : DiscreteTopology Γ := by
  letI := integerMatrices_discrete (n := n)
  let f : Γ → integerMatrices (n := n) := fun g =>
    ⟨g.val.val, (mem_integerMatrices _).mpr (hΓ g.val g.property)⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  · intro g h hgh
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val hgh

/-- The actual image of `GL_n(ℤ)` in `GL_n(ℝ)`. -/
def integerGL : Subgroup (Matrix.GeneralLinearGroup n ℝ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range

theorem integerGL_discrete : DiscreteTopology (integerGL (n := n)) := by
  apply matrixGroup_discrete_of_integral
  rintro g ⟨a,rfl⟩ i j
  exact ⟨a.val i j,rfl⟩

theorem subgroup_discrete_of_le_integerGL (Γ : Subgroup (Matrix.GeneralLinearGroup n ℝ))
    (hΓ : Γ ≤ integerGL) : DiscreteTopology Γ := by
  apply matrixGroup_discrete_of_integral
  intro g hg i j
  obtain ⟨a,ha⟩ := hΓ hg
  refine ⟨a.val i j, ?_⟩
  have h := congrArg (fun A : Matrix.GeneralLinearGroup n ℝ => A.val i j) ha
  exact h

theorem generated_integral_pair_discrete (A B : Matrix.GeneralLinearGroup n ℝ)
    (hA : A ∈ integerGL) (hB : B ∈ integerGL) :
    DiscreteTopology (Subgroup.closure {A,B}) := by
  apply subgroup_discrete_of_le_integerGL
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact hA
  · rw [Set.mem_singleton_iff.mp hg]; exact hB

theorem integer_pair_image_discrete (A B : Matrix.GeneralLinearGroup n ℤ) :
    DiscreteTopology (Subgroup.closure
      {Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A,
       Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) B}) :=
  generated_integral_pair_discrete _ _ ⟨A,rfl⟩ ⟨B,rfl⟩

end HGM.Core.Lattices
