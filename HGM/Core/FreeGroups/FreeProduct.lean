import HGM.Core.FreeGroups.PingPong
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Torsion

/-!
# Abelian subgroups of free groups

This module proves the torsion-free-factor part of the manuscript's no-`ℤ²`
input. Finite cyclic free factors require a further reduced-word or Kurosh
argument and are not covered merely by the free-group theorem.
-/

noncomputable section

namespace HGM.Core.FreeProduct

/-- A free group which is commutative has at most one free generator. -/
theorem free_generators_subsingleton (G : Type*) [Group G] [IsFreeGroup G]
    (hcomm : ∀ x y : G, x * y = y * x) :
    Subsingleton (IsFreeGroup.Generators G) := by
  classical
  refine ⟨fun a b => ?_⟩
  by_contra hab
  let F : G →* FreeGroup Bool := IsFreeGroup.lift
    (fun x => if x = a then FreeGroup.of false else FreeGroup.of true)
  have h := congrArg F (hcomm (IsFreeGroup.of a) (IsFreeGroup.of b))
  have hbad : (FreeGroup.of false : FreeGroup Bool) * FreeGroup.of true ≠
      FreeGroup.of true * FreeGroup.of false := by decide
  apply hbad
  simpa [F, IsFreeGroup.lift_of, hab, Ne.symm hab] using h

/-- A commutative free group is cyclic. -/
theorem isCyclic_of_free_commutative (G : Type*) [Group G] [IsFreeGroup G]
    (hcomm : ∀ x y : G, x * y = y * x) : IsCyclic G := by
  classical
  letI := free_generators_subsingleton G hcomm
  let e := IsFreeGroup.toFreeGroup G
  suffices h : IsCyclic (FreeGroup (IsFreeGroup.Generators G)) from e.isCyclic.mpr h
  let A := IsFreeGroup.Generators G
  by_cases hA : Nonempty A
  · obtain ⟨a⟩ := hA
    refine (isCyclic_iff_exists_zpowers_eq_top).mpr ⟨FreeGroup.of a, ?_⟩
    rw [Subgroup.eq_top_iff']
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of b => simp [Subsingleton.elim b a, Subgroup.mem_zpowers]
    | inv_of b hb => exact Subgroup.inv_mem _ hb
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
  · letI : IsEmpty A := ⟨fun a => hA ⟨a⟩⟩
    refine (isCyclic_iff_exists_zpowers_eq_top).mpr ⟨1, ?_⟩
    rw [Subgroup.eq_top_iff']
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of a => exact isEmptyElim a
    | inv_of a _ => exact isEmptyElim a
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy

/-- `ℤ × ℤ` is not a cyclic group. -/
theorem zTwo_not_isCyclic : ¬ IsCyclic (Multiplicative (ℤ × ℤ)) := by
  rw [isCyclic_multiplicative_iff]
  exact not_isAddCyclic_prod_of_infinite_nontrivial ℤ ℤ

/-- There is no injective homomorphism from `ℤ²` into any cyclic group. -/
theorem not_injective_zTwo_to_cyclic {G : Type*} [Group G] [IsCyclic G]
    (f : Multiplicative (ℤ × ℤ) →* G) : ¬ Function.Injective f := by
  intro hf
  exact zTwo_not_isCyclic (isCyclic_of_injective f hf)

/-- Nielsen--Schreier gives the no-`ℤ²` obstruction for every free group. -/
theorem not_injective_zTwo_to_free {G : Type*} [Group G] [IsFreeGroup G]
    (f : Multiplicative (ℤ × ℤ) →* G) : ¬ Function.Injective f := by
  intro hf
  letI : IsFreeGroup (Multiplicative (ℤ × ℤ)) :=
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm
  exact zTwo_not_isCyclic (isCyclic_of_free_commutative _ mul_comm)

/-- The one-generator free group identifies multiplicatively with `ℤ`. -/
def freeGroupUnitMulEquivInt : FreeGroup Unit ≃* Multiplicative ℤ where
  toEquiv := FreeGroup.freeGroupUnitEquivInt
  map_mul' x y := by
    change FreeGroup.sum (FreeGroup.map (fun _ : Unit => (1 : ℤ)) (x * y)) =
      FreeGroup.sum (FreeGroup.map (fun _ : Unit => (1 : ℤ)) x) +
      FreeGroup.sum (FreeGroup.map (fun _ : Unit => (1 : ℤ)) y)
    simp

/-- The infinite cyclic group is free. This explicit instance avoids the
type-tag diamond mentioned in mathlib's coproduct documentation. -/
theorem int_isFreeGroup : IsFreeGroup (Multiplicative ℤ) :=
  IsFreeGroup.ofMulEquiv freeGroupUnitMulEquivInt

/-- In particular, `ℤ * ℤ` has no subgroup isomorphic to `ℤ²`. -/
theorem not_injective_zTwo_to_int_freeProduct
    (f : Multiplicative (ℤ × ℤ) →*
      Monoid.CoprodI (PingPong.Factors (Multiplicative ℤ) (Multiplicative ℤ))) :
    ¬ Function.Injective f := by
  letI := int_isFreeGroup
  letI (i : Bool) : IsFreeGroup
      (PingPong.Factors (Multiplicative ℤ) (Multiplicative ℤ) i) := by
    cases i <;> exact int_isFreeGroup
  exact not_injective_zTwo_to_free f

/-- The no-`ℤ²` property is invariant under a group isomorphism. -/
theorem no_zTwo_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hH : ∀ f : Multiplicative (ℤ × ℤ) →* H, ¬ Function.Injective f)
    (f : Multiplicative (ℤ × ℤ) →* G) : ¬ Function.Injective f := by
  intro hf
  exact hH (e.toMonoidHom.comp f) (e.injective.comp hf)

end HGM.Core.FreeProduct
