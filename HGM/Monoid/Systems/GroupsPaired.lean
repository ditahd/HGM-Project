import HGM.Monoid.Systems.SequencesCyclicity
import HGM.Core.FreeGroups.PingPongLinear

/-!
# Paired ping-pong for reduced reversible linear systems

The group conclusions of `prop:pingpong` and the finite-order obstruction
`lem:finite-order` hold for the abstract systems of Part I.
Reducedness supplies cyclicity; the spectral exclusions in `Standing` are
not needed for these conclusions.
-/

noncomputable section

namespace HGM.Reversible

open PingPong

section Paired

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : System V}

/-- The symplectic paired table gives a projective free pair, with both
cyclic factors infinite. -/
theorem Reduced.evenPaired_projective_pingpong (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      ¬ IsOfFinOrder (projectiveAction S.U) ∧
      ¬ IsOfFinOrder (projectiveAction S.B) :=
  PingPong.evenPaired_isFreePair S C hred.cyclic_A

/-- Both linear cyclic factors of a symplectic paired table have infinite
order, because their projective images already have infinite order. -/
theorem Reduced.evenPaired_linear_orders (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    ¬ IsOfFinOrder S.U ∧ ¬ IsOfFinOrder S.B := by
  have h := hred.evenPaired_projective_pingpong C
  exact ⟨fun hu => h.2.1 (projectiveAction.isOfFinOrder hu),
    fun hb => h.2.2 (projectiveAction.isOfFinOrder hb)⟩

/-- The linear group of a symplectic paired table is the same marked free
product, and projection to the projective group is faithful. -/
theorem Reduced.evenPaired_linear_projective_faithful (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    IsFreePair S.U S.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).subtype) := by
  have h := hred.evenPaired_projective_pingpong C
  have hcomp := injective_comp_cyclicLift_of_orders_eq projectiveAction S.U S.B
    h.1 (order_eq_of_image_infinite projectiveAction S.U h.2.1)
    (order_eq_of_image_infinite projectiveAction S.B h.2.2)
  refine ⟨injective_of_projective_injective _ _ hcomp, ?_⟩
  rw [generated_A_B_eq_generated_U_B S]
  exact injective_on_generated_of_comp_cyclicLift_injective _ _ _ hcomp

/-- In symplectic type the original generators `A=UB,B` form a free basis,
and each has infinite order. -/
theorem Reduced.evenPaired_A_B_free (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    IsFreePair S.A S.B ∧ ¬ IsOfFinOrder S.A ∧ ¬ IsOfFinOrder S.B := by
  have hp := hred.evenPaired_projective_pingpong C
  have hlin := (hred.evenPaired_linear_projective_faithful C).1
  have hu : ¬ IsOfFinOrder S.U := fun h => hp.2.1 (projectiveAction.isOfFinOrder h)
  have hb : ¬ IsOfFinOrder S.B := fun h => hp.2.2 (projectiveAction.isOfFinOrder h)
  have hune : S.U ≠ 1 := by intro h; apply hu; rw [h]; exact IsOfFinOrder.one
  have hbne : S.B ≠ 1 := by intro h; apply hb; rw [h]; exact IsOfFinOrder.one
  rw [A_eq_U_mul_B S]
  refine ⟨freePair_mul_right S.U S.B hlin hu hb, ?_, hb⟩
  intro hfin
  exact not_isFreePair_of_finite_order_mul S.U S.B hune hbne hfin hlin

/-- The displayed symplectic linear group isomorphism `ℤ * ℤ`. -/
def Reduced.evenPaired_linear_Z_Z (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) := by
  have h := hred.evenPaired_projective_pingpong C
  have hu := order_eq_of_image_infinite projectiveAction S.U h.2.1
  have hb := order_eq_of_image_infinite projectiveAction S.B h.2.2
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers S.U := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers S.U
    exact (hu.trans (orderOf_eq_zero h.2.1)) ▸ cyclicFactorZModEquiv S.U
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers S.B := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers S.B
    exact (hb.trans (orderOf_eq_zero h.2.2)) ▸ cyclicFactorZModEquiv S.B
  exact ((factorsFreeProductEquiv eU eB).trans
    (freeProductEquiv _ _ (hred.evenPaired_linear_projective_faithful C).1)).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B S).symm)

/-- The displayed symplectic projective group isomorphism `ℤ * ℤ`. -/
def Reduced.evenPaired_projective_Z_Z (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
        Subgroup.zpowers (projectiveAction S.B)) := by
  have h := hred.evenPaired_projective_pingpong C
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction S.U) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction S.U)
    exact (orderOf_eq_zero h.2.1) ▸ cyclicFactorZModEquiv (projectiveAction S.U)
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction S.B) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction S.B)
    exact (orderOf_eq_zero h.2.2) ▸ cyclicFactorZModEquiv (projectiveAction S.B)
  exact (factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)

/-- The separated orthogonal paired table gives the projective free product
of a factor of order two and an infinite cyclic factor. -/
theorem oddPaired_projective_pingpong (S : System V) (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      orderOf (projectiveAction S.U) = 2 ∧
      ¬ IsOfFinOrder (projectiveAction S.B) := by
  have h := PingPong.oddPaired_linear_and_projective_faithful S hν C hsep
  exact ⟨(PingPong.oddPaired_isFreePair S hν C hsep).1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- The orthogonal linear free product and faithful projective action,
including the exact orders of the two cyclic factors. -/
theorem oddPaired_linear_projective_faithful (S : System V) (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    IsFreePair S.U S.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).subtype) ∧
      orderOf S.U = 2 ∧ ¬ IsOfFinOrder S.B := by
  have h := PingPong.oddPaired_linear_and_projective_faithful S hν C hsep
  exact ⟨h.1, PingPong.oddPaired_A_B_projective_faithful S hν C hsep,
    h.2.2.1, h.2.2.2.2.1⟩

/-- The displayed orthogonal linear group isomorphism `ℤ/2ℤ * ℤ`. -/
def oddPaired_linear_Z2_Z (S : System V) (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) :=
  PingPong.oddPaired_Z2_Z_linearEquiv S hν C hsep

/-- The displayed orthogonal projective group isomorphism `ℤ/2ℤ * ℤ`. -/
def oddPaired_projective_Z2_Z (S : System V) (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
        Subgroup.zpowers (projectiveAction S.B)) :=
  PingPong.oddPaired_Z2_Z_projectiveEquiv S hν C hsep

end Paired

section FiniteOrder

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] {S : System V}

/-- Cyclicity makes the projective image of `A` nontrivial in dimension
greater than one. -/
theorem Reduced.projective_A_ne_one (hred : Reduced S)
    (hd : 1 < Module.finrank ℝ V) : projectiveAction S.A ≠ 1 :=
  projective_nontrivial_of_cyclic S.A S.e S.e_ne_zero hred.cyclic_A hd

/-- The signed shift is projectively nontrivial in dimension greater than
one. Its projective image equals that of the cyclic shift `X`. -/
theorem Reduced.projective_B_ne_one (hred : Reduced S)
    (hd : 1 < Module.finrank ℝ V) : projectiveAction S.B ≠ 1 := by
  have hB : projectiveAction S.B = projectiveAction S.X := projectiveAction_neg S.X
  rw [hB]
  exact projective_nontrivial_of_cyclic S.X S.e S.e_ne_zero hred.cyclic_X hd

/-- `lem:finite-order` (a): a finite-order `A` prevents the marked
projective free product on `U,B`. -/
theorem Reduced.finite_order_A_not_free_pair (hred : Reduced S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    (hA : IsOfFinOrder S.A) :
    ¬ IsFreePair (projectiveAction S.U) (projectiveAction S.B) :=
  rankOne_finite_order_A_obstruction S projectiveAction
    (odd_U_projective_nontrivial S hν hd) (hred.projective_B_ne_one hd) hA

/-- `lem:finite-order` (b): a finite-order shift prevents the marked
projective free product on `U,A`. -/
theorem Reduced.finite_order_X_not_free_pair (hred : Reduced S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    (hX : IsOfFinOrder S.X) :
    ¬ IsFreePair (projectiveAction S.U) (projectiveAction S.A) :=
  rankOne_finite_order_X_obstruction S projectiveAction hν
    (odd_U_projective_nontrivial S hν hd) (hred.projective_A_ne_one hd) hX

end FiniteOrder

section ObstructionToTables

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : System V}

/-- In particular, a finite-order `A` excludes every disjoint orthogonal
paired ping-pong table. -/
theorem Reduced.finite_order_A_no_separated_odd_paired (hred : Reduced S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V) (hA : IsOfFinOrder S.A)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) : ¬ C.Separated := by
  intro hsep
  exact hred.finite_order_A_not_free_pair hν hd hA
    (oddPaired_projective_pingpong S hν C hsep).1

/-- A finite-order shift also excludes a disjoint orthogonal paired table,
since its projective shift factor would have infinite order. -/
theorem finite_order_X_no_separated_odd_paired (S : System V)
    (hν : S.ν = -1) (hX : IsOfFinOrder S.X)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) : ¬ C.Separated := by
  intro hsep
  exact (oddPaired_projective_pingpong S hν C hsep).2.2
    (projectiveAction.isOfFinOrder ((B_finite_order_iff_X S).mpr hX))

end ObstructionToTables

end HGM.Reversible
