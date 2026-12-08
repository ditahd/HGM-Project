import HGM.Monoid.Systems.OperationsIso

/-!+# Isomorphism classes of arbitrary reduced reversible linear systems

Observed sequence spaces provide a fixed universe of representatives. Every
finite-dimensional reduced system is represented by its actual observation
isomorphism. Multiplication is reduction of the ordered coupled system.
-/

noncomputable section
namespace HGM.Reversible

/-- Representatives live in subspaces of bilateral sequences. There is no
restriction on the spectra of their operators. -/
structure ReducedModel where
  carrier : Submodule ℝ (ℤ → ℝ)
  finite : FiniteDimensional ℝ carrier
  system : System carrier
  reduced : Reduced system

attribute [instance] ReducedModel.finite

namespace ReducedModel

def ofSystem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : System V) : ReducedModel where
  carrier := S.observedReachable
  finite := inferInstance
  system := S.reduced
  reduced := reduction_reduced S

def mul (S T : ReducedModel) : ReducedModel where
  carrier := ProductSpace S.system T.system
  finite := inferInstance
  system := reducedProduct S.system T.system
  reduced := reducedProduct_reduced _ _

def one : ReducedModel := ofSystem unitSystem

instance isoSetoid : Setoid ReducedModel where
  r S T := Nonempty (Iso S.system T.system)
  iseqv :=
    { refl S := ⟨Iso.refl S.system⟩
      symm := fun ⟨f⟩ => ⟨f.symm⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩ }

theorem mul_respects {S S' T T' : ReducedModel} (hS : S ≈ S') (hT : T ≈ T') :
    mul S T ≈ mul S' T' := by
  obtain ⟨f⟩ := hS
  obtain ⟨g⟩ := hT
  exact ⟨f.reducedProduct g⟩

end ReducedModel

/-- The quotient relation is existence of a primitive-data Levelt
isomorphism, rather than equality of a chosen function invariant. -/
abbrev ReducedClass := Quotient ReducedModel.isoSetoid

namespace ReducedClass

def ofModel (S : ReducedModel) : ReducedClass := Quotient.mk' S

def ofSystem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : System V) : ReducedClass :=
  ofModel (ReducedModel.ofSystem S)

instance : Mul ReducedClass :=
  ⟨Quotient.map₂ ReducedModel.mul fun _ _ hS _ _ hT => ReducedModel.mul_respects hS hT⟩

instance : One ReducedClass := ⟨ofModel ReducedModel.one⟩

@[simp] theorem ofModel_mul (S T : ReducedModel) :
    ofModel (ReducedModel.mul S T) = ofModel S * ofModel T := rfl

instance : CommMonoid ReducedClass where
  mul_assoc S T R := by
    induction S using Quotient.inductionOn with | _ S =>
      induction T using Quotient.inductionOn with | _ T =>
        induction R using Quotient.inductionOn with | _ R =>
          exact Quotient.sound ⟨reducedProductAssoc S.system T.system R.system⟩
  one_mul S := by
    induction S using Quotient.inductionOn with | _ S =>
      apply Quotient.sound
      exact ⟨Iso.ofTransfer (reducedProduct_reduced _ _) S.reduced (by
        change (reducedProduct unitSystem.reduced S.system).transfer = S.system.transfer
        rw [reducedProduct_transfer, reduced_transfer, unitSystem_transfer, one_mul])⟩
  mul_one S := by
    induction S using Quotient.inductionOn with | _ S =>
      apply Quotient.sound
      exact ⟨Iso.ofTransfer (reducedProduct_reduced _ _) S.reduced (by
        change (reducedProduct S.system unitSystem.reduced).transfer = S.system.transfer
        rw [reducedProduct_transfer, reduced_transfer, unitSystem_transfer, mul_one])⟩
  mul_comm S T := by
    induction S using Quotient.inductionOn with | _ S =>
      induction T using Quotient.inductionOn with | _ T =>
        exact Quotient.sound ⟨reducedProductComm S.system T.system⟩

theorem ofSystem_self (S : ReducedModel) : ofSystem S.system = ofModel S := by
  exact Quotient.sound ⟨(observationReductionIso S.system S.reduced).symm⟩

theorem ofSystem_mul {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : System V) (T : System W) :
    ofSystem (reducedProduct S T) = ofSystem S * ofSystem T := by
  apply Quotient.sound
  exact ⟨Iso.ofTransfer (reduction_reduced _) (reducedProduct_reduced _ _) (by
    change (reducedProduct S T).reduced.transfer =
      (reducedProduct S.reduced T.reduced).transfer
    simp only [reduced_transfer, reducedProduct_transfer])⟩

@[simp] theorem ofSystem_unit : ofSystem unitSystem = (1 : ReducedClass) := rfl

theorem ofSystem_eq_iff_iso {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : System V) (T : System W) (hS : Reduced S) (hT : Reduced T) :
    ofSystem S = ofSystem T ↔ Nonempty (Iso S T) := by
  constructor
  · intro h
    obtain ⟨f⟩ := Quotient.exact h
    exact ⟨((observationReductionIso S hS).trans f).trans
      (observationReductionIso T hT).symm⟩
  · rintro ⟨f⟩
    exact Quotient.sound ⟨f.toHom.reductionIso⟩

end ReducedClass
end HGM.Reversible
