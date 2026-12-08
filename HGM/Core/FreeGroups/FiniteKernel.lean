import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Int.Basic

/-!
# Torsion-free embeddings and finite projective kernels

This module supplies the transfer needed for the central scalar kernel in
`prop:base-group`.  It does not assume that the scalar extension is a free
product.  Every torsion-free subgroup embeds in a quotient with finite kernel.
-/

namespace HGM.Core.FiniteKernel

variable {A G P : Type*} [Group A] [Group G] [Group P]

/-- A homomorphism with torsion kernel is injective on any embedded
torsion-free group.  Centrality is unnecessary. -/
theorem injective_comp_of_torsion_kernel [IsMulTorsionFree A]
    (π : G →* P) (hker : ∀ g, π g = 1 → IsOfFinOrder g)
    (f : A →* G) (hf : Function.Injective f) :
    Function.Injective (π.comp f) := by
  apply (injective_iff_map_eq_one (π.comp f)).mpr
  intro a ha
  have ht : IsOfFinOrder a := hf.isOfFinOrder_iff.mp (hker (f a) ha)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  exact (pow_eq_one_iff_left (Nat.ne_of_gt hn)).mp hpow

/-- In particular, a finite kernel cannot kill a nontrivial element of a
torsion-free embedded subgroup. -/
theorem injective_comp_of_finite_kernel [IsMulTorsionFree A]
    (π : G →* P) [Finite π.ker] (f : A →* G) (hf : Function.Injective f) :
    Function.Injective (π.comp f) := by
  apply injective_comp_of_torsion_kernel π ?_ f hf
  intro g hg
  let x : π.ker := ⟨g, hg⟩
  exact π.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite x)

/-- Absence of an embedded torsion-free group lifts across every finite-kernel
homomorphism, including the scalar kernel of a projective representation. -/
theorem no_embedding_of_finite_kernel [IsMulTorsionFree A]
    (π : G →* P) [Finite π.ker]
    (hP : ∀ f : A →* P, ¬ Function.Injective f) :
    ∀ f : A →* G, ¬ Function.Injective f := by
  intro f hf
  exact hP (π.comp f) (injective_comp_of_finite_kernel π f hf)

/-- The useful explicit form when a projective kernel consists of scalars
whose squares are the identity. -/
theorem no_embedding_of_square_kernel [IsMulTorsionFree A]
    (π : G →* P) (hker : ∀ g, π g = 1 → g ^ 2 = 1)
    (hP : ∀ f : A →* P, ¬ Function.Injective f) :
    ∀ f : A →* G, ¬ Function.Injective f := by
  intro f hf
  apply hP (π.comp f)
  apply injective_comp_of_torsion_kernel π ?_ f hf
  intro g hg
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hker g hg⟩

/-- Absence of embeddings transports across an actual group equivalence. -/
theorem no_embedding_of_equiv (e : G ≃* P)
    (hP : ∀ f : A →* P, ¬ Function.Injective f) :
    ∀ f : A →* G, ¬ Function.Injective f := by
  intro f hf
  exact hP (e.toMonoidHom.comp f) (e.injective.comp hf)

/-- Subgroups inherit the absence of an embedded group. -/
theorem no_embedding_subgroup (H : Subgroup G)
    (hG : ∀ f : A →* G, ¬ Function.Injective f) :
    ∀ f : A →* H, ¬ Function.Injective f := by
  intro f hf
  exact hG (H.subtype.comp f) (Subtype.val_injective.comp hf)

/-- Exact arithmetic-facing interface for the manuscript's central extensions. -/
theorem no_zTwo_of_finite_kernel (π : G →* P) [Finite π.ker]
    (hP : ∀ f : Multiplicative (ℤ × ℤ) →* P, ¬ Function.Injective f) :
    ∀ f : Multiplicative (ℤ × ℤ) →* G, ¬ Function.Injective f :=
  no_embedding_of_finite_kernel π hP

end HGM.Core.FiniteKernel
