import HGM.Core.LinearAlgebra.CyclicBasis
import HGM.Core.LinearAlgebra.CyclicModule
import HGM.Core.Model.RepeatedRoots
import HGM.Core.Reversible.TransferMinimality
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

/-!
# General cyclic-vector facts from the background section

All operators in this module are arbitrary endomorphisms over an arbitrary
field. Invertibility is required only for assertions involving negative powers.
-/

noncomputable section

namespace HGM.Core.CyclicTheory

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The source's finite Krylov-basis definition agrees with the orbit-span
definition used by the development. -/
theorem cyclic_iff_basis (T : Module.End K V) (v : V) :
    Companion.Cyclic T v ↔
      ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
        ∀ i, b i = (T ^ (i : ℕ)) v := by
  constructor
  · intro h
    exact ⟨Companion.cyclicBasis T v h, Companion.cyclicBasis_apply T v h⟩
  · rintro ⟨b, hb⟩
    rw [Companion.Cyclic, Companion.cyclicSpan_eq_finiteCyclicSpan]
    change Submodule.span K (Set.range fun i : Fin (Module.finrank K V) =>
      (T ^ (i : ℕ)) v) = ⊤
    have hbfun : (fun i : Fin (Module.finrank K V) => (T ^ (i : ℕ)) v) = b :=
      funext fun i => (hb i).symm
    rw [hbfun]
    exact b.span_eq

omit [FiniteDimensional K V] in
theorem end_pow_apply (T : V ≃ₗ[K] V) (n : ℕ) (v : V) :
    (T.toLinearMap ^ n) v = (T ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]
      rfl

/-- Cayley--Hamilton reduces the complete bilateral orbit to its first
`dim V` terms. -/
theorem bilateral_span_eq_first (T : V ≃ₗ[K] V) (v : V) :
    Submodule.span K (Set.range fun n : ℤ => (T ^ n) v) =
      Companion.finiteCyclicSpan T.toLinearMap v := by
  have hforward : Submodule.span K (Set.range fun n : ℤ => (T ^ n) v) =
      Companion.cyclicSpan T.toLinearMap v := by
    let P := Companion.cyclicSpan T.toLinearMap v
    have hT : ∀ x ∈ P, T x ∈ P := Companion.cyclicSpan_invariant _ _
    have hTi : ∀ x ∈ P, T.symm x ∈ P := by
      intro x hx
      let F : P →ₗ[K] P := T.toLinearMap.restrict hT
      have hF : Function.Injective F := by
        intro a b hab
        exact Subtype.ext (T.injective (congrArg Subtype.val hab))
      obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hF ⟨x, hx⟩
      have he : T y = x := congrArg Subtype.val hy
      simpa only [← he, T.symm_apply_apply] using y.property
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      change (T ^ n) v ∈ P
      induction n using Int.induction_on with
      | zero =>
          change v ∈ P
          exact Companion.self_mem_cyclicSpan T.toLinearMap v
      | succ n ih =>
          rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega, zpow_add]
          exact hT _ ih
      | pred n ih =>
          rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add]
          exact hTi _ ih
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      refine Submodule.subset_span ⟨(n : ℤ), ?_⟩
      change (T ^ (n : ℤ)) v = (T.toLinearMap ^ n) v
      rw [zpow_natCast, end_pow_apply]
  rw [hforward, Companion.cyclicSpan_eq_finiteCyclicSpan]

/-- A vector is cyclic for an automorphism exactly when it is cyclic for its
inverse. -/
theorem cyclic_inverse_iff (T : V ≃ₗ[K] V) (v : V) :
    Companion.Cyclic T.symm.toLinearMap v ↔ Companion.Cyclic T.toLinearMap v := by
  have hspan : Submodule.span K (Set.range fun n : ℤ => (T.symm ^ n) v) =
      Submodule.span K (Set.range fun n : ℤ => (T ^ n) v) := by
    have hinv (n : ℤ) : T.symm ^ n = T ^ (-n) := by
      change (T⁻¹) ^ n = T ^ (-n)
      rw [inv_zpow, zpow_neg]
    congr 1
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by rw [hinv]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by rw [hinv, neg_neg]⟩
  rw [bilateral_span_eq_first, bilateral_span_eq_first,
    ← Companion.cyclicSpan_eq_finiteCyclicSpan,
    ← Companion.cyclicSpan_eq_finiteCyclicSpan] at hspan
  change Companion.cyclicSpan T.symm.toLinearMap v = ⊤ ↔
    Companion.cyclicSpan T.toLinearMap v = ⊤
  rw [hspan]

/-- A single vector realizes the full annihilator of an arbitrary finite
dimensional operator. This follows from the structure theorem for finitely
generated modules over the PID `K[X]`. -/
theorem exists_full_annihilator_vector (T : Module.End K V) :
    ∃ v : V, ∀ p : K[X], (aeval T p) v = 0 ↔ minpoly K T ∣ p := by
  obtain ⟨v, hv⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator
    (R := K[X]) (M := Module.AEval' T)
  refine ⟨(Module.AEval'.of T).symm v, fun p => ?_⟩
  change (LinearMap.toSpanSingleton K[X] (Module.AEval' T) v) p = 0 ↔ minpoly K T ∣ p
  rw [← LinearMap.mem_ker, hv, ← span_minpoly_eq_annihilator,
    Ideal.mem_span_singleton]

/-- The converse to the usual cyclic minimal-polynomial theorem, with no
assumption on the ground field or on splitting of the polynomial. -/
theorem exists_cyclic_of_minpoly_eq_charpoly (T : Module.End K V)
    (h : minpoly K T = T.charpoly) : ∃ v : V, Companion.Cyclic T v := by
  obtain ⟨v, hv⟩ := exists_full_annihilator_vector T
  let F := CyclicModule.quotientEval T v T.charpoly T.aeval_self_charpoly
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro a ha
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    apply AdjoinRoot.mk_eq_zero.mpr
    rw [← h]
    exact (hv p).mp ha
  letI : Module.Finite K (AdjoinRoot T.charpoly) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux T.charpoly_monic.ne_zero)
  have hdim : Module.finrank K (AdjoinRoot T.charpoly) = Module.finrank K V := by
    change Module.finrank K (K[X] ⧸ Ideal.span {T.charpoly}) = Module.finrank K V
    rw [finrank_quotient_span_eq_natDegree, T.charpoly_natDegree]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hF
  refine ⟨v, ?_⟩
  rw [Companion.Cyclic, ← CyclicModule.range_evalVector, LinearMap.range_eq_top]
  intro w
  obtain ⟨a, ha⟩ := hsurj w
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨p, ha⟩

theorem exists_cyclic_iff_minpoly_eq_charpoly (T : Module.End K V) :
    (∃ v : V, Companion.Cyclic T v) ↔ minpoly K T = T.charpoly :=
  ⟨fun ⟨v, hv⟩ => Companion.minpoly_eq_charpoly_of_cyclic T v hv,
    exists_cyclic_of_minpoly_eq_charpoly T⟩

/-- For a cyclic operator, semisimplicity is precisely squarefreeness of
the characteristic polynomial. -/
theorem semisimple_iff_squarefree (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) :
    T.IsSemisimple ↔ Squarefree T.charpoly := by
  constructor
  · intro hs
    simpa only [Companion.minpoly_eq_charpoly_of_cyclic T v h] using hs.minpoly_squarefree
  · intro hs
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs T.aeval_self_charpoly

end HGM.Core.CyclicTheory
