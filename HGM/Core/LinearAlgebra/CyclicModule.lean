import HGM.Core.Companion.Basic
import HGM.Core.Reversible.CoupledReachability
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A cyclic state space is its polynomial quotient

The cyclic-module identification used in the proof of `lem:two-cancellations`
in Part I. The isomorphism is derived from cyclicity, an annihilating
monic polynomial, and its degree; bijectivity is not an assumption.
-/

noncomputable section

namespace HGM.CyclicModule

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

local instance : DecidableEq K := Classical.decEq K

/-- Polynomial evaluation on a distinguished cyclic vector. -/
def evalVector (X : V →ₗ[K] V) (e : V) : K[X] →ₗ[K] V where
  toFun p := aeval X p e
  map_add' p q := by simp
  map_smul' c p := by simp

@[simp] theorem evalVector_apply (X : V →ₗ[K] V) (e : V) (p : K[X]) :
    evalVector X e p = aeval X p e := rfl

/-- Polynomial evaluation has image exactly the forward orbit span. -/
theorem range_evalVector (X : V →ₗ[K] V) (e : V) :
    LinearMap.range (evalVector X e) = Companion.cyclicSpan X e := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    exact Companion.aeval_mem_of_invariant (Companion.cyclicSpan_invariant X e)
      (Companion.self_mem_cyclicSpan X e) p
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨Polynomial.X ^ n, ?_⟩
    simp [evalVector]

/-- An operator annihilator kills its whole principal polynomial ideal. -/
theorem span_annihilator_le_ker (X : V →ₗ[K] V) (e : V) (χ : K[X])
    (hχ : aeval X χ = 0) :
    (Ideal.span ({χ} : Set K[X])).restrictScalars K ≤ (evalVector X e).ker := by
  intro p hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  change aeval X (χ * q) e = 0
  rw [map_mul, hχ, zero_mul]
  rfl

/-- The quotient-evaluation map, defined before imposing cyclicity or a degree
condition. -/
def quotientEval (X : V →ₗ[K] V) (e : V) (χ : K[X])
    (hχ : aeval X χ = 0) : AdjoinRoot χ →ₗ[K] V :=
  ((Ideal.span ({χ} : Set K[X])).restrictScalars K).liftQ (evalVector X e)
      (span_annihilator_le_ker X e χ hχ) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span ({χ} : Set K[X]))).symm.toLinearMap

@[simp] theorem quotientEval_mk (X : V →ₗ[K] V) (e : V) (χ p : K[X])
    (hχ : aeval X χ = 0) :
    quotientEval X e χ hχ (AdjoinRoot.mk χ p) = aeval X p e := rfl

/-- Cyclicity gives surjectivity of quotient evaluation. -/
theorem quotientEval_surjective (X : V →ₗ[K] V) (e : V) (χ : K[X])
    (hχ : aeval X χ = 0) (hcyc : Companion.Cyclic X e) :
    Function.Surjective (quotientEval X e χ hχ) := by
  have hs : Function.Surjective (evalVector X e) :=
    LinearMap.range_eq_top.mp ((range_evalVector X e).trans hcyc)
  intro v
  obtain ⟨p, hp⟩ := hs v
  exact ⟨AdjoinRoot.mk χ p, hp⟩

/-- The polynomial quotient and cyclic state space have the same dimension,
so the surjection obtained from cyclicity is a bijection. -/
theorem quotientEval_bijective [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    Function.Bijective (quotientEval X e χ hχ) := by
  letI : Module.Finite K (AdjoinRoot χ) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hmonic.ne_zero)
  have hd : Module.finrank K (AdjoinRoot χ) = Module.finrank K V := by
    rw [show Module.finrank K (AdjoinRoot χ) = χ.natDegree from
      finrank_quotient_span_eq_natDegree, hdegree]
  have hs := quotientEval_surjective X e χ hχ hcyc
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

/-- The explicit cyclic-module identification used in the reachability proof. -/
def equiv [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) : AdjoinRoot χ ≃ₗ[K] V :=
  LinearEquiv.ofBijective (quotientEval X e χ hχ)
    (quotientEval_bijective X e χ hχ hmonic hdegree hcyc)

@[simp] theorem equiv_mk [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ p : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    equiv X e χ hχ hmonic hdegree hcyc (AdjoinRoot.mk χ p) = aeval X p e := rfl

@[simp] theorem equiv_one [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    equiv X e χ hχ hmonic hdegree hcyc 1 = e := by
  simpa only [map_one, Module.End.one_apply] using
    (equiv_mk X e χ (1 : K[X]) hχ hmonic hdegree hcyc)

/-- Multiplication by the root is the given endomorphism under the isomorphism. -/
theorem equiv_root_mul [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) (v : AdjoinRoot χ) :
    equiv X e χ hχ hmonic hdegree hcyc (AdjoinRoot.root χ * v) =
      X (equiv X e χ hχ hmonic hdegree hcyc v) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [← AdjoinRoot.mk_X, ← map_mul, equiv_mk, equiv_mk, map_mul, aeval_X]
  rfl

/-- The exact polynomial annihilator of the cyclic vector is the principal
ideal generated by `χ`. -/
theorem evalVector_eq_zero_iff_dvd [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ p : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    evalVector X e p = 0 ↔ χ ∣ p := by
  rw [← AdjoinRoot.mk_eq_zero]
  simpa only [equiv_mk, evalVector_apply] using
    (show equiv X e χ hχ hmonic hdegree hcyc (AdjoinRoot.mk χ p) = 0 ↔
        AdjoinRoot.mk χ p = 0 from
      (equiv X e χ hχ hmonic hdegree hcyc).map_eq_zero_iff)

/-- The exact kernel, as a `K`-subspace of polynomials. -/
theorem ker_evalVector [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    (evalVector X e).ker = (Ideal.span ({χ} : Set K[X])).restrictScalars K := by
  ext p
  change evalVector X e p = 0 ↔ p ∈ Ideal.span ({χ} : Set K[X])
  rw [evalVector_eq_zero_iff_dvd X e χ p hχ hmonic hdegree hcyc, Ideal.mem_span_singleton]

/-- The root action intertwines every natural power of the state operator. -/
theorem equiv_root_pow_mul [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) (v : AdjoinRoot χ) (n : ℕ) :
    equiv X e χ hχ hmonic hdegree hcyc (AdjoinRoot.root χ ^ n * v) =
      (X ^ n) (equiv X e χ hχ hmonic hdegree hcyc v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, equiv_root_mul, ih, pow_succ', Module.End.mul_apply]

/-- The polynomial ideal becomes the orbit span of the corresponding evaluated
state under the cyclic-module isomorphism. -/
theorem map_cyclicIdeal [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ f : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    (CoupledReachability.cyclicIdeal χ f).map
        (equiv X e χ hχ hmonic hdegree hcyc).toLinearMap =
      Companion.cyclicSpan X (aeval X f e) := by
  rw [CoupledReachability.cyclicIdeal, Submodule.map_span]
  rw [← Set.range_comp]
  unfold Companion.cyclicSpan
  apply congrArg (Submodule.span K)
  apply congrArg Set.range
  funext n
  change equiv X e χ hχ hmonic hdegree hcyc
    (AdjoinRoot.root χ ^ n * AdjoinRoot.mk χ f) = (X ^ n) (aeval X f e)
  rw [equiv_root_pow_mul, equiv_mk]

/-- The actual dimension of the orbit generated by a polynomial of a cyclic
operator. This transfers the ideal calculation to the state space. -/
theorem finrank_cyclicSpan_aeval [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ f : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    Module.finrank K (Companion.cyclicSpan X (aeval X f e)) =
      χ.natDegree - (GCDMonoid.gcd χ f).natDegree := by
  rw [← map_cyclicIdeal X e χ f hχ hmonic hdegree hcyc,
    (equiv X e χ hχ hmonic hdegree hcyc).finrank_map_eq]
  exact CoupledReachability.finrank_cyclicIdeal χ f hmonic.ne_zero

/-- The codimension of a polynomial-generated orbit in the actual cyclic state
space is the common-factor degree. -/
theorem finrank_quotient_cyclicSpan_aeval [FiniteDimensional K V]
    (X : V →ₗ[K] V) (e : V) (χ f : K[X]) (hχ : aeval X χ = 0)
    (hmonic : χ.Monic) (hdegree : χ.natDegree = Module.finrank K V)
    (hcyc : Companion.Cyclic X e) :
    Module.finrank K (V ⧸ Companion.cyclicSpan X (aeval X f e)) =
      (GCDMonoid.gcd χ f).natDegree := by
  have he := (Companion.cyclicSpan X (aeval X f e)).finrank_quotient_add_finrank
  rw [finrank_cyclicSpan_aeval X e χ f hχ hmonic hdegree hcyc, ← hdegree] at he
  have hle : (GCDMonoid.gcd χ f).natDegree ≤ χ.natDegree :=
    natDegree_le_of_dvd (gcd_dvd_left χ f) hmonic.ne_zero
  omega

end HGM.CyclicModule
