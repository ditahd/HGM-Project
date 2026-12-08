import HGM.Core.LinearAlgebra.CyclicBasic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! The polynomial-module isomorphism, its ideals, and dual cyclicity from
`sec:bg-cyclic`, without restrictions on eigenvalues. -/

noncomputable section

namespace HGM.Core.CyclicTheory

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local instance : DecidableEq K := Classical.decEq K

/-- The polynomial quotient carries its natural `K[X]`-module action. -/
instance adjoinRootPolynomialModule (g : K[X]) : Module K[X] (AdjoinRoot g) :=
  Module.compHom _ (AdjoinRoot.mk g)

instance adjoinRootPolynomialScalarTower (g : K[X]) :
    IsScalarTower K K[X] (AdjoinRoot g) where
  smul_assoc r p a := by
    change AdjoinRoot.mk g (r • p) * a = r • (AdjoinRoot.mk g p * a)
    rw [← AdjoinRoot.smul_mk, smul_mul_assoc]

def quotientEquiv (T : Module.End K V) (v : V) (h : Companion.Cyclic T v) :
    AdjoinRoot T.charpoly ≃ₗ[K] V :=
  CyclicModule.equiv T v T.charpoly T.aeval_self_charpoly T.charpoly_monic
    T.charpoly_natDegree h

@[simp] theorem quotientEquiv_mk (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (p : K[X]) :
    quotientEquiv T v h (AdjoinRoot.mk T.charpoly p) = (aeval T p) v := rfl

/-- The background identification is linear over the polynomial ring, with
`X` acting on `V` by the given endomorphism. -/
def polynomialModuleEquiv (T : Module.End K V) (v : V) (h : Companion.Cyclic T v) :
    AdjoinRoot T.charpoly ≃ₗ[K[X]] Module.AEval' T :=
  (LinearEquiv.ofAEval T (quotientEquiv T v h).symm fun w => by
    apply (quotientEquiv T v h).injective
    change quotientEquiv T v h ((quotientEquiv T v h).symm (T w)) =
      quotientEquiv T v h (AdjoinRoot.root T.charpoly * (quotientEquiv T v h).symm w)
    rw [LinearEquiv.apply_symm_apply]
    dsimp only [quotientEquiv]
    rw [CyclicModule.equiv_root_mul, LinearEquiv.apply_symm_apply]).symm

@[simp] theorem polynomialModuleEquiv_mk (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (p : K[X]) :
    polynomialModuleEquiv T v h (AdjoinRoot.mk T.charpoly p) =
      Module.AEval'.of T ((aeval T p) v) := rfl

@[simp] theorem polynomialModuleEquiv_underlying (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (w : AdjoinRoot T.charpoly) :
    (Module.AEval'.of T).symm (polynomialModuleEquiv T v h w) = quotientEquiv T v h w := rfl

theorem cyclicIdeal_eq_principal (g u : K[X]) :
    CoupledReachability.cyclicIdeal g u =
      (Ideal.span ({AdjoinRoot.mk g u} : Set (AdjoinRoot g))).restrictScalars K := by
  rw [CoupledReachability.cyclicIdeal_eq_range]
  ext a
  change (∃ p : K[X], AdjoinRoot.mk g (u * p) = a) ↔
    a ∈ Ideal.span ({AdjoinRoot.mk g u} : Set (AdjoinRoot g))
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨AdjoinRoot.mk g p, map_mul _ _ _⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
    exact ⟨p, map_mul _ _ _⟩

/-- The image of the principal ideal is the invariant orbit space generated
by `u(T)v`. -/
theorem map_principal_ideal (T : Module.End K V) (v : V) (h : Companion.Cyclic T v)
    (u : K[X]) :
    ((Ideal.span ({AdjoinRoot.mk T.charpoly u} : Set (AdjoinRoot T.charpoly))).restrictScalars K).map
        (quotientEquiv T v h).toLinearMap = Companion.cyclicSpan T ((aeval T u) v) := by
  rw [← cyclicIdeal_eq_principal]
  exact CyclicModule.map_cyclicIdeal T v T.charpoly u T.aeval_self_charpoly
    T.charpoly_monic T.charpoly_natDegree h

theorem principal_ideal_image_invariant (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (u : K[X]) :
    ∀ w ∈ ((Ideal.span ({AdjoinRoot.mk T.charpoly u} : Set (AdjoinRoot T.charpoly))).restrictScalars K).map
        (quotientEquiv T v h).toLinearMap,
      T w ∈ ((Ideal.span ({AdjoinRoot.mk T.charpoly u} : Set (AdjoinRoot T.charpoly))).restrictScalars K).map
        (quotientEquiv T v h).toLinearMap := by
  rw [map_principal_ideal]
  exact Companion.cyclicSpan_invariant _ _

/-- The dimension formula holds for arbitrary polynomials `u`, including
zero and polynomials sharing repeated factors with the characteristic polynomial. -/
theorem finrank_principal_ideal_image (T : Module.End K V) (v : V)
    (h : Companion.Cyclic T v) (u : K[X]) :
    Module.finrank K
      (((Ideal.span ({AdjoinRoot.mk T.charpoly u} : Set (AdjoinRoot T.charpoly))).restrictScalars K).map
        (quotientEquiv T v h).toLinearMap) =
      Module.finrank K V - (GCDMonoid.gcd u T.charpoly).natDegree := by
  rw [map_principal_ideal]
  simpa only [T.charpoly_natDegree, gcd_comm] using
    CyclicModule.finrank_cyclicSpan_aeval T v T.charpoly u T.aeval_self_charpoly
      T.charpoly_monic T.charpoly_natDegree h

omit [FiniteDimensional K V] in
theorem dual_pow_apply (T : Module.End K V) (n : ℕ) (l : Module.Dual K V) (w : V) :
    (T.dualMap ^ n) l w = l ((T ^ n) w) := by
  induction n generalizing l w with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.dualMap_apply, ih,
        pow_succ, Module.End.mul_apply]

omit [FiniteDimensional K V] in
theorem aeval_dual_apply (T : Module.End K V) (p : K[X])
    (l : Module.Dual K V) (w : V) :
    (aeval T.dualMap p) l w = l ((aeval T p) w) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, dual_pow_apply]

omit [FiniteDimensional K V] in
theorem aeval_dual_eq_zero_iff (T : Module.End K V) (p : K[X]) :
    aeval T.dualMap p = 0 ↔ aeval T p = 0 := by
  constructor
  · intro h
    ext w
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro l
    rw [← aeval_dual_apply, h]
    rfl
  · intro h
    ext l w
    rw [aeval_dual_apply, h]
    exact map_zero l

theorem minpoly_dual (T : Module.End K V) : minpoly K T.dualMap = minpoly K T := by
  apply Polynomial.eq_of_monic_of_associated
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (minpoly.monic (Algebra.IsIntegral.isIntegral _))
  apply associated_of_dvd_dvd
  · exact minpoly.dvd K T.dualMap ((aeval_dual_eq_zero_iff T _).mpr (minpoly.aeval K T))
  · exact minpoly.dvd K T ((aeval_dual_eq_zero_iff T _).mp (minpoly.aeval K T.dualMap))

theorem charpoly_dual (T : Module.End K V) : T.dualMap.charpoly = T.charpoly := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [← LinearMap.charpoly_toMatrix T.dualMap b.dualBasis,
    ← LinearMap.charpoly_toMatrix T b]
  have hm : LinearMap.toMatrix b.dualBasis b.dualBasis T.dualMap =
      (LinearMap.toMatrix b b T).transpose := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
  rw [hm, Matrix.charpoly_transpose]

/-- Cyclicity is preserved by passage to the full algebraic dual. -/
theorem exists_cyclic_dual_iff (T : Module.End K V) :
    (∃ l : Module.Dual K V, Companion.Cyclic T.dualMap l) ↔
      ∃ v : V, Companion.Cyclic T v := by
  rw [exists_cyclic_iff_minpoly_eq_charpoly, exists_cyclic_iff_minpoly_eq_charpoly,
    minpoly_dual, charpoly_dual]

end HGM.Core.CyclicTheory
