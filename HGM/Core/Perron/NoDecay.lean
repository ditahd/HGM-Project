import HGM.Core.Perron.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.Linarith

/-!
# Unit-circle spectrum prevents decay

On the subspace of vectors whose forward orbit tends to zero, every factor
`T - z I` with `|z| = 1` is injective. Cayley--Hamilton and the complex
factorization of the characteristic polynomial then force that subspace to
be zero. This argument does not require diagonalizability or simple roots.
-/

noncomputable section

namespace HGM.Perron

open Filter Polynomial
open scoped Topology Matrix

section Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- A forward orbit which tends to zero. -/
def Decays (T : V →ₗ[ℂ] V) (v : V) : Prop :=
  Tendsto (fun n : ℕ => (T ^ n) v) atTop (𝓝 0)

/-- The decay subspace is preserved by every scalar linear factor of `T`. -/
theorem decays_sub_smul (T : V →ₗ[ℂ] V) {v : V} (hv : Decays T v) (z : ℂ) :
    Decays T ((T - z • 1) v) := by
  have hcomm (n : ℕ) : (T ^ n) (T v) = T ((T ^ n) v) := by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
  have hTv : Tendsto (fun n : ℕ => (T ^ n) (T v)) atTop (𝓝 0) := by
    simpa only [hcomm, map_zero] using
      (T.continuous_of_finiteDimensional.tendsto 0).comp hv
  have hzv : Tendsto (fun n : ℕ => z • (T ^ n) v) atTop (𝓝 0) := by
    simpa using hv.const_smul z
  simpa only [Decays, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_sub, map_smul, sub_zero] using hTv.sub hzv

omit [FiniteDimensional ℂ V] in
/-- A unit-modulus eigenvector whose orbit decays must be zero. -/
theorem eq_zero_of_decays_of_sub_smul_eq_zero (T : V →ₗ[ℂ] V) {v : V}
    (hv : Decays T v) {z : ℂ} (hz : ‖z‖ = 1) (hker : (T - z • 1) v = 0) :
    v = 0 := by
  have heigen : T v = z • v := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] using hker
  have hpow (n : ℕ) : (T ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, heigen, smul_smul, pow_succ]
  have hnorm (n : ℕ) : ‖(T ^ n) v‖ = ‖v‖ := by
    rw [hpow, norm_smul, norm_pow, hz, one_pow, one_mul]
  have hz : Tendsto (fun n : ℕ => ‖(T ^ n) v‖) atTop (𝓝 0) := by
    simpa using hv.norm
  have hc : Tendsto (fun n : ℕ => ‖(T ^ n) v‖) atTop (𝓝 ‖v‖) := by
    simpa only [hnorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖v‖) atTop (𝓝 ‖v‖))
  exact norm_eq_zero.mp (tendsto_nhds_unique hc hz)

/-- Evaluation of a product of scalar linear factors preserves decay. -/
theorem decays_product (T : V →ₗ[ℂ] V) (l : List ℂ) {v : V} (hv : Decays T v) :
    Decays T ((aeval T ((l.map fun z => (X - C z : ℂ[X])).prod)) v) := by
  induction l with
  | nil => simpa using hv
  | cons z l ih =>
    simpa only [List.map_cons, List.prod_cons, map_mul, map_sub, aeval_X,
      aeval_C, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply] using
      decays_sub_smul T ih z

/-- A product of unit-circle factors is injective on the decay subspace. -/
theorem eq_zero_of_decays_of_product_eq_zero (T : V →ₗ[ℂ] V) (l : List ℂ)
    (hl : ∀ z ∈ l, ‖z‖ = 1) {v : V} (hv : Decays T v)
    (hprod : (aeval T ((l.map fun z => (X - C z : ℂ[X])).prod)) v = 0) : v = 0 := by
  induction l with
  | nil => simpa using hprod
  | cons z l ih =>
    have hz : ‖z‖ = 1 := hl z (List.mem_cons_self ..)
    have hl' : ∀ μ ∈ l, ‖μ‖ = 1 := fun μ hμ => hl μ (List.mem_cons_of_mem z hμ)
    have hker : (T - z • 1)
        ((aeval T ((l.map fun μ => (X - C μ : ℂ[X])).prod)) v) = 0 := by
      simpa only [List.map_cons, List.prod_cons, map_mul, map_sub, aeval_X,
        aeval_C, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply] using hprod
    have hzero := eq_zero_of_decays_of_sub_smul_eq_zero T (decays_product T l hv) hz hker
    exact ih hl' hzero

/-- A finite-dimensional complex operator with all eigenvalues of modulus one
has no nonzero decaying forward orbit. Repeated roots are included. -/
theorem eq_zero_of_tendsto_pow_of_spectrum_eq_one (T : V →ₗ[ℂ] V)
    (hT : ∀ z ∈ spectrum ℂ T, ‖z‖ = 1) {v : V}
    (hv : Tendsto (fun n : ℕ => (T ^ n) v) atTop (𝓝 0)) : v = 0 := by
  let l := T.charpoly.roots.toList
  have hl : ∀ z ∈ l, ‖z‖ = 1 := by
    intro z hz
    apply hT z
    apply (Module.End.mem_spectrum_iff_isRoot_charpoly T z).mpr
    exact (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp (Multiset.mem_toList.mp hz)
  have hprod : (l.map fun z => (X - C z : ℂ[X])).prod = T.charpoly := by
    have hp := (IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic
    rw [← Multiset.coe_toList T.charpoly.roots, Multiset.map_coe, Multiset.prod_coe] at hp
    exact hp.symm
  apply eq_zero_of_decays_of_product_eq_zero T l hl hv
  rw [hprod, T.aeval_self_charpoly]
  simp

end Complex
section Real

open Module

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- The real vector embedded in its complex coordinate space. -/
def complexCoordinates (b : Basis ι ℝ E) (v : E) : ι → ℂ :=
  fun i => (b.equivFunL v i : ℂ)

omit [DecidableEq ι] in
/-- The coordinate embedding is continuous. -/
theorem complexCoordinates_continuous (b : Basis ι ℝ E) :
    Continuous (complexCoordinates b) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp
    ((continuous_apply i).comp b.equivFunL.continuous)

/-- Complex coordinate matrices act on real embedded vectors as the original
operator does. This is a direct matrix calculation, including every power. -/
theorem complexMatrix_mulVec_coordinates (b : Basis ι ℝ E) (T : E →L[ℝ] E) (v : E) :
    complexMatrix b T *ᵥ complexCoordinates b v = complexCoordinates b (T v) := by
  have hm := LinearMap.toMatrix_mulVec_repr b b T.toLinearMap v
  ext i
  change ((LinearMap.toMatrix b b T.toLinearMap).map Complex.ofRealHom *ᵥ
    (Complex.ofRealHom ∘ fun j => b.repr v j)) i = Complex.ofRealHom (b.repr (T v) i)
  rw [← RingHom.map_mulVec]
  exact congrArg Complex.ofRealHom (congrFun hm i)

/-- A finite-dimensional real operator with unit-circle complex spectrum
cannot have any nonzero decaying vector. The hypothesis uses the same chosen
basis complexification as the Perron growth theorem. -/
theorem eq_zero_of_tendsto_pow_of_complex_spectrum_eq_one (b : Basis ι ℝ E)
    (T : E →L[ℝ] E)
    (hT : ∀ z ∈ spectrum ℂ (complexMatrix b T), ‖z‖ = 1) {v : E}
    (hv : Tendsto (fun n : ℕ => (T ^ n) v) atTop (𝓝 0)) : v = 0 := by
  let A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (complexMatrix b T).toLin'
  have hA : ∀ z ∈ spectrum ℂ A, ‖z‖ = 1 := by
    intro z hz
    exact hT z (by simpa only [A, Matrix.spectrum_toLin'] using hz)
  have hcoord (n : ℕ) : (A ^ n) (complexCoordinates b v) =
      complexCoordinates b ((T ^ n) v) := by
    rw [show A ^ n = (complexMatrix b T ^ n).toLin' from
      (Matrix.toLin'_pow (complexMatrix b T) n).symm,
      ← complexMatrix_pow, Matrix.toLin'_apply]
    exact complexMatrix_mulVec_coordinates b (T ^ n) v
  have hlim : Tendsto (fun n : ℕ => (A ^ n) (complexCoordinates b v)) atTop (𝓝 0) := by
    have hc := ((complexCoordinates_continuous b).tendsto 0).comp hv
    have hz : complexCoordinates b 0 = 0 := by ext i; simp [complexCoordinates]
    rw [hz] at hc
    simpa only [hcoord, Function.comp_def] using hc
  have hzero := eq_zero_of_tendsto_pow_of_spectrum_eq_one A hA hlim
  apply b.equivFunL.injective
  rw [map_zero]
  ext i
  have hi := congrFun hzero i
  exact Complex.ofReal_eq_zero.mp hi

end Real

end HGM.Perron
