import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! # Rank-one companion bridges

The polynomial arguments behind Proposition `prop:pair` in Part I.
The results here are valid over any field; no appeal to Levelt's theorem or to
an eigenvector argument is needed for cyclicity and irreducibility.
-/

noncomputable section

namespace HGM.Companion

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The span of the forward orbit of a vector. -/
def cyclicSpan (B : V →ₗ[K] V) (e : V) : Submodule K V :=
  Submodule.span K (Set.range fun n : ℕ => (B ^ n) e)

/-- The ordinary cyclic-vector condition in Proposition `prop:pair`(b). -/
def Cyclic (B : V →ₗ[K] V) (e : V) : Prop := cyclicSpan B e = ⊤

@[simp] theorem mem_cyclicSpan (B : V →ₗ[K] V) (e : V) (n : ℕ) :
    (B ^ n) e ∈ cyclicSpan B e := Submodule.subset_span ⟨n, rfl⟩

@[simp] theorem self_mem_cyclicSpan (B : V →ₗ[K] V) (e : V) :
    e ∈ cyclicSpan B e := by simpa using mem_cyclicSpan B e 0

/-- A cyclic span is invariant under its endomorphism. -/
theorem cyclicSpan_invariant (B : V →ₗ[K] V) (e : V) :
    ∀ x ∈ cyclicSpan B e, B x ∈ cyclicSpan B e := by
  change cyclicSpan B e ≤ (cyclicSpan B e).comap B
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  change B ((B ^ n) e) ∈ cyclicSpan B e
  simpa [pow_succ', Module.End.mul_apply] using mem_cyclicSpan B e (n + 1)

/-- Invariance under an endomorphism implies invariance under its powers. -/
theorem pow_mem_of_invariant {B : V →ₗ[K] V} {W : Submodule K V}
    (hW : ∀ x ∈ W, B x ∈ W) {x : V} (hx : x ∈ W) (n : ℕ) :
    (B ^ n) x ∈ W := by
  induction n with
  | zero => simpa using hx
  | succ n ih => simpa [pow_succ', Module.End.mul_apply] using hW _ ih

/-- Invariance under an endomorphism implies invariance under polynomial evaluation. -/
theorem aeval_mem_of_invariant {B : V →ₗ[K] V} {W : Submodule K V}
    (hW : ∀ x ∈ W, B x ∈ W) {x : V} (hx : x ∈ W) (p : K[X]) :
    aeval B p x ∈ W := by
  rw [aeval_endomorphism]
  exact W.sum_mem fun n _ => W.smul_mem _ (pow_mem_of_invariant hW hx n)

/-- If two endomorphisms differ by a map into an invariant subspace, their powers
have the same induced action on the quotient. -/
theorem pow_sub_mem {A B : V →ₗ[K] V} {W : Submodule K V}
    (hB : ∀ x ∈ W, B x ∈ W) (hAB : ∀ x, A x - B x ∈ W) (x : V) (n : ℕ) :
    (A ^ n) x - (B ^ n) x ∈ W := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := W.add_mem (hAB ((A ^ n) x)) (hB _ ih)
    simpa only [map_sub, sub_add_sub_cancel, pow_succ', Module.End.mul_apply] using hh

/-- Polynomial evaluations of such endomorphisms agree modulo the subspace. -/
theorem aeval_sub_mem {A B : V →ₗ[K] V} {W : Submodule K V}
    (hB : ∀ x ∈ W, B x ∈ W) (hAB : ∀ x, A x - B x ∈ W) (x : V) (p : K[X]) :
    aeval A p x - aeval B p x ∈ W := by
  simp only [aeval_endomorphism, Polynomial.sum]
  rw [← Finset.sum_sub_distrib]
  exact W.sum_mem fun n _ => by
    rw [← smul_sub]
    exact W.smul_mem _ (pow_sub_mem hB hAB x n)

/-- A cyclic vector spans every invariant subspace that contains it. -/
theorem eq_top_of_cyclic {B : V →ₗ[K] V} {e : V} (hcyc : Cyclic B e)
    {W : Submodule K V} (hW : ∀ x ∈ W, B x ∈ W) (he : e ∈ W) : W = ⊤ := by
  apply top_unique
  rw [← hcyc]
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact pow_mem_of_invariant hW he n

/-- If the difference has image in `K e` and the annihilating polynomials are
coprime, `e` is cyclic. This supplies the cyclicity argument in `prop:pair`(b)
once the characteristic-polynomial identities in part (a) are established. -/
theorem cyclic_of_coprime_annihilators (A B : V →ₗ[K] V) (e : V)
    (hAB : ∀ x, A x - B x ∈ Submodule.span K ({e} : Set V))
    {f g : K[X]} (hcoprime : IsCoprime f g)
    (hA : aeval A f = 0) (hB : aeval B g = 0) : Cyclic B e := by
  let W := cyclicSpan B e
  have hW := cyclicSpan_invariant B e
  have he : e ∈ W := self_mem_cyclicSpan B e
  have hspan : Submodule.span K ({e} : Set V) ≤ W :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)
  have hab : ∀ x, A x - B x ∈ W := fun x => hspan (hAB x)
  rcases hcoprime with ⟨u, v, huv⟩
  apply top_unique
  intro x _
  have hfx : aeval B f x ∈ W := by
    have hh := aeval_sub_mem hW hab x f
    simpa [hA] using W.neg_mem hh
  have hu : aeval B (u * f) x ∈ W := by
    simpa only [aeval_mul, Module.End.mul_apply] using aeval_mem_of_invariant hW hfx u
  have hv : aeval B (v * g) x ∈ W := by simp [hB]
  have hh := W.add_mem hu hv
  simpa only [← LinearMap.add_apply, ← aeval_add, huv, aeval_one, Module.End.one_apply]
    using hh

/-- A rank-one difference and coprime annihilating polynomials make the
distinguished vector cyclic for both operators. -/
theorem cyclic_both_of_coprime_annihilators (A B : V →ₗ[K] V) (e : V)
    (hAB : ∀ x, A x - B x ∈ Submodule.span K ({e} : Set V))
    {f g : K[X]} (hcoprime : IsCoprime f g)
    (hA : aeval A f = 0) (hB : aeval B g = 0) : Cyclic A e ∧ Cyclic B e := by
  constructor
  · exact cyclic_of_coprime_annihilators B A e
      (fun x => by simpa [neg_sub] using (Submodule.span K ({e} : Set V)).neg_mem (hAB x))
      hcoprime.symm hB hA
  · exact cyclic_of_coprime_annihilators A B e hAB hcoprime hA hB

/-- On a common invariant subspace not containing `e`, a difference of the form
`e ℓ` must vanish. -/
theorem eq_on_of_rank_one {A B : V →ₗ[K] V} {e : V} {ℓ : Module.Dual K V}
    (hAB : ∀ x, A x - B x = ℓ x • e) {W : Submodule K V}
    (hA : ∀ x ∈ W, A x ∈ W) (hB : ∀ x ∈ W, B x ∈ W) (he : e ∉ W) :
    ∀ x ∈ W, A x = B x := by
  intro x hx
  have h : ℓ x • e ∈ W := by rw [← hAB]; exact W.sub_mem (hA x hx) (hB x hx)
  have hz : ℓ x = 0 := by
    by_contra hn
    exact he ((W.smul_mem_iff hn).mp h)
  have := hAB x
  exact sub_eq_zero.mp (by simpa [hz] using this)

/-- Restrictions that agree on an invariant subspace have identical powers there. -/
theorem pow_eq_on {A B : V →ₗ[K] V} {W : Submodule K V}
    (hB : ∀ x ∈ W, B x ∈ W) (hAB : ∀ x ∈ W, A x = B x)
    {x : V} (hx : x ∈ W) (n : ℕ) : (A ^ n) x = (B ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, ih]
    exact hAB _ (pow_mem_of_invariant hB hx n)

/-- Restrictions that agree have identical polynomial evaluations. -/
theorem aeval_eq_on {A B : V →ₗ[K] V} {W : Submodule K V}
    (hB : ∀ x ∈ W, B x ∈ W) (hAB : ∀ x ∈ W, A x = B x)
    {x : V} (hx : x ∈ W) (p : K[X]) : aeval A p x = aeval B p x := by
  simp only [aeval_endomorphism, Polynomial.sum]
  exact Finset.sum_congr rfl fun n _ => congrArg (fun z => _ • z) (pow_eq_on hB hAB hx n)

/-- Kernel-level irreducibility argument for Proposition `prop:pair`(b).
It works over every field and therefore also after complexification. -/
theorem invariant_eq_bot_or_top_of_rank_one (A B : V →ₗ[K] V) (e : V)
    (ℓ : Module.Dual K V) (hAB : ∀ x, A x - B x = ℓ x • e)
    {f g : K[X]} (hcoprime : IsCoprime f g)
    (hA : aeval A f = 0) (hB : aeval B g = 0)
    (W : Submodule K V) (hWA : ∀ x ∈ W, A x ∈ W) (hWB : ∀ x ∈ W, B x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases he : e ∈ W
  · right
    apply eq_top_of_cyclic (cyclic_of_coprime_annihilators A B e ?_ hcoprime hA hB) hWB he
    intro x
    rw [hAB]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
  · left
    have hab := eq_on_of_rank_one hAB hWA hWB he
    apply W.eq_bot_iff.mpr
    intro x hx
    have hfx : aeval B f x = 0 := by rw [← aeval_eq_on hWB hab hx f, hA]; rfl
    have hgx : aeval B g x = 0 := by rw [hB]; rfl
    rcases hcoprime with ⟨u, v, huv⟩
    have hh := congrArg (fun p : K[X] => aeval B p x) huv
    simpa [hfx, hgx] using hh.symm

/-- Finite-dimensional version with the actual characteristic polynomials. -/
theorem cyclic_and_irreducible_of_coprime_charpoly [FiniteDimensional K V]
    (A B : V →ₗ[K] V) (e : V) (ℓ : Module.Dual K V)
    (hAB : ∀ x, A x - B x = ℓ x • e) (hcoprime : IsCoprime A.charpoly B.charpoly) :
    Cyclic A e ∧ Cyclic B e ∧
      ∀ W : Submodule K V, (∀ x ∈ W, A x ∈ W) → (∀ x ∈ W, B x ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
  have hspan : ∀ x, A x - B x ∈ Submodule.span K ({e} : Set V) := by
    intro x
    rw [hAB]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
  obtain ⟨ha, hb⟩ := cyclic_both_of_coprime_annihilators A B e hspan hcoprime
    A.aeval_self_charpoly B.aeval_self_charpoly
  exact ⟨ha, hb, fun W hWA hWB => invariant_eq_bot_or_top_of_rank_one A B e ℓ hAB hcoprime
    A.aeval_self_charpoly B.aeval_self_charpoly W hWA hWB⟩

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The algebraic determinant calculation in Lemma `lem:model-SM`, for a supplied
resolvent. The formal-power-series geometric resolvent is its intended use. -/
theorem rank_one_determinant_resolvent (t : R) (M N P : Matrix n n R)
    (u : Matrix n Unit R) (c ℓ : Matrix Unit n R)
    (hN : N = M + u * ℓ * M) (hcu : c * u = 1) (hcN : c * N = c)
    (hP : (1 + t • M) * P = 1) :
    (1 + t • N).det = (1 + t) * (1 + t • M).det * (c * P * u) () () := by
  have hprod : (1 + t • N) * P = 1 + u * (t • (ℓ * M * P)) := by
    rw [hN, smul_add, ← add_assoc, Matrix.add_mul, hP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hc : c * (1 + t • N) = (1 + t) • c := by
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hcN, add_smul, one_smul]
  have hrel : 1 + t • (ℓ * M * P * u) = (1 + t) • (c * P * u) := by
    calc
      1 + t • (ℓ * M * P * u) = c * ((1 + t • N) * P) * u := by
        rw [hprod]
        simp only [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc c u, hcu, Matrix.one_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      _ = (1 + t) • (c * P * u) := by
        rw [← Matrix.mul_assoc c, hc]
        simp only [Matrix.smul_mul]
  have hd : (1 + t • N).det * P.det = (1 + t) * (c * P * u) () () := by
    rw [← Matrix.det_mul, hprod, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    have hh := congrArg (fun z : Matrix Unit Unit R => z () ()) hrel
    simpa only [Matrix.smul_mul, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul] using hh
  have hi : (1 + t • M).det * P.det = 1 := by
    rw [← Matrix.det_mul, hP, Matrix.det_one]
  calc
    (1 + t • N).det = (1 + t • N).det * (P.det * (1 + t • M).det) := by
      rw [mul_comm P.det, hi, mul_one]
    _ = ((1 + t • N).det * P.det) * (1 + t • M).det := (mul_assoc _ _ _).symm
    _ = (1 + t) * (1 + t • M).det * (c * P * u) () () := by rw [hd]; ring



/-- The geometric resolvent as a matrix of formal power series. -/
def geometricResolvent (M : Matrix n n R) : Matrix n n (PowerSeries R) :=
  fun i j => PowerSeries.mk fun k => ((-M) ^ k) i j

@[simp] theorem coeff_geometricResolvent (M : Matrix n n R) (i j : n) (k : ℕ) :
    PowerSeries.coeff k (geometricResolvent M i j) = ((-M) ^ k) i j := by
  simp [geometricResolvent]

/-- The geometric matrix series is a right inverse of `I + t M`. -/
theorem mul_geometricResolvent (M : Matrix n n R) :
    (1 + (PowerSeries.X : PowerSeries R) • M.map PowerSeries.C) * geometricResolvent M = 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j k
  cases k with
  | zero =>
    simp only [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul,
      PowerSeries.coeff_zero_X_mul, coeff_geometricResolvent, pow_zero]
    simp [Matrix.one_apply]
  | succ k =>
    simp only [Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, coeff_geometricResolvent]
    simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, PowerSeries.coeff_C_mul,
      coeff_geometricResolvent]
    rw [← Matrix.mul_apply]
    have h : (-M) ^ (k + 1) + M * (-M) ^ k = 0 := by
      rw [pow_succ', neg_mul, neg_add_cancel]
    have hh := congrArg (fun z : Matrix n n R => z i j) h
    simp only [Matrix.one_apply]
    split_ifs <;> simpa [PowerSeries.coeff_one] using hh


/-- Applying constant rows and columns to the geometric resolvent reads off
exactly the observed sequence of powers. -/
theorem observe_geometricResolvent (M : Matrix n n R)
    (u : Matrix n Unit R) (c : Matrix Unit n R) :
    (c.map PowerSeries.C * geometricResolvent M * u.map PowerSeries.C) () () =
      PowerSeries.mk (fun k => (c * (-M) ^ k * u) () ()) := by
  ext k
  simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_C_mul, coeff_geometricResolvent, PowerSeries.coeff_mk]

/-- Lemma `lem:model-SM`, in matrix coordinates and over any commutative ring.
The rightmost series is the observed orbit `c((-M)^n u)`.
Unlike the preliminary algebraic lemma, this theorem constructs its own
formal-power-series resolvent. -/
theorem model_SM (M : Matrix n n R) (u : Matrix n Unit R) (c ℓ : Matrix Unit n R)
    (hcu : c * u = 1) (hc : c * (M + u * ℓ * M) = c) :
    (1 + (PowerSeries.X : PowerSeries R) • (M + u * ℓ * M).map PowerSeries.C).det =
      (1 + PowerSeries.X) * (1 + (PowerSeries.X : PowerSeries R) • M.map PowerSeries.C).det *
        PowerSeries.mk (fun k => (c * (-M) ^ k * u) () ()) := by
  have hcu' : c.map PowerSeries.C * u.map PowerSeries.C = 1 := by
    rw [← Matrix.map_mul, hcu]
    exact Matrix.map_one PowerSeries.C (map_zero _) (map_one _)
  have hc' : c.map PowerSeries.C * (M + u * ℓ * M).map PowerSeries.C = c.map PowerSeries.C := by
    rw [← Matrix.map_mul, hc]
  have hn : (M + u * ℓ * M).map PowerSeries.C =
      M.map PowerSeries.C + u.map PowerSeries.C * ℓ.map PowerSeries.C * M.map PowerSeries.C := by
    rw [Matrix.map_add PowerSeries.C (map_add _)]
    simp only [Matrix.map_mul]
  simpa only [observe_geometricResolvent] using
    rank_one_determinant_resolvent PowerSeries.X (M.map PowerSeries.C)
      ((M + u * ℓ * M).map PowerSeries.C) (geometricResolvent M)
      (u.map PowerSeries.C) (c.map PowerSeries.C) (ℓ.map PowerSeries.C)
      hn hcu' hc' (mul_geometricResolvent M)


/-- The polynomial version of the final identity in `lem:model-SM`:
reversing the characteristic polynomial expresses `det(I+tM)`.
Equivalently, in Laurent notation this is `(-t)^d χ_M(-1/t)`. -/
theorem det_one_add_X_eq_reverse_charpoly_neg (M : Matrix n n R) :
    (1 + (X : R[X]) • M.map C).det = M.charpoly.reverse.comp (-X) := by
  rw [Matrix.reverse_charpoly, Matrix.charpolyRev]
  change _ = Polynomial.compRingHom (-X) _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, h,
      sub_comp, mul_comp]


section Basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)

/-- Column coordinates of a vector in a basis. -/
def basisColumn (v : V) : Matrix ι Unit K := Matrix.replicateCol Unit (b.repr v)

/-- Row coordinates of a linear form in a basis. -/
def basisRow (c : Module.Dual K V) : Matrix Unit ι K := Matrix.replicateRow Unit (c ∘ b)

omit [DecidableEq ι] in
theorem basisRow_mul_basisColumn (c : Module.Dual K V) (v : V) :
    (basisRow b c * basisColumn b v) () () = c v := by
  calc
    _ = c (∑ i, (b.repr v) i • b i) := by
      simp only [basisRow, basisColumn, Matrix.mul_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply, Function.comp_apply, map_sum, map_smul,
        smul_eq_mul, mul_comm]
    _ = c v := congrArg c (b.sum_repr v)

theorem toMatrix_mul_basisColumn (M : V →ₗ[K] V) (v : V) :
    LinearMap.toMatrix b b M * basisColumn b v = basisColumn b (M v) := by
  ext i j
  exact congrFun (M.toMatrix_mulVec_repr b b v) i

theorem basisRow_mul_toMatrix (c : Module.Dual K V) (M : V →ₗ[K] V) :
    basisRow b c * LinearMap.toMatrix b b M = basisRow b (c.comp M) := by
  ext i j
  simp only [basisRow, Matrix.mul_apply, Matrix.replicateRow_apply, Function.comp_apply,
    LinearMap.toMatrix_apply, LinearMap.comp_apply]
  calc
    _ = c (∑ k, (b.repr (M (b j))) k • b k) := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = c (M (b j)) := congrArg c (b.sum_repr (M (b j)))

theorem toMatrix_rank_one (M : V →ₗ[K] V) (v : V) (ℓ : Module.Dual K V) :
    LinearMap.toMatrix b b (M + (ℓ.smulRight v).comp M) =
      LinearMap.toMatrix b b M + basisColumn b v * basisRow b ℓ * LinearMap.toMatrix b b M := by
  rw [map_add, LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_smulRight b b]
  congr 2
  ext i j
  simp [basisColumn, basisRow, Matrix.mul_apply, Matrix.vecMulVec_apply]

theorem basis_observation_powers (M : V →ₗ[K] V) (v : V) (c : Module.Dual K V) (k : ℕ) :
    (basisRow b c * (-LinearMap.toMatrix b b M) ^ k * basisColumn b v) () () =
      c (((-M) ^ k) v) := by
  rw [← map_neg, LinearMap.toMatrix_pow, Matrix.mul_assoc, toMatrix_mul_basisColumn,
    basisRow_mul_basisColumn]

/-- Lemma `lem:model-SM` on a finite-dimensional vector space, written using
an arbitrary finite basis to interpret the formal determinant. -/
theorem model_SM_endomorphism (M : V →ₗ[K] V) (v : V) (c ℓ : Module.Dual K V)
    (hcv : c v = 1) (hc : c.comp (M + (ℓ.smulRight v).comp M) = c) :
    (1 + (PowerSeries.X : PowerSeries K) •
      (LinearMap.toMatrix b b (M + (ℓ.smulRight v).comp M)).map PowerSeries.C).det =
      (1 + PowerSeries.X) *
        (1 + (PowerSeries.X : PowerSeries K) • (LinearMap.toMatrix b b M).map PowerSeries.C).det *
          PowerSeries.mk (fun k => c (((-M) ^ k) v)) := by
  have hcu : basisRow b c * basisColumn b v = 1 := by
    ext i j
    simpa using (basisRow_mul_basisColumn b c v).trans hcv
  have hc' : basisRow b c *
      (LinearMap.toMatrix b b M + basisColumn b v * basisRow b ℓ * LinearMap.toMatrix b b M) =
      basisRow b c := by
    rw [← toMatrix_rank_one, basisRow_mul_toMatrix, hc]
  rw [toMatrix_rank_one]
  simpa only [basis_observation_powers] using
    model_SM (LinearMap.toMatrix b b M) (basisColumn b v) (basisRow b c) (basisRow b ℓ) hcu hc'

end Basis


/-- A full set of the first `d` observations rules out annihilating
polynomials of degree below `d`. -/
theorem eq_zero_of_small_annihilator {d : ℕ} (T : V →ₗ[K] V) (c : Module.Dual K V)
    (hobs : Function.Surjective (fun v : V => fun i : Fin d => c ((T ^ (i : ℕ)) v)))
    (p : K[X]) (hp : p.natDegree < d) (hroot : aeval T p = 0) : p = 0 := by
  ext j
  by_cases hj : j < d
  · obtain ⟨v, hv⟩ := hobs (Pi.single (⟨j, hj⟩ : Fin d) 1)
    have hh := congrArg (fun f : V →ₗ[K] V => c (f v)) hroot
    rw [aeval_eq_sum_range' hp,
      ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • T ^ i) d] at hh
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
      smul_eq_mul, LinearMap.zero_apply, map_zero] at hh
    simp only [funext_iff] at hv
    simpa [hv, Pi.single_apply] using hh
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (Nat.le_of_not_gt hj))

/-- The characteristic polynomial is characterized by a monic recurrence
and a full set of consecutive observations. -/
theorem charpoly_eq_of_observations [FiniteDimensional K V] {d : ℕ} (hd : 0 < d)
    (hdim : Module.finrank K V = d) (T : V →ₗ[K] V) (c : Module.Dual K V)
    (hobs : Function.Surjective (fun v : V => fun i : Fin d => c ((T ^ (i : ℕ)) v)))
    (p : K[X]) (hp : p.Monic) (hdeg : p.natDegree = d) (hroot : aeval T p = 0) :
    T.charpoly = p := by
  apply sub_eq_zero.mp
  apply eq_zero_of_small_annihilator T c hobs (T.charpoly - p)
  · exact (show IsMonicOfDegree T.charpoly d from
      ⟨T.charpoly_natDegree.trans hdim, T.charpoly_monic⟩).natDegree_sub_lt
        (Nat.ne_zero_of_lt hd) ⟨hdeg, hp⟩
  · rw [aeval_sub, T.aeval_self_charpoly, hroot, sub_self]


/-- The determinant series of an endomorphism is its reversed characteristic
polynomial after the substitution `t ↦ -t`. -/
theorem det_series_eq_reverse_charpoly [FiniteDimensional K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (T : V →ₗ[K] V) :
    (1 + (PowerSeries.X : PowerSeries K) • (LinearMap.toMatrix b b T).map PowerSeries.C).det =
      ((T.charpoly.reverse.comp (-X) : K[X]) : PowerSeries K) := by
  calc
    _ = (((1 + (X : K[X]) • (LinearMap.toMatrix b b T).map C).det : K[X]) :
        PowerSeries K) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
      congr 1
      ext i j
      by_cases h : i = j <;>
        simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          h, Polynomial.coeToPowerSeries.ringHom_apply] <;> exact mul_comm _ _
    _ = _ := by rw [det_one_add_X_eq_reverse_charpoly_neg, LinearMap.charpoly_toMatrix]

end HGM.Companion
