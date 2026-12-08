import HGM.Core.Model.Companion
import HGM.Core.Reversible.TripleProduct
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Repeated roots and nonsemisimplicity of the canonical generators

The repeated `-1` root of admissible products and the repeated `1` root
of a lifted base produce actual nonsemisimple canonical operators.
The bridge is proved from cyclicity: a cyclic endomorphism has minimal
polynomial equal to its characteristic polynomial.
-/

noncomputable section

open Polynomial

namespace HGM.Companion

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- An annihilator of a cyclic endomorphism has degree at least the dimension.
The first `natDegree p` powers span by polynomial remainder reduction. -/
theorem finrank_le_natDegree_of_cyclic_annihilator (f : Module.End K V) (e : V)
    (hcyc : Cyclic f e) {p : K[X]} (hp : p.Monic) (hroot : aeval f p = 0) :
    Module.finrank K V ≤ p.natDegree := by
  classical
  let W := Submodule.span K (Set.range (fun i : Fin p.natDegree => (f ^ (i : ℕ)) e))
  have hspan := Submodule.span_range_natDegree_eq_adjoin hp hroot
  have hsmall : ∀ y ∈ Submodule.span K
      (↑((Finset.range p.natDegree).image (fun i => f ^ i)) : Set (Module.End K V)),
      y e ∈ W := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      change y ∈ (Finset.range p.natDegree).image (fun i : ℕ => f ^ i) at hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩
    | zero => exact W.zero_mem
    | add x y hx hy hix hiy => exact W.add_mem hix hiy
    | smul a x hx ih => exact W.smul_mem a ih
  have hpow : ∀ n : ℕ, (f ^ n) e ∈ W := by
    intro n
    apply hsmall
    rw [hspan]
    exact (Algebra.adjoin K ({f} : Set (Module.End K V))).pow_mem
      (Algebra.subset_adjoin (Set.mem_singleton f)) n
  have hW : W = ⊤ := by
    apply top_unique
    change cyclicSpan f e = ⊤ at hcyc
    rw [← hcyc]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hpow n
  have hdim := finrank_range_le_card (R := K)
    (fun i : Fin p.natDegree => (f ^ (i : ℕ)) e)
  change Module.finrank K W ≤ Fintype.card (Fin p.natDegree) at hdim
  have heqdim : Module.finrank K W = Module.finrank K V :=
    (congrArg (fun U : Submodule K V => Module.finrank K U) hW).trans (finrank_top K V)
  rw [← heqdim]
  simpa only [Fintype.card_fin] using hdim

/-- For a cyclic operator the characteristic and minimal polynomials coincide. -/
theorem minpoly_eq_charpoly_of_cyclic (f : Module.End K V) (e : V)
    (hcyc : Cyclic f e) : minpoly K f = f.charpoly := by
  have hint : IsIntegral K f := Algebra.IsIntegral.isIntegral f
  have hdeg := finrank_le_natDegree_of_cyclic_annihilator f e hcyc
    (minpoly.monic hint) (minpoly.aeval K f)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    f.charpoly_monic (LinearMap.minpoly_dvd_charpoly f)
    (by simpa only [LinearMap.charpoly_natDegree] using hdeg)).symm

/-- A repeated linear factor in a cyclic characteristic polynomial rules out
semisimplicity of the actual operator. -/
theorem not_semisimple_of_cyclic_square_factor (f : Module.End K V) (e : V)
    (hcyc : Cyclic f e) (a : K) (hfactor : (X-C a)^2 ∣ f.charpoly) :
    ¬ Module.End.IsSemisimple f := by
  intro hs
  have hsq := hs.minpoly_squarefree
  rw [minpoly_eq_charpoly_of_cyclic f e hcyc] at hsq
  apply not_isUnit_X_sub_C a
  exact hsq (X-C a) (by simpa only [pow_two] using hfactor)

end HGM.Companion

namespace HGM.Triple

/-- The canonical `A` generator has minimal polynomial exactly `f`. -/
theorem model_A_minpoly (T : HGM.Triple) : minpoly ℝ T.system.A.toLinearMap = T.f := by
  rw [Companion.minpoly_eq_charpoly_of_cyclic _ T.e T.model_cyclic_A_B.1,
    T.model_A_charpoly]

/-- The canonical `B` generator has minimal polynomial exactly `g`. -/
theorem model_B_minpoly (T : HGM.Triple) : minpoly ℝ T.system.B.toLinearMap = T.g := by
  rw [Companion.minpoly_eq_charpoly_of_cyclic _ T.e T.model_cyclic_A_B.2,
    T.model_B_charpoly]

/-- A repeated real root of `f` makes the actual canonical `A` nonsemisimple. -/
theorem model_A_not_semisimple_of_square_factor (T : HGM.Triple) (a : ℝ)
    (hfactor : (X-C a)^2 ∣ T.f) : ¬ Module.End.IsSemisimple T.system.A.toLinearMap := by
  apply Companion.not_semisimple_of_cyclic_square_factor _ T.e T.model_cyclic_A_B.1 a
  rwa [T.model_A_charpoly]

/-- A repeated real root of `g` makes the actual canonical `B` nonsemisimple. -/
theorem model_B_not_semisimple_of_square_factor (T : HGM.Triple) (a : ℝ)
    (hfactor : (X-C a)^2 ∣ T.g) : ¬ Module.End.IsSemisimple T.system.B.toLinearMap := by
  apply Companion.not_semisimple_of_cyclic_square_factor _ T.e T.model_cyclic_A_B.2 a
  rwa [T.model_B_charpoly]

/-- Products of two admissible triples retain a double `-1` root in `g`.
Cancellation of defects cannot remove these roots, since endpoint multiplicities add. -/
theorem square_X_add_one_dvd_product_g (T U : HGM.Triple)
    (hT : T.Admissible) (hU : U.Admissible) : (X+1 : ℝ[X])^2 ∣ (T.product U).g := by
  have hk : 2 ≤ (T.product U).kappa2 := by
    rw [product_kappa2]
    exact Nat.add_le_add hT hU
  exact (pow_dvd_pow (X+1 : ℝ[X]) hk).trans (dvd_mul_right _ _)

/-- The canonical `B` of an admissible product is nonsemisimple.
This includes the no-cancellation instance used in `lem:key` (ii). -/
theorem product_B_not_semisimple (T U : HGM.Triple)
    (hT : T.Admissible) (hU : U.Admissible) :
    ¬ Module.End.IsSemisimple (T.product U).system.B.toLinearMap := by
  apply (T.product U).model_B_not_semisimple_of_square_factor (-1)
  simpa using T.square_X_add_one_dvd_product_g U hT hU

/-- A base has positive even first endpoint multiplicity, hence at least two. -/
theorem base_kappa1_ge_two (T : HGM.Triple) (hT : T.Base) : 2 ≤ T.kappa1 := by
  have he : Even T.kappa1 := by
    apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
    rw [T.neg_one_pow_kappa1]
    exact (T.base_even hT).neg_one_pow
  obtain ⟨k,hk⟩ := he
  have hp := T.kappa1_pos
  omega

/-- The first lift of a base has first endpoint multiplicity at least three. -/
theorem lift_base_kappa1_ge_three (T : HGM.Triple) (hT : T.Base) :
    3 ≤ T.lift.kappa1 := by
  rw [lift_kappa1]
  have := T.base_kappa1_ge_two hT
  omega

/-- A lifted base has a repeated `1` root in its first spectral polynomial. -/
theorem square_X_sub_one_dvd_lift_base_f (T : HGM.Triple) (hT : T.Base) :
    (X-1 : ℝ[X])^2 ∣ T.lift.f := by
  have hk : 2 ≤ T.lift.kappa1 := (by omega : 2 ≤ 3).trans (T.lift_base_kappa1_ge_three hT)
  exact (pow_dvd_pow (X-1 : ℝ[X]) hk).trans (dvd_mul_right _ _)

/-- The canonical `A` of the first lift of a base is nonsemisimple,
as used in the first-lift case of `cor:base-tower`. -/
theorem lift_base_A_not_semisimple (T : HGM.Triple) (hT : T.Base) :
    ¬ Module.End.IsSemisimple T.lift.system.A.toLinearMap := by
  apply T.lift.model_A_not_semisimple_of_square_factor 1
  simpa using T.square_X_sub_one_dvd_lift_base_f hT

end HGM.Triple
