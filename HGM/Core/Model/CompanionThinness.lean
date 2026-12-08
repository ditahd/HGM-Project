import HGM.Core.Model.Thinness
import HGM.Core.Model.CompanionLattice
import HGM.Core.Zariski.Transport
import HGM.Core.Lattices.Basic
import HGM.Core.Lattices.Index

/-! # Companion thinness and the canonical lattice

Companion thinness is defined using the actual companion representation,
its complex polynomial closure, and the standard integer coordinate lattice.
The rational simultaneous companion basis compares that lattice with the
pointwise integer sequence lattice.
-/

noncomputable section
open scoped TensorProduct
open Polynomial

namespace HGM

namespace CompanionCoordinates

abbrev RationalCoordinates (T : Triple) := Fin (T.d-1+1) → ℚ
abbrev ComplexCoordinates (T : Triple) := ℂ ⊗[ℝ] Coordinates (T.d-1)

/-- The actual complex simultaneous companion conjugacy. -/
def complexSigma (T : Triple) : ComplexCoordinates T ≃ₗ[ℂ] T.ComplexModelSpace :=
  (sigma T (by have := T.dimension_pos; omega)).baseChange ℝ ℂ _ _

/-- The first companion automorphism over ℚ, obtained by restricting the
proved real simultaneous companion realization. -/
def rationalA (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    RationalCoordinates T ≃ₗ[ℚ] RationalCoordinates T :=
  linearAutConj (rationalCoordinates T Q hQ)
    (T.rationalModelHom P Q hP hQ ⟨T.system.A, Subgroup.subset_closure (by simp)⟩)

def rationalB (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    RationalCoordinates T ≃ₗ[ℚ] RationalCoordinates T :=
  linearAutConj (rationalCoordinates T Q hQ)
    (T.rationalModelHom P Q hP hQ ⟨T.system.B, Subgroup.subset_closure (by simp)⟩)

/-- These are the actual standard real companion matrices, on rational
coordinate vectors. -/
theorem rationalA_cast (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (v : RationalCoordinates T) :
    (fun i => (rationalA T P Q hP hQ v i : ℝ)) =
      companion (coefficients T.f (T.d-1)) (fun i => (v i : ℝ)) := by
  let hd : T.d = T.d-1+1 := by have := T.dimension_pos; omega
  apply (sigma T hd).injective
  rw [← system_A T hd]
  change sigma T hd (fun i => (rationalA T P Q hP hQ v i : ℝ)) =
    sigma T hd ((system T hd).A (fun i => (v i : ℝ)))
  rw [sigma_A]
  rw [← rationalCoordinates_symm_cast T Q hQ,
    ← rationalCoordinates_symm_cast T Q hQ]
  simp only [rationalA, linearAutConj_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem rationalB_cast (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (v : RationalCoordinates T) :
    (fun i => (rationalB T P Q hP hQ v i : ℝ)) =
      companion (coefficients T.g (T.d-1)) (fun i => (v i : ℝ)) := by
  let hd : T.d = T.d-1+1 := by have := T.dimension_pos; omega
  apply (sigma T hd).injective
  rw [← system_B T hd]
  change sigma T hd (fun i => (rationalB T P Q hP hQ v i : ℝ)) =
    sigma T hd ((system T hd).B (fun i => (v i : ℝ)))
  rw [sigma_B]
  rw [← rationalCoordinates_symm_cast T Q hQ,
    ← rationalCoordinates_symm_cast T Q hQ]
  simp only [rationalB, linearAutConj_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- Casting rational coordinates identifies their standard integer lattice
with the ordinary integer-valued real coordinate vectors. -/
theorem integerCoordinates_cast_iff (T : Triple) (v : RationalCoordinates T) :
    v ∈ HGM.integerCoordinateLattice (Fin (T.d-1+1)) ↔
      ∀ i, ∃ z : ℤ, (z : ℝ) = (v i : ℝ) := by
  constructor
  · intro hv i
    obtain ⟨z, hz⟩ := hv i
    exact ⟨z, by exact_mod_cast hz⟩
  · intro hv i
    obtain ⟨z, hz⟩ := hv i
    exact ⟨z, by exact_mod_cast hz⟩

theorem rationalA_integer_iff (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (v : RationalCoordinates T) :
    rationalA T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real P).trans hP)
      ((Triple.intPolynomial_map_rat_real Q).trans hQ) v ∈
        HGM.integerCoordinateLattice (Fin (T.d-1+1)) ↔
    v ∈ HGM.integerCoordinateLattice (Fin (T.d-1+1)) := by
  rw [integerCoordinates_cast_iff, integerCoordinates_cast_iff]
  change (∀ i, ∃ z : ℤ, (z : ℝ) =
    (fun j => (rationalA T _ _ _ _ v j : ℝ)) i) ↔ _
  rw [rationalA_cast]
  apply companion_integer_iff
  · intro i
    exact (spectral_coefficients_integer T P Q hP hQ i).1
  · change T.f.coeff 0 * T.f.coeff 0 = 1
    rw [Polynomial.coeff_zero_eq_eval_zero, T.f_eval_zero]
    nlinarith [T.nu_sq]

theorem rationalB_integer_iff (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (v : RationalCoordinates T) :
    rationalB T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real P).trans hP)
      ((Triple.intPolynomial_map_rat_real Q).trans hQ) v ∈
        HGM.integerCoordinateLattice (Fin (T.d-1+1)) ↔
    v ∈ HGM.integerCoordinateLattice (Fin (T.d-1+1)) := by
  rw [integerCoordinates_cast_iff, integerCoordinates_cast_iff]
  change (∀ i, ∃ z : ℤ, (z : ℝ) =
    (fun j => (rationalB T _ _ _ _ v j : ℝ)) i) ↔ _
  rw [rationalB_cast]
  apply companion_integer_iff
  · intro i
    exact (spectral_coefficients_integer T P Q hP hQ i).2
  · change T.g.coeff 0 * T.g.coeff 0 = 1
    rw [Polynomial.coeff_zero_eq_eval_zero, T.g_eval_zero]
    norm_num

/-- The actual rational companion group, with its two verified standard
companion generators. -/
def rationalGeneratedGroup (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Subgroup (RationalCoordinates T ≃ₗ[ℚ] RationalCoordinates T) :=
  Subgroup.closure {rationalA T P Q hP hQ, rationalB T P Q hP hQ}

/-- The actual companion group preserves the standard coordinate lattice
in both directions. -/
theorem rationalGeneratedGroup_le_latticeStabilizer (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    rationalGeneratedGroup T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real P).trans hP)
      ((Triple.intPolynomial_map_rat_real Q).trans hQ) ≤
    HGM.Core.Lattice.latticeStabilizer (HGM.integerCoordinateLattice (Fin (T.d-1+1))) := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  change g ∈ HGM.Core.Lattice.latticeStabilizer
    (HGM.integerCoordinateLattice (Fin (T.d-1+1)))
  rw [HGM.Core.Lattice.mem_latticeStabilizer]
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact rationalA_integer_iff T P Q hP hQ
  · rw [Set.mem_singleton_iff.mp hg]
    exact rationalB_integer_iff T P Q hP hQ

/-- The actual complex companion group, before choosing closure coordinates. -/
def complexGeneratedGroup (T : Triple) :
    Subgroup (ComplexCoordinates T ≃ₗ[ℂ] ComplexCoordinates T) :=
  Subgroup.closure
    {((system T (by have := T.dimension_pos; omega)).A).baseChange ℝ ℂ _ _,
     ((system T (by have := T.dimension_pos; omega)).B).baseChange ℝ ℂ _ _}

theorem complexSigma_A (T : Triple) :
    linearAutConj (complexSigma T).symm T.complexA =
      ((system T (by have := T.dimension_pos; omega)).A).baseChange ℝ ℂ _ _ := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    change z ⊗ₜ[ℝ] ((sigma T _).symm (T.system.A (sigma T _ v))) =
      z ⊗ₜ[ℝ] ((system T _).A v)
    rw [← sigma_A, LinearEquiv.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem complexSigma_B (T : Triple) :
    linearAutConj (complexSigma T).symm T.complexB =
      ((system T (by have := T.dimension_pos; omega)).B).baseChange ℝ ℂ _ _ := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    change z ⊗ₜ[ℝ] ((sigma T _).symm (T.system.B (sigma T _ v))) =
      z ⊗ₜ[ℝ] ((system T _).B v)
    rw [← sigma_B, LinearEquiv.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem complexGeneratedGroup_eq_map (T : Triple) :
    complexGeneratedGroup T = (HGM.Triple.complexGeneratedGroup T).map
      (linearAutConj (complexSigma T).symm).toMonoidHom := by
  rw [Triple.complexGeneratedGroup, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
    complexSigma_A, complexSigma_B]
  rfl

/-- A finite basis used solely as affine polynomial coordinates for the
actual complex companion group. -/
def complexBasis (T : Triple) : Module.Basis (Fin T.d) ℂ (ComplexCoordinates T) :=
  T.modelComplexBasis.map (complexSigma T).symm

/-- Ordinary coordinate basis of the actual complexified companion space. -/
def complexStandardBasis (T : Triple) :
    Module.Basis (Fin (T.d-1+1)) ℂ (ComplexCoordinates T) :=
  (Pi.basisFun ℝ (Fin (T.d-1+1))).baseChange ℂ

/-- The closure used here is exactly the closure in ordinary companion matrix
coordinates; polynomial closure is independent of the finite basis. -/
theorem complexClosure_eq_standardBasis (T : Triple) :
    HGM.Zariski.linearClosure (complexBasis T) (complexGeneratedGroup T) =
      HGM.Zariski.linearClosure (complexStandardBasis T) (complexGeneratedGroup T) :=
  HGM.Zariski.linearClosure_basis_independent _ _ _

/-- Complex scalar extension of a rational companion automorphism. Its
construction uses the verified rational observation dictionary. -/
def complexHom (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (RationalCoordinates T ≃ₗ[ℚ] RationalCoordinates T) →*
      (ComplexCoordinates T ≃ₗ[ℂ] ComplexCoordinates T) :=
  (linearAutConj (complexSigma T).symm).toMonoidHom.comp
    ((T.rationalComplexHom P Q hP hQ).comp
      (linearAutConj (rationalCoordinates T Q hQ)).symm.toMonoidHom)

/-- Exact rational conjugacy of the generated companion and canonical groups. -/
theorem rationalGeneratedGroup_eq_map (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    rationalGeneratedGroup T P Q hP hQ =
      (T.rationalModelHom P Q hP hQ).range.map
        (linearAutConj (rationalCoordinates T Q hQ)).toMonoidHom := by
  rw [T.rationalModelHom_range_eq_closure P Q hP hQ, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom]
  rfl

/-- The actual complex polynomial closures correspond under the actual
simultaneous companion conjugacy. -/
theorem complexClosure_eq_map (T : Triple) :
    HGM.Zariski.linearClosure (complexBasis T) (complexGeneratedGroup T) =
      (HGM.Zariski.linearClosure T.modelComplexBasis (HGM.Triple.complexGeneratedGroup T)).map
        (linearAutConj (complexSigma T).symm).toMonoidHom := by
  rw [complexGeneratedGroup_eq_map]
  exact (HGM.Zariski.linearClosure_conjugate T.modelComplexBasis
    (complexSigma T).symm (HGM.Triple.complexGeneratedGroup T)).symm

theorem complexHom_rationalA (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    complexHom T P Q hP hQ (rationalA T P Q hP hQ) =
      ((system T (by have := T.dimension_pos; omega)).A).baseChange ℝ ℂ _ _ := by
  change linearAutConj (complexSigma T).symm
    (T.rationalComplexHom P Q hP hQ
      ((linearAutConj (rationalCoordinates T Q hQ)).symm
        (linearAutConj (rationalCoordinates T Q hQ)
          (T.rationalModelHom P Q hP hQ
            ⟨T.system.A, Subgroup.subset_closure (by simp)⟩)))) = _
  rw [MulEquiv.symm_apply_apply]
  change linearAutConj (complexSigma T).symm
    (T.complexEquiv (T.realExtension P Q hP hQ
      (T.rationalModelHom P Q hP hQ ⟨T.system.A, Subgroup.subset_closure (by simp)⟩))) = _
  rw [T.realExtension_model]
  exact complexSigma_A T

theorem complexHom_rationalB (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    complexHom T P Q hP hQ (rationalB T P Q hP hQ) =
      ((system T (by have := T.dimension_pos; omega)).B).baseChange ℝ ℂ _ _ := by
  change linearAutConj (complexSigma T).symm
    (T.rationalComplexHom P Q hP hQ
      ((linearAutConj (rationalCoordinates T Q hQ)).symm
        (linearAutConj (rationalCoordinates T Q hQ)
          (T.rationalModelHom P Q hP hQ
            ⟨T.system.B, Subgroup.subset_closure (by simp)⟩)))) = _
  rw [MulEquiv.symm_apply_apply]
  change linearAutConj (complexSigma T).symm
    (T.complexEquiv (T.realExtension P Q hP hQ
      (T.rationalModelHom P Q hP hQ ⟨T.system.B, Subgroup.subset_closure (by simp)⟩))) = _
  rw [T.realExtension_model]
  exact complexSigma_B T

/-- Intrinsic integral points of the actual companion complex closure, using
the ordinary integer coordinate lattice. -/
def closureIntegralGroup (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Subgroup (RationalCoordinates T ≃ₗ[ℚ] RationalCoordinates T) :=
  (HGM.Zariski.linearClosure (complexBasis T) (complexGeneratedGroup T)).comap
    (complexHom T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
      ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)) ⊓
    HGM.Core.Lattice.latticeStabilizer (HGM.integerCoordinateLattice (Fin (T.d-1+1)))

/-- For integral core polynomials the actual companion group is contained in the
integral points of its actual complex closure. -/
theorem rationalGeneratedGroup_le_closureIntegralGroup (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    rationalGeneratedGroup T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real P).trans hP)
      ((Triple.intPolynomial_map_rat_real Q).trans hQ) ≤
      closureIntegralGroup T P Q hP hQ := by
  apply le_inf
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    change complexHom T _ _ _ _ g ∈ HGM.Zariski.linearClosure (complexBasis T) (complexGeneratedGroup T)
    apply HGM.Zariski.le_linearClosure
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · rw [complexHom_rationalA]
      exact Subgroup.subset_closure (by simp)
    · rw [Set.mem_singleton_iff.mp hg, complexHom_rationalB]
      exact Subgroup.subset_closure (by simp)
  · exact rationalGeneratedGroup_le_latticeStabilizer T P Q hP hQ

/-- Thinness of the actual rational companion representation in its actual
complex polynomial closure, with the standard integer coordinate lattice. -/
def Thin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : Prop :=
  (rationalGeneratedGroup T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
    ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)).relIndex
      (closureIntegralGroup T P Q hP hQ) = 0

/-- Pulling back the companion integral closure replaces the canonical
integer lattice by the actual rational companion basis lattice. -/
theorem closureIntegralGroup_comap (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (closureIntegralGroup T P Q hP hQ).comap
      (linearAutConj (rationalCoordinates T (Q.map (Int.castRingHom ℚ))
        ((Triple.intPolynomial_map_rat_real Q).trans hQ))).toMonoidHom =
      (HGM.Zariski.linearClosure T.modelComplexBasis (HGM.Triple.complexGeneratedGroup T)).comap
        (T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
          ((Triple.intPolynomial_map_rat_real P).trans hP)
          ((Triple.intPolynomial_map_rat_real Q).trans hQ)) ⊓
      HGM.Core.Lattice.latticeStabilizer
        (modelCompanionLattice T (Q.map (Int.castRingHom ℚ))
          ((Triple.intPolynomial_map_rat_real Q).trans hQ)) := by
  let Qq := Q.map (Int.castRingHom ℚ)
  let hQq := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let E := rationalCoordinates T Qq hQq
  ext g
  change (_ ∈ HGM.Zariski.linearClosure (complexBasis T) (complexGeneratedGroup T) ∧
    linearAutConj E g ∈ HGM.Core.Lattice.latticeStabilizer _) ↔
    _ ∈ HGM.Zariski.linearClosure T.modelComplexBasis (HGM.Triple.complexGeneratedGroup T) ∧
      g ∈ HGM.Core.Lattice.latticeStabilizer _
  apply and_congr
  · rw [complexClosure_eq_map, Subgroup.mem_map_equiv]
    simp only [complexHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  · rw [HGM.Core.Lattice.mem_latticeStabilizer,
      HGM.Core.Lattice.mem_latticeStabilizer]
    constructor
    · intro hg a
      simpa only [mem_modelCompanionLattice, linearAutConj_apply,
        LinearEquiv.symm_apply_apply, E, Qq, hQq] using hg (E a)
    · intro hg v
      simpa only [mem_modelCompanionLattice, linearAutConj_apply,
        LinearEquiv.apply_symm_apply, E, Qq, hQq] using hg (E.symm v)

/-- Proposition `prop:pair`(c): thinness of the actual companion group with
its standard integer coordinates is equivalent to infinite index of the
actual canonical group in its complex closure's integer sequence points. -/
theorem thin_iff_modelThin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Thin T P Q hP hQ ↔ T.ModelThin P Q hP hQ := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  let hPq := (Triple.intPolynomial_map_rat_real P).trans hP
  let hQq := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let E := linearAutConj (rationalCoordinates T Qq hQq)
  let R := (T.rationalModelHom Pq Qq hPq hQq).range
  let S := (HGM.Zariski.linearClosure T.modelComplexBasis (HGM.Triple.complexGeneratedGroup T)).comap
    (T.rationalComplexHom Pq Qq hPq hQq)
  have hR : (rationalGeneratedGroup T Pq Qq hPq hQq).comap E.toMonoidHom = R := by
    rw [rationalGeneratedGroup_eq_map]
    exact Subgroup.comap_map_eq_self_of_injective (f := E.toMonoidHom) E.injective R
  have hindex :
      (rationalGeneratedGroup T Pq Qq hPq hQq).relIndex (closureIntegralGroup T P Q hP hQ) =
      R.relIndex (S ⊓ HGM.Core.Lattice.latticeStabilizer
        (modelCompanionLattice T Qq hQq)) := by
    rw [← hR, ← closureIntegralGroup_comap T P Q hP hQ,
      Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective E.surjective]
  have hΛ : T.modelClosureIntegralGroup P Q hP hQ =
      S ⊓ HGM.Core.Lattice.latticeStabilizer T.integralStates := by
    ext g
    exact (T.mem_modelClosureIntegralGroup_iff P Q hP hQ g).trans
      (and_congr Iff.rfl (HGM.Core.Lattice.mem_latticeStabilizer T.integralStates g).symm)
  have hcomm := HGM.Core.Lattice.latticeStabilizer_commensurable
    (modelCompanionLattice T Qq hQq) T.integralStates
    (modelCompanionLattice_fg T Qq hQq) (modelCompanionLattice_span T Qq hQq)
    (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
  unfold Thin
  rw [hindex, T.modelThin_iff_relativeIndex P Q hP hQ, hΛ]
  simpa only [inf_comm] using
    (HGM.Core.LatticeIndex.relIndex_inf_eq_zero_iff_of_commensurable
      (Γ := R) hcomm S)

/-- The companion-group thinness conclusion of `prop:index`(a). -/
theorem thin_of_even_no_zTwo (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Even T.d) (hdim : 4 ≤ T.d)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis (HGM.Triple.complexGeneratedGroup T) =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    Thin T P Q hP hQ :=
  (thin_iff_modelThin T P Q hP hQ).mpr
    (T.modelThin_of_even_no_zTwo P Q hP hQ hd hdim hno hdensity)

/-- The companion-group thinness conclusion of `prop:index`(b). -/
theorem thin_of_odd_generator_nonsemisimple_no_zTwo (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d) (hdim : 5 ≤ T.d)
    (hns : ¬ Module.End.IsSemisimple T.system.A.toLinearMap ∨
      ¬ Module.End.IsSemisimple T.system.B.toLinearMap)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis (HGM.Triple.complexGeneratedGroup T) =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega) :
    Thin T P Q hP hQ :=
  (thin_iff_modelThin T P Q hP hQ).mpr
    (T.modelThin_of_odd_generator_nonsemisimple_no_zTwo P Q hP hQ hd hdim hns hno hdensity)

end CompanionCoordinates
end HGM
