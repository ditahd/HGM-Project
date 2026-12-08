import HGM.Core.Model.Lattice
import HGM.Core.Model.CompanionBasis

/-! # The rational simultaneous companion basis and its integer lattice

The rational basis is obtained from the already constructed real companion
basis, whose vectors are proved to be rational recurrence sequences. Its
integer span is a full finitely generated lattice in the canonical rational
sequence space.
-/

noncomputable section
open Polynomial Submodule

namespace HGM.CompanionCoordinates

/-- The actual simultaneous companion vectors, regarded as rational states. -/
def rationalModelVector (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (i : Fin (T.d-1+1)) : T.rationalStates :=
  ⟨canonicalModelBasis T i, modelBasis_rational T (by have := T.dimension_pos; omega) Q hQ i⟩

theorem rationalModelVector_linearIndependent (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    LinearIndependent ℚ (rationalModelVector T Q hQ) := by
  apply LinearIndependent.of_comp T.rationalStates.subtype
  exact (canonicalModelBasis T).linearIndependent.restrict_scalars' ℚ

/-- The manuscript's rational simultaneous companion basis, as a genuine
basis over ℚ of the rational recurrence space. -/
def rationalModelBasis (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Module.Basis (Fin (T.d-1+1)) ℚ T.rationalStates :=
  Module.Basis.mk (rationalModelVector_linearIndependent T Q hQ)
    ((rationalModelVector_linearIndependent T Q hQ).span_eq_top_of_card_eq_finrank'
      (by rw [T.rationalStates_finrank Q hQ, Fintype.card_fin]; have := T.dimension_pos; omega)).ge

@[simp] theorem rationalModelBasis_apply (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (i : Fin (T.d-1+1)) :
    rationalModelBasis T Q hQ i = rationalModelVector T Q hQ i :=
  Module.Basis.mk_apply _ _ i

@[simp] theorem rationalModelBasis_cast (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (i : Fin (T.d-1+1)) :
    (rationalModelBasis T Q hQ i : T.ModelSpace) = canonicalModelBasis T i := by
  rw [rationalModelBasis_apply]
  rfl

/-- Rational companion coordinates for the literal rational sequence space. -/
def rationalCoordinates (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.rationalStates ≃ₗ[ℚ] (Fin (T.d-1+1) → ℚ) :=
  (rationalModelBasis T Q hQ).equivFun

/-- These rational coordinates extend to exactly the proved real observation
dictionary, rather than an independently chosen rational conjugacy. -/
theorem rationalCoordinates_symm_cast (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (v : Fin (T.d-1+1) → ℚ) :
    ((rationalCoordinates T Q hQ).symm v : T.ModelSpace) =
      sigma T (by have := T.dimension_pos; omega) (fun i => (v i : ℝ)) := by
  classical
  rw [rationalCoordinates, Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, rationalModelBasis_cast]
  change (∑ i, (v i : ℝ) • modelBasis T _ i) = _
  rw [modelBasis]
  simp only [Module.Basis.map_apply, ← map_smul, ← map_sum]
  congr 1
  exact (Pi.basisFun ℝ (Fin (T.d-1+1))).sum_repr (fun i => (v i : ℝ))

/-- The standard integer lattice transported by the actual rational
simultaneous companion basis. -/
def modelCompanionLattice (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : Submodule ℤ T.rationalStates :=
  Submodule.span ℤ (Set.range (rationalModelBasis T Q hQ))

theorem modelCompanionLattice_fg (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (modelCompanionLattice T Q hQ).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem modelCompanionLattice_span (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Submodule.span ℚ (modelCompanionLattice T Q hQ : Set T.rationalStates) = ⊤ := by
  rw [modelCompanionLattice, Submodule.span_span_of_tower]
  exact (rationalModelBasis T Q hQ).span_eq

/-- The lattice is precisely the image of standard integer companion
coordinates under the actual rational simultaneous companion basis. -/
theorem modelCompanionLattice_eq_map (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    modelCompanionLattice T Q hQ =
      (HGM.integerCoordinateLattice (Fin (T.d-1+1))).map
        ((rationalCoordinates T Q hQ).symm.toLinearMap.restrictScalars ℤ) := by
  unfold modelCompanionLattice
  rw [HGM.integerCoordinateLattice_eq_span, Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Pi.basisFun ℚ (Fin (T.d-1+1)) i, ⟨i, rfl⟩, ?_⟩
    apply (rationalCoordinates T Q hQ).injective
    simp [rationalCoordinates, Pi.basisFun_apply]
  · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    apply (rationalCoordinates T Q hQ).injective
    simp [rationalCoordinates, Pi.basisFun_apply]

@[simp] theorem mem_modelCompanionLattice (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    a ∈ modelCompanionLattice T Q hQ ↔
      rationalCoordinates T Q hQ a ∈ HGM.integerCoordinateLattice (Fin (T.d-1+1)) := by
  rw [modelCompanionLattice_eq_map, Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, hva⟩
    change (rationalCoordinates T Q hQ).symm v = a at hva
    rw [← hva, LinearEquiv.apply_symm_apply]
    exact hv
  · intro ha
    exact ⟨rationalCoordinates T Q hQ a, ha,
      (rationalCoordinates T Q hQ).symm_apply_apply a⟩

/-- A companion matrix with integer entries and unit constant term preserves
the standard integer lattice in both directions. -/
theorem companion_integer_iff {n : ℕ} (a : Coordinates n)
    (ha : ∀ i, ∃ z : ℤ, (z : ℝ) = a i) (h0 : a 0 * a 0 = 1) (v : Coordinates n) :
    (∀ i, ∃ z : ℤ, (z : ℝ) = companion a v i) ↔
      ∀ i, ∃ z : ℤ, (z : ℝ) = v i := by
  constructor
  · intro hv
    obtain ⟨r, hr⟩ := ha 0
    obtain ⟨z, hz⟩ := hv 0
    have hlast : ∃ z : ℤ, (z : ℝ) = v (Fin.last n) := by
      refine ⟨-r * z, ?_⟩
      rw [Int.cast_mul, Int.cast_neg, hr, hz, companion_zero]
      calc
        -a 0 * (-a 0 * v (Fin.last n)) = (a 0 * a 0) * v (Fin.last n) := by ring
        _ = v (Fin.last n) := by rw [h0, one_mul]
    intro i
    refine Fin.lastCases hlast (fun j => ?_) i
    obtain ⟨u, hu⟩ := hv j.succ
    obtain ⟨rj, hrj⟩ := ha j.succ
    obtain ⟨w, hw⟩ := hlast
    refine ⟨u+rj*w, ?_⟩
    rw [Int.cast_add, Int.cast_mul, hu, hrj, hw, companion_succ]
    ring
  · intro hv i
    obtain ⟨w, hw⟩ := hv (Fin.last n)
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨r, hr⟩ := ha 0
      exact ⟨-r*w, by simp [hr, hw]⟩
    · obtain ⟨u, hu⟩ := hv j.castSucc
      obtain ⟨r, hr⟩ := ha j.succ
      exact ⟨u-r*w, by simp [hr, hu, hw]⟩

/-- The two spectral companion matrices have integer coefficients whenever
the defects do. -/
theorem spectral_coefficients_integer (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (i : ℕ) :
    (∃ z : ℤ, (z : ℝ) = T.f.coeff i) ∧ (∃ z : ℤ, (z : ℝ) = T.g.coeff i) := by
  let F : ℤ[X] := (X-1)^T.kappa1 * P
  let G : ℤ[X] := (X+1)^T.kappa2 * Q
  have hF : F.map (Int.castRingHom ℝ) = T.f := by simp [F, Triple.f, hP]
  have hG : G.map (Int.castRingHom ℝ) = T.g := by simp [G, Triple.g, hQ]
  constructor
  · exact ⟨F.coeff i, by simpa only [Polynomial.coeff_map] using
      (congrArg (fun p : ℝ[X] => p.coeff i) hF)⟩
  · exact ⟨G.coeff i, by simpa only [Polynomial.coeff_map] using
      (congrArg (fun p : ℝ[X] => p.coeff i) hG)⟩

end HGM.CompanionCoordinates
