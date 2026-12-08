import HGM.Core.Lattices.Conjugacy
import HGM.Core.Lattices.Signs
import HGM.Core.Lattices.Rational
import HGM.Core.Lattices.Real
import HGM.Core.Zariski.RealComplex

/-! # Thinness in the actual complex Zariski closure

The complex matrix realization is the complexification in the chosen real
basis. Its actual polynomial closure pulls back to the actual real closure,
so every lattice and finite-index result concerns the manuscript's complex
closure as well.
-/

noncomputable section

namespace HGM.Core.Lattices

variable {V W n m : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

def complexRepresentation (b : Module.Basis n ℝ V) :
    (V ≃ₗ[ℝ] V) →* Matrix.GeneralLinearGroup n ℂ :=
  (Matrix.GeneralLinearGroup.map Complex.ofRealHom).comp (HGM.Zariski.matrixOfEquiv b)

theorem complexRepresentation_injective (b : Module.Basis n ℝ V) :
    Function.Injective (complexRepresentation b) := by
  intro g h hgh
  apply HGM.Zariski.matrixOfEquiv_injective b
  apply Units.ext
  ext i j
  apply Complex.ofReal_injective
  exact congrArg (fun A : Matrix.GeneralLinearGroup n ℂ => A.val i j) hgh

def complexClosureRealPoints (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V)) :
    Subgroup (V ≃ₗ[ℝ] V) :=
  (HGM.Zariski.matrixClosure (Γ.map (complexRepresentation b))).comap (complexRepresentation b)

theorem complexClosureRealPoints_eq (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) :
    complexClosureRealPoints b Γ = HGM.Zariski.linearClosure b Γ := by
  ext g
  have h := HGM.Core.ZariskiRealComplex.mem_matrixClosure_iff_map_ofReal_mem
    (Γ.map (HGM.Zariski.matrixOfEquiv b)) (HGM.Zariski.matrixOfEquiv b g)
  simpa only [complexClosureRealPoints, complexRepresentation, HGM.Zariski.linearClosure,
    Subgroup.mem_comap, Subgroup.map_map, MonoidHom.comp_apply] using h.symm

def complexIntegralClosureGroup (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) : Subgroup (V ≃ₗ[ℝ] V) :=
  complexClosureRealPoints b Γ ⊓ latticeStabilizer M

theorem complexIntegralClosureGroup_eq (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    complexIntegralClosureGroup b Γ M = integralClosureGroup b Γ M := by
  unfold complexIntegralClosureGroup integralClosureGroup
  rw [complexClosureRealPoints_eq]

/-- The lattice-preserving group in the literal complex matrix realization. -/
def complexIntegralPoints (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) : Subgroup (Matrix.GeneralLinearGroup n ℂ) :=
  (complexIntegralClosureGroup b Γ M).map (complexRepresentation b)

theorem complexIntegralPoints_le_closure (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    complexIntegralPoints b Γ M ≤ HGM.Zariski.matrixClosure (Γ.map (complexRepresentation b)) := by
  rintro g ⟨h, hh, rfl⟩
  exact hh.1

/-- The index is unchanged in the actual complex matrix automorphism group. -/
theorem complex_index_eq (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) :
    (Γ.map (complexRepresentation b)).relIndex (complexIntegralPoints b Γ M) =
      Γ.relIndex (integralClosureGroup b Γ M) := by
  unfold complexIntegralPoints
  rw [Subgroup.relIndex_map_map_of_injective _ _ (complexRepresentation_injective b),
    complexIntegralClosureGroup_eq]

def ComplexThin (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) : Prop :=
  Γ ≤ latticeStabilizer M ∧ Infinite Γ ∧ Γ.relIndex (complexIntegralClosureGroup b Γ M) = 0

def ComplexArithmetic (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M : Submodule ℤ V) : Prop :=
  Γ ≤ latticeStabilizer M ∧ Infinite Γ ∧ Γ.relIndex (complexIntegralClosureGroup b Γ M) ≠ 0

theorem complexThin_iff_thin (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) : ComplexThin b Γ M ↔ Thin b Γ M := by
  unfold ComplexThin Thin
  rw [complexIntegralClosureGroup_eq]

theorem complexArithmetic_iff_arithmetic (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    ComplexArithmetic b Γ M ↔ Arithmetic b Γ M := by
  unfold ComplexArithmetic Arithmetic
  rw [complexIntegralClosureGroup_eq]

theorem complexThin_lattice_iff (b : Module.Basis n ℝ V) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    ComplexThin b Γ M ↔ ComplexThin b Γ N := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact thin_lattice_iff b Γ M N hM hN hspan hΓM hΓN

theorem complexThin_finiteIndex_iff (b : Module.Basis n ℝ V)
    (Δ Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V)
    (hΔΓ : Δ ≤ Γ) (hindex : Δ.relIndex Γ ≠ 0) (hΓ : Γ ≤ latticeStabilizer M) :
    ComplexThin b Δ M ↔ ComplexThin b Γ M := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact thin_finiteIndex_iff b Δ Γ M hΔΓ hindex hΓ

theorem complexArithmetic_lattice_iff (b : Module.Basis n ℝ V)
    (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M N : Submodule ℤ V) (hM : M.FG) (hN : N.FG)
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    ComplexArithmetic b Γ M ↔ ComplexArithmetic b Γ N := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact arithmetic_lattice_iff b Γ M N hM hN hspan hΓM hΓN

theorem complexArithmetic_finiteIndex_iff (b : Module.Basis n ℝ V)
    (Δ Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V)
    (hΔΓ : Δ ≤ Γ) (hindex : Δ.relIndex Γ ≠ 0) (hΓ : Γ ≤ latticeStabilizer M) :
    ComplexArithmetic b Δ M ↔ ComplexArithmetic b Γ M := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact arithmetic_finiteIndex_iff b Δ Γ M hΔΓ hindex hΓ

theorem complexThin_conjugate (b : Module.Basis n ℝ V) (c : Module.Basis m ℝ W)
    (e : V ≃ₗ[ℝ] W) (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    ComplexThin b Γ M ↔ ComplexThin c (Γ.map (HGM.linearAutConj e).toMonoidHom)
      (transportedLattice e M) := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact thin_conjugate_basis b c e Γ M

theorem complexArithmetic_conjugate (b : Module.Basis n ℝ V) (c : Module.Basis m ℝ W)
    (e : V ≃ₗ[ℝ] W) (Γ : Subgroup (V ≃ₗ[ℝ] V)) (M : Submodule ℤ V) :
    ComplexArithmetic b Γ M ↔ ComplexArithmetic c (Γ.map (HGM.linearAutConj e).toMonoidHom)
      (transportedLattice e M) := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact arithmetic_conjugate_basis b c e Γ M

theorem complex_pair_thin_iff_signed (b : Module.Basis n ℝ V) (A B : V ≃ₗ[ℝ] V)
    (M : Submodule ℤ V) (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    ComplexThin b (Subgroup.closure {A,B}) M ↔ ComplexThin b
      (Subgroup.closure {LinearEquiv.neg ℝ * A, LinearEquiv.neg ℝ * B}) M := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact pair_thin_iff_signed b A B M hA hB

theorem complex_pair_thin_iff_sign_adjoined (b : Module.Basis n ℝ V)
    (A B : V ≃ₗ[ℝ] V) (M : Submodule ℤ V)
    (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    ComplexThin b (Subgroup.closure {A,B}) M ↔
      ComplexThin b (Subgroup.closure {A,B,LinearEquiv.neg ℝ}) M := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact pair_thin_iff_sign_adjoined b A B M hA hB

theorem complex_pair_arithmetic_iff_signed (b : Module.Basis n ℝ V) (A B : V ≃ₗ[ℝ] V)
    (M : Submodule ℤ V) (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    ComplexArithmetic b (Subgroup.closure {A,B}) M ↔ ComplexArithmetic b
      (Subgroup.closure {LinearEquiv.neg ℝ * A, LinearEquiv.neg ℝ * B}) M := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact pair_arithmetic_iff_signed b A B M hA hB

theorem complex_pair_arithmetic_iff_sign_adjoined (b : Module.Basis n ℝ V)
    (A B : V ≃ₗ[ℝ] V) (M : Submodule ℤ V)
    (hA : A ∈ latticeStabilizer M) (hB : B ∈ latticeStabilizer M) :
    ComplexArithmetic b (Subgroup.closure {A,B}) M ↔
      ComplexArithmetic b (Subgroup.closure {A,B,LinearEquiv.neg ℝ}) M := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact pair_arithmetic_iff_sign_adjoined b A B M hA hB

section RationalSpan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance rationalModuleComplexRealPoints : Module ℚ E := rationalModule E

theorem complexThin_full_lattice_iff (b : Module.Basis n ℝ E)
    (Γ : Subgroup (E ≃ₗ[ℝ] E)) (M N : Submodule ℤ E)
    [DiscreteTopology M] [DiscreteTopology N] [IsZLattice ℝ M] [IsZLattice ℝ N]
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    ComplexThin b Γ M ↔ ComplexThin b Γ N := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact thin_full_lattice_iff b Γ M N hspan hΓM hΓN

theorem complexArithmetic_full_lattice_iff (b : Module.Basis n ℝ E)
    (Γ : Subgroup (E ≃ₗ[ℝ] E)) (M N : Submodule ℤ E)
    [DiscreteTopology M] [DiscreteTopology N] [IsZLattice ℝ M] [IsZLattice ℝ N]
    (hspan : rationalSpan M = rationalSpan N)
    (hΓM : Γ ≤ latticeStabilizer M) (hΓN : Γ ≤ latticeStabilizer N) :
    ComplexArithmetic b Γ M ↔ ComplexArithmetic b Γ N := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact arithmetic_full_lattice_iff b Γ M N hspan hΓM hΓN

theorem complexThin_rationalSpanAut_conjugate (b : Module.Basis n ℝ E)
    (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (Γ : Subgroup (E ≃ₗ[ℝ] E)) :
    ComplexThin b Γ M ↔ ComplexThin b
      (Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom)
      (transportedLattice (rationalAutExtension M f) M) := by
  rw [complexThin_iff_thin, complexThin_iff_thin]
  exact thin_rationalSpanAut_conjugate M b f Γ

theorem complexArithmetic_rationalSpanAut_conjugate (b : Module.Basis n ℝ E)
    (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (Γ : Subgroup (E ≃ₗ[ℝ] E)) :
    ComplexArithmetic b Γ M ↔ ComplexArithmetic b
      (Γ.map (HGM.linearAutConj (rationalAutExtension M f)).toMonoidHom)
      (transportedLattice (rationalAutExtension M f) M) := by
  rw [complexArithmetic_iff_arithmetic, complexArithmetic_iff_arithmetic]
  exact arithmetic_rationalSpanAut_conjugate M b f Γ

end RationalSpan

end HGM.Core.Lattices
