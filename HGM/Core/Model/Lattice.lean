import HGM.Core.Lattices.Arithmetic
import HGM.Core.LinearAlgebra.Jordan
import HGM.Core.LinearAlgebra.RationalPositivePlane
import HGM.Core.Model.FormArithmetic
import HGM.Core.Model.Topology
import Mathlib.Topology.Instances.Rat
import Mathlib.RingTheory.Finiteness.Basic

/-! # The actual integer sequence lattice

The lattice is defined by pointwise integer values. Its finite generation and
full rational span are derived from the actual initial-value coordinates.
-/

noncomputable section

open LinearMap (BilinForm)
open Polynomial Submodule

namespace HGM

/-- The standard lattice in a finite rational coordinate space. -/
def integerCoordinateLattice (ι : Type*) [Fintype ι] : Submodule ℤ (ι → ℚ) where
  carrier := {v | ∀ i, ∃ z : ℤ, (z : ℚ) = v i}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro v w hv hw i
    obtain ⟨a, ha⟩ := hv i
    obtain ⟨b, hb⟩ := hw i
    exact ⟨a+b, by simp [ha, hb]⟩
  smul_mem' := by
    intro n v hv i
    obtain ⟨a, ha⟩ := hv i
    refine ⟨n*a, ?_⟩
    simp only [Int.cast_mul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℚ,
      smul_eq_mul, ha]

@[simp] theorem mem_integerCoordinateLattice {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    v ∈ integerCoordinateLattice ι ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = v i := Iff.rfl

theorem integerCoordinateLattice_eq_span (ι : Type*) [Fintype ι] :
    integerCoordinateLattice ι = Submodule.span ℤ (Set.range (Pi.basisFun ℚ ι)) := by
  classical
  apply le_antisymm
  · intro v hv
    choose z hz using hv
    have hsum : v = ∑ i, z i • (Pi.basisFun ℚ ι i) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply,
        Pi.single_apply, smul_ite, smul_zero]
      simp [← Int.cast_smul_eq_zsmul ℚ, hz]
    rw [hsum]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩ j
    by_cases hij : i = j
    · exact ⟨1, by simp [Pi.basisFun_apply, hij]⟩
    · exact ⟨0, by simp [Pi.basisFun_apply, Ne.symm hij]⟩

theorem integerCoordinateLattice_fg (ι : Type*) [Fintype ι] :
    (integerCoordinateLattice ι).FG := by
  rw [integerCoordinateLattice_eq_span]
  exact Submodule.fg_span (Set.finite_range _)

theorem integerCoordinateLattice_span (ι : Type*) [Fintype ι] :
    Submodule.span ℚ (integerCoordinateLattice ι : Set (ι → ℚ)) = ⊤ := by
  rw [integerCoordinateLattice_eq_span, Submodule.span_span_of_tower]
  exact (Pi.basisFun ℚ ι).span_eq

namespace Triple

/-- The manuscript's canonical integer lattice, inside its actual rational
recurrence space. -/
def integralStates (T : HGM.Triple) : Submodule ℤ T.rationalStates where
  carrier := {a | T.IntegralSequence (a : T.ModelSpace)}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨i, hi⟩ := ha n
    obtain ⟨j, hj⟩ := hb n
    exact ⟨i+j, by simpa only [Int.cast_add] using congrArg₂ (· + ·) hi hj⟩
  smul_mem' := by
    intro i a ha n
    obtain ⟨j, hj⟩ := ha n
    refine ⟨i*j, ?_⟩
    change ((i*j : ℤ) : ℝ) = i • (a : T.ModelSpace) n
    simp only [Int.cast_mul, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, hj]

@[simp] theorem mem_integralStates (T : HGM.Triple) (a : T.rationalStates) :
    a ∈ T.integralStates ↔ T.IntegralSequence (a : T.ModelSpace) := Iff.rfl

/-- The pointwise integer lattice is exactly the preimage of integer initial
coordinates. -/
theorem integralStates_eq_comap (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.integralStates = (integerCoordinateLattice (Fin T.d)).comap
      (T.rationalInitial.restrictScalars ℤ) := by
  ext a
  rw [mem_integralStates, T.integral_iff_initial Q hQ]
  change (∀ i : Fin T.d, ∃ z : ℤ, (z : ℝ) = (a : T.ModelSpace) i) ↔
    (∀ i : Fin T.d, ∃ z : ℤ, (z : ℚ) = T.rationalInitial a i)
  constructor
  · intro ha i
    obtain ⟨z, hz⟩ := ha i
    refine ⟨z, ?_⟩
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_intCast, T.rationalInitial_cast] using hz
  · intro ha i
    obtain ⟨z, hz⟩ := ha i
    refine ⟨z, ?_⟩
    have he := congrArg (fun q : ℚ => (q : ℝ)) hz
    simpa only [Rat.cast_intCast, T.rationalInitial_cast] using he

lemma intPolynomial_map_rat_real (Q : ℤ[X]) :
    (Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) = Q.map (Int.castRingHom ℝ) := by
  rw [Polynomial.map_map]
  congr 1

/-- Finite generation of the actual pointwise integer sequence lattice. -/
theorem integralStates_fg (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : T.integralStates.FG := by
  have hQr : (Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) = T.q.poly := by
    rw [intPolynomial_map_rat_real, hQ]
  let E := T.rationalInitialEquiv (Q.map (Int.castRingHom ℚ)) hQr
  have heq : T.integralStates =
      (integerCoordinateLattice (Fin T.d)).map (E.symm.restrictScalars ℤ).toLinearMap := by
    rw [T.integralStates_eq_comap Q hQ]
    ext a
    constructor
    · intro ha
      exact ⟨E a, ha, E.symm_apply_apply a⟩
    · rintro ⟨v, hv, rfl⟩
      change E (E.symm v) ∈ integerCoordinateLattice (Fin T.d)
      rw [E.apply_symm_apply]
      exact hv
  rw [heq]
  exact (integerCoordinateLattice_fg _).map _

/-- The actual integer sequence lattice spans the whole rational recurrence
space. -/
theorem integralStates_span (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Submodule.span ℚ (T.integralStates : Set T.rationalStates) = ⊤ := by
  have hQr : (Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) = T.q.poly := by
    rw [intPolynomial_map_rat_real, hQ]
  let E := T.rationalInitialEquiv (Q.map (Int.castRingHom ℚ)) hQr
  have hgen (i : Fin T.d) : E.symm (Pi.basisFun ℚ (Fin T.d) i) ∈ T.integralStates := by
    rw [T.integralStates_eq_comap Q hQ]
    change E (E.symm (Pi.basisFun ℚ (Fin T.d) i)) ∈ integerCoordinateLattice (Fin T.d)
    rw [E.apply_symm_apply]
    rw [integerCoordinateLattice_eq_span]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hsp := ((Pi.basisFun ℚ (Fin T.d)).map E.symm).span_eq
  apply top_unique
  rw [← hsp]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact hgen i

/-- The canonical rational states are dense for the actual finite-dimensional
real topology, since rational initial coordinates are dense in real coordinates. -/
theorem rationalStates_dense (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    DenseRange (fun a : T.rationalStates => (a : T.ModelSpace)) := by
  let E := T.rationalInitialEquiv Q hQ
  let castCoords : (Fin T.d → ℚ) → (Fin T.d → ℝ) := fun v i => (v i : ℝ)
  have hc : DenseRange castCoords := by
    exact DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hd : DenseRange (T.modelCoordinates.symm ∘ castCoords) :=
    T.modelCoordinates.symm.surjective.denseRange.comp hc
      T.modelCoordinates.symm.toLinearMap.continuous_of_finiteDimensional
  have hcomp (v : Fin T.d → ℚ) :
      (E.symm v : T.ModelSpace) = T.modelCoordinates.symm (castCoords v) := by
    apply T.modelCoordinates.injective
    rw [T.modelCoordinates.apply_symm_apply]
    ext i
    rw [T.modelCoordinates_apply, ← T.rationalInitial_cast]
    change ((E (E.symm v) i : ℚ) : ℝ) = (v i : ℝ)
    rw [E.apply_symm_apply]
  apply DenseRange.of_comp (g := E.symm)
  convert hd using 1
  funext v
  exact hcomp v

/-- The actual real model group generated by `A,B`. -/
def modelGeneratedGroup (T : HGM.Triple) : Subgroup (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) :=
  Subgroup.closure ({T.system.A, T.system.B} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace))

/-- Restriction of an actual model group element to the canonical rational
structure. Rational invariance is derived from the actual sequence operations. -/
def restrictModelRational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (g : T.modelGeneratedGroup) :
    T.rationalStates ≃ₗ[ℚ] T.rationalStates where
  toFun a := ⟨g.val a, T.modelGroup_preserves_rational P Q hP hQ g.val g.property a.property⟩
  invFun a := ⟨g.val.symm a, T.modelGroup_preserves_rational P Q hP hQ g.val⁻¹
    (T.modelGeneratedGroup.inv_mem g.property) a.property⟩
  left_inv a := Subtype.ext (g.val.symm_apply_apply a)
  right_inv a := Subtype.ext (g.val.apply_symm_apply a)
  map_add' a b := Subtype.ext (g.val.map_add a b)
  map_smul' r a := by
    apply Subtype.ext
    change g.val ((r : ℝ) • (a : T.ModelSpace)) = (r : ℝ) • g.val a
    exact g.val.map_smul (r : ℝ) a

@[simp] theorem restrictModelRational_apply (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.modelGeneratedGroup) (a : T.rationalStates) :
    (T.restrictModelRational P Q hP hQ g a : T.ModelSpace) = g.val a := rfl

/-- Restriction is a group homomorphism. -/
def rationalModelHom (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.modelGeneratedGroup →* (T.rationalStates ≃ₗ[ℚ] T.rationalStates) where
  toFun := T.restrictModelRational P Q hP hQ
  map_one' := by ext a; rfl
  map_mul' g h := by ext a; rfl

/-- Restriction loses no group element because the rational states span the
whole real recurrence space. -/
theorem rationalModelHom_injective (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Function.Injective (T.rationalModelHom P Q hP hQ) := by
  intro g h hgh
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  let L : T.ModelSpace →ₗ[ℝ] T.ModelSpace := g.val.toLinearMap - h.val.toLinearMap
  have hker : Submodule.span ℝ (Set.range (fun a : T.rationalStates => (a : T.ModelSpace))) ≤
      L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have he := congrArg (fun f : T.rationalStates ≃ₗ[ℚ] T.rationalStates =>
      (f a : T.ModelSpace)) hgh
    change g.val a = h.val a at he
    change g.val a - h.val a = 0
    exact sub_eq_zero.mpr he
  rw [T.rationalStates_span_real P Q hP hQ] at hker
  have hz := hker (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ T.ModelSpace))
  change g.val x - h.val x = 0 at hz
  exact sub_eq_zero.mp hz

/-- Natural powers of the rational restriction agree with the actual real
operator on every rational state. -/
theorem rationalModelHom_pow_apply (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.modelGeneratedGroup) (n : ℕ) (a : T.rationalStates) :
    (((T.rationalModelHom P Q hP hQ g).toLinearMap ^ n) a : T.ModelSpace) =
      (g.val.toLinearMap ^ n) (a : T.ModelSpace) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply]
    change g.val ((((T.rationalModelHom P Q hP hQ g).toLinearMap ^ n) a : T.rationalStates) :
      T.ModelSpace) = g.val ((g.val.toLinearMap ^ n) (a : T.ModelSpace))
    rw [ih]

/-- Polynomial evaluation commutes with rational restriction and real scalar
extension on the literal sequence states. -/
theorem rationalModelHom_aeval_apply (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.modelGeneratedGroup) (p : ℚ[X]) (a : T.rationalStates) :
    (((Polynomial.aeval (T.rationalModelHom P Q hP hQ g).toLinearMap p) a : T.rationalStates) :
      T.ModelSpace) =
      (Polynomial.aeval g.val.toLinearMap (p.map (Rat.castHom ℝ))) (a : T.ModelSpace) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.map_add, map_add, LinearMap.add_apply, Submodule.coe_add] using
      congrArg₂ (· + ·) hp hq
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial,
      Module.End.mul_apply, Module.algebraMap_end_apply]
    change (r : ℝ) • ((((T.rationalModelHom P Q hP hQ g).toLinearMap ^ n) a : T.rationalStates) :
      T.ModelSpace) = (r : ℝ) • ((g.val.toLinearMap ^ n) (a : T.ModelSpace))
    rw [T.rationalModelHom_pow_apply P Q hP hQ g n a]

/-- Semisimplicity of the rational restriction implies semisimplicity of the
actual real operator, using a mapped separable annihilating polynomial. -/
theorem rationalModelHom_semisimple_real (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.modelGeneratedGroup)
    (hs : Module.End.IsSemisimple (T.rationalModelHom P Q hP hQ g).toLinearMap) :
    Module.End.IsSemisimple g.val.toLinearMap := by
  let f := (T.rationalModelHom P Q hP hQ g).toLinearMap
  let p := minpoly ℚ f
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree
  have hpr : (p.map (Rat.castHom ℝ)).Separable := hp.map
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hpr.squarefree
  apply LinearMap.ext
  intro x
  have hker : Submodule.span ℝ (Set.range (fun a : T.rationalStates => (a : T.ModelSpace))) ≤
      (Polynomial.aeval g.val.toLinearMap (p.map (Rat.castHom ℝ))).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change (Polynomial.aeval g.val.toLinearMap (p.map (Rat.castHom ℝ))) (a : T.ModelSpace) = 0
    rw [← T.rationalModelHom_aeval_apply P Q hP hQ g p a]
    change ((Polynomial.aeval f (minpoly ℚ f)) a : T.ModelSpace) = 0
    have he : Polynomial.aeval f (minpoly ℚ f) = 0 := minpoly.aeval ℚ f
    simpa only [LinearMap.zero_apply, Submodule.coe_zero] using
      congrArg (fun L : Module.End ℚ T.rationalStates => (L a : T.ModelSpace)) he
  rw [T.rationalStates_span_real P Q hP hQ] at hker
  exact hker (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ T.ModelSpace))

/-- All actual model group elements preserve the canonical invariant form. -/
theorem modelGeneratedGroup_preserves_omega (T : HGM.Triple)
    (g : T.modelGeneratedGroup) (a b : T.ModelSpace) :
    T.omegaForm (g.val a) (g.val b) = T.omegaForm a b := by
  have hp (f : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
      (hf : f ∈ Subgroup.closure ({T.system.A, T.system.B} :
        Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace))) :
      ∀ x y, T.omegaForm (f x) (f y) = T.omegaForm x y := by
    induction hf using Subgroup.closure_induction with
    | mem f hf =>
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact T.omegaForm_A
      · rw [Set.mem_singleton_iff.mp hf]
        exact T.omegaForm_B
    | one => intro x y; rfl
    | mul f h hf hh ihf ihh =>
      intro x y
      change T.omegaForm (f (h x)) (f (h y)) = _
      rw [ihf, ihh]
    | inv f hf ih =>
      intro x y
      simpa using (ih (f.symm x) (f.symm y)).symm
  exact hp g.val g.property a b

/-- The descended invariant form for integer defects. -/
def integralOmegaForm (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : BilinForm ℚ T.rationalStates :=
  T.rationalOmegaForm (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)

@[simp] theorem integralOmegaForm_cast (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (a b : T.rationalStates) :
    (T.integralOmegaForm P Q hP hQ a b : ℝ) = T.omegaForm a b :=
  T.rationalOmegaForm_cast _ _ _ _ a b

/-- The actual integral model representation into integral form isometries. -/
def integralModelHom (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.modelGeneratedGroup →* integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates :=
  (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).codRestrict _ (by
      intro g
      refine ⟨?_, ?_⟩
      · intro a b
        apply Rat.cast_injective (α := ℝ)
        rw [T.integralOmegaForm_cast, T.integralOmegaForm_cast]
        exact T.modelGeneratedGroup_preserves_omega g a b
      · intro a
        constructor
        · intro ha
          have hi := T.modelGroup_preserves_integral P Q hP hQ g.val⁻¹
            (T.modelGeneratedGroup.inv_mem g.property) ha
          change T.IntegralSequence (g.val.symm (g.val (a : T.ModelSpace))) at hi
          simpa using hi
        · exact T.modelGroup_preserves_integral P Q hP hQ g.val g.property)

theorem integralModelHom_injective (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Function.Injective (T.integralModelHom P Q hP hQ) := by
  intro g h hgh
  apply T.rationalModelHom_injective _ _
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)
  exact congrArg Subtype.val hgh

/-- Proposition `prop:index`(a), instantiated on the literal sequence model and
its full pointwise integer lattice. The source hypothesis is absence of ℤ² in
the actual real generated group. -/
theorem model_symplectic_integral_index_eq_zero (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Even T.d) (hdim : 4 ≤ T.d)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f) :
    (T.integralModelHom P Q hP hQ).range.index = 0 := by
  let Ω := T.integralOmegaForm P Q hP hQ
  let ρ := T.integralModelHom P Q hP hQ
  let E : T.modelGeneratedGroup ≃* ρ.range := MonoidHom.ofInjective (T.integralModelHom_injective P Q hP hQ)
  have hdimR : 4 ≤ Module.finrank ℚ T.rationalStates := by
    rw [T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real Q).trans hQ)]
    exact hdim
  apply HGM.symplectic_integral_index_eq_zero Ω
    (T.rationalOmegaForm_alternating _ _ _ _ hd)
    (T.rationalOmegaForm_nondegenerate _ _ _ _) hdimR
    T.integralStates (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
    ρ.range
  intro f hf
  exact hno (E.symm.toMonoidHom.comp f) (E.symm.injective.comp hf)

/-- The orthogonal index obstruction on the literal sequence lattice, once
one nonzero rational isotropic vector has been constructed. The general
non-semisimple or Meyer inputs can be connected at this interface. -/
theorem model_orthogonal_integral_index_eq_zero_of_isotropic
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d) (hdim : 4 ≤ T.d)
    (u : T.rationalStates) (hu : u ≠ 0) (hiso : T.integralOmegaForm P Q hP hQ u u = 0)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f) :
    (T.integralModelHom P Q hP hQ).range.index = 0 := by
  let Ω := T.integralOmegaForm P Q hP hQ
  let ρ := T.integralModelHom P Q hP hQ
  let E : T.modelGeneratedGroup ≃* ρ.range := MonoidHom.ofInjective (T.integralModelHom_injective P Q hP hQ)
  have hdimR : 4 ≤ Module.finrank ℚ T.rationalStates := by
    rw [T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real Q).trans hQ)]
    exact hdim
  by_contra hi
  obtain ⟨f, hf⟩ := HGM.orthogonal_finiteIndex_contains_zTwo Ω
    (T.rationalOmegaForm_symmetric _ _ _ _ hd) (T.rationalOmegaForm_nondegenerate _ _ _ _)
    hdimR T.integralStates (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
    u hu hiso ρ.range hi
  exact hno (E.symm.toMonoidHom.comp f) (E.symm.injective.comp hf)

/-- Proposition `prop:index`(b) on the actual model: a genuinely
nonsemisimple real model isometry supplies rational isotropy through the
checked BackgroundJordan theorem. -/
theorem model_orthogonal_integral_index_eq_zero_of_nonsemisimple
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d) (hdim : 4 ≤ T.d)
    (g : T.modelGeneratedGroup) (hns : ¬ Module.End.IsSemisimple g.val.toLinearMap)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f) :
    (T.integralModelHom P Q hP hQ).range.index = 0 := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (intPolynomial_map_rat_real Q).trans hQ
  let f := T.rationalModelHom Pq Qq hPq hQq g
  have hnf : ¬ Module.End.IsSemisimple f.toLinearMap := by
    intro hf
    exact hns (T.rationalModelHom_semisimple_real Pq Qq hPq hQq g hf)
  have hisom : ∀ a b, T.integralOmegaForm P Q hP hQ (f a) (f b) =
      T.integralOmegaForm P Q hP hQ a b :=
    (T.integralModelHom P Q hP hQ g).property.1
  obtain ⟨u, hu, hiso⟩ := HGM.Core.Jordan.nonsemisimple_isometry_isotropic
    (T.integralOmegaForm P Q hP hQ) (T.rationalOmegaForm_symmetric Pq Qq hPq hQq hd)
    f hisom hnf
  exact T.model_orthogonal_integral_index_eq_zero_of_isotropic P Q hP hQ hd hdim u hu hiso hno

/-- The same canonical obstruction accepts nonsemisimplicity after scalar
extension, in particular the complexification used in the manuscript. -/
theorem model_orthogonal_integral_index_eq_zero_of_baseChange_nonsemisimple
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d) (hdim : 4 ≤ T.d)
    (g : T.modelGeneratedGroup) (L : Type*) [Field L] [Algebra ℝ L]
    (hns : ¬ Module.End.IsSemisimple (g.val.toLinearMap.baseChange L))
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f) :
    (T.integralModelHom P Q hP hQ).range.index = 0 := by
  apply T.model_orthogonal_integral_index_eq_zero_of_nonsemisimple P Q hP hQ hd hdim g ?_ hno
  intro hs
  exact hns (HGM.Core.Jordan.isSemisimple_baseChange L g.val.toLinearMap hs)

/-- The negative normalization of the actual descended form is nondegenerate. -/
theorem rationalOrthogonalForm_nondegenerate (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalOrthogonalForm P Q hP hQ).Nondegenerate := by
  have hnd := T.rationalOmegaForm_nondegenerate P Q hP hQ
  constructor
  · intro a ha
    apply hnd.1 a
    intro b
    have he := ha b
    change -T.rationalOmegaForm P Q hP hQ a b = 0 at he
    exact neg_eq_zero.mp he
  · intro b hb
    apply hnd.2 b
    intro a
    have he := hb a
    change -T.rationalOmegaForm P Q hP hQ a b = 0 at he
    exact neg_eq_zero.mp he

/-- Signature with at least two positive directions gives an actual positive
rational plane for the canonical orthogonal form. -/
theorem rationalOrthogonal_positive_plane (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (hd : Odd T.d)
    (hindex : 2 ≤ HGM.realPositiveIndex T.orthogonalForm) :
    ∃ R : Submodule ℚ T.rationalStates, 2 ≤ Module.finrank ℚ R ∧
      ∀ x ∈ R, x ≠ 0 → 0 < T.rationalOrthogonalForm P Q hP hQ x x := by
  have hsym : (T.rationalOrthogonalForm P Q hP hQ).IsSymm :=
    (T.rationalOmegaForm_symmetric P Q hP hQ hd).neg
  exact HGM.rational_positive_plane_of_positiveIndex_ge_two T.orthogonalForm
    (T.rationalOrthogonalForm P Q hP hQ) hsym
    (fun a : T.rationalStates => (a : T.ModelSpace)) (T.rationalStates_dense Q hQ)
    (T.rationalOrthogonalForm_cast P Q hP hQ) hindex

/-- Lemma `lem:eichler`(b) on the literal canonical sequence space and integer
lattice. Numerical positive index is descended by the proved density argument.
The nonzero rational isotropic vector is the separate Meyer/nonsemisimple input. -/
theorem model_orthogonal_orbit_index_eq_zero (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d)
    (hindex : 2 ≤ HGM.realPositiveIndex T.orthogonalForm)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.rationalOrthogonalForm (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) u u = 0)
    (e : T.rationalStates)
    (H : Subgroup (HGM.integralFormGroup
      (T.rationalOrthogonalForm (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)) T.integralStates))
    (hpositive : ∀ g ∈ H, 0 < T.orthogonalForm (e : T.ModelSpace) (g.val e : T.ModelSpace)) :
    H.index = 0 := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (intPolynomial_map_rat_real Q).trans hQ
  let q := T.rationalOrthogonalForm Pq Qq hPq hQq
  have hsym : q.IsSymm := (T.rationalOmegaForm_symmetric Pq Qq hPq hQq hd).neg
  obtain ⟨R, hRdim, hRpos⟩ := T.rationalOrthogonal_positive_plane Pq Qq hPq hQq hd hindex
  apply HGM.orthogonal_index_eq_zero_of_positive_plane q hsym
    (T.rationalOrthogonalForm_nondegenerate Pq Qq hPq hQq)
    T.integralStates (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
    u hu hiso R hRdim hRpos e H
  intro g hg
  have hp := hpositive g hg
  rw [← T.rationalOrthogonalForm_cast Pq Qq hPq hQq e (g.val e)] at hp
  exact_mod_cast hp

end Triple
end HGM
