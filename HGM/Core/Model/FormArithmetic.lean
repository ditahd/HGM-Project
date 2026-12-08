import HGM.Core.Model.Form
import HGM.Core.Model.Arithmetic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rationality of the actual canonical invariant form

Rational valued recurrence states form a vector space of dimension at most `d`.
A real cyclic basis consisting of rational states is therefore a rational basis
of this space as well. This supplies the descent omitted by an orbit-only
rationality assertion.
-/

noncomputable section
open Polynomial Submodule

namespace HGM.Triple

/-- The rational structure inside the real recurrence space. -/
def rationalStates (T : HGM.Triple) : Submodule ℚ T.ModelSpace where
  carrier := {a | T.RationalSequence a}
  zero_mem' := fun n => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨r, hr⟩ := ha n
    obtain ⟨s, hs⟩ := hb n
    refine ⟨r+s, ?_⟩
    simpa only [Rat.cast_add] using congrArg₂ (· + ·) hr hs
  smul_mem' := by
    intro r a ha n
    obtain ⟨s, hs⟩ := ha n
    refine ⟨r*s, ?_⟩
    change ((r*s : ℚ) : ℝ) = (r : ℝ) * a n
    rw [Rat.cast_mul, hs]

/-- Rational initial coordinates, using the uniqueness of rational casts. -/
def rationalInitial (T : HGM.Triple) : T.rationalStates →ₗ[ℚ] (Fin T.d → ℚ) where
  toFun a i := Classical.choose (a.property i)
  map_add' a b := by
    ext i
    apply Rat.cast_injective (α := ℝ)
    simp only [Pi.add_apply, Rat.cast_add]
    rw [Classical.choose_spec ((a+b).property i), Classical.choose_spec (a.property i),
      Classical.choose_spec (b.property i)]
    rfl
  map_smul' r a := by
    ext i
    apply Rat.cast_injective (α := ℝ)
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
    rw [Classical.choose_spec ((r • a).property i), Classical.choose_spec (a.property i)]
    rfl

@[simp] theorem rationalInitial_cast (T : HGM.Triple) (a : T.rationalStates) (i : Fin T.d) :
    (T.rationalInitial a i : ℝ) = (a : T.ModelSpace) i :=
  Classical.choose_spec (a.property i)

theorem rationalInitial_injective (T : HGM.Triple) : Function.Injective T.rationalInitial := by
  intro a b hab
  apply Subtype.ext
  apply T.modelInitialEquiv.injective
  ext i
  simp only [modelInitialEquiv, Sequence.initialEquiv_apply]
  rw [← T.rationalInitial_cast a i, ← T.rationalInitial_cast b i, hab]

instance rationalStatesFiniteDimensional (T : HGM.Triple) :
    FiniteDimensional ℚ T.rationalStates :=
  FiniteDimensional.of_injective T.rationalInitial T.rationalInitial_injective

theorem rationalStates_finrank_le (T : HGM.Triple) :
    Module.finrank ℚ T.rationalStates ≤ T.d := by
  simpa using T.rationalInitial.finrank_le_finrank_of_injective T.rationalInitial_injective

/-- Rational initial coordinates are onto when the denominator is rational. -/
theorem rationalInitial_surjective (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : Function.Surjective T.rationalInitial := by
  intro v
  let a := T.modelInitialEquiv.symm (fun i => (v i : ℝ))
  have hai (i : Fin T.d) : a i = (v i : ℝ) := by
    have hh := congrFun (T.modelInitialEquiv.apply_symm_apply (fun i => (v i : ℝ))) i
    simpa only [modelInitialEquiv, Sequence.initialEquiv_apply] using hh
  have ha : T.RationalSequence a :=
    (T.rational_iff_initial Q hQ a).mpr (fun i => ⟨v i, (hai i).symm⟩)
  refine ⟨⟨a, ha⟩, ?_⟩
  ext i
  apply Rat.cast_injective (α := ℝ)
  rw [T.rationalInitial_cast, hai]

/-- The rational coordinate isomorphism of the literal canonical model. -/
def rationalInitialEquiv (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.rationalStates ≃ₗ[ℚ] (Fin T.d → ℚ) :=
  LinearEquiv.ofBijective T.rationalInitial
    ⟨T.rationalInitial_injective, T.rationalInitial_surjective Q hQ⟩

theorem rationalStates_finrank (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : Module.finrank ℚ T.rationalStates = T.d := by
  rw [(T.rationalInitialEquiv Q hQ).finrank_eq, Module.finrank_fin_fun]

theorem rational_A_orbit (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (n : ℤ) :
    T.RationalSequence ((T.system.A ^ n) T.e) := by
  apply T.modelGroup_preserves_rational P Q hP hQ (T.system.A ^ n)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) n) (T.e_rational P Q hP hQ)

theorem rationalOrbit_smul (T : HGM.Triple) (r : ℚ) (p : ℤ →₀ ℚ) :
    T.system.rationalOrbit (r • p) = (r : ℝ) • T.system.rationalOrbit p := by
  have hc : T.system.castRationalLaurent (r • p) =
      (r : ℝ) • T.system.castRationalLaurent p := by
    ext n
    simp [HGM.RankOneSystem.castRationalLaurent, Rat.cast_mul]
  rw [HGM.RankOneSystem.rationalOrbit, hc, map_smul]
  rfl

/-- Every pointwise rational state is a rational linear combination of the
canonical cyclic orbit, with no extra cyclicity hypothesis. -/
theorem rationalSequence_eq_rationalOrbit (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.ModelSpace)
    (ha : T.RationalSequence a) : ∃ p : ℤ →₀ ℚ, T.system.rationalOrbit p = a := by
  let s : Set T.ModelSpace := Set.range (fun n : ℕ => (T.system.A.toLinearMap ^ n) T.e)
  have hs : span ℝ s = ⊤ := T.model_cyclic_A_B.1
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  rw [hs, finrank_top, T.model_finrank] at hex
  obtain ⟨f, hfmem, hfspan, hfli⟩ := hex
  have hfrat (i : Fin T.d) : T.RationalSequence (f i) := by
    obtain ⟨n, hn⟩ := hfmem i
    rw [← hn]
    have hh := T.rational_A_orbit P Q hP hQ (n : ℤ)
    rw [T.system.A_zpow_nat_apply] at hh
    exact hh
  let g : Fin T.d → T.rationalStates := fun i => ⟨f i, hfrat i⟩
  have hgli : LinearIndependent ℚ g := by
    apply LinearIndependent.of_comp T.rationalStates.subtype
    exact hfli.restrict_scalars' ℚ
  have hrank : Module.finrank ℚ T.rationalStates = T.d := by
    apply le_antisymm T.rationalStates_finrank_le
    simpa using hgli.fintype_card_le_finrank
  have hgspan : span ℚ (Set.range g) = ⊤ :=
    hgli.span_eq_top_of_card_eq_finrank' (by simpa using hrank.symm)
  have hagen : (⟨a, ha⟩ : T.rationalStates) ∈ span ℚ (Set.range g) := by
    rw [hgspan]
    exact mem_top
  have hgen : ∀ (v : T.rationalStates), v ∈ span ℚ (Set.range g) →
      ∃ p : ℤ →₀ ℚ, T.system.rationalOrbit p = (v : T.ModelSpace) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      obtain ⟨n, hn⟩ := hfmem i
      refine ⟨Finsupp.single (n : ℤ) 1, ?_⟩
      rw [HGM.RankOneSystem.rationalOrbit_single]
      simp only [Rat.cast_one, one_smul]
      change (T.system.A ^ (n : ℤ)) T.e = f i
      rw [T.system.A_zpow_nat_apply]
      exact hn
    | zero => exact ⟨0, T.system.rationalOrbit_zero⟩
    | add u v hu hv ihu ihv =>
      obtain ⟨p, hp⟩ := ihu
      obtain ⟨q, hq⟩ := ihv
      exact ⟨p+q, by rw [T.system.rationalOrbit_add, hp, hq]; rfl⟩
    | smul r v hv ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨r • p, by rw [T.rationalOrbit_smul, hp]; rfl⟩

  exact hgen ⟨a, ha⟩ hagen

/-- Proposition `prop:form`: the canonical form is rational on the canonical
rational recurrence space when both defects have rational coefficients. -/
theorem omegaForm_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a b : T.ModelSpace)
    (ha : T.RationalSequence a) (hb : T.RationalSequence b) :
    ∃ r : ℚ, (r : ℝ) = T.omegaForm a b := by
  obtain ⟨p, rfl⟩ := T.rationalSequence_eq_rationalOrbit P Q hP hQ a ha
  obtain ⟨q, rfl⟩ := T.rationalSequence_eq_rationalOrbit P Q hP hQ b hb
  apply T.system.invariantForm_rational_on_orbits T.modelLaurentCyclic
  intro n
  have hh := T.rational_A_orbit P Q hP hQ n
  obtain ⟨r, hr⟩ := hh 0
  obtain ⟨s, hs⟩ := hh (-1)
  refine ⟨-(r+s), ?_⟩
  change ((-(r+s) : ℚ) : ℝ) = -(((T.system.A ^ n) T.e) 0 + ((T.system.A ^ n) T.e) (-1))
  rw [Rat.cast_neg, Rat.cast_add, hr, hs]

/-- The odd-dimensional normalization is defined over the same rational structure. -/
theorem orthogonalForm_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a b : T.ModelSpace)
    (ha : T.RationalSequence a) (hb : T.RationalSequence b) :
    ∃ r : ℚ, (r : ℝ) = T.orthogonalForm a b := by
  obtain ⟨r, hr⟩ := T.omegaForm_rational P Q hP hQ a b ha hb
  exact ⟨-r, by simpa only [Rat.cast_neg, orthogonalForm,
    HGM.RankOneSystem.orthogonalForm_apply, omegaForm] using congrArg Neg.neg hr⟩

/-- The actual invariant form descended to the canonical rational vector space. -/
def rationalOmegaForm (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    LinearMap.BilinForm ℚ T.rationalStates :=
  LinearMap.restrictScalarsRange₂ T.rationalStates.subtype T.rationalStates.subtype
    (Algebra.linearMap ℚ ℝ) Rat.cast_injective T.omegaForm
    (fun a b => T.omegaForm_rational P Q hP hQ a b a.property b.property)

@[simp] theorem rationalOmegaForm_cast (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a b : T.rationalStates) :
    (T.rationalOmegaForm P Q hP hQ a b : ℝ) = T.omegaForm a b :=
  LinearMap.restrictScalarsRange₂_apply T.rationalStates.subtype T.rationalStates.subtype
    (Algebra.linearMap ℚ ℝ) Rat.cast_injective T.omegaForm
    (fun a b => T.omegaForm_rational P Q hP hQ a b a.property b.property) a b

/-- The canonical rational structure spans the real recurrence space. -/
theorem rationalStates_span_real (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    span ℝ (Set.range (fun a : T.rationalStates => (a : T.ModelSpace))) = ⊤ := by
  apply top_unique
  rw [← T.model_cyclic_A_B.1]
  apply span_mono
  rintro v ⟨n, rfl⟩
  have hn : T.RationalSequence ((T.system.A.toLinearMap ^ n) T.e) := by
    rw [← T.system.A_zpow_nat_apply]
    exact T.rational_A_orbit P Q hP hQ n
  exact ⟨⟨_, hn⟩, rfl⟩

/-- Scalar descent preserves nondegeneracy on the full rational structure. -/
theorem rationalOmegaForm_nondegenerate (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalOmegaForm P Q hP hQ).Nondegenerate := by
  constructor
  · intro a ha
    apply Subtype.ext
    apply T.omegaForm_nondegenerate.1 a
    have hspan : span ℝ (Set.range (fun b : T.rationalStates => (b : T.ModelSpace))) ≤
        LinearMap.ker (T.omegaForm a) := by
      apply span_le.mpr
      rintro v ⟨b, rfl⟩
      change T.omegaForm a b = 0
      rw [← T.rationalOmegaForm_cast P Q hP hQ a b, ha b, Rat.cast_zero]
    rw [T.rationalStates_span_real P Q hP hQ] at hspan
    intro v
    exact hspan mem_top
  · intro b hb
    apply Subtype.ext
    apply T.omegaForm_nondegenerate.2 b
    have hspan : span ℝ (Set.range (fun a : T.rationalStates => (a : T.ModelSpace))) ≤
        LinearMap.ker (T.omegaForm.flip b) := by
      apply span_le.mpr
      rintro v ⟨a, rfl⟩
      change T.omegaForm a b = 0
      rw [← T.rationalOmegaForm_cast P Q hP hQ a b, hb a, Rat.cast_zero]
    rw [T.rationalStates_span_real P Q hP hQ] at hspan
    intro v
    exact hspan mem_top

theorem rationalOmegaForm_alternating (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (hd : Even T.d) :
    (T.rationalOmegaForm P Q hP hQ).IsAlt := by
  intro a
  apply Rat.cast_injective (α := ℝ)
  rw [T.rationalOmegaForm_cast, T.omegaForm_alternating hd, Rat.cast_zero]

theorem rationalOmegaForm_symmetric (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (hd : Odd T.d) :
    (T.rationalOmegaForm P Q hP hQ).IsSymm := by
  constructor
  intro a b
  apply Rat.cast_injective (α := ℝ)
  rw [T.rationalOmegaForm_cast, T.rationalOmegaForm_cast]
  exact (T.omegaForm_symmetric hd).eq a b

/-- The rational version of the odd-dimensional normalization `Q=-Ω`. -/
def rationalOrthogonalForm (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    LinearMap.BilinForm ℚ T.rationalStates := -T.rationalOmegaForm P Q hP hQ

@[simp] theorem rationalOrthogonalForm_cast (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a b : T.rationalStates) :
    (T.rationalOrthogonalForm P Q hP hQ a b : ℝ) = T.orthogonalForm a b := by
  change ((-T.rationalOmegaForm P Q hP hQ a b : ℚ) : ℝ) = -T.omegaForm a b
  rw [Rat.cast_neg, T.rationalOmegaForm_cast]

end HGM.Triple
