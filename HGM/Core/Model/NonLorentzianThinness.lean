import HGM.Core.Model.LorentzIndex
import HGM.Core.Model.Lattice
import HGM.Core.Model.OddDensity
import HGM.Core.Model.CompanionThinness
import HGM.Core.Reversible.SignedExtension
import HGM.Core.Reversible.SignedModelThinness

/-!
# The actual non-Lorentzian odd arithmetic obstruction

The orbit inequality and the positive-plane index obstruction are assembled
on the literal canonical rational sequence space and integer lattice. A
nonzero rational isotropic vector is the separate arithmetic input; no
thinness conclusion or isotropy existence is assumed implicitly.
-/

noncomputable section

open LinearMap Polynomial

namespace HGM.Triple

/-- The full signed-orbit pairing assertion, from actual odd positivity. -/
theorem positive_odd_signed_orbit_pairing (T : HGM.Triple)
    (hT : T.PositiveAdmissible) (ho : Odd T.d)
    (g : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) (hg : g ∈ T.signedGeneratedGroup) :
    2 ≤ T.orthogonalForm T.e (g T.e) ∧
      (T.orthogonalForm T.e (g T.e) = 2 ↔ g T.e = T.e) := by
  have hpodd : T.system.PositiveOdd := by
    rcases hT.2 with he | hod
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) he.1)
    · exact hod.2
  exact (T.normalOdd ho hpodd).pairing g hg

/-- The descended form with the manuscript's norm-two orthogonal sign. -/
def integralOrthogonalForm (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : LinearMap.BilinForm ℚ T.rationalStates :=
  T.rationalOrthogonalForm (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)

@[simp] theorem integralOrthogonalForm_cast (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (a b : T.rationalStates) :
    (T.integralOrthogonalForm P Q hP hQ a b : ℝ) = T.orthogonalForm a b :=
  T.rationalOrthogonalForm_cast _ _ _ _ a b

/-- Changing from `Ω` to `Q=-Ω` leaves the actual integral isometry group
unchanged, including its full pointwise integer lattice. -/
theorem integralOrthogonalFormGroup_eq (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates =
      HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates := by
  ext g
  change ((∀ x y, -T.integralOmegaForm P Q hP hQ (g x) (g y) =
      -T.integralOmegaForm P Q hP hQ x y) ∧ _) ↔ _
  simp only [neg_inj]
  rfl

/-- The actual distinguished sequence in the actual rational structure. -/
def rationalSeed (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : T.rationalStates :=
  ⟨T.e, T.e_rational _ _ ((intPolynomial_map_rat_real P).trans hP)
    ((intPolynomial_map_rat_real Q).trans hQ)⟩

@[simp] theorem rationalSeed_coe (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (T.rationalSeed P Q hP hQ : T.ModelSpace) = T.e := rfl

/-- The rational negative direction is the literal sequence `e-Ae`. -/
def rationalTraceVector (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : T.rationalStates := by
  refine ⟨T.e - T.system.A T.e, T.rationalStates.sub_mem ?_ ?_⟩
  · exact (T.rationalSeed P Q hP hQ).property
  · simpa only [zpow_one] using T.rational_A_orbit
      (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) 1

/-- Original odd positivity gives rational positive and negative vectors;
thus the only additional Meyer input is the actual isotropic vector. -/
theorem positive_odd_integral_form_indefinite (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 3 ≤ T.d) :
    0 < T.integralOrthogonalForm P Q hP hQ (T.rationalSeed P Q hP hQ)
      (T.rationalSeed P Q hP hQ) ∧
    T.integralOrthogonalForm P Q hP hQ (T.rationalTraceVector P Q hP hQ)
      (T.rationalTraceVector P Q hP hQ) < 0 := by
  have hδ := T.positiveAdmissible_odd_trace_strict hT ho hd
  have hsymm : T.orthogonalForm.IsSymm :=
    T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd ho)
  have hAe : T.orthogonalForm (T.system.A T.e) (T.system.A T.e) = 2 :=
    (T.system.orthogonalForm_A T.modelLaurentCyclic T.e T.e).trans
      (T.orthogonalForm_e_e ho)
  have hswap : T.orthogonalForm (T.system.A T.e) T.e = T.traceDifference := by
    rw [hsymm.eq, T.orthogonalForm_e_Ae ho]
  constructor
  · have hr : 0 < (T.integralOrthogonalForm P Q hP hQ
        (T.rationalSeed P Q hP hQ) (T.rationalSeed P Q hP hQ) : ℝ) := by
      rw [T.integralOrthogonalForm_cast, T.rationalSeed_coe, T.orthogonalForm_e_e ho]
      norm_num
    exact_mod_cast hr
  · have hr : (T.integralOrthogonalForm P Q hP hQ
        (T.rationalTraceVector P Q hP hQ) (T.rationalTraceVector P Q hP hQ) : ℝ) < 0 := by
      rw [T.integralOrthogonalForm_cast]
      change T.orthogonalForm (T.e - T.system.A T.e) (T.e - T.system.A T.e) < 0
      simp only [map_sub, LinearMap.sub_apply, T.orthogonalForm_e_e ho,
        T.orthogonalForm_e_Ae ho, hswap, hAe]
      linarith
    exact_mod_cast hr

/-- Rational symmetry, nondegeneracy, dimension, and indefiniteness, all
derived from the source hypotheses before applying rational isotropy. -/
theorem positive_odd_integral_form_data (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 4 ≤ T.d) :
    (T.integralOrthogonalForm P Q hP hQ).IsSymm ∧
      (T.integralOrthogonalForm P Q hP hQ).Nondegenerate ∧
      5 ≤ Module.finrank ℚ T.rationalStates ∧
      (∃ x : T.rationalStates, 0 < T.integralOrthogonalForm P Q hP hQ x x) ∧
      ∃ y : T.rationalStates, T.integralOrthogonalForm P Q hP hQ y y < 0 := by
  have hd5 : 5 ≤ T.d := by obtain ⟨n, hn⟩ := ho; omega
  have hdim : Module.finrank ℚ T.rationalStates = T.d :=
    T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real Q).trans hQ)
  have hsig := T.positive_odd_integral_form_indefinite P Q hP hQ hT ho (by omega)
  exact ⟨(T.rationalOmegaForm_symmetric _ _ _ _ ho).neg,
    T.rationalOrthogonalForm_nondegenerate _ _ _ _, by omega,
    ⟨T.rationalSeed P Q hP hQ, hsig.1⟩,
    ⟨T.rationalTraceVector P Q hP hQ, hsig.2⟩⟩

/-- The actual signed rational representation, restricted to integral
isometries of the norm-two form `Q=-Ω`. -/
def signedOrthogonalIntegralHom (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.signedGeneratedGroup →*
      HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates :=
  (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).codRestrict _
      (by
        intro g
        rw [T.integralOrthogonalFormGroup_eq P Q hP hQ]
        exact (T.signedIntegralHom P Q hP hQ g).property)

/-- On actual rational sequences the integral signed representation is the
original real signed operator. -/
@[simp] theorem signedOrthogonalIntegralHom_apply (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.signedGeneratedGroup) (a : T.rationalStates) :
    ((T.signedOrthogonalIntegralHom P Q hP hQ g).val a : T.ModelSpace) = g.val a := rfl

/-- The non-Lorentzian odd obstruction, applied to the literal signed group
and full integer sequence lattice. The only arithmetic existence input is
the displayed nonzero rational isotropic vector. -/
theorem signed_orthogonal_index_eq_zero_of_nonLorentzian_isotropic
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hnot : ¬ T.Lorentzian)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOrthogonalForm P Q hP hQ u u = 0) :
    (T.signedOrthogonalIntegralHom P Q hP hQ).range.index = 0 := by
  have hd3 : 3 ≤ T.d := by
    by_contra hlt
    have hd1 : T.d = 1 := by obtain ⟨k, hk⟩ := ho; omega
    have hfr : Module.finrank ℝ T.ModelSpace = 1 := T.model_finrank.trans hd1
    have he0 : T.e ≠ 0 := by
      intro h0
      have h2 := T.orthogonalForm_e_e ho
      simp [h0] at h2
    have hspan : Submodule.span ℝ ({T.e} : Set T.ModelSpace) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton he0, hfr]
    have hmem : (u : T.ModelSpace) ∈ Submodule.span ℝ ({T.e} : Set T.ModelSpace) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      exact hu (Subtype.ext hc.symm)
    have hu_iso : T.orthogonalForm (u : T.ModelSpace) (u : T.ModelSpace) = 0 := by
      rw [← T.integralOrthogonalForm_cast P Q hP hQ u u, hiso, Rat.cast_zero]
    simp only [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul,
      T.orthogonalForm_e_e ho] at hu_iso
    have hpos : 0 < c * (c * 2) := by nlinarith [sq_pos_of_ne_zero hc0]
    linarith
  apply T.model_orthogonal_orbit_index_eq_zero P Q hP hQ ho
    (T.positiveIndex_ge_two_of_not_lorentzian hT.1 ho hd3 hnot) u hu hiso
    (T.rationalSeed P Q hP hQ)
  rintro _ ⟨g, rfl⟩
  change 0 < T.orthogonalForm T.e (g.val T.e)
  have hpair := (T.positive_odd_signed_orbit_pairing hT ho g.val g.property).1
  linarith

/-- Infinite index of the signed rational image in the actual full integral
orthogonal group, in the ambient rational automorphism representation. -/
theorem signed_integral_relativeIndex_eq_zero_of_nonLorentzian_isotropic
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hnot : ¬ T.Lorentzian)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOrthogonalForm P Q hP hQ u u = 0) :
    (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range.relIndex
      (HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates) = 0 := by
  let ρ := T.signedOrthogonalIntegralHom P Q hP hQ
  let R := (T.rationalSignedHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range
  have hR : ρ.range = R.comap
      (HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates).subtype := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  have hi := T.signed_orthogonal_index_eq_zero_of_nonLorentzian_isotropic
    P Q hP hQ hT ho hnot u hu hiso
  change ρ.range.index = 0 at hi
  rw [hR, Subgroup.index_comap, Subgroup.range_subtype,
    T.integralOrthogonalFormGroup_eq P Q hP hQ] at hi
  exact hi

/-- The full actual canonical thinness conclusion of key (iii), with only
the concrete rational isotropic vector left as arithmetic input. -/
theorem modelThin_of_odd_nonLorentzian_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.Lorentzian)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOrthogonalForm P Q hP hQ u u = 0) : T.ModelThin P Q hP hQ := by
  apply T.modelThin_of_signed_integral_index_eq_zero P Q hP hQ
    (T.model_positive_density_odd (Or.inl hT) ho (by omega))
  exact T.signed_integral_relativeIndex_eq_zero_of_nonLorentzian_isotropic
    P Q hP hQ hT ho hnot u hu hiso

/-- Actual companion thinness and the original canonical odd density in
key (iii). No isotropy existence theorem is asserted by this endpoint. -/
theorem key_odd_nonLorentzian_of_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hT : T.PositiveAdmissible) (ho : Odd T.d) (hd : 4 ≤ T.d) (hnot : ¬ T.Lorentzian)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOrthogonalForm P Q hP hQ u u = 0) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega := by
  exact ⟨(HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).2
      (T.modelThin_of_odd_nonLorentzian_isotropic P Q hP hQ hT ho hd hnot u hu hiso),
    T.model_positive_density_odd (Or.inl hT) ho (by omega)⟩

end HGM.Triple
