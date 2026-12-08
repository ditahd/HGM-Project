import HGM.Core.Model.Response

/-! # Rational and integral canonical models

The assertions are proved by constructing the response over the coefficient
ring, then using the actual bilateral symmetry. This includes rings such as
`ℤ`, where division by an arbitrary leading coefficient is unavailable.
-/

noncomputable section
open Polynomial

namespace HGM.Triple

variable {R : Type*} [CommRing R]

/-- The recurrence denominator formed before extending the scalar ring. -/
def liftedDelta (T : HGM.Triple) (Q : R[X]) : R[X] :=
  (((X + 1) ^ T.kappa2) * Q).comp (-X)

/-- The distinguished numerator formed before extending the scalar ring. -/
def liftedNumerator (T : HGM.Triple) (P : R[X]) : R[X] :=
  (X + 1) ^ (T.kappa1 - 1) * P.comp (-X)

lemma map_liftedDelta (T : HGM.Triple) (ι : R →+* ℝ) (Q : R[X])
    (hQ : Q.map ι = T.q.poly) : (T.liftedDelta Q).map ι = T.delta := by
  simp [liftedDelta, delta, g, Polynomial.map_comp, hQ]

lemma map_liftedNumerator (T : HGM.Triple) (ι : R →+* ℝ) (P : R[X])
    (hP : P.map ι = T.p.poly) : (T.liftedNumerator P).map ι = T.responseNumerator := by
  simp [liftedNumerator, responseNumerator, Polynomial.map_comp, hP]

lemma liftedDelta_coeff_zero (T : HGM.Triple) (Q : R[X]) (hQ : Q.coeff 0 = 1) :
    (T.liftedDelta Q).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [liftedDelta, ← coeff_zero_eq_eval_zero, hQ]

/-- The actual canonical response is obtained by extending scalars from any
coefficient ring containing the defects. -/
theorem responseSeries_descends (T : HGM.Triple) (ι : R →+* ℝ)
    (hinj : Function.Injective ι) (P Q : R[X])
    (hP : P.map ι = T.p.poly) (hQ : Q.map ι = T.q.poly) :
    ∃ F : PowerSeries R, PowerSeries.map ι F = T.responseSeries := by
  have hq0 : Q.coeff 0 = 1 := by
    apply hinj
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) hQ
    change (Q.map ι).coeff 0 = T.q.poly.coeff 0 at h
    rw [coeff_map, T.q.coeff_zero] at h
    simpa only [map_one] using h
  let D := T.liftedDelta Q
  let N := T.liftedNumerator P
  let F : PowerSeries R := (N : PowerSeries R) * PowerSeries.invOfUnit (D : PowerSeries R) 1
  have hd0 : PowerSeries.constantCoeff (D : PowerSeries R) = (1 : Rˣ) := by
    simpa only [Polynomial.constantCoeff_coe, Units.val_one] using T.liftedDelta_coeff_zero Q hq0
  have hDF : (D : PowerSeries R) * F = (N : PowerSeries R) := by
    dsimp [F]
    rw [mul_left_comm, PowerSeries.mul_invOfUnit _ 1 hd0, mul_one]
  have hDmap : PowerSeries.map ι (D : PowerSeries R) = (T.delta : PowerSeries ℝ) := by
    rw [← Polynomial.polynomial_map_coe]
    exact congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) (T.map_liftedDelta ι Q hQ)
  have hNmap : PowerSeries.map ι (N : PowerSeries R) = (T.responseNumerator : PowerSeries ℝ) := by
    rw [← Polynomial.polynomial_map_coe]
    exact congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) (T.map_liftedNumerator ι P hP)
  refine ⟨F, ?_⟩
  rw [responseSeries, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hmap := congrArg (PowerSeries.map ι) hDF
  rw [map_mul, hDmap, hNmap] at hmap
  simpa only [mul_comm] using hmap

/-- Every bilateral value of the distinguished sequence belongs to the
coefficient ring of its defects. -/
theorem e_values_descend (T : HGM.Triple) (ι : R →+* ℝ)
    (hinj : Function.Injective ι) (P Q : R[X])
    (hP : P.map ι = T.p.poly) (hQ : Q.map ι = T.q.poly) (n : ℤ) :
    ∃ r : R, ι r = T.e n := by
  obtain ⟨F, hF⟩ := T.responseSeries_descends ι hinj P Q hP hQ
  have hnat (k : ℕ) : ι (PowerSeries.coeff k F) = T.e k := by
    have h := congrArg (PowerSeries.coeff k) hF
    rw [PowerSeries.coeff_map] at h
    rw [← T.positivePart_e, Sequence.positivePart_coeff] at h
    exact h
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact ⟨PowerSeries.coeff k F, hnat k⟩
  · have hk : 0 ≤ -1 - n := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hk
    refine ⟨-((-1 : R) ^ T.d) * PowerSeries.coeff k F, ?_⟩
    rw [map_mul, map_neg, map_pow, map_neg, map_one, hnat]
    have he := T.e_negative (k : ℤ)
    rw [show (-1 : ℤ) - (k : ℤ) = n by omega] at he
    exact he.symm

/-- The canonical lattice consists of the sequences with integer values. -/
def IntegralSequence (T : HGM.Triple) (a : T.ModelSpace) : Prop :=
  ∀ n : ℤ, ∃ z : ℤ, (z : ℝ) = a n

/-- The rational structure consists of the sequences with rational values. -/
def RationalSequence (T : HGM.Triple) (a : T.ModelSpace) : Prop :=
  ∀ n : ℤ, ∃ z : ℚ, (z : ℝ) = a n

theorem e_integral (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : T.IntegralSequence T.e := by
  intro n
  exact T.e_values_descend (Int.castRingHom ℝ) Int.cast_injective P Q hP hQ n

theorem e_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.RationalSequence T.e := by
  intro n
  exact T.e_values_descend (Rat.castHom ℝ) Rat.cast_injective P Q hP hQ n

/-- Pointwise membership in a scalar subring, for example the integer or rational scalars. -/
def ValuesIn (T : HGM.Triple) (K : Subring ℝ) (a : T.ModelSpace) : Prop :=
  ∀ n : ℤ, a n ∈ K

lemma valuesIn_add (T : HGM.Triple) (K : Subring ℝ) {a b : T.ModelSpace}
    (ha : T.ValuesIn K a) (hb : T.ValuesIn K b) : T.ValuesIn K (a+b) :=
  fun n => K.add_mem (ha n) (hb n)

lemma valuesIn_neg (T : HGM.Triple) (K : Subring ℝ) {a : T.ModelSpace}
    (ha : T.ValuesIn K a) : T.ValuesIn K (-a) := fun n => K.neg_mem (ha n)

lemma valuesIn_sub (T : HGM.Triple) (K : Subring ℝ) {a b : T.ModelSpace}
    (ha : T.ValuesIn K a) (hb : T.ValuesIn K b) : T.ValuesIn K (a-b) :=
  fun n => K.sub_mem (ha n) (hb n)

lemma valuesIn_smul (T : HGM.Triple) (K : Subring ℝ) {r : ℝ} {a : T.ModelSpace}
    (hr : r ∈ K) (ha : T.ValuesIn K a) : T.ValuesIn K (r • a) :=
  fun n => K.mul_mem hr (ha n)

lemma valuesIn_e (T : HGM.Triple) (ι : R →+* ℝ) (hinj : Function.Injective ι)
    (P Q : R[X]) (hP : P.map ι = T.p.poly) (hQ : Q.map ι = T.q.poly) :
    T.ValuesIn ι.range T.e := by
  intro n
  exact T.e_values_descend ι hinj P Q hP hQ n

lemma valuesIn_X (T : HGM.Triple) (K : Subring ℝ) (a : T.ModelSpace) :
    T.ValuesIn K (T.modelX a) ↔ T.ValuesIn K a := by
  constructor
  · intro h n
    have hh := h (n-1)
    simpa only [T.modelX_apply, sub_add_cancel] using hh
  · intro h n
    exact h (n+1)

lemma valuesIn_X_inverse (T : HGM.Triple) (K : Subring ℝ) (a : T.ModelSpace) :
    T.ValuesIn K (T.modelX.symm a) ↔ T.ValuesIn K a := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (T.valuesIn_X K (T.modelX.symm a)).symm

lemma valuesIn_E (T : HGM.Triple) (K : Subring ℝ) {a : T.ModelSpace}
    (ha : T.ValuesIn K a) : T.ValuesIn K (T.modelE a) := by
  intro n
  exact K.neg_mem (ha (-1-n))

lemma phi_mem_subring (T : HGM.Triple) (K : Subring ℝ) {a : T.ModelSpace}
    (ha : T.ValuesIn K a) : T.system.φ a ∈ K := by
  change -(a 0 + a (-1)) ∈ K
  exact K.neg_mem (K.add_mem (ha 0) (ha (-1)))

lemma nu_mem_subring (T : HGM.Triple) (K : Subring ℝ) : T.nu ∈ K :=
  K.pow_mem (K.neg_mem K.one_mem) T.d

lemma valuesIn_U (T : HGM.Triple) (K : Subring ℝ) (he : T.ValuesIn K T.e)
    {a : T.ModelSpace} (ha : T.ValuesIn K a) : T.ValuesIn K (T.system.U a) := by
  rw [RankOneSystem.U_apply, T.system_e]
  exact T.valuesIn_add K ha (T.valuesIn_smul K (T.phi_mem_subring K ha) he)

lemma valuesIn_U_inverse (T : HGM.Triple) (K : Subring ℝ) (he : T.ValuesIn K T.e)
    {a : T.ModelSpace} (ha : T.ValuesIn K a) : T.ValuesIn K (T.system.U.symm a) := by
  rw [RankOneSystem.U_symm_apply, T.system_e, T.system_sign]
  exact T.valuesIn_sub K ha (T.valuesIn_smul K
    (K.mul_mem (T.nu_mem_subring K) (T.phi_mem_subring K ha)) he)

/-- The group of all real linear automorphisms preserving the chosen scalar lattice. -/
def valueStabilizer (T : HGM.Triple) (K : Subring ℝ) : Subgroup (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) where
  carrier := {g | ∀ a, T.ValuesIn K (g a) ↔ T.ValuesIn K a}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro g h hg hh a
    exact (hg (h a)).trans (hh a)
  inv_mem' := by
    intro g hg a
    have h := hg (g.symm a)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm

lemma neg_mem_valueStabilizer (T : HGM.Triple) (K : Subring ℝ) :
    LinearEquiv.neg ℝ ∈ T.valueStabilizer K := by
  intro a
  exact ⟨fun h => by simpa only [LinearEquiv.neg_apply, neg_neg] using T.valuesIn_neg K h, T.valuesIn_neg K⟩

lemma X_mem_valueStabilizer (T : HGM.Triple) (K : Subring ℝ) :
    T.system.X ∈ T.valueStabilizer K := T.valuesIn_X K

lemma U_mem_valueStabilizer (T : HGM.Triple) (K : Subring ℝ) (he : T.ValuesIn K T.e) :
    T.system.U ∈ T.valueStabilizer K := by
  intro a
  constructor
  · intro h
    simpa only [LinearEquiv.symm_apply_apply] using T.valuesIn_U_inverse K he h
  · exact T.valuesIn_U K he

lemma A_mem_valueStabilizer (T : HGM.Triple) (K : Subring ℝ) (he : T.ValuesIn K T.e) :
    T.system.A ∈ T.valueStabilizer K := by
  change (LinearEquiv.neg ℝ) * T.system.U * T.system.X ∈ _
  exact (T.valueStabilizer K).mul_mem
    ((T.valueStabilizer K).mul_mem (T.neg_mem_valueStabilizer K) (T.U_mem_valueStabilizer K he))
    (T.X_mem_valueStabilizer K)

lemma B_mem_valueStabilizer (T : HGM.Triple) (K : Subring ℝ) :
    T.system.B ∈ T.valueStabilizer K := by
  change (LinearEquiv.neg ℝ) * T.system.X ∈ _
  exact (T.valueStabilizer K).mul_mem (T.neg_mem_valueStabilizer K) (T.X_mem_valueStabilizer K)

/-- Both manuscript groups preserve the scalar lattice, including inverses and
all words, once the defects belong to that scalar ring. -/
theorem modelGroup_preserves_values (T : HGM.Triple) (K : Subring ℝ)
    (he : T.ValuesIn K T.e) (γ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hγ : γ ∈ Subgroup.closure ({T.system.A, T.system.B} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)))
    {a : T.ModelSpace} (ha : T.ValuesIn K a) : T.ValuesIn K (γ a) := by
  have hle : Subgroup.closure ({T.system.A, T.system.B} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) ≤
      T.valueStabilizer K := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact T.A_mem_valueStabilizer K he
    · rw [Set.mem_singleton_iff.mp hg]
      exact T.B_mem_valueStabilizer K
  exact (hle hγ a).mpr ha

theorem signedGroup_preserves_values (T : HGM.Triple) (K : Subring ℝ)
    (he : T.ValuesIn K T.e) (γ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hγ : γ ∈ Subgroup.closure ({T.system.X, T.system.U.trans (LinearEquiv.neg ℝ)} :
      Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)))
    {a : T.ModelSpace} (ha : T.ValuesIn K a) : T.ValuesIn K (γ a) := by
  have hle : Subgroup.closure ({T.system.X, T.system.U.trans (LinearEquiv.neg ℝ)} :
      Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) ≤ T.valueStabilizer K := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact T.X_mem_valueStabilizer K
    · rw [Set.mem_singleton_iff.mp hg]
      change (LinearEquiv.neg ℝ) * T.system.U ∈ _
      exact (T.valueStabilizer K).mul_mem (T.neg_mem_valueStabilizer K) (T.U_mem_valueStabilizer K he)
  exact (hle hγ a).mpr ha

/-- The actual integer structure is exactly the integer initial-coordinate lattice. -/
theorem scalar_values_iff_initial (T : HGM.Triple) (ι : R →+* ℝ)
    (hinj : Function.Injective ι) (Q : R[X]) (hQ : Q.map ι = T.q.poly)
    (a : T.ModelSpace) :
    (∀ n : ℤ, ∃ r : R, ι r = a n) ↔ ∀ i : Fin T.d, ∃ r : R, ι r = a i := by
  let D := T.liftedDelta Q
  have hmap : D.map ι = T.delta := T.map_liftedDelta ι Q hQ
  have hcoeff : ι ∘ D.coeff = T.delta.coeff := by
    funext i
    have h := congrArg (fun p : ℝ[X] => p.coeff i) hmap
    change (D.map ι).coeff i = T.delta.coeff i at h
    simpa only [Polynomial.coeff_map] using h
  have hD0 : D.coeff 0 = 1 := by
    apply hinj
    have h := congrFun hcoeff 0
    simpa only [Function.comp_apply, T.delta_coeff_zero, map_one] using h
  have hDd : D.coeff T.d = (((-1 : Rˣ) ^ T.d : Rˣ) : R) := by
    apply hinj
    have h := congrFun hcoeff T.d
    simpa only [Function.comp_apply, T.delta_coeff_top, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, map_pow, map_neg, map_one, nu] using h
  have hgen (b : Sequence.space T.d (ι ∘ D.coeff)) :
      (∀ n : ℤ, b n ∈ Set.range ι) ↔ ∀ i : Fin T.d, b i ∈ Set.range ι :=
    Sequence.scalar_range_iff_initial ι T.d D.coeff T.dimension_pos hD0 ((-1 : Rˣ) ^ T.d) hDd b
  rw [hcoeff] at hgen
  exact hgen a

theorem integral_iff_initial (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (a : T.ModelSpace) :
    T.IntegralSequence a ↔ ∀ i : Fin T.d, ∃ z : ℤ, (z : ℝ) = a i :=
  T.scalar_values_iff_initial (Int.castRingHom ℝ) Int.cast_injective Q hQ a

theorem rational_iff_initial (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.ModelSpace) :
    T.RationalSequence a ↔ ∀ i : Fin T.d, ∃ z : ℚ, (z : ℝ) = a i :=
  T.scalar_values_iff_initial (Rat.castHom ℝ) Rat.cast_injective Q hQ a

/-- The integral model group preserves the full canonical integer lattice. -/
theorem modelGroup_preserves_integral (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (γ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hγ : γ ∈ Subgroup.closure ({T.system.A, T.system.B} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)))
    {a : T.ModelSpace} (ha : T.IntegralSequence a) : T.IntegralSequence (γ a) :=
  T.modelGroup_preserves_values (Int.castRingHom ℝ).range
    (T.valuesIn_e (Int.castRingHom ℝ) Int.cast_injective P Q hP hQ) γ hγ ha

theorem signedGroup_preserves_integral (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (γ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hγ : γ ∈ Subgroup.closure ({T.system.X, T.system.U.trans (LinearEquiv.neg ℝ)} :
      Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)))
    {a : T.ModelSpace} (ha : T.IntegralSequence a) : T.IntegralSequence (γ a) :=
  T.signedGroup_preserves_values (Int.castRingHom ℝ).range
    (T.valuesIn_e (Int.castRingHom ℝ) Int.cast_injective P Q hP hQ) γ hγ ha

theorem modelGroup_preserves_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (γ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hγ : γ ∈ Subgroup.closure ({T.system.A, T.system.B} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)))
    {a : T.ModelSpace} (ha : T.RationalSequence a) : T.RationalSequence (γ a) :=
  T.modelGroup_preserves_values (Rat.castHom ℝ).range
    (T.valuesIn_e (Rat.castHom ℝ) Rat.cast_injective P Q hP hQ) γ hγ ha

theorem signedGroup_preserves_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (γ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hγ : γ ∈ Subgroup.closure ({T.system.X, T.system.U.trans (LinearEquiv.neg ℝ)} :
      Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)))
    {a : T.ModelSpace} (ha : T.RationalSequence a) : T.RationalSequence (γ a) :=
  T.signedGroup_preserves_values (Rat.castHom ℝ).range
    (T.valuesIn_e (Rat.castHom ℝ) Rat.cast_injective P Q hP hQ) γ hγ ha

end HGM.Triple
