import HGM.Core.Model.Lorentz
import HGM.Core.Signature.RealLorentz

/-!
# The real-index step in the non-Lorentzian arithmetic obstruction

The canonical normalization gives a positive vector. Index one would give
an actual Lorentz normal form, so a non-Lorentzian odd triple has positive
index at least two. The trace inequality supplies a negative vector as well.
-/

noncomputable section

open Module LinearMap

namespace HGM.Triple

private theorem index_pos_of_positive_vector {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (v : V) (hv : 0 < B v v) : 1 ≤ HGM.realPositiveIndex B := by
  have hv0 : v ≠ 0 := by
    intro h
    simp only [h, map_zero] at hv
    exact (lt_irrefl 0) hv
  have hP : ∀ x ∈ (ℝ ∙ v : Submodule ℝ V), x ≠ 0 → 0 < B x x := by
    intro x hx hx0
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : r ≠ 0 := by
      intro hr
      exact hx0 (by simp [hr])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    simpa only [pow_two, mul_assoc] using mul_pos (sq_pos_of_ne_zero hr) hv
  have h := HGM.Core.SignatureReal.finrank_le_realPositiveIndex B (ℝ ∙ v) hP
  simpa only [finrank_span_singleton hv0] using h

/-- `Q(e,e)=2` forces a genuine positive real direction. -/
theorem orthogonalForm_positiveIndex_ge_one (T : HGM.Triple) (ho : Odd T.d) :
    1 ≤ HGM.realPositiveIndex T.orthogonalForm := by
  apply index_pos_of_positive_vector T.orthogonalForm T.e
  rw [T.orthogonalForm_e_e ho]
  norm_num

/-- Intrinsic index one yields precisely the source's normalized Lorentz
signature, with an actual linear normal-form equivalence. -/
theorem lorentzian_of_positiveIndex_eq_one (T : HGM.Triple)
    (ha : T.Admissible) (ho : Odd T.d) (hd : 3 ≤ T.d)
    (hi : HGM.realPositiveIndex T.orthogonalForm = 1) : T.Lorentzian := by
  have hsymm : T.orthogonalForm.IsSymm :=
    T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd ho)
  have hnd : T.orthogonalForm.Nondegenerate := by
    obtain ⟨_, hirred, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly
      T.model_charpoly_coprime
    exact T.system.orthogonalForm_nondegenerate T.modelLaurentCyclic hirred hAB
  have h := HGM.Core.SignatureReal.exists_lorentz_normal_form
    T.orthogonalForm hsymm hnd hi
  rw [T.model_finrank] at h
  refine ⟨ha, ho, ?_, hd⟩
  simpa only [HasLorentzSignature, LorentzSpatial, one_mul] using h

private theorem index_le_one_of_lorentz_coordinates {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (B : LinearMap.BilinForm ℝ V)
    (F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (hF : ∀ x y, B x y = HGM.Lorentz.pairing (F x) (F y)) :
    HGM.realPositiveIndex B ≤ 1 := by
  apply HGM.Core.SignatureReal.realPositiveIndex_le B 1
  intro P hP
  let L : P →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
      (F.toLinearMap.comp P.subtype)
  have hzero (x : P) (hx : L x = 0) : x = 0 := by
    by_contra hx0
    have hxv : (x : V) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hp := hP x x.property hxv
    have htime : (F (x : V)).1 = 0 := hx
    rw [hF] at hp
    simp only [HGM.Lorentz.pairing, htime, zero_mul, zero_sub] at hp
    have hi : 0 ≤ inner ℝ (F (x : V)).2 (F (x : V)).2 := real_inner_self_nonneg
    linarith
  have hinj : Function.Injective L := by
    intro x y hxy
    have hsub : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hzero (x - y) hsub)
  simpa using L.finrank_le_finrank_of_injective hinj

/-- The actual Lorentz normal form has intrinsic positive index one. -/
theorem lorentzian_positiveIndex_eq_one (T : HGM.Triple) (hT : T.Lorentzian) :
    HGM.realPositiveIndex T.orthogonalForm = 1 := by
  obtain ⟨F, hF⟩ := hT.2.2.1
  apply le_antisymm
  · apply index_le_one_of_lorentz_coordinates T.orthogonalForm F
    intro x y
    simpa only [one_mul] using hF x y
  · exact T.orthogonalForm_positiveIndex_ge_one hT.2.1

/-- A source-level equivalence between normalized Lorentzian signature and
intrinsic positive index in odd dimension `d ≥ 3`, without any unit-circle hypothesis. -/
theorem lorentzian_iff_positiveIndex_eq_one (T : HGM.Triple)
    (ha : T.Admissible) (ho : Odd T.d) (hd : 3 ≤ T.d) :
    T.Lorentzian ↔ HGM.realPositiveIndex T.orthogonalForm = 1 :=
  ⟨T.lorentzian_positiveIndex_eq_one, T.lorentzian_of_positiveIndex_eq_one ha ho hd⟩

/-- The positive-index hypothesis of the rational positive-plane obstruction
follows from the original non-Lorentzian hypothesis in odd dimension `d ≥ 3`. -/
theorem positiveIndex_ge_two_of_not_lorentzian (T : HGM.Triple)
    (ha : T.Admissible) (ho : Odd T.d) (hd : 3 ≤ T.d) (hnot : ¬ T.Lorentzian) :
    2 ≤ HGM.realPositiveIndex T.orthogonalForm := by
  have hpos := T.orthogonalForm_positiveIndex_ge_one ho
  have hne : HGM.realPositiveIndex T.orthogonalForm ≠ 1 := by
    intro hi
    exact hnot (T.lorentzian_of_positiveIndex_eq_one ha ho hd hi)
  omega

/-- The displayed two-vector Gram matrix supplies the negative direction
needed for rational indefinite-form isotropy. -/
theorem orthogonalForm_indefinite_of_trace (T : HGM.Triple)
    (ho : Odd T.d) (hδ : 2 < T.traceDifference) :
    (∃ u : T.ModelSpace, 0 < T.orthogonalForm u u) ∧
      ∃ v : T.ModelSpace, T.orthogonalForm v v < 0 := by
  have hsymm : T.orthogonalForm.IsSymm :=
    T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd ho)
  have hAe : T.orthogonalForm (T.system.A T.e) (T.system.A T.e) = 2 := by
    exact (T.system.orthogonalForm_A T.modelLaurentCyclic T.e T.e).trans
      (T.orthogonalForm_e_e ho)
  have hswap : T.orthogonalForm (T.system.A T.e) T.e = T.traceDifference := by
    rw [hsymm.eq, T.orthogonalForm_e_Ae ho]
  refine ⟨⟨T.e, by rw [T.orthogonalForm_e_e ho]; norm_num⟩,
    T.e - T.system.A T.e, ?_⟩
  simp only [map_sub, LinearMap.sub_apply, T.orthogonalForm_e_e ho,
    T.orthogonalForm_e_Ae ho, hswap, hAe]
  linarith

end HGM.Triple
