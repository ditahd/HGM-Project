import HGM.Core.Model.Topology
import HGM.Core.Reversible.OddOrbitCone
import HGM.Core.Reversible.FiniteCertificates
import HGM.Core.Reversible.Consequences
import HGM.Core.Model.Form

/-!
# Positivity of actual triples

Definition `def:positive` is made on the canonical bilateral system of a
spectral triple. The finite-certificate implication is specialized to these
data, including its admissibility and even-dimensional hypotheses.
-/

noncomputable section

namespace HGM.Triple

abbrev EvenPairedSystem (T : HGM.Triple) :=
  ConeSystems.EvenPaired T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ

abbrev OddPairedSystem (T : HGM.Triple) :=
  ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.system.e T.system.c T.system.h

abbrev EvenPhasedSystem (T : HGM.Triple) (n : ℕ) :=
  ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n

abbrev OddPhasedSystem (T : HGM.Triple) (m : ℕ) :=
  ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m

/-- Admissible positivity, with the parity distinction of `def:positive`. -/
def PositiveAdmissible (T : HGM.Triple) : Prop :=
  T.Admissible ∧ ((Even T.d ∧ Nonempty T.EvenPairedSystem) ∨
    (Odd T.d ∧ T.system.PositiveOdd))

/-- Base positivity uses a least-antiperiod phased system. -/
def PositiveBase (T : HGM.Triple) : Prop :=
  T.Base ∧ ∃ n, Nonempty (T.EvenPhasedSystem n)

/-- The manuscript uses “positive” for admissible triples and for bases. -/
def Positive (T : HGM.Triple) : Prop := T.PositiveAdmissible ∨ T.PositiveBase

/-- The actual F1–F4 certificate of `lem:finite`. Its natural-number period
asserts invariance of the generating cone, not finite order of the shift. -/
abbrev FiniteCertificate (T : HGM.Triple) (M M₁ : Finset T.ModelSpace) (η : ℕ) :=
  FiniteCertificates.Certificate T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ M M₁ η

/-- The cones constructed in `lem:finite`, on the actual sequence space. -/
def finiteCertificateSystem (T : HGM.Triple) {M M₁ : Finset T.ModelSpace} {η : ℕ}
    (F : T.FiniteCertificate M M₁ η) : T.EvenPairedSystem :=
  FiniteCertificates.finite_certificates F

/-- `lem:finite`: every finite certificate gives a positive admissible triple. -/
theorem positiveAdmissible_of_finiteCertificate (T : HGM.Triple)
    (ha : T.Admissible) (he : Even T.d)
    {M M₁ : Finset T.ModelSpace} {η : ℕ} (F : T.FiniteCertificate M M₁ η) :
    T.PositiveAdmissible :=
  ⟨ha, Or.inl ⟨he, ⟨T.finiteCertificateSystem F⟩⟩⟩

theorem positive_of_finiteCertificate (T : HGM.Triple)
    (ha : T.Admissible) (he : Even T.d)
    {M M₁ : Finset T.ModelSpace} {η : ℕ} (F : T.FiniteCertificate M M₁ η) :
    T.Positive :=
  Or.inl (T.positiveAdmissible_of_finiteCertificate ha he F)

/-- The forward-coefficient necessity of `rem:pos-taylor`, even case. -/
theorem even_forward_nonnegative (T : HGM.Triple) (P : T.EvenPairedSystem) (n : ℕ) :
    0 ≤ T.system.c ((T.system.X.toLinearMap ^ n) T.e) :=
  T.system.evenPaired_forward_nonneg P n

/-- The even admissible case of `lem:trace`, with the actual root-sum parameter. -/
theorem positiveAdmissible_even_trace (T : HGM.Triple) (hp : T.PositiveAdmissible)
    (he : Even T.d) : 1 ≤ T.traceDifference := by
  rcases hp.2 with h | h
  · obtain ⟨P⟩ := h.2
    simpa only [T.system_delta] using T.system.evenPaired_delta_ge_one P
  · exact False.elim ((Nat.not_even_iff_odd.mpr h.1) he)

/-- The odd case of `lem:trace`, before the strictness assertion. -/
theorem positiveAdmissible_odd_trace (T : HGM.Triple) (hp : T.PositiveAdmissible)
    (ho : Odd T.d) : 2 ≤ T.traceDifference := by
  have hpos : T.system.PositiveOdd := by
    rcases hp.2 with h | h
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) h.1)
    · exact h.2
  have hpair := (T.normalOdd ho hpos).pairing T.system.A T.system.A_mem_signedGroup
  have ht := hpair.1
  change 2 ≤ T.orthogonalForm T.e (T.system.A T.e) at ht
  rwa [T.orthogonalForm_e_Ae ho] at ht

/-- The strict odd inequality in `lem:trace` follows from cyclicity. -/
theorem positiveAdmissible_odd_trace_strict (T : HGM.Triple) (hp : T.PositiveAdmissible)
    (ho : Odd T.d) (hd : 3 ≤ T.d) : 2 < T.traceDifference := by
  have hpos : T.system.PositiveOdd := by
    rcases hp.2 with h | h
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) h.1)
    · exact h.2
  have hne : T.system.A T.e ≠ T.e := by
    intro hfix
    have hdim := T.system.finrank_eq_one_of_cyclic_fixed T.model_cyclic_A_B.1 hfix
    rw [T.model_finrank] at hdim
    omega
  have hpair := (T.normalOdd ho hpos).pairing T.system.A T.system.A_mem_signedGroup
  have hnot := (hpair.2.not).mpr hne
  change T.orthogonalForm T.e (T.system.A T.e) ≠ 2 at hnot
  rw [T.orthogonalForm_e_Ae ho] at hnot
  exact lt_of_le_of_ne (T.positiveAdmissible_odd_trace hp ho) hnot.symm

theorem base_antiperiod_at_least_two (T : HGM.Triple) (hb : T.Base)
    {n : ℕ} (P : T.EvenPhasedSystem n) : 2 ≤ n := by
  have hn : n ≠ 1 := by
    intro hn
    subst n
    have hx : T.system.X T.e = -T.e := by
      have hh := congrArg (fun F : T.ModelSpace →ₗ[ℝ] T.ModelSpace => F T.e) P.antiperiod
      simpa only [pow_one, LinearMap.neg_apply, LinearMap.id_apply] using hh
    have hfix : T.system.A T.e = T.e := by
      rw [RankOneSystem.A_apply, hx, map_neg, neg_neg]
      have hu := T.system.U_e
      rw [T.system_sign_even (T.base_even hb)] at hu
      simpa only [T.system_e, one_smul] using hu
    have hdim := T.system.finrank_eq_one_of_cyclic_fixed T.model_cyclic_A_B.1 hfix
    rw [T.model_finrank] at hdim
    have he := T.base_even hb
    rw [hdim] at he
    norm_num at he
  have := P.antiperiod_pos
  omega

/-- The base case of `lem:trace`, for the original spectral parameter. -/
theorem positiveBase_trace (T : HGM.Triple) (hp : T.PositiveBase) :
    1 ≤ T.traceDifference := by
  obtain ⟨n, ⟨P⟩⟩ := hp.2
  simpa only [T.system_delta] using
    T.system.evenPhased_delta_ge_one P (T.base_antiperiod_at_least_two hp.1 P)

/-- `lem:trace`, including admissible triples and bases. -/
theorem trace_bound (T : HGM.Triple) (hp : T.Positive) :
    (Even T.d → 1 ≤ T.traceDifference) ∧
    (Odd T.d → 2 ≤ T.traceDifference ∧ (3 ≤ T.d → 2 < T.traceDifference)) := by
  rcases hp with ha | hb
  · exact ⟨T.positiveAdmissible_even_trace ha,
      fun ho => ⟨T.positiveAdmissible_odd_trace ha ho,
        T.positiveAdmissible_odd_trace_strict ha ho⟩⟩
  · refine ⟨fun _ => T.positiveBase_trace hb, ?_⟩
    intro ho
    exact False.elim ((Nat.not_even_iff_odd.mpr ho) (T.base_even hb.1))

/-- The base assertion of `rem:pos-taylor`: a least antiperiod supplies a
negative forward coefficient, even though the base is positive. -/
theorem positiveBase_negative_forward (T : HGM.Triple) (hp : T.PositiveBase) :
    ∃ n : ℕ, 0 < n ∧ T.e n = -1 := by
  obtain ⟨n, ⟨P⟩⟩ := hp.2
  have hc := T.system.antiperiod_response_negative P.antiperiod
  have hx : (T.system.X.toLinearMap ^ n) T.e = (T.system.X ^ n) T.e := by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
  change T.system.c ((T.system.X.toLinearMap ^ n) T.e) = -1 at hc
  rw [hx, T.system_c_pow] at hc
  exact ⟨n, P.antiperiod_pos, hc⟩

/-- `rem:pos-taylor`: all forward coefficients of a positive admissible
triple's response are nonnegative. -/
theorem positiveAdmissible_forward_nonnegative (T : HGM.Triple)
    (hp : T.PositiveAdmissible) (n : ℕ) : 0 ≤ T.e n := by
  rcases hp.2 with h | h
  · obtain ⟨P⟩ := h.2
    have hv := T.even_forward_nonnegative P n
    have hx : (T.system.X.toLinearMap ^ n) T.e = (T.system.X ^ n) T.e := by
      simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
    rw [hx] at hv
    simpa only [T.system_c_pow] using hv
  · have hmem : T.system.X ^ n ∈ T.system.signedGroup :=
      T.system.signedGroup.pow_mem T.system.X_mem_signedGroup n
    simpa only [T.system_e, T.system_c_pow] using h.2 _ hmem

end HGM.Triple

