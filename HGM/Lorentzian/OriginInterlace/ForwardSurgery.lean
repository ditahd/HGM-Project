import HGM.Lorentzian.Classification.Bridge

/-!
# Forward endpoint surgery (7.10)

In a strictly interlacing integral pair the roots at the endpoints are simple.
After they are removed, the remaining real polynomials are even-degree defects.
Thus parity alone determines which polynomial contains the root `-1`.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth

/-- Parity of the core degree required by each row of (7.10). -/
def permittedSurgery (r : EndpointSurgery) (m : ℕ) : Prop :=
  match r with
  | .S0 | .S2 => Odd m
  | .Splus | .Sminus => Even m

/-- Degree after the endpoint factors are exchanged or added. -/
def surgeryDegree (r : EndpointSurgery) (m : ℕ) : ℕ :=
  match r with
  | .S0 => m
  | .S2 => m + 2
  | .Splus | .Sminus => m + 1

private theorem core_roots {F : ℤ[X]} {m : ℕ} (z : Fin m → ℂ)
    (hinj : Function.Injective z) (hu : ∀ i, ‖z i‖ = 1)
    (hfac : F.map (Int.castRingHom ℂ) = ∏ i, (X - C (z i))) :
    (F.map (Int.castRingHom ℝ)).Separable ∧
      UnitCircle.UnitCircleRoots (F.map (Int.castRingHom ℝ)) := by
  have hc : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  constructor
  · apply (separable_map (algebraMap ℝ ℂ)).mp
    rw [map_map, hc, hfac]
    exact separable_prod_X_sub_C_iff.mpr hinj
  · intro w hw
    rw [aeval_def, eval₂_eq_eval_map, map_map, hc, hfac, eval_prod,
      Finset.prod_eq_zero_iff] at hw
    obtain ⟨i, _, hi⟩ := hw
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    rw [hi, hu]

/-- Remove both endpoints, recording the degree before restoring new factors. -/
private theorem core_defect (F : ℝ[X]) (hm : F.Monic) (hs : F.Separable)
    (hu : UnitCircle.UnitCircleRoots F) (k : ℕ) (hk : F.rootMultiplicity 1 = k) :
    ∃ (p : CorePoly) (l : ℕ), l ≤ 1 ∧ p.poly ∣ F ∧
      F = (X - 1) ^ k * ((X + 1) ^ l * p.poly) ∧
      F.natDegree = k + l + p.poly.natDegree := by
  obtain ⟨A, hA, hA₁⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hm.ne_zero 1
  rw [hk] at hA
  have hAm := ((monic_X_sub_C (1 : ℝ)).pow k).of_mul_monic_left (hA ▸ hm)
  have hdA : A ∣ F := ⟨_, hA.trans (mul_comm _ _)⟩
  obtain ⟨B, hB, hB₂⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hAm.ne_zero (-1)
  let l := A.rootMultiplicity (-1)
  have hBm := ((monic_X_sub_C (-1 : ℝ)).pow l).of_mul_monic_left (hB ▸ hAm)
  have hdB : B ∣ A := ⟨_, hB.trans (mul_comm _ _)⟩
  have hB₁ : B.eval 1 ≠ 0 := fun h => hA₁ ((dvd_iff_isRoot.mpr h).trans hdB)
  obtain ⟨angles, h⟩ := UnitCircle.exists_corePolyProduct hBm
    (UnitCircle.roots_of_dvd hu (hdB.trans hdA)) hB₁ (fun h => hB₂ (dvd_iff_isRoot.mpr h))
  let p := FunctionGroup.productDefect angles
  have hp : p.poly = B := h.symm
  refine ⟨p, l, rootMultiplicity_le_one_of_separable (hs.of_dvd hdA) _, ?_, ?_, ?_⟩
  · rw [hp]; exact hdB.trans hdA
  · rw [hp, hA, hB, C_neg, C_1, sub_neg_eq_add]
  · rw [hp, hA, ((monic_X_sub_C _).pow _).natDegree_mul hAm, hB,
      ((monic_X_sub_C _).pow _).natDegree_mul hBm, natDegree_pow, natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one, add_assoc]

private theorem insert_endpoints (p q : CorePoly) (hc : IsCoprime p.poly q.poly)
    (n a b : ℕ) (ha : 0 < a) (hp : n = a + p.poly.natDegree)
    (hq : n = b + q.poly.natDegree) :
    ∃ T : Triple, T.d = n ∧ T.f = (X - 1) ^ a * p.poly ∧ T.g = (X + 1) ^ b * q.poly := by
  let T : Triple := ⟨p, q, n, hc, by omega, by omega⟩
  refine ⟨T, rfl, ?_, ?_⟩
  · change (X - 1) ^ (n - p.poly.natDegree) * p.poly = _
    rw [hp, Nat.add_sub_cancel]
  · change (X + 1) ^ (n - q.poly.natDegree) * q.poly = _
    rw [hq, Nat.add_sub_cancel]

/-- Every permitted row of (7.10) constructs a triple of the stated odd degree.
The construction also works below the degree bound of Theorem 8.2. -/
theorem exists_forward_surgery {P Q : ℤ[X]} (D : InterlacingData P Q)
    (r : EndpointSurgery) (h : permittedSurgery r D.m) :
    ∃ T : Triple, Odd T.d ∧ T.d = surgeryDegree r D.m ∧ SurgeryRel P Q r T := by
  obtain ⟨hsP, huP⟩ := core_roots D.α D.α_inj (fun i => Blocks.norm_circleRoot (D.φ i)) D.hPfac
  obtain ⟨hsQ, huQ⟩ := core_roots D.β D.β_inj (fun i => Blocks.norm_circleRoot (D.θ i)) D.hQfac
  have hc : IsCoprime (P.map (Int.castRingHom ℝ)) (Q.map (Int.castRingHom ℝ)) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2
    intro z
    have he : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
      Subsingleton.elim _ _
    simp only [aeval_def, eval₂_eq_eval_map, map_map, he]
    exact not_and_or.mp (D.no_common_root_C z)
  have hP₁ : ¬ (P.map (Int.castRingHom ℝ)).IsRoot 1 := by
    simpa [IsRoot, eval_map] using D.P_eval_one_ne_zero
  have hQ₁ : (Q.map (Int.castRingHom ℝ)).IsRoot 1 := by
    simpa [IsRoot, eval_map] using D.Q_eval_one
  have hk : (Q.map (Int.castRingHom ℝ)).rootMultiplicity 1 = 1 := by
    have := (rootMultiplicity_pos hsQ.ne_zero).mpr hQ₁
    have := rootMultiplicity_le_one_of_separable hsQ 1
    omega
  obtain ⟨p, i, hi, hp, hP, hdP⟩ :=
    core_defect _ (D.hPm.map _) hsP huP 0 (rootMultiplicity_eq_zero hP₁)
  obtain ⟨q, j, hj, hq, hQ, hdQ⟩ := core_defect _ (D.hQm.map _) hsQ huQ 1 hk
  have hpq := IsCoprime.mono hp hq hc
  rw [D.hPm.natDegree_map, D.hPd] at hdP
  rw [D.hQm.natDegree_map, D.hQd] at hdQ
  obtain ⟨_, hep⟩ := p.even_degree
  obtain ⟨_, heq⟩ := q.even_degree
  have hodd : Odd D.m → i = 1 ∧ j = 0 := by rintro ⟨_, _⟩; omega
  have heven : Even D.m → i = 0 ∧ j = 1 := by rintro ⟨_, _⟩; omega
  cases r with
  | S0 =>
    obtain ⟨rfl, rfl⟩ := hodd h
    obtain ⟨T, hd, hf, hg⟩ := insert_endpoints p q hpq D.m 1 1 (by decide) (by omega) (by omega)
    refine ⟨T, hd.symm ▸ h, hd, ?_⟩
    simp only [SurgeryRel, hf, hg, hP, hQ, pow_one, pow_zero, one_mul]
    constructor <;> ring
  | S2 =>
    obtain ⟨rfl, rfl⟩ := hodd h
    obtain ⟨T, hd, hf, hg⟩ :=
      insert_endpoints q p hpq.symm (D.m + 2) 3 3 (by decide) (by omega) (by omega)
    refine ⟨T, ?_, hd, ?_⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨k + 1, by omega⟩
    · simp only [SurgeryRel, hf, hg, hP, hQ, pow_one, pow_zero, one_mul]
      constructor <;> ring
  | Splus =>
    obtain ⟨rfl, rfl⟩ := heven h
    obtain ⟨T, hd, hf, hg⟩ :=
      insert_endpoints p q hpq (D.m + 1) 1 3 (by decide) (by omega) (by omega)
    refine ⟨T, ?_, hd, ?_⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
    · simp only [SurgeryRel, hf, hg, hP, hQ, pow_one, pow_zero, one_mul, true_and]
      ring
  | Sminus =>
    obtain ⟨rfl, rfl⟩ := heven h
    obtain ⟨T, hd, hf, hg⟩ :=
      insert_endpoints q p hpq.symm (D.m + 1) 3 1 (by decide) (by omega) (by omega)
    refine ⟨T, ?_, hd, ?_⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
    · simp only [SurgeryRel, hf, hg, hP, hQ, pow_one, pow_zero, one_mul, and_true]
      ring

end HGM.Lorentzian.RationalCore
