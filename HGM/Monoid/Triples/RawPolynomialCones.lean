import HGM.Monoid.Triples.RawFiniteCones
import HGM.Monoid.Triples.PolynomialModelBridge

/-!
# Theorem 3.11 in polynomial coordinates

The cyclicity and observability hypotheses of the abstract cone theorems
follow from the companion realization. The period-one case characterizes
the prescribed cone directly, without the dimension bound of `OddFiniteOrder`.
-/

noncomputable section

open Polynomial Set HGM.ConeSystems HGM.Monoid.ConeSupplements

namespace HGM.Monoid.PolynomialModelBridge

/-- Forward observations separate polynomials, by the intertwining with
the observable sequence model. -/
theorem poly_forward_observable (T : Triple) (v : degreeLT ℝ T.d)
    (hv : ∀ k : ℕ, T.spectralPair.polySystem.c
      ((T.spectralPair.polySystem.X.toLinearMap ^ k) v) = 0) : v = 0 := by
  have heq (k : ℕ) : T.polyToModel ((T.spectralPair.polySystem.X.toLinearMap ^ k) v) =
      (T.system.X ^ k) (T.polyToModel v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ← ih]
      exact T.polyToModel_X _
  apply T.polyToModel.injective
  rw [map_zero]
  apply T.system_forward_observable
  intro k
  rw [← heq, T.polyToModel_c]
  exact hv k

private theorem poly_observation_separates (T : Triple) :
    T.spectralPair.polySystem.ObservationSeparates := by
  intro v hv
  apply poly_forward_observable T v
  intro k
  simpa only [zpow_natCast, LinearEquiv.pow_apply, Module.End.pow_apply] using hv (k : ℤ)

private theorem poly_reduced (T : Triple) : Reversible.Reduced T.spectralPair.polySystem := by
  refine ⟨T.polySystem_reachable, bot_unique ?_⟩
  intro v hv
  exact (poly_observation_separates T) v ((T.spectralPair.polySystem.mem_invisible v).mp hv)

/-- Characterize even certificates by observations of the three families
of generators in Definition 3.9(a), with no topological condition on C. -/
theorem rawEven_iff_orbit (T : Triple) (he : Even T.d) {n : ℕ} (hn : 0 < n)
    (ha : T.spectralPair.polySystem.X.toLinearMap ^ n = -LinearMap.id)
    (least : ∀ k, 0 < k → T.spectralPair.polySystem.X.toLinearMap ^ k = -LinearMap.id → n ≤ k) :
    Nonempty (RawEvenFiniteCert T.spectralPair.polySystem n) ↔
      ∀ v, Reversible.PhasedMonoidOrbit T.spectralPair.polySystem n v →
        ∀ j : ℕ, j < n → 0 ≤ T.spectralPair.polySystem.observation v (j : ℤ) := by
  constructor
  · rintro ⟨R⟩ v hv
    let Q := R.toEvenPhased (poly_antiperiod_two_le T he hn ha)
      (ObservationCones.A_cyclic_of_reachable_top _ T.polySystem_reachable)
    exact ((Reversible.phased_orbit_criterion_monoid (poly_reduced T) hn ha least).mp ⟨Q⟩ v hv).1
  · intro obs
    obtain ⟨Q⟩ := evenPhased_of_orbit_observations T.spectralPair.polySystem he.neg_one_pow
      (poly_reduced T) hn ha least obs
    exact ⟨RawEvenFiniteCert.ofEvenPhased Q⟩

/-- The geometry and trace bound for every even polynomial certificate.
The two strict signs are `RawEvenFiniteCert.sign_central` and `.sign_phase`. -/
theorem rawEven_geometry (T : Triple) (he : Even T.d) {n : ℕ}
    (R : RawEvenFiniteCert T.spectralPair.polySystem n) :
    (interior (R.C : Set (degreeLT ℝ T.d))).Nonempty ∧
    interior (R.C.closure : Set (degreeLT ℝ T.d)) = interior (R.C : Set (degreeLT ℝ T.d)) ∧
    Salient (R.C.closure : Set (degreeLT ℝ T.d)) ∧ Salient (R.C : Set (degreeLT ℝ T.d)) ∧
    1 ≤ T.traceDifference := by
  have hn := poly_antiperiod_two_le T he R.antiperiod_pos R.antiperiod
  have hcyc := ObservationCones.A_cyclic_of_reachable_top _ T.polySystem_reachable
  refine ⟨R.interior_nonempty hn hcyc, R.interior_closure hn hcyc,
    R.closure_salient hn hcyc (poly_forward_observable T),
    R.salient hn hcyc (poly_forward_observable T), ?_⟩
  have h := R.c_X_pow_nonneg (k := 1) (by omega) hn R.seed
  rw [pow_one] at h
  have hmodel : 0 ≤ T.system.c (T.system.X T.e) := by
    change 0 ≤ T.system.c (T.modelX T.e)
    rw [← T.polyToModel_e, ← T.polyToModel_X, T.polyToModel_c]
    exact h
  rw [T.model_c_X_e] at hmodel
  linarith

/-- The least closed certificate has exactly the closed conic hull of the
monoid orbit in Definition 3.9(a) as its carrier. -/
theorem rawEven_minimal (T : Triple) (he : Even T.d) {n : ℕ}
    (R : RawEvenFiniteCert T.spectralPair.polySystem n) :
    ∃ P : Reversible.SymplecticPhasedTable T.spectralPair.polySystem n,
      P.C = closedHull {v | Reversible.PhasedMonoidOrbit T.spectralPair.polySystem n v} ∧
      ∀ R' : RawEvenFiniteCert T.spectralPair.polySystem n, P.C ≤ R'.C.closure := by
  let S := T.spectralPair.polySystem
  let Q := R.toEvenPhased (poly_antiperiod_two_le T he R.antiperiod_pos R.antiperiod)
    (ObservationCones.A_cyclic_of_reachable_top _ T.polySystem_reachable)
  let P := Reversible.canonicalSymplecticPhased (poly_reduced T) R.antiperiod_pos R.antiperiod
    R.least_antiperiod Q.generated_signs
  refine ⟨P, ?_, fun R' => R'.minimal_le_closure⟩
  change closedHull (Reversible.PhasedGeneratedSet S n) = _
  apply congrArg closedHull
  ext v
  exact (Reversible.phasedMonoidOrbit_iff_generated S R.antiperiod v).symm

/-- Characterize raw odd certificates by positivity on the signed group
orbit in Definition 3.1. Degree one is treated below. -/
theorem rawOdd_iff_positive (T : Triple) (ho : Odd T.d) (hd : 3 ≤ T.d)
    {m : ℕ} (hm : 0 < m) (hp : T.spectralPair.polySystem.X.toLinearMap ^ m = LinearMap.id)
    (least : ∀ k, 0 < k → T.spectralPair.polySystem.X.toLinearMap ^ k = LinearMap.id → m ≤ k) :
    Nonempty (RawOddFiniteCert T.spectralPair.polySystem T.d m) ↔
      T.spectralPair.polySystem.PositiveOdd := by
  let S := T.spectralPair.polySystem
  have hν : S.ν = -1 := ho.neg_one_pow
  constructor
  · rintro ⟨R⟩
    exact S.positiveOdd_of_oddPhased hν R.toOddPhased
  · intro hpos
    exact ⟨RawOddFiniteCert.ofOddPhased
      (minimalOddFiniteCone_oddPhased S hν hpos hd ho hm hp least)⟩

/-- Geometry for every odd certificate in dimension at least three. -/
theorem rawOdd_geometry (T : Triple) {m : ℕ}
    (R : RawOddFiniteCert T.spectralPair.polySystem T.d m) :
    (interior (R.C : Set (degreeLT ℝ T.d))).Nonempty ∧
    interior (R.C.closure : Set (degreeLT ℝ T.d)) = interior (R.C : Set (degreeLT ℝ T.d)) ∧
    Salient (R.C.closure : Set (degreeLT ℝ T.d)) ∧ Salient (R.C : Set (degreeLT ℝ T.d)) := by
  have hν : T.spectralPair.polySystem.ν = -1 := R.dimension_odd.neg_one_pow
  have hcyc := ObservationCones.A_cyclic_of_reachable_top _ T.polySystem_reachable
  exact ⟨R.interior_nonempty hν hcyc, R.interior_closure hν hcyc,
    R.closure_salient (poly_forward_observable T), R.salient (poly_forward_observable T)⟩

/-- The least closed odd certificate inherits separation from any raw one,
and its phase sum is the full signed orbit cone. -/
theorem rawOdd_minimal (T : Triple) {m : ℕ}
    (R : RawOddFiniteCert T.spectralPair.polySystem T.d m) :
    let S := T.spectralPair.polySystem
    ∃ P : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h T.d m,
      P.C = minimalOddFiniteCone S m ∧
      (∀ R' : RawOddFiniteCert S T.d m, P.C ≤ R'.C.closure) ∧
      (R.Separated → P.Separated) ∧
      S.oddOrbitCone = (Finset.range m).sup fun k => P.C.map (S.X.toLinearMap ^ k) := by
  let S := T.spectralPair.polySystem
  have hν : S.ν = -1 := R.dimension_odd.neg_one_pow
  have hcyc := ObservationCones.A_cyclic_of_reachable_top _ T.polySystem_reachable
  have hpos := S.positiveOdd_of_oddPhased hν R.toOddPhased
  exact ⟨minimalOddFiniteCone_oddPhased S hν hpos R.dimension_at_least_three R.dimension_odd
    R.period_pos R.period R.least_period, rfl, fun R' => R'.minimal_le_closure,
    R.minimal_separated hν hpos hcyc,
    oddOrbitCone_eq_sup_minimalOddFiniteCone S hν hpos (poly_observation_separates T)
      R.period_pos R.period⟩

/-- In degree one the shift fixes every constant polynomial. -/
private theorem degree_one_shift (T : Triple) (hd : T.d = 1) :
    T.spectralPair.polySystem.X.toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change T.spectralPair.polyXMap v = v
  apply Subtype.ext
  ext k
  by_cases hk : k = 0
  · subst k
    rw [SpectralPair.polyXMap_val, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      T.spectralPair.g_coeff_zero, Polynomial.coeff_X_mul_zero, mul_one, sub_zero,
      show T.d - 1 = 0 by omega]
  · rw [mem_degreeLT_iff_coeff.mp (T.spectralPair.polyXMap v).property k (by omega),
      mem_degreeLT_iff_coeff.mp v.property k (by omega)]

/-- In degree one, any cone containing e with c ≥ 0 is already the
closed seed ray. It is the separated period-one table and both orbit cones. -/
theorem degree_one_prescribed_cone (T : Triple) (hd : T.d = 1)
    (C : PointedCone ℝ (degreeLT ℝ T.d)) (he : T.spectralPair.polySystem.e ∈ C)
    (hc : ∀ v ∈ C, 0 ≤ T.spectralPair.polySystem.c v) :
    let S := T.spectralPair.polySystem
    (∀ v, v ∈ C ↔ 0 ≤ S.c v) ∧ Salient (C : Set (degreeLT ℝ T.d)) ∧
    C = minimalOddFiniteCone S 1 ∧ C = S.oddOrbitCone ∧
    ∃ P : Reversible.OrthogonalFiniteOrderTable S 1, P.C = C ∧ P.Disjoint := by
  let S := T.spectralPair.polySystem
  have hν : S.ν = -1 := by change (-1 : ℝ) ^ T.d = -1; rw [hd, pow_one]
  have hrank : Module.finrank ℝ (degreeLT ℝ T.d) = 1 := by rw [finrank_degreeLT, hd]
  have hline (v : degreeLT ℝ T.d) : S.c v • S.e = v := by
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hrank S.e_ne_zero v
    rw [map_smul, S.c_e, smul_eq_mul, mul_one]
  have hmem (v : degreeLT ℝ T.d) : v ∈ C ↔ 0 ≤ S.c v :=
    ⟨hc v, fun hv => (hline v) ▸ C.smul_mem hv he⟩
  have hclosed : IsClosed (C : Set (degreeLT ℝ T.d)) := by
    have hset : (C : Set (degreeLT ℝ T.d)) = {v | 0 ≤ S.c v} := Set.ext hmem
    rw [hset]
    exact isClosed_le continuous_const S.c.continuous_of_finiteDimensional
  have hE (v : degreeLT ℝ T.d) : S.E v = -v := by
    conv_lhs => rw [← hline v, map_smul, S.E_e, hν, neg_one_smul, smul_neg, hline]
  let P : Reversible.OrthogonalFiniteOrderTable S 1 :=
    { period_pos := by decide
      period := by rw [pow_one]; exact degree_one_shift T hd
      least_period := fun _ hk _ => hk
      C := C
      closed_C := hclosed
      seed := he
      c_C := hc
      h_C := fun v hv => by rw [S.h_eq_neg_c_E, hE, map_neg, neg_neg]; exact hc v hv
      negE_C_eq := by simp only [hE, neg_neg, Set.image_id']
      c_Y := fun _ hk hl => by omega
      h_Y := fun _ hk hl => by omega
      negU_Y := fun _ hk hl => by omega }
  have hpos := S.positiveOdd_of_oddPhased hν P.toLegacy
  have horbit : C = S.oddOrbitCone := le_antisymm
    (fun v hv => (hline v) ▸ S.oddOrbitCone.smul_mem (hc v hv) S.e_mem_oddOrbitCone)
    (fun v hv => (hmem v).mpr (S.c_nonneg_oddOrbitCone hpos v hv))
  have hsep := poly_observation_separates T
  have hmin : C = minimalOddFiniteCone S 1 := by
    rw [horbit, oddOrbitCone_eq_sup_minimalOddFiniteCone S hν hpos hsep P.period_pos P.period]
    simp
    ext v
    simp [PointedCone.mem_map]
  refine ⟨hmem, ?_, hmin, horbit, P, rfl, ?_, fun k hk hk1 => by omega⟩
  · rw [horbit]
    exact S.oddOrbitCone_salient hpos hsep
  · change (interior (C : Set (degreeLT ℝ T.d))).Nonempty
    rw [horbit]
    apply S.oddOrbitCone_interior_nonempty
    simpa only [LinearEquiv.pow_apply, Module.End.pow_apply] using
      ObservationCones.A_cyclic_of_reachable_top S T.polySystem_reachable

end HGM.Monoid.PolynomialModelBridge
