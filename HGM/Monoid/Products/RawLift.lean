import HGM.Core.FreeGroups.PingPongOddLinear
import HGM.Monoid.Triples.PolynomialModelBridge
import HGM.Monoid.Triples.RawFiniteCones

/-!
# Corollary 4.5(b) for the supplied convex cone

The returns take place in the lift of the original cone. Inclusion into the
lift of its closure then gives the signs and separation.
-/

noncomputable section

namespace HGM.Monoid.PolynomialModelBridge

open HGM ConeSystems Coupled Composition HGM.Monoid.ConeSupplements

/-- The product return lemma uses only the algebraic fields of the base table.
Use the discrete topology locally to instantiate that lemma on the original
cone. No topological conclusion is drawn from this auxiliary table. -/
private theorem raw_firstLift_return {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : RankOneSystem V) (hS : S.ν = 1) {n : ℕ} (R : RawEvenFiniteCert S n)
    {v : ℝ × V} (hv : v ∈ oddEvenC constantFactor S constantInvariant.Z R.C)
    (k : ℕ) (hk : 0 < k) (hkn : k < 2 * n) :
    -(coupled constantFactor S).U (((coupled constantFactor S).X ^ k) v) ∈
      oddEvenC constantFactor S constantInvariant.Z R.C := by
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  let L : EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ n :=
    { antiperiod_pos := R.antiperiod_pos
      antiperiod := R.antiperiod
      least_antiperiod := R.least_antiperiod
      C := R.C
      closed_C := isClosed_discrete _
      interior_C := by
        rw [(isOpen_discrete _).interior_eq]
        exact ⟨S.e, R.seed⟩
      seed := R.seed
      c_C := R.c_C
      phi_C := R.phi_C
      c_Y := fun _ hi hin _ hw => (R.c_h_evenPhase_nonneg hi hin hw).1
      h_Y := fun _ hi hin _ hw => (R.c_h_evenPhase_nonneg hi hin hw).2
      U_C := fun _ hw => R.U_mem hw
      negU_Y := by
        rintro i hi hin _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact R.negU_X_C i hi hin w hw
        · exact R.negU_X_E_C i hi hin w hw }
  have hper : constantFactor.X.toLinearMap ^ n = 1 := by
    have hx : constantFactor.X.toLinearMap = 1 := LinearMap.ext fun _ => rfl
    rw [hx, one_pow]
  exact CompositionFiniteReturn.return_all constantFactor S rfl hS constantInvariant L hper
    hv k hk hkn

variable (T : Triple)

private theorem bezoutLiftEquiv_X_pow (k : ℕ) (p : ℝ × Polynomial.degreeLT ℝ T.d) :
    bezoutLiftEquiv T (((coupled constantFactor T.spectralPair.polySystem).X ^ k) p) =
      ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X.toLinearMap ^ k)
        (bezoutLiftEquiv T p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', LinearEquiv.mul_apply, Module.End.mul_apply,
      bezoutLiftEquiv_X, ih]
    rfl

/-- Inclusion of base cones gives inclusion of their Bézout lifts. -/
theorem liftBezoutCone_mono {C D : PointedCone ℝ (Polynomial.degreeLT ℝ T.d)}
    (h : C ≤ D) : liftBezoutCone T C ≤ liftBezoutCone T D := by
  rintro _ ⟨p, ⟨hz, hu, hw⟩, rfl⟩
  exact ⟨p, ⟨hz, h hu, h hw⟩, rfl⟩

variable (hT : Even T.d) {n : ℕ} (R : RawEvenFiniteCert T.spectralPair.polySystem n)

private def closedBase :=
  R.toEvenPhased (poly_antiperiod_two_le T hT R.antiperiod_pos R.antiperiod)
    (ObservationCones.A_cyclic_of_reachable_top _ T.polySystem_reachable)

private theorem lift_le_closedLift :
    liftBezoutCone T R.C ≤ (lift_poly_oddPhased T hT (closedBase T hT R)).C := by
  rw [lift_poly_oddPhased_C]
  exact liftBezoutCone_mono T subset_closure

/-- Corollary 4.5(b). The exact Bézout lift of the given cone is a convex
odd finite-order certificate of least period `2n`. -/
def lift_poly_rawOddFiniteCert :
    RawOddFiniteCert (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem
      (1 + T.d) (2 * n) :=
  let P := lift_poly_oddPhased T hT (closedBase T hT R)
  { dimension_at_least_three := P.dimension_at_least_three
    dimension_odd := P.dimension_odd
    period_pos := P.period_pos
    period := P.period
    least_period := P.least_period
    C := liftBezoutCone T R.C
    seed := by
      refine ⟨_, oddEvenC_seed constantFactor T.spectralPair.polySystem rfl
        constantInvariant R.C R.seed, ?_⟩
      exact bezoutLiftEquiv_e T
    c_C := fun v hv => P.c_C v (lift_le_closedLift T hT R hv)
    h_C := fun v hv => P.h_C v (lift_le_closedLift T hT R hv)
    negE_C_eq := by
      let S := (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem
      have hneg : ∀ v ∈ liftBezoutCone T R.C, -(S.E v) ∈ liftBezoutCone T R.C := by
        rintro _ ⟨p, hp, rfl⟩
        refine ⟨_, oddEvenC_negE constantFactor T.spectralPair.polySystem hT.neg_one_pow
          constantInvariant hp, ?_⟩
        exact (map_neg (bezoutLiftEquiv T) _).trans (congrArg Neg.neg (bezoutLiftEquiv_E T p))
      apply Set.Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact hneg v hv
      · intro v hv
        refine ⟨-(S.E v), hneg v hv, ?_⟩
        change -(S.E (-(S.E v))) = v
        rw [map_neg, neg_neg, S.E_involutive]
    negU_Y := by
      rintro k hk hkn _ ⟨p, hp, rfl⟩
      refine ⟨_, raw_firstLift_return T.spectralPair.polySystem hT.neg_one_pow R hp k hk hkn, ?_⟩
      have h := bezoutLiftEquiv_U T (((coupled constantFactor T.spectralPair.polySystem).X ^ k) p)
      rw [bezoutLiftEquiv_X_pow] at h
      exact (map_neg (bezoutLiftEquiv T) _).trans (congrArg Neg.neg h) }

/-- The carrier in the symmetric Ψ₊ coordinates is the lift of the supplied cone. -/
theorem lift_poly_rawOddFiniteCert_C_bezout :
    (lift_poly_rawOddFiniteCert T hT R).C = liftBezoutCone T R.C := rfl

/-- In the original Bézout coordinates Ψ the carrier uses `R.C` in both tests. -/
theorem lift_poly_rawOddFiniteCert_C :
    (lift_poly_rawOddFiniteCert T hT R).C = liftUnshearedCone T R.C :=
  liftBezoutCone_eq_liftUnshearedCone T hT R.C

/-- The first return generates a spanning orbit in the given lift. -/
theorem lift_poly_rawOddFiniteCert_interior_nonempty :
    (interior ((lift_poly_rawOddFiniteCert T hT R).C :
      Set (Polynomial.degreeLT ℝ (Triple.elementary.d + T.d)))).Nonempty := by
  apply (lift_poly_rawOddFiniteCert T hT R).interior_nonempty
  · change Triple.elementary.nu * T.nu = -1
    rw [Triple.elementary_nu, show T.nu = 1 from hT.neg_one_pow, mul_one]
  · exact ObservationCones.A_cyclic_of_reachable_top _ (liftProduct_polySystem_reachable T)

/-- Each nontrivial phase has interior disjoint from that of the given lift. -/
theorem lift_poly_rawOddFiniteCert_separated :
    (lift_poly_rawOddFiniteCert T hT R).Separated := by
  intro k hk hkn
  have hsep := (lift_poly_oddPhased_separated T hT (closedBase T hT R)).2 k hk hkn
  apply hsep.mono
  · exact interior_mono (lift_le_closedLift T hT R)
  · exact interior_mono (Set.image_mono (lift_le_closedLift T hT R))

open Polynomial

/-- Equal polynomial data give the same certificate after identifying the two
degree bounds. The identification preserves the underlying polynomial. -/
private theorem transport_rawOddFiniteCert {d d' m : ℕ}
    (P : SpectralPair d) (Q : SpectralPair d') (hd : d = d')
    (hf : P.f = Q.f) (hg : P.g = Q.g)
    (A : RawOddFiniteCert P.polySystem d m) (hs : A.Separated) :
    ∃ B : RawOddFiniteCert Q.polySystem d' m,
      (∀ v : degreeLT ℝ d', v ∈ B.C ↔
        ∃ w : degreeLT ℝ d, w ∈ A.C ∧ (w : ℝ[X]) = (v : ℝ[X])) ∧ B.Separated := by
  subst d'
  have hν : P.ν = Q.ν := P.ν_eq_pow.trans Q.ν_eq_pow.symm
  have heq : P = Q := by
    cases P
    cases Q
    cases hf
    cases hg
    cases hν
    rfl
  subst Q
  refine ⟨A, ?_, hs⟩
  intro v
  constructor
  · exact fun hv => ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, he⟩
    exact (Subtype.ext he : w = v) ▸ hw

/-- Corollary 4.5(b) on the polynomial system of `T.lift`, with the
Bézout formula for the carrier of the separated certificate. -/
theorem exists_lift_rawOddFiniteCert (hT : Even T.d) {n : ℕ}
    (R : RawEvenFiniteCert T.spectralPair.polySystem n) :
    ∃ P : RawOddFiniteCert T.lift.spectralPair.polySystem T.lift.d (2 * n),
      (∀ v : degreeLT ℝ T.lift.d, v ∈ P.C ↔
        ∃ (z : ℝ) (u : degreeLT ℝ T.d), 0 ≤ z ∧ u ∈ R.C ∧
          -T.spectralPair.polySystem.E u + (2 * z) • T.spectralPair.poly_e ∈ R.C ∧
          (v : ℝ[X]) = C ((T.g.eval 1)⁻¹ * z) * T.f + C (2⁻¹ : ℝ) * (X + 1) * (u : ℝ[X])) ∧
        P.Separated := by
  obtain ⟨P, hP, hs⟩ := transport_rawOddFiniteCert
    (Triple.elementary.spectralPair.productPair T.spectralPair) T.lift.spectralPair
    (Nat.add_comm 1 T.d)
    (by simp [SpectralPair.productPair, Triple.lift_f, Triple.elementary_f])
    (by simp [SpectralPair.productPair, Triple.lift_g, Triple.elementary_g])
    (lift_poly_rawOddFiniteCert T hT R) (lift_poly_rawOddFiniteCert_separated T hT R)
  refine ⟨P, ?_, hs⟩
  intro v
  rw [hP, lift_poly_rawOddFiniteCert_C]
  constructor
  · rintro ⟨_, ⟨⟨z, u⟩, ⟨hz, hu, hEu⟩, rfl⟩, he⟩
    exact ⟨z, u, hz, hu, hEu, he.symm.trans (unshearedLiftMap_val T z u)⟩
  · rintro ⟨z, u, hz, hu, hEu, he⟩
    exact ⟨unshearedLiftMap T (z, u), ⟨(z, u), ⟨hz, hu, hEu⟩, rfl⟩,
      (unshearedLiftMap_val T z u).trans he.symm⟩

/-- The same raw polynomial certificate implies positivity at every
positive lift height (Corollary 4.5(b)). -/
theorem rawEven_raise_positiveAdmissible (hT : Even T.d) {n : ℕ}
    (R : RawEvenFiniteCert T.spectralPair.polySystem n) (k : ℕ) (hk : 0 < k) :
    (T.raise k).PositiveAdmissible := by
  obtain ⟨P, _⟩ := lift_oddFiniteOrderSystem_from_poly T hT (closedBase T hT R)
  rw [T.raise_from_lift k hk]
  exact T.lift.raise_positiveAdmissible
    (T.lift.oddPhased_positiveAdmissible P.dimension_odd P) (k - 1)

end HGM.Monoid.PolynomialModelBridge
