import HGM.Monoid.Products.CompositionFiniteSigns
import HGM.Monoid.Products.CompositionFiniteReturn
import HGM.Core.Reversible.RankOnePositivity

/-!
# Products with a phased base

The positivity assertion of `thm:products` (b), on the actual ordered
rank-one realization.  The phase signs, returns, doubled period and word
normal form are all proved, rather than assumed as an output certificate.
-/

namespace HGM.ProductsFinite

open HGM.ConeSystems HGM.Coupled HGM.Composition

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- The finite-base product is positive on its full signed group orbit
under the manuscript's matching-order hypothesis. -/
theorem positive (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hT : T.ν = 1) (hpos : S.PositiveOdd) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) (hperiod : S.X.toLinearMap ^ n = 1) :
    (coupled S T).PositiveOdd := by
  let K := S.oddInvariantOrbitCone hS hpos
  have hν : (coupled S T).ν = -1 := by simp [hS,hT]
  apply ((coupled S T).positiveOdd_iff_signedOrbit hν).mpr
  intro v hv
  apply FinitePhaseOrbit.signedOrbit_nonnegative
    (D := (oddEvenC S T K.Z L.C : Set (V × W)))
    (by have := L.antiperiod_pos; omega)
    (coupled_X_pow_two_mul S T n hperiod L.antiperiod)
    ((coupled S T).U_involutive_of_odd hν) _
    (oddEvenC_seed S T hS K L.C L.seed) _ _ hv
  · simpa only [hν, neg_one_smul] using (coupled S T).U_e
  · intro k hk w hw
    exact CompositionFiniteSigns.observation_nonneg S T K hT L hperiod hw k
  · intro k hk hkn w hw
    exact CompositionFiniteReturn.return_all S T hS hT K L hperiod hw k hk hkn

omit [FiniteDimensional ℝ W] in
/-- The first lift of a positive phased base is positive.  The constant
factor has identity shift, so the matching-order condition is automatic. -/
theorem firstLift_positive (T : RankOneSystem W) (hT : T.ν = 1) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) :
    (coupled constantFactor T).PositiveOdd := by
  have hpos : constantFactor.PositiveOdd :=
    constantFactor.positiveOdd_of_oddInvariant rfl constantInvariant
  apply positive constantFactor T rfl hT hpos L
  change (1 : Module.End ℝ ℝ) ^ n = 1
  exact one_pow n

/-- The explicit finite-base product cone is closed. -/
theorem cone_closed (S : RankOneSystem V) (T : RankOneSystem W)
    (hS : S.ν = -1) (hpos : S.PositiveOdd) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) :
    IsClosed (oddEvenC S T (S.oddInvariantOrbitCone hS hpos).Z L.C : Set (V × W)) := by
  apply oddEvenC_isClosed
  · exact S.c.continuous_of_finiteDimensional
  · exact S.h.continuous_of_finiteDimensional
  · exact T.E.toLinearMap.continuous_of_finiteDimensional
  · exact S.oddOrbitCone_closed
  · exact L.closed_C

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The separating form is nonnegative on the product cone. -/
theorem separator_nonneg (S : RankOneSystem V) (T : RankOneSystem W)
    (K : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (hT : T.ν = 1) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) :
    0 ≤ secondCorrection T v := by
  have hi := L.phi_C _ hv.2.1
  simpa only [map_add, map_smul, T.φ_e, hT, sub_self, smul_zero, add_zero] using hi

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The same form is nonpositive on every nonzero phase. -/
theorem separator_nonpos (S : RankOneSystem V) (T : RankOneSystem W)
    (K : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    (hT : T.ν = 1) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) (hperiod : S.X.toLinearMap ^ n = 1)
    {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) (k : ℕ) (hk : 0 < k) (hkn : k < 2*n) :
    secondCorrection T (((coupled S T).X ^ k) v) ≤ 0 :=
  CompositionFiniteReturn.phi_second_shift_nonpos S T hT K L hperiod hv k hk hkn

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- For a genuine base (`n≥2`), the separator is already strictly
negative at the first shifted seed. -/
theorem separator_X_seed (S : RankOneSystem V) (T : RankOneSystem W)
    (hT : T.ν = 1) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) (hn : 2 ≤ n) :
    secondCorrection T ((coupled S T).X (coupled S T).e) ≤ -1 := by
  have hx : T.X T.e ∈ evenPhase T.X.toLinearMap T.E.toLinearMap L.C 1 := by
    left
    exact ⟨T.e,L.seed,rfl⟩
  have hc := L.c_Y 1 (by omega) (by omega) _ hx
  change 0 ≤ T.c (T.X T.e) at hc
  simp only [secondCorrection_apply, coupled_X_apply, coupled_e,
    T.X.map_zero, S.c_e, one_smul, zero_add, map_add, T.φ_e,
    hT, sub_self, zero_add, RankOneSystem.φ_apply, T.h_X, T.c_e]
  linarith

end HGM.ProductsFinite
