import HGM.Monoid.Products.ProductsFinite
import HGM.Core.Reversible.ObservationCones
import HGM.Monoid.Products.SeparatorDimension

/-!
# The separated finite-base cone on reachable states

The final cone construction in `thm:products` (b), before transporting it
through the injective observation map.  The cone is the actual restriction
of the displayed product cone to the cyclic reachable realization.
-/

noncomputable section
namespace HGM.ProductsFiniteReachable

open HGM.ConeSystems HGM.Coupled HGM.Composition HGM.ObservationCones

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- Natural powers of the restricted shift are the restrictions of natural powers. -/
theorem coe_X_pow {M : Type*} [AddCommGroup M] [Module ℝ M]
    (P : RankOneSystem M) (k : ℕ) (v : P.reachable) :
    (((reachableSystem P).X ^ k) v : M) = (P.X ^ k) (v : M) := by
  have h := (reachableInclusion P).map_X_zpow (k : ℤ) v
  simpa only [zpow_natCast] using h

variable (S : RankOneSystem V) (T : RankOneSystem W)

/-- The exact product cone restricted to the reachable states. -/
def cone (hS : S.ν = -1) (hpos : S.PositiveOdd) {n : ℕ}
    (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ n) : PointedCone ℝ (coupled S T).reachable :=
  (oddEvenC S T (S.oddInvariantOrbitCone hS hpos).Z L.C).comap
    (coupled S T).reachable.subtype

/-- The manuscript separator on the reachable subspace. -/
def separator : Module.Dual ℝ (coupled S T).reachable :=
  (secondCorrection T).comp (coupled S T).reachable.subtype

variable (hS : S.ν = -1) (hT : T.ν = 1) (hpos : S.PositiveOdd) {n : ℕ}
  (L : EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
    T.e T.c T.h T.φ n) (hperiod : S.X.toLinearMap ^ n = 1)

/-- The restriction is closed in its reachable ambient space. -/
theorem cone_closed : IsClosed (cone S T hS hpos L : Set (coupled S T).reachable) :=
  (ProductsFinite.cone_closed S T hS hpos L).preimage continuous_subtype_val

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
include L hperiod in
/-- The reachable product has doubled period. -/
theorem period : (reachableSystem (coupled S T)).X ^ (2*n) = 1 := by
  have hp := coupled_X_pow_two_mul S T n hperiod L.antiperiod
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  rw [coe_X_pow, hp]
  rfl

omit [FiniteDimensional ℝ W] in
/-- The exact distinguished reachable seed lies in the restricted cone. -/
theorem seed : (reachableSystem (coupled S T)).e ∈ cone S T hS hpos L :=
  oddEvenC_seed S T hS (S.oddInvariantOrbitCone hS hpos) L.C L.seed

omit [FiniteDimensional ℝ W] in
include hT in
/-- The restriction remains invariant under signed reversal. -/
theorem negE_mem {v : (coupled S T).reachable} (hv : v ∈ cone S T hS hpos L) :
    -(reachableSystem (coupled S T)).E v ∈ cone S T hS hpos L :=
  oddEvenC_negE S T hT (S.oddInvariantOrbitCone hS hpos) hv

omit [FiniteDimensional ℝ W] in
include hT hperiod in
/-- Both observations are nonnegative at every phase of the reachable cone. -/
theorem phase_signs {v : (coupled S T).reachable} (hv : v ∈ cone S T hS hpos L)
    (k : ℕ) :
    0 ≤ (reachableSystem (coupled S T)).c
      (((reachableSystem (coupled S T)).X ^ k) v) ∧
    0 ≤ (reachableSystem (coupled S T)).h
      (((reachableSystem (coupled S T)).X ^ k) v) := by
  have hp := CompositionFiniteSigns.observations_nonneg_zpow S T
    (S.oddInvariantOrbitCone hS hpos) hT L hperiod hv (k : ℤ)
  rw [zpow_natCast] at hp
  constructor
  · change 0 ≤ (coupled S T).c
      ((((reachableSystem (coupled S T)).X ^ k) v : (coupled S T).reachable) : V × W)
    rw [coe_X_pow]
    exact hp.1
  · rw [← (reachableInclusion (coupled S T)).pull_h]
    change 0 ≤ (coupled S T).h
      ((((reachableSystem (coupled S T)).X ^ k) v : (coupled S T).reachable) : V × W)
    rw [coe_X_pow]
    exact hp.2

omit [FiniteDimensional ℝ W] in
include hT hperiod in
/-- Every proper phase has the required rank-one return on the reachable cone. -/
theorem phase_return {v : (coupled S T).reachable} (hv : v ∈ cone S T hS hpos L)
    (k : ℕ) (hk : 0 < k) (hkn : k < 2*n) :
    -(reachableSystem (coupled S T)).U
      (((reachableSystem (coupled S T)).X ^ k) v) ∈ cone S T hS hpos L := by
  change -(((reachableSystem (coupled S T)).U
    (((reachableSystem (coupled S T)).X ^ k) v) : (coupled S T).reachable) : V × W) ∈
      oddEvenC S T (S.oddInvariantOrbitCone hS hpos).Z L.C
  rw [reachableU_coe, coe_X_pow]
  exact CompositionFiniteReturn.return_all S T hS hT
    (S.oddInvariantOrbitCone hS hpos) L hperiod hv k hk hkn

include hT hperiod in
/-- Cyclicity of the reachable `A` orbit forces nonempty interior. -/
theorem interior_nonempty :
    (interior (cone S T hS hpos L : Set (coupled S T).reachable)).Nonempty := by
  let R := reachableSystem (coupled S T)
  apply Separation.interior_nonempty_of_cyclic (cone S T hS hpos L)
    R.A.toLinearMap R.e (seed S T hS hpos L)
  · intro v hv
    change -R.U (R.X v) ∈ cone S T hS hpos L
    simpa only [pow_one] using phase_return S T hS hT hpos L hperiod hv 1
      (by omega) (by have hn := L.antiperiod_pos; omega)
  · exact A_cyclic_of_reachable_top R (reachableSystem_reachable (coupled S T))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The separator vanishes at the distinguished reachable seed. -/
theorem separator_seed : separator S T (reachableSystem (coupled S T)).e = 0 := by
  change T.φ (0 : W) = 0
  exact map_zero T.φ

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
include hT L in
/-- The shifted reachable seed has strictly negative separator value. -/
theorem separator_shifted_seed (hn : 2 ≤ n) :
    separator S T ((reachableSystem (coupled S T)).X
      (reachableSystem (coupled S T)).e) ≤ -1 :=
  ProductsFinite.separator_X_seed S T hT L hn

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
include hT L in
/-- The separating functional is nonzero already on the shifted reachable seed. -/
theorem separator_ne_zero (hn : 2 ≤ n) : separator S T ≠ 0 := by
  intro hz
  have heq : separator S T
      ((reachableSystem (coupled S T)).X (reachableSystem (coupled S T)).e) = 0 := by
    rw [hz]
    rfl
  change secondCorrection T ((coupled S T).X (coupled S T).e) = 0 at heq
  have hneg := ProductsFinite.separator_X_seed S T hT L hn
  linarith

omit [FiniteDimensional ℝ W] in
include hT in
/-- The separator is nonnegative on the restricted cone. -/
theorem separator_nonneg {v : (coupled S T).reachable} (hv : v ∈ cone S T hS hpos L) :
    0 ≤ separator S T v :=
  ProductsFinite.separator_nonneg S T (S.oddInvariantOrbitCone hS hpos) hT L hv

omit [FiniteDimensional ℝ W] in
include hT hperiod in
/-- The separator is nonpositive on every proper phase. -/
theorem separator_nonpos {v : (coupled S T).reachable} (hv : v ∈ cone S T hS hpos L)
    (k : ℕ) (hk : 0 < k) (hkn : k < 2*n) :
    separator S T (((reachableSystem (coupled S T)).X ^ k) v) ≤ 0 := by
  change secondCorrection T
    ((((reachableSystem (coupled S T)).X ^ k) v : (coupled S T).reachable) : V × W) ≤ 0
  rw [coe_X_pow]
  exact ProductsFinite.separator_nonpos S T (S.oddInvariantOrbitCone hS hpos)
    hT L hperiod hv k hk hkn

include hT hperiod in
omit [FiniteDimensional ℝ W] in
/-- Every proper phase is separated from the reachable cone. -/
theorem disjoint_phases (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k) (hkn : k < 2*n) :
    Disjoint (interior (cone S T hS hpos L : Set (coupled S T).reachable))
      (interior ((fun v => ((reachableSystem (coupled S T)).X ^ k) v) ''
        (cone S T hS hpos L : Set (coupled S T).reachable))) := by
  apply Separation.disjoint_interiors (separator S T) (separator_ne_zero S T hT L hn)
  · exact fun v hv => separator_nonneg S T hS hT hpos L hv
  · rintro _ ⟨v,hv,rfl⟩
    exact separator_nonpos S T hS hT hpos L hperiod hv k hk hkn

include hS hT hpos L hperiod in
/-- The doubled period is the least positive period on the reachable realization. -/
theorem least_period (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k)
    (hp : (reachableSystem (coupled S T)).X ^ k = 1) : 2*n ≤ k :=
  Separation.period_lower_bound_of_separation _ _ (2*n)
    (interior_nonempty S T hS hT hpos L hperiod)
    (fun j hj hjn => disjoint_phases S T hS hT hpos L hperiod hn j hj hjn) k hk hp

include hS hT hpos L hperiod in
/-- The exact cone on the reachable realization is a finite odd finite-order cone certificate.
The explicit dimension arguments are supplied by the canonical model bridge. -/
def phased (hn : 2 ≤ n) (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    OddFiniteOrder (reachableSystem (coupled S T)).X.toLinearMap
      (reachableSystem (coupled S T)).U.toLinearMap
      (reachableSystem (coupled S T)).E.toLinearMap
      (reachableSystem (coupled S T)).e (reachableSystem (coupled S T)).c
      (reachableSystem (coupled S T)).h d (2*n) where
  dimension_at_least_three := hd
  dimension_odd := hodd
  period_pos := by omega
  period := by
    rw [← equiv_pow_toLinearMap, period S T L hperiod]
    rfl
  least_period := by
    intro k hk hp
    apply least_period S T hS hT hpos L hperiod hn k hk
    apply LinearEquiv.toLinearMap_injective
    rw [equiv_pow_toLinearMap]
    exact hp
  C := cone S T hS hpos L
  closed_C := cone_closed S T hS hpos L
  seed := seed S T hS hpos L
  c_C := by
    intro v hv
    simpa only [pow_zero, LinearEquiv.coe_one, id_eq] using
      (phase_signs S T hS hT hpos L hperiod hv 0).1
  h_C := by
    intro v hv
    simpa only [pow_zero, LinearEquiv.coe_one, id_eq] using
      (phase_signs S T hS hT hpos L hperiod hv 0).2
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact negE_mem S T hS hT hpos L hv
    · intro v hv
      refine ⟨-(reachableSystem (coupled S T)).E v, negE_mem S T hS hT hpos L hv, ?_⟩
      change -((reachableSystem (coupled S T)).E (-((reachableSystem (coupled S T)).E v))) = v
      rw [map_neg, (reachableSystem (coupled S T)).E_involutive, neg_neg]
  c_Y := by
    rintro k hk hkn _ ⟨v,hv,rfl⟩
    rw [← equiv_pow_toLinearMap]
    exact (phase_signs S T hS hT hpos L hperiod hv k).1
  h_Y := by
    rintro k hk hkn _ ⟨v,hv,rfl⟩
    rw [← equiv_pow_toLinearMap]
    exact (phase_signs S T hS hT hpos L hperiod hv k).2
  negU_Y := by
    rintro k hk hkn _ ⟨v,hv,rfl⟩
    rw [← equiv_pow_toLinearMap]
    exact phase_return S T hS hT hpos L hperiod hv k hk hkn

include hT in
/-- The finite-order cone certificate is separated. -/
theorem phased_separated (hn : 2 ≤ n) (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (phased S T hS hT hpos L hperiod hn d hd hodd).Separated := by
  refine ⟨interior_nonempty S T hS hT hpos L hperiod, ?_⟩
  intro k hk hkn
  simpa only [oddPhase, ← equiv_pow_toLinearMap] using
    disjoint_phases S T hS hT hpos L hperiod hn k hk hkn


include hT L in
/-- The actual reachable dimension is at least two, as certified by the separator. -/
theorem finrank_two_le (hn : 2 ≤ n) :
    2 ≤ Module.finrank ℝ (coupled S T).reachable := by
  let R := reachableSystem (coupled S T)
  apply SeparatorDimension.finrank_two_le_of_observed_separator R.c (separator S T)
    R.c_e (separator_seed S T) (x := R.X R.e)
  intro hz
  have h := separator_shifted_seed S T hT L hn
  rw [hz] at h
  norm_num at h

include hT L in
/-- If the actual reachable dimension is odd, the separator forces it to be at least three. -/
theorem finrank_three_le (hn : 2 ≤ n)
    (hodd : Odd (Module.finrank ℝ (coupled S T).reachable)) :
    3 ≤ Module.finrank ℝ (coupled S T).reachable := by
  have htwo := finrank_two_le S T hT L hn
  obtain ⟨j,hj⟩ := hodd
  omega

include hS hT hpos L hperiod in
/-- The finite certificate using the actual reachable dimension.  Its lower bound
is derived from the separator; only the canonical model's oddness is supplied. -/
def phased_of_odd_finrank (hn : 2 ≤ n)
    (hodd : Odd (Module.finrank ℝ (coupled S T).reachable)) :
    OddFiniteOrder (reachableSystem (coupled S T)).X.toLinearMap
      (reachableSystem (coupled S T)).U.toLinearMap
      (reachableSystem (coupled S T)).E.toLinearMap
      (reachableSystem (coupled S T)).e (reachableSystem (coupled S T)).c
      (reachableSystem (coupled S T)).h
      (Module.finrank ℝ (coupled S T).reachable) (2*n) :=
  phased S T hS hT hpos L hperiod hn _ (finrank_three_le S T hT L hn hodd) hodd

include hT in
/-- The certificate in the actual odd reachable dimension is separated. -/
theorem phased_of_odd_finrank_separated (hn : 2 ≤ n)
    (hodd : Odd (Module.finrank ℝ (coupled S T).reachable)) :
    (phased_of_odd_finrank S T hS hT hpos L hperiod hn hodd).Separated :=
  phased_separated S T hS hT hpos L hperiod hn _ (finrank_three_le S T hT L hn hodd) hodd

end HGM.ProductsFiniteReachable
