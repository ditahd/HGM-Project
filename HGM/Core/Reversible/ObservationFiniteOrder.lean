import HGM.Core.Reversible.ObservationCones

/-! # Phased certificates under an injective observation reduction

A bijective intertwiner carries the actual cone, phases and least periods.
Closedness and interiors are transported through its genuine homeomorphism.
-/

noncomputable section

namespace HGM.ObservationCones.SystemHom

open HGM.ConeSystems

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  {S : RankOneSystem V} {T : RankOneSystem W} (F : SystemHom S T)

 theorem map_X_pow (n : ℕ) (v : V) :
    F.toLinearMap ((S.X.toLinearMap ^ n) v) = (T.X.toLinearMap ^ n) (F.toLinearMap v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply]
    change F.toLinearMap (S.X ((S.X.toLinearMap ^ n) v)) =
      T.X ((T.X.toLinearMap ^ n) (F.toLinearMap v))
    rw [F.map_X, ih]

 theorem oddPhase_map (C : PointedCone ℝ V) (k : ℕ) :
    oddPhase T.X.toLinearMap (C.map F.toLinearMap) k =
      F.toLinearMap '' oddPhase S.X.toLinearMap C k := by
  ext w
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨(S.X.toLinearMap ^ k) v, ⟨v,hv,rfl⟩, F.map_X_pow k v⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨F.toLinearMap v, ⟨v,hv,rfl⟩, (F.map_X_pow k v).symm⟩

 theorem evenPhase_map (C : PointedCone ℝ V) (k : ℕ) :
    evenPhase T.X.toLinearMap T.E.toLinearMap (C.map F.toLinearMap) k =
      F.toLinearMap '' evenPhase S.X.toLinearMap S.E.toLinearMap C k := by
  ext w
  constructor
  · rintro (⟨_,⟨v,hv,rfl⟩,rfl⟩ | ⟨_,⟨v,hv,rfl⟩,rfl⟩)
    · exact ⟨(S.X.toLinearMap ^ k) v, Or.inl ⟨v,hv,rfl⟩, F.map_X_pow k v⟩
    · refine ⟨(S.X.toLinearMap ^ k) (S.E v), Or.inr ⟨v,hv,rfl⟩, ?_⟩
      change F.toLinearMap ((S.X.toLinearMap ^ k) (S.E v)) =
        (T.X.toLinearMap ^ k) (T.E (F.toLinearMap v))
      rw [F.map_X_pow, F.map_E]
  · rintro ⟨_,(⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩),rfl⟩
    · exact Or.inl ⟨F.toLinearMap v, ⟨v,hv,rfl⟩, (F.map_X_pow k v).symm⟩
    · right
      refine ⟨F.toLinearMap v, ⟨v,hv,rfl⟩, ?_⟩
      change (T.X.toLinearMap ^ k) (T.E (F.toLinearMap v)) =
        F.toLinearMap ((S.X.toLinearMap ^ k) (S.E v))
      rw [F.map_X_pow, F.map_E]

section Topology

variable [TopologicalSpace V] [TopologicalSpace W]

/-- A bijective linear intertwiner, with the explicitly supplied continuity
of both directions, is a coordinate homeomorphism. -/
def homeomorph (hbij : Function.Bijective F.toLinearMap) (hc : Continuous F.toLinearMap)
    (hi : Continuous (LinearEquiv.ofBijective F.toLinearMap hbij).symm) : V ≃ₜ W :=
  { (LinearEquiv.ofBijective F.toLinearMap hbij).toEquiv with
    continuous_toFun := hc
    continuous_invFun := hi }

/-- The even finite-order cone certificate is carried by the actual linear image cone. -/
def evenPhasedMap (hbij : Function.Bijective F.toLinearMap) (hc : Continuous F.toLinearMap)
    (hi : Continuous (LinearEquiv.ofBijective F.toLinearMap hbij).symm)
    {n : ℕ} (P : EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ n) :
    EvenFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ n where
  antiperiod_pos := P.antiperiod_pos
  antiperiod := by
    ext w
    obtain ⟨v,rfl⟩ := hbij.2 w
    rw [← F.map_X_pow]
    have h := congrArg (fun L : Module.End ℝ V => F.toLinearMap (L v)) P.antiperiod
    simpa only [LinearMap.neg_apply, LinearMap.id_apply, map_neg] using h
  least_antiperiod k hk hTk := by
    apply P.least_antiperiod k hk
    ext v
    apply hbij.1
    rw [F.map_X_pow]
    have h := congrArg (fun L : Module.End ℝ W => L (F.toLinearMap v)) hTk
    simpa only [LinearMap.neg_apply, LinearMap.id_apply, map_neg] using h
  C := P.C.map F.toLinearMap
  closed_C := by
    change IsClosed ((F.homeomorph hbij hc hi) '' (P.C : Set V))
    exact (F.homeomorph hbij hc hi).isClosedMap _ P.closed_C
  interior_C := interior_nonempty_map_equiv (LinearEquiv.ofBijective F.toLinearMap hbij)
    hc hi P.C P.interior_C
  seed := ⟨S.e,P.seed,F.map_e⟩
  c_C := by
    rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ T.c (F.toLinearMap v)
    rw [F.pull_c]
    exact P.c_C v hv
  phi_C := by
    rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ T.φ (F.toLinearMap v)
    rw [F.pull_phi]
    exact P.phi_C v hv
  c_Y := by
    intro k hk hn w hw
    rw [F.evenPhase_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    rw [F.pull_c]
    exact P.c_Y k hk hn v hv
  h_Y := by
    intro k hk hn w hw
    rw [F.evenPhase_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    rw [F.pull_h]
    exact P.h_Y k hk hn v hv
  U_C := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨S.U v,P.U_C v hv,F.map_U v⟩
  negU_Y := by
    intro k hk hn w hw
    rw [F.evenPhase_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    refine ⟨-(S.U v),P.negU_Y k hk hn v hv,?_⟩
    change F.toLinearMap (-(S.U v)) = -(T.U (F.toLinearMap v))
    rw [map_neg,F.map_U]

/-- The odd finite-order cone certificate, including the least-period condition,
transports through the same coordinate homeomorphism. -/
def oddPhasedMap (hbij : Function.Bijective F.toLinearMap) (hc : Continuous F.toLinearMap)
    (hi : Continuous (LinearEquiv.ofBijective F.toLinearMap hbij).symm)
    {d m : ℕ} (P : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h d m) :
    OddFiniteOrder T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h d m where
  dimension_at_least_three := P.dimension_at_least_three
  dimension_odd := P.dimension_odd
  period_pos := P.period_pos
  period := by
    ext w
    obtain ⟨v,rfl⟩ := hbij.2 w
    rw [← F.map_X_pow]
    exact congrArg F.toLinearMap (congrArg (fun L : Module.End ℝ V => L v) P.period)
  least_period k hk hTk := by
    apply P.least_period k hk
    ext v
    apply hbij.1
    rw [F.map_X_pow]
    exact congrArg (fun L : Module.End ℝ W => L (F.toLinearMap v)) hTk
  C := P.C.map F.toLinearMap
  closed_C := by
    change IsClosed ((F.homeomorph hbij hc hi) '' (P.C : Set V))
    exact (F.homeomorph hbij hc hi).isClosedMap _ P.closed_C
  seed := ⟨S.e,P.seed,F.map_e⟩
  c_C := by
    rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ T.c (F.toLinearMap v)
    rw [F.pull_c]
    exact P.c_C v hv
  h_C := by
    rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ T.h (F.toLinearMap v)
    rw [F.pull_h]
    exact P.h_C v hv
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
      have hmem : -(S.E v) ∈ P.C := by
        change -(S.E v) ∈ (P.C : Set V)
        rw [← P.negE_C_eq]
        exact ⟨v,hv,rfl⟩
      refine ⟨-(S.E v),hmem,?_⟩
      change F.toLinearMap (-(S.E v)) = -(T.E (F.toLinearMap v))
      rw [map_neg,F.map_E]
    · rintro _ ⟨v,hv,rfl⟩
      have hmem : -(S.E v) ∈ P.C := by
        change -(S.E v) ∈ (P.C : Set V)
        rw [← P.negE_C_eq]
        exact ⟨v,hv,rfl⟩
      refine ⟨F.toLinearMap (-(S.E v)),⟨-(S.E v),hmem,rfl⟩,?_⟩
      change -(T.E (F.toLinearMap (-(S.E v)))) = F.toLinearMap v
      rw [map_neg,F.map_E,map_neg,neg_neg,T.E_involutive]
  c_Y := by
    intro k hk hm w hw
    rw [F.oddPhase_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    rw [F.pull_c]
    exact P.c_Y k hk hm v hv
  h_Y := by
    intro k hk hm w hw
    rw [F.oddPhase_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    rw [F.pull_h]
    exact P.h_Y k hk hm v hv
  negU_Y := by
    intro k hk hm w hw
    rw [F.oddPhase_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    refine ⟨-(S.U v),P.negU_Y k hk hm v hv,?_⟩
    change F.toLinearMap (-(S.U v)) = -(T.U (F.toLinearMap v))
    rw [map_neg,F.map_U]

 theorem oddPhasedMap_separated (hbij : Function.Bijective F.toLinearMap)
    (hc : Continuous F.toLinearMap)
    (hi : Continuous (LinearEquiv.ofBijective F.toLinearMap hbij).symm)
    {d m : ℕ} (P : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h d m) (hsep : P.Separated) :
    (F.oddPhasedMap hbij hc hi P).Separated := by
  constructor
  · exact interior_nonempty_map_equiv (LinearEquiv.ofBijective F.toLinearMap hbij)
      hc hi P.C hsep.1
  · intro k hk hm
    let H := F.homeomorph hbij hc hi
    change Disjoint (interior (H '' (P.C : Set V)))
      (interior (oddPhase T.X.toLinearMap (P.C.map F.toLinearMap) k))
    rw [F.oddPhase_map]
    change Disjoint (interior (H '' (P.C : Set V)))
      (interior (H '' oddPhase S.X.toLinearMap P.C k))
    rw [← H.image_interior, ← H.image_interior]
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,heu⟩ ⟨v,hv,hev⟩
    have huv : u = v := H.injective (heu.trans hev.symm)
    subst v
    exact Set.disjoint_left.mp (hsep.2 k hk hm) hu hv

end Topology
end HGM.ObservationCones.SystemHom
