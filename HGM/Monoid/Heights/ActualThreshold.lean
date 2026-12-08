import HGM.Monoid.Triples.PositiveMonoid
import HGM.Monoid.Heights.ProductData
import HGM.Monoid.Heights.LowerBound
import HGM.Monoid.Triples.PositiveBlocks
import HGM.Monoid.Heights.Threshold

/-!
# Specializing the positivity threshold to the actual function group

The integer endpoint multiplicity homomorphism and the level-crossing saturation argument
are developed for the actual positive carrier. The saturation proof below
uses the independently proved `cor:blocks`, the positivity of every actual
hyperbolic block. The unconditional specialization proves all assertions of
`prop:threshold` for the literal rational-function group and its actual
positive carrier, together with the saturation and localization in `thm:A`.
-/

noncomputable section

namespace HGM.FunctionGroup

/-- The first actual endpoint endpoint multiplicity, as an additive invariant of multiplication. -/
def firstCodefectHom : Data →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.kappa1
  map_one' := rfl
  map_mul' _ _ := rfl

namespace Data

/-- The two reduced defects and integer dimension determine the complete
balanced exponent data, including elements with negative endpoint multiplicities. -/
theorem ext_of_defects_dimension {a b : Data} (hp : a.p = b.p) (hq : a.q = b.q)
    (hd : a.dimension = b.dimension) : a = b := by
  have hpos : a.angles.mapRange Int.toNat (by simp) =
      b.angles.mapRange Int.toNat (by simp) := defectProduct_injective hp
  have hneg : a.angles.mapRange (fun z => (-z).toNat) (by simp) =
      b.angles.mapRange (fun z => (-z).toNat) (by simp) := defectProduct_injective hq
  apply ext_of_kappa1_angles
  · unfold dimension at hd
    rw [hp] at hd
    omega
  · ext θ
    have hpθ := congrArg (fun f : Angle →₀ ℕ => f θ) hpos
    have hqθ := congrArg (fun f : Angle →₀ ℕ => f θ) hneg
    simp only [Finsupp.mapRange_apply] at hpθ hqθ
    omega

theorem threshold_L_zpow_mul (k : ℤ) (a : Data) :
    (L ^ k * a).threshold = a.threshold := by
  have h := psi_L_zpow_mul k a
  simp only [psi_eq_threshold_sub_dimension, dimension_L_zpow_mul] at h
  omega

/-- The block threshold depends only on the two reduced defects. -/
theorem threshold_eq_of_defects_eq {a b : Data} (hp : a.p = b.p) (hq : a.q = b.q) :
    a.threshold = b.threshold := by
  have heq : a = L ^ (a.dimension - b.dimension) * b := by
    apply ext_of_defects_dimension
    · rw [p_L_zpow_mul]
      exact hp
    · rw [q_L_zpow_mul]
      exact hq
    · rw [dimension_L_zpow_mul]
      omega
  rw [heq, threshold_L_zpow_mul]

end Data

/-- Positivity at a specified integer dimension with the original pair of
reduced defects. This is the actual family appearing in `prop:threshold`. -/
def PositiveAt (a : Data) (d : ℤ) : Prop :=
  ∃ T : HGM.Triple, T.PositiveAdmissible ∧ T.p.poly = a.p ∧ T.q.poly = a.q ∧ (T.d : ℤ) = d

/-- The family-to-lift correspondence in `prop:threshold` is proved from
actual triples and function uniqueness. It is not an assumed interpretation
of the abstract threshold. -/
theorem positiveAt_iff_lift_mem (a : Data) (ha : a.angles ≠ 0) (N : ℤ) :
    PositiveAt a (a.dimension + N) ↔ Data.L ^ N * a ∈ positiveDataMonoid := by
  constructor
  · rintro ⟨T, hT, hp, hq, hd⟩
    have hTp : UnitCircle.UnitCircleRoots T.p.poly := by
      rw [hp]
      exact UnitCircle.defectProduct_unitCircleRoots _
    have hTq : UnitCircle.UnitCircleRoots T.q.poly := by
      rw [hq]
      exact UnitCircle.defectProduct_unitCircleRoots _
    have hdata : UnitCircle.tripleData T hTp hTq = Data.L ^ N * a := by
      apply Data.ext_of_defects_dimension
      · rw [UnitCircle.tripleData_p, Data.p_L_zpow_mul]
        exact hp
      · rw [UnitCircle.tripleData_q, Data.q_L_zpow_mul]
        exact hq
      · rw [UnitCircle.tripleData_dimension, Data.dimension_L_zpow_mul, hd]
        omega
    rw [← hdata]
    exact positiveData_triple T hT hTp hTq
  · rintro (hidentity | ⟨T, hT, hTp, hTq, hfun⟩)
    · have hangles := congrArg Data.angles hidentity
      change (Data.L ^ N).angles + a.angles = 0 at hangles
      rw [Data.L_zpow_angles, zero_add] at hangles
      exact (ha hangles).elim
    · have hdata : Data.L ^ N * a = UnitCircle.tripleData T hTp hTq :=
        Data.function_injective (hfun.trans (UnitCircle.tripleData_function T hTp hTq).symm)
      refine ⟨T, hT, ?_, ?_, ?_⟩
      · have h := congrArg Data.p hdata
        rw [Data.p_L_zpow_mul, UnitCircle.tripleData_p] at h
        exact h.symm
      · have h := congrArg Data.q hdata
        rw [Data.q_L_zpow_mul, UnitCircle.tripleData_q] at h
        exact h.symm
      · have h := congrArg Data.dimension hdata
        rw [Data.dimension_L_zpow_mul, UnitCircle.tripleData_dimension] at h
        omega

/-- The exact saturation argument in the proof of `thm:A(d)`, conditional
only on its preceding independent `cor:blocks`. This private staging lemma
is not an unconditional positivity-threshold assertion. -/
private theorem saturation_from_positive_blocks
    (hblocks : ∀ T : HGM.Triple, Blocks.IsHyperbolicBlock T → T.PositiveAdmissible)
    (a : Data) : Data.L ^ a.psi * a ∈ positiveDataMonoid := by
  classical
  by_cases hzero : a.angles = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, a = Data.L ^ k :=
      ⟨a.kappa1, Data.eq_L_zpow_of_angles_eq_zero a hzero⟩
    rw [Data.psi_L_zpow, ← zpow_add, neg_add_cancel, zpow_zero]
    exact positiveDataMonoid.one_mem
  · let N : ℤ := max (1 - a.kappa1) (1 - a.kappa2)
    let b : Data := Data.L ^ N * a
    have h1 : 1 ≤ b.kappa1 := by
      change 1 ≤ (Data.L ^ N).kappa1 + a.kappa1
      rw [Data.L_zpow_kappa1]
      have hN : 1 - a.kappa1 ≤ N := le_max_left _ _
      omega
    have h2 : 1 ≤ b.kappa2 := by
      change 1 ≤ (Data.L ^ N).kappa2 + a.kappa2
      rw [Data.L_zpow_kappa2]
      have hN : 1 - a.kappa2 ≤ N := le_max_right _ _
      omega
    let T : HGM.Triple := b.toTriple h1 h2
    let hroots := UnitCircle.toTriple_unitCircleRoots b h1 h2
    have hTp : UnitCircle.UnitCircleRoots T.p.poly := hroots.1
    have hTq : UnitCircle.UnitCircleRoots T.q.poly := hroots.2
    have hdata : UnitCircle.tripleData T hTp hTq = b :=
      UnitCircle.toTriple_tripleData b h1 h2
    have hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1 := by
      by_contra hn
      push_neg at hn
      have hbzero : b.angles = 0 := (Data.p_eq_one_and_q_eq_one_iff b).1 hn
      change (Data.L ^ N).angles + a.angles = 0 at hbzero
      rw [Data.L_zpow_angles, zero_add] at hbzero
      exact hzero hbzero
    obtain ⟨hBp, hBq, hblock, hprod⟩ := Height.level_crossing_data_product T hTp hTq hne
    have hmem : (∏ k, UnitCircle.tripleData (Height.factorTriple T hTp hTq k)
        (hBp k) (hBq k)) ∈ positiveDataMonoid := by
      apply positiveDataMonoid.prod_mem
      intro k _
      exact positiveData_triple _ (hblocks _ (hblock k)) (hBp k) (hBq k)
    rw [hprod, hdata] at hmem
    have heq : Data.L ^ b.psi * b = Data.L ^ a.psi * a := by
      dsimp only [b]
      rw [Data.psi_L_zpow_mul, ← mul_assoc, ← zpow_add, sub_add_cancel]
    rwa [heq] at hmem

/-- The actual block cost on the literal rational-function group. -/
def blockCost (w : rationalGroup) : ℤ := (modelEquiv.symm w).psi

@[simp] theorem blockCost_lift_zpow (k : ℤ) : blockCost (liftingElement ^ k) = -k := by
  simp only [blockCost, map_zpow, liftingElement, MulEquiv.symm_apply_apply,
    Data.psi_L_zpow]

/-- The actual first endpoint multiplicity on the literal group, as an additive invariant. -/
def rationalFirstCodefectHom : rationalGroup →* Multiplicative ℤ :=
  firstCodefectHom.comp modelEquiv.symm.toMonoidHom

@[simp] theorem rationalFirstCodefect_value (w : rationalGroup) :
    Multiplicative.toAdd (rationalFirstCodefectHom w) =
      (Multiplicative.toAdd (kappa w)).1 := rfl

/-- The structural specialization to the actual monoid. Its only staged input
is the preceding, independent positive-block theorem. In particular, neither
saturation nor any threshold conclusion is a hypothesis. -/
def positiveLiftSystemOfBlocks
    (hblocks : ∀ T : HGM.Triple, Blocks.IsHyperbolicBlock T → T.PositiveAdmissible) :
    HGM.PositiveLiftSystem rationalGroup where
  positive := positiveMonoid
  lift := liftingElement
  lift_mem := liftingElement_mem
  codefect := rationalFirstCodefectHom
  codefect_lift := by
    change firstCodefectHom (modelEquiv.symm (modelEquiv Data.L)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  codefect_nonneg := by
    intro w hw
    exact positiveData_kappa1_nonneg ((mem_positiveMonoid w).1 hw)
  saturation := by
    intro w
    refine ⟨blockCost w, ?_⟩
    rw [mem_positiveMonoid]
    have hm := saturation_from_positive_blocks hblocks (modelEquiv.symm w)
    simpa only [map_mul, map_zpow, liftingElement, MulEquiv.symm_apply_apply,
      blockCost] using hm

/-- The minimum for the actual carrier, parameterized by a proof of the
independent positive-block theorem. -/
def NposOfBlocks
    (hblocks : ∀ T : HGM.Triple, Blocks.IsHyperbolicBlock T → T.PositiveAdmissible)
    (w : rationalGroup) : ℤ := (positiveLiftSystemOfBlocks hblocks).threshold w

section ThresholdOfBlocks

variable (hblocks : ∀ T : HGM.Triple, Blocks.IsHyperbolicBlock T → T.PositiveAdmissible)

theorem isLeast_Npos_of_positive_blocks (w : rationalGroup) :
    IsLeast {N : ℤ | liftingElement ^ N * w ∈ positiveMonoid} (NposOfBlocks hblocks w) :=
  (positiveLiftSystemOfBlocks hblocks).isLeast_threshold w

theorem mem_iff_Npos_le_of_positive_blocks (w : rationalGroup) (N : ℤ) :
    liftingElement ^ N * w ∈ positiveMonoid ↔ NposOfBlocks hblocks w ≤ N :=
  (positiveLiftSystemOfBlocks hblocks).mem_iff_threshold_le w N

theorem Npos_lift_mul_of_positive_blocks (w : rationalGroup) :
    NposOfBlocks hblocks (liftingElement * w) = NposOfBlocks hblocks w - 1 :=
  (positiveLiftSystemOfBlocks hblocks).threshold_lift_mul w

theorem Npos_mul_le_of_positive_blocks (v w : rationalGroup) :
    NposOfBlocks hblocks (v * w) ≤ NposOfBlocks hblocks v + NposOfBlocks hblocks w :=
  (positiveLiftSystemOfBlocks hblocks).threshold_mul_le v w

theorem Npos_dual_of_positive_blocks (w : rationalGroup) :
    NposOfBlocks hblocks (dualEquiv w) = NposOfBlocks hblocks w :=
  (positiveLiftSystemOfBlocks hblocks).threshold_dual dualEquiv dual_liftingElement
    dual_mem_positiveMonoid_iff w

theorem Npos_le_blockCost_of_positive_blocks (w : rationalGroup) :
    NposOfBlocks hblocks w ≤ blockCost w := by
  apply (positiveLiftSystemOfBlocks hblocks).threshold_le_of_mem
  change liftingElement ^ blockCost w * w ∈ positiveMonoid
  rw [mem_positiveMonoid]
  have hm := saturation_from_positive_blocks hblocks (modelEquiv.symm w)
  simpa only [map_mul, map_zpow, liftingElement, MulEquiv.symm_apply_apply,
    blockCost] using hm

theorem Npos_lift_zpow_of_positive_blocks (k : ℤ) :
    NposOfBlocks hblocks (liftingElement ^ k) = -k :=
  (positiveLiftSystemOfBlocks hblocks).threshold_lift_zpow k

theorem Npos_lower_bound_of_positive_blocks {w : rationalGroup}
    (hw : ¬ ∃ k : ℤ, w = liftingElement ^ k) :
    1 - min (modelEquiv.symm w).kappa1 (modelEquiv.symm w).kappa2 ≤
      NposOfBlocks hblocks w := by
  apply (positiveLiftSystemOfBlocks hblocks).one_sub_min_le_threshold
    (fun w => (modelEquiv.symm w).kappa2) ?_ ?_ hw
  · intro v n
    change (modelEquiv.symm (liftingElement ^ n * v)).kappa2 =
      n + (modelEquiv.symm v).kappa2
    simp only [map_mul, map_zpow, liftingElement, MulEquiv.symm_apply_apply]
    change (Data.L ^ n).kappa2 + (modelEquiv.symm v).kappa2 = _
    rw [Data.L_zpow_kappa2]
  · intro v hv hv1
    have hvdata : modelEquiv.symm v ≠ 1 := by
      intro h
      apply hv1
      exact modelEquiv.symm.injective (by simpa using h)
    exact positiveData_codefects ((mem_positiveMonoid v).1 hv) hvdata

/-- The strict lower bound written with the literal group's endpoint multiplicity pair. -/
theorem Npos_codefect_lower_bound_of_positive_blocks {w : rationalGroup}
    (hw : ¬ ∃ k : ℤ, w = liftingElement ^ k) :
    1 - min (Multiplicative.toAdd (kappa w)).1 (Multiplicative.toAdd (kappa w)).2 ≤
      NposOfBlocks hblocks w :=
  Npos_lower_bound_of_positive_blocks hblocks hw

/-- Exact family interpretation of the minimum, proved with the actual
triple-to-function correspondence above. -/
theorem least_positive_dimension_of_positive_blocks (a : Data) (ha : a.angles ≠ 0) :
    IsLeast {d : ℤ | PositiveAt a d}
      (a.dimension + NposOfBlocks hblocks (modelEquiv a)) := by
  apply (positiveLiftSystemOfBlocks hblocks).least_positive_dimension
    (modelEquiv a) a.dimension (PositiveAt a)
  intro n
  change PositiveAt a (a.dimension + n) ↔ liftingElement ^ n * modelEquiv a ∈ positiveMonoid
  rw [positiveAt_iff_lift_mem a ha n, mem_positiveMonoid]
  simp only [map_mul, map_zpow, liftingElement, MulEquiv.symm_apply_apply]

/-- The source proposition's final assertion for an actual initial triple. -/
theorem least_positive_dimension_for_triple_of_positive_blocks (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    IsLeast {d : ℤ | ∃ U : HGM.Triple, U.PositiveAdmissible ∧
      U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = d}
      ((T.d : ℤ) + NposOfBlocks hblocks (modelEquiv (UnitCircle.tripleData T hp hq))) := by
  have ha : (UnitCircle.tripleData T hp hq).angles ≠ 0 := by
    intro hz
    have hh := (Data.p_eq_one_and_q_eq_one_iff (UnitCircle.tripleData T hp hq)).2 hz
    rw [UnitCircle.tripleData_p, UnitCircle.tripleData_q] at hh
    rcases hne with h | h
    · exact h hh.1
    · exact h hh.2
  simpa only [PositiveAt, UnitCircle.tripleData_p, UnitCircle.tripleData_q,
    UnitCircle.tripleData_dimension] using
    least_positive_dimension_of_positive_blocks hblocks (UnitCircle.tripleData T hp hq) ha

end ThresholdOfBlocks

/-- The actual positive-lift system, using the proved positive-block theorem. -/
def positiveLiftSystem : HGM.PositiveLiftSystem rationalGroup :=
  positiveLiftSystemOfBlocks (fun _ h => h.positiveAdmissible)

/-- The actual minimum `Npos` of `prop:threshold` in the literal function group. -/
def Npos (w : rationalGroup) : ℤ := positiveLiftSystem.threshold w

/-- Existence and the exact minimum assertion in `prop:threshold`. -/
theorem isLeast_Npos (w : rationalGroup) :
    IsLeast {N : ℤ | liftingElement ^ N * w ∈ positiveMonoid} (Npos w) :=
  positiveLiftSystem.isLeast_threshold w

theorem exists_least_positive_lift (w : rationalGroup) :
    ∃ N : ℤ, liftingElement ^ N * w ∈ positiveMonoid ∧
      ∀ M : ℤ, liftingElement ^ M * w ∈ positiveMonoid → N ≤ M :=
  positiveLiftSystem.exists_least_positive_lift w

/-- The actual positive lifts are precisely the stated integer upper ray. -/
theorem mem_iff_Npos_le (w : rationalGroup) (N : ℤ) :
    liftingElement ^ N * w ∈ positiveMonoid ↔ Npos w ≤ N :=
  positiveLiftSystem.mem_iff_threshold_le w N

@[simp] theorem Npos_one : Npos 1 = 0 := positiveLiftSystem.threshold_one

theorem Npos_zpow_mul (w : rationalGroup) (k : ℤ) :
    Npos (liftingElement ^ k * w) = Npos w - k :=
  positiveLiftSystem.threshold_zpow_mul w k

theorem Npos_lift_mul (w : rationalGroup) :
    Npos (liftingElement * w) = Npos w - 1 :=
  positiveLiftSystem.threshold_lift_mul w

theorem Npos_mul_le (v w : rationalGroup) : Npos (v * w) ≤ Npos v + Npos w :=
  positiveLiftSystem.threshold_mul_le v w

theorem Npos_dual (w : rationalGroup) : Npos (dualEquiv w) = Npos w :=
  Npos_dual_of_positive_blocks (fun _ h => h.positiveAdmissible) w

theorem Npos_le_blockCost (w : rationalGroup) : Npos w ≤ blockCost w :=
  Npos_le_blockCost_of_positive_blocks (fun _ h => h.positiveAdmissible) w

@[simp] theorem Npos_lift_zpow (k : ℤ) : Npos (liftingElement ^ k) = -k :=
  positiveLiftSystem.threshold_lift_zpow k

theorem Npos_lift_zpow_eq_blockCost (k : ℤ) :
    Npos (liftingElement ^ k) = blockCost (liftingElement ^ k) := by
  rw [Npos_lift_zpow, blockCost_lift_zpow]

theorem Npos_codefect_lower_bound {w : rationalGroup}
    (hw : ¬ ∃ k : ℤ, w = liftingElement ^ k) :
    1 - min (Multiplicative.toAdd (kappa w)).1 (Multiplicative.toAdd (kappa w)).2 ≤
      Npos w :=
  Npos_codefect_lower_bound_of_positive_blocks (fun _ h => h.positiveAdmissible) hw

/-- `thm:A(d)`: the actual level-crossing product is positive. -/
theorem positiveData_saturation (a : Data) :
    Data.L ^ a.psi * a ∈ positiveDataMonoid :=
  saturation_from_positive_blocks (fun _ h => h.positiveAdmissible) a

/-- `thm:A(c)` in the literal rational-function carrier. -/
theorem hyperbolicBlock_mem_positiveMonoid {T : HGM.Triple}
    (hT : Blocks.IsHyperbolicBlock T) :
    modelEquiv (UnitCircle.tripleData T hT.p_unitCircleRoots hT.q_unitCircleRoots) ∈
      positiveMonoid := by
  rw [mem_positiveMonoid, MulEquiv.symm_apply_apply]
  exact positiveData_triple T hT.positiveAdmissible hT.p_unitCircleRoots hT.q_unitCircleRoots

/-- Every integer exponent at least the explicit block cost is positive. -/
theorem positive_lift_of_blockCost_le (w : rationalGroup) (N : ℤ)
    (hN : blockCost w ≤ N) : liftingElement ^ N * w ∈ positiveMonoid :=
  (mem_iff_Npos_le w N).2 ((Npos_le_blockCost w).trans hN)

theorem exists_nonnegative_positive_lift (w : rationalGroup) :
    ∃ N : ℤ, 0 ≤ N ∧ liftingElement ^ N * w ∈ positiveMonoid := by
  refine ⟨max 0 (blockCost w), le_max_left _ _, ?_⟩
  exact positive_lift_of_blockCost_le w _ (le_max_right _ _)

/-- The literal localization statement `𝓖 = ⋃_{N≥0} L^{-N} 𝓜`. -/
theorem positive_localization : (Set.univ : Set rationalGroup) =
    ⋃ N : ℕ, (fun v : rationalGroup => liftingElement ^ (-(N : ℤ)) * v) ''
      (positiveMonoid : Set rationalGroup) := by
  ext w
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
  obtain ⟨N, hN, hmem⟩ := exists_nonnegative_positive_lift w
  refine ⟨N.toNat, liftingElement ^ N * w, hmem, ?_⟩
  rw [Int.toNat_of_nonneg hN, ← mul_assoc, ← zpow_add, neg_add_cancel,
    zpow_zero, one_mul]

theorem least_positive_dimension (a : Data) (ha : a.angles ≠ 0) :
    IsLeast {d : ℤ | PositiveAt a d} (a.dimension + Npos (modelEquiv a)) :=
  least_positive_dimension_of_positive_blocks (fun _ h => h.positiveAdmissible) a ha

/-- The actual positive members of a nontrivial fixed-defect family are
exactly the dimensions above its actual minimum. -/
theorem positiveAt_iff_dimension_threshold_le (a : Data) (ha : a.angles ≠ 0) (d : ℤ) :
    PositiveAt a d ↔ a.dimension + Npos (modelEquiv a) ≤ d := by
  have hf := positiveAt_iff_lift_mem a ha (d - a.dimension)
  have he : a.dimension + (d - a.dimension) = d := by omega
  rw [he] at hf
  rw [hf]
  have hm : Data.L ^ (d - a.dimension) * a ∈ positiveDataMonoid ↔
      liftingElement ^ (d - a.dimension) * modelEquiv a ∈ positiveMonoid := by
    rw [mem_positiveMonoid]
    simp only [map_mul, map_zpow, liftingElement, MulEquiv.symm_apply_apply]
  rw [hm, mem_iff_Npos_le]
  omega

/-- The final assertion of `prop:threshold` for an actual source triple. -/
theorem least_positive_dimension_for_triple (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    IsLeast {d : ℤ | ∃ U : HGM.Triple, U.PositiveAdmissible ∧
      U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = d}
      ((T.d : ℤ) + Npos (modelEquiv (UnitCircle.tripleData T hp hq))) :=
  least_positive_dimension_for_triple_of_positive_blocks
    (fun _ h => h.positiveAdmissible) T hp hq hne

/-- Membership in the actual carrier detects positivity of the actual triple. -/
theorem positiveData_triple_iff (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    UnitCircle.tripleData T hp hq ∈ positiveDataMonoid ↔ T.PositiveAdmissible := by
  constructor
  · rintro (hunit | ⟨U, hU, _, _, hfun⟩)
    · have hW : T.W = 1 := by
        rw [← UnitCircle.tripleData_function T hp hq, hunit]
        exact Data.function_one
      exact (T.W_ne_one hW).elim
    · rw [UnitCircle.tripleData_function] at hfun
      have heq := HGM.Triple.W_injective hfun
      subst U
      exact hU
  · intro hT
    exact positiveData_triple T hT hp hq

private theorem dataFunction_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Data) :
    (∏ i ∈ s, f i).function = ∏ i ∈ s, (f i).function := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Data.function_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change (Data.mul (f i) (∏ j ∈ s, f j)).function = _
    rw [Data.function_mul, ih]

end HGM.FunctionGroup

namespace HGM.Height

open FunctionGroup UnitCircle

/-- The positive, exact factorization at `D(p,q)` in `thm:A(d)`, including
the literal equality in the monoid of admissible triples, the block count,
and pairwise absence of cancellation. -/
theorem level_crossing_positive_factorization (T : HGM.Triple)
    (hp : UnitCircleRoots T.p.poly) (hq : UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    let S := factorIndices T hp hq
    let B := factorTriple T hp hq
    let a := tripleData T hp hq
    ∃ U : HGM.Triple, ∃ hU : U.PositiveAdmissible,
      ∃ hB : ∀ k : S, (B k).PositiveAdmissible,
      U.p = T.p ∧ U.q = T.q ∧ (U.d : ℤ) = a.threshold ∧
      Nonempty S ∧ (∀ k : S, Blocks.IsHyperbolicBlock (B k)) ∧
      ((⟨U, hU.1⟩ : HGM.AdmissibleTriple) : HGM.TripleMonoid) =
        ∏ k : S, ((⟨B k, (hB k).1⟩ : HGM.AdmissibleTriple) : HGM.TripleMonoid) ∧
      (∏ k : S, (B k).p.poly) = T.p.poly ∧
      (∏ k : S, (B k).q.poly) = T.q.poly ∧
      (∑ k : S, ((B k).d : ℤ)) = a.threshold ∧
      (∀ i j : S, IsCoprime (B i).p.poly (B j).q.poly) ∧
      (Fintype.card S : ℤ) = a.height.upper - a.height.lower := by
  classical
  dsimp only
  obtain ⟨hs, hb, hpp, hqq, hdim, hcross, hcard⟩ :=
    level_crossing_factorization T hp hq hne
  obtain ⟨U, hUp, hUq, _, hUd⟩ := level_crossing_target_exists T hp hq hne
  have hUpRoots : UnitCircleRoots U.p.poly := by rw [hUp]; exact hp
  have hUqRoots : UnitCircleRoots U.q.poly := by rw [hUq]; exact hq
  let a := tripleData T hp hq
  have hUdata : tripleData U hUpRoots hUqRoots = Data.L ^ a.psi * a := by
    dsimp only [a]
    apply Data.ext_of_defects_dimension
    · rw [tripleData_p, Data.p_L_zpow_mul, tripleData_p, hUp]
    · rw [tripleData_q, Data.q_L_zpow_mul, tripleData_q, hUq]
    · rw [tripleData_dimension, Data.dimension_L_zpow_mul,
        Data.psi_eq_threshold_sub_dimension, sub_add_cancel]
      exact hUd
  have hUmem : tripleData U hUpRoots hUqRoots ∈ positiveDataMonoid := by
    rw [hUdata]
    exact positiveData_saturation a
  have hUpos : U.PositiveAdmissible := (positiveData_triple_iff U hUpRoots hUqRoots).1 hUmem
  have hBpos : ∀ k : factorIndices T hp hq, (factorTriple T hp hq k).PositiveAdmissible :=
    fun k => (hb k).positiveAdmissible
  refine ⟨U, hUpos, hBpos, hUp, hUq, hUd, hs, hb, ?_, hpp, hqq, hdim, hcross, hcard⟩
  apply HGM.TripleMonoid.W_injective
  rw [map_prod]
  simp only [HGM.TripleMonoid.W_coe]
  obtain ⟨hBp, hBq, _, hprod⟩ := level_crossing_data_product T hp hq hne
  have hdata : tripleData U hUpRoots hUqRoots =
      ∏ k : factorIndices T hp hq, tripleData (factorTriple T hp hq k) (hBp k) (hBq k) :=
    hUdata.trans hprod.symm
  have hf := congrArg Data.function hdata
  rw [FunctionGroup.dataFunction_finset_prod] at hf
  simpa only [tripleData_function] using hf

/-- The explicit block-threshold target has the original defects and is
actually positive. -/
theorem level_crossing_target_positive (T : HGM.Triple)
    (hp : UnitCircleRoots T.p.poly) (hq : UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    ∃ U : HGM.Triple, U.PositiveAdmissible ∧ U.p = T.p ∧ U.q = T.q ∧
      (U.d : ℤ) = (tripleData T hp hq).threshold := by
  obtain ⟨U, hU, _, hpU, hqU, hdU, _⟩ := level_crossing_positive_factorization T hp hq hne
  exact ⟨U, hU, hpU, hqU, hdU⟩

/-- No product of blocks and a nonnegative lift with the original defects
has dimension below the constructed target, even when cancellation occurs. -/
theorem block_products_dimension_lower_bound (T : HGM.Triple)
    (hp : UnitCircleRoots T.p.poly) (hq : UnitCircleRoots T.q.poly)
    (V : HGM.Triple) (ts : List HGM.Triple)
    (hblock : ∀ U ∈ ts, Blocks.IsHyperbolicBlock U) (k : ℤ) (hk : 0 ≤ k)
    (hVp : V.p.poly = T.p.poly) (hVq : V.q.poly = T.q.poly)
    (hW : V.W = (ts.map HGM.Triple.W).prod * HGM.Triple.L ^ k) :
    (tripleData T hp hq).threshold ≤ (V.d : ℤ) := by
  obtain ⟨hVpRoots, hVqRoots, hlower⟩ := lower_bound_blocks ts hblock k hk V hW
  have hD : (tripleData V hVpRoots hVqRoots).threshold = (tripleData T hp hq).threshold :=
    Data.threshold_eq_of_defects_eq
      (by rw [tripleData_p, tripleData_p]; exact hVp)
      (by rw [tripleData_q, tripleData_q]; exact hVq)
  rwa [hD] at hlower

end HGM.Height

namespace HGM.Triple

/-- Every unit-circle triple at or above the explicit block threshold is
positive, as asserted by `thm:A(d)`. -/
theorem positiveAdmissible_of_height_threshold_le_dimension (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hd : (UnitCircle.tripleData T hp hq).threshold ≤ (T.d : ℤ)) :
    T.PositiveAdmissible := by
  let a := UnitCircle.tripleData T hp hq
  have hcost : HGM.FunctionGroup.blockCost (HGM.FunctionGroup.modelEquiv a) ≤ 0 := by
    change (HGM.FunctionGroup.modelEquiv.symm (HGM.FunctionGroup.modelEquiv a)).psi ≤ 0
    rw [MulEquiv.symm_apply_apply, HGM.FunctionGroup.Data.psi_eq_threshold_sub_dimension]
    dsimp only [a]
    rw [UnitCircle.tripleData_dimension]
    omega
  have hm := HGM.FunctionGroup.positive_lift_of_blockCost_le
    (HGM.FunctionGroup.modelEquiv a) 0 hcost
  simp only [zpow_zero, one_mul, HGM.FunctionGroup.mem_positiveMonoid,
    MulEquiv.symm_apply_apply] at hm
  exact (HGM.FunctionGroup.positiveData_triple_iff T hp hq).1 hm

end HGM.Triple
