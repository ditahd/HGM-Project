import HGM.Core.Reversible.Coupled
import HGM.Core.Reversible.ConeSystems
import HGM.Core.Reversible.Separation
import Mathlib.Tactic.Module

/-!
# Product cone constructions

The odd--even construction in the proof of `thm:products` (also labelled
`thm:products-floor`) of Part I.  The constructions take cones of
the actual factors, rather than assuming a certificate for the product.
-/

namespace HGM.Composition

open HGM.ConeSystems HGM.Coupled

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The two corrected membership conditions defining the product C-cone. -/
def oddEvenC (S : RankOneSystem V) (T : RankOneSystem W)
    (Z : PointedCone ℝ V) (C : PointedCone ℝ W) : PointedCone ℝ (V × W) where
  carrier := {v | v.1 ∈ Z ∧ v.2 + S.c v.1 • T.e ∈ C ∧
    -T.E v.2 + S.h v.1 • T.e ∈ C}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨z,w⟩ ⟨z',w'⟩ ⟨hz,hw,hwE⟩ ⟨hz',hw',hwE'⟩
    refine ⟨Z.add_mem hz hz', ?_, ?_⟩
    · simpa only [Prod.fst_add, Prod.snd_add, map_add, add_smul,
        ← add_assoc, add_assoc, add_left_comm w' ] using C.add_mem hw hw'
    · simpa only [Prod.fst_add, Prod.snd_add, map_add, neg_add, add_smul,
        ← add_assoc, add_assoc, add_left_comm (-T.E w')] using C.add_mem hwE hwE'
  smul_mem' := by
    rintro ⟨r,hr⟩ ⟨z,w⟩ ⟨hz,hw,hwE⟩
    refine ⟨Z.smul_mem hr hz, ?_, ?_⟩
    · change r • w + S.c (r • z) • T.e ∈ C
      simpa [map_smul, smul_add, smul_smul] using C.smul_mem hr hw
    · change -T.E (r • w) + S.h (r • z) • T.e ∈ C
      simpa [map_smul, smul_add, smul_smul] using C.smul_mem hr hwE

@[simp] theorem mem_oddEvenC (S : RankOneSystem V) (T : RankOneSystem W)
    (Z : PointedCone ℝ V) (C : PointedCone ℝ W) (v : V × W) :
    v ∈ oddEvenC S T Z C ↔ v.1 ∈ Z ∧ v.2 + S.c v.1 • T.e ∈ C ∧
      -T.E v.2 + S.h v.1 • T.e ∈ C := Iff.rfl

/-- The interval of permitted corrections in the auxiliary product cone. -/
def oddEvenY (S : RankOneSystem V) (T : RankOneSystem W)
    (Z : PointedCone ℝ V) (Y : PointedCone ℝ W) : PointedCone ℝ (V × W) where
  carrier := {v | v.1 ∈ Z ∧ ∃ y ∈ Y, ∃ s : ℝ,
    0 ≤ s ∧ s ≤ S.h v.1 ∧ v.2 = y + s • T.e}
  zero_mem' := by
    refine ⟨Z.zero_mem, 0, Y.zero_mem, 0, le_rfl, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro ⟨z,w⟩ ⟨z',w'⟩ ⟨hz,y,hy,s,hs,hs',rfl⟩ ⟨hz',y',hy',s',ht,ht',rfl⟩
    refine ⟨Z.add_mem hz hz', y+y', Y.add_mem hy hy', s+s',
      add_nonneg hs ht, ?_, ?_⟩
    · simpa using add_le_add hs' ht'
    · simp only [Prod.snd_add, add_smul]
      abel
  smul_mem' := by
    rintro ⟨r,hr⟩ ⟨z,w⟩ ⟨hz,y,hy,s,hs,hs',rfl⟩
    refine ⟨Z.smul_mem hr hz, r • y, Y.smul_mem hr hy,
      r*s, mul_nonneg hr hs, ?_, ?_⟩
    · change r*s ≤ S.h (r • z)
      simpa using mul_le_mul_of_nonneg_left hs' hr
    · change r • (y+s • T.e) = r • y + (r*s) • T.e
      simp [smul_add, smul_smul]

@[simp] theorem mem_oddEvenY (S : RankOneSystem V) (T : RankOneSystem W)
    (Z : PointedCone ℝ V) (Y : PointedCone ℝ W) (v : V × W) :
    v ∈ oddEvenY S T Z Y ↔ v.1 ∈ Z ∧ ∃ y ∈ Y, ∃ s : ℝ,
      0 ≤ s ∧ s ≤ S.h v.1 ∧ v.2 = y + s • T.e := Iff.rfl

variable (S : RankOneSystem V) (T : RankOneSystem W)
  (hS : S.ν = -1) (hT : T.ν = 1)
  (K : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
  (L : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ)

private theorem odd_c_negE (z : V) : S.c (-S.E z) = S.h z := by
  rw [map_neg, S.c_E, neg_neg]; rfl

private theorem odd_h_negE (z : V) : S.h (-S.E z) = S.c z := by
  rw [map_neg, S.h_E, neg_neg]

include hS in
private theorem odd_h_negU (z : V) : S.h (-S.U z) = S.c z := by
  simp only [map_neg, RankOneSystem.U_apply, map_add, map_smul,
    RankOneSystem.h_e, hS, RankOneSystem.φ_apply, smul_eq_mul]
  ring

include hS hT

omit hT in
/-- Seed membership for the odd--even product construction. -/
theorem oddEven_seed : (coupled S T).e ∈ oddEvenC S T K.Z L.C := by
  simp only [coupled_e, mem_oddEvenC, zero_add, S.c_e, one_smul,
    map_zero, neg_zero, RankOneSystem.h_e, hS, neg_neg]
  exact ⟨K.seed, L.seed, L.seed⟩

omit hS in
/-- Both output observations have the required sign on the C-cone. -/
theorem oddEven_C_signs {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) :
    0 ≤ (coupled S T).c v ∧ 0 ≤ (coupled S T).h v := by
  rcases hv with ⟨hz, hw, hwE⟩
  constructor
  · have ht := L.c_C _ hw
    simpa only [map_add, map_smul, T.c_e, smul_eq_mul, mul_one,
      coupled_c_apply, add_comm] using ht
  · have ht := L.c_C _ hwE
    change 0 ≤ (coupled S T).h v
    rw [coupled_h_apply, hT, one_mul]
    simpa only [map_add, map_smul, map_neg, ← T.h_eq_neg_c_E,
      T.c_e, smul_eq_mul, mul_one, add_comm] using ht

omit hS in
/-- Both output observations have the required sign on the Y-cone. -/
theorem oddEven_Y_signs {v : V × W} (hv : v ∈ oddEvenY S T K.Z L.Y) :
    0 ≤ (coupled S T).c v ∧ 0 ≤ (coupled S T).h v := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,y,hy,s,hs,hs',rfl⟩
  have hc := K.c_Z z hz
  have hcy := L.c_Y y hy
  have hhy := L.h_Y y hy
  constructor
  · simp only [coupled_c_apply, map_add, map_smul, T.c_e, smul_eq_mul, mul_one]
    linarith
  · simp only [coupled_h_apply, hT, one_mul, map_add, map_smul,
      RankOneSystem.h_e, smul_eq_mul]
    linarith

omit hS in
/-- The C-cone is preserved by the signed reversal. -/
theorem oddEven_negE {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) :
    -(coupled S T).E v ∈ oddEvenC S T K.Z L.C := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,hw,hwE⟩
  simp only [coupled_E_apply, hT, one_smul, Prod.neg_mk, mem_oddEvenC]
  refine ⟨K.negE_Z _ hz, ?_, ?_⟩
  · simpa only [odd_c_negE] using hwE
  · simpa only [map_neg, T.E_involutive, neg_neg, S.h_E] using hw

omit hS hT in
/-- The corrected C-state shifts into the auxiliary Y-state. -/
theorem oddEven_X_C {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) :
    (coupled S T).X v ∈ oddEvenY S T K.Z L.Y := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,hw,hwE⟩
  refine ⟨K.X_Z _ hz, T.X (w+S.c z • T.e), L.X_C _ hw,
    S.c z, K.c_Z _ hz, ?_, ?_⟩
  · simp
  · simp only [coupled_X_apply, map_add, map_smul, smul_add]
    abel

omit hS hT in
/-- The interval of corrections is preserved by the coupled shift. -/
theorem oddEven_X_Y {v : V × W} (hv : v ∈ oddEvenY S T K.Z L.Y) :
    (coupled S T).X v ∈ oddEvenY S T K.Z L.Y := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,y,hy,s,hs,hs',rfl⟩
  have heY : T.X T.e ∈ L.Y := L.X_C _ L.seed
  have hy' : T.X y + (s+S.c z) • T.X T.e ∈ L.Y :=
    L.Y.add_mem (L.X_Y _ hy) (PointedCone.smul_mem _ (add_nonneg hs (K.c_Z _ hz)) heY)
  refine ⟨K.X_Z _ hz, _, hy', S.c z, K.c_Z _ hz, ?_, ?_⟩
  · simp
  · simp only [coupled_X_apply, map_add, map_smul, smul_add, add_smul]
    abel

/-- The signed rank-one return sends every auxiliary state to C. -/
theorem oddEven_negU_Y {v : V × W} (hv : v ∈ oddEvenY S T K.Z L.Y) :
    -(coupled S T).U v ∈ oddEvenC S T K.Z L.C := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,y,hy,s,hs,hs',rfl⟩
  have hphi : T.φ y ≤ 0 := by
    have hc := L.c_Y y hy
    have hh := L.h_Y y hy
    simp only [RankOneSystem.φ_apply]
    linarith
  let z' := -S.U z + (-T.φ y) • S.e
  have hz' : z' ∈ K.Z := K.Z.add_mem (K.negU_Z _ hz)
    (PointedCone.smul_mem _ (neg_nonneg.mpr hphi) K.seed)
  have hc' : S.c z' = S.h z - T.φ y := by
    simp only [z', map_add, map_smul, map_neg, S.c_U, S.c_e,
      smul_eq_mul, mul_one, neg_neg]
    ring
  have hh' : S.h z' = S.c z - T.φ y := by
    simp only [z', map_add, map_smul, odd_h_negU S hS,
      RankOneSystem.h_e, hS, neg_neg, smul_eq_mul, mul_one]
    ring
  have hφw : T.φ (y+s • T.e) = T.φ y := by
    simp only [map_add, map_smul, T.φ_e, hT, sub_self, smul_zero, add_zero]
  have hu : -(coupled S T).U (z,y+s • T.e) = (z',-(y+s • T.e)) := by
    rw [coupled_U_even S T hT, hφw]
    ext <;> simp only [Prod.neg_mk, z', neg_add, neg_smul]
  rw [hu]
  refine ⟨hz', ?_, ?_⟩
  · have hm := L.C.add_mem (L.negU_Y y hy)
      (PointedCone.smul_mem _ (sub_nonneg.mpr hs') L.seed)
    have heq : -(y+s • T.e) + S.c z' • T.e =
        -T.U y + (S.h z-s) • T.e := by
      rw [hc', RankOneSystem.U_apply]
      module
    rw [heq]
    exact hm
  · have hm := L.C.add_mem (L.UE_Y y hy)
      (PointedCone.smul_mem _ (add_nonneg (K.c_Z _ hz) hs) L.seed)
    have heq : -T.E (-(y+s • T.e)) + S.h z' • T.e =
        T.U (T.E y) + (S.c z+s) • T.e := by
      rw [hh', RankOneSystem.U_apply]
      simp only [map_neg, neg_neg, map_add, map_smul, T.E_e, hT,
        one_smul, RankOneSystem.φ_E]
      module
    rw [heq]
    exact hm

/-- The odd--even row of `thm:products`, as an actual cone system on
the coupled pair space.  No observability hypothesis is required here. -/
def oddEven : OddPaired (coupled S T).X.toLinearMap (coupled S T).U.toLinearMap
    (coupled S T).E.toLinearMap (coupled S T).e (coupled S T).c (coupled S T).h where
  C := oddEvenC S T K.Z L.C
  Y := oddEvenY S T K.Z L.Y
  seed := oddEven_seed S T hS K L
  c_C _ hv := (oddEven_C_signs S T hT K L hv).1
  h_C _ hv := (oddEven_C_signs S T hT K L hv).2
  c_Y _ hv := (oddEven_Y_signs S T hT K L hv).1
  h_Y _ hv := (oddEven_Y_signs S T hT K L hv).2
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact oddEven_negE S T hT K L hv
    · intro v hv
      refine ⟨-(coupled S T).E v, oddEven_negE S T hT K L hv, ?_⟩
      change -((coupled S T).E (-(coupled S T).E v)) = v
      rw [map_neg, (coupled S T).E_involutive, neg_neg]
  X_C _ hv := oddEven_X_C S T K L hv
  X_Y _ hv := oddEven_X_Y S T K L hv
  negU_Y _ hv := oddEven_negU_Y S T hS hT K L hv

omit hS hT

include hS in
/-- The finite-base and paired odd--even constructions have the same
seed condition. -/
theorem oddEvenC_seed (C : PointedCone ℝ W) (he : T.e ∈ C) :
    (coupled S T).e ∈ oddEvenC S T K.Z C := by
  simp only [coupled_e, mem_oddEvenC, zero_add, S.c_e, one_smul,
    map_zero, neg_zero, RankOneSystem.h_e, hS, neg_neg]
  exact ⟨K.seed, he, he⟩

include hT in
/-- Signed reversal preserves the product C-cone for any second-factor
cone, including a phased base cone. -/
theorem oddEvenC_negE {C : PointedCone ℝ W} {v : V × W}
    (hv : v ∈ oddEvenC S T K.Z C) :
    -(coupled S T).E v ∈ oddEvenC S T K.Z C := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,hw,hwE⟩
  simp only [coupled_E_apply, hT, one_smul, Prod.neg_mk, mem_oddEvenC]
  refine ⟨K.negE_Z _ hz, ?_, ?_⟩
  · simpa only [odd_c_negE] using hwE
  · simpa only [map_neg, T.E_involutive, neg_neg, S.h_E] using hw

/-- The coupled C-cone is closed whenever the factor cones are closed
and the factor observations and reversal are continuous. -/
theorem oddEvenC_isClosed [TopologicalSpace V] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousNeg W] [ContinuousSMul ℝ W]
    (Z : PointedCone ℝ V) (C : PointedCone ℝ W)
    (hc : Continuous S.c) (hh : Continuous S.h) (hE : Continuous T.E)
    (hZ : IsClosed (Z : Set V)) (hC : IsClosed (C : Set W)) :
    IsClosed (oddEvenC S T Z C : Set (V × W)) := by
  have hplus : Continuous (fun v : V × W => v.2 + S.c v.1 • T.e) :=
    continuous_snd.add ((hc.comp continuous_fst).smul continuous_const)
  have hminus : Continuous (fun v : V × W => -T.E v.2 + S.h v.1 • T.e) :=
    (hE.comp continuous_snd).neg.add ((hh.comp continuous_fst).smul continuous_const)
  exact (hZ.preimage continuous_fst).inter
    ((hC.preimage hplus).inter (hC.preimage hminus))

/-- The separating form in both odd-output product constructions. -/
def secondCorrection : Module.Dual ℝ (V × W) :=
  T.φ.comp (LinearMap.snd ℝ V W)

@[simp] theorem secondCorrection_apply (v : V × W) :
    secondCorrection (V := V) T v = T.φ v.2 := rfl

include hT in
theorem secondCorrection_C {v : V × W} (hv : v ∈ oddEvenC S T K.Z L.C) :
    0 ≤ secondCorrection T v := by
  have hi := L.phi_C _ hv.2.1
  have he : T.φ (v.2 + S.c v.1 • T.e) = T.φ v.2 := by
    simp only [map_add, map_smul, T.φ_e, hT, sub_self, smul_zero, add_zero]
  rw [he] at hi
  exact hi

include hT in
theorem secondCorrection_Y {v : V × W} (hv : v ∈ oddEvenY S T K.Z L.Y) :
    secondCorrection T v ≤ 0 := by
  rcases v with ⟨z,w⟩
  rcases hv with ⟨hz,y,hy,s,hs,hs',rfl⟩
  have hc := L.c_Y y hy
  have hh := L.h_Y y hy
  simp only [secondCorrection_apply, map_add, map_smul, T.φ_e,
    hT, sub_self, smul_zero, add_zero, RankOneSystem.φ_apply]
  linarith

include hT L in
/-- The separator is already negative on the first shifted seed, which
lies in the reachable subspace. -/
theorem secondCorrection_X_seed :
    secondCorrection T ((coupled S T).X (coupled S T).e) ≤ -1 := by
  have hc := L.c_Y _ (L.X_C _ L.seed)
  change 0 ≤ T.c (T.X T.e) at hc
  have he : T.φ (T.X T.e + T.e) = T.φ (T.X T.e) := by
    simp only [map_add, T.φ_e, hT, sub_self, add_zero]
  simp only [secondCorrection_apply, coupled_X_apply, coupled_e,
    T.X.map_zero, S.c_e, one_smul, zero_add]
  rw [add_comm T.e, he]
  simp only [RankOneSystem.φ_apply, T.h_X, T.c_e]
  linarith

include S hT L in
theorem secondCorrection_ne_zero : secondCorrection (V := V) T ≠ 0 := by
  intro he
  have hi := secondCorrection_X_seed S T hT L
  rw [he, LinearMap.zero_apply] at hi
  linarith

include hT L in
/-- A subspace containing the first shifted seed retains the nonzero
separator.  In particular this applies to the reachable subspace. -/
theorem secondCorrection_restrict_ne_zero (M : Submodule ℝ (V × W))
    (hM : (coupled S T).X (coupled S T).e ∈ M) :
    (secondCorrection T).comp M.subtype ≠ 0 := by
  intro he
  have hz := LinearMap.congr_fun he ⟨(coupled S T).X (coupled S T).e, hM⟩
  have hi := secondCorrection_X_seed S T hT L
  change secondCorrection T ((coupled S T).X (coupled S T).e) = 0 at hz
  linarith

include hT in
theorem oddEven_disjoint_interiors [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalAddGroup V] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ V] [ContinuousSMul ℝ W] :
    Disjoint (interior (oddEvenC S T K.Z L.C : Set (V × W)))
      (interior (oddEvenY S T K.Z L.Y : Set (V × W))) :=
  HGM.Separation.disjoint_interiors (secondCorrection T)
    (secondCorrection_ne_zero S T hT L)
    (fun _ hv => secondCorrection_C S T hT K L hv)
    (fun _ hv => secondCorrection_Y S T hT K L hv)

include hT in
theorem oddEven_restricted_disjoint_interiors
    [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalAddGroup V] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ V] [ContinuousSMul ℝ W]
    (M : Submodule ℝ (V × W)) (hM : (coupled S T).X (coupled S T).e ∈ M) :
    Disjoint (interior {v : M | (v : V × W) ∈ oddEvenC S T K.Z L.C})
      (interior {v : M | (v : V × W) ∈ oddEvenY S T K.Z L.Y}) :=
  HGM.Separation.disjoint_interiors ((secondCorrection T).comp M.subtype)
    (secondCorrection_restrict_ne_zero S T hT L M hM)
    (fun _ hv => secondCorrection_C S T hT K L hv)
    (fun _ hv => secondCorrection_Y S T hT K L hv)

/-- The invariant cone of the constant-sequence factor `(1,1,1)`.
This is the factor used in the first-lift construction of `cor:lifts`. -/
def constantInvariant : OddInvariant constantFactor.X.toLinearMap
    constantFactor.U.toLinearMap constantFactor.E.toLinearMap
    constantFactor.e constantFactor.c constantFactor.h where
  Z := PointedCone.positive ℝ ℝ
  seed := by simp
  c_Z := by intro z hz; exact hz
  h_Z := by intro z hz; exact hz
  X_Z := by intro z hz; exact hz
  negU_Z := by intro z hz; simpa using hz
  negE_Z := by intro z hz; simpa using hz

/-- The explicit first-lift cone in `cor:lifts` (b).  This formula
also applies to the C-cone of the paired first lift. -/
theorem firstLift_C (T : RankOneSystem W) (C : PointedCone ℝ W)
    (z : ℝ) (w : W) :
    (z,w) ∈ oddEvenC constantFactor T constantInvariant.Z C ↔
      0 ≤ z ∧ w + z • T.e ∈ C ∧ -T.E w + z • T.e ∈ C := by
  rfl

/-- The paired first lift of every even paired certificate. -/
def firstLiftPaired (T : RankOneSystem W) (hT : T.ν = 1)
    (L : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h T.φ) :
    OddPaired (coupled constantFactor T).X.toLinearMap
      (coupled constantFactor T).U.toLinearMap (coupled constantFactor T).E.toLinearMap
      (coupled constantFactor T).e (coupled constantFactor T).c
      (coupled constantFactor T).h :=
  oddEven constantFactor T rfl hT constantInvariant L

end HGM.Composition
