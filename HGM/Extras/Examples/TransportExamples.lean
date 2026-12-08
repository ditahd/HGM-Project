import HGM.Monoid.Systems.Lifting
import HGM.Monoid.Systems.MorphismsObservation
import HGM.Monoid.Systems.MorphismsTransport
import HGM.Core.Reversible.ObservationCones
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Why table transport does not preserve disjoint interiors

These are literal restriction and observation-image cones of an actual
primitive system. The starting cones need not have ambient interior.
The reduction is isomorphic to the standing one-dimensional lifting system.
-/
noncomputable section
namespace HGM.Extras.TransportExamples

open HGM.ConeSystems HGM.ObservationCones

/-- An actual system with an invisible redundant second coordinate. -/
def system : RankOneSystem (ℝ × ℝ) where
  ν := -1
  ν_sq := by norm_num
  X := LinearEquiv.refl ℝ (ℝ × ℝ)
  E := LinearEquiv.neg ℝ
  e := (1,0)
  c := LinearMap.fst ℝ ℝ ℝ
  E_involutive v := by simp
  reverse v := by simp
  c_E v := rfl
  c_e := rfl
  E_e := by simp

@[simp] theorem system_X (v : ℝ × ℝ) : system.X v = v := rfl
@[simp] theorem system_E (v : ℝ × ℝ) : system.E v = -v := rfl
@[simp] theorem system_e : system.e = (1,0) := rfl
@[simp] theorem system_c (v : ℝ × ℝ) : system.c v = v.1 := rfl
@[simp] theorem system_h (v : ℝ × ℝ) : system.h v = v.1 := rfl

theorem system_U (v : ℝ × ℝ) : system.U v = (-v.1,v.2) := by
  rw [RankOneSystem.U_apply]
  ext <;> simp only [RankOneSystem.φ_apply,system_c,system_h,system_e,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_one,mul_zero,add_zero]
  ring

/-- The same nonnegative seed ray is used for both states. -/
def ray : PointedCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 ≤ v.1 ∧ v.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    exact ⟨add_nonneg hv.1 hw.1,by simp [hv.2,hw.2]⟩
  smul_mem' := by
    rintro ⟨a,ha⟩ v hv
    exact ⟨mul_nonneg ha hv.1,by change a*v.2 = 0; simp [hv.2]⟩

@[simp] theorem mem_ray (v : ℝ × ℝ) : v ∈ ray ↔ 0 ≤ v.1 ∧ v.2 = 0 := Iff.rfl

/-- All invariant-cone signs and transitions hold for the actual system. -/
def invariant : OddInvariant system.X.toLinearMap system.U.toLinearMap
    system.E.toLinearMap system.e system.c system.h where
  Z := ray
  seed := by norm_num [system_e,mem_ray]
  c_Z _ hv := hv.1
  h_Z _ hv := hv.1
  X_Z _ hv := hv
  negU_Z := by
    intro v hv
    change -system.U v ∈ ray
    rw [system_U]
    exact ⟨by simpa using hv.1,by simpa using hv.2⟩
  negE_Z := by
    intro v hv
    change -system.E v ∈ ray
    simpa using hv

/-- The source odd seed/sign/transition certificate, with two equal ray cones. -/
def table := invariant.paired system.E_involutive

@[simp] theorem table_C : table.C = ray := rfl
@[simp] theorem table_Y : table.Y = ray := rfl

/-- The optional reverse return also preserves the ray. -/
theorem UE_ray {v : ℝ × ℝ} (hv : v ∈ ray) : system.U (system.E v) ∈ ray := by
  rw [system_E,system_U]
  exact ⟨by simpa using hv.1,by simpa using hv.2⟩

/-- All six edges of the uniform graph preserve the indicated ray states. -/
theorem six_transitions {v : ℝ × ℝ} (hv : v ∈ ray) :
    system.ν • system.U v ∈ ray ∧ system.X v ∈ ray ∧
      system.ν • system.X (system.E v) ∈ ray ∧ system.X v ∈ ray ∧
      -system.U v ∈ ray ∧ system.U (system.E v) ∈ ray := by
  refine ⟨?_,hv,?_,hv,invariant.negU_Z v hv,UE_ray hv⟩
  · change (-1 : ℝ) • system.U v ∈ ray
    simpa only [neg_one_smul] using invariant.negU_Z v hv
  · change (-1 : ℝ) • system.X (system.E v) ∈ ray
    simpa only [neg_one_smul,system_X,system_E,neg_neg] using hv

/-- The ray lies in a proper linear subspace, so its ambient interior is empty. -/
theorem ray_interior_empty : interior (ray : Set (ℝ × ℝ)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let M : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  have hsub : (ray : Set (ℝ × ℝ)) ⊆ M := fun _ hv => hv.2
  have htop : M = ⊤ := M.eq_top_of_nonempty_interior' ⟨x,interior_mono hsub hx⟩
  have hbad : ((0,1) : ℝ × ℝ) ∈ M := by rw [htop]; trivial
  change (1 : ℝ) = 0 at hbad
  norm_num at hbad

theorem ambient_disjoint :
    Disjoint (interior (table.C : Set (ℝ × ℝ)))
      (interior (table.Y : Set (ℝ × ℝ))) := by
  simp only [table_C,table_Y,ray_interior_empty]
  exact Set.empty_disjoint ∅

/-- The actual reachable space is precisely the horizontal line. -/
theorem mem_reachable_iff (v : ℝ × ℝ) : v ∈ system.reachable ↔ v.2 = 0 := by
  constructor
  · intro hv
    have hs : system.reachable ≤ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      change (((1 : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) ^ n) (1,0)).2 = 0
      simp
    exact hs hv
  · intro hv
    have he := system.reachable.smul_mem v.1 system.e_mem_reachable
    have heq : v.1 • system.e = v := by ext <;> simp [system_e,hv]
    rwa [heq] at he

/-- In reachable coordinates the restricted ray is the usual half-line. -/
def reachableEquiv : system.reachable ≃ₗ[ℝ] ℝ where
  toFun v := v.val.1
  invFun y := ⟨(y,0),(mem_reachable_iff _).mpr rfl⟩
  left_inv v := by
    apply Subtype.ext
    ext
    · rfl
    · exact ((mem_reachable_iff v).mp v.property).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restricted_cone_image :
    ((oddRestrict system table).C.map reachableEquiv.toLinearMap) =
      PointedCone.positive ℝ ℝ := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.1
  · intro hy
    exact ⟨⟨(y,0),(mem_reachable_iff _).mpr rfl⟩,⟨hy,rfl⟩,rfl⟩

theorem restricted_interior_nonempty :
    (interior ((oddRestrict system table).C : Set system.reachable)).Nonempty := by
  let R := reachableSystem system
  let P := oddRestrict system table
  exact HGM.Separation.interior_nonempty_of_cyclic P.C R.A.toLinearMap R.e P.seed
    (fun v hv => P.negU_Y _ (P.X_C v hv))
    (A_cyclic_of_reachable_top R (reachableSystem_reachable system))

/-- Restriction loses the ambient interior-disjointness assertion. -/
theorem restricted_not_disjoint :
    ¬ Disjoint (interior ((oddRestrict system table).C : Set system.reachable))
      (interior ((oddRestrict system table).Y : Set system.reachable)) := by
  obtain ⟨v,hv⟩ := restricted_interior_nonempty
  exact Set.not_disjoint_iff.mpr ⟨v,hv,hv⟩

/-- First-coordinate projection preserves every primitive datum. -/
def projection : HGM.Reversible.Hom system HGM.Reversible.liftingSystem where
  toLinearMap := LinearMap.fst ℝ ℝ ℝ
  map_X _ := rfl
  map_E _ := rfl
  map_e := rfl
  map_c _ := rfl

/-- The actual observation reduction is the lifting system up to its
canonical primitive-data isomorphism. -/
def reducedIso : HGM.Reversible.Iso system.reduced HGM.Reversible.liftingSystem :=
  projection.reductionIso.trans
    (HGM.Reversible.observationReductionIso HGM.Reversible.liftingSystem
      HGM.Reversible.liftingSystem_reduced).symm

theorem reduced_standing : HGM.Reversible.Standing system.reduced :=
  reducedIso.symm.standing HGM.Reversible.liftingSystem_standing

theorem reducedIso_toReduced (v : system.reachable) :
    reducedIso (system.toReduced v) = v.val.1 := by
  calc
    reducedIso (system.toReduced v) = system.reduced.c (system.toReduced v) :=
      reducedIso.map_c _
    _ = (reachableSystem system).c v := (observationHom system).pull_c v
    _ = v.val.1 := rfl

/-- In the reduced lifting coordinates the actual descended cone is
again the same nonnegative half-line. -/
theorem reduced_cone_image :
    ((oddDescent system table).C.map reducedIso.toLinearEquiv.toLinearMap) =
      PointedCone.positive ℝ ℝ := by
  ext y
  constructor
  · rintro ⟨a,⟨v,hv,rfl⟩,rfl⟩
    change 0 ≤ reducedIso (system.toReduced v)
    rw [reducedIso_toReduced]
    exact hv.1
  · intro hy
    let v : system.reachable := ⟨(y,0),(mem_reachable_iff _).mpr rfl⟩
    refine ⟨system.toReduced v,⟨v,⟨hy,rfl⟩,rfl⟩,?_⟩
    exact reducedIso_toReduced v

theorem reduced_interior_nonempty :
    (interior ((oddDescent system table).C : Set system.observedReachable)).Nonempty :=
  (oddDescent_interior_nonempty system table).1

/-- The actual quotient-image cones have overlapping nonempty interiors,
even though the reduction satisfies the regularity hypotheses. -/
theorem reduced_not_disjoint :
    ¬ Disjoint (interior ((oddDescent system table).C : Set system.observedReachable))
      (interior ((oddDescent system table).Y : Set system.observedReachable)) := by
  obtain ⟨v,hv⟩ := reduced_interior_nonempty
  exact Set.not_disjoint_iff.mpr ⟨v,hv,hv⟩

/-- A concrete actual-system witness for the warning after table transport. -/
theorem table_transport_counterexample :
    Disjoint (interior (table.C : Set (ℝ × ℝ)))
      (interior (table.Y : Set (ℝ × ℝ))) ∧
    (interior ((oddRestrict system table).C : Set system.reachable)).Nonempty ∧
    ¬ Disjoint (interior ((oddRestrict system table).C : Set system.reachable))
      (interior ((oddRestrict system table).Y : Set system.reachable)) ∧
    HGM.Reversible.Standing system.reduced ∧
    (interior ((oddDescent system table).C : Set system.observedReachable)).Nonempty ∧
    ¬ Disjoint (interior ((oddDescent system table).C : Set system.observedReachable))
      (interior ((oddDescent system table).Y : Set system.observedReachable)) :=
  ⟨ambient_disjoint,restricted_interior_nonempty,restricted_not_disjoint,
    reduced_standing,reduced_interior_nonempty,reduced_not_disjoint⟩

/-- The precise descent criterion from the source warning, written as
vanishing on the intersection of reachable and invisible states. -/
theorem functional_descends_iff_vanishes {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : RankOneSystem V) (ell : S.reachable →ₗ[ℝ] ℝ) :
    (∃ reducedEll : S.observedReachable →ₗ[ℝ] ℝ,
      reducedEll.comp S.toReduced = ell) ↔
    ∀ (v : V) (hv : v ∈ S.reachable), v ∈ S.invisible → ell ⟨v,hv⟩ = 0 := by
  rw [HGM.ObservationCones.functional_descends_iff,HGM.ObservationCones.toReduced_ker]
  constructor
  · intro h v hv hn
    exact h hn
  · intro h v hv
    exact h v v.property hv

/-! A separate elementary quotient example has solid ambient quadrants.
The second-coordinate projection identifies them with the same half-line. -/

def upperRight : PointedCone ℝ (ℝ × ℝ) :=
  (PointedCone.positive ℝ ℝ).prod (PointedCone.positive ℝ ℝ)

def upperLeft : PointedCone ℝ (ℝ × ℝ) :=
  upperRight.comap ((-LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ))

theorem upperRight_interior_point :
    ((1,1) : ℝ × ℝ) ∈ interior (upperRight : Set (ℝ × ℝ)) := by
  change ((1,1) : ℝ × ℝ) ∈ interior (Set.Ici 0 ×ˢ Set.Ici 0)
  simp only [interior_prod_eq,interior_Ici,Set.mem_prod,Set.mem_Ioi]
  norm_num

theorem upperLeft_interior_point :
    ((-1,1) : ℝ × ℝ) ∈ interior (upperLeft : Set (ℝ × ℝ)) := by
  have hset : (upperLeft : Set (ℝ × ℝ)) = Set.Iic 0 ×ˢ Set.Ici 0 := by
    ext v
    change (0 ≤ -v.1 ∧ 0 ≤ v.2) ↔ (v.1 ≤ 0 ∧ 0 ≤ v.2)
    rw [neg_nonneg]
  rw [hset]
  simp only [interior_prod_eq,interior_Iic,interior_Ici,Set.mem_prod,Set.mem_Iio,Set.mem_Ioi]
  norm_num

/-- This projection is a genuine topological quotient map. -/
theorem second_projection_isQuotientMap :
    Topology.IsQuotientMap (LinearMap.snd ℝ ℝ ℝ : (ℝ × ℝ) → ℝ) := isQuotientMap_snd

/-- The ambient separating form is precisely a form that this quotient loses. -/
theorem first_coordinate_does_not_descend :
    ¬ ∃ ell : ℝ →ₗ[ℝ] ℝ,
      ell.comp (LinearMap.snd ℝ ℝ ℝ) = LinearMap.fst ℝ ℝ ℝ := by
  rintro ⟨ell,he⟩
  have h := LinearMap.congr_fun he ((1,0) : ℝ × ℝ)
  change ell 0 = 1 at h
  rw [map_zero] at h
  norm_num at h

theorem quadrants_disjoint_interiors :
    Disjoint (interior (upperRight : Set (ℝ × ℝ)))
      (interior (upperLeft : Set (ℝ × ℝ))) := by
  apply HGM.Separation.disjoint_interiors (LinearMap.fst ℝ ℝ ℝ) _
    (fun _ hv => hv.1) (fun _ hv => neg_nonneg.mp hv.1)
  intro hz
  have h := LinearMap.congr_fun hz (1,0)
  norm_num at h

theorem upperRight_projection :
    upperRight.map (LinearMap.snd ℝ ℝ ℝ) = PointedCone.positive ℝ ℝ := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.2
  · intro hy
    exact ⟨(0,y),⟨by change (0 : ℝ) ≤ 0; exact le_rfl,hy⟩,rfl⟩

theorem upperLeft_projection :
    upperLeft.map (LinearMap.snd ℝ ℝ ℝ) = PointedCone.positive ℝ ℝ := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.2
  · intro hy
    exact ⟨(0,y),⟨by change (0 : ℝ) ≤ -(0 : ℝ); norm_num,hy⟩,rfl⟩

theorem projected_quadrants_not_disjoint :
    ¬ Disjoint (interior (upperRight.map (LinearMap.snd ℝ ℝ ℝ) : Set ℝ))
      (interior (upperLeft.map (LinearMap.snd ℝ ℝ ℝ) : Set ℝ)) := by
  rw [upperRight_projection,upperLeft_projection]
  have h : (1 : ℝ) ∈ interior (PointedCone.positive ℝ ℝ : Set ℝ) := by
    change (1 : ℝ) ∈ interior (Set.Ici 0)
    rw [interior_Ici]
    norm_num
  exact Set.not_disjoint_iff.mpr ⟨1,h,h⟩

end HGM.Extras.TransportExamples
