import HGM.Monoid.Systems.ProductConesBase
import HGM.Core.Reversible.ObservationCones
import Mathlib.Tactic.Module

/-! The odd–even product with the exact endpoint slice of the new paper. -/
namespace HGM.ReversibleProductCones.OddEven

open HGM.ConeSystems HGM.ReversibleShear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
variable (S : RankOneSystem V) (T : RankOneSystem W)
  (hS : S.ν = -1) (hT : T.ν = 1)
  (A : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
  (B : EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ)

include hS hT in
theorem product_odd : (system S T).ν = -1 := by simp [hS,hT]

include hT in
/-- The negative-reversal intersection is exactly the source's three conditions. -/
theorem mem_C (z : V) (u : W) :
    (z,u) ∈ oddCone S T A.Z B.C ↔
      z ∈ A.Z ∧ u ∈ B.C ∧ S.μ z • T.e - T.E u ∈ B.C := by
  constructor
  · intro hv
    refine ⟨hv.1,hv.2.1,?_⟩
    have h := hv.2.2.2
    simpa only [system_E_apply,hT,one_smul,one_mul,Prod.neg_mk,
      Prod.snd,neg_sub] using h
  · rintro ⟨hz,hu,he⟩
    refine ⟨hz,hu,?_,?_⟩
    · simpa only [system_E_apply,hT,one_smul,one_mul,Prod.neg_mk,Prod.fst]
        using A.negE_Z z hz
    · simpa only [system_E_apply,hT,one_smul,one_mul,Prod.neg_mk,Prod.snd,neg_sub]
        using he

private theorem mu_Z {z : V} (hz : z ∈ A.Z) : 0 ≤ S.μ z :=
  add_nonneg (A.c_Z z hz) (A.h_Z z hz)

private theorem phi_Y {y : W} (hy : y ∈ B.Y) : 0 ≤ -T.φ y := by
  simp only [RankOneSystem.φ_apply,neg_neg]
  exact add_nonneg (B.c_Y y hy) (B.h_Y y hy)

include hT in
/-- Both source return formulas already lie in the factor product cone. -/
private theorem returns_product {z : V} {y : W} (hz : z ∈ A.Z) (hy : y ∈ B.Y) :
    -(system S T).U (yPoint S T z y) ∈ A.Z.prod B.C ∧
    (system S T).U ((system S T).E (yPoint S T z y)) ∈ A.Z.prod B.C := by
  constructor
  · rw [negU_yPoint]
    refine ⟨?_,B.negU_Y y hy⟩
    simpa only [sub_eq_add_neg,neg_smul] using
      A.Z.add_mem (A.negU_Z z hz) (A.Z.smul_mem (phi_Y T B hy) A.seed)
  · rw [UE_yPoint,hT,one_smul]
    have hz' : S.U (S.E z) ∈ A.Z := by
      simpa only [map_neg,neg_neg] using A.negU_Z (-S.E z) (A.negE_Z z hz)
    have he : S.E z + (S.μ z - T.φ y) • S.e = S.U (S.E z) + (-T.φ y) • S.e := by
      simp only [RankOneSystem.U_apply,S.φ_E,RankOneSystem.φ_apply,RankOneSystem.μ_apply]
      module
    rw [he]
    exact ⟨A.Z.add_mem hz' (A.Z.smul_mem (phi_Y T B hy) A.seed),
      B.C.add_mem (B.UE_Y y hy) (B.C.smul_mem (mu_Z S A hz) B.seed)⟩

/-- The actual odd paired table with `C` equal to the negative-reversal
intersection and `Y` equal to the new endpoint slice. -/
def product : OddPaired (system S T).X.toLinearMap (system S T).U.toLinearMap
    (system S T).E.toLinearMap (system S T).e (system S T).c (system S T).h where
  C := oddCone S T A.Z B.C
  Y := yCone S T A.Z B.Y
  seed := by
    have he : -(system S T).E (system S T).e = (system S T).e := by
      rw [(system S T).E_e,product_odd S T hS hT]
      simp
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [system_e] using A.seed
    · simpa only [system_e] using B.seed
    · rw [he]; simpa only [system_e] using A.seed
    · rw [he]; simpa only [system_e] using B.seed
  c_C := by
    rintro ⟨z,u⟩ hv
    rw [system_c_apply]
    exact B.c_C u hv.2.1
  h_C := by
    intro v hv
    have hc := B.c_C (-(system S T).E v).2 hv.2.2.2
    have he : (system S T).c (-(system S T).E v) =
        T.c (-(system S T).E v).2 := by
      exact system_c_apply S T _ _
    rw [← he] at hc
    simpa only [map_neg,(system S T).c_E,neg_neg,← RankOneSystem.h_apply] using hc
  c_Y := by
    intro v hv
    rcases (mem_yCone S T A.Z B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    rw [c_yPoint]
    exact add_nonneg (mu_Z S A hz) (B.c_Y y hy)
  h_Y := by
    intro v hv
    rcases (mem_yCone S T A.Z B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    rw [h_yPoint]
    exact B.h_Y y hy
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact oddCone_negE S T A.Z B.C hv
    · intro v hv
      refine ⟨-(system S T).E v,oddCone_negE S T A.Z B.C hv,?_⟩
      change -(system S T).E (-(system S T).E v) = v
      simp only [map_neg,(system S T).E_involutive,neg_neg]
  X_C := by
    rintro ⟨z,u⟩ hv
    change (system S T).X (z,u) ∈ _
    rw [system_X_apply]
    exact (mem_yCone S T A.Z B.Y _).mpr
      ⟨_,A.X_Z z hv.1,_,B.X_C u hv.2.1,rfl⟩
  X_Y := by
    intro v hv
    rcases (mem_yCone S T A.Z B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    have he : (system S T).X (yPoint S T z y) =
        yPoint S T (S.X z) (T.X y + S.μ z • T.X T.e) := by
      simp only [yPoint,system_X_apply,map_add,map_smul]
    change (system S T).X _ ∈ _
    rw [he]
    exact (mem_yCone S T A.Z B.Y _).mpr
      ⟨_,A.X_Z z hz,_,B.Y.add_mem (B.X_Y y hy)
        (B.Y.smul_mem (mu_Z S A hz) (B.X_C T.e B.seed)),rfl⟩
  negU_Y := by
    intro v hv
    rcases (mem_yCone S T A.Z B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
    change -(system S T).U (yPoint S T z y) ∈ oddCone S T A.Z B.C
    have hr := returns_product S T hT A B hz hy
    have he : -(system S T).E (-(system S T).U (yPoint S T z y)) =
        (system S T).U ((system S T).E (yPoint S T z y)) := by
      rw [map_neg,neg_neg,(system S T).E_U_commute_of_odd (product_odd S T hS hT)]
    exact ⟨hr.1.1,hr.1.2,by rw [he]; exact hr.2.1,by rw [he]; exact hr.2.2⟩

@[simp] theorem product_C : (product S T hS hT A B).C = oddCone S T A.Z B.C := rfl
@[simp] theorem product_Y : (product S T hS hT A B).Y = yCone S T A.Z B.Y := rfl

theorem separator_C {v : V × W} (hv : v ∈ oddCone S T A.Z B.C) :
    0 ≤ separator S T v := B.phi_C v.2 hv.2.1

include hT in
theorem separator_Y {v : V × W} (hv : v ∈ yCone S T A.Z B.Y) :
    separator S T v ≤ 0 := by
  rcases (mem_yCone S T A.Z B.Y v).mp hv with ⟨z,hz,y,hy,rfl⟩
  simp only [separator_apply,yPoint,map_add,map_smul,T.φ_e,hT,sub_self,
    smul_zero,add_zero]
  exact neg_nonneg.mp (phi_Y T B hy)

include hT B in
theorem separator_X_seed : separator S T ((system S T).X (system S T).e) ≤ -1 := by
  rw [separator_X_e S T hT]
  have hc := B.c_Y (T.X T.e) (B.X_C T.e B.seed)
  change 0 ≤ T.c (T.X T.e) at hc
  unfold RankOneSystem.delta
  linarith

include hT B in
theorem separator_restrict_ne_zero (M : Submodule ℝ (V × W))
    (hM : (system S T).X (system S T).e ∈ M) :
    (separator S T).comp M.subtype ≠ 0 := by
  intro he
  have hz := LinearMap.congr_fun he ⟨(system S T).X (system S T).e,hM⟩
  have hi := separator_X_seed S T hT B
  change separator S T ((system S T).X (system S T).e) = 0 at hz
  linarith

include hT in
theorem disjoint_interiors [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalAddGroup V] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ V] [ContinuousSMul ℝ W] :
    Disjoint (interior (oddCone S T A.Z B.C : Set (V × W)))
      (interior (yCone S T A.Z B.Y : Set (V × W))) := by
  apply HGM.Separation.disjoint_interiors (separator S T) _
    (fun _ hv => separator_C S T A B hv)
    (fun _ hv => separator_Y S T hT A B hv)
  intro he
  have hi := separator_X_seed S T hT B
  rw [he,LinearMap.zero_apply] at hi
  linarith

end HGM.ReversibleProductCones.OddEven
