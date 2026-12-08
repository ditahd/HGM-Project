import HGM.Core.FreeGroups.PingPongOdd
import HGM.Core.Reversible.OddOrbitCone
import HGM.Core.Model.Lattice
import Mathlib.GroupTheory.Index

/-! # The common signed central extension

The linear group `<A,B>` and the signed group `<X,-U>` both have relative
index dividing two in the common group `<A,B,-I>`. This is the precise
commensurability bridge in `lem:key` (iii) and `rem:dual-thin`.
-/

noncomputable section

namespace HGM.SignedExtension

variable {G : Type*} [Group G]

/-- Adjoining a central involution creates at most two cosets. -/
def twoCosets (H : Subgroup G) (z : G) (hz : z ^ 2 = 1)
    (hc : ∀ g, Commute z g) : Subgroup G where
  carrier := {g | g ∈ H ∨ g * z ∈ H}
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (H.mul_mem ha hb)
    · exact Or.inr (by simpa only [mul_assoc] using H.mul_mem ha hb)
    · right
      have heq : (a * z) * b = (a * b) * z := by
        rw [mul_assoc, (hc b).eq, ← mul_assoc]
      exact heq ▸ H.mul_mem ha hb
    · left
      have heq : (a * z) * (b * z) = a * b := by
        calc
          (a * z) * (b * z) = a * (z * b) * z := by simp only [mul_assoc]
          _ = a * (b * z) * z := by rw [(hc b).eq]
          _ = a * b := by simp only [mul_assoc, ← pow_two, hz, mul_one]
      exact heq ▸ H.mul_mem ha hb
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · exact Or.inl (H.inv_mem ha)
    · right
      have hzi : z⁻¹ = z := inv_eq_iff_mul_eq_one.mpr (by simpa only [pow_two] using hz)
      have heq : (a * z)⁻¹ = a⁻¹ * z := by rw [mul_inv_rev, hzi, (hc a⁻¹).eq]
      exact heq ▸ H.inv_mem ha

/-- The relative index after adjoining a central involution divides two,
so in particular it is finite and at most two. -/
theorem relIndex_adjoin_central_involution_dvd_two (H : Subgroup G) (z : G)
    (hz : z ^ 2 = 1) (hc : ∀ g, Commute z g) :
    H.relIndex (H ⊔ Subgroup.zpowers z) ∣ 2 := by
  have hle : H ⊔ Subgroup.zpowers z ≤ twoCosets H z hz hc := by
    apply sup_le
    · exact fun _ h => Or.inl h
    · apply Subgroup.zpowers_le.mpr
      right
      simpa only [← pow_two, hz] using H.one_mem
  apply Subgroup.relIndex_dvd_two_iff.mpr
  refine ⟨z, Subgroup.mem_sup_right (Subgroup.mem_zpowers z), ?_⟩
  intro b hb
  exact (hle hb).symm

 theorem relIndex_adjoin_central_involution_le_two (H : Subgroup G) (z : G)
    (hz : z ^ 2 = 1) (hc : ∀ g, Commute z g) :
    H.relIndex (H ⊔ Subgroup.zpowers z) ≤ 2 :=
  Nat.le_of_dvd (by decide) (relIndex_adjoin_central_involution_dvd_two H z hz hc)

 theorem relIndex_adjoin_central_involution_ne_zero (H : Subgroup G) (z : G)
    (hz : z ^ 2 = 1) (hc : ∀ g, Commute z g) :
    H.relIndex (H ⊔ Subgroup.zpowers z) ≠ 0 := by
  intro h
  have hd := relIndex_adjoin_central_involution_dvd_two H z hz hc
  rw [h] at hd
  norm_num at hd

end HGM.SignedExtension

namespace HGM.RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : RankOneSystem V)

/-- The linear group in the canonical realization. -/
def linearGeneratedGroup : Subgroup (V ≃ₗ[ℝ] V) := Subgroup.closure {S.A, S.B}

/-- The common central extension `<A,B,-I>`. -/
def commonScalarExtension : Subgroup (V ≃ₗ[ℝ] V) :=
  S.linearGeneratedGroup ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ)

 theorem neg_scalar_square : (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ^ 2 = 1 := by
  apply LinearEquiv.ext
  intro v
  change -(-v) = v
  exact neg_neg v

 theorem neg_scalar_commutes (g : V ≃ₗ[ℝ] V) :
    Commute (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) g := by
  apply LinearEquiv.ext
  intro v
  change -(g v) = g (-v)
  exact (map_neg g v).symm

/-- Adjoining `-I` gives the same group from either pair of generators. -/
theorem signedGroup_adjoin_scalar :
    S.signedGroup ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ) = S.commonScalarExtension := by
  let z : V ≃ₗ[ℝ] V := LinearEquiv.neg ℝ
  have hzK : z ∈ S.commonScalarExtension := Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  have hA : S.A ∈ S.linearGeneratedGroup := Subgroup.subset_closure (by simp)
  have hB : S.B ∈ S.linearGeneratedGroup := Subgroup.subset_closure (by simp)
  have hU : S.U ∈ S.linearGeneratedGroup := by
    have hu : S.U = S.A * S.B⁻¹ := by rw [PingPong.A_eq_U_mul_B S, mul_inv_cancel_right]
    rw [hu]
    exact S.linearGeneratedGroup.mul_mem hA (S.linearGeneratedGroup.inv_mem hB)
  have hX : S.X = z * S.B := by
    apply LinearEquiv.ext
    intro v
    change S.X v = -(-S.X v)
    exact (neg_neg _).symm
  have hr : S.signedReflection = z * S.U := by apply LinearEquiv.ext; intro v; rfl
  apply le_antisymm
  · apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases hg with rfl | rfl
      · rw [hX]
        exact S.commonScalarExtension.mul_mem hzK (Subgroup.mem_sup_left hB)
      · rw [hr]
        exact S.commonScalarExtension.mul_mem hzK (Subgroup.mem_sup_left hU)
    · exact le_sup_right
  · apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases hg with rfl | rfl
      · exact Subgroup.mem_sup_left S.A_mem_signedGroup
      · have hzJ : z ∈ S.signedGroup ⊔ Subgroup.zpowers z := Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
        have hb : S.B = z * S.X := by apply LinearEquiv.ext; intro v; rfl
        rw [hb]
        exact (S.signedGroup ⊔ Subgroup.zpowers z).mul_mem hzJ
          (Subgroup.mem_sup_left S.X_mem_signedGroup)
    · exact le_sup_right

/-- The original group has relative index dividing two in the common extension. -/
theorem linearGeneratedGroup_common_relIndex_dvd_two :
    S.linearGeneratedGroup.relIndex S.commonScalarExtension ∣ 2 :=
  SignedExtension.relIndex_adjoin_central_involution_dvd_two _ _
    (neg_scalar_square (V := V)) (neg_scalar_commutes (V := V))

/-- The signed group has relative index dividing two in the same extension. -/
theorem signedGroup_common_relIndex_dvd_two :
    S.signedGroup.relIndex S.commonScalarExtension ∣ 2 := by
  rw [← S.signedGroup_adjoin_scalar]
  exact SignedExtension.relIndex_adjoin_central_involution_dvd_two _ _
    (neg_scalar_square (V := V)) (neg_scalar_commutes (V := V))

end HGM.RankOneSystem

namespace HGM.Triple

/-- The literal generated subgroup agrees with the cyclic-factor form used
by the ping-pong and free-product theorems. -/
theorem modelGeneratedGroup_eq_sup_zpowers (T : Triple) :
    T.modelGeneratedGroup = Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B := by
  rw [modelGeneratedGroup, ← Set.singleton_union, Subgroup.closure_union,
    ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]

/-- Replacing `A` by `U=AB⁻¹` gives the same literal generated subgroup. -/
theorem modelGeneratedGroup_eq_sup_U_B (T : Triple) :
    T.modelGeneratedGroup = Subgroup.zpowers T.system.U ⊔ Subgroup.zpowers T.system.B :=
  T.modelGeneratedGroup_eq_sup_zpowers.trans (PingPong.generated_A_B_eq_generated_U_B T.system)

/-- The actual signed sequence group `<X,-U>`. -/
def signedGeneratedGroup (T : Triple) := T.system.signedGroup

/-- The actual common group `<A,B,-I>`. -/
def modelScalarExtension (T : Triple) := T.system.commonScalarExtension

/-- The two actual groups lie in their common scalar extension with relative
indices dividing two. -/
theorem signed_central_extension_indices (T : Triple) :
    T.modelGeneratedGroup ≤ T.modelScalarExtension ∧
    T.signedGeneratedGroup ≤ T.modelScalarExtension ∧
    T.modelGeneratedGroup.relIndex T.modelScalarExtension ∣ 2 ∧
    T.signedGeneratedGroup.relIndex T.modelScalarExtension ∣ 2 := by
  refine ⟨le_sup_left, ?_, T.system.linearGeneratedGroup_common_relIndex_dvd_two,
    T.system.signedGroup_common_relIndex_dvd_two⟩
  rw [modelScalarExtension, ← T.system.signedGroup_adjoin_scalar]
  exact le_sup_left

 theorem signed_central_extension_indices_le_two (T : Triple) :
    T.modelGeneratedGroup.relIndex T.modelScalarExtension ≤ 2 ∧
    T.signedGeneratedGroup.relIndex T.modelScalarExtension ≤ 2 :=
  ⟨Nat.le_of_dvd (by decide) T.signed_central_extension_indices.2.2.1,
    Nat.le_of_dvd (by decide) T.signed_central_extension_indices.2.2.2⟩

 theorem signed_central_extension_indices_ne_zero (T : Triple) :
    T.modelGeneratedGroup.relIndex T.modelScalarExtension ≠ 0 ∧
    T.signedGeneratedGroup.relIndex T.modelScalarExtension ≠ 0 := by
  constructor
  · intro h
    have hd := T.signed_central_extension_indices.2.2.1
    rw [h] at hd
    norm_num at hd
  · intro h
    have hd := T.signed_central_extension_indices.2.2.2
    rw [h] at hd
    norm_num at hd

end HGM.Triple
