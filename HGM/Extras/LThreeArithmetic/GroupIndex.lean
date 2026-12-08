import HGM.Extras.LThreeArithmetic.Congruence
import HGM.Core.Reversible.SignedExtension

/-! # The signed-generator index bridge for the L³ arithmetic model

The three-coset calculation in `LThreeCongruence` survives arbitrary homomorphic
images. Replacing the image of `T` by a central involution times that image
changes finite index by at most a further factor of two.
-/

noncomputable section

namespace HGM.LThreeGroupIndex

open ModularGroup

variable {G : Type*} [Group G]

/-- The two signed generators occurring in the concrete L³ realization. -/
def signedImage (ρ : LThreeCongruence.G →* G) (z : G) : Subgroup G :=
  Subgroup.closure ({ρ LThreeCongruence.P, z * ρ T} : Set G)

/-- The image of the three-coset subgroup lies in the signed group after
adjoining the central sign. -/
theorem congruenceImage_le_adjoin (ρ : LThreeCongruence.G →* G) (z : G)
    (hz : z ^ 2 = 1) :
    LThreeCongruence.H.map ρ ≤ signedImage ρ z ⊔ Subgroup.zpowers z := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases hg with rfl | rfl
  · change ρ T ∈ signedImage ρ z ⊔ Subgroup.zpowers z
    have hsg : z * ρ T ∈ signedImage ρ z := Subgroup.subset_closure (by simp)
    have hsign : z ∈ signedImage ρ z ⊔ Subgroup.zpowers z :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
    have hh := (signedImage ρ z ⊔ Subgroup.zpowers z).mul_mem hsign
      (Subgroup.mem_sup_left hsg)
    simpa only [← mul_assoc, ← pow_two, hz, one_mul] using hh
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))

/-- The congruence subgroup has finite relative index in every homomorphic image. -/
theorem congruenceImage_relIndex_ne_zero (ρ : LThreeCongruence.G →* G) :
    (LThreeCongruence.H.map ρ).relIndex ρ.range ≠ 0 := by
  letI : LThreeCongruence.H.FiniteIndex := LThreeCongruence.finiteIndex
  have hsup : (LThreeCongruence.H ⊔ ρ.ker).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_left
  have ht : (⊤ : Subgroup LThreeCongruence.G).map ρ = ρ.range := by ext g; simp
  rw [← ht, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
  exact hsup.index_ne_zero

/-- Both signed generators belong to the image with its central sign adjoined. -/
theorem signedImage_le_range_adjoin (ρ : LThreeCongruence.G →* G) (z : G) :
    signedImage ρ z ≤ ρ.range ⊔ Subgroup.zpowers z := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases hg with rfl | rfl
  · exact Subgroup.mem_sup_left ⟨_, rfl⟩
  · exact (ρ.range ⊔ Subgroup.zpowers z).mul_mem
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers z)) (Subgroup.mem_sup_left ⟨_, rfl⟩)

/-- No ambient image-index assumption is needed for the relative-index statement. -/
theorem signedImage_relIndex_ne_zero (ρ : LThreeCongruence.G →* G) (z : G)
    (hz : z ^ 2 = 1) (hc : ∀ g, Commute z g) :
    (signedImage ρ z).relIndex (ρ.range ⊔ Subgroup.zpowers z) ≠ 0 := by
  let C := signedImage ρ z ⊔ Subgroup.zpowers z
  let K := ρ.range ⊔ Subgroup.zpowers z
  have hCK : C ≤ K := sup_le (signedImage_le_range_adjoin ρ z) le_sup_right
  have hAK : (LThreeCongruence.H.map ρ).relIndex K ≠ 0 := by
    rw [← Subgroup.relIndex_mul_relIndex (LThreeCongruence.H.map ρ) ρ.range K
      (LThreeCongruence.H.map_le_range ρ) (show ρ.range ≤ K from le_sup_left)]
    exact mul_ne_zero (congruenceImage_relIndex_ne_zero ρ)
      (SignedExtension.relIndex_adjoin_central_involution_ne_zero _ z hz hc)
  have hCKindex : C.relIndex K ≠ 0 := by
    intro h
    exact hAK (Subgroup.relIndex_eq_zero_of_le_left (congruenceImage_le_adjoin ρ z hz) h)
  rw [← Subgroup.relIndex_mul_relIndex (signedImage ρ z) C K
    (show signedImage ρ z ≤ C from le_sup_left) hCK]
  exact mul_ne_zero (SignedExtension.relIndex_adjoin_central_involution_ne_zero _ z hz hc) hCKindex

/-- The signed pair is finite-index in the image with its central sign adjoined. -/
theorem signedImage_relative_finiteIndex (ρ : LThreeCongruence.G →* G) (z : G)
    (hz : z ^ 2 = 1) (hc : ∀ g, Commute z g) :
    ((signedImage ρ z).subgroupOf (ρ.range ⊔ Subgroup.zpowers z)).FiniteIndex :=
  ⟨signedImage_relIndex_ne_zero ρ z hz hc⟩

/-- A finite-index homomorphic image of SL₂(ℤ) remains finite-index after
passing to the concrete congruence subgroup. No injectivity is required. -/
theorem congruenceImage_finiteIndex (ρ : LThreeCongruence.G →* G)
    (hρ : ρ.range.FiniteIndex) : (LThreeCongruence.H.map ρ).FiniteIndex := by
  letI : LThreeCongruence.H.FiniteIndex := LThreeCongruence.finiteIndex
  have hsup : (LThreeCongruence.H ⊔ ρ.ker).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_left
  constructor
  rw [Subgroup.index_map]
  exact mul_ne_zero hsup.index_ne_zero hρ.index_ne_zero

/-- The actual signed pair has finite index as soon as the ambient SL₂-image
does. This is an index deduction, not an assumed finite-index conclusion. -/
theorem signedImage_finiteIndex (ρ : LThreeCongruence.G →* G) (z : G)
    (hz : z ^ 2 = 1) (hc : ∀ g, Commute z g)
    (hρ : ρ.range.FiniteIndex) : (signedImage ρ z).FiniteIndex := by
  letI : (LThreeCongruence.H.map ρ).FiniteIndex := congruenceImage_finiteIndex ρ hρ
  have hK : (signedImage ρ z ⊔ Subgroup.zpowers z).FiniteIndex :=
    Subgroup.finiteIndex_of_le (congruenceImage_le_adjoin ρ z hz)
  have hrel : (signedImage ρ z).relIndex (signedImage ρ z ⊔ Subgroup.zpowers z) ≠ 0 :=
    SignedExtension.relIndex_adjoin_central_involution_ne_zero _ z hz hc
  constructor
  rw [← Subgroup.relIndex_mul_index (show signedImage ρ z ≤
    signedImage ρ z ⊔ Subgroup.zpowers z from le_sup_left)]
  exact mul_ne_zero hrel hK.index_ne_zero

end HGM.LThreeGroupIndex
