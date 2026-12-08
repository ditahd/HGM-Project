import HGM.Extras.PuncturedSphere.GenerationOrbifoldChart
import HGM.Core.Reversible.BasePresentation

/-!
# The marked topological cone-point model

The underlying surface is the affine sphere with zero and infinity
punctured. Its regular locus removes the marked point one and is explicitly
homeomorphic to `Space`. The quadratic uniformizer identifies an actual
unit disc modulo its negation involution with a neighborhood of one.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation.OrbifoldModel

open Topology Complex
open OrbifoldChart

abbrev Underlying := {z : ℂ // z ≠ 0}
def conePoint : Underlying := ⟨1, one_ne_zero⟩
def regularSet : Set Underlying := {z | (z : ℂ) ≠ 1}

def regularHomeomorph : regularSet ≃ₜ Space where
  toFun z := ⟨z.1.1, z.1.2, z.2⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

abbrev Disc := {w : ℂ // ‖w‖ < 1}
def targetDisc : Set Underlying := {z | ‖(z : ℂ) - 1‖ < 1}

theorem conePoint_mem : conePoint ∈ targetDisc := by norm_num [conePoint, targetDisc]

def discNeg : Disc ≃ₜ Disc where
  toFun w := ⟨-w.1, by simpa using w.2⟩
  invFun w := ⟨-w.1, by simpa using w.2⟩
  left_inv w := by apply Subtype.ext; exact neg_neg _
  right_inv w := by apply Subtype.ext; exact neg_neg _
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

theorem discNeg_involutive : Function.Involutive discNeg := by
  intro w; apply Subtype.ext; exact neg_neg _

theorem discNeg_fixed_iff (w : Disc) : discNeg w = w ↔ w.1 = 0 := by
  constructor
  · intro h
    by_contra hw
    have hv : -w.1 = w.1 := congrArg (fun x : Disc => x.1) h
    apply quadraticDeck_ne (⟨w.1, hw⟩ : ZeroRegular)
    apply Subtype.ext
    exact hv
  · intro hw
    apply Subtype.ext
    change -w.1 = w.1
    rw [hw, neg_zero]

theorem discNeg_perm_sq : (discNeg.toEquiv : Equiv.Perm Disc) ^ 2 = 1 := by
  rw [pow_two]
  apply Equiv.ext
  intro w
  exact discNeg_involutive w

theorem discNeg_perm_ne_one : (discNeg.toEquiv : Equiv.Perm Disc) ≠ 1 := by
  intro h
  let w : Disc := ⟨(1 / 2 : ℂ), by norm_num⟩
  have hw : discNeg w = w := congrArg (fun f : Equiv.Perm Disc => f w) h
  have hz := (discNeg_fixed_iff w).mp hw
  norm_num [w] at hz

theorem discNeg_orderOf : orderOf (discNeg.toEquiv : Equiv.Perm Disc) = 2 :=
  orderOf_eq_prime discNeg_perm_sq discNeg_perm_ne_one

/-- The actual effective order-two group acting on the uniformizing disc. -/
def inertiaHom : Multiplicative (ZMod 2) →* Equiv.Perm Disc :=
  HGM.PingPong.cyclicPowerHom discNeg.toEquiv 2 discNeg_perm_sq

theorem inertiaHom_injective : Function.Injective inertiaHom :=
  HGM.PingPong.cyclicPowerHom_injective _ _ _ discNeg_orderOf

@[simp] theorem inertiaHom_generator :
    inertiaHom (Multiplicative.ofAdd (1 : ZMod 2)) = discNeg.toEquiv :=
  HGM.PingPong.cyclicPowerHom_one _ _ _

theorem inertia_elements (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have bits (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases bits ((@Multiplicative.toAdd (ZMod 2)) g) with h | h
  · left
    apply (@Multiplicative.toAdd (ZMod 2)).injective
    exact h
  · right
    apply (@Multiplicative.toAdd (ZMod 2)).injective
    exact h

theorem inertia_continuous (g : Multiplicative (ZMod 2)) :
    Continuous (fun w : Disc => inertiaHom g w) := by
  rcases inertia_elements g with rfl | rfl
  · simpa using (continuous_id : Continuous (id : Disc → Disc))
  · rw [inertiaHom_generator]
    exact discNeg.continuous

def uniformizer (w : Disc) : Underlying := ⟨quadraticChart w.1, quadraticChart_ne_zero w.2⟩

theorem uniformizer_continuous : Continuous uniformizer := by
  apply Continuous.subtype_mk
  change Continuous (fun w : Disc => quadraticChart w.1)
  exact quadraticChart_isOpenQuotientMap.continuous.comp continuous_subtype_val

theorem uniformizer_zero : uniformizer ⟨0, by norm_num⟩ = conePoint := by
  apply Subtype.ext
  norm_num [uniformizer, quadraticChart, conePoint]

theorem uniformizer_mem (w : Disc) : uniformizer w ∈ targetDisc := by
  change ‖quadraticChart w.1 - 1‖ < 1
  have heq : quadraticChart w.1 - 1 = w.1 ^ 2 := by unfold quadraticChart; ring
  rw [heq, norm_pow]
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg w.1) zero_le_one).mpr w.2

theorem uniformizer_fiber {u v : Disc} :
    uniformizer u = uniformizer v ↔ u = v ∨ u = discNeg v := by
  constructor
  · intro h
    have hq : quadraticChart u.1 = quadraticChart v.1 := congrArg Subtype.val h
    rcases (quadraticChart_fiber _ _).mp hq with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext he)
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext
      exact (quadraticChart_fiber _ _).mpr (Or.inr rfl)

theorem targetDisc_isOpen : IsOpen targetDisc := by
  apply isOpen_lt <;> fun_prop

theorem uniformizer_isOpenMap : IsOpenMap uniformizer := by
  have hdisc : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hcomp : IsOpenMap (fun w : Disc => quadraticChart w.1) :=
    quadraticChart_isOpenQuotientMap.isOpenMap.comp hdisc.isOpenEmbedding_subtypeVal.isOpenMap
  exact (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr hcomp

theorem uniformizer_surjective_target : ∀ z ∈ targetDisc, ∃ w, uniformizer w = z := by
  intro z hz
  obtain ⟨w, hw⟩ := quadraticChart_isOpenQuotientMap.surjective z.1
  have hnorm : ‖w‖ < 1 := by
    have hn : ‖w ^ 2‖ = ‖z.1 - 1‖ := by congr 1; rw [← hw]; unfold quadraticChart; ring
    have hs : ‖w‖ ^ 2 < (1 : ℝ) ^ 2 := by
      rw [← norm_pow, hn, one_pow]
      exact hz
    exact (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mp hs
  exact ⟨⟨w, hnorm⟩, Subtype.ext hw⟩

def toTargetDisc (w : Disc) : targetDisc := ⟨uniformizer w, uniformizer_mem w⟩

theorem toTargetDisc_isOpenQuotientMap : IsOpenQuotientMap toTargetDisc where
  surjective z := by
    obtain ⟨w, hw⟩ := uniformizer_surjective_target z.1 z.2
    exact ⟨w, Subtype.ext hw⟩
  continuous := uniformizer_continuous.subtype_mk _
  isOpenMap := targetDisc_isOpen.isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr uniformizer_isOpenMap

def discQuotient : Quotient (Setoid.ker toTargetDisc) ≃ₜ targetDisc :=
  Topology.IsQuotientMap.homeomorph
    (f := (⟨toTargetDisc, toTargetDisc_isOpenQuotientMap.continuous⟩ : C(Disc, targetDisc)))
    toTargetDisc_isOpenQuotientMap.isQuotientMap

theorem discQuotient_orbits (u v : Disc) :
    toTargetDisc u = toTargetDisc v ↔ u = v ∨ u = discNeg v := by
  constructor
  · intro h
    exact uniformizer_fiber.mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (uniformizer_fiber.mpr h)

/-- The quotient homeomorphism is the actual quotient by this faithful
continuous `C₂` action, including its unique fixed point at the origin. -/
theorem discQuotient_C2orbits (u v : Disc) :
    toTargetDisc u = toTargetDisc v ↔ ∃ g, inertiaHom g v = u := by
  constructor
  · intro h
    rcases (discQuotient_orbits u v).mp h with h | h
    · exact ⟨1, by simpa using h.symm⟩
    · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), by
        simpa only [inertiaHom_generator] using h.symm⟩
  · rintro ⟨g, hg⟩
    apply (discQuotient_orbits u v).mpr
    rcases inertia_elements g with rfl | rfl
    · left; simpa using hg.symm
    · right; simpa only [inertiaHom_generator] using hg.symm

theorem regular_uniformizer (w : OrbifoldChart.SourceDisc) :
    uniformizer ⟨w.1, w.2.1⟩ ∈ regularSet := by
  exact fun h => w.2.2 ((quadraticChart_fiber_cone _).mp h)

theorem regular_uniformizer_eq (w : OrbifoldChart.SourceDisc) :
    regularHomeomorph ⟨uniformizer ⟨w.1, w.2.1⟩, regular_uniformizer w⟩ =
      OrbifoldChart.sourceChart w := rfl

end HGM.Extras.PuncturedSphere.Generation.OrbifoldModel
