import HGM.Extras.PuncturedSphere.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic

/-! # The actual order-two cone chart at the marked point one -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation.OrbifoldChart

open Complex Topology

abbrev ZeroRegular := {w : ℂ // w ≠ 0}
abbrev OneRegular := {z : ℂ // z ≠ 1}

def quadraticChart (w : ℂ) : ℂ := 1 + w ^ 2

theorem quadraticChart_isOpenQuotientMap : IsOpenQuotientMap quadraticChart :=
  (Homeomorph.addLeft (1 : ℂ)).isOpenQuotientMap.comp (Complex.isOpenQuotientMap_pow 2)

theorem quadraticChart_fiber (u v : ℂ) :
    quadraticChart u = quadraticChart v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hs : u ^ 2 = v ^ 2 := add_left_cancel h
    have hp : (u - v) * (u + v) = 0 := by
      calc
        _ = u ^ 2 - v ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hs
    rcases mul_eq_zero.mp hp with hm | hp
    · exact Or.inl (sub_eq_zero.mp hm)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
  · rintro (rfl | rfl) <;> simp [quadraticChart]

/-- The quotient by the actual involution `w ↦ -w` is the chart target.
The previous fiber theorem identifies this kernel relation with its orbits. -/
def coneChartQuotient : Quotient (Setoid.ker quadraticChart) ≃ₜ ℂ :=
  Topology.IsQuotientMap.homeomorph
    (f := (⟨quadraticChart, quadraticChart_isOpenQuotientMap.continuous⟩ : C(ℂ, ℂ)))
    quadraticChart_isOpenQuotientMap.isQuotientMap

@[simp] theorem coneChartQuotient_mk (w : ℂ) :
    coneChartQuotient (Quotient.mk _ w) = quadraticChart w := rfl

def shiftOne : ZeroRegular ≃ₜ OneRegular where
  toFun w := ⟨1 + w.1, by intro h; apply w.2; linear_combination h⟩
  invFun z := ⟨z.1 - 1, sub_ne_zero.mpr z.2⟩
  left_inv w := by apply Subtype.ext; dsimp; ring
  right_inv z := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def quadraticCover (w : ZeroRegular) : OneRegular :=
  shiftOne ⟨w.1 ^ 2, pow_ne_zero 2 w.2⟩

/-- The local regular part is a genuine two-sheeted covering, obtained
from the proved complex squaring covering and a coordinate translation. -/
theorem quadraticCover_isCovering : IsCoveringMap quadraticCover :=
  (isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)).homeomorph_comp shiftOne

def quadraticDeck : ZeroRegular ≃ₜ ZeroRegular where
  toFun w := ⟨-w.1, neg_ne_zero.mpr w.2⟩
  invFun w := ⟨-w.1, neg_ne_zero.mpr w.2⟩
  left_inv w := by apply Subtype.ext; exact neg_neg _
  right_inv w := by apply Subtype.ext; exact neg_neg _
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

theorem quadraticDeck_involutive : Function.Involutive quadraticDeck := by
  intro w; apply Subtype.ext; exact neg_neg _

theorem quadraticCover_deck (w : ZeroRegular) : quadraticCover (quadraticDeck w) = quadraticCover w := by
  apply Subtype.ext
  change 1 + (-w.1) ^ 2 = 1 + w.1 ^ 2
  ring

theorem quadraticDeck_ne (w : ZeroRegular) : quadraticDeck w ≠ w := by
  intro h
  have hv : -w.1 = w.1 := congrArg Subtype.val h
  have h₂ : (2 : ℂ) * w.1 = 0 := by linear_combination -hv
  exact w.2 ((mul_eq_zero.mp h₂).resolve_left (by norm_num))

/-- Each regular fiber consists of exactly one free orbit of the deck
involution, rather than an assumed abstract cyclic action. -/
theorem quadraticCover_fiber {u v : ZeroRegular} :
    quadraticCover u = quadraticCover v ↔ u = v ∨ u = quadraticDeck v := by
  constructor
  · intro h
    have hv : 1 + u.1 ^ 2 = 1 + v.1 ^ 2 := congrArg Subtype.val h
    have hs : u.1 ^ 2 = v.1 ^ 2 := add_left_cancel hv
    have hp : (u.1 - v.1) * (u.1 + v.1) = 0 := by
      calc
        _ = u.1 ^ 2 - v.1 ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hs
    rcases mul_eq_zero.mp hp with hminus | hplus
    · exact Or.inl (Subtype.ext (sub_eq_zero.mp hminus))
    · exact Or.inr (Subtype.ext (eq_neg_of_add_eq_zero_left hplus))
  · rintro (rfl | rfl)
    · rfl
    · exact quadraticCover_deck v

theorem quadraticChart_fiber_cone (w : ℂ) : quadraticChart w = 1 ↔ w = 0 := by
  simp [quadraticChart, add_eq_left]

theorem quadraticChart_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : quadraticChart w ≠ 0 := by
  intro h
  have hs : w ^ 2 = -1 := by unfold quadraticChart at h; linear_combination h
  have hn := congrArg norm hs
  simp only [norm_pow, norm_neg, norm_one] at hn
  have hlt : ‖w‖ ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mpr hw
  rw [hn] at hlt
  norm_num at hlt

def smallTarget : Set OneRegular := {z | ‖z.1 - 1‖ < 1}

theorem smallDomain_iff (w : ZeroRegular) :
    quadraticCover w ∈ smallTarget ↔ ‖w.1‖ < 1 := by
  change ‖quadraticChart w.1 - 1‖ < 1 ↔ ‖w.1‖ < 1
  have heq : quadraticChart w.1 - 1 = w.1 ^ 2 := by unfold quadraticChart; ring
  rw [heq, norm_pow]
  simpa only [one_pow] using sq_lt_sq₀ (norm_nonneg w.1) (show (0 : ℝ) ≤ 1 by norm_num)

def localQuadraticProjection := smallTarget.restrictPreimage quadraticCover

theorem localQuadraticProjection_isCovering : IsCoveringMap localQuadraticProjection :=
  quadraticCover_isCovering.restrictPreimage smallTarget

/-- The punctured target disc of the actual cone chart lies in the
regular locus used to define the marked meridian quotient. -/
def localTargetInSpace (z : smallTarget) : Space := ⟨z.1.1, by
  constructor
  · intro h
    have hz := z.2
    change ‖z.1.1 - 1‖ < 1 at hz
    rw [h] at hz
    norm_num at hz
  · exact z.1.2⟩

/-- The actual chart doubles the angular parameter of every small
circle. A positive source meridian maps to two positive target turns. -/
theorem quadraticChart_circle (r θ : ℝ) :
    quadraticChart (circleMap 0 r θ) = circleMap 1 (r ^ 2) (2 * θ) := by
  unfold quadraticChart
  rw [circleMap_zero_pow]
  simp only [Nat.cast_ofNat, circleMap, zero_add]

abbrev SourceDisc := {w : ℂ // ‖w‖ < 1 ∧ w ≠ 0}
def sourceRadius : ℝ := Real.sqrt (1 / 2)

theorem sourceRadius_pos : 0 < sourceRadius := by
  unfold sourceRadius
  exact Real.sqrt_pos.mpr (by norm_num)
theorem sourceRadius_sq : sourceRadius ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
theorem sourceRadius_lt_one : sourceRadius < 1 := by
  unfold sourceRadius
  exact (Real.sqrt_lt (by norm_num) zero_le_one).mpr (by norm_num)

def sourceAt (θ : ℝ) : SourceDisc := ⟨circleMap 0 sourceRadius θ, by
  constructor
  · simpa only [norm_circleMap_zero, abs_of_pos sourceRadius_pos] using sourceRadius_lt_one
  · exact circleMap_ne_center sourceRadius_pos.ne'⟩

def sourcePoint : SourceDisc := sourceAt (Real.pi / 2)

/-- A genuine positive source meridian inside the uniformizing disc. -/
def sourceMeridian : Path sourcePoint sourcePoint where
  toFun t := sourceAt (Real.pi / 2 + 2 * Real.pi * (t : ℝ))
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun t : unitInterval =>
      circleMap 0 sourceRadius (Real.pi / 2 + 2 * Real.pi * (t : ℝ)))
    unfold circleMap
    fun_prop
  source' := by apply Subtype.ext; simp [sourcePoint, sourceAt]
  target' := by
    apply Subtype.ext
    change circleMap 0 sourceRadius (Real.pi / 2 + 2 * Real.pi * (1 : ℝ)) =
      circleMap 0 sourceRadius (Real.pi / 2)
    rw [mul_one]
    exact periodic_circleMap 0 sourceRadius (Real.pi / 2)

def sourceChart (w : SourceDisc) : Space := ⟨quadraticChart w.1,
  quadraticChart_ne_zero w.2.1, fun h => w.2.2 ((quadraticChart_fiber_cone _).mp h)⟩

theorem sourceChart_continuous : Continuous sourceChart := by
  apply Continuous.subtype_mk
  change Continuous (fun w : SourceDisc => quadraticChart w.1)
  unfold quadraticChart
  fun_prop

theorem quadraticChart_sourceCircle (t : unitInterval) :
    quadraticChart (circleMap 0 sourceRadius (Real.pi / 2 + 2 * Real.pi * (t : ℝ))) =
      circleMap 1 (1 / 2) (Real.pi + 4 * Real.pi * (t : ℝ)) := by
  rw [quadraticChart_circle, sourceRadius_sq]
  congr 1
  ring

/-- The chosen chart sends the explicit positive source circle to the
actual marked positive loop at one traversed twice. -/
theorem sourceCircle_double (t : unitInterval) :
    quadraticChart (circleMap 0 sourceRadius (Real.pi / 2 + 2 * Real.pi * (t : ℝ))) =
      ((localOne.trans localOne) t : ℂ) := by
  rw [quadraticChart_sourceCircle, Path.trans_apply]
  split_ifs with ht
  · rw [localOne_positive_formula]
    congr 1
    change Real.pi + 4 * Real.pi * (t : ℝ) = Real.pi + 2 * Real.pi * (2 * (t : ℝ))
    ring
  · rw [localOne_positive_formula]
    change circleMap 1 (1 / 2) (Real.pi + 4 * Real.pi * (t : ℝ)) =
      circleMap 1 (1 / 2) (Real.pi + 2 * Real.pi * (2 * (t : ℝ) - 1))
    rw [show Real.pi + 2 * Real.pi * (2 * (t : ℝ) - 1) =
      (Real.pi + 4 * Real.pi * (t : ℝ)) - 2 * Real.pi by ring]
    exact ((periodic_circleMap 1 (1 / 2)).sub_eq _).symm

theorem sourcePoint_image : sourceChart sourcePoint = basepoint := by
  apply Subtype.ext
  change quadraticChart (circleMap 0 sourceRadius (Real.pi / 2)) = (basepoint : ℂ)
  simpa only [Set.Icc.coe_zero, mul_zero, add_zero, Path.source] using
    sourceCircle_double (0 : unitInterval)

def sourceImageMeridian : Path basepoint basepoint :=
  (sourceMeridian.map sourceChart_continuous).cast sourcePoint_image.symm sourcePoint_image.symm

theorem sourceImageMeridian_eq_square : sourceImageMeridian = localOne.trans localOne := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change quadraticChart (circleMap 0 sourceRadius (Real.pi / 2 + 2 * Real.pi * (t : ℝ))) =
    ((localOne.trans localOne) t : ℂ)
  exact sourceCircle_double t

end HGM.Extras.PuncturedSphere.Generation.OrbifoldChart
