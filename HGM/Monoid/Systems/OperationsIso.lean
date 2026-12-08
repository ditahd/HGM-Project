import HGM.Monoid.Systems.Operations
import HGM.Monoid.Systems.MorphismsObservation
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Isomorphisms for reduced products of arbitrary reversible linear systems -/

noncomputable section
namespace HGM.Reversible

variable {V W Z V' W' : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup W'] [Module ℝ W']

/-- Isomorphisms of the two factors give the literal product map on the
ordered coupled realization. -/
def Iso.coupled {S : System V} {T : System W} {S' : System V'} {T' : System W'}
    (f : Iso S S') (g : Iso T T') : Iso (coupled S T) (coupled S' T') where
  toLinearEquiv := f.toLinearEquiv.prodCongr g.toLinearEquiv
  map_X v := by
    apply Prod.ext
    · exact f.map_X v.1
    · change g.toLinearEquiv (T.X v.2 + S.c v.1 • (T.e + T.X T.e)) =
        T'.X (g v.2) + S'.c (f v.1) • (T'.e + T'.X T'.e)
      simp only [map_add, map_smul, g.map_X, g.map_e, f.map_c]
  map_E v := by
    apply Prod.ext
    · change f.toLinearEquiv (T.ν • S.E v.1) = T'.ν • S'.E (f v.1)
      rw [map_smul, f.map_E, g.map_type]
    · exact g.map_E v.2
  map_e := by
    apply Prod.ext f.map_e
    exact g.toLinearEquiv.map_zero
  map_c v := by
    change S'.c (f v.1) + T'.c (g v.2) = S.c v.1 + T.c v.2
    rw [f.map_c, g.map_c]

def Iso.reducedProduct {S : System V} {T : System W} {S' : System V'} {T' : System W'}
    (f : Iso S S') (g : Iso T T') : Iso (reducedProduct S T) (reducedProduct S' T') :=
  (f.coupled g).toHom.reductionIso

theorem transfer_eq_of_iso {S : System V} {T : System W} (f : Iso S T) :
    S.transfer = T.transfer := by
  unfold RankOneSystem.transfer
  congr 1
  ext n
  have h := congrFun f.toHom.map_distinguished_observation (n : ℤ)
  simpa using h

theorem observation_eq_of_transfer_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {S : System V} {T : System W} (h : S.transfer = T.transfer) :
    S.observation S.e = T.observation T.e := by
  have hnonzero : (1 + PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    intro hz
    have h0 := congrArg PowerSeries.constantCoeff hz
    simp at h0
  have hr : S.response = T.response := by
    apply mul_left_cancel₀ hnonzero
    exact h
  apply Observation.observation_ext_forward S.X S.c S.e T.X T.c T.e
  intro n
  have hn := congrArg (PowerSeries.coeff n) hr
  simpa using hn

def Iso.ofTransfer [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {S : System V} {T : System W} (hS : Reduced S) (hT : Reduced T)
    (h : S.transfer = T.transfer) : Iso S T :=
  Iso.ofObservation hS hT (observation_eq_of_transfer_eq h)

@[simp] theorem unitSystem_transfer : unitSystem.transfer = 1 := by
  rw [RankOneSystem.transfer_normalization]
  simp

/-- The group identity is a genuine one-dimensional reduced system, whose
shift violates the standing spectral exclusion. -/
theorem unitSystem_not_standing : ¬ Standing unitSystem := by
  intro h
  have hinj := h.shift_add_bijective.injective
  have hz : (0 : ℝ) = 1 := hinj (by simp)
  exact zero_ne_one hz

/-- Commutativity concerns the reduced systems. The two unreduced ordered
blocks retain their different coordinate presentations. -/
def reducedProductComm [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : System V) (T : System W) : Iso (reducedProduct S T) (reducedProduct T S) :=
  Iso.ofTransfer (reducedProduct_reduced S T) (reducedProduct_reduced T S) (by
    rw [reducedProduct_transfer, reducedProduct_transfer, mul_comm])

def reducedProductAssoc [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ Z] (S : System V) (T : System W) (R : System Z) :
    Iso (reducedProduct (reducedProduct S T) R) (reducedProduct S (reducedProduct T R)) :=
  Iso.ofTransfer (reducedProduct_reduced _ _) (reducedProduct_reduced _ _) (by
    simp only [reducedProduct_transfer, mul_assoc])

def reducedProductUnitLeft [FiniteDimensional ℝ V] (S : System V) (hS : Reduced S) :
    Iso (reducedProduct unitSystem S) S :=
  Iso.ofTransfer (reducedProduct_reduced _ _) hS (by
    rw [reducedProduct_transfer, unitSystem_transfer, one_mul])

def reducedProductUnitRight [FiniteDimensional ℝ V] (S : System V) (hS : Reduced S) :
    Iso (reducedProduct S unitSystem) S :=
  Iso.ofTransfer (reducedProduct_reduced _ _) hS (by
    rw [reducedProduct_transfer, unitSystem_transfer, mul_one])

end HGM.Reversible
