import HGM.Monoid.Triples.Data
import HGM.Monoid.Systems.Positivity
import HGM.Core.Model.Cones
import HGM.Monoid.Triples.CyclotomicThinFamilies
import HGM.Core.Reversible.DualThinness

/-!
# Positive triples in Part I

Ordinary positivity includes admissibility and the literal uniform path
condition. Finite-order positive bases are a separate predicate. The comparison
with the checked paired/orbit core is proved below, rather than defining
ordinary positivity using the older predicate that included bases.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

def Positive (T : Triple) : Prop :=
  T.Admissible ∧ HGM.Reversible.PathPositive T.system

def PhasedPositiveBase (T : Triple) : Prop := T.toTriple.PositiveBase

theorem positive_iff_positiveAdmissible (T : Triple) :
    T.Positive ↔ T.toTriple.PositiveAdmissible := by
  constructor
  · rintro ⟨ha, hpath⟩
    rcases Nat.even_or_odd T.d with he | ho
    · exact (T.toTriple.positiveAdmissible_even_iff ha he).mpr
        ((HGM.Reversible.pathPositive_iff_evenPaired T.system
          (T.toTriple.system_sign_even he)).mp hpath)
    · exact (T.toTriple.positiveAdmissible_iff_oddPaired ha ho).mpr
        ((HGM.Reversible.pathPositive_iff_oddPaired T.system
          (T.toTriple.system_sign_odd ho)).mp hpath)
  · intro hpos
    refine ⟨hpos.1, ?_⟩
    rcases Nat.even_or_odd T.d with he | ho
    · exact (HGM.Reversible.pathPositive_iff_evenPaired T.system
        (T.toTriple.system_sign_even he)).mpr
        ((T.toTriple.positiveAdmissible_even_iff hpos.1 he).mp hpos)
    · exact (HGM.Reversible.pathPositive_iff_oddPaired T.system
        (T.toTriple.system_sign_odd ho)).mpr
        ((T.toTriple.positiveAdmissible_iff_oddPaired hpos.1 ho).mp hpos)

theorem Positive.admissible {T : Triple} (hT : T.Positive) : T.Admissible := hT.1

theorem Positive.pathPositive {T : Triple} (hT : T.Positive) :
    HGM.Reversible.PathPositive T.system := hT.2

theorem not_positive_of_base (T : Triple) (hb : T.Base) : ¬ T.Positive := by
  intro hp
  have ha : 0 < T.toTriple.kappa2 := hp.1
  have hz : T.toTriple.kappa2 = 0 := hb
  omega

theorem phasedPositiveBase_not_positive (T : Triple) (hb : T.PhasedPositiveBase) :
    ¬ T.Positive := T.not_positive_of_base hb.1

def product (T U : Triple) : Triple :=
  ⟨T.toTriple.product U.toTriple,
    T.toTriple.product_unitCircleRoots U.toTriple
      T.unitCircle.1 T.unitCircle.2 U.unitCircle.1 U.unitCircle.2⟩

def lift (T : Triple) : Triple := ⟨T.toTriple.lift, T.unitCircle⟩

def raise (T : Triple) (k : ℕ) : Triple := ⟨T.toTriple.raise k, T.unitCircle⟩

def dual (T : Triple) (ha : T.Admissible) : Triple :=
  ⟨T.toTriple.dual ha,
    HGM.UnitCircle.roots_comp_neg T.unitCircle.2,
    HGM.UnitCircle.roots_comp_neg T.unitCircle.1⟩

@[simp] theorem product_toTriple (T U : Triple) :
    (T.product U).toTriple = T.toTriple.product U.toTriple := rfl

@[simp] theorem lift_toTriple (T : Triple) : T.lift.toTriple = T.toTriple.lift := rfl

@[simp] theorem raise_toTriple (T : Triple) (k : ℕ) :
    (T.raise k).toTriple = T.toTriple.raise k := rfl

@[simp] theorem dual_toTriple (T : Triple) (ha : T.Admissible) :
    (T.dual ha).toTriple = T.toTriple.dual ha := rfl

theorem product_positive (T U : Triple) (hT : T.Positive) (hU : U.Positive) :
    (T.product U).Positive :=
  (positive_iff_positiveAdmissible _).mpr
    (T.toTriple.product_positiveAdmissible U.toTriple
      (T.positive_iff_positiveAdmissible.mp hT)
      (U.positive_iff_positiveAdmissible.mp hU))

theorem lift_positive (T : Triple) (hT : T.Positive) : T.lift.Positive :=
  (positive_iff_positiveAdmissible _).mpr
    (T.toTriple.lift_positiveAdmissible (T.positive_iff_positiveAdmissible.mp hT))

theorem raise_positive (T : Triple) (hT : T.Positive) (k : ℕ) : (T.raise k).Positive :=
  (positive_iff_positiveAdmissible _).mpr
    (T.toTriple.raise_positiveAdmissible (T.positive_iff_positiveAdmissible.mp hT) k)

theorem dual_positive_iff (T : Triple) (ha : T.Admissible) :
    T.Positive ↔ (T.dual ha).Positive := by
  rw [T.positive_iff_positiveAdmissible, (T.dual ha).positive_iff_positiveAdmissible]
  exact T.toTriple.positiveAdmissible_dual_iff ha T.unitCircle.1 T.unitCircle.2

theorem lift_phasedPositiveBase (T : Triple) (hT : T.PhasedPositiveBase) :
    T.lift.Positive :=
  (positive_iff_positiveAdmissible _).mpr (T.toTriple.lift_positiveBase hT)

theorem product_phasedPositiveBase (T U : Triple) (hT : T.Positive)
    (ho : Odd T.d) (hb : U.Base) {n : ℕ} (L : U.toTriple.EvenPhasedSystem n)
    (hperiod : T.system.X.toLinearMap ^ n = 1) : (T.product U).Positive :=
  (positive_iff_positiveAdmissible _).mpr
    (T.toTriple.product_positiveAdmissible_of_finiteOrderBase U.toTriple
      (T.positive_iff_positiveAdmissible.mp hT) ho hb L hperiod)

/-- The no-cancellation product appearing in the odd case of Theorem C. -/
def BinaryPositiveProduct (T : Triple) : Prop :=
  ∃ A C : Triple, A.Positive ∧ C.Positive ∧
    IsCoprime A.p.poly C.q.poly ∧ IsCoprime C.p.poly A.q.poly ∧ T = A.product C

theorem BinaryPositiveProduct.toCore {T : Triple} (h : T.BinaryPositiveProduct) :
    T.toTriple.PositiveBinaryProduct := by
  obtain ⟨A, C, hA, hC, hpq, hqp, rfl⟩ := h
  exact ⟨A.toTriple, C.toTriple, A.positive_iff_positiveAdmissible.mp hA,
    C.positive_iff_positiveAdmissible.mp hC, hpq, hqp, rfl⟩

theorem BinaryPositiveProduct.positive {T : Triple} (h : T.BinaryPositiveProduct) :
    T.Positive :=
  T.positive_iff_positiveAdmissible.mpr h.toCore.positiveAdmissible

/-- Thinness duality concerns the literal companion groups and their actual
complex closures, with the standard integer coordinate lattice. -/
theorem dual_thin_iff (T : Triple) (ha : T.Admissible) (P Q : Polynomial ℤ)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ ↔
      HGM.CompanionCoordinates.Thin (T.dual ha).toTriple
        (Q.comp (-Polynomial.X)) (P.comp (-Polynomial.X))
        (T.toTriple.dual_p_map_int ha Q hQ) (T.toTriple.dual_q_map_int ha P hP) :=
  T.toTriple.dual_thin_iff ha P Q hP hQ

end HGM.Monoid.Triples.Triple
