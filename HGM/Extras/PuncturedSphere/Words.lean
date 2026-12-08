import HGM.Extras.PuncturedSphere.Basic

/-!
# Actual path classes and the map from words in the two finite local loops

The target is the fundamental group of the actual twice-punctured plane.
No surjectivity or injectivity of `wordMap` is asserted here. In particular,
the universal property of a free group is not used as a substitute for
the topological free-generation theorem.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere

abbrev PiOne := FundamentalGroup Space basepoint

def loopClass (p : Path basepoint basepoint) : PiOne :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

/-- Mathlib's endomorphism multiplication has the same composition order as
linear operators: the right factor's path is traversed first. -/
theorem loopClass_trans (p q : Path basepoint basepoint) :
    loopClass (p.trans q) = loopClass q * loopClass p := rfl

theorem loopClass_refl : loopClass (Path.refl basepoint) = 1 := rfl

theorem loopClass_homotopic {p q : Path basepoint basepoint}
    (h : p.Homotopic q) : loopClass p = loopClass q := Quotient.sound h

def localZeroClass : PiOne := loopClass localZero
def localOneClass : PiOne := loopClass localOne
def positiveInfinityClass : PiOne := loopClass positiveInfinity

/-- The two actual finite local loop classes, as generators for a word map. -/
def finiteLocalClasses (i : Fin 2) : PiOne := if i = 0 then localZeroClass else localOneClass

def wordMap : FreeGroup (Fin 2) →* PiOne := FreeGroup.lift finiteLocalClasses

@[simp] theorem wordMap_zero : wordMap (FreeGroup.of 0) = localZeroClass := by
  simp [wordMap, finiteLocalClasses]

@[simp] theorem wordMap_one : wordMap (FreeGroup.of 1) = localOneClass := by
  simp [wordMap, finiteLocalClasses]

/-- An exact description of the image, without claiming this subgroup is all
of the fundamental group. -/
theorem wordMap_range : wordMap.range =
    Subgroup.closure ({localZeroClass, localOneClass} : Set PiOne) := by
  rw [wordMap, FreeGroup.range_lift_eq_closure]
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [finiteLocalClasses]
  · intro hz
    rcases hz with hz | hz
    · exact ⟨0, by simpa [finiteLocalClasses] using hz.symm⟩
    · exact ⟨1, by simpa [finiteLocalClasses] using hz.symm⟩

/-- The inverse concatenation loop is an actual path. It is kept distinct
from the geometric positive infinity loop pending their topological
identification. -/
def inverseFiniteProduct : Path basepoint basepoint := (localOne.trans localZero).symm

/-- The cancellation relation is proved at the path-homotopy level. -/
theorem inverseFiniteProduct_relation :
    (inverseFiniteProduct.trans (localOne.trans localZero)).Homotopic
      (Path.refl basepoint) :=
  Path.Homotopic.symm_trans (localOne.trans localZero)

theorem inverseFiniteProduct_class_relation :
    localZeroClass * localOneClass * loopClass inverseFiniteProduct = 1 := by
  calc
    _ = loopClass (inverseFiniteProduct.trans (localOne.trans localZero)) := by
      rw [loopClass_trans, loopClass_trans]
      rfl
    _ = loopClass (Path.refl basepoint) := loopClass_homotopic inverseFiniteProduct_relation
    _ = 1 := loopClass_refl

end HGM.Extras.PuncturedSphere
