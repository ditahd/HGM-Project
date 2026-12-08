import HGM.Extras.DworkGeometry.CohomologyTopology
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Explicit affine charts on the actual projectivization -/

noncomputable section
open scoped LinearAlgebra.Projectivization

namespace HGM.Extras.DworkGeometry

variable {n : ℕ}

/-- The normalized homogeneous representative of an affine coordinate tuple. -/
def affineInsert (i : Fin (n + 1)) (z : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  i.insertNth 1 z

@[simp] theorem affineInsert_same (i : Fin (n + 1)) (z : Fin n → ℂ) :
    affineInsert i z i = 1 := by simp [affineInsert]

@[simp] theorem affineInsert_succAbove (i : Fin (n + 1)) (z : Fin n → ℂ) (j : Fin n) :
    affineInsert i z (i.succAbove j) = z j := by simp [affineInsert]

theorem affineInsert_ne_zero (i : Fin (n + 1)) (z : Fin n → ℂ) :
    affineInsert i z ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp at hi

/-- The open chart domain, defined without a choice of homogeneous representative. -/
def affineSource (i : Fin (n + 1)) : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  {p | ∃ (x : Fin (n + 1) → ℂ) (hx : x ≠ 0),
    p = Projectivization.mk ℂ x hx ∧ x i ≠ 0}

theorem mk_mem_affineSource_iff (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ)
    (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ affineSource i ↔ x i ≠ 0 := by
  constructor
  · rintro ⟨y, hy, he, hiy⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ x y hx hy).mp he
    rw [← ha]
    change (a : ℂ) * y i ≠ 0
    exact mul_ne_zero a.ne_zero hiy
  · intro hi
    exact ⟨x, hx, rfl, hi⟩

/-- Homogeneous ratios descend to a function on the actual quotient. -/
def affineCoordinates (i : Fin (n + 1)) :
    (ℙ ℂ (Fin (n + 1) → ℂ)) → (Fin n → ℂ) :=
  Projectivization.lift
    (fun x : {x : Fin (n + 1) → ℂ // x ≠ 0} =>
      fun j => x.val (i.succAbove j) / x.val i)
    (by
      intro a b t hab
      have ht : t ≠ 0 := by
        intro hz
        apply a.property
        rw [hab, hz, zero_smul]
      funext j
      change a.val (i.succAbove j) / a.val i = _
      rw [hab]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_div_mul_left _ _ ht)

@[simp] theorem affineCoordinates_mk (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ)
    (hx : x ≠ 0) :
    affineCoordinates i (Projectivization.mk ℂ x hx) =
      fun j => x (i.succAbove j) / x i := rfl

/-- The inverse affine chart is the genuine quotient class of its normalized tuple. -/
def affineInverse (i : Fin (n + 1)) (z : Fin n → ℂ) : ℙ ℂ (Fin (n + 1) → ℂ) :=
  Projectivization.mk ℂ (affineInsert i z) (affineInsert_ne_zero i z)

theorem affineInverse_mem_source (i : Fin (n + 1)) (z : Fin n → ℂ) :
    affineInverse i z ∈ affineSource i := by
  apply (mk_mem_affineSource_iff i _ _).mpr
  simp

@[simp] theorem affineCoordinates_inverse (i : Fin (n + 1)) (z : Fin n → ℂ) :
    affineCoordinates i (affineInverse i z) = z := by
  funext j
  simp [affineInverse]

theorem affineInsert_coordinates_mk (i : Fin (n + 1)) (x : Fin (n + 1) → ℂ)
    (hx : x ≠ 0) (hi : x i ≠ 0) :
    affineInsert i (affineCoordinates i (Projectivization.mk ℂ x hx)) = (x i)⁻¹ • x := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [hi]
  · funext j
    simp [Fin.removeNth, div_eq_mul_inv, mul_comm]

theorem affineInverse_coordinates (i : Fin (n + 1))
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) (hp : p ∈ affineSource i) :
    affineInverse i (affineCoordinates i p) = p := by
  induction p using Projectivization.ind with
  | h x hx =>
    have hi := (mk_mem_affineSource_iff i x hx).mp hp
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
    refine ⟨Units.mk0 (x i)⁻¹ (inv_ne_zero hi), ?_⟩
    change (x i)⁻¹ • x = _
    exact (affineInsert_coordinates_mk i x hx hi).symm

theorem exists_affineSource (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    ∃ i : Fin (n + 1), p ∈ affineSource i := by
  classical
  induction p using Projectivization.ind with
  | h x hx =>
    have hex : ∃ i, x i ≠ 0 := by
      by_contra h
      apply hx
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, (mk_mem_affineSource_iff i x hx).mpr hi⟩

/-- The literal rational change between affine homogeneous-coordinate charts. -/
def affineTransition (i j : Fin (n + 1)) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => affineInsert i z (j.succAbove k) / affineInsert i z j

theorem affineCoordinates_inverse_change (i j : Fin (n + 1)) (z : Fin n → ℂ) :
    affineCoordinates j (affineInverse i z) = affineTransition i j z := rfl

end HGM.Extras.DworkGeometry
