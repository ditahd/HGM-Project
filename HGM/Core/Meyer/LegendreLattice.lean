import HGM.Core.Meyer.LegendreIdentity
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The congruence lattice in Legendre's ternary theorem

Three elementary linear residue conditions force the diagonal ternary value
to be divisible by the product of its pairwise coprime coefficients. Encoding
them in a finite additive group permits a direct finite-box pigeonhole proof,
without a covolume calculation or an analytic geometry-of-numbers theorem.
-/

namespace HGM.Core.MeyerLegendreLattice

/-- The three linear congruences defining the Legendre lattice. -/
def residueMap (a b c : ℕ) (sa : ZMod a) (sb : ZMod b) (sc : ZMod c) :
    (Fin 3 → ℤ) →+ ZMod a × ZMod b × ZMod c where
  toFun u := ((b : ZMod a) * (u 1 : ZMod a) - sa * (u 2 : ZMod a),
    (a : ZMod b) * (u 0 : ZMod b) - sb * (u 2 : ZMod b),
    (a : ZMod c) * (u 0 : ZMod c) - sc * (u 1 : ZMod c))
  map_zero' := by simp
  map_add' u v := by
    ext <;> simp only [Pi.add_apply, Int.cast_add, Prod.fst_add, Prod.snd_add] <;> ring

/-- The integral diagonal ternary form with two positive coefficients. -/
def value (a b c : ℕ) (u : Fin 3 → ℤ) : ℤ :=
  (a : ℤ) * u 0 ^ 2 + (b : ℤ) * u 1 ^ 2 - (c : ℤ) * u 2 ^ 2

/-- A vector satisfying the three linear congruences represents a multiple
of the product of the coefficients. -/
theorem product_dvd_value_of_residueMap_eq_zero (a b c : ℕ)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (sa : ZMod a) (sb : ZMod b) (sc : ZMod c)
    (hsa : sa ^ 2 = (b * c : ℕ)) (hsb : sb ^ 2 = (a * c : ℕ))
    (hsc : sc ^ 2 = -(a * b : ℕ))
    (u : Fin 3 → ℤ) (hu : residueMap a b c sa sb sc u = 0) :
    ((a * b * c : ℕ) : ℤ) ∣ value a b c u := by
  have hA : (b : ZMod a) * (u 1 : ZMod a) = sa * (u 2 : ZMod a) := by
    have hh := congrArg Prod.fst hu
    change (b : ZMod a) * (u 1 : ZMod a) - sa * (u 2 : ZMod a) = 0 at hh
    exact sub_eq_zero.mp hh
  have hB : (a : ZMod b) * (u 0 : ZMod b) = sb * (u 2 : ZMod b) := by
    have hh := congrArg (fun v : ZMod a × ZMod b × ZMod c => v.2.1) hu
    change (a : ZMod b) * (u 0 : ZMod b) - sb * (u 2 : ZMod b) = 0 at hh
    exact sub_eq_zero.mp hh
  have hC : (a : ZMod c) * (u 0 : ZMod c) = sc * (u 1 : ZMod c) := by
    have hh := congrArg (fun v : ZMod a × ZMod b × ZMod c => v.2.2) hu
    change (a : ZMod c) * (u 0 : ZMod c) - sc * (u 1 : ZMod c) = 0 at hh
    exact sub_eq_zero.mp hh
  have hsa' : sa ^ 2 = (b : ZMod a) * (c : ZMod a) := by
    simpa only [Nat.cast_mul] using hsa
  have hsb' : sb ^ 2 = (a : ZMod b) * (c : ZMod b) := by
    simpa only [Nat.cast_mul] using hsb
  have hsc' : sc ^ 2 = -((a : ZMod c) * (b : ZMod c)) := by
    simpa only [Nat.cast_mul] using hsc
  have hqa : (value a b c u : ZMod a) = 0 := by
    have hq : (value a b c u : ZMod a) =
        (b : ZMod a) * (u 1 : ZMod a) ^ 2 - (c : ZMod a) * (u 2 : ZMod a) ^ 2 := by
      simp [value]
    have hh : (b : ZMod a) * (value a b c u : ZMod a) = 0 := by
      calc
        _ = ((b : ZMod a) * (u 1 : ZMod a)) ^ 2 -
            ((b : ZMod a) * c) * (u 2 : ZMod a) ^ 2 := by rw [hq]; ring
        _ = 0 := by rw [hA, mul_pow, hsa']; ring
    apply ((ZMod.isUnit_iff_coprime b a).mpr hab.symm).mul_left_cancel
    simpa only [mul_zero] using hh
  have hqb : (value a b c u : ZMod b) = 0 := by
    have hq : (value a b c u : ZMod b) =
        (a : ZMod b) * (u 0 : ZMod b) ^ 2 - (c : ZMod b) * (u 2 : ZMod b) ^ 2 := by
      simp [value]
    have hh : (a : ZMod b) * (value a b c u : ZMod b) = 0 := by
      calc
        _ = ((a : ZMod b) * (u 0 : ZMod b)) ^ 2 -
            ((a : ZMod b) * c) * (u 2 : ZMod b) ^ 2 := by rw [hq]; ring
        _ = 0 := by rw [hB, mul_pow, hsb']; ring
    apply ((ZMod.isUnit_iff_coprime a b).mpr hab).mul_left_cancel
    simpa only [mul_zero] using hh
  have hqc : (value a b c u : ZMod c) = 0 := by
    have hq : (value a b c u : ZMod c) =
        (a : ZMod c) * (u 0 : ZMod c) ^ 2 + (b : ZMod c) * (u 1 : ZMod c) ^ 2 := by
      simp [value]
    have hh : (a : ZMod c) * (value a b c u : ZMod c) = 0 := by
      calc
        _ = ((a : ZMod c) * (u 0 : ZMod c)) ^ 2 +
            ((a : ZMod c) * b) * (u 1 : ZMod c) ^ 2 := by rw [hq]; ring
        _ = 0 := by rw [hC, mul_pow, hsc']; ring
    apply ((ZMod.isUnit_iff_coprime a c).mpr hac).mul_left_cancel
    simpa only [mul_zero] using hh
  have hda := (ZMod.intCast_zmod_eq_zero_iff_dvd (value a b c u) a).mp hqa
  have hdb := (ZMod.intCast_zmod_eq_zero_iff_dvd (value a b c u) b).mp hqb
  have hdc := (ZMod.intCast_zmod_eq_zero_iff_dvd (value a b c u) c).mp hqc
  simpa only [Nat.cast_mul] using
    ((hac.isCoprime.mul_left hbc.isCoprime).mul_dvd (hab.isCoprime.mul_dvd hda hdb) hdc)

/-- Equal residues give a nonzero congruence-lattice vector when the two
integer vectors are distinct. -/
theorem difference_mem_kernel_of_eq (a b c : ℕ)
    (sa : ZMod a) (sb : ZMod b) (sc : ZMod c)
    {u v : Fin 3 → ℤ} (huv : residueMap a b c sa sb sc u = residueMap a b c sa sb sc v) :
    residueMap a b c sa sb sc (u - v) = 0 := by
  rw [map_sub, huv, sub_self]

end HGM.Core.MeyerLegendreLattice
