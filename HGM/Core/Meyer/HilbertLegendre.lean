import HGM.Core.Meyer.HilbertGenerators
import Mathlib.Data.Nat.Squarefree

/-! # Legendre-symbol interpretation of the explicit odd-place signs -/

namespace HGM.Core.MeyerHilbert

theorem oddSign_zero_zero (p : ℕ) [Fact p.Prime] (u v : ℤ) :
    oddSign p 0 0 u v = 1 := by simp [oddSign]

theorem oddSign_zero_one (p : ℕ) [Fact p.Prime] (u v : ℤ) :
    oddSign p 0 1 u v = legendreSym p u := by simp [oddSign]

theorem oddSign_one_zero (p : ℕ) [Fact p.Prime] (u v : ℤ) :
    oddSign p 1 0 u v = legendreSym p v := by simp [oddSign]

theorem oddSign_one_one (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u v : ℤ) :
    oddSign p 1 1 u v = legendreSym p (-u * v) := by
  have hn : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2,
      ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2)]
  simp only [oddSign, one_mul, pow_one, ← neg_one_mul u, legendreSym.mul, hn]

theorem oddSign_zero_one_eq_one_iff (p : ℕ) [Fact p.Prime] (u v : ℤ)
    (hu : (u : ZMod p) ≠ 0) :
    oddSign p 0 1 u v = 1 ↔ IsSquare (u : ZMod p) := by
  rw [oddSign_zero_one, legendreSym.eq_one_iff p hu]

theorem oddSign_one_zero_eq_one_iff (p : ℕ) [Fact p.Prime] (u v : ℤ)
    (hv : (v : ZMod p) ≠ 0) :
    oddSign p 1 0 u v = 1 ↔ IsSquare (v : ZMod p) := by
  rw [oddSign_one_zero, legendreSym.eq_one_iff p hv]

theorem oddSign_one_one_eq_one_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u v : ℤ)
    (hu : (u : ZMod p) ≠ 0) (hv : (v : ZMod p) ≠ 0) :
    oddSign p 1 1 u v = 1 ↔ IsSquare (-(u : ZMod p) * (v : ZMod p)) := by
  rw [oddSign_one_one p hp2]
  have hne : ((-u * v : ℤ) : ZMod p) ≠ 0 := by
    simpa using mul_ne_zero (neg_ne_zero.mpr hu) hv
  simpa using legendreSym.eq_one_iff p hne

theorem parity_le_one (p : ℕ) (a : ℤ) : parity p a ≤ 1 := by
  unfold parity
  split_ifs <;> omega

theorem pow_parity_mul_unitPart (p : ℕ) (a : ℤ) :
    (p : ℤ) ^ parity p a * unitPart p a = a := by
  by_cases hpa : (p : ℤ) ∣ a
  · simp [parity, unitPart, hpa, Int.mul_ediv_cancel' hpa]
  · simp [parity, unitPart, hpa]

theorem unitPart_not_dvd (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : Squarefree a) :
    ¬(p : ℤ) ∣ unitPart p a := by
  by_cases hpa : (p : ℤ) ∣ a
  · intro hu
    have hf := pow_parity_mul_unitPart p a
    simp only [parity, if_pos hpa, pow_one] at hf
    have hsq : (p : ℤ) * (p : ℤ) ∣ a := by
      rcases hu with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hf, hc]
      ring
    have hunit := ha (p : ℤ) hsq
    have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hpz.not_unit hunit
  · simp [unitPart, parity, hpa]

theorem unitPart_two_odd (a : ℤ) (ha : Squarefree a) : Odd (unitPart 2 a) := by
  rw [Int.odd_iff]
  have hn := unitPart_not_dvd 2 Nat.prime_two a ha
  omega

theorem unitPart_zmod_ne_zero (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : Squarefree a) :
    (unitPart p a : ZMod p) ≠ 0 := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr (unitPart_not_dvd p hp a ha)

end HGM.Core.MeyerHilbert
