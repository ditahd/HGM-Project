import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.Classification.McKeeSmythLattice

/-!
# Selecting the vertical surgeries by endpoint multiplicity

A repeated root at −1 in the second spectral polynomial excludes both
surgeries with just one explicit factor of X + 1. For an odd-dimensional
vertical surgery, −1 is also a root of the first companion polynomial.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.ClassificationBridge

open Classification

variable {P Q : ℤ[X]} {T : HGM.Triple}

theorem sq_dvd_g_iff_two_le_kappa2 (T : HGM.Triple) :
    (X + 1) ^ 2 ∣ T.g ↔ 2 ≤ T.kappa2 := by
  rw [← T.g_rootMultiplicity_neg_one, le_rootMultiplicity_iff T.g_ne_zero,
    C_neg, C_1, sub_neg_eq_add]

/-- Any endpoint multiplicity beyond the explicit factor goes into the companion. -/
private theorem companion_root {A B : ℝ[X]} {n : ℕ}
    (hA : ¬ A.IsRoot (-1)) (h : A * T.g = (X + 1) ^ n * B) (hk : T.kappa2 ≠ n) :
    B.IsRoot (-1) := by
  by_contra hB
  have ha : A ≠ 0 := by rintro rfl; exact hA (by simp)
  have hb : B ≠ 0 := by rintro rfl; exact hB (by simp)
  have hm := congrArg (rootMultiplicity (-1 : ℝ)) h
  rw [rootMultiplicity_mul (mul_ne_zero ha T.g_ne_zero), rootMultiplicity_eq_zero hA,
    T.g_rootMultiplicity_neg_one, zero_add, mul_comm _ B,
    show (X + 1 : ℝ[X]) = X - C (-1 : ℝ) by simp,
    rootMultiplicity_mul_X_sub_C_pow hb, rootMultiplicity_eq_zero hB, zero_add] at hm
  exact hk hm

private theorem kappa2_ne_two (ho : Odd T.d) : T.kappa2 ≠ 2 := by
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := T.q.even_degree
  have := T.kappa2_add_degree
  omega

theorem S2_isRoot_neg_one (hs : SurgeryRel P Q .S2 T) (ho : Odd T.d) :
    (P.map (Int.castRingHom ℝ)).IsRoot (-1) := by
  exact companion_root (A := 1) (by simp [IsRoot]) (by simpa only [one_mul] using hs.2)
    (kappa2_ne_two ho)

theorem Splus_isRoot_neg_one (hs : SurgeryRel P Q .Splus T) (ho : Odd T.d) :
    (Q.map (Int.castRingHom ℝ)).IsRoot (-1) := by
  exact companion_root (by norm_num [IsRoot]) hs.2 (kappa2_ne_two ho)

private theorem complex_root_neg_one {F : ℤ[X]} (h : (F.map (Int.castRingHom ℝ)).IsRoot (-1)) :
    (F.map (Int.castRingHom ℂ)).eval (-1) = 0 := by
  have hr : (F.map (Int.castRingHom ℝ)).eval (-1) = (↑(F.eval (-1)) : ℝ) := by
    simpa using eval_map_apply (p := F) (Int.castRingHom ℝ) (-1 : ℤ)
  have hz : F.eval (-1) = 0 := by
    rw [IsRoot, hr] at h
    exact_mod_cast h
  simpa [hz] using eval_map_apply (p := F) (Int.castRingHom ℂ) (-1 : ℤ)

/-- In either excluded row the two surgery equations would give a common root at −1. -/
theorem vertical_of_sq_dvd_g {surg : EndpointSurgery} (hi : InterlacingPair P Q)
    (hs : SurgeryRel P Q surg T) (hg : (X + 1) ^ 2 ∣ T.g) :
    surg = .S2 ∨ surg = .Splus := by
  obtain ⟨m, hm, hPm, hQm, hPd, hQd, θ, φ, h0, hlt, htop, hsep, hQ, hP⟩ := hi
  let D : McKeeSmyth.InterlacingData P Q :=
    ⟨m, hm, hPm, hQm, hPd, hQd, θ, φ, h0, hlt, htop, hsep, hQ, hP⟩
  have hk : T.kappa2 ≠ 1 := by
    have := (sq_dvd_g_iff_two_le_kappa2 T).mp hg
    omega
  cases surg with
  | S2 => exact Or.inl rfl
  | Splus => exact Or.inr rfl
  | S0 =>
    have hp : (P.map (Int.castRingHom ℝ)).IsRoot (-1) := by
      have he := congrArg (eval (-1 : ℝ)) hs.1
      norm_num [IsRoot] at he ⊢
      exact he
    have hq : (Q.map (Int.castRingHom ℝ)).IsRoot (-1) :=
      companion_root (A := X - 1) (by norm_num [IsRoot])
        (by simpa only [pow_one] using hs.2) hk
    exact (D.no_common_root_C (-1) ⟨complex_root_neg_one hp, complex_root_neg_one hq⟩).elim
  | Sminus =>
    have hq : (Q.map (Int.castRingHom ℝ)).IsRoot (-1) := by
      have he := congrArg (eval (-1 : ℝ)) hs.1
      norm_num [IsRoot] at he ⊢
      exact he
    have hp : (P.map (Int.castRingHom ℝ)).IsRoot (-1) :=
      companion_root (A := 1) (by simp [IsRoot])
        (by simpa only [one_mul, pow_one] using hs.2) hk
    exact (D.no_common_root_C (-1) ⟨complex_root_neg_one hp, complex_root_neg_one hq⟩).elim

/-- Recover a vertical interlacing core directly from the integral Lorentzian triple. -/
theorem exists_vertical_surgery (T : HGM.Triple) (p q : ℤ[X])
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd5 : 5 ≤ T.d)
    (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly) (hg : (X + 1) ^ 2 ∣ T.g) :
    ∃ P Q : ℤ[X], InterlacingPair P Q ∧ (SurgeryRel P Q .S2 T ∨ SurgeryRel P Q .Splus T) := by
  obtain ⟨s, B, rfl⟩ := lorentzian_exists_angleBlock T hLor huc (by omega)
  have hs : 2 ≤ s := by rw [B.toTriple_dim] at hd5; omega
  obtain ⟨P, Q, surg, hi, _, _, h⟩ := angleBlock_undo_surgery hs B p q hp hq
  rcases vertical_of_sq_dvd_g hi h hg with rfl | rfl
  · exact ⟨P, Q, hi, Or.inl h⟩
  · exact ⟨P, Q, hi, Or.inr h⟩

end HGM.Lorentzian.ClassificationBridge
