import Mathlib.Algebra.Polynomial.Expand
import HGM.Lorentzian.OriginInterlace.Degree
import HGM.Lorentzian.OriginInterlace.AD
import HGM.Lorentzian.OriginInterlace.D4
import HGM.Lorentzian.OriginInterlace.Sign
import HGM.Lorentzian.OriginInterlace.Dilate

/-!
# Interlacing for origins of pure A/D type

Only seed admissibility and a positive dilation are required. Neither the surgery
nor the lower bound on output degree in `FiniteCoreOrigin.Admissible` occurs here.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.Classification

private theorem geom_half {k : ℕ} (h : Even k) : (geomSum k).eval (-1) = 0 := by
  rw [geomSum_eq_blockGeomSum, eval_neg_one_blockGeomSum, if_neg (by decide), if_pos h]

private theorem generic_half (g : GenericSeed) (hg : g.Admissible) :
    g.rawPair.1.eval (-1) = 0 ∨ g.rawPair.2.eval (-1) = 0 := by
  cases g with
  | A m j =>
    obtain ⟨_, _, h2j, _⟩ := hg
    rcases Nat.even_or_odd (m + 1) with hm | hm
    · exact Or.inl (geom_half hm)
    right
    dsimp only [GenericSeed.rawPair]
    rcases Nat.even_or_odd j with hj | hj
    · simp [hj.neg_one_pow]
    · obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := hj
      have he : Even (m + 1 - j) := ⟨a - b, by omega⟩
      rw [eval_mul, geom_half he, mul_zero]
  | D m j =>
    obtain ⟨_, _, hjm, _⟩ := hg
    rcases Nat.even_or_odd m with hm | hm
    · right
      dsimp only [GenericSeed.rawPair]
      rcases Nat.even_or_odd j with hj | hj
      · simp [hj.neg_one_pow]
      · obtain ⟨a, ha⟩ := hm
        obtain ⟨b, hb⟩ := hj
        have ho : Odd (m - j) := ⟨a - b - 1, by omega⟩
        simp [ho.neg_one_pow]
    · left
      simp [GenericSeed.rawPair, hm.neg_one_pow]

/-- Both pre-signs and every positive dilation of a pure A/D seed give an
interlacing pair, even for origins below the output degree cutoff. -/
theorem FiniteCoreOrigin.interlacingPair_pureAD (o : FiniteCoreOrigin)
    (hs : match o.seed with | .inl g => g.Admissible | .inr _ => True)
    (hℓ : 0 < o.dilation) (hpure : o.isPureAD = true) :
    InterlacingPair o.dilatedPair.1 o.dilatedPair.2 := by
  obtain ⟨s, b, ℓ, surg⟩ := o
  let r := Sum.elim GenericSeed.rank SporadicSeed.rank s
  obtain ⟨hp, hq, hdp, hdq⟩ := seedPolyPair_monic_natDegree s b hs
  have hturns : 0 < r ∧ Turns (seedPolyPair s b).1 (seedPolyPair s b).2 r := by
    cases s with
    | inl g =>
      have hm : 0 < g.rank := by
        cases g with
        | A m j => exact hs.1
        | D m j => exact lt_of_lt_of_le (by decide : 0 < 3) hs.1
      refine ⟨hm, ?_⟩
      have ht := g.turns_rawPair hs
      cases b
      · exact ht
      · obtain ⟨hp', hq', hdp', hdq'⟩ := g.monic_natDegree hs
        exact ht.preSign hm hp' hq' hdp' hdq' (generic_half g hs)
    | inr sp =>
      have he : sp = .A := by
        cases sp <;> first | rfl | simp only [FiniteCoreOrigin.isPureAD, Bool.false_eq_true] at hpure
      subst sp
      exact ⟨(by decide : 0 < 4), SporadicSeed.turns_A b⟩
  have ht := hturns.2.dilate hturns.1 hℓ
  refine ht.interlacingPair (Nat.mul_pos hturns.1 hℓ) (hp.expand hℓ) (hq.expand hℓ) ?_ ?_
  · rw [natDegree_comp, natDegree_X_pow, hdp]
  · rw [natDegree_comp, natDegree_X_pow, hdq]

end HGM.Lorentzian.Classification
