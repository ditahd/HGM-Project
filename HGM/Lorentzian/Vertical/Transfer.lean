import HGM.Lorentzian.RationalCore.DetMoment
import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.UniversalADE.Basic
import HGM.Lorentzian.Vertical.Realization

/-!
# The vertical transfer identity

Reversing the surgery equations and substituting `-X` gives the numerator
and denominator appearing in the rank-one determinant identity. The universal
ADE moment identity then gives the moments on the vertical space.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalRealization

private theorem reverse_linear (c : ℝ) :
    (X + C c).reverse = 1 + C c * X := by
  have hx : (X : ℝ[X]).reverse = 1 := by
    simpa only [Polynomial.reverse, natDegree_X] using (Polynomial.reflect_one_X (R := ℝ))
  rw [reverse_add_C, hx, natDegree_X, pow_one]

private theorem reversed_surgery (T : HGM.Triple) (u p q : ℝ[X])
    (hf : u * T.f = (X - 1) ^ 2 * p) (hg : u * T.g = (X + 1) ^ 2 * q) :
    u.reverse.comp (-X) * (C T.nu * T.f.comp (-X)) = (1 + X) ^ 2 * p.reverse.comp (-X) ∧
      u.reverse.comp (-X) * T.delta = (1 - X) ^ 2 * q.reverse.comp (-X) := by
  have hm : (X - 1 : ℝ[X]).reverse = 1 - X := by
    simpa only [C_neg, C_1, neg_one_mul, sub_eq_add_neg] using reverse_linear (-1)
  have hp : (X + 1 : ℝ[X]).reverse = 1 + X := by
    simpa only [C_1, one_mul] using reverse_linear 1
  have hf' := congrArg (fun u : ℝ[X] => u.reverse.comp (-X)) hf
  have hg' := congrArg (fun u : ℝ[X] => u.reverse.comp (-X)) hg
  constructor
  · simpa only [pow_two, T.f_reverse, reverse_mul_of_domain, hm, mul_comp, C_comp,
      sub_comp, one_comp, X_comp, sub_neg_eq_add] using hf'
  · simpa only [HGM.Triple.delta, pow_two, reverse_mul_of_domain, hm, hp, T.g_reverse,
      mul_comp, sub_comp, add_comp, one_comp, X_comp, sub_neg_eq_add, ← sub_eq_add_neg] using hg'

variable {N : ℕ} (D : Data N)

/-- Whenever one common monic multiplier restores the two endpoint
squares, the Euclidean determinant series supplies the ambient moments. -/
theorem moments_of_multiplied_surgery {T : HGM.Triple}
    (u p₀ q₀ : ℝ[X]) (hu : u.Monic)
    (hf : u * T.f = (X - 1) ^ 2 * p₀) (hg : u * T.g = (X + 1) ^ 2 * q₀)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) (hβ : D.β = a + D.R a)
    (hcore : (q₀.reverse.comp (-X) : PowerSeries ℝ) *
        (PowerSeries.mk (fun k => inner ℝ a ((D.R ^ k) a)) - 1) =
      (p₀.reverse.comp (-X) : PowerSeries ℝ)) : D.Moments T := by
  let W : PowerSeries ℝ :=
    PowerSeries.mk (fun k => Q2R N (eHatR N) (((XHatR D.R D.hR D.β) ^ k) (eHatR N))) - 1
  let F := PowerSeries.mk (fun k => inner ℝ a ((D.R ^ k) a)) - 1
  let p := p₀.reverse.comp (-X)
  let q := q₀.reverse.comp (-X)
  change (q : PowerSeries ℝ) * F = (p : PowerSeries ℝ) at hcore
  have hamb : (1 - PowerSeries.X) ^ 2 * W = (1 + PowerSeries.X) ^ 2 * F := by
    unfold W
    rw [hβ]
    exact UniversalADE.universal_ade_moment_series D.R D.hR a ha
  let U : PowerSeries ℝ := (u.reverse.comp (-X) : ℝ[X])
  have hne : U ≠ 0 := by
    intro he
    have h := congrArg PowerSeries.constantCoeff he
    simp only [U, Polynomial.constantCoeff_coe, coeff_comp_neg_X_real, pow_zero,
      coeff_zero_reverse, hu.leadingCoeff, mul_one, map_zero, one_ne_zero] at h
  obtain ⟨hn, hd⟩ := reversed_surgery T u p₀ q₀ hf hg
  have hn' : U * ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) =
      (1 + PowerSeries.X) ^ 2 * (p : PowerSeries ℝ) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_pow] using congrArg (fun l : ℝ[X] => (l : PowerSeries ℝ)) hn
  have hd' : U * (T.delta : PowerSeries ℝ) = (1 - PowerSeries.X) ^ 2 * (q : PowerSeries ℝ) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_pow] using congrArg (fun l : ℝ[X] => (l : PowerSeries ℝ)) hd
  have hW : W = T.functionSeries := by
    rw [HGM.Triple.functionSeries, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    apply mul_left_cancel₀ hne
    calc
      U * (W * (T.delta : PowerSeries ℝ)) = U * (T.delta : PowerSeries ℝ) * W := by ring
      _ = (q : PowerSeries ℝ) * ((1 - PowerSeries.X) ^ 2 * W) := by rw [hd']; ring
      _ = (1 + PowerSeries.X) ^ 2 * ((q : PowerSeries ℝ) * F) := by rw [hamb]; ring
      _ = U * ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by rw [hcore, hn']
  intro k
  have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW)
  simpa only [W, add_sub_cancel, PowerSeries.coeff_mk] using hc

/-- Vertical surgery transports the Euclidean core series to the moments of
the triple. This identity also applies to embeddings into larger ambient spaces. -/
theorem Data.moments_of_core_series {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) (hβ : D.β = a + D.R a)
    (hcore : ((Q₀.map (Int.castRingHom ℝ)).reverse.comp (-Polynomial.X) : PowerSeries ℝ) *
        (PowerSeries.mk (fun k => inner ℝ a ((D.R ^ k) a)) - 1) =
      ((P₀.map (Int.castRingHom ℝ)).reverse.comp (-Polynomial.X) : PowerSeries ℝ)) :
    D.Moments T := by
  refine moments_of_multiplied_surgery D (Polynomial.X - 1) _ _ (monic_X_sub_C 1)
    ?_ h.2 a ha hβ hcore
  rw [h.1, pow_two, mul_assoc]

/-- The characteristic polynomials of `-R` and its reflected core determine
the vertical moments for positive endpoint surgery. -/
theorem Data.moments_of_surgery {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) (hβ : D.β = a + D.R a)
    (hQ : (-D.R.toLinearMap).charpoly = Q₀.map (Int.castRingHom ℝ))
    (hP : (reflectedCore D.R a).charpoly = P₀.map (Int.castRingHom ℝ)) :
    D.Moments T := by
  apply D.moments_of_core_series h a ha hβ
  rw [← hQ, ← hP]
  exact core_det_moment D.R a ha

/-- In the second vertical orientation, the polynomials of the core and its
reflection switch places. Both endpoints have two added factors. -/
theorem Data.moments_of_S2 {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .S2 T)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) (hβ : D.β = a + D.R a)
    (hP : (-D.R.toLinearMap).charpoly = P₀.map (Int.castRingHom ℝ))
    (hQ : (reflectedCore D.R a).charpoly = Q₀.map (Int.castRingHom ℝ)) :
    D.Moments T := by
  refine moments_of_multiplied_surgery D 1 (Q₀.map (Int.castRingHom ℝ))
    (P₀.map (Int.castRingHom ℝ)) monic_one ?_ ?_ a ha hβ ?_
  · rw [one_mul, h.1]
  · rw [one_mul, h.2]
  · rw [← hP, ← hQ]
    exact core_det_moment D.R a ha

end HGM.Lorentzian.VerticalRealization
