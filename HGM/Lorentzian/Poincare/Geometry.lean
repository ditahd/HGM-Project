import HGM.Lorentzian.Poincare.BarrierEngine
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hyperbolic Geometry of `ℍ⁸ ⊂ U ⊕ A_7`, Proper Discontinuity, and Collar Reduction

This module provides the geometric backbone for the unconditional proof of
`HGM.Lorentzian.PoincareBarrier.EpsteinPetronioPoincare`:

1. **Explicit Lorentz `(1, 8)` normal form (`lorentzEquivUA7`)**:
   Diagonalizes `Q_UA7 = U ⊕ A_7` explicitly via upper-triangular Cholesky coordinates
   into `ℝ × EuclideanSpace ℝ (Fin 8)` so that `HGM.Lorentz.pairing (F x) (F y) = -B_R x y`
   and `F (castR p)` lies in the open future timelike cone.
2. **Hyperboloid model `H8 p` and hyperbolic distance `dH`**:
   Proves nonnegativity, symmetry, definiteness, triangle inequality, continuity,
   isometry-invariance, compactness of closed balls, and explicit radial geodesics `geodH`.
3. **Gnomonic projection (`OrthVec`, `gnomMap`, `gnomInv`)**:
   Equips `q^⊥` (`B_R q q < 0`) with its positive-definite Euclidean inner product `B_R`,
   identifies `H8 p` homeomorphically with the open ball `B(0, √μ) ⊂ q^⊥`, preserves all
   hyperplanes through `q` linearly, and identifies hyperbolic balls `B_H(q, r)` with
   Euclidean balls `B(0, √μ * tanh r)`.
4. **Proper discontinuity (`finite_intOrth_bounded_height`)**:
   Proves `{γ : IntOrthGroup G_UA7 | -B_R (applyReal γ (castR p)) q ≤ R}` is finite.
5. **Collar thinness reduction (`index_eq_zero_of_interior_orbit_disjoint`)**:
   Reduces `Γ.index = 0` to interior orbit disjointness using
   `HGM.Core.CollarThinness.orbit_avoids_collar_index_eq_zero`.
-/

noncomputable section

open Matrix Set Filter Topology
open HGM.Core.HoroballCusp
open HGM.Lorentzian.PolyhedralBarrier
open HGM.Lorentzian.PoincareBarrier
open scoped BigOperators RealInnerProductSpace

namespace HGM.Lorentzian.PoincareGeometry

/-! ### 1. Basic properties of `applyReal` and `B_R` -/

lemma applyReal_add (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    applyReal g (x + y) = applyReal g x + applyReal g y := by
  ext i; simp only [applyReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma applyReal_sub (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    applyReal g (x - y) = applyReal g x - applyReal g y := by
  ext i; simp only [applyReal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma applyReal_neg (g : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) :
    applyReal g (-x) = -applyReal g x := by
  ext i; simp only [applyReal, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma applyReal_smul (g : IntOrthGroup G_UA7) (c : ℝ) (x : Fin 9 → ℝ) :
    applyReal g (c • x) = c • applyReal g x := by
  ext i; simp only [applyReal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma applyReal_zero (g : IntOrthGroup G_UA7) : applyReal g 0 = 0 := by
  ext i; simp [applyReal]

lemma applyReal_castQ (g : IntOrthGroup G_UA7) (w : Fin 9 → ℚ) :
    applyReal g (castQ w) = castQ (g.val w) := by
  have hw : w = ∑ j : Fin 9, w j • Pi.single j (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  simp only [applyReal, castQ]
  have hgw : g.val w i = ∑ j : Fin 9, g.val (Pi.single j (1 : ℚ)) i * w j := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hgw]; push_cast; rfl

lemma castQ_castVec (z : Fin 9 → ℤ) : castQ (castVec ℚ z) = castR z := by
  ext i; simp [castQ, castVec, castR]

lemma applyReal_castR (g : IntOrthGroup G_UA7) (z : Fin 9 → ℤ) :
    applyReal g (castR z) = castQ (g.val (castVec ℚ z)) := by
  rw [← castQ_castVec, applyReal_castQ]

lemma applyReal_one (x : Fin 9 → ℝ) : applyReal 1 x = x := by
  ext i
  simp only [applyReal]
  have h1 : ∀ j : Fin 9, ((1 : IntOrthGroup G_UA7).val (Pi.single j (1 : ℚ)) i : ℝ) =
      if i = j then 1 else 0 := fun j => by
    change (((Pi.single j (1 : ℚ) : Fin 9 → ℚ) i : ℚ) : ℝ) = _
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma applyReal_mul (g h : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) :
    applyReal (g * h) x = applyReal g (applyReal h x) := by
  ext i
  simp only [applyReal]
  have hgh : ∀ k : Fin 9,
      ((g * h).val (Pi.single k (1 : ℚ)) i : ℝ) =
        ∑ j : Fin 9, (g.val (Pi.single j (1 : ℚ)) i : ℝ) * (h.val (Pi.single k (1 : ℚ)) j : ℝ) := by
    intro k
    have hq : (g * h).val (Pi.single k (1 : ℚ)) = g.val (h.val (Pi.single k (1 : ℚ))) := rfl
    rw [hq]
    have h1 := congrFun (applyReal_castQ g (h.val (Pi.single k (1 : ℚ)))) i
    simpa only [applyReal, castQ] using h1.symm
  simp_rw [hgh, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma applyReal_inv_apply (g : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) :
    applyReal g⁻¹ (applyReal g x) = x := by
  rw [← applyReal_mul, inv_mul_cancel, applyReal_one]

lemma applyReal_apply_inv (g : IntOrthGroup G_UA7) (x : Fin 9 → ℝ) :
    applyReal g (applyReal g⁻¹ x) = x := by
  rw [← applyReal_mul, mul_inv_cancel, applyReal_one]

lemma applyReal_continuous (g : IntOrthGroup G_UA7) : Continuous (applyReal g) := by
  refine continuous_pi fun i => ?_
  unfold applyReal
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

lemma B_R_sub_left (x y z : Fin 9 → ℝ) : B_R (x - y) z = B_R x z - B_R y z := by
  rw [sub_eq_add_neg, B_R_add_left, B_R_symm (-y), B_R_neg_right, B_R_symm z y, sub_eq_add_neg]

lemma B_R_sub_right (x y z : Fin 9 → ℝ) : B_R x (y - z) = B_R x y - B_R x z := by
  rw [sub_eq_add_neg, B_R_add_right, B_R_neg_right, sub_eq_add_neg]

lemma B_R_neg_left (x y : Fin 9 → ℝ) : B_R (-x) y = -B_R x y := by
  rw [B_R_symm, B_R_neg_right, B_R_symm]

lemma B_R_zero_left (y : Fin 9 → ℝ) : B_R 0 y = 0 := by
  rw [B_R_symm, B_R_zero_right]

lemma B_R_continuous : Continuous (fun p : (Fin 9 → ℝ) × (Fin 9 → ℝ) => B_R p.1 p.2) := by
  unfold B_R dotProduct Matrix.mulVec
  refine continuous_finset_sum _ fun i _ => ?_
  refine (continuous_apply i |>.comp continuous_fst).mul ?_
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j |>.comp continuous_snd)

lemma B_R_castQ (u v : Fin 9 → ℚ) :
    B_R (castQ u) (castQ v) = -(matBilin ℚ G_UA7 u v : ℝ) := by
  simp only [B_R, castQ, matBilin_apply, G_UA7, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Matrix.neg_apply, Int.coe_castRingHom]
  push_cast
  simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, mul_assoc]

lemma B_R_applyReal (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    B_R (applyReal g x) (applyReal g y) = B_R x y := by
  have hbasis : ∀ a b : Fin 9,
      B_R (applyReal g (Pi.single a (1 : ℝ))) (applyReal g (Pi.single b (1 : ℝ))) =
        B_R (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    intro a b
    have ha : (Pi.single a (1 : ℝ) : Fin 9 → ℝ) = castQ (Pi.single a (1 : ℚ)) := by
      ext k; by_cases h : k = a <;> simp [castQ, Pi.single_apply, h]
    have hb : (Pi.single b (1 : ℝ) : Fin 9 → ℝ) = castQ (Pi.single b (1 : ℚ)) := by
      ext k; by_cases h : k = b <;> simp [castQ, Pi.single_apply, h]
    rw [ha, hb, applyReal_castQ, applyReal_castQ, B_R_castQ, B_R_castQ]
    rw [g.property.1 (Pi.single a (1 : ℚ)) (Pi.single b (1 : ℚ))]
  have hx : x = ∑ a : Fin 9, x a • Pi.single a (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ b : Fin 9, y b • Pi.single b (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hB_sum_l : ∀ (s : Finset (Fin 9)) (f : Fin 9 → Fin 9 → ℝ) (v : Fin 9 → ℝ),
      B_R (∑ a ∈ s, f a) v = ∑ a ∈ s, B_R (f a) v := fun s f v => by
    classical
    induction s using Finset.induction with
    | empty => simp [B_R]
    | insert a s ha ih => rw [Finset.sum_insert ha, B_R_add_left, ih, Finset.sum_insert ha]
  have hB_sum_r : ∀ (s : Finset (Fin 9)) (u : Fin 9 → ℝ) (f : Fin 9 → Fin 9 → ℝ),
      B_R u (∑ b ∈ s, f b) = ∑ b ∈ s, B_R u (f b) := fun s u f => by
    classical
    induction s using Finset.induction with
    | empty => simp [B_R]
    | insert b s hb ih => rw [Finset.sum_insert hb, B_R_add_right, ih, Finset.sum_insert hb]
  have hA_sum : ∀ (s : Finset (Fin 9)) (f : Fin 9 → Fin 9 → ℝ),
      applyReal g (∑ a ∈ s, f a) = ∑ a ∈ s, applyReal g (f a) := fun s f => by
    classical
    induction s using Finset.induction with
    | empty => ext i; simp [applyReal]
    | insert a s ha ih => rw [Finset.sum_insert ha, applyReal_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  rw [hA_sum, hA_sum, hB_sum_l, hB_sum_l]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hB_sum_r, hB_sum_r]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [applyReal_smul, applyReal_smul, B_R_smul_left, B_R_smul_right,
    B_R_smul_left, B_R_smul_right, hbasis a b]

lemma B_R_applyReal_left (g : IntOrthGroup G_UA7) (x y : Fin 9 → ℝ) :
    B_R (applyReal g x) y = B_R x (applyReal g⁻¹ y) := by
  rw [← B_R_applyReal g⁻¹ (applyReal g x) y, applyReal_inv_apply]

lemma bisectorNormal_eq (g : IntOrthGroup G_UA7) (p : Fin 9 → ℤ) :
    bisectorNormal g p = applyReal g (castR p) - castR p := by
  ext i
  have h := congrFun (applyReal_castR g p) i
  simp only [bisectorNormal, Pi.sub_apply, castR] at h ⊢
  rw [h]; rfl

/-! ### 2. Explicit Lorentz `(1, 8)` normal form for `U ⊕ A_7` -/

private lemma B_R_explicit (x y : Fin 9 → ℝ) :
    B_R x y =
      x 0 * y 1 + x 1 * y 0 +
      2 * x 2 * y 2 - x 2 * y 3 - x 3 * y 2 +
      2 * x 3 * y 3 - x 3 * y 4 - x 4 * y 3 +
      2 * x 4 * y 4 - x 4 * y 5 - x 5 * y 4 +
      2 * x 5 * y 5 - x 5 * y 6 - x 6 * y 5 +
      2 * x 6 * y 6 - x 6 * y 7 - x 7 * y 6 +
      2 * x 7 * y 7 - x 7 * y 8 - x 8 * y 7 +
      2 * x 8 * y 8 := by
  have hsum : ∀ (f : Fin 9 → ℝ), ∑ i : Fin 9, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
    intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  simp only [B_R, dotProduct, Matrix.mulVec, hsum, Matrix.map_apply, Q_UA7, Matrix.of_apply,
    Int.coe_castRingHom]
  norm_num
  ring

private def lorSpaceCoord (x : Fin 9 → ℝ) (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => (x 0 + x 1) / Real.sqrt 2
  | 1 => Real.sqrt 2 * (x 2 - (1 / 2 : ℝ) * x 3)
  | 2 => Real.sqrt (3 / 2) * (x 3 - (2 / 3 : ℝ) * x 4)
  | 3 => Real.sqrt (4 / 3) * (x 4 - (3 / 4 : ℝ) * x 5)
  | 4 => Real.sqrt (5 / 4) * (x 5 - (4 / 5 : ℝ) * x 6)
  | 5 => Real.sqrt (6 / 5) * (x 6 - (5 / 6 : ℝ) * x 7)
  | 6 => Real.sqrt (7 / 6) * (x 7 - (6 / 7 : ℝ) * x 8)
  | _ => Real.sqrt (8 / 7) * x 8

private def lorFwd (s : ℝ) (x : Fin 9 → ℝ) : ℝ × EuclideanSpace ℝ (Fin 8) :=
  (s * ((x 0 - x 1) / Real.sqrt 2), WithLp.toLp 2 (lorSpaceCoord x))

private def lorInv (s : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 8)) : Fin 9 → ℝ :=
  let t := s * z.1
  let w := WithLp.ofLp z.2
  let x8 := w 7 / Real.sqrt (8 / 7)
  let x7 := w 6 / Real.sqrt (7 / 6) + (6 / 7 : ℝ) * x8
  let x6 := w 5 / Real.sqrt (6 / 5) + (5 / 6 : ℝ) * x7
  let x5 := w 4 / Real.sqrt (5 / 4) + (4 / 5 : ℝ) * x6
  let x4 := w 3 / Real.sqrt (4 / 3) + (3 / 4 : ℝ) * x5
  let x3 := w 2 / Real.sqrt (3 / 2) + (2 / 3 : ℝ) * x4
  let x2 := w 1 / Real.sqrt 2 + (1 / 2 : ℝ) * x3
  let x0 := (w 0 + t) / Real.sqrt 2
  let x1 := (w 0 - t) / Real.sqrt 2
  fun i => match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
    | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8

/-- Explicit Lorentz `(1, 8)` linear equivalence for `U ⊕ A_7` oriented so `p` is future timelike. -/
def lorentzEquivUA7 (p : Fin 9 → ℤ) : (Fin 9 → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 8)) :=
  let s : ℝ := if 0 < (castR p 0 - castR p 1) then 1 else -1
  have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  { toFun := lorFwd s
    invFun := lorInv s
    map_add' := fun x y => by
      ext
      · simp [lorFwd]; ring
      · rename_i i
        fin_cases i <;> simp [lorFwd, lorSpaceCoord] <;> ring
    map_smul' := fun c x => by
      ext
      · simp [lorFwd]; ring
      · rename_i i
        fin_cases i <;> simp [lorFwd, lorSpaceCoord] <;> ring
    left_inv := fun x => by
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have h3 : Real.sqrt (3 / 2) ≠ 0 := by positivity
      have h4 : Real.sqrt (4 / 3) ≠ 0 := by positivity
      have h5 : Real.sqrt (5 / 4) ≠ 0 := by positivity
      have h6 : Real.sqrt (6 / 5) ≠ 0 := by positivity
      have h7 : Real.sqrt (7 / 6) ≠ 0 := by positivity
      have h8 : Real.sqrt (8 / 7) ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ext i
      fin_cases i
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change ((x 0 + x 1) / Real.sqrt 2 + s * (s * ((x 0 - x 1) / Real.sqrt 2))) / Real.sqrt 2 = x 0
        have hst : s * (s * ((x 0 - x 1) / Real.sqrt 2)) = (x 0 - x 1) / Real.sqrt 2 := by
          rw [← mul_assoc, hs2, one_mul]
        rw [hst]; field_simp [h2]; rw [hsq2]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change ((x 0 + x 1) / Real.sqrt 2 - s * (s * ((x 0 - x 1) / Real.sqrt 2))) / Real.sqrt 2 = x 1
        have hst : s * (s * ((x 0 - x 1) / Real.sqrt 2)) = (x 0 - x 1) / Real.sqrt 2 := by
          rw [← mul_assoc, hs2, one_mul]
        rw [hst]; field_simp [h2]; rw [hsq2]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt 2 * (x 2 - (1 / 2 : ℝ) * x 3)) / Real.sqrt 2 + _ = x 2
        field_simp [h2, h3, h4, h5, h6, h7, h8]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt (3 / 2) * (x 3 - (2 / 3 : ℝ) * x 4)) / Real.sqrt (3 / 2) + _ = x 3
        field_simp [h3, h4, h5, h6, h7, h8]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt (4 / 3) * (x 4 - (3 / 4 : ℝ) * x 5)) / Real.sqrt (4 / 3) + _ = x 4
        field_simp [h4, h5, h6, h7, h8]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt (5 / 4) * (x 5 - (4 / 5 : ℝ) * x 6)) / Real.sqrt (5 / 4) + _ = x 5
        field_simp [h5, h6, h7, h8]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt (6 / 5) * (x 6 - (5 / 6 : ℝ) * x 7)) / Real.sqrt (6 / 5) + _ = x 6
        field_simp [h6, h7, h8]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt (7 / 6) * (x 7 - (6 / 7 : ℝ) * x 8)) / Real.sqrt (7 / 6) + _ = x 7
        field_simp [h7, h8]; ring
      · simp only [lorInv, lorFwd, lorSpaceCoord, WithLp.ofLp_toLp]
        change (Real.sqrt (8 / 7) * x 8) / Real.sqrt (8 / 7) = x 8
        field_simp [h8]
    right_inv := fun z => by
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      have h3 : Real.sqrt (3 / 2) ≠ 0 := by positivity
      have h4 : Real.sqrt (4 / 3) ≠ 0 := by positivity
      have h5 : Real.sqrt (5 / 4) ≠ 0 := by positivity
      have h6 : Real.sqrt (6 / 5) ≠ 0 := by positivity
      have h7 : Real.sqrt (7 / 6) ≠ 0 := by positivity
      have h8 : Real.sqrt (8 / 7) ≠ 0 := by positivity
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ext
      · simp only [lorFwd, lorInv]
        field_simp [h2]; rw [hsq2]
        linear_combination (2 * z.1) * hs2
      · rename_i i
        fin_cases i
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change ((WithLp.ofLp z.2 0 + s * z.1) / Real.sqrt 2 +
            (WithLp.ofLp z.2 0 - s * z.1) / Real.sqrt 2) / Real.sqrt 2 = WithLp.ofLp z.2 0
          field_simp [h2]; rw [hsq2]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt 2 * ((WithLp.ofLp z.2 1 / Real.sqrt 2 + _) - _) = WithLp.ofLp z.2 1
          field_simp [h2, h3, h4, h5, h6, h7, h8]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt (3 / 2) * ((WithLp.ofLp z.2 2 / Real.sqrt (3 / 2) + _) - _) = WithLp.ofLp z.2 2
          field_simp [h3, h4, h5, h6, h7, h8]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt (4 / 3) * ((WithLp.ofLp z.2 3 / Real.sqrt (4 / 3) + _) - _) = WithLp.ofLp z.2 3
          field_simp [h4, h5, h6, h7, h8]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt (5 / 4) * ((WithLp.ofLp z.2 4 / Real.sqrt (5 / 4) + _) - _) = WithLp.ofLp z.2 4
          field_simp [h5, h6, h7, h8]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt (6 / 5) * ((WithLp.ofLp z.2 5 / Real.sqrt (6 / 5) + _) - _) = WithLp.ofLp z.2 5
          field_simp [h6, h7, h8]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt (7 / 6) * ((WithLp.ofLp z.2 6 / Real.sqrt (7 / 6) + _) - _) = WithLp.ofLp z.2 6
          field_simp [h7, h8]; ring
        · simp only [lorFwd, lorInv, lorSpaceCoord, WithLp.ofLp_toLp]
          change Real.sqrt (8 / 7) * (WithLp.ofLp z.2 7 / Real.sqrt (8 / 7)) = WithLp.ofLp z.2 7
          field_simp [h8] }

theorem lorentzEquivUA7_pairing (p : Fin 9 → ℤ) (x y : Fin 9 → ℝ) :
    HGM.Lorentz.pairing (lorentzEquivUA7 p x) (lorentzEquivUA7 p y) = -B_R x y := by
  let s : ℝ := if 0 < (castR p 0 - castR p 1) then 1 else -1
  have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsum8 : ∀ (f : Fin 8 → ℝ), ∑ i : Fin 8, f i =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
    intro f; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  have hinner : inner ℝ (lorentzEquivUA7 p x).2 (lorentzEquivUA7 p y).2 =
      ∑ i : Fin 8, lorSpaceCoord y i * lorSpaceCoord x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, lorentzEquivUA7, lorFwd]
  unfold HGM.Lorentz.pairing
  rw [hinner, hsum8, B_R_explicit]
  change (s * ((x 0 - x 1) / Real.sqrt 2)) * (s * ((y 0 - y 1) / Real.sqrt 2)) - _ = _
  simp only [lorSpaceCoord]
  have h2m : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3m : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  have h4m : Real.sqrt (4 / 3) * Real.sqrt (4 / 3) = 4 / 3 := Real.mul_self_sqrt (by norm_num)
  have h5m : Real.sqrt (5 / 4) * Real.sqrt (5 / 4) = 5 / 4 := Real.mul_self_sqrt (by norm_num)
  have h6m : Real.sqrt (6 / 5) * Real.sqrt (6 / 5) = 6 / 5 := Real.mul_self_sqrt (by norm_num)
  have h7m : Real.sqrt (7 / 6) * Real.sqrt (7 / 6) = 7 / 6 := Real.mul_self_sqrt (by norm_num)
  have h8m : Real.sqrt (8 / 7) * Real.sqrt (8 / 7) = 8 / 7 := Real.mul_self_sqrt (by norm_num)
  have ht0 : (s * ((x 0 - x 1) / Real.sqrt 2)) * (s * ((y 0 - y 1) / Real.sqrt 2)) =
      (x 0 - x 1) * (y 0 - y 1) / 2 := by
    have : (s * ((x 0 - x 1) / Real.sqrt 2)) * (s * ((y 0 - y 1) / Real.sqrt 2)) =
        (s * s) * ((x 0 - x 1) * (y 0 - y 1)) / (Real.sqrt 2 * Real.sqrt 2) := by ring
    rw [this, hs2, h2m, one_mul]
  have hs0 : (y 0 + y 1) / Real.sqrt 2 * ((x 0 + x 1) / Real.sqrt 2) =
      (y 0 + y 1) * (x 0 + x 1) / 2 := by
    rw [div_mul_div_comm, h2m]
  have hs1 : Real.sqrt 2 * (y 2 - 1 / 2 * y 3) * (Real.sqrt 2 * (x 2 - 1 / 2 * x 3)) =
      2 * (y 2 - 1 / 2 * y 3) * (x 2 - 1 / 2 * x 3) := by
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * (y 2 - 1 / 2 * y 3) * (x 2 - 1 / 2 * x 3) := by ring
      _ = _ := by rw [h2m]
  have hs2' : Real.sqrt (3 / 2) * (y 3 - 2 / 3 * y 4) * (Real.sqrt (3 / 2) * (x 3 - 2 / 3 * x 4)) =
      (3 / 2) * (y 3 - 2 / 3 * y 4) * (x 3 - 2 / 3 * x 4) := by
    calc _ = (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) * (y 3 - 2 / 3 * y 4) * (x 3 - 2 / 3 * x 4) := by ring
      _ = _ := by rw [h3m]
  have hs3 : Real.sqrt (4 / 3) * (y 4 - 3 / 4 * y 5) * (Real.sqrt (4 / 3) * (x 4 - 3 / 4 * x 5)) =
      (4 / 3) * (y 4 - 3 / 4 * y 5) * (x 4 - 3 / 4 * x 5) := by
    calc _ = (Real.sqrt (4 / 3) * Real.sqrt (4 / 3)) * (y 4 - 3 / 4 * y 5) * (x 4 - 3 / 4 * x 5) := by ring
      _ = _ := by rw [h4m]
  have hs4 : Real.sqrt (5 / 4) * (y 5 - 4 / 5 * y 6) * (Real.sqrt (5 / 4) * (x 5 - 4 / 5 * x 6)) =
      (5 / 4) * (y 5 - 4 / 5 * y 6) * (x 5 - 4 / 5 * x 6) := by
    calc _ = (Real.sqrt (5 / 4) * Real.sqrt (5 / 4)) * (y 5 - 4 / 5 * y 6) * (x 5 - 4 / 5 * x 6) := by ring
      _ = _ := by rw [h5m]
  have hs5 : Real.sqrt (6 / 5) * (y 6 - 5 / 6 * y 7) * (Real.sqrt (6 / 5) * (x 6 - 5 / 6 * x 7)) =
      (6 / 5) * (y 6 - 5 / 6 * y 7) * (x 6 - 5 / 6 * x 7) := by
    calc _ = (Real.sqrt (6 / 5) * Real.sqrt (6 / 5)) * (y 6 - 5 / 6 * y 7) * (x 6 - 5 / 6 * x 7) := by ring
      _ = _ := by rw [h6m]
  have hs6 : Real.sqrt (7 / 6) * (y 7 - 6 / 7 * y 8) * (Real.sqrt (7 / 6) * (x 7 - 6 / 7 * x 8)) =
      (7 / 6) * (y 7 - 6 / 7 * y 8) * (x 7 - 6 / 7 * x 8) := by
    calc _ = (Real.sqrt (7 / 6) * Real.sqrt (7 / 6)) * (y 7 - 6 / 7 * y 8) * (x 7 - 6 / 7 * x 8) := by ring
      _ = _ := by rw [h7m]
  have hs7 : Real.sqrt (8 / 7) * y 8 * (Real.sqrt (8 / 7) * x 8) = (8 / 7) * y 8 * x 8 := by
    calc _ = (Real.sqrt (8 / 7) * Real.sqrt (8 / 7)) * y 8 * x 8 := by ring
      _ = _ := by rw [h8m]
  rw [ht0, hs0, hs1, hs2', hs3, hs4, hs5, hs6, hs7]
  ring

theorem lorentzEquivUA7_quad (p : Fin 9 → ℤ) (x : Fin 9 → ℝ) :
    (lorentzEquivUA7 p x).1 ^ 2 - ‖(lorentzEquivUA7 p x).2‖ ^ 2 = -B_R x x := by
  have h := lorentzEquivUA7_pairing p x x
  rw [← HGM.Lorentz.quadratic, HGM.Lorentz.quadratic_eq] at h
  exact h

theorem lorentzEquivUA7_p_timelike {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) :
    0 < (lorentzEquivUA7 p (castR p)).1 ∧
    ‖(lorentzEquivUA7 p (castR p)).2‖ < (lorentzEquivUA7 p (castR p)).1 := by
  have hB : B_R (castR p) (castR p) < 0 := by rw [B_R_cast]; exact_mod_cast hpp
  have hq := lorentzEquivUA7_quad p (castR p)
  have h1ne : (lorentzEquivUA7 p (castR p)).1 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide), zero_sub] at hq
    nlinarith [sq_nonneg ‖(lorentzEquivUA7 p (castR p)).2‖]
  have hpos : 0 < (lorentzEquivUA7 p (castR p)).1 := by
    change 0 < (if 0 < (castR p 0 - castR p 1) then (1 : ℝ) else -1) *
      ((castR p 0 - castR p 1) / Real.sqrt 2)
    have hd_ne : castR p 0 - castR p 1 ≠ 0 := by
      intro h0
      apply h1ne
      change (if 0 < (castR p 0 - castR p 1) then (1 : ℝ) else -1) *
        ((castR p 0 - castR p 1) / Real.sqrt 2) = 0
      rw [h0, zero_div, mul_zero]
    have hsq2 : 0 < Real.sqrt 2 := by positivity
    split_ifs with hgt
    · rw [one_mul]; exact div_pos hgt hsq2
    · have hlt : castR p 0 - castR p 1 < 0 := lt_of_le_of_ne (not_lt.mp hgt) hd_ne
      have : (-1 : ℝ) * ((castR p 0 - castR p 1) / Real.sqrt 2) =
          (-(castR p 0 - castR p 1)) / Real.sqrt 2 := by ring
      rw [this]; exact div_pos (neg_pos.mpr hlt) hsq2
  refine ⟨hpos, ?_⟩
  nlinarith [norm_nonneg (lorentzEquivUA7 p (castR p)).2]

/-- Every future-timelike vector (`B_R x x < 0, B_R x p < 0`) maps into the open future cone. -/
theorem lorentzEquivUA7_future_timelike {p : Fin 9 → ℤ} (hpp : B_Z p p < 0)
    {x : Fin 9 → ℝ} (hxx : B_R x x < 0) (hxp : B_R x (castR p) < 0) :
    0 < (lorentzEquivUA7 p x).1 ∧ ‖(lorentzEquivUA7 p x).2‖ < (lorentzEquivUA7 p x).1 := by
  set u := lorentzEquivUA7 p x
  set w := lorentzEquivUA7 p (castR p)
  have hw := lorentzEquivUA7_p_timelike hpp
  have huq : u.1 ^ 2 - ‖u.2‖ ^ 2 = -B_R x x := lorentzEquivUA7_quad p x
  have hpair : u.1 * w.1 - inner ℝ u.2 w.2 = -B_R x (castR p) := lorentzEquivUA7_pairing p x (castR p)
  have hcs : |inner ℝ u.2 w.2| ≤ ‖u.2‖ * ‖w.2‖ := abs_real_inner_le_norm u.2 w.2
  have hu1_pos : 0 < u.1 := by
    by_contra hle; push_neg at hle
    have h1 : ‖u.2‖ < -u.1 := by nlinarith [norm_nonneg u.2]
    have h2 : -inner ℝ u.2 w.2 ≤ ‖u.2‖ * ‖w.2‖ := (neg_le_abs _).trans hcs
    have h3 : ‖u.2‖ * ‖w.2‖ ≤ (-u.1) * w.1 := by nlinarith [norm_nonneg u.2, norm_nonneg w.2]
    nlinarith
  exact ⟨hu1_pos, by nlinarith [norm_nonneg u.2]⟩

/-- Positive definiteness of `B_R` on the orthogonal complement `q^⊥` of any timelike vector `q`. -/
theorem B_R_pos_of_orth_timelike {q v : Fin 9 → ℝ}
    (hqq : B_R q q < 0) (hqv : B_R q v = 0) (hv : v ≠ 0) : 0 < B_R v v := by
  let F := lorentzEquivUA7 (fun _ => 0)
  set w := F q
  set u := F v
  have hwq : w.1 ^ 2 - ‖w.2‖ ^ 2 = -B_R q q := lorentzEquivUA7_quad _ q
  have huq : u.1 ^ 2 - ‖u.2‖ ^ 2 = -B_R v v := lorentzEquivUA7_quad _ v
  have hpair : w.1 * u.1 - inner ℝ w.2 u.2 = 0 := by
    have := lorentzEquivUA7_pairing (fun _ => 0) q v
    rw [hqv, neg_zero] at this; exact this
  have hw_lt : ‖w.2‖ ^ 2 < w.1 ^ 2 := by linarith
  have hcs : (w.1 * u.1) ^ 2 ≤ ‖w.2‖ ^ 2 * ‖u.2‖ ^ 2 := by
    have h1 : w.1 * u.1 = inner ℝ w.2 u.2 := sub_eq_zero.mp hpair
    rw [h1]
    have h2 : |inner ℝ w.2 u.2| ≤ ‖w.2‖ * ‖u.2‖ := abs_real_inner_le_norm w.2 u.2
    have h3 : (inner ℝ w.2 u.2) ^ 2 ≤ (‖w.2‖ * ‖u.2‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith [show (‖w.2‖ * ‖u.2‖) ^ 2 = ‖w.2‖ ^ 2 * ‖u.2‖ ^ 2 by ring]
  have hu_ne : u ≠ 0 := fun h0 => hv (F.injective (by rw [map_zero]; exact h0))
  have hu2_pos : 0 < ‖u.2‖ ^ 2 := by
    by_contra hle; push_neg at hle
    have hu20 : ‖u.2‖ = 0 := by nlinarith [norm_nonneg u.2]
    have hu2_eq : u.2 = 0 := norm_eq_zero.mp hu20
    have hw1_ne : w.1 ≠ 0 := by intro h0; rw [h0] at hw_lt; nlinarith [sq_nonneg ‖w.2‖]
    have hu1_eq : u.1 = 0 := by
      rw [hu2_eq, inner_zero_right, sub_zero] at hpair
      exact (mul_eq_zero.mp hpair).resolve_left hw1_ne
    exact hu_ne (Prod.ext hu1_eq hu2_eq)
  have hmul_lt : ‖w.2‖ ^ 2 * ‖u.2‖ ^ 2 < w.1 ^ 2 * ‖u.2‖ ^ 2 :=
    mul_lt_mul_of_pos_right hw_lt hu2_pos
  have hu1_lt : u.1 ^ 2 < ‖u.2‖ ^ 2 := by
    have hw1_pos : 0 < w.1 ^ 2 := lt_of_le_of_lt (sq_nonneg _) hw_lt
    nlinarith [show (w.1 * u.1) ^ 2 = w.1 ^ 2 * u.1 ^ 2 by ring]
  linarith

theorem B_R_nonneg_of_orth_timelike {q v : Fin 9 → ℝ}
    (hqq : B_R q q < 0) (hqv : B_R q v = 0) : 0 ≤ B_R v v := by
  by_cases hv : v = 0
  · rw [hv, B_R_zero_left]
  · exact le_of_lt (B_R_pos_of_orth_timelike hqq hqv hv)

theorem B_R_cauchy_schwarz_of_orth {q u v : Fin 9 → ℝ}
    (hqq : B_R q q < 0) (hqu : B_R q u = 0) (hqv : B_R q v = 0) :
    (B_R u v) ^ 2 ≤ B_R u u * B_R v v := by
  by_cases hu : u = 0
  · simp [hu, B_R_zero_left]
  · have huu : 0 < B_R u u := B_R_pos_of_orth_timelike hqq hqu hu
    let t : ℝ := -B_R u v / B_R u u
    have horth : B_R q (t • u + v) = 0 := by
      rw [B_R_add_right, B_R_smul_right, hqu, hqv, mul_zero, add_zero]
    have hnn := B_R_nonneg_of_orth_timelike hqq horth
    rw [B_R_add_left, B_R_add_right, B_R_add_right, B_R_smul_left, B_R_smul_right,
      B_R_smul_left, B_R_smul_right, B_R_symm v u] at hnn
    have hmul : 0 ≤ B_R u u * (t * (t * B_R u u) + t * B_R u v + (t * B_R u v + B_R v v)) :=
      mul_nonneg huu.le hnn
    have hid : B_R u u * (t * (t * B_R u u) + t * B_R u v + (t * B_R u v + B_R v v)) =
        B_R u u * B_R v v - (B_R u v) ^ 2 := by
      dsimp only [t]; field_simp [huu.ne']; ring
    linarith

/-! ### 3. Hyperboloid model `H8 p` and hyperbolic distance `dH` -/

/-- Squared radius scale `μ = -B_R(p, p) > 0`. -/
def mu (p : Fin 9 → ℤ) : ℝ := -B_R (castR p) (castR p)

lemma mu_pos {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) : 0 < mu p := by
  unfold mu; rw [B_R_cast]
  have hppR : (B_Z p p : ℝ) < 0 := by exact_mod_cast hpp
  linarith

/-- The future-sheet hyperboloid `ℍ⁸ = {x ∈ ℝ⁹ | B_R(x, x) = B_R(p, p) ∧ B_R(x, p) < 0}`. -/
def H8 (p : Fin 9 → ℤ) : Type :=
  {x : Fin 9 → ℝ // B_R x x = B_R (castR p) (castR p) ∧ B_R x (castR p) < 0}

instance (p : Fin 9 → ℤ) : TopologicalSpace (H8 p) := instTopologicalSpaceSubtype

instance (p : Fin 9 → ℤ) : T2Space (H8 p) := by unfold H8; infer_instance

/-- Basepoint `p` inside `H8 p`. -/
def baseH8 (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) : H8 p :=
  ⟨castR p, rfl, by rw [B_R_cast]; exact_mod_cast hpp⟩

lemma H8_B_self_neg {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (x : H8 p) : B_R x.val x.val < 0 := by
  rw [x.2.1, B_R_cast]; exact_mod_cast hpp

lemma H8_neg_B_ge_mu {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (x y : H8 p) :
    mu p ≤ -B_R x.val y.val ∧ (-B_R x.val y.val = mu p ↔ x = y) := by
  have hμ : 0 < mu p := mu_pos hpp
  have hxy_neg : B_R x.val y.val < 0 :=
    reverse_cauchy_schwarz (by rw [B_R_cast]; exact_mod_cast hpp) (H8_B_self_neg hpp x) x.2.2
      (le_of_lt (H8_B_self_neg hpp y)) y.2.2
  let a : ℝ := -B_R x.val y.val / mu p
  let u : Fin 9 → ℝ := x.val - a • y.val
  have horth : B_R y.val u = 0 := by
    simp only [u, B_R_sub_right, B_R_smul_right, B_R_symm y.val x.val]
    have hyy : B_R y.val y.val = -mu p := by unfold mu; linarith [y.2.1]
    rw [hyy]; dsimp only [a]; field_simp [hμ.ne']; ring
  have huu : B_R u u = (a ^ 2 - 1) * mu p := by
    simp only [u, B_R_sub_left, B_R_sub_right, B_R_smul_left, B_R_smul_right, B_R_symm y.val x.val]
    have hxx : B_R x.val x.val = -mu p := by unfold mu; linarith [x.2.1]
    have hyy : B_R y.val y.val = -mu p := by unfold mu; linarith [y.2.1]
    rw [hxx, hyy]; dsimp only [a]; field_simp [hμ.ne']; ring
  have hnn : 0 ≤ B_R u u := B_R_nonneg_of_orth_timelike (H8_B_self_neg hpp y) horth
  rw [huu] at hnn
  have ha_pos : 0 < a := div_pos (neg_pos.mpr hxy_neg) hμ
  have ha2_nn : 0 ≤ a ^ 2 - 1 := nonneg_of_mul_nonneg_left hnn hμ
  have ha_ge1 : 1 ≤ a := by nlinarith
  have hge : mu p ≤ -B_R x.val y.val := by
    have := (le_div_iff₀ hμ).mp ha_ge1; linarith
  refine ⟨hge, ⟨fun heq => ?_, fun hxy => by subst hxy; unfold mu; linarith [x.2.1]⟩⟩
  have ha1 : a = 1 := by dsimp only [a]; rw [heq, div_self hμ.ne']
  have huu0 : B_R u u = 0 := by rw [huu, ha1]; ring
  have hu0 : u = 0 := by
    by_contra hne
    have := B_R_pos_of_orth_timelike (H8_B_self_neg hpp y) horth hne
    linarith
  apply Subtype.ext
  dsimp only [u] at hu0
  rw [ha1] at hu0
  simpa using sub_eq_zero.mp hu0

/-- Hyperbolic distance `dH p x y = arcosh (-B_R(x, y) / μ)` on `H8 p`. -/
def dH (p : Fin 9 → ℤ) (x y : H8 p) : ℝ :=
  Real.arcosh (-B_R x.val y.val / mu p)

lemma dH_nonneg {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (x y : H8 p) : 0 ≤ dH p x y := by
  apply Real.arcosh_nonneg
  exact (one_le_div (mu_pos hpp)).mpr (H8_neg_B_ge_mu hpp x y).1

lemma dH_self {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (x : H8 p) : dH p x x = 0 := by
  unfold dH mu
  rw [x.2.1, div_self (by have := mu_pos hpp; unfold mu at this; linarith)]
  exact Real.arcosh_zero

lemma dH_symm (p : Fin 9 → ℤ) (x y : H8 p) : dH p x y = dH p y x := by
  unfold dH; rw [B_R_symm]

lemma dH_eq_zero {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (x y : H8 p) : dH p x y = 0 ↔ x = y := by
  have h1 : 1 ≤ -B_R x.val y.val / mu p := (one_le_div (mu_pos hpp)).mpr (H8_neg_B_ge_mu hpp x y).1
  rw [dH, Real.arcosh_eq_zero_iff h1, div_eq_one_iff_eq (mu_pos hpp).ne', (H8_neg_B_ge_mu hpp x y).2]

lemma dH_pos_of_ne {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) {x y : H8 p} (h : x ≠ y) : 0 < dH p x y :=
  lt_of_le_of_ne (dH_nonneg hpp x y) (fun h0 => h ((dH_eq_zero hpp x y).mp h0.symm))

lemma dH_triangle {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (x y z : H8 p) :
    dH p x z ≤ dH p x y + dH p y z := by
  have hμ : 0 < mu p := mu_pos hpp
  set a := -B_R x.val y.val / mu p
  set b := -B_R y.val z.val / mu p
  set c := -B_R x.val z.val / mu p
  have ha : 1 ≤ a := (one_le_div hμ).mpr (H8_neg_B_ge_mu hpp x y).1
  have hb : 1 ≤ b := (one_le_div hμ).mpr (H8_neg_B_ge_mu hpp y z).1
  have hc : 1 ≤ c := (one_le_div hμ).mpr (H8_neg_B_ge_mu hpp x z).1
  let u : Fin 9 → ℝ := x.val - a • y.val
  let v : Fin 9 → ℝ := z.val - b • y.val
  have hyy : B_R y.val y.val = -mu p := by unfold mu; linarith [y.2.1]
  have hxx : B_R x.val x.val = -mu p := by unfold mu; linarith [x.2.1]
  have hzz : B_R z.val z.val = -mu p := by unfold mu; linarith [z.2.1]
  have hqu : B_R y.val u = 0 := by
    simp only [u, B_R_sub_right, B_R_smul_right, B_R_symm y.val x.val, hyy]
    dsimp only [a]; field_simp [hμ.ne']; ring
  have hqv : B_R y.val v = 0 := by
    simp only [v, B_R_sub_right, B_R_smul_right, hyy]
    dsimp only [b]; field_simp [hμ.ne']; ring
  have huu : B_R u u = (a ^ 2 - 1) * mu p := by
    simp only [u, B_R_sub_left, B_R_sub_right, B_R_smul_left, B_R_smul_right,
      B_R_symm y.val x.val, hxx, hyy]
    dsimp only [a]; field_simp [hμ.ne']; ring
  have hvv : B_R v v = (b ^ 2 - 1) * mu p := by
    simp only [v, B_R_sub_left, B_R_sub_right, B_R_smul_left, B_R_smul_right,
      B_R_symm z.val y.val, hzz, hyy]
    dsimp only [b]; field_simp [hμ.ne']; ring
  have hBxz : B_R x.val z.val = -(a * b * mu p) + B_R u v := by
    have hx_eq : x.val = a • y.val + u := by simp [u]
    have hz_eq : z.val = b • y.val + v := by simp [v]
    conv_lhs => rw [hx_eq, hz_eq]
    rw [B_R_add_left, B_R_add_right, B_R_add_right, B_R_smul_left, B_R_smul_right,
      B_R_smul_left, B_R_smul_right, hqv, B_R_symm u y.val, hqu, hyy]
    ring
  have hcs := B_R_cauchy_schwarz_of_orth (H8_B_self_neg hpp y) hqu hqv
  rw [huu, hvv] at hcs
  have hneg_uv : -B_R u v ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) * mu p := by
    have hrhs_nn : 0 ≤ Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) * mu p := by positivity
    have hsq : (-B_R u v) ^ 2 ≤ (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) * mu p) ^ 2 := by
      have ha' : 0 ≤ a ^ 2 - 1 := by nlinarith
      have hb' : 0 ≤ b ^ 2 - 1 := by nlinarith
      calc (-B_R u v) ^ 2 = (B_R u v) ^ 2 := by ring
        _ ≤ ((a ^ 2 - 1) * mu p) * ((b ^ 2 - 1) * mu p) := hcs
        _ = (Real.sqrt (a ^ 2 - 1) ^ 2) * (Real.sqrt (b ^ 2 - 1) ^ 2) * mu p ^ 2 := by
              rw [Real.sq_sqrt ha', Real.sq_sqrt hb']; ring
        _ = (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) * mu p) ^ 2 := by ring
    nlinarith [abs_le_of_sq_le_sq hsq hrhs_nn]
  have hc_le : c ≤ Real.cosh (Real.arcosh a + Real.arcosh b) := by
    rw [Real.cosh_add, Real.cosh_arcosh ha, Real.cosh_arcosh hb,
      Real.sinh_arcosh ha, Real.sinh_arcosh hb]
    dsimp only [c]
    rw [hBxz, div_le_iff₀ hμ]
    linarith
  have hsum_nn : 0 ≤ Real.arcosh a + Real.arcosh b :=
    add_nonneg (Real.arcosh_nonneg ha) (Real.arcosh_nonneg hb)
  have hcosh_ge1 : 1 ≤ Real.cosh (Real.arcosh a + Real.arcosh b) := Real.one_le_cosh _
  calc dH p x z = Real.arcosh c := rfl
    _ ≤ Real.arcosh (Real.cosh (Real.arcosh a + Real.arcosh b)) :=
        (Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hc_le
    _ = dH p x y + dH p y z := Real.arcosh_cosh hsum_nn

lemma dH_continuous {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) :
    Continuous (fun q : H8 p × H8 p => dH p q.1 q.2) := by
  have hraw : Continuous (fun q : H8 p × H8 p => -B_R q.1.val q.2.val / mu p) :=
    (B_R_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).neg.div_const (mu p)
  exact Real.continuousOn_arcosh.comp_continuous hraw fun q =>
    (one_le_div (mu_pos hpp)).mpr (H8_neg_B_ge_mu hpp q.1 q.2).1

/-- Action of a future-sheet-preserving `g : IntOrthGroup G_UA7` on `H8 p`. -/
def actH8 {p : Fin 9 → ℤ} (g : IntOrthGroup G_UA7)
    (hg : B_R (applyReal g (castR p)) (castR p) < 0) (hpp : B_Z p p < 0) (x : H8 p) : H8 p :=
  ⟨applyReal g x.val, by rw [B_R_applyReal, x.2.1], by
    have hgp : B_R (applyReal g (castR p)) (applyReal g (castR p)) < 0 := by
      rw [B_R_applyReal, B_R_cast]; exact_mod_cast hpp
    have hgx : B_R (applyReal g x.val) (applyReal g x.val) < 0 := by
      rw [B_R_applyReal]; exact H8_B_self_neg hpp x
    have hgx_gp : B_R (applyReal g x.val) (applyReal g (castR p)) < 0 := by
      rw [B_R_applyReal]; exact x.2.2
    exact reverse_cauchy_schwarz hgp hgx hgx_gp (le_of_lt (by rw [B_R_cast]; exact_mod_cast hpp))
      (by rw [B_R_symm]; exact hg)⟩

lemma dH_actH8 {p : Fin 9 → ℤ} (g : IntOrthGroup G_UA7)
    (hg : B_R (applyReal g (castR p)) (castR p) < 0) (hpp : B_Z p p < 0) (x y : H8 p) :
    dH p (actH8 g hg hpp x) (actH8 g hg hpp y) = dH p x y := by
  unfold dH actH8; dsimp only; rw [B_R_applyReal]

/-- Compactness of closed hyperbolic balls `{x : H8 p | -B_R(p, x) ≤ C}`. -/
lemma isCompact_H8_le {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (C : ℝ) :
    IsCompact {x : H8 p | -B_R (castR p) x.val ≤ C} := by
  let F := lorentzEquivUA7 p
  let S : Set (Fin 9 → ℝ) :=
    {x | B_R x x = B_R (castR p) (castR p) ∧ B_R x (castR p) ≤ 0 ∧ -B_R (castR p) x ≤ C}
  have hS_closed : IsClosed S :=
    (isClosed_eq (B_R_continuous.comp (continuous_id.prodMk continuous_id)) continuous_const).inter
      ((isClosed_le (B_R_continuous.comp (continuous_id.prodMk continuous_const)) continuous_const).inter
       (isClosed_le (B_R_continuous.comp (continuous_const.prodMk continuous_id)).neg continuous_const))
  have hS_sub_lt : ∀ x ∈ S, B_R x (castR p) < 0 := by
    intro x hx
    apply lt_of_le_of_ne hx.2.1
    intro h0
    have hnn := B_R_nonneg_of_orth_timelike (by rw [B_R_cast]; exact_mod_cast hpp) (by rw [B_R_symm]; exact h0)
    have hneg : B_R x x < 0 := by rw [hx.1, B_R_cast]; exact_mod_cast hpp
    linarith
  -- Show `F '' S` is bounded in `ℝ × EuclideanSpace ℝ (Fin 8)`
  have hFS_bdd : Bornology.IsBounded (F '' S) := by
    set w := F (castR p)
    have hw := lorentzEquivUA7_p_timelike hpp
    have hw_gap : 0 < w.1 - ‖w.2‖ := sub_pos.mpr hw.2
    let R : ℝ := max 0 C / (w.1 - ‖w.2‖) + 1
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin 8))]
    refine ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_lt := hS_sub_lt x hx
    have hxx : B_R x x < 0 := by rw [hx.1, B_R_cast]; exact_mod_cast hpp
    have hu := lorentzEquivUA7_future_timelike hpp hxx hx_lt
    have hpair : (F x).1 * w.1 - inner ℝ (F x).2 w.2 = -B_R x (castR p) :=
      lorentzEquivUA7_pairing p x (castR p)
    have hcs : inner ℝ (F x).2 w.2 ≤ ‖(F x).2‖ * ‖w.2‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hleC : -B_R x (castR p) ≤ C := by rw [B_R_symm]; exact hx.2.2
    have hu1_bound : (F x).1 * (w.1 - ‖w.2‖) ≤ max 0 C := by
      have h1 : ‖(F x).2‖ * ‖w.2‖ ≤ (F x).1 * ‖w.2‖ :=
        mul_le_mul_of_nonneg_right (le_of_lt hu.2) (norm_nonneg _)
      have h2 : (F x).1 * (w.1 - ‖w.2‖) ≤ -B_R x (castR p) := by linarith
      exact h2.trans (hleC.trans (le_max_right 0 C))
    have hu1_le : (F x).1 ≤ max 0 C / (w.1 - ‖w.2‖) := (le_div_iff₀ hw_gap).mpr hu1_bound
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_of_nonneg hu.1.le]; linarith
    · linarith [hu.2]
  have hS_bdd : Bornology.IsBounded S := by
    have hlip := F.symm.toLinearMap.toContinuousLinearMap.lipschitz
    have hbdd := hlip.isBounded_image hFS_bdd
    have heq : (F.symm.toLinearMap.toContinuousLinearMap : _ → _) '' (F '' S) = S := by
      ext x; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, hfy⟩, hxy⟩ => by
               change F.symm _ = x at hxy
               rw [← hxy, ← hfy, F.symm_apply_apply]; exact hy,
             fun hx => ⟨F x, ⟨x, hx, rfl⟩, F.symm_apply_apply x⟩⟩
    rwa [heq] at hbdd
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  -- Transport compactness to `H8 p` via `isInducing_subtypeVal`!
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : H8 p → Fin 9 → ℝ) '' {x : H8 p | -B_R (castR p) x.val ≤ C} = S := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy1, hy2⟩, hyC, rfl⟩; exact ⟨hy1, hy2.le, hyC⟩
    · intro hx; exact ⟨⟨x, hx.1, hS_sub_lt x hx⟩, hx.2.2, rfl⟩
  exact himg.symm ▸ hS_compact

lemma isCompact_H8_closedBall {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (R : ℝ) :
    IsCompact {x : H8 p | dH p (baseH8 p hpp) x ≤ R} := by
  have hμ := mu_pos hpp
  have hclosed : IsClosed {x : H8 p | dH p (baseH8 p hpp) x ≤ R} :=
    isClosed_le ((dH_continuous hpp).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hsub : {x : H8 p | dH p (baseH8 p hpp) x ≤ R} ⊆
      {x : H8 p | -B_R (castR p) x.val ≤ mu p * Real.cosh (max 0 R)} := by
    intro x hx
    change -B_R (castR p) x.val ≤ mu p * Real.cosh (max 0 R)
    have h1 : 1 ≤ -B_R (castR p) x.val / mu p :=
      (one_le_div hμ).mpr (H8_neg_B_ge_mu hpp (baseH8 p hpp) x).1
    have hle : dH p (baseH8 p hpp) x ≤ max 0 R := hx.trans (le_max_right 0 R)
    have hcosh : Real.cosh (dH p (baseH8 p hpp) x) ≤ Real.cosh (max 0 R) := by
      have hnn := dH_nonneg hpp (baseH8 p hpp) x
      exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg (le_max_left 0 R)]; exact hle)
    change Real.cosh (Real.arcosh (-B_R (castR p) x.val / mu p)) ≤ Real.cosh (max 0 R) at hcosh
    rw [Real.cosh_arcosh h1] at hcosh
    exact (div_le_iff₀ hμ).mp hcosh |>.trans (by linarith [mul_comm (mu p) (Real.cosh (max 0 R))])
  exact (isCompact_H8_le hpp (mu p * Real.cosh (max 0 R))).of_isClosed_subset hclosed hsub

/-! ### 4. Euclidean orthogonal space `OrthVec` and Gnomonic projection at any `q : H8 p` -/

/-- The 8-dimensional orthogonal complement `q^⊥ = {v ∈ ℝ⁹ | B_R(q, v) = 0}` with Euclidean inner product `B_R`. -/
structure OrthVec (q : Fin 9 → ℝ) (hqq : B_R q q < 0) where
  val : Fin 9 → ℝ
  orth : B_R q val = 0

namespace OrthVec

variable {q : Fin 9 → ℝ} {hqq : B_R q q < 0}

@[ext] lemma ext {u v : OrthVec q hqq} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only [mk.injEq]; exact h

instance : Zero (OrthVec q hqq) := ⟨⟨0, B_R_zero_right _⟩⟩
instance : Add (OrthVec q hqq) := ⟨fun u v => ⟨u.val + v.val, by rw [B_R_add_right, u.orth, v.orth, add_zero]⟩⟩
instance : Neg (OrthVec q hqq) := ⟨fun u => ⟨-u.val, by rw [B_R_neg_right, u.orth, neg_zero]⟩⟩
instance : Sub (OrthVec q hqq) := ⟨fun u v => ⟨u.val - v.val, by rw [B_R_sub_right, u.orth, v.orth, sub_zero]⟩⟩
instance : SMul ℝ (OrthVec q hqq) := ⟨fun c u => ⟨c • u.val, by rw [B_R_smul_right, u.orth, mul_zero]⟩⟩

@[simp] lemma zero_val : (0 : OrthVec q hqq).val = 0 := rfl
@[simp] lemma add_val (u v : OrthVec q hqq) : (u + v).val = u.val + v.val := rfl
@[simp] lemma neg_val (u : OrthVec q hqq) : (-u).val = -u.val := rfl
@[simp] lemma sub_val (u v : OrthVec q hqq) : (u - v).val = u.val - v.val := rfl
@[simp] lemma smul_val (c : ℝ) (u : OrthVec q hqq) : (c • u).val = c • u.val := rfl

instance : AddCommGroup (OrthVec q hqq) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance : Module ℝ (OrthVec q hqq) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Inner product core `⟪u, v⟫ = B_R(u, v)` on `q^⊥`. -/
def core (q : Fin 9 → ℝ) (hqq : B_R q q < 0) : InnerProductSpace.Core ℝ (OrthVec q hqq) where
  inner u v := B_R u.val v.val
  conj_inner_symm u v := by simp [B_R_symm]
  re_inner_nonneg u := B_R_nonneg_of_orth_timelike hqq u.orth
  add_left u v w := B_R_add_left _ _ _
  smul_left u v r := by simp [B_R_smul_left]
  definite u hu := by
    by_contra hne
    have := B_R_pos_of_orth_timelike hqq u.orth (fun h0 => hne (OrthVec.ext h0))
    linarith

instance instNormedAddCommGroup : NormedAddCommGroup (OrthVec q hqq) :=
  (core q hqq).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (OrthVec q hqq) :=
  InnerProductSpace.ofCore (core q hqq).toCore

@[simp] lemma inner_eq (u v : OrthVec q hqq) : inner ℝ u v = B_R u.val v.val := rfl

lemma norm_sq_eq (u : OrthVec q hqq) : ‖u‖ ^ 2 = B_R u.val u.val := by
  rw [← real_inner_self_eq_norm_sq]; rfl

/-- Linear inclusion `OrthVec q hqq →ₗ[ℝ] (Fin 9 → ℝ)`. -/
def toVecLM : OrthVec q hqq →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun u := u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Orthogonal projection `v ↦ v - (B_R(q, v) / B_R(q, q)) • q` onto `q^⊥`. -/
def projLM (q : Fin 9 → ℝ) (hqq : B_R q q < 0) : (Fin 9 → ℝ) →ₗ[ℝ] OrthVec q hqq where
  toFun v := ⟨v - (B_R q v / B_R q q) • q, by
    rw [B_R_sub_right, B_R_smul_right, div_mul_cancel₀ _ hqq.ne, sub_self]⟩
  map_add' u v := by
    apply ext
    change (u + v) - (B_R q (u + v) / B_R q q) • q =
      (u - (B_R q u / B_R q q) • q) + (v - (B_R q v / B_R q q) • q)
    rw [B_R_add_right, add_div, add_smul]; abel
  map_smul' c v := by
    apply ext
    change c • v - (B_R q (c • v) / B_R q q) • q = c • (v - (B_R q v / B_R q q) • q)
    rw [B_R_smul_right, mul_div_assoc, smul_sub, smul_smul]

lemma projLM_toVecLM (u : OrthVec q hqq) : projLM q hqq u.val = u := by
  apply ext; simp [projLM, u.orth]

instance instFiniteDimensional : FiniteDimensional ℝ (OrthVec q hqq) :=
  FiniteDimensional.of_injective (toVecLM (q := q) (hqq := hqq)) (fun _ _ h => ext h)

lemma finrank_eq_eight : Module.finrank ℝ (OrthVec q hqq) = 8 := by
  -- `Fin 9 → ℝ ≃ₗ[ℝ] ℝ × OrthVec q hqq` via `v ↦ (B_R q v / B_R q q, projLM v)`!
  let e : (Fin 9 → ℝ) ≃ₗ[ℝ] (ℝ × OrthVec q hqq) :=
    { toFun := fun v => (B_R q v / B_R q q, projLM q hqq v)
      invFun := fun z => z.1 • q + z.2.val
      map_add' := fun u v => by
        apply Prod.ext
        · simp [B_R_add_right, add_div]
        · exact (projLM q hqq).map_add u v
      map_smul' := fun c v => by
        apply Prod.ext
        · simp [B_R_smul_right, mul_div_assoc]
        · exact (projLM q hqq).map_smul c v
      left_inv := fun v => by simp [projLM]
      right_inv := fun ⟨c, u⟩ => by
        apply Prod.ext
        · simp only [B_R_add_right, B_R_smul_right, u.orth, add_zero, mul_div_cancel_right₀ _ hqq.ne]
        · apply OrthVec.ext
          simp only [projLM, LinearMap.coe_mk, AddHom.coe_mk, B_R_add_right, B_R_smul_right,
            u.orth, add_zero, mul_div_cancel_right₀ _ hqq.ne, add_sub_cancel_left] }
  have h1 := LinearEquiv.finrank_eq e
  rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at h1
  omega

lemma continuous_val : Continuous (fun u : OrthVec q hqq => u.val) :=
  (toVecLM (q := q) (hqq := hqq)).continuous_of_finiteDimensional

lemma continuous_projLM : Continuous (projLM q hqq) :=
  (projLM q hqq).continuous_of_finiteDimensional

end OrthVec

/-- Gnomonic map `B(0, √μ) ⊂ q^⊥ → H8 p`:
`gnomMap p hpp q v hv = (√μ / √(μ - ‖v‖²)) • (q + v)`. -/
def gnomMap (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (q : H8 p)
    (v : OrthVec q.val (H8_B_self_neg hpp q)) (hv : ‖v‖ < Real.sqrt (mu p)) : H8 p :=
  have hμ : 0 < mu p := mu_pos hpp
  have hdiff_pos : 0 < mu p - ‖v‖ ^ 2 := by
    have h1 : ‖v‖ ^ 2 < Real.sqrt (mu p) ^ 2 :=
      pow_lt_pow_left₀ hv (norm_nonneg v) (by decide)
    rw [Real.sq_sqrt hμ.le] at h1; linarith
  let lam : ℝ := Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr hdiff_pos)
  ⟨lam • (q.val + v.val), by
    have hqq : B_R q.val q.val = -mu p := by unfold mu; linarith [q.2.1]
    have hvv : B_R v.val v.val = ‖v‖ ^ 2 := (OrthVec.norm_sq_eq v).symm
    have hsum_norm : B_R (q.val + v.val) (q.val + v.val) = -(mu p - ‖v‖ ^ 2) := by
      rw [B_R_add_left, B_R_add_right, B_R_add_right, hqq, v.orth, B_R_symm v.val q.val, v.orth, hvv]
      ring
    have hself : B_R (lam • (q.val + v.val)) (lam • (q.val + v.val)) = B_R (castR p) (castR p) := by
      rw [B_R_smul_left, B_R_smul_right, hsum_norm]
      have hlam2 : lam * lam = mu p / (mu p - ‖v‖ ^ 2) := by
        dsimp only [lam]
        rw [div_mul_div_comm, Real.mul_self_sqrt hμ.le, Real.mul_self_sqrt hdiff_pos.le]
      have : lam * (lam * -(mu p - ‖v‖ ^ 2)) = -(lam * lam * (mu p - ‖v‖ ^ 2)) := by ring
      rw [this, hlam2, div_mul_cancel₀ _ hdiff_pos.ne']; unfold mu; ring
    refine ⟨hself, ?_⟩
    have hpair_q : B_R (lam • (q.val + v.val)) q.val < 0 := by
      rw [B_R_smul_left, B_R_add_left, hqq, B_R_symm v.val q.val, v.orth, add_zero]
      nlinarith
    exact reverse_cauchy_schwarz (H8_B_self_neg hpp q) (by rw [hself, B_R_cast]; exact_mod_cast hpp)
      hpair_q (le_of_lt (by rw [B_R_cast]; exact_mod_cast hpp)) (by rw [B_R_symm]; exact q.2.2)⟩

/-- Inverse gnomonic map `H8 p → q^⊥`:
`gnomInv p hpp q x = (B_R(q, q) / B_R(q, x)) • x - q`. -/
def gnomInv (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (q : H8 p) (x : H8 p) :
    OrthVec q.val (H8_B_self_neg hpp q) :=
  ⟨(B_R q.val q.val / B_R q.val x.val) • x.val - q.val, by
    have hqx : B_R q.val x.val ≠ 0 := by
      have := (H8_neg_B_ge_mu hpp q x).1; have := mu_pos hpp; linarith
    rw [B_R_sub_right, B_R_smul_right, div_mul_cancel₀ _ hqx, sub_self]⟩

lemma gnomInv_norm_lt {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q x : H8 p) :
    ‖gnomInv p hpp q x‖ < Real.sqrt (mu p) := by
  have hμ : 0 < mu p := mu_pos hpp
  have hqq : B_R q.val q.val = -mu p := by unfold mu; linarith [q.2.1]
  have hxx : B_R x.val x.val = -mu p := by unfold mu; linarith [x.2.1]
  have hqx_le : mu p ≤ -B_R q.val x.val := (H8_neg_B_ge_mu hpp q x).1
  have hqx_ne : B_R q.val x.val ≠ 0 := by linarith
  have hsq : ‖gnomInv p hpp q x‖ ^ 2 = mu p - mu p ^ 3 / (B_R q.val x.val) ^ 2 := by
    rw [OrthVec.norm_sq_eq]
    simp only [gnomInv, B_R_sub_left, B_R_sub_right, B_R_smul_left, B_R_smul_right,
      B_R_symm x.val q.val, hqq, hxx]
    field_simp [hqx_ne]; ring
  have hpos : 0 < mu p ^ 3 / (B_R q.val x.val) ^ 2 := by positivity
  have hlt : ‖gnomInv p hpp q x‖ ^ 2 < Real.sqrt (mu p) ^ 2 := by
    rw [Real.sq_sqrt hμ.le, hsq]; linarith
  nlinarith [norm_nonneg (gnomInv p hpp q x), Real.sqrt_nonneg (mu p)]

lemma gnomInv_gnomMap {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q : H8 p)
    (v : OrthVec q.val (H8_B_self_neg hpp q)) (hv : ‖v‖ < Real.sqrt (mu p)) :
    gnomInv p hpp q (gnomMap p hpp q v hv) = v := by
  have hμ : 0 < mu p := mu_pos hpp
  have hdiff_pos : 0 < mu p - ‖v‖ ^ 2 := by
    have h1 : ‖v‖ ^ 2 < Real.sqrt (mu p) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) (by decide)
    rw [Real.sq_sqrt hμ.le] at h1; linarith
  set lam : ℝ := Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)
  have hlam_ne : lam ≠ 0 := (div_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr hdiff_pos)).ne'
  have hqq_ne : B_R q.val q.val ≠ 0 := (H8_B_self_neg hpp q).ne
  apply OrthVec.ext
  change (B_R q.val q.val / B_R q.val (lam • (q.val + v.val))) • (lam • (q.val + v.val)) - q.val = v.val
  rw [B_R_smul_right, B_R_add_right, v.orth, add_zero, smul_smul]
  have hc : B_R q.val q.val / (lam * B_R q.val q.val) * lam = 1 := by field_simp [hlam_ne, hqq_ne]
  rw [hc, one_smul, add_sub_cancel_left]

lemma gnomMap_gnomInv {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q x : H8 p) :
    gnomMap p hpp q (gnomInv p hpp q x) (gnomInv_norm_lt hpp q x) = x := by
  have hμ : 0 < mu p := mu_pos hpp
  have hqq : B_R q.val q.val = -mu p := by unfold mu; linarith [q.2.1]
  have hxx : B_R x.val x.val = -mu p := by unfold mu; linarith [x.2.1]
  have hqx_le : mu p ≤ -B_R q.val x.val := (H8_neg_B_ge_mu hpp q x).1
  have hqx_neg : B_R q.val x.val < 0 := by linarith
  have hsq : ‖gnomInv p hpp q x‖ ^ 2 = mu p - mu p ^ 3 / (B_R q.val x.val) ^ 2 := by
    rw [OrthVec.norm_sq_eq]
    simp only [gnomInv, B_R_sub_left, B_R_sub_right, B_R_smul_left, B_R_smul_right,
      B_R_symm x.val q.val, hqq, hxx]
    field_simp [hqx_neg.ne]; ring
  have hdiff : mu p - ‖gnomInv p hpp q x‖ ^ 2 = (mu p / (-B_R q.val x.val)) ^ 2 * mu p := by
    rw [hsq]; field_simp [hqx_neg.ne]; ring
  have hsqrt : Real.sqrt (mu p - ‖gnomInv p hpp q x‖ ^ 2) = (mu p / (-B_R q.val x.val)) * Real.sqrt (mu p) := by
    rw [hdiff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hμ.le (by linarith))]
  apply Subtype.ext
  change (Real.sqrt (mu p) / Real.sqrt (mu p - ‖gnomInv p hpp q x‖ ^ 2)) •
    (q.val + ((B_R q.val q.val / B_R q.val x.val) • x.val - q.val)) = x.val
  rw [add_sub_cancel, smul_smul, hsqrt, hqq]
  have hsqrt_ne : Real.sqrt (mu p) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hc : Real.sqrt (mu p) / (mu p / -B_R q.val x.val * Real.sqrt (mu p)) * (-mu p / B_R q.val x.val) = 1 := by
    field_simp [hsqrt_ne, hμ.ne', hqx_neg.ne]
  rw [hc, one_smul]

lemma gnomMap_zero {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q : H8 p) :
    gnomMap p hpp q 0 (by simp [Real.sqrt_pos.mpr (mu_pos hpp)]) = q := by
  have hμ := mu_pos hpp
  apply Subtype.ext
  change (Real.sqrt (mu p) / Real.sqrt (mu p - ‖(0 : OrthVec q.val (H8_B_self_neg hpp q))‖ ^ 2)) •
    (q.val + 0) = q.val
  simp [div_self (Real.sqrt_pos.mpr hμ).ne']

lemma gnomInv_self {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q : H8 p) :
    gnomInv p hpp q q = 0 := by
  apply OrthVec.ext
  simp [gnomInv, div_self (H8_B_self_neg hpp q).ne]

/-- Exact hyperplane linearity of `gnomMap`: when `B_R(q, r) = 0`, `B_R(gnomMap q v, r)` is a
positive scalar multiple of `B_R(v, r)`. -/
lemma B_R_gnomMap_eq {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q : H8 p)
    (v : OrthVec q.val (H8_B_self_neg hpp q)) (hv : ‖v‖ < Real.sqrt (mu p))
    {r : Fin 9 → ℝ} (hqr : B_R q.val r = 0) :
    B_R (gnomMap p hpp q v hv).val r =
      (Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)) * B_R v.val r := by
  change B_R ((Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)) • (q.val + v.val)) r = _
  rw [B_R_smul_left, B_R_add_left, hqr, zero_add]

/-- Exact radial distance formula under `gnomMap`: `cosh (dH q (gnomMap q v)) = √μ / √(μ - ‖v‖²)`. -/
lemma cosh_dH_gnomMap {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q : H8 p)
    (v : OrthVec q.val (H8_B_self_neg hpp q)) (hv : ‖v‖ < Real.sqrt (mu p)) :
    Real.cosh (dH p q (gnomMap p hpp q v hv)) = Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2) := by
  have hμ := mu_pos hpp
  have h1 : 1 ≤ -B_R q.val (gnomMap p hpp q v hv).val / mu p :=
    (one_le_div hμ).mpr (H8_neg_B_ge_mu hpp q _).1
  unfold dH
  rw [Real.cosh_arcosh h1]
  have hqq : B_R q.val q.val = -mu p := by unfold mu; linarith [q.2.1]
  change -B_R q.val ((Real.sqrt (mu p) / Real.sqrt (mu p - ‖v‖ ^ 2)) • (q.val + v.val)) / mu p = _
  rw [B_R_smul_right, B_R_add_right, v.orth, add_zero, hqq]
  have hdiff_pos : 0 < mu p - ‖v‖ ^ 2 := by
    have h1' : ‖v‖ ^ 2 < Real.sqrt (mu p) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) (by decide)
    rw [Real.sq_sqrt hμ.le] at h1'; linarith
  have hsq : Real.sqrt (mu p) * Real.sqrt (mu p) = mu p := Real.mul_self_sqrt hμ.le
  field_simp [hμ.ne', (Real.sqrt_pos.mpr hdiff_pos).ne']

lemma norm_gnomInv_eq_tanh {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q x : H8 p) :
    ‖gnomInv p hpp q x‖ = Real.sqrt (mu p) * Real.tanh (dH p q x) := by
  have hμ := mu_pos hpp
  set v := gnomInv p hpp q x
  have hv := gnomInv_norm_lt hpp q x
  have hch := cosh_dH_gnomMap hpp q v hv
  rw [gnomMap_gnomInv] at hch
  have hdiff_pos : 0 < mu p - ‖v‖ ^ 2 := by
    have h1' : ‖v‖ ^ 2 < Real.sqrt (mu p) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg v) (by decide)
    rw [Real.sq_sqrt hμ.le] at h1'; linarith
  have hnn : 0 ≤ Real.sqrt (mu p) * Real.tanh (dH p q x) := by
    have hd := dH_nonneg hpp q x
    have ht : 0 ≤ Real.tanh (dH p q x) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hd) (Real.cosh_pos _).le
    exact mul_nonneg (Real.sqrt_nonneg _) ht
  have hsq : ‖v‖ ^ 2 = (Real.sqrt (mu p) * Real.tanh (dH p q x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ.le, Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcs : Real.sinh (dH p q x) ^ 2 = Real.cosh (dH p q x) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (dH p q x)]
    rw [hcs, hch, div_pow, Real.sq_sqrt hμ.le, Real.sq_sqrt hdiff_pos.le]
    field_simp [hμ.ne', hdiff_pos.ne']
    ring
  nlinarith [norm_nonneg v]

/-- Hyperbolic balls correspond 1-to-1 with Euclidean balls under `gnomInv`! -/
lemma dH_lt_iff_norm_gnomInv_lt {p : Fin 9 → ℤ} (hpp : B_Z p p < 0) (q x : H8 p) (r : ℝ) :
    dH p q x < r ↔ ‖gnomInv p hpp q x‖ < Real.sqrt (mu p) * Real.tanh r := by
  rw [norm_gnomInv_eq_tanh]
  have hsq : 0 < Real.sqrt (mu p) := Real.sqrt_pos.mpr (mu_pos hpp)
  rw [mul_lt_mul_iff_right₀ hsq]
  -- `Real.tanh` is strictly increasing on `ℝ` (`tanh x = 1 - 2 / (exp (2x) + 1)`)
  have htanh_mono : StrictMono Real.tanh := by
    intro a b hab
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
      Real.cosh_eq, Real.cosh_eq]
    have ha : 0 < Real.exp a + Real.exp (-a) := by positivity
    have hb : 0 < Real.exp b + Real.exp (-b) := by positivity
    have hlt : Real.exp (2 * a) < Real.exp (2 * b) := Real.exp_lt_exp.mpr (by linarith)
    have hcross : (Real.exp a - Real.exp (-a)) * (Real.exp b + Real.exp (-b)) <
        (Real.exp b - Real.exp (-b)) * (Real.exp a + Real.exp (-a)) := by
      have h1 : Real.exp (-a) * Real.exp b = Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp a * Real.exp (-b) = Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (a - b) < Real.exp (b - a) := Real.exp_lt_exp.mpr (by linarith)
      nlinarith
    have hdiv : (Real.exp a - Real.exp (-a)) / 2 / ((Real.exp a + Real.exp (-a)) / 2) =
        (Real.exp a - Real.exp (-a)) / (Real.exp a + Real.exp (-a)) := by field_simp
    have hdiv' : (Real.exp b - Real.exp (-b)) / 2 / ((Real.exp b + Real.exp (-b)) / 2) =
        (Real.exp b - Real.exp (-b)) / (Real.exp b + Real.exp (-b)) := by field_simp
    rw [hdiv, hdiv', div_lt_div_iff₀ ha hb]
    exact hcross
  exact htanh_mono.lt_iff_lt.symm

/-- Homeomorphism between `Metric.ball (0 : OrthVec q.val _) √μ` and `H8 p`. -/
def gnomHomeo (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (q : H8 p) :
    Metric.ball (0 : OrthVec q.val (H8_B_self_neg hpp q)) (Real.sqrt (mu p)) ≃ₜ H8 p where
  toFun v := gnomMap p hpp q v.1 (mem_ball_zero_iff.mp v.2)
  invFun x := ⟨gnomInv p hpp q x, mem_ball_zero_iff.mpr (gnomInv_norm_lt hpp q x)⟩
  left_inv v := Subtype.ext (gnomInv_gnomMap hpp q v.1 _)
  right_inv x := gnomMap_gnomInv hpp q x
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hμ := mu_pos hpp
    have hv_cont : Continuous (fun v : Metric.ball (0 : OrthVec q.val (H8_B_self_neg hpp q)) (Real.sqrt (mu p)) => v.1) :=
      continuous_subtype_val
    have hval_cont : Continuous (fun v : Metric.ball (0 : OrthVec q.val (H8_B_self_neg hpp q)) (Real.sqrt (mu p)) => v.1.val) :=
      OrthVec.continuous_val.comp hv_cont
    have hdenom : Continuous (fun v : Metric.ball (0 : OrthVec q.val (H8_B_self_neg hpp q)) (Real.sqrt (mu p)) =>
        Real.sqrt (mu p - ‖v.1‖ ^ 2)) := by
      exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp hv_cont).pow 2))
    have hdenom_ne : ∀ v : Metric.ball (0 : OrthVec q.val (H8_B_self_neg hpp q)) (Real.sqrt (mu p)),
        Real.sqrt (mu p - ‖v.1‖ ^ 2) ≠ 0 := fun v => by
      have hv : ‖v.1‖ < Real.sqrt (mu p) := mem_ball_zero_iff.mp v.2
      have h1 : ‖v.1‖ ^ 2 < Real.sqrt (mu p) ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg _) (by decide)
      rw [Real.sq_sqrt hμ.le] at h1
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    exact (continuous_const.div hdenom hdenom_ne).smul (continuous_const.add hval_cont)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hraw : Continuous (fun x : H8 p => (B_R q.val q.val / B_R q.val x.val) • x.val - q.val) := by
      have hqx_ne : ∀ x : H8 p, B_R q.val x.val ≠ 0 := fun x => by
        have := (H8_neg_B_ge_mu hpp q x).1; have := mu_pos hpp; linarith
      have hqx_cont : Continuous (fun x : H8 p => B_R q.val x.val) :=
        B_R_continuous.comp (continuous_const.prodMk continuous_subtype_val)
      exact ((continuous_const.div hqx_cont hqx_ne).smul continuous_subtype_val).sub continuous_const
    have hcomp : Continuous (fun x : H8 p => OrthVec.projLM q.val (H8_B_self_neg hpp q)
        ((B_R q.val q.val / B_R q.val x.val) • x.val - q.val)) :=
      OrthVec.continuous_projLM.comp hraw
    have heq : (fun x : H8 p => gnomInv p hpp q x) =
        fun x : H8 p => OrthVec.projLM q.val (H8_B_self_neg hpp q)
          ((B_R q.val q.val / B_R q.val x.val) • x.val - q.val) := by
      funext x; exact (OrthVec.projLM_toVecLM (gnomInv p hpp q x)).symm
    change Continuous (fun x : H8 p => gnomInv p hpp q x)
    rw [heq]; exact hcomp

/-- Explicit constant-speed hyperbolic geodesic `geodH p hpp x y t` from `x` (`t = 0`) to `y` (`t = 1`). -/
def geodH (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (x y : H8 p) (t : ℝ) : H8 p :=
  letI := Classical.dec (x = y)
  let L := dH p x y
  let raw : Fin 9 → ℝ :=
    if x = y then x.val
    else (Real.cosh (t * L) - Real.sinh (t * L) * (Real.cosh L / Real.sinh L)) • x.val +
         (Real.sinh (t * L) / Real.sinh L) • y.val
  have hraw : B_R raw raw = B_R (castR p) (castR p) ∧ B_R raw (castR p) < 0 := by
    by_cases hxy : x = y
    · simp only [raw, if_pos hxy]; exact x.2
    · simp only [raw, if_neg hxy]
      have hμ : 0 < mu p := mu_pos hpp
      have hL_pos : 0 < L := dH_pos_of_ne hpp hxy
      have hsh_pos : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL_pos
      have hch_eq : Real.cosh L = -B_R x.val y.val / mu p :=
        Real.cosh_arcosh ((one_le_div hμ).mpr (H8_neg_B_ge_mu hpp x y).1)
      have hBxy : B_R x.val y.val = -(Real.cosh L * mu p) := by
        have := (eq_div_iff hμ.ne').mp hch_eq; linarith
      have hxx : B_R x.val x.val = -mu p := by unfold mu; linarith [x.2.1]
      have hyy : B_R y.val y.val = -mu p := by unfold mu; linarith [y.2.1]
      set α := Real.cosh (t * L) - Real.sinh (t * L) * (Real.cosh L / Real.sinh L)
      set β := Real.sinh (t * L) / Real.sinh L
      have hnorm : B_R (α • x.val + β • y.val) (α • x.val + β • y.val) = -mu p := by
        rw [B_R_add_left, B_R_add_right, B_R_add_right, B_R_smul_left, B_R_smul_right,
          B_R_smul_left, B_R_smul_right, B_R_smul_left, B_R_smul_right, B_R_smul_left,
          B_R_smul_right, B_R_symm y.val x.val, hxx, hyy, hBxy]
        have hcs1 : Real.cosh L ^ 2 - Real.sinh L ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq L
        have hcs2 : Real.cosh (t * L) ^ 2 - Real.sinh (t * L) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (t * L)
        dsimp only [α, β]
        field_simp [hsh_pos.ne']
        linear_combination (Real.sinh (t * L) ^ 2) * hcs1 - (Real.sinh L ^ 2) * hcs2
      have hpair_x : B_R (α • x.val + β • y.val) x.val = -(Real.cosh (t * L) * mu p) := by
        rw [B_R_add_left, B_R_smul_left, B_R_smul_left, hxx, B_R_symm y.val x.val, hBxy]
        dsimp only [α, β]; field_simp [hsh_pos.ne']; ring
      refine ⟨by unfold mu at hnorm; linarith, ?_⟩
      have hcx_pos : 0 < Real.cosh (t * L) := Real.cosh_pos _
      exact reverse_cauchy_schwarz (H8_B_self_neg hpp x)
        (by linarith) (by linarith [mul_pos hcx_pos hμ])
        (le_of_lt (by rw [B_R_cast]; exact_mod_cast hpp)) (by rw [B_R_symm]; exact x.2.2)
  ⟨raw, hraw⟩

lemma geodH_zero (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (x y : H8 p) :
    geodH p hpp x y 0 = x := by
  apply Subtype.ext; unfold geodH; dsimp only; split_ifs with hxy <;> simp

lemma geodH_one (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (x y : H8 p) :
    geodH p hpp x y 1 = y := by
  apply Subtype.ext; unfold geodH; dsimp only; split_ifs with hxy
  · exact congrArg Subtype.val hxy
  · have hsh : Real.sinh (dH p x y) ≠ 0 := (Real.sinh_pos_iff.mpr (dH_pos_of_ne hpp hxy)).ne'
    simp [one_mul, div_self hsh, mul_div_cancel₀ _ hsh]

lemma geodH_self (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (x : H8 p) (t : ℝ) :
    geodH p hpp x x t = x := by
  apply Subtype.ext; unfold geodH; simp

lemma dH_geodH (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (x y : H8 p) (s t : ℝ) :
    dH p (geodH p hpp x y s) (geodH p hpp x y t) = |t - s| * dH p x y := by
  by_cases hxy : x = y
  · subst hxy; simp [geodH_self, dH_self hpp]
  · set L := dH p x y with hL_def
    have hμ : 0 < mu p := mu_pos hpp
    have hL_pos : 0 < L := dH_pos_of_ne hpp hxy
    have hsh_pos : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL_pos
    have hch_eq : Real.cosh L = -B_R x.val y.val / mu p :=
      Real.cosh_arcosh ((one_le_div hμ).mpr (H8_neg_B_ge_mu hpp x y).1)
    have hBxy : B_R x.val y.val = -(Real.cosh L * mu p) := by
      have := (eq_div_iff hμ.ne').mp hch_eq; linarith
    have hxx : B_R x.val x.val = -mu p := by unfold mu; linarith [x.2.1]
    have hyy : B_R y.val y.val = -mu p := by unfold mu; linarith [y.2.1]
    have hpair : -B_R (geodH p hpp x y s).val (geodH p hpp x y t).val / mu p =
        Real.cosh (|t - s| * L) := by
      simp only [geodH, if_neg hxy, ← hL_def]
      rw [B_R_add_left, B_R_add_right, B_R_add_right, B_R_smul_left, B_R_smul_right,
        B_R_smul_left, B_R_smul_right, B_R_smul_left, B_R_smul_right, B_R_smul_left,
        B_R_smul_right, B_R_symm y.val x.val, hxx, hyy, hBxy]
      have hcs1 : Real.cosh L ^ 2 - Real.sinh L ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq L
      have hsub : Real.cosh (t * L - s * L) =
          Real.cosh (t * L) * Real.cosh (s * L) - Real.sinh (t * L) * Real.sinh (s * L) :=
        Real.cosh_sub (t * L) (s * L)
      have habs : Real.cosh (|t - s| * L) = Real.cosh (t * L - s * L) := by
        rcases le_or_gt 0 (t - s) with h | h
        · rw [abs_of_nonneg h]; congr 1; ring
        · rw [abs_of_neg h, show -(t - s) * L = -(t * L - s * L) by ring, Real.cosh_neg]
      rw [habs, hsub]
      field_simp [hμ.ne', hsh_pos.ne']
      rw [show L * t = t * L by ring]
      linear_combination -(Real.sinh (s * L) * Real.sinh (t * L)) * hcs1
    unfold dH
    rw [hpair, Real.arcosh_cosh (mul_nonneg (abs_nonneg _) hL_pos.le)]

/-- `geodH` is jointly continuous in `(y, t)` for fixed `x`. -/
lemma geodH_continuous_right (p : Fin 9 → ℤ) (hpp : B_Z p p < 0) (x : H8 p) :
    Continuous (fun q : H8 p × ℝ => geodH p hpp x q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨y₀, t₀⟩
  by_cases hxy : x = y₀
  · subst hxy
    -- Show `gnomHomeo.symm (geodH x y t) → gnomHomeo.symm x = 0` via norm `√μ * tanh (|t| * dH x y) → 0`!
    let e := gnomHomeo p hpp x
    have hnorm_t : Tendsto (fun q : H8 p × ℝ => ‖(e.symm (geodH p hpp x q.1 q.2)).1‖)
        (𝓝 (x, t₀)) (𝓝 0) := by
      have heq : (fun q : H8 p × ℝ => ‖(e.symm (geodH p hpp x q.1 q.2)).1‖) =
          fun q => Real.sqrt (mu p) * Real.tanh (|q.2| * dH p x q.1) := by
        funext ⟨y, t⟩
        change ‖gnomInv p hpp x (geodH p hpp x y t)‖ = _
        rw [norm_gnomInv_eq_tanh]
        have hd := dH_geodH p hpp x y 0 t
        rw [geodH_zero, sub_zero] at hd
        rw [hd]
      rw [heq]
      have htanh_cont : Continuous Real.tanh :=
        (Real.continuous_sinh.div Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')).congr
          (fun y => (Real.tanh_eq_sinh_div_cosh y).symm)
      have hcont : Continuous (fun q : H8 p × ℝ => Real.sqrt (mu p) * Real.tanh (|q.2| * dH p x q.1)) :=
        continuous_const.mul (htanh_cont.comp
          ((continuous_abs.comp continuous_snd).mul
            ((dH_continuous hpp).comp (continuous_const.prodMk continuous_fst))))
      have h0 : Real.sqrt (mu p) * Real.tanh (|t₀| * dH p x x) = 0 := by
        simp [dH_self hpp]
      rw [← h0]
      exact hcont.continuousAt
    have hsymm_t : Tendsto (fun q : H8 p × ℝ => e.symm (geodH p hpp x q.1 q.2))
        (𝓝 (x, t₀)) (𝓝 (e.symm x)) := by
      rw [tendsto_subtype_rng]
      have h0 : (e.symm x).1 = 0 := gnomInv_self hpp x
      rw [h0, tendsto_zero_iff_norm_tendsto_zero]
      exact hnorm_t
    have hres := e.continuous.continuousAt.tendsto.comp hsymm_t
    have hleft : e ∘ (fun q : H8 p × ℝ => e.symm (geodH p hpp x q.1 q.2)) =
        fun q => geodH p hpp x q.1 q.2 := by funext q; exact e.apply_symm_apply _
    rw [hleft, e.apply_symm_apply] at hres
    simpa [ContinuousAt, geodH_self] using hres
  · -- Near `y₀ ≠ x`, `y ≠ x` on an open neighborhood and the algebraic formula is smooth!
    let f : H8 p × ℝ → Fin 9 → ℝ := fun q =>
      let L := dH p x q.1
      (Real.cosh (q.2 * L) - Real.sinh (q.2 * L) * (Real.cosh L / Real.sinh L)) • x.val +
      (Real.sinh (q.2 * L) / Real.sinh L) • q.1.val
    have hf_cont : ContinuousAt f (y₀, t₀) := by
      have hL : ContinuousAt (fun q : H8 p × ℝ => dH p x q.1) (y₀, t₀) :=
        ((dH_continuous hpp).comp (continuous_const.prodMk continuous_fst)).continuousAt
      have hsh_ne : Real.sinh (dH p x y₀) ≠ 0 := (Real.sinh_pos_iff.mpr (dH_pos_of_ne hpp hxy)).ne'
      have htL : ContinuousAt (fun q : H8 p × ℝ => q.2 * dH p x q.1) (y₀, t₀) :=
        continuous_snd.continuousAt.mul hL
      have h1 : ContinuousAt (fun q : H8 p × ℝ =>
          Real.cosh (q.2 * dH p x q.1) - Real.sinh (q.2 * dH p x q.1) *
            (Real.cosh (dH p x q.1) / Real.sinh (dH p x q.1))) (y₀, t₀) :=
        (Real.continuous_cosh.continuousAt.comp htL).sub
          ((Real.continuous_sinh.continuousAt.comp htL).mul
            ((Real.continuous_cosh.continuousAt.comp hL).div
              (Real.continuous_sinh.continuousAt.comp hL) hsh_ne))
      have h2 : ContinuousAt (fun q : H8 p × ℝ =>
          Real.sinh (q.2 * dH p x q.1) / Real.sinh (dH p x q.1)) (y₀, t₀) :=
        (Real.continuous_sinh.continuousAt.comp htL).div
          (Real.continuous_sinh.continuousAt.comp hL) hsh_ne
      exact (h1.smul continuousAt_const).add (h2.smul (continuous_subtype_val.comp continuous_fst).continuousAt)
    have hev : (fun q : H8 p × ℝ => (geodH p hpp x q.1 q.2).val) =ᶠ[𝓝 (y₀, t₀)] f := by
      have hopen : IsOpen ({q : H8 p × ℝ | q.1 ≠ x}) :=
        isOpen_ne.preimage continuous_fst
      filter_upwards [hopen.mem_nhds (Ne.symm hxy)] with q hq
      simp only [geodH, if_neg (Ne.symm hq), f]
    rw [ContinuousAt, tendsto_subtype_rng]
    exact hf_cont.congr hev.symm

/-! ### 5. Proper Discontinuity of `O(U ⊕ A_7)(ℤ)` on `H8 p` -/

/-- **Proper Discontinuity**: for every `q : H8 p` and `R : ℝ`, only finitely many integral
isometries `γ ∈ IntOrthGroup G_UA7` satisfy `-B_R(γ(p), q) ≤ R`. -/
theorem finite_intOrth_bounded_height {p : Fin 9 → ℤ} (hpp : B_Z p p < 0)
    (q : H8 p) (R : ℝ) :
    Set.Finite {γ : IntOrthGroup G_UA7 |
      B_R (applyReal γ (castR p)) (castR p) < 0 ∧ -B_R (applyReal γ (castR p)) q.val ≤ R} := by
  let F := lorentzEquivUA7 p
  have hμ : 0 < mu p := mu_pos hpp
  set w := F q.val
  have hw := lorentzEquivUA7_future_timelike hpp (H8_B_self_neg hpp q) q.2.2
  have hw_gap : 0 < w.1 - ‖w.2‖ := sub_pos.mpr hw.2
  let C0 : ℝ := max 1 (max 0 R / (w.1 - ‖w.2‖))
  have hC0_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Step 1: Bound `‖F (γ(e_j))‖` uniformly for every `γ` in the set and every basis vector `e_j`!
  let eps : ℝ := mu p / (2 * C0)
  have heps_pos : 0 < eps := div_pos hμ (by positivity)
  let M : ℝ := (Finset.univ : Finset (Fin 9)).sup' ⟨0, Finset.mem_univ _⟩ fun j =>
    (|B_R (Pi.single j (1 : ℝ)) (castR p)| +
      Real.sqrt (max (B_R (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) 0) * C0) / eps +
    Real.sqrt (max (B_R (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ))) 0) + 1
  -- Operator norm bound `L_inv` for `F.symm`
  obtain ⟨L_inv, hL_inv⟩ := F.symm.toLinearMap.toContinuousLinearMap.bound
  let Bnd : ℤ := Int.ceil (L_inv * max M 0) + 1
  -- Step 2: Every matrix entry `(γ(e_j))_i` is an integer in `[-Bnd, Bnd]`!
  have hint : ∀ (γ : IntOrthGroup G_UA7) (j : Fin 9),
      ∃ z : Fin 9 → ℤ, ∀ i : Fin 9, (z i : ℚ) = γ.val (Pi.single j (1 : ℚ)) i := by
    intro γ j
    have hmem : Pi.single j (1 : ℚ) ∈ stdIntLattice 9 := fun k => by
      by_cases h : k = j
      · exact ⟨1, by simp [Pi.single_apply, h]⟩
      · exact ⟨0, by simp [h]⟩
    have hgw := (γ.property.2 (Pi.single j (1 : ℚ))).mpr hmem
    choose z hz using hgw
    exact ⟨z, hz⟩
  choose matOf hmatOf using hint
  have hinj : Function.Injective matOf := by
    intro γ₁ γ₂ h
    apply Subtype.ext; apply LinearEquiv.ext; intro v
    have hv : v = ∑ j : Fin 9, v j • Pi.single j (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]; congr 1
    ext i; rw [← hmatOf γ₁ j i, ← hmatOf γ₂ j i, h]
  let Box : Set (Fin 9 → Fin 9 → ℤ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-Bnd) Bnd
  have hBox_fin : Box.Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-Bnd) Bnd
  refine hBox_fin.preimage hinj.injOn |>.subset ?_
  intro γ ⟨hγ_fut, hγ_R⟩ j _ i _
  -- Bound `up = F (γ p)`
  set up := F (applyReal γ (castR p))
  have hup_q : up.1 ^ 2 - ‖up.2‖ ^ 2 = mu p := by
    have := lorentzEquivUA7_quad p (applyReal γ (castR p))
    rw [B_R_applyReal] at this; unfold mu; linarith
  have hup_fut := lorentzEquivUA7_future_timelike hpp
    (by rw [B_R_applyReal, B_R_cast]; exact_mod_cast hpp) hγ_fut
  have hup_le : up.1 ≤ C0 := by
    have hpair : up.1 * w.1 - inner ℝ up.2 w.2 = -B_R (applyReal γ (castR p)) q.val :=
      lorentzEquivUA7_pairing p (applyReal γ (castR p)) q.val
    have hcs : inner ℝ up.2 w.2 ≤ ‖up.2‖ * ‖w.2‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h1 : ‖up.2‖ * ‖w.2‖ ≤ up.1 * ‖w.2‖ :=
      mul_le_mul_of_nonneg_right hup_fut.2.le (norm_nonneg _)
    have h2 : up.1 * (w.1 - ‖w.2‖) ≤ max 0 R := by linarith [le_max_right 0 R]
    exact ((le_div_iff₀ hw_gap).mpr h2).trans (le_max_right _ _)
  have hup_gap : eps ≤ up.1 - ‖up.2‖ := by
    have hsum_pos : 0 < up.1 + ‖up.2‖ := by linarith [norm_nonneg up.2]
    have hsum_le : up.1 + ‖up.2‖ ≤ 2 * C0 := by linarith [hup_fut.2]
    have hprod : (up.1 - ‖up.2‖) * (up.1 + ‖up.2‖) = mu p := by nlinarith
    have h1 : mu p / (2 * C0) ≤ mu p / (up.1 + ‖up.2‖) :=
      div_le_div_of_nonneg_left hμ.le hsum_pos hsum_le
    have h2 : mu p / (up.1 + ‖up.2‖) = up.1 - ‖up.2‖ := by
      rw [div_eq_iff hsum_pos.ne']; linarith
    linarith
  -- Bound `u = F (γ e_j)`
  let ej : Fin 9 → ℝ := Pi.single j (1 : ℝ)
  set u := F (applyReal γ ej)
  have hu_q : ‖u.2‖ ^ 2 - u.1 ^ 2 = B_R ej ej := by
    have := lorentzEquivUA7_quad p (applyReal γ ej)
    rw [B_R_applyReal] at this; linarith
  have hu_p : u.1 * up.1 - inner ℝ u.2 up.2 = -B_R ej (castR p) := by
    have := lorentzEquivUA7_pairing p (applyReal γ ej) (applyReal γ (castR p))
    rw [B_R_applyReal] at this; exact this
  set d := max (B_R ej ej) 0
  have hd_nn : 0 ≤ d := le_max_right _ _
  have hu2_le : ‖u.2‖ ≤ |u.1| + Real.sqrt d := by
    have hsq : ‖u.2‖ ^ 2 ≤ (|u.1| + Real.sqrt d) ^ 2 := by
      have h1 : B_R ej ej ≤ d := le_max_left _ _
      have h2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_nn
      have h3 : |u.1| ^ 2 = u.1 ^ 2 := sq_abs u.1
      nlinarith [abs_nonneg u.1, Real.sqrt_nonneg d]
    nlinarith [norm_nonneg u.2, abs_nonneg u.1, Real.sqrt_nonneg d]
  have hu1_bound : |u.1| * eps ≤ |B_R ej (castR p)| + Real.sqrt d * C0 := by
    have habs_u1 : |u.1| * up.1 ≤ |B_R ej (castR p)| + ‖u.2‖ * ‖up.2‖ := by
      have hcs : |inner ℝ u.2 up.2| ≤ ‖u.2‖ * ‖up.2‖ := abs_real_inner_le_norm _ _
      have h1 : |u.1 * up.1| = |u.1| * up.1 := by rw [abs_mul, abs_of_pos hup_fut.1]
      have h2 : |u.1 * up.1| ≤ |-B_R ej (castR p)| + |inner ℝ u.2 up.2| := by
        have : u.1 * up.1 = -B_R ej (castR p) + inner ℝ u.2 up.2 := by linarith
        rw [this]; exact abs_add_le _ _
      rw [h1, abs_neg] at h2; linarith
    have h1 : |u.1| * eps ≤ |u.1| * (up.1 - ‖up.2‖) := mul_le_mul_of_nonneg_left hup_gap (abs_nonneg _)
    have h2 : ‖u.2‖ * ‖up.2‖ ≤ (|u.1| + Real.sqrt d) * ‖up.2‖ :=
      mul_le_mul_of_nonneg_right hu2_le (norm_nonneg _)
    have h3 : Real.sqrt d * ‖up.2‖ ≤ Real.sqrt d * C0 :=
      mul_le_mul_of_nonneg_left (le_trans hup_fut.2.le hup_le) (Real.sqrt_nonneg _)
    linarith
  have hu1_le : |u.1| ≤ (|B_R ej (castR p)| + Real.sqrt d * C0) / eps :=
    (le_div_iff₀ heps_pos).mpr hu1_bound
  have hnorm_u : ‖u‖ ≤ M := by
    have hle_j : (|B_R ej (castR p)| + Real.sqrt d * C0) / eps + Real.sqrt d + 1 ≤ M :=
      Finset.le_sup' (fun k : Fin 9 =>
        (|B_R (Pi.single k (1 : ℝ)) (castR p)| +
          Real.sqrt (max (B_R (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ))) 0) * C0) / eps +
        Real.sqrt (max (B_R (Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ))) 0) + 1) (Finset.mem_univ j)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; linarith [Real.sqrt_nonneg d]
    · linarith
  have hnorm_vec : ‖applyReal γ ej‖ ≤ L_inv * max M 0 := by
    have h1 : ‖F.symm u‖ ≤ L_inv * ‖u‖ := hL_inv.2 u
    rw [F.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hnorm_u.trans (le_max_left M 0)) hL_inv.1.le)
  have hcoord : |(applyReal γ ej) i| ≤ L_inv * max M 0 := by
    calc |(applyReal γ ej) i| = ‖(applyReal γ ej) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖applyReal γ ej‖ := norm_le_pi_norm (applyReal γ ej) i
      _ ≤ L_inv * max M 0 := hnorm_vec
  have heq_int : ((matOf γ j i : ℤ) : ℝ) = (applyReal γ ej) i := by
    have hej : ej = castQ (Pi.single j (1 : ℚ)) := by
      ext k; by_cases h : k = j <;> simp [ej, castQ, Pi.single_apply, h]
    rw [hej, applyReal_castQ]
    change ((matOf γ j i : ℤ) : ℝ) = ((γ.val (Pi.single j (1 : ℚ)) i : ℚ) : ℝ)
    rw [← hmatOf γ j i]; simp
  rw [← heq_int] at hcoord
  have hlt_bnd : (|((matOf γ j i : ℤ) : ℝ)|) ≤ (Bnd : ℝ) := by
    have hceil : L_inv * max M 0 ≤ (Int.ceil (L_inv * max M 0) : ℝ) := Int.le_ceil _
    have hBndR : (Bnd : ℝ) = (Int.ceil (L_inv * max M 0) : ℝ) + 1 := by dsimp [Bnd]; push_cast; rfl
    linarith
  have hle_abs : |matOf γ j i| ≤ Bnd := by exact_mod_cast hlt_bnd
  exact abs_le.mp hle_abs

/-! ### 6. Reduction of `Γ.index = 0` to Interior Orbit Disjointness via `CollarThinness` -/

private def extRealLM (g : (Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) where
  toFun x i := ∑ j : Fin 9, (g (Pi.single j (1 : ℚ)) i : ℝ) * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma extRealLM_castQ (g : (Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) (w : Fin 9 → ℚ) :
    extRealLM g (castQ w) = castQ (g w) := by
  have hw : w = ∑ j : Fin 9, w j • Pi.single j (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  simp only [extRealLM, LinearMap.coe_mk, AddHom.coe_mk, castQ]
  have hgw : g w i = ∑ j : Fin 9, g (Pi.single j (1 : ℚ)) i * w j := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hgw]; push_cast; rfl

private lemma extRealLM_one : extRealLM (1 : (Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) = LinearMap.id := by
  apply LinearMap.ext; intro x; ext i
  change ∑ j : Fin 9, (((1 : (Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) (Pi.single j (1 : ℚ)) i : ℚ) : ℝ) * x j = x i
  have h1 : ∀ j : Fin 9, (((1 : (Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) (Pi.single j (1 : ℚ)) i : ℚ) : ℝ) =
      if i = j then 1 else 0 := fun j => by
    change (((Pi.single j (1 : ℚ) : Fin 9 → ℚ) i : ℚ) : ℝ) = _
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  simp_rw [h1]
  simp

private lemma extRealLM_mul (g h : (Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) :
    extRealLM (g * h) = (extRealLM g).comp (extRealLM h) := by
  ext x i
  simp only [extRealLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  have hgh : ∀ k : Fin 9,
      ((g * h) (Pi.single k (1 : ℚ)) i : ℝ) =
        ∑ j : Fin 9, (g (Pi.single j (1 : ℚ)) i : ℝ) * (h (Pi.single k (1 : ℚ)) j : ℝ) := by
    intro k
    have hq : (g * h) (Pi.single k (1 : ℚ)) = g (h (Pi.single k (1 : ℚ))) := rfl
    rw [hq]
    have h1 := congrFun (extRealLM_castQ g (h (Pi.single k (1 : ℚ)))) i
    simpa only [extRealLM, LinearMap.coe_mk, AddHom.coe_mk, castQ] using h1.symm
  simp_rw [hgh, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private def extRealHom : ((Fin 9 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ)) →* ((Fin 9 → ℝ) ≃ₗ[ℝ] (Fin 9 → ℝ)) where
  toFun g :=
    { extRealLM g with
      invFun := extRealLM g⁻¹
      left_inv := fun x => by
        have h := congrArg (fun f : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) => f x)
          ((extRealLM_mul g⁻¹ g).symm.trans (by rw [inv_mul_cancel, extRealLM_one]))
        exact h
      right_inv := fun x => by
        have h := congrArg (fun f : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) => f x)
          ((extRealLM_mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, extRealLM_one]))
        exact h }
  map_one' := by ext x i; exact congrFun (congrArg (fun f : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) => f x) extRealLM_one) i
  map_mul' g h := by
    ext x i
    exact congrFun (congrArg (fun f : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) => f x) (extRealLM_mul g h)) i

/-- **Collar Reduction Theorem**:
If every `γ ∈ Γ = ⟨J_g, X_g⟩` mapping `p` into the strict interior `D°` of the Dirichlet
polyhedron fixes `p` (`applyReal γ (castR p) = castR p`), then `[O(U ⊕ A_7) : Γ] = ∞`! -/
theorem index_eq_zero_of_interior_orbit_disjoint
    {X_g J_g : IntOrthGroup G_UA7} {p ξ : Fin 9 → ℤ}
    (hpp : B_Z p p < 0)
    (cert : PoincareDirichletCertCore X_g J_g p ξ)
    (hdisj : ∀ γ ∈ Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7)),
      (∀ g ∈ cert.retained_facets, B_R (applyReal γ (castR p)) (bisectorNormal g p) < 0) →
      applyReal γ (castR p) = castR p) :
    (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))).index = 0 := by
  let F := lorentzEquivUA7 p
  let Γ : Subgroup (IntOrthGroup G_UA7) := Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G_UA7))
  let ι : (Fin 9 → ℚ) →ₗ[ℚ] (Fin 9 → ℝ) :=
    { toFun := castQ
      map_add' := fun u v => by ext i; simp [castQ]
      map_smul' := fun c v => by ext i; simp [castQ, Rat.smul_def] }
  have hfg : (stdIntLattice 9).FG := by
    refine ⟨Finset.univ.image (fun j : Fin 9 => Pi.single j (1 : ℚ)), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx k
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx
      by_cases h : k = j
      · exact ⟨1, by simp [Pi.single_apply, h]⟩
      · exact ⟨0, by simp [h]⟩
    · intro x hx
      choose z hz using hx
      have hx_eq : x = ∑ j : Fin 9, z j • Pi.single j (1 : ℚ) := by
        ext k; simp only [Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single k]
        · simp [hz k]
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (z j) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  have hspan : Submodule.span ℚ ((stdIntLattice 9 : Submodule ℤ (Fin 9 → ℚ)) : Set (Fin 9 → ℚ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = ∑ j : Fin 9, x j • Pi.single j (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (x j) (Submodule.subset_span ?_)
    intro k; by_cases h : k = j
    · exact ⟨1, by simp [Pi.single_apply, h]⟩
    · exact ⟨0, by simp [h]⟩
  have hcompat : ∀ x y : Fin 9 → ℚ, HGM.Lorentz.pairing (F (ι x)) (F (ι y)) = (matBilin ℚ G_UA7 x y : ℝ) := by
    intro x y
    rw [lorentzEquivUA7_pairing, show ι x = castQ x from rfl, show ι y = castQ y from rfl, B_R_castQ, neg_neg]
  have hdense : DenseRange (fun x : Fin 9 → ℚ => F (ι x)) := by
    have hdense_pi : DenseRange (castQ : (Fin 9 → ℚ) → (Fin 9 → ℝ)) := by
      rw [denseRange_iff_closure_range]
      have hr : Set.range castQ = Set.pi Set.univ (fun _ : Fin 9 => Set.range ((↑) : ℚ → ℝ)) := by
        ext x; simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨w, rfl⟩ i; exact ⟨w i, rfl⟩
        · intro h; choose w hw using h; exact ⟨w, funext hw⟩
      rw [hr, closure_pi_set]
      have hQ : closure (Set.range ((↑) : ℚ → ℝ)) = Set.univ := Rat.denseRange_cast.closure_eq
      simp [hQ]
    exact F.surjective.denseRange.comp hdense_pi F.toLinearMap.continuous_of_finiteDimensional
  -- Open positive collar cone `U_raw ⊂ ℝ⁹` containing `ξ` and avoiding `p`!
  let pR := castR p
  let U_raw : Set (Fin 9 → ℝ) :=
    {z | B_R z pR < 0 ∧
         (∀ g ∈ cert.retained_facets, B_R z (bisectorNormal g p) < 0) ∧
         (1 / 2 : ℝ) * (B_R z pR) ^ 2 / B_R pR pR < B_R z z}
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 8)) := F.symm ⁻¹' U_raw
  have hU_raw_open : IsOpen U_raw := by
    classical
    refine (isOpen_lt (B_R_continuous.comp (continuous_id.prodMk continuous_const)) continuous_const).inter ?_
    refine IsOpen.inter ?_ ?_
    · have heq : {z : Fin 9 → ℝ | ∀ g ∈ cert.retained_facets, B_R z (bisectorNormal g p) < 0} =
          ⋂ g ∈ cert.retained_facets.toFinset, {z : Fin 9 → ℝ | B_R z (bisectorNormal g p) < 0} := by
        ext z; simp
      change IsOpen {z : Fin 9 → ℝ | ∀ g ∈ cert.retained_facets, B_R z (bisectorNormal g p) < 0}
      rw [heq]
      exact isOpen_biInter_finset fun g _ =>
        isOpen_lt (B_R_continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    · exact isOpen_lt
        (((continuous_const.mul ((B_R_continuous.comp (continuous_id.prodMk continuous_const)).pow 2)).div_const _))
        (B_R_continuous.comp (continuous_id.prodMk continuous_id))
  have hU_open : IsOpen U := hU_raw_open.preimage F.symm.toLinearMap.continuous_of_finiteDimensional
  have hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U := by
    intro c hc z hz
    change F.symm (c • z) ∈ U_raw
    rw [map_smul]
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨by rw [B_R_smul_left]; exact mul_neg_of_pos_of_neg hc h1,
      fun g hg => by rw [B_R_smul_left]; exact mul_neg_of_pos_of_neg hc (h2 g hg), ?_⟩
    rw [B_R_smul_left, B_R_smul_left, B_R_smul_right]
    have hmul : (1 / 2 : ℝ) * (c * B_R (F.symm z) pR) ^ 2 / B_R pR pR =
        c ^ 2 * ((1 / 2 : ℝ) * (B_R (F.symm z) pR) ^ 2 / B_R pR pR) := by ring
    have hmul' : c * (c * B_R (F.symm z) (F.symm z)) = c ^ 2 * B_R (F.symm z) (F.symm z) := by ring
    rw [hmul, hmul']
    exact mul_lt_mul_of_pos_left h3 (sq_pos_of_pos hc)
  have hBpp_neg : B_R pR pR < 0 := by rw [B_R_cast]; exact_mod_cast hpp
  let uStar := F (castR ξ)
  have huStar_mem : uStar ∈ U := by
    change F.symm (F (castR ξ)) ∈ U_raw
    rw [F.symm_apply_apply]
    have hξp : B_R (castR ξ) pR < 0 := by
      rw [B_R_symm, B_R_cast]; exact_mod_cast cert.xi_future
    have hξξ : B_R (castR ξ) (castR ξ) = 0 := by
      rw [B_R_cast, cert.xi_isotropic, Int.cast_zero]
    refine ⟨hξp, cert.xi_strict_opening, ?_⟩
    rw [hξξ]
    exact div_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_ne_zero hξp.ne)) hBpp_neg
  have huStar_null : HGM.Lorentz.quadratic uStar = 0 := by
    change HGM.Lorentz.pairing (F (castR ξ)) (F (castR ξ)) = 0
    rw [lorentzEquivUA7_pairing, B_R_cast, cert.xi_isotropic]; simp
  have huStar_ne : uStar ≠ 0 := by
    intro h0
    have hξ0 : castR ξ = 0 := F.injective (by rw [map_zero]; exact h0)
    have hξp : B_R (castR ξ) pR < 0 := by rw [B_R_symm, B_R_cast]; exact_mod_cast cert.xi_future
    rw [hξ0, B_R_zero_left] at hξp; exact lt_irrefl 0 hξp
  have huStar_fut : uStar ∈ HGM.Lorentz.futureCone := by
    have hq0 : uStar.1 ^ 2 - ‖uStar.2‖ ^ 2 = 0 := by
      rw [← HGM.Lorentz.quadratic_eq]; exact huStar_null
    have hwp := lorentzEquivUA7_p_timelike hpp
    have hpair : uStar.1 * (F pR).1 - inner ℝ uStar.2 (F pR).2 = -B_R (castR ξ) pR :=
      lorentzEquivUA7_pairing p (castR ξ) pR
    have hξp : B_R (castR ξ) pR < 0 := by rw [B_R_symm, B_R_cast]; exact_mod_cast cert.xi_future
    have hu1_pos : 0 < uStar.1 := by
      by_contra hle; push_neg at hle
      have hnorm : ‖uStar.2‖ = -uStar.1 := by nlinarith [norm_nonneg uStar.2]
      have hcs : -inner ℝ uStar.2 (F pR).2 ≤ ‖uStar.2‖ * ‖(F pR).2‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have h1 : ‖uStar.2‖ * ‖(F pR).2‖ ≤ (-uStar.1) * (F pR).1 := by
        rw [hnorm]; exact mul_le_mul_of_nonneg_left hwp.2.le (by linarith)
      nlinarith
    change ‖uStar.2‖ ≤ uStar.1
    nlinarith [norm_nonneg uStar.2]
  have he0_timelike : ‖(F (ι (castVec ℚ p))).2‖ < (F (ι (castVec ℚ p))).1 := by
    have : ι (castVec ℚ p) = pR := castQ_castVec p
    rw [this]; exact (lorentzEquivUA7_p_timelike hpp).2
  have havoid : ∀ γ : Γ, F (extRealHom γ.val.val (ι (castVec ℚ p))) ∉ U := by
    intro γ hmem
    have hact : extRealHom γ.val.val (ι (castVec ℚ p)) = applyReal γ.val pR := by
      change extRealLM γ.val.val (castQ (castVec ℚ p)) = applyReal γ.val (castR p)
      rw [extRealLM_castQ, applyReal_castR]
    rw [hact] at hmem
    change F.symm (F (applyReal γ.val pR)) ∈ U_raw at hmem
    rw [F.symm_apply_apply] at hmem
    have hfix : applyReal γ.val pR = pR := hdisj γ.val γ.property hmem.2.1
    have h3 := hmem.2.2
    rw [hfix] at h3
    have hlhs : (1 / 2 : ℝ) * (B_R pR pR) ^ 2 / B_R pR pR = (1 / 2 : ℝ) * B_R pR pR := by
      field_simp [hBpp_neg.ne]
    rw [hlhs] at h3
    linarith
  exact HGM.Core.CollarThinness.orbit_avoids_collar_index_eq_zero (m := 8) (by decide)
    (matBilin ℚ G_UA7) (matBilin_isSymm ℚ G_UA7_symm) G_UA7_nondegenerate
    (by rw [Module.finrank_fin_fun]; decide)
    (stdIntLattice 9) hfg hspan ι F hcompat hdense extRealHom
    (fun g x => extRealLM_castQ g x)
    U hU_open hU_cone uStar huStar_mem huStar_ne huStar_fut huStar_null
    Γ (castVec ℚ p) he0_timelike havoid

end HGM.Lorentzian.PoincareGeometry
