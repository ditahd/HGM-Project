import HGM.Core.Meyer.LegendreLattice
import HGM.Core.Meyer.LegendreBox
import HGM.Core.Meyer.LegendreSquarefree
import HGM.Core.Meyer.LegendreBoxIdentity
import HGM.Core.Meyer.Representation
import HGM.Core.Meyer.LegendreLatticeResidues
import HGM.Core.Meyer.LegendreNormalize
import HGM.Core.Meyer.LegendreNormalizeRational
import HGM.Core.Meyer.GlobalTernary

/-!
# Legendre sufficiency for normalized ternary quadratic forms

A finite-box pigeonhole argument in the actual three-residue additive group
produces a nonzero integral vector representing a sufficiently small multiple
of `abc`. An explicit polynomial identity then turns that represented
multiple into a genuine nonzero zero of the indefinite ternary form.

The three modular square conditions below are arithmetic conditions, not an
assumption of a rational zero or of a local-to-global theorem.
-/

namespace HGM.Core.MeyerLegendre

open HGM.Core.Meyer HGM.Core.MeyerDescent
open HGM.Core.MeyerLegendreLattice HGM.Core.MeyerLegendreBox

/-- Legendre's sufficiency theorem in its classical normalized form. -/
theorem ternary_isotropic_of_residue_squares (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsa : Squarefree a) (hsb : Squarefree b) (hsc : Squarefree c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (sa : ZMod a) (sb : ZMod b) (sc : ZMod c)
    (hroota : sa ^ 2 = (b * c : ℕ)) (hrootb : sb ^ 2 = (a * c : ℕ))
    (hrootc : sc ^ 2 = -(a * b : ℕ)) :
    TernaryIsotropic (a : ℚ) (b : ℚ) (-(c : ℚ)) := by
  by_cases hone : a = 1 ∧ b = 1 ∧ c = 1
  · rcases hone with ⟨rfl, rfl, rfl⟩
    exact ⟨1, 0, 1, Or.inl one_ne_zero, by norm_num⟩
  have hns := exists_nonsquare_pair_product hsa hsb hsc hac hbc hone
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero c := ⟨hc.ne'⟩
  have hcard : Fintype.card (ZMod a × ZMod b × ZMod c) = a * b * c := by
    simp only [Fintype.card_prod, ZMod.card]
    ring
  obtain ⟨v, hv, hmap, hxb, hyb, hzb⟩ := exists_nonzero_small_kernel
    a b c ha hb hc hns hcard (residueMap a b c sa sb sc)
  have hdiv := product_dvd_value_of_residueMap_eq_zero a b c hab hac hbc
    sa sb sc hroota hrootb hrootc v hmap
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! hh
    apply hv
    funext i
    fin_cases i <;> simp_all
  obtain ⟨x, y, z, hxyz, hzero⟩ := legendre_isotropic_of_box_bounds
    (a : ℤ) (b : ℤ) (c : ℤ) (v 0) (v 1) (v 2)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) hne
    (by simpa only [Nat.cast_mul, value] using hdiv)
    (by simpa only [Nat.cast_mul] using hxb)
    (by simpa only [Nat.cast_mul] using hyb)
    (by simpa only [Nat.cast_mul] using hzb)
  refine ⟨(x : ℚ), (y : ℚ), (z : ℚ), ?_, ?_⟩
  · rcases hxyz with hx | hy | hz
    · exact Or.inl (Int.cast_ne_zero.mpr hx)
    · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr hy))
    · exact Or.inr (Or.inr (Int.cast_ne_zero.mpr hz))
  · have hh : (a : ℚ) * (x : ℚ) ^ 2 + (b : ℚ) * (y : ℚ) ^ 2 -
        (c : ℚ) * (z : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    linear_combination hh

/-- The normalized ternary conclusion in the finite-coordinate convention
used by the local arithmetic modules. -/
theorem isotropic_of_residue_squares (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsa : Squarefree a) (hsb : Squarefree b) (hsc : Squarefree c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (sa : ZMod a) (sb : ZMod b) (sc : ZMod c)
    (hroota : sa ^ 2 = (b * c : ℕ)) (hrootb : sb ^ 2 = (a * c : ℕ))
    (hrootc : sc ^ 2 = -(a * b : ℕ)) :
    Isotropic (![(a : ℚ), (b : ℚ), -(c : ℚ)] : Fin 3 → ℚ) :=
  (ternary_isotropic_iff_fin _ _ _).mp
    (ternary_isotropic_of_residue_squares a b c ha hb hc hsa hsb hsc hab hac hbc
      sa sb sc hroota hrootb hrootc)


/-- The normalized local-to-global theorem is now proved: the modular
square roots are derived from genuine p-adic zeros at every finite prime. -/
theorem legendre_sufficiency : LegendreSufficiency := by
  intro a b c ha hb hc hsa hsb hsc hab hac hbc hlocal
  obtain ⟨⟨sa, hroota⟩, ⟨sb, hrootb⟩, ⟨sc, hrootc⟩⟩ :=
    HGM.Core.MeyerLegendreLatticeResidues.exists_legendre_residues
      a b c ha hb hc hsa hsb hsc hab hac hbc hlocal
  exact isotropic_of_residue_squares a b c ha hb hc hsa hsb hsc hab hac hbc
    sa sb sc hroota hrootb hrootc


/-- The rational ternary local-to-global theorem, with actual solubility
at the real place and at every finite prime. No arithmetic theorem remains
as an input to this declaration. -/
theorem ternary_rational_localGlobal (a b c : ℚ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hreal : TernaryIsotropic (a : ℝ) (b : ℝ) (c : ℝ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime],
      TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) :
    TernaryIsotropic a b c :=
  HGM.Core.Meyer.ternary_rational_localGlobal_of_legendre
    legendre_sufficiency a b c ha hb hc hreal hlocal

/-- The exact finite-coordinate ternary theorem consumed by the four- and
five-variable local-to-global assembly. -/
theorem rational_local_global_three : RationalLocalGlobal 3 :=
  rationalLocalGlobal_three_of_scalar ternary_rational_localGlobal

end HGM.Core.MeyerLegendre
