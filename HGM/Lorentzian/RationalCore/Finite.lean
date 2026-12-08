import HGM.Lorentzian.RationalCore.Rigidity
import HGM.Core.LinearAlgebra.CyclicFiniteOrder

/-! Finite order and simple spectrum of both signed and unsigned core companions. -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial McKeeSmyth

/-- A monic integral polynomial with distinct unit-circle roots divides
some `X ^ n - 1` over the rationals. -/
private lemma circle_dvd (F : ℤ[X]) (hm : F.Monic) (h₀ : F.coeff 0 ≠ 0)
    {m : ℕ} (z : Fin m → ℂ) (hinj : Function.Injective z) (hu : ∀ i, ‖z i‖ = 1)
    (hfac : F.map (Int.castRingHom ℂ) = ∏ i, (X - C (z i))) :
    ∃ n : ℕ, 0 < n ∧ F.map (Int.castRingHom ℚ) ∣ X ^ n - 1 := by
  have hs : (F.map (Int.castRingHom ℂ)).Separable := by
    rw [hfac]
    exact separable_prod_X_sub_C_iff.mpr hinj
  have hunit : ∀ w ∈ (F.map (Int.castRingHom ℂ)).roots, ‖w‖ = 1 := by
    intro w hw
    have he := (mem_roots (hm.map (Int.castRingHom ℂ)).ne_zero).mp hw
    rw [IsRoot.def, hfac, eval_prod, Finset.prod_eq_zero_iff] at he
    obtain ⟨i, _, hi⟩ := he
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    rw [hi, hu]
  obtain ⟨ks, hk, hF⟩ := cyclotomic_list_of_unit_circle F hm h₀ hunit
  have hroots (w : ℂ) (hw : (F.map (Int.castRingHom ℂ)).IsRoot w) : IsOfFinOrder w := by
    rw [IsRoot.def, ← eval₂_eq_eval_map, hF, eval₂_list_prod, List.prod_eq_zero_iff,
      List.mem_map] at hw
    obtain ⟨f, hf, he⟩ := hw
    obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hf
    rw [eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def] at he
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨k, hk k hkm, ((isRoot_cyclotomic_iff_charZero (hk k hkm)).mp he).pow_eq_one⟩
  obtain ⟨n, hn, hd⟩ := HGM.Core.CyclicTheory.exists_dvd_X_pow_sub_one _
    hs.squarefree (IsAlgClosed.splits _) hroots
  refine ⟨n, hn, (map_dvd_map' (algebraMap ℚ ℂ)).mp ?_⟩
  have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  simpa only [map_map, hc, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one] using hd

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool)

private lemma S_end_finite : IsOfFinOrder (S D b).toLinearMap := by
  have hd : ∃ n : ℕ, 0 < n ∧ (S D b).toLinearMap.charpoly ∣ X ^ n - 1 := by
    rw [S_charpoly]
    cases b
    · exact circle_dvd Q D.hQm (by rw [D.Q_coeff_zero]; decide) D.β D.β_inj
        (fun i => Blocks.norm_circleRoot (D.θ i)) D.hQfac
    · exact circle_dvd P D.hPm (by rw [D.P_coeff_zero]; decide) D.α D.α_inj
        (fun i => Blocks.norm_circleRoot (D.φ i)) D.hPfac
  obtain ⟨n, hn, q, hq⟩ := hd
  have hz : aeval (S D b).toLinearMap (X ^ n - (1 : ℚ[X])) = 0 := by
    rw [hq, map_mul, LinearMap.aeval_self_charpoly, zero_mul]
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
    simpa only [map_sub, aeval_X_pow, map_one, sub_eq_zero] using hz⟩

private lemma finite_and_squarefree (T : E D ≃ₗ[ℚ] E D) (hf : IsOfFinOrder T.toLinearMap)
    (a : E D) (ha : Companion.Cyclic T.toLinearMap a) :
    IsOfFinOrder T ∧ Squarefree T.toLinearMap.charpoly := by
  constructor
  · exact (Function.Injective.isOfFinOrder_iff
      (f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom)
      LinearEquiv.toLinearMap_injective).mp hf
  · exact (HGM.Core.CyclicTheory.semisimple_iff_squarefree T.toLinearMap a ha).mp
      (HGM.Core.CyclicTheory.semisimple_and_eigenvalues_of_finite_order T.toLinearMap hf).1

theorem S_finite_squarefree : IsOfFinOrder (S D b) ∧ Squarefree (S D b).toLinearMap.charpoly :=
  finite_and_squarefree D (S D b) (S_end_finite D b) (seed D b)
    (core_cyclic D b _ (seed_ne_zero D b) (seed_exceptional D b)).1

theorem R_finite_squarefree : IsOfFinOrder (R D b) ∧ Squarefree (R D b).toLinearMap.charpoly := by
  apply finite_and_squarefree D (R D b) _ (seed D b)
    (core_cyclic D b _ (seed_ne_zero D b) (seed_exceptional D b)).2
  obtain ⟨n, hn, he⟩ := (S_end_finite D b).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n + n, by omega, ?_⟩
  have hpow := (show Even (n + n) from ⟨n, rfl⟩).neg_pow
    (show Module.End ℚ (E D) from (S D b).toLinearMap)
  exact hpow.trans (by rw [pow_add, he, one_mul])

end HGM.Lorentzian.RationalCore
