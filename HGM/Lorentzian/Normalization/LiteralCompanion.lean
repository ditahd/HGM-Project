import HGM.Lorentzian.Normalization.RawEndpoint
import HGM.Lorentzian.Normalization.CompanionForm

/-!
# Normalization of a raw literal companion pair

The input consists of two arbitrary monic real polynomials of the same
positive degree, with coprime unit-circle spectra, and a Lorentz form
invariant under their literal standard companion operators.  A normalized
Lorentzian triple is constructed, up to interchange of the polynomials.

Neither odd degree nor a normalized triple nor its canonical-form sign is
an assumption.  The companion operators are made invertible from their
form invariance and the nondegeneracy of the given form.
-/

noncomputable section

open Polynomial
open HGM.CompanionCoordinates

namespace HGM.Lorentzian

/-- A linear map preserving a nondegenerate bilinear form is injective. -/
theorem injective_of_preserves_nondegenerate_form
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : LinearMap.BilinForm ℝ V) (hRn : R.Nondegenerate)
    (L : V →ₗ[ℝ] V) (hL : ∀ v w, R (L v) (L w) = R v w) :
    Function.Injective L := by
  intro u v huv
  apply sub_eq_zero.mp
  apply hRn.1 (u - v)
  intro w
  rw [← hL (u - v) w, map_sub, huv, sub_self]
  simp

/-- Raw coprime unit-circle companion spectra preserving an actual
Lorentz form have a normalized Lorentzian triple, with exactly the same
two polynomials up to interchange. -/
theorem exists_lorentzian_triple_of_literal_companions
    {n : ℕ} (f g : ℝ[X]) (hf : f.Monic) (hg : g.Monic)
    (hdf : f.natDegree = n + 1) (hdg : g.natDegree = n + 1) (hd3 : 3 ≤ n + 1)
    (hcop : IsCoprime f g)
    (hfuc : HGM.UnitCircle.UnitCircleRoots f)
    (hguc : HGM.UnitCircle.UnitCircleRoots g)
    (R : LinearMap.BilinForm ℝ (Coordinates n))
    (hRs : R.IsSymm) (hRn : R.Nondegenerate)
    (hA : ∀ v w,
      R (companion (coefficients f n) v) (companion (coefficients f n) w) = R v w)
    (hB : ∀ v w,
      R (companion (coefficients g n) v) (companion (coefficients g n) w) = R v w)
    (F : Coordinates n ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (hF : ∀ v w, R v w = HGM.Lorentz.pairing (F v) (F w)) :
    ∃ T : HGM.Triple, T.Lorentzian ∧ T.UnitCircle ∧ T.d = n + 1 ∧
      ((T.f = f ∧ T.g = g) ∨ (T.f = g ∧ T.g = f)) := by
  let A : Coordinates n ≃ₗ[ℝ] Coordinates n := LinearEquiv.ofInjectiveEndo
    (companion (coefficients f n))
    (injective_of_preserves_nondegenerate_form R hRn _ hA)
  let B : Coordinates n ≃ₗ[ℝ] Coordinates n := LinearEquiv.ofInjectiveEndo
    (companion (coefficients g n))
    (injective_of_preserves_nondegenerate_form R hRn _ hB)
  have hAc : A.toLinearMap.charpoly = f := companion_charpoly f hf hdf
  have hBc : B.toLinearMap.charpoly = g := companion_charpoly g hg hdg
  have hAiso (v w : Coordinates n) :
      HGM.Lorentz.pairing (F (A v)) (F (A w)) = HGM.Lorentz.pairing (F v) (F w) := by
    rw [← hF, ← hF]
    exact hA v w
  have hBiso (v w : Coordinates n) :
      HGM.Lorentz.pairing (F (B v)) (F (B w)) = HGM.Lorentz.pairing (F v) (F w) := by
    rw [← hF, ← hF]
    exact hB v w
  obtain ⟨T, ha, hu, hd, hspec⟩ := exists_spectral_triple_of_lorentz_isometries
    (Pi.basisFun ℝ (Fin (n + 1))) F.toContinuousLinearEquiv A B hAiso hBiso
    (hAc.symm ▸ hfuc) (hBc.symm ▸ hguc) (by rwa [hAc, hBc])
  have hd' : T.d = n + 1 := by simpa [Coordinates] using hd
  have hn : T.d - 1 = n := by omega
  have hcoords : ∃ C : Coordinates n ≃ₗ[ℝ] (ℝ × T.LorentzSpatial),
      ∀ v w, R v w = HGM.Lorentz.pairing (C v) (C w) := by
    change ∃ C : Coordinates n ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (T.d - 1))),
      ∀ v w, R v w = HGM.Lorentz.pairing (C v) (C w)
    rw [hn]
    exact ⟨F, hF⟩
  obtain ⟨C, hC⟩ := hcoords
  rw [hAc, hBc] at hspec
  rcases hspec with ⟨hTf, hTg⟩ | ⟨hTf, hTg⟩
  · refine ⟨T, ?_, hu, hd', Or.inl ⟨hTf, hTg⟩⟩
    exact lorentzian_of_companion_invariant_form T ha hu hd' (hd'.symm ▸ hd3) R hRs hRn
      (by simpa only [hTf] using hA) (by simpa only [hTg] using hB) C hC
  · refine ⟨T, ?_, hu, hd', Or.inr ⟨hTf, hTg⟩⟩
    exact lorentzian_of_companion_invariant_form T ha hu hd' (hd'.symm ▸ hd3) R hRs hRn
      (by simpa only [hTf] using hB) (by simpa only [hTg] using hA) C hC

/-- The same normalization accepts either signature orientation, and in
fact an arbitrary nonzero scalar multiple of the Lorentz normal form.
Taking `s = 1` or `s = -1` gives the two usual signature conventions. -/
theorem exists_lorentzian_triple_of_signed_literal_companions
    {n : ℕ} (f g : ℝ[X]) (hf : f.Monic) (hg : g.Monic)
    (hdf : f.natDegree = n + 1) (hdg : g.natDegree = n + 1) (hd3 : 3 ≤ n + 1)
    (hcop : IsCoprime f g)
    (hfuc : HGM.UnitCircle.UnitCircleRoots f)
    (hguc : HGM.UnitCircle.UnitCircleRoots g)
    (R : LinearMap.BilinForm ℝ (Coordinates n))
    (hRs : R.IsSymm) (hRn : R.Nondegenerate)
    (hA : ∀ v w,
      R (companion (coefficients f n) v) (companion (coefficients f n) w) = R v w)
    (hB : ∀ v w,
      R (companion (coefficients g n) v) (companion (coefficients g n) w) = R v w)
    (F : Coordinates n ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (s : ℝ) (hs : s ≠ 0)
    (hF : ∀ v w, R v w = s * HGM.Lorentz.pairing (F v) (F w)) :
    ∃ T : HGM.Triple, T.Lorentzian ∧ T.UnitCircle ∧ T.d = n + 1 ∧
      ((T.f = f ∧ T.g = g) ∨ (T.f = g ∧ T.g = f)) := by
  let R' : LinearMap.BilinForm ℝ (Coordinates n) := s⁻¹ • R
  have hR's : R'.IsSymm := by
    constructor
    intro v w
    change s⁻¹ * R v w = s⁻¹ * R w v
    rw [hRs.eq v w]
  have hR'n : R'.Nondegenerate := by
    constructor
    · intro v hv
      apply hRn.1 v
      intro w
      have h := hv w
      change s⁻¹ * R v w = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hs)
    · intro w hw
      apply hRn.2 w
      intro v
      have h := hw v
      change s⁻¹ * R v w = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hs)
  apply exists_lorentzian_triple_of_literal_companions f g hf hg hdf hdg hd3 hcop hfuc hguc
    R' hR's hR'n
    (fun v w => by change s⁻¹ * _ = s⁻¹ * _; rw [hA])
    (fun v w => by change s⁻¹ * _ = s⁻¹ * _; rw [hB]) F
  intro v w
  change s⁻¹ * R v w = _
  rw [hF, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

end HGM.Lorentzian
