import HGM.Core.Model.Lorentz

/-!
# Endpoint normalization before choosing a spectral triple

These results start with arbitrary real Lorentz isometries, and with
arbitrary monic real unit-circle polynomials.  They do not assume that the
input has already been encoded as `HGM.Triple`.

The geometric step produces an eigenvalue `1` or `-1`.  Coprimality then
places the two endpoints in different polynomials.  Removing their exact
root multiplicities and applying the already proved real factorization
theorem constructs the reciprocal even-degree defects of an admissible
triple.

This is spectral normalization only.  The additional odd-degree and
canonical-form-sign assertions for a rank-one Lorentzian companion pair
are not conclusions of this module.
-/

noncomputable section

open Polynomial Set
open scoped Pointwise Topology

namespace HGM.Lorentzian

section Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- A unit-circle operator preserving or exchanging the nappes of a proper
solid cone has a nonzero eigenvector with eigenvalue `1` or `-1`. -/
theorem endpoint_eigenvector_of_upToSign
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (L : V ≃ₗ[ℝ] V)
    (hspec : ∀ z ∈ spectrum ℂ
      (HGM.Perron.complexMatrix b L.toLinearMap.toContinuousLinearMap), ‖z‖ = 1)
    (K : ProperCone ℝ V)
    (hsal : HGM.ConeSystems.Salient (K : Set V))
    (hsolid : (interior (K : Set V)).Nonempty)
    (hL : HGM.ModelLorentz.UpToSign L K) :
    ∃ v : V, v ≠ 0 ∧ (L v = v ∨ L v = -v) := by
  rcases hL with hL | hL
  · obtain ⟨v, _, hv0, hfix⟩ := HGM.Perron.exists_fixed_vector b
      L.toLinearMap.toContinuousLinearMap hspec K hsal hsolid
      (fun v hv => by
        change L v ∈ (K : Set V)
        rw [← hL]
        exact Set.mem_image_of_mem L hv)
    exact ⟨v, hv0, Or.inl hfix⟩
  · let N : V →L[ℝ] V := -L.toLinearMap.toContinuousLinearMap
    have hNspec : ∀ z ∈ spectrum ℂ (HGM.Perron.complexMatrix b N), ‖z‖ = 1 := by
      intro z hz
      change z ∈ spectrum ℂ
        (HGM.Perron.complexMatrix b (-L.toLinearMap.toContinuousLinearMap)) at hz
      rw [HGM.ModelLorentz.complexMatrix_neg, ← spectrum.neg_eq, Set.mem_neg] at hz
      simpa using hspec (-z) hz
    have hNK : ∀ v ∈ K, N v ∈ K := by
      intro v hv
      have him : L v ∈ -(K : Set V) := by
        rw [← hL]
        exact Set.mem_image_of_mem L hv
      simpa only [Set.mem_neg] using him
    obtain ⟨v, _, hv0, hfix⟩ := HGM.Perron.exists_fixed_vector b N hNspec K hsal hsolid hNK
    refine ⟨v, hv0, Or.inr ?_⟩
    change -(L v) = v at hfix
    exact neg_eq_iff_eq_neg.mp hfix

/-- Every real Lorentz isometry with unit-circle characteristic roots has
an endpoint root in its actual characteristic polynomial. -/
theorem lorentz_isometry_has_endpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (F : V ≃L[ℝ] (ℝ × E)) (L : V ≃ₗ[ℝ] V)
    (hL : ∀ v w, HGM.Lorentz.pairing (F (L v)) (F (L w)) =
      HGM.Lorentz.pairing (F v) (F w))
    (huc : HGM.UnitCircle.UnitCircleRoots L.toLinearMap.charpoly) :
    L.toLinearMap.charpoly.eval 1 = 0 ∨ L.toLinearMap.charpoly.eval (-1) = 0 := by
  let K : ProperCone ℝ V :=
    { toSubmodule := HGM.Lorentz.transportedCone F,
      isClosed' := HGM.Lorentz.transportedCone_closed F }
  have hspec : ∀ z ∈ spectrum ℂ
      (HGM.Perron.complexMatrix b L.toLinearMap.toContinuousLinearMap), ‖z‖ = 1 := by
    intro z hz
    have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    rw [HGM.Perron.complexMatrix_charpoly, LinearMap.coe_toContinuousLinearMap] at hr
    exact huc z (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr)
  obtain ⟨v, hv0, hfix | hneg⟩ := endpoint_eigenvector_of_upToSign b L hspec K
    (fun v hv hnv => HGM.Lorentz.transportedCone_salient F hv hnv)
    (HGM.Lorentz.transportedCone_interior_nonempty F)
    (HGM.ModelLorentz.transported_upToSign F L hL)
  · left
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly L.toLinearMap 1).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hfix), hv0⟩)
  · right
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly L.toLinearMap (-1)).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hneg), hv0⟩)

end Geometry

/-- Coprimality forces endpoint roots into opposite polynomials, and also
excludes the other endpoint from each one. -/
theorem opposite_endpoints_of_coprime (f g : ℝ[X]) (hcop : IsCoprime f g)
    (hf : f.eval 1 = 0 ∨ f.eval (-1) = 0)
    (hg : g.eval 1 = 0 ∨ g.eval (-1) = 0) :
    (f.eval 1 = 0 ∧ f.eval (-1) ≠ 0 ∧ g.eval (-1) = 0 ∧ g.eval 1 ≠ 0) ∨
    (f.eval (-1) = 0 ∧ f.eval 1 ≠ 0 ∧ g.eval 1 = 0 ∧ g.eval (-1) ≠ 0) := by
  have hno (a : ℝ) (hfa : f.eval a = 0) (hga : g.eval a = 0) : False := by
    obtain ⟨P, Q, hPQ⟩ := hcop
    have h := congrArg (Polynomial.eval a) hPQ
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hfa, hga,
      mul_zero, zero_add, Polynomial.eval_one] at h
    exact zero_ne_one h
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact False.elim (hno 1 hf hg)
  · exact Or.inl ⟨hf, fun h => hno (-1) h hg, hg, fun h => hno 1 hf h⟩
  · exact Or.inr ⟨hf, fun h => hno 1 h hg, hg, fun h => hno (-1) hf h⟩
  · exact False.elim (hno (-1) hf hg)

/-- Peeling the exact multiplicity of one endpoint leaves an actual
reciprocal even-degree defect, with no endpoint roots. -/
theorem exists_endpoint_defect (f : ℝ[X]) (hf : f.Monic)
    (huc : HGM.UnitCircle.UnitCircleRoots f) (a : ℝ) (ha : a = 1 ∨ a = -1)
    (hroot : f.eval a = 0) (hother : f.eval (-a) ≠ 0) :
    ∃ (k : ℕ) (p : HGM.CorePoly), 0 < k ∧ HGM.UnitCircle.UnitCircleRoots p.poly ∧
      f = (X - C a) ^ k * p.poly ∧ f.natDegree = k + p.poly.natDegree := by
  obtain ⟨q, hq, hqa⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf.ne_zero a
  have hqm : q.Monic := ((Polynomial.monic_X_sub_C a).pow _).of_mul_monic_left (hq ▸ hf)
  have hqdiv : q ∣ f := by
    exact ⟨(X - C a) ^ f.rootMultiplicity a, hq.trans (mul_comm _ _)⟩
  have hquc := HGM.UnitCircle.roots_of_dvd huc hqdiv
  have hqa' : q.eval a ≠ 0 := by
    intro hzero
    exact hqa (Polynomial.dvd_iff_isRoot.mpr hzero)
  have hqother : q.eval (-a) ≠ 0 := by
    intro hzero
    apply hother
    rw [hq, Polynomial.eval_mul, hzero, mul_zero]
  have hqends : q.eval 1 ≠ 0 ∧ q.eval (-1) ≠ 0 := by
    rcases ha with rfl | rfl
    · exact ⟨hqa', hqother⟩
    · exact ⟨by simpa using hqother, hqa'⟩
  obtain ⟨angles, hangles⟩ := HGM.UnitCircle.exists_corePolyProduct hqm hquc hqends.1 hqends.2
  let p := HGM.FunctionGroup.productDefect angles
  have hp : p.poly = q := hangles.symm
  refine ⟨f.rootMultiplicity a, p, (Polynomial.rootMultiplicity_pos hf.ne_zero).mpr hroot,
    by rw [hp]; exact hquc, ?_, ?_⟩
  · rw [hp]
    exact hq
  · rw [hp]
    calc
      f.natDegree = ((X - C a) ^ f.rootMultiplicity a * q).natDegree := congrArg Polynomial.natDegree hq
      _ = _ := by
        rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C a).pow _).ne_zero
          hqm.ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Exact reconstruction of an admissible spectral triple from real monic
unit-circle polynomials with the normalized endpoint ordering. -/
theorem exists_triple_of_oriented_endpoints (f g : ℝ[X])
    (hf : f.Monic) (hg : g.Monic) (hcop : IsCoprime f g)
    (hdeg : f.natDegree = g.natDegree)
    (hfuc : HGM.UnitCircle.UnitCircleRoots f) (hguc : HGM.UnitCircle.UnitCircleRoots g)
    (hf1 : f.eval 1 = 0) (hfm : f.eval (-1) ≠ 0)
    (hgm : g.eval (-1) = 0) (hg1 : g.eval 1 ≠ 0) :
    ∃ T : HGM.Triple, T.Admissible ∧ T.UnitCircle ∧ T.d = f.natDegree ∧ T.f = f ∧ T.g = g := by
  obtain ⟨k, p, hk, hpu, hfp, hfd⟩ := exists_endpoint_defect f hf hfuc 1 (Or.inl rfl)
    hf1 (by simpa using hfm)
  obtain ⟨l, q, hl, hqu, hgq, hgd⟩ := exists_endpoint_defect g hg hguc (-1) (Or.inr rfl)
    hgm (by simpa using hg1)
  have hpdvd : p.poly ∣ f := by
    refine ⟨(X - C (1 : ℝ)) ^ k, ?_⟩
    rw [hfp, mul_comm]
  have hqdvd : q.poly ∣ g := by
    refine ⟨(X - C (-1 : ℝ)) ^ l, ?_⟩
    rw [hgq, mul_comm]
  let T : HGM.Triple :=
    { p := p, q := q, d := f.natDegree,
      coprime := IsCoprime.mono hpdvd hqdvd hcop,
      p_degree_lt := by omega,
      q_degree_le := by omega }
  have hkappa1 : T.kappa1 = k := by change f.natDegree - p.poly.natDegree = k; omega
  have hkappa2 : T.kappa2 = l := by change f.natDegree - q.poly.natDegree = l; omega
  refine ⟨T, ?_, ⟨hpu, hqu⟩, rfl, ?_, ?_⟩
  · change 0 < T.kappa2
    rw [hkappa2]
    exact hl
  · change (X - 1) ^ T.kappa1 * p.poly = f
    rw [hkappa1]
    simpa only [Polynomial.C_1] using hfp.symm
  · change (X + 1) ^ T.kappa2 * q.poly = g
    rw [hkappa2]
    simpa only [map_neg, Polynomial.C_1, sub_neg_eq_add] using hgq.symm

/-- Integer coefficients of the full spectral polynomials give exactly
the two integer-defect witnesses required by the universal theorem.
Division is by monic integer endpoint factors, so no integrality premise
on the newly constructed defects is needed. -/
theorem integral_core_of_integral_spectra (T : HGM.Triple) (F G : ℤ[X])
    (hF : F.map (Int.castRingHom ℝ) = T.f)
    (hG : G.map (Int.castRingHom ℝ) = T.g) :
    ∃ P Q : ℤ[X], P.map (Int.castRingHom ℝ) = T.p.poly ∧
      Q.map (Int.castRingHom ℝ) = T.q.poly := by
  have hminus : ((X - 1 : ℤ[X]) ^ T.kappa1).Monic := by
    simpa only [Polynomial.C_1] using (Polynomial.monic_X_sub_C (1 : ℤ)).pow T.kappa1
  have hplus : ((X + 1 : ℤ[X]) ^ T.kappa2).Monic := by
    simpa only [Polynomial.C_1] using (Polynomial.monic_X_add_C (1 : ℤ)).pow T.kappa2
  refine ⟨F /ₘ (X - 1) ^ T.kappa1, G /ₘ (X + 1) ^ T.kappa2, ?_, ?_⟩
  · rw [Polynomial.map_divByMonic _ hminus, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, hF]
    exact Polynomial.mul_divByMonic_cancel_left T.p.poly
      (by simpa only [Polynomial.C_1] using (Polynomial.monic_X_sub_C (1 : ℝ)).pow T.kappa1)
  · rw [Polynomial.map_divByMonic _ hplus, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, hG]
    exact Polynomial.mul_divByMonic_cancel_left T.q.poly
      (by simpa only [Polynomial.C_1] using (Polynomial.monic_X_add_C (1 : ℝ)).pow T.kappa2)

/-- Arbitrary coprime unit-circle Lorentz isometries admit the manuscript's
spectral-triple representation, up to interchange of their characteristic
polynomials.  No normalization or endpoint root is assumed as input. -/
theorem exists_spectral_triple_of_lorentz_isometries
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (F : V ≃L[ℝ] (ℝ × E)) (A B : V ≃ₗ[ℝ] V)
    (hA : ∀ v w, HGM.Lorentz.pairing (F (A v)) (F (A w)) =
      HGM.Lorentz.pairing (F v) (F w))
    (hB : ∀ v w, HGM.Lorentz.pairing (F (B v)) (F (B w)) =
      HGM.Lorentz.pairing (F v) (F w))
    (hAuc : HGM.UnitCircle.UnitCircleRoots A.toLinearMap.charpoly)
    (hBuc : HGM.UnitCircle.UnitCircleRoots B.toLinearMap.charpoly)
    (hcop : IsCoprime A.toLinearMap.charpoly B.toLinearMap.charpoly) :
    ∃ T : HGM.Triple, T.Admissible ∧ T.UnitCircle ∧ T.d = Module.finrank ℝ V ∧
      ((T.f = A.toLinearMap.charpoly ∧ T.g = B.toLinearMap.charpoly) ∨
        (T.f = B.toLinearMap.charpoly ∧ T.g = A.toLinearMap.charpoly)) := by
  have hends := opposite_endpoints_of_coprime A.toLinearMap.charpoly B.toLinearMap.charpoly hcop
    (lorentz_isometry_has_endpoint b F A hA hAuc)
    (lorentz_isometry_has_endpoint b F B hB hBuc)
  have hdeg : A.toLinearMap.charpoly.natDegree = B.toLinearMap.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]
  rcases hends with ⟨hA1, hAm, hBm, hB1⟩ | ⟨hAm, hA1, hB1, hBm⟩
  · obtain ⟨T, ha, hu, hd, hf, hg⟩ := exists_triple_of_oriented_endpoints
      A.toLinearMap.charpoly B.toLinearMap.charpoly A.toLinearMap.charpoly_monic
      B.toLinearMap.charpoly_monic hcop hdeg hAuc hBuc hA1 hAm hBm hB1
    exact ⟨T, ha, hu, hd.trans A.toLinearMap.charpoly_natDegree, Or.inl ⟨hf, hg⟩⟩
  · obtain ⟨T, ha, hu, hd, hf, hg⟩ := exists_triple_of_oriented_endpoints
      B.toLinearMap.charpoly A.toLinearMap.charpoly B.toLinearMap.charpoly_monic
      A.toLinearMap.charpoly_monic hcop.symm hdeg.symm hBuc hAuc hB1 hBm hAm hA1
    exact ⟨T, ha, hu, hd.trans B.toLinearMap.charpoly_natDegree, Or.inr ⟨hf, hg⟩⟩

end HGM.Lorentzian
