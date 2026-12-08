import HGM.Lorentzian.Vertical.Transfer
import HGM.Lorentzian.Vertical.Thinness
import HGM.Lorentzian.Vertical.Cusp

/-!
# Vertical core and its orbit subspace

Use the actual span of the integral powers of the rotation applied to
`β = a + Ra`. In vertical surgery the eigenvalue −1 of the rotation
cuts the available transverse dimension by at least one.
-/

noncomputable section

namespace HGM.Lorentzian.VerticalRealization

variable {N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The middle subspace in the upper-half-space realization of Theorem 8.2. -/
def rotationSpan (R : E ≃ₗ[ℝ] E) (β : E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun k : ℤ => (R ^ k) β)

private theorem rotationSpan_stable (R : E ≃ₗ[ℝ] E) (β : E) (i : ℤ) {x : E}
    (hx : x ∈ rotationSpan R β) : (R ^ i) x ∈ rotationSpan R β := by
  have hle : rotationSpan R β ≤ (rotationSpan R β).comap (R ^ i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change (R ^ i) ((R ^ k) β) ∈ rotationSpan R β
    rw [← LinearEquiv.mul_apply, ← zpow_add]
    exact Submodule.subset_span ⟨i+k, rfl⟩
  exact hle hx

/-- Vertical coordinates on the prescribed rotation span. -/
def ofCore (R : E ≃ₗ[ℝ] E) (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (a : E) : Data N where
  R := R
  hR := hR
  β := a + R a
  S := rotationSpan R (a + R a)
  hβ := Submodule.subset_span ⟨0, by simp⟩
  hRS _ hu := by simpa using rotationSpan_stable R _ 1 hu
  hRinvS _ hu := by simpa using rotationSpan_stable R _ (-1) hu

private theorem rotationSpan_ne_top (R : E ≃ₗ[ℝ] E)
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (a : E)
    (he : (-R.toLinearMap).charpoly.IsRoot 1) :
    rotationSpan R (a + R a) ≠ ⊤ := by
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr he).exists_hasEigenvector
  have hvR : R v = -v := by
    have hf := hv.apply_eq_smul
    simpa using congrArg Neg.neg hf
  have hp (u : E) : inner ℝ v (u + R u) = 0 := by
    have heq := hR v u
    rw [hvR, inner_neg_left] at heq
    rw [inner_add_right]
    linarith
  have horth : ∀ x ∈ rotationSpan R (a + R a), inner ℝ v x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have hc : (R ^ k) (R a) = R ((R ^ k) a) := by
          rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, (Commute.refl R).zpow_left k]
        change inner ℝ v ((R ^ k) (a + R a)) = 0
        rw [map_add, hc]
        exact hp _
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul t x _ hx => simp [real_inner_smul_right, hx]
  intro ht
  have hz := horth v (by rw [ht]; trivial)
  exact hv.2 (inner_self_eq_zero.mp hz)

open Polynomial

/-- The two characteristic polynomials and the surgery equations alone give
the upper bound required by the vertical moment comparison. -/
theorem ofCore_dim_le {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T)
    (R : E ≃ₗ[ℝ] E) (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (a : E)
    (hQ : (-R.toLinearMap).charpoly = Q₀.map (Int.castRingHom ℝ))
    (S₁ : E →ₗ[ℝ] E) (hP : S₁.charpoly = P₀.map (Int.castRingHom ℝ)) :
    Module.finrank ℝ (ofCore R hR a).S + 2 ≤ T.d := by
  have hz : (-R.toLinearMap).charpoly.IsRoot 1 := by
    have heq := congrArg (eval (1 : ℝ)) h.2
    rw [← hQ] at heq
    simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one] at heq
    change eval 1 _ = 0
    linarith
  have hg := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (rotationSpan_ne_top R hR a hz))
  rw [finrank_top, finrank_euclideanSpace_fin] at hg
  have hd := congrArg natDegree h.1
  rw [← hP, ← C_1, natDegree_mul (monic_X_sub_C (1 : ℝ)).ne_zero
    (LinearMap.charpoly_monic _).ne_zero, natDegree_X_sub_C,
    LinearMap.charpoly_natDegree, finrank_euclideanSpace_fin, T.f_natDegree] at hd
  change Module.finrank ℝ (rotationSpan R (a + R a)) + 2 ≤ T.d
  omega

/-- The cyclic comparison also determines the precise dimension and minimal
polynomial on the restricted space. -/
theorem Data.vertical_orbit_parameters (D : Data N) (T : HGM.Triple)
    (hodd : Odd T.d) (hm : D.Moments T) (hd : Module.finrank ℝ D.S + 2 ≤ T.d) :
    Module.finrank ℝ D.S + 2 = T.d ∧ minpoly ℝ D.X.toLinearMap = charpolyX T := by
  obtain ⟨F, _, _, hX, _⟩ := D.realization T hodd hm hd
  refine ⟨?_, ?_⟩
  · rw [← D.finrank_V, ← F.finrank_eq, T.model_finrank]
  · have hx' : (F.conjAlgEquiv ℝ) T.system.X.toLinearMap = D.X.toLinearMap := by
      apply LinearMap.ext
      intro v
      change F (T.system.X (F.symm v)) = D.X v
      rw [hX, F.apply_symm_apply]
    have hν : T.nu = -1 := hodd.neg_one_pow
    rw [← hx', minpoly.algEquiv_eq, T.model_X_minpoly, HGM.Triple.shiftPolynomial,
      hν, C_neg, C_1, neg_one_mul]
    rfl

variable {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2)

section EvenCore

variable (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) (hodd : Odd T.d)
    (hQ : (-R.toLinearMap).charpoly = Q₀.map (Int.castRingHom ℝ))
    (hP : (reflectedCore R a).charpoly = P₀.map (Int.castRingHom ℝ))

include N ha h hodd hQ hP

/-- Lemma 10.1(a) for the last surgery row, on the actual rotation span.
The input data are the normalized Euclidean reflection pair with the prescribed
spectra. Neither the moment sequence nor the dimension of the span is assumed. -/
theorem even_vertical_lattices :
    let D := ofCore R hR a
    VerticalOrbitLattice.OrbitProperties D.B D.X D.J D.L₀ ∧
    VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.Lplus ∧
    (D.r ∈ D.L₀ → VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.L₀) := by
  let D := ofCore R hR a
  have hm := D.moments_of_surgery h a ha rfl hQ hP
  have hd := ofCore_dim_le h R hR a hQ _ hP
  obtain ⟨P, Q, hp, hq⟩ := surgery_integral h
  have hL := D.cuspLattice T hodd hm hd P Q hp hq
  exact ⟨D.orbitLattice_properties T hodd hm hd P Q hp hq, hL, fun hr => hL.of_root_mem hr⟩

/-- Lemma 10.1(c), including the sign, coefficient and unit endpoint case. -/
theorem even_vertical_sphere :
    let D := ofCore R hR a
    let v := aeval D.X.toLinearMap
      ((VerticalSphereIdentity.spherePolynomial Q₀).map (Int.castRingHom ℝ)) D.e
    v = (2 * (↑(P₀.eval (-1)) : ℝ)) • D.c ∧
    (P₀.eval (-1) = 1 → D.r = D.e - v ∧ D.r ∈ D.L₀ ∧ D.Lplus = D.L₀) := by
  let D := ofCore R hR a
  have hm := D.moments_of_surgery h a ha rfl hQ hP
  have hd := ofCore_dim_le h R hR a hQ _ hP
  refine ⟨D.sphere_root_id T hodd hm hd P₀ Q₀ h, ?_⟩
  intro h1
  have hr := D.root_mem_of_eval T hodd hm hd P₀ Q₀ h h1
  exact ⟨D.root_eq_of_eval T hodd hm hd P₀ Q₀ h h1, hr, D.Lplus_eq_of_mem hr⟩

end EvenCore

section OddCore

variable (h : ClassificationBridge.SurgeryRel P₀ Q₀ .S2 T)
    (hodd : Odd T.d) (hP : (-R.toLinearMap).charpoly = P₀.map (Int.castRingHom ℝ))
    (hQ : (reflectedCore R a).charpoly = Q₀.map (Int.castRingHom ℝ))

include N h hQ in
theorem ofCore_dim_le_S2 : Module.finrank ℝ (ofCore R hR a).S + 2 ≤ T.d := by
  have hg := Submodule.finrank_le (ofCore R hR a).S
  rw [finrank_euclideanSpace_fin] at hg
  have hd := congrArg natDegree h.1
  rw [← hQ, ← C_1, natDegree_mul (pow_ne_zero _ (monic_X_sub_C (1 : ℝ)).ne_zero)
    (LinearMap.charpoly_monic _).ne_zero, natDegree_pow, natDegree_X_sub_C,
    LinearMap.charpoly_natDegree, finrank_euclideanSpace_fin, T.f_natDegree] at hd
  omega

include N ha h hodd hP hQ in
/-- Lemma 10.1(a) for the first surgery row. Here the rotation comes from
the other core polynomial and the ambient dimension is already the degree. -/
theorem odd_vertical_lattices :
    let D := ofCore R hR a
    VerticalOrbitLattice.OrbitProperties D.B D.X D.J D.L₀ ∧
    VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.Lplus ∧
    (D.r ∈ D.L₀ → VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.L₀) := by
  let D := ofCore R hR a
  have hm := D.moments_of_S2 h a ha rfl hP hQ
  have hd := ofCore_dim_le_S2 R hR a h hQ
  obtain ⟨P, Q, hp, hq⟩ := surgery_S2_integral h
  have hL := D.cuspLattice T hodd hm hd P Q hp hq
  exact ⟨D.orbitLattice_properties T hodd hm hd P Q hp hq, hL, fun hr => hL.of_root_mem hr⟩

end OddCore

include ha in
/-- Lemma 10.1(a,b) for either vertical surgery and either allowed lattice.
The image is virtually abelian without any assumption on the ambient
quotient. Only the thinness consequence uses non-virtual-abelianness. -/
theorem cusp_quotient_of_core (hodd : Odd T.d)
    (hcore :
      (ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T ∧
        (-R.toLinearMap).charpoly = Q₀.map (Int.castRingHom ℝ) ∧
        (reflectedCore R a).charpoly = P₀.map (Int.castRingHom ℝ)) ∨
      (ClassificationBridge.SurgeryRel P₀ Q₀ .S2 T ∧
        (-R.toLinearMap).charpoly = P₀.map (Int.castRingHom ℝ) ∧
        (reflectedCore R a).charpoly = Q₀.map (Int.castRingHom ℝ))) :
    let D := ofCore R hR a
    ∀ L : Submodule ℤ D.V, L = D.Lplus ∨ (L = D.L₀ ∧ D.r ∈ D.L₀) →
      ∃ hL : VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z L,
        CuspReflection.IsVirtuallyAbelian
          ((D.verticalGroup L hL).map (QuotientGroup.mk' (D.reflections L))) ∧
        (¬ CuspReflection.IsVirtuallyAbelian (⊤ : Subgroup (D.orthPlus L ⧸ D.reflections L)) →
          ∃ (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
            (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly),
            HGM.CompanionCoordinates.Thin T P Q hP hQ) := by
  intro D L hL
  have hdata : D.Moments T ∧ Module.finrank ℝ D.S + 2 ≤ T.d ∧
      ∃ P Q : ℤ[X], P.map (Int.castRingHom ℝ) = T.p.poly ∧
        Q.map (Int.castRingHom ℝ) = T.q.poly := by
    rcases hcore with ⟨h, hQ, hP⟩ | ⟨h, hP, hQ⟩
    · exact ⟨D.moments_of_surgery h a ha rfl hQ hP, ofCore_dim_le h R hR a hQ _ hP,
        surgery_integral h⟩
    · exact ⟨D.moments_of_S2 h a ha rfl hP hQ, ofCore_dim_le_S2 R hR a h hQ,
        surgery_S2_integral h⟩
  obtain ⟨hm, hd, P, Q, hp, hq⟩ := hdata
  have heq : L = D.Lplus := hL.elim id (fun hh => hh.1.trans (D.Lplus_eq_of_mem hh.2).symm)
  subst L
  have hlat := D.cuspLattice T hodd hm hd P Q hp hq
  refine ⟨hlat, D.reflectionQuotient_virtuallyAbelian _ hlat D.e_mem_plus D.r_mem_plus, ?_⟩
  intro hn
  exact ⟨P, Q, hp, hq, D.thin_of_reflectionQuotient T hodd hm hd P Q hp hq
    _ hlat D.e_mem_plus D.r_mem_plus hn⟩

end HGM.Lorentzian.VerticalRealization
