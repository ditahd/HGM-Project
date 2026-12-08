import HGM.Lorentzian.Vertical.Realization
import HGM.Lorentzian.Vertical.OrbitLattice
import HGM.Lorentzian.Vertical.SphereDisplacement
import HGM.Lorentzian.RationalCore.IntegralMoments

/-!
# The orbit lattice and sphere root of the vertical realization

Parts (a) and (c) of the Cusp Quotient Lemma on the restricted vertical space.
Integrality comes from the triple, and fullness and the annihilating polynomial
come from matching moments in dimension at most the degree.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N)

/-- The integer span of the two-sided orbit of the basepoint. -/
abbrev L₀ : Submodule ℤ D.V := VerticalOrbitLattice.orbitLattice D.X D.e

/-- The canonical enlargement adjoining the sphere root. -/
abbrev Lplus : Submodule ℤ D.V := VerticalOrbitLattice.enlargement D.X D.e D.r

theorem e_mem : D.e ∈ D.L₀ := VerticalOrbitLattice.base_mem D.X D.e

theorem e_mem_plus : D.e ∈ D.Lplus := (show D.L₀ ≤ D.Lplus from le_sup_left) D.e_mem

theorem r_mem_plus : D.r ∈ D.Lplus := VerticalOrbitLattice.root_mem D.X D.e D.r

theorem Lplus_eq_of_mem (hr : D.r ∈ D.L₀) : D.Lplus = D.L₀ :=
  VerticalOrbitLattice.enlargement_eq_of_mem hr

variable (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d)

section Integral

variable (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)

include hmom hP hQ in
theorem integral_moments (i : ℕ) : ∃ a : ℤ, D.B D.e ((D.X ^ i) D.e) = (a : ℝ) := by
  rw [D.moments_restrict hmom]
  exact moment_integral T P Q hP hQ i

include hodd hmom hdim hP hQ

/-- Fullness, discreteness, parity, integrality, and preservation by X and J
hold for the original orbit lattice without a sphere-root assumption. -/
theorem orbitLattice_properties : VerticalOrbitLattice.OrbitProperties D.B D.X D.J D.L₀ :=
  VerticalOrbitLattice.orbitLattice_properties D.B D.X D.J D.e D.B_symm.eq
    D.B_nondegenerate.2 D.X_isom D.B_ee (fun x => by rw [J_apply, D.B_symm.eq x])
    (D.orbit_span_int T hodd hmom hdim) (D.integral_moments T hmom P Q hP hQ)

/-- Lemma 10.1(a) on the canonical enlargement. -/
theorem cuspLattice : VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.Lplus := by
  unfold Lplus
  rw [D.r_eq]
  exact VerticalOrbitLattice.cuspLattice D.B D.X D.J D.σ D.Z D.e D.c D.B_symm.eq
    D.B_nondegenerate.2 D.X_isom D.X_c D.B_ee D.B_ce D.B_cc
    (fun x => by rw [J_apply, D.B_symm.eq x])
    (fun x => by rw [← D.r_eq, σ_apply, D.B_symm.eq x]) rfl
    (D.orbit_span_int T hodd hmom hdim) (D.integral_moments T hmom P Q hP hQ)

/-- Lemma 10.1(a) on the original lattice when it contains the sphere root. -/
theorem cuspLattice_of_mem (hr : D.r ∈ D.L₀) :
    VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.L₀ :=
  (D.cuspLattice T hodd hmom hdim P Q hP hQ).of_root_mem hr

end Integral

include hodd hmom hdim

/-- The fixed space on the restricted model is exactly the cusp line. -/
theorem fixed_iff (v : D.V) : D.X v = v ↔ v = D.B v D.e • D.c :=
  VerticalSphereIdentity.fixed_iff D.X D.B D.e D.c D.X_isom D.X_c D.B_ce
    (fun x _ => D.orbit_separates T hodd hmom hdim x)
    (by rw [D.orbit_span T hodd hmom hdim]; trivial) v
    (by rw [D.orbit_span T hodd hmom hdim]; trivial)

variable (P₀ Q₀ : ℤ[X]) (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T)

include h

/-- Vertical endpoint surgery gives integral core polynomials. -/
theorem cuspLattice_of_surgery :
    VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.Lplus := by
  obtain ⟨P, Q, hP, hQ⟩ := surgery_integral h
  exact D.cuspLattice T hodd hmom hdim P Q hP hQ

/-- Lemma 10.1(c) on the full vertical realization. -/
theorem sphere_root_id :
    aeval D.X.toLinearMap ((VerticalSphereIdentity.spherePolynomial Q₀).map (Int.castRingHom ℝ))
      D.e = (2 * (↑(P₀.eval (-1)) : ℝ)) • D.c :=
  VerticalSphereIdentity.sphere_root_id T P₀ Q₀ h hodd D.X D.B D.e D.c D.X_isom
    (D.annihilates T hodd hmom hdim D.e) (D.moments_restrict hmom) D.X_c D.B_ce
    (fun v _ => D.orbit_separates T hodd hmom hdim v)
    (by rw [D.orbit_span T hodd hmom hdim]; trivial)

/-- The derivative at the endpoint is nonzero and determines the squared
length of the translation along the fixed space of the rotation. -/
theorem vertical_fixed_projection :
    Q₀.derivative.eval (-1) ≠ 0 ∧
    ‖VerticalSphereIdentity.fixedProjection D.R D.β‖ ^ 2 =
      -4 * (↑(P₀.eval (-1)) : ℝ) / (↑(Q₀.derivative.eval (-1)) : ℝ) := by
  have hann : aeval (XHatR D.R D.hR D.β).toLinearMap (charpolyX T) (eHatR N) = 0 := by
    rw [charpolyX, map_neg, LinearMap.neg_apply,
      D.annihilates_vertical T hodd hmom hdim (eHatR N) D.S.zero_mem, neg_zero]
  obtain ⟨hne, hn, _⟩ := VerticalSphereIdentity.vertical_fixed_projection D.R D.hR D.β
    T P₀ Q₀ h hodd hann hmom
  exact ⟨hne, (eq_div_iff (Int.cast_ne_zero.mpr hne)).mpr hn⟩

theorem root_eq_of_eval (heval : P₀.eval (-1) = 1) :
    D.r = D.e - aeval D.X.toLinearMap
      ((VerticalSphereIdentity.spherePolynomial Q₀).map (Int.castRingHom ℝ)) D.e := by
  rw [D.sphere_root_id T hodd hmom hdim P₀ Q₀ h, heval, Int.cast_one, mul_one, D.r_eq]

/-- In the unit endpoint case the original orbit lattice already contains the sphere root. -/
theorem root_mem_of_eval (heval : P₀.eval (-1) = 1) : D.r ∈ D.L₀ := by
  rw [D.root_eq_of_eval T hodd hmom hdim P₀ Q₀ h heval]
  exact D.L₀.sub_mem D.e_mem (VerticalOrbitLattice.aeval_mem D.X D.e _)

theorem cuspLattice_of_eval (heval : P₀.eval (-1) = 1) :
    VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z D.L₀ :=
  (D.cuspLattice_of_surgery T hodd hmom hdim P₀ Q₀ h).of_root_mem
    (D.root_mem_of_eval T hodd hmom hdim P₀ Q₀ h heval)

end HGM.Lorentzian.VerticalRealization.Data
