import HGM.Lorentzian.Vertical.Realization
import HGM.Lorentzian.Vertical.OrbitLattice
import HGM.Core.Model.Lattice

/-!
# Rational pullback of the vertical lattice

Pairing with the orbit basis gives rational coordinates on the state space.
These coordinates are integral on the vertical cusp lattice. Its entire
pullback therefore lies in the rational state space, is finitely generated
over the integers and spans the rational state space.
-/

noncomputable section

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N) (T : HGM.Triple)

/-- The rational states whose geometric realizations belong to the lattice. -/
def pullback (F : T.ModelSpace ≃ₗ[ℝ] D.V) (L : Submodule ℤ D.V) :
    Submodule ℤ T.rationalStates where
  carrier := {a | F a.val ∈ L}
  zero_mem' := by change F 0 ∈ L; rw [map_zero]; exact L.zero_mem
  add_mem' {a b} ha hb := by
    change F (a.val + b.val) ∈ L
    rw [map_add]
    exact L.add_mem ha hb
  smul_mem' n a ha := by
    change F (n • a.val) ∈ L
    rw [map_zsmul]
    exact L.smul_mem n ha

variable (P Q : Polynomial ℤ)
  (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
  (F : T.ModelSpace ≃ₗ[ℝ] D.V) (hB : ∀ u v, D.B (F u) (F v) = T.orthogonalForm u v)
  (he : F T.e = D.e) (hX : ∀ u, F (T.system.X u) = D.X (F u))
  (L : Submodule ℤ D.V) (hL : VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z L)
  (heL : D.e ∈ L)

private def rationalOrbitVector (i : Fin T.d) : T.rationalStates :=
  ⟨orbitBasis T i, by
    intro k
    rw [orbitBasis_apply, T.system_X, T.modelX_pow_apply]
    obtain ⟨z, hz⟩ := T.e_integral P Q hP hQ (k + i.val)
    exact ⟨z, by simpa using hz⟩⟩

include he hX hL heL in
private theorem orbit_mem (i : Fin T.d) : F (orbitBasis T i) ∈ L := by
  rw [orbitBasis_apply]
  induction i.val with
  | zero => simpa [he] using heL
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, hX, hL.preserves_X]
    exact ih

include hP hQ he hX hL heL in
theorem pullback_full : Submodule.span ℚ (D.pullback T F L : Set T.rationalStates) = ⊤ := by
  let b := rationalOrbitVector T P Q hP hQ
  have hli : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp T.rationalStates.subtype
    exact (orbitBasis T).linearIndependent.restrict_scalars' ℚ
  have hdim : Fintype.card (Fin T.d) = Module.finrank ℚ T.rationalStates := by
    rw [Fintype.card_fin, T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real Q).trans hQ)]
  apply top_unique
  rw [← hli.span_eq_top_of_card_eq_finrank' hdim]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact D.orbit_mem T F he hX L hL heL i

private theorem eq_of_pairings {u v : T.ModelSpace}
    (h : ∀ i, T.orthogonalForm u (orbitBasis T i) = T.orthogonalForm v (orbitBasis T i)) :
    u = v := by
  apply sub_eq_zero.mp
  apply (orthogonalForm_nondegenerate T).1
  have heq : T.orthogonalForm u = T.orthogonalForm v := (orbitBasis T).ext h
  intro x
  rw [map_sub, heq, sub_self, LinearMap.zero_apply]

private def pairings : T.rationalStates →ₗ[ℚ] (Fin T.d → ℚ) :=
  LinearMap.pi fun i => (T.integralOrthogonalForm P Q hP hQ).flip
    (rationalOrbitVector T P Q hP hQ i)

private theorem pairings_cast (a : T.rationalStates) (i : Fin T.d) :
    (pairings T P Q hP hQ a i : ℝ) = T.orthogonalForm a (orbitBasis T i) :=
  T.integralOrthogonalForm_cast P Q hP hQ a (rationalOrbitVector T P Q hP hQ i)

private def pairingEquiv : T.rationalStates ≃ₗ[ℚ] (Fin T.d → ℚ) := by
  have hinj : Function.Injective (pairings T P Q hP hQ) := by
    intro a b hab
    apply Subtype.ext
    apply eq_of_pairings T
    intro i
    rw [← pairings_cast T P Q hP hQ, ← pairings_cast T P Q hP hQ, hab]
  have hd : Module.finrank ℚ T.rationalStates = Module.finrank ℚ (Fin T.d → ℚ) := by
    rw [Module.finrank_fin_fun, T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real Q).trans hQ)]
  exact LinearEquiv.ofBijective (pairings T P Q hP hQ)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

include hP hQ hB he hX hL heL in
/-- Every vertical lattice vector comes from a rational recurrence state. -/
theorem pullback_rational {u : T.ModelSpace} (hu : F u ∈ L) : u ∈ T.rationalStates := by
  let E := pairingEquiv T P Q hP hQ
  choose z hz using fun i => hL.integral _ hu _ (D.orbit_mem T F he hX L hL heL i)
  let a := E.symm (fun i => (z i : ℚ))
  have heq : u = a.val := by
    apply eq_of_pairings T
    intro i
    rw [← hB, hz i, ← pairings_cast T P Q hP hQ]
    change (z i : ℝ) = (E (E.symm _) i : ℝ)
    rw [E.apply_symm_apply, Rat.cast_intCast]
  exact heq.symm ▸ a.property

include hP hQ hB he hX hL heL in
/-- The integral pairing coordinates put the pullback inside a finite-rank free
integer lattice. -/
theorem pullback_fg : (D.pullback T F L).FG := by
  let E := pairingEquiv T P Q hP hQ
  apply ((integerCoordinateLattice_fg (Fin T.d)).map (E.symm.restrictScalars ℤ).toLinearMap).of_le
  intro a ha
  refine ⟨E a, ?_, E.symm_apply_apply a⟩
  intro i
  obtain ⟨z, hz⟩ := hL.integral _ ha _ (D.orbit_mem T F he hX L hL heL i)
  refine ⟨z, Rat.cast_injective (α := ℝ) ?_⟩
  change ((z : ℚ) : ℝ) = (pairings T P Q hP hQ a i : ℝ)
  rw [Rat.cast_intCast, pairings_cast, ← hB, hz]

end HGM.Lorentzian.VerticalRealization.Data
