import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import HGM.Lorentzian.RationalCore.IntegralRealLattice
import Mathlib.Topology.Instances.Matrix

/-!
# Discreteness in the ambient Lorentz model

The two null axes contribute a hyperbolic plane whose standard lattice
generators have pairing one. Evaluation on a finite spanning set then
proves discreteness of lattice-preserving groups in every real matrix basis.
-/

noncomputable section

namespace HGM.Lorentzian.ADE

variable {N : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin N)))

/-- The full Lorentz lattice with null generators `(2,0,0)` and `(0,0,1)`. -/
def hatLattice : Submodule ℤ (HatR N) where
  carrier := {x | (∃ k : ℤ, x.1 = 2 * (k : ℝ)) ∧ x.2.1 ∈ L ∧ (∃ k : ℤ, x.2.2 = (k : ℝ))}
  zero_mem' := ⟨⟨0, by simp⟩, L.zero_mem, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨⟨a, ha⟩, hx, ⟨c, hc⟩⟩ ⟨⟨b, hb⟩, hy, ⟨d, hd⟩⟩
    exact ⟨⟨a + b, by simp [ha, hb, mul_add]⟩, L.add_mem hx hy, ⟨c + d, by simp [hc, hd]⟩⟩
  smul_mem' := by
    rintro n x ⟨⟨a, ha⟩, hx, ⟨c, hc⟩⟩
    refine ⟨⟨n * a, ?_⟩, L.smul_mem n hx, ⟨n * c, ?_⟩⟩
    · simp [ha, zsmul_eq_mul, mul_left_comm]
    · simp [hc, zsmul_eq_mul]

theorem hatLattice_full (hfull : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin N))) = ⊤) :
    Submodule.span ℝ (hatLattice L : Set (HatR N)) = ⊤ := by
  let T := Submodule.span ℝ (hatLattice L : Set (HatR N))
  have hs : (2, 0, 0) ∈ T := Submodule.subset_span ⟨⟨1, by simp⟩, L.zero_mem, ⟨0, by simp⟩⟩
  have ht : (0, 0, 1) ∈ T := Submodule.subset_span ⟨⟨0, by simp⟩, L.zero_mem, ⟨1, by simp⟩⟩
  let mid : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] HatR N :=
    (LinearMap.inr ℝ _ _).comp (LinearMap.inl ℝ _ _)
  have hmid : ⊤ ≤ T.comap mid := by
    rw [← hfull, Submodule.span_le]
    exact fun _ hu => Submodule.subset_span ⟨⟨0, by simp [mid]⟩, hu, ⟨0, by simp [mid]⟩⟩
  apply top_unique
  rintro ⟨s, u, t⟩ -
  have hu : (0, u, 0) ∈ T := hmid (Submodule.mem_top : u ∈ ⊤)
  simpa using T.add_mem (T.add_mem (T.smul_mem (s / 2) hs) hu) (T.smul_mem t ht)

theorem hatLattice_integral (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, inner ℝ x y = k) :
    ∀ x ∈ hatLattice L, ∀ y ∈ hatLattice L, ∃ k : ℤ, Q2R N x y = k := by
  rintro x ⟨⟨a, ha⟩, hx, ⟨c, hc⟩⟩ y ⟨⟨b, hb⟩, hy, ⟨d, hd⟩⟩
  obtain ⟨k, hk⟩ := hint _ hx _ hy
  refine ⟨a * d + c * b - k, ?_⟩
  rw [Q2R_apply, ha, hb, hc, hd, hk]
  push_cast
  ring

theorem hatLattice_discrete (hfull : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin N))) = ⊤)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, inner ℝ x y = k) :
    DiscreteTopology (hatLattice L) := by
  refine VerticalOrbitLattice.discreteTopology_of_integral _ (Q2R N) ?_
    (hatLattice_full L hfull) (hatLattice_integral L hint)
  rintro ⟨s, u, t⟩ h
  have hs : s = 0 := by simpa [Q2R_apply] using h (0, 0, 1)
  have ht : t = 0 := by simpa [Q2R_apply] using h (1, 0, 0)
  have hu : u = 0 := by simpa [Q2R_apply] using h (0, u, 0)
  simp [hs, hu, ht]

/-- A matrix is determined by the images of finitely many lattice vectors. -/
theorem group_discrete_of_full_lattice {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (M : Submodule ℤ V) [DiscreteTopology M]
    (hM : Submodule.span ℝ (M : Set V) = ⊤) (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (hΓ : ∀ g ∈ Γ, ∀ x ∈ M, g x ∈ M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℝ V) :
    DiscreteTopology (Γ.map (HGM.Zariski.matrixOfEquiv B)) := by
  obtain ⟨s, hs, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (M : Set V)
  let toMap := (LinearMap.toMatrix B B).symm
  let G := Γ.map (HGM.Zariski.matrixOfEquiv B)
  have hmem (g : G) (x : s) : toMap g.val.val (x : V) ∈ M := by
    obtain ⟨f, hf, he⟩ := g.property
    rw [← he]
    change (LinearMap.toMatrix B B).symm (LinearMap.toMatrix B B f.toLinearMap) (x : V) ∈ M
    rw [LinearEquiv.symm_apply_apply]
    exact hΓ f hf x (hs x.property)
  let F : G → (s → M) := fun g x => ⟨toMap g.val.val (x : V), hmem g x⟩
  apply DiscreteTopology.of_continuous_injective (f := F)
  · refine continuous_pi fun x => ?_
    let ev : Matrix ι ι ℝ →ₗ[ℝ] V := (LinearMap.applyₗ (x : V)).comp toMap.toLinearMap
    exact (ev.continuous_of_finiteDimensional.comp
      (Units.continuous_val.comp continuous_subtype_val)).subtype_mk _
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    apply toMap.injective
    refine LinearMap.ext_on (hspan.trans hM) ?_
    intro x hx
    exact congrArg Subtype.val (congrFun he ⟨x, hx⟩)

/-- Matrix-coordinate discreteness of groups preserving the extended lattice. -/
theorem hatLattice_group_discrete
    (hfull : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin N))) = ⊤)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, inner ℝ x y = k)
    (Γ : Subgroup (HatR N ≃ₗ[ℝ] HatR N))
    (hΓ : ∀ g ∈ Γ, ∀ x ∈ hatLattice L, g x ∈ hatLattice L)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℝ (HatR N)) :
    DiscreteTopology (Γ.map (HGM.Zariski.matrixOfEquiv B)) := by
  letI := hatLattice_discrete L hfull hint
  exact group_discrete_of_full_lattice _ (hatLattice_full L hfull) Γ hΓ B

end HGM.Lorentzian.ADE
