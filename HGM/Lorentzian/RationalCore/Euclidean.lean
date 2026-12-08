import HGM.Lorentzian.RationalCore.EuclideanBasis
import HGM.Lorentzian.RationalCore.EuclideanDefs
import HGM.Lorentzian.RationalCore.Orbit

/-!
# Extending a normalized companion pair to Euclidean space

The rational embedding sends a basis to a real basis with the same Gram matrix.
In these bases the operator matrices agree entrywise under the scalar inclusion.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial McKeeSmyth Module

variable {P Q : ℤ[X]} (D : InterlacingData P Q)

private abbrev Space := EuclideanSpace ℝ (Fin D.m)

variable (e : Basis (Fin D.m) ℚ (E D)) (f : Basis (Fin D.m) ℝ (Space D))

private def embed : E D →ₗ[ℚ] Space D := e.constr ℚ f

private lemma embed_basis (i : Fin D.m) : embed D e f (e i) = f i :=
  e.constr_basis ℚ f i

private lemma embed_spanning : Submodule.span ℝ (Set.range (embed D e f)) = ⊤ := by
  apply top_unique
  rw [← f.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, embed_basis D e f i⟩

private lemma dual_eq (L : Space D →ₗ[ℝ] ℝ) (K : E D →ₗ[ℚ] ℚ)
    (h : ∀ i, L (f i) = (K (e i) : ℝ)) (x : E D) :
    L (embed D e f x) = (K x : ℝ) := by
  have heq : (L.restrictScalars ℚ).comp (embed D e f) =
      (Algebra.linearMap ℚ ℝ).comp K := by
    apply e.ext
    intro i
    change L (embed D e f (e i)) = (K (e i) : ℝ)
    rw [embed_basis, h]
  exact DFunLike.congr_fun heq x

private lemma embed_pairing (G : LinearMap.BilinForm ℚ (E D))
    (hg : ∀ i j, inner ℝ (f i) (f j) = (G (e i) (e j) : ℝ)) (x y : E D) :
    inner ℝ (embed D e f x) (embed D e f y) = (G x y : ℝ) := by
  apply dual_eq D e f (innerₗ (Space D) (embed D e f x)) (G x) _ y
  intro j
  exact dual_eq D e f ((innerₗ (Space D)).flip (f j)) (G.flip (e j)) (fun i => hg i j) x

private lemma charpoly_of_intertwining (b : Bool) (T : Module.End ℝ (Space D))
    (ht : ∀ x, embed D e f (S D b x) = T (embed D e f x)) :
    T.charpoly = (poly D b).map (Int.castRingHom ℝ) := by
  have hm : LinearMap.toMatrix f f T =
      (LinearMap.toMatrix e e (S D b).toLinearMap).map (algebraMap ℚ ℝ) := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    rw [← embed_basis D e f j, ← ht]
    apply dual_eq D e f (f.coord i) (e.coord i) _ (S D b (e j))
    intro k
    by_cases h : k = i <;> simp [Basis.coord_apply, h]
  rw [← T.charpoly_toMatrix f, hm, Matrix.charpoly_map, LinearMap.charpoly_toMatrix,
    S_charpoly, Polynomial.map_map]
  congr 1

private lemma nonempty_euclidean_of_basis (b : Bool) (a : E D) (G : LinearMap.BilinForm ℚ (E D))
    (hg : ∀ i j, inner ℝ (f i) (f j) = (G (e i) (e j) : ℝ))
    (h : Normalized (S D b) (S D (!b)) a G)
    (href : ∀ x, S D (!b) ((S D b).symm x) = x - G a x • a) :
    Nonempty (Euclidean D b a G) := by
  let p := embed D e f
  have hb (i : Fin D.m) : p (e i) = f i := embed_basis D e f i
  have hp (x y : E D) : inner ℝ (p x) (p y) = (G x y : ℝ) := embed_pairing D e f G hg x y
  have hinj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    have hz : (0 : ℝ) < (G x x : ℝ) := Rat.cast_pos.mpr (h.pos x hn)
    rw [← hp, hx, inner_zero_left] at hz
    exact lt_irrefl _ hz
  let T : Module.End ℝ (Space D) := f.constr ℝ (fun i => -p (S D b (e i)))
  have ht (x : E D) : T (p x) = -p (S D b x) := by
    have heq : (T.restrictScalars ℚ).comp p = -(p.comp (S D b).toLinearMap) := by
      apply e.ext
      intro i
      change T (p (e i)) = -p (S D b (e i))
      rw [hb]
      exact f.constr_basis ℝ _ i
    exact DFunLike.congr_fun heq x
  have hiso (x y : Space D) : inner ℝ (T x) (T y) = inner ℝ x y := by
    have heq : LinearMap.BilinForm.comp (innerₗ (Space D)) T T = innerₗ (Space D) := by
      apply LinearMap.BilinForm.ext_basis f
      intro i j
      change inner ℝ (T (f i)) (T (f j)) = inner ℝ (f i) (f j)
      rw [← hb i, ← hb j, ht, ht, inner_neg_neg, hp, hp, h.inv₀]
    exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y
  have hti : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hiso, hx, inner_zero_left]
  let R := LinearEquiv.ofInjectiveEndo T hti
  have h₀ (x : E D) : p (S D b x) = -R (p x) := by
    change p (S D b x) = -T (p x)
    rw [ht, neg_neg]
  have h₁ (x : E D) : p (S D (!b) x) = reflectedCore R (p a) (p x) := by
    have hh := href (S D b x)
    rw [LinearEquiv.symm_apply_apply] at hh
    rw [hh, map_sub, map_smul, reflectedCore_apply, ← h₀, hp, Rat.cast_smul_eq_qsmul]
  refine ⟨⟨p, hinj, embed_spanning D e f, hp, R, hiso, ?_, h₀, h₁,
    charpoly_of_intertwining D e f b (-R.toLinearMap) h₀,
    charpoly_of_intertwining D e f (!b) (reflectedCore R (p a)) h₁⟩⟩
  rw [hp, h.norm]
  norm_num

/-- The real realization of the specified normalized rational form and its two
marked companions. The embedding has real span equal to the entire space. -/
def euclidean (b : Bool) (a : E D) (G : LinearMap.BilinForm ℚ (E D))
    (h : Normalized (S D b) (S D (!b)) a G)
    (href : ∀ x, S D (!b) ((S D b).symm x) = x - G a x • a) :
    Euclidean D b a G :=
  Classical.choice (by
    obtain ⟨e, f, hg⟩ := exists_basis_gram D G h.symm h.pos
    exact nonempty_euclidean_of_basis D e f b a G hg h href)

open HGM.Companion in
/-- Cyclicity of the exceptional vector for the rational rotation passes to
the Euclidean rotation because the embedding spans the real space. -/
theorem Euclidean.cyclic {D : InterlacingData P Q} {b : Bool}
    {a : E D} {G : LinearMap.BilinForm ℚ (E D)} (C : Euclidean D b a G)
    (hc : Cyclic (-(S D b).toLinearMap) a) : Cyclic C.R.toLinearMap (C.emb a) := by
  let U := cyclicSpan C.R.toLinearMap (C.emb a)
  have htop : (U.restrictScalars ℚ).comap C.emb = ⊤ := by
    apply eq_top_of_cyclic hc
    · intro x hx
      change C.emb (-(S D b x)) ∈ U
      rw [map_neg, C.map₀, neg_neg]
      exact cyclicSpan_invariant C.R.toLinearMap (C.emb a) _ hx
    · exact self_mem_cyclicSpan C.R.toLinearMap (C.emb a)
  change U = ⊤
  apply top_unique
  rw [← C.spanning]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  change x ∈ (U.restrictScalars ℚ).comap C.emb
  rw [htop]
  exact Submodule.mem_top

variable {D} {b : Bool} {a : E D} {G : LinearMap.BilinForm ℚ (E D)} (C : Euclidean D b a G)

/-- Both forward and inverse powers agree on the rational core. -/
theorem Euclidean.map_rotation_zpow (k : ℤ) (x : E D) :
    C.emb ((RationalCore.R D b ^ k) x) = (C.R ^ k) (C.emb x) := by
  have hr (v : E D) : C.emb (RationalCore.R D b v) = C.R (C.emb v) := by
    rw [R_apply, map_neg, C.map₀, neg_neg]
  have hi (v : E D) : C.emb ((RationalCore.R D b)⁻¹ v) = C.R⁻¹ (C.emb v) := by
    apply C.R.injective
    rw [← hr]
    change C.emb (RationalCore.R D b ((RationalCore.R D b).symm v)) = C.R (C.R.symm (C.emb v))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, hr, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_add,
      zpow_neg_one, zpow_neg_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hi, ih]

/-- The rational orbit lattice maps onto the Euclidean orbit lattice. -/
theorem Euclidean.map_lattice :
    (lattice D b a).map (C.emb.restrictScalars ℤ) =
      Submodule.span ℤ (Set.range fun k : ℤ => (C.R ^ k) (C.emb a)) := by
  unfold lattice
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext k
  exact C.map_rotation_zpow k a

end HGM.Lorentzian.RationalCore
