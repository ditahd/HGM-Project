import HGM.Lorentzian.RationalCore.Defs
import HGM.Lorentzian.RationalCore.OrbitRecurrence

/-!
# The two-sided orbit of the rational core rotation

Changing the sign of the companion changes only signs of orbit vectors.
Cayley–Hamilton then gives integral generation by the first full block.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial McKeeSmyth

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool) (a : E D)

/-- The actual two-sided orbit lattice in rational companion coordinates. -/
def lattice : Submodule ℤ (E D) :=
  Submodule.span ℤ (Set.range fun k : ℤ => (R D b ^ k) a)

theorem orbit_mem (k : ℤ) : (R D b ^ k) a ∈ lattice D b a :=
  Submodule.subset_span ⟨k, rfl⟩

theorem base_mem : a ∈ lattice D b a := orbit_mem D b a 0

/-- Scaling the exceptional vector scales the entire lattice. -/
theorem lattice_scale (s : ℚ) (hs : s ≠ 0) :
    (lattice D b a).map ((LinearEquiv.smulOfNeZero ℚ (E D) s hs).toLinearMap.restrictScalars ℤ) =
      lattice D b (s • a) := by
  unfold lattice
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext k
  exact ((R D b ^ k).map_smul s a).symm

theorem lattice_zpow_mem (k : ℤ) {x : E D} (hx : x ∈ lattice D b a) :
    (R D b ^ k) x ∈ lattice D b a := by
  have h : lattice D b a ≤
      (lattice D b a).comap ((R D b ^ k).toLinearMap.restrictScalars ℤ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change (R D b ^ k) ((R D b ^ j) a) ∈ lattice D b a
    simpa only [zpow_add, LinearEquiv.mul_apply] using orbit_mem D b a (k + j)
  exact h hx

theorem R_mem_iff (x : E D) : R D b x ∈ lattice D b a ↔ x ∈ lattice D b a := by
  constructor
  · intro hx
    have h := lattice_zpow_mem D b a (-1) hx
    rw [zpow_neg_one] at h
    change (R D b).symm (R D b x) ∈ _ at h
    rwa [LinearEquiv.symm_apply_apply] at h
  · intro hx
    simpa only [zpow_one] using lattice_zpow_mem D b a 1 hx

theorem S_mem_iff (x : E D) : S D b x ∈ lattice D b a ↔ x ∈ lattice D b a := by
  simpa only [R_apply, Submodule.neg_mem_iff] using R_mem_iff D b a x

private theorem orbit_sign (k : ℤ) :
    (R D b ^ k) a = (S D b ^ k) a ∨ (R D b ^ k) a = -(S D b ^ k) a := by
  have hinv (v : E D) : (R D b)⁻¹ v = -((S D b)⁻¹ v) := by
    change (S D b).symm (-v) = -(S D b).symm v
    exact map_neg _ _
  induction k using Int.induction_on with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, R_apply]
    rcases ih with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, map_neg, neg_neg])
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_add,
      zpow_neg_one, zpow_neg_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hinv]
    rcases ih with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h, map_neg, neg_neg])

private theorem signed_span {ι : Type*} (k : ι → ℤ) :
    Submodule.span ℤ (Set.range fun i => (R D b ^ k i) a) =
      Submodule.span ℤ (Set.range fun i => (S D b ^ k i) a) := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨i, rfl⟩
  · dsimp only
    rcases orbit_sign D b a (k i) with h | h
    · rw [h]; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [h]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · dsimp only
    rcases orbit_sign D b a (k i) with h | h
    · rw [← h]; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [← neg_neg ((S D b ^ k i) a), ← h]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)

theorem lattice_eq_unsigned :
    lattice D b a = Submodule.span ℤ (Set.range fun k : ℤ => (S D b ^ k) a) :=
  signed_span D b a id

theorem lattice_eq_initial_S :
    lattice D b a = Submodule.span ℤ (Set.range fun i : Fin D.m => (S D b ^ i.val) a) := by
  rw [lattice_eq_unsigned]
  refine orbit_span_eq _ _ (poly D b) D.m D.hm ?_ ?_ ?_ ?_
  · cases b <;> [exact D.hQd; exact D.hPd]
  · cases b <;> [exact D.hQm; exact D.hPm]
  · cases b <;> [exact Or.inr D.Q_coeff_zero; exact Or.inl D.P_coeff_zero]
  · rw [← S_charpoly]
    exact LinearMap.aeval_self_charpoly _

theorem lattice_eq_initial_R :
    lattice D b a = Submodule.span ℤ (Set.range fun i : Fin D.m => (R D b ^ i.val) a) := by
  rw [lattice_eq_initial_S]
  simpa only [zpow_natCast] using (signed_span D b a (fun i : Fin D.m => i.val)).symm

theorem exceptional_switch (he : ∃ x, x - S D (!b) ((S D b).symm x) = a) :
    ∃ x, x - S D (!(!b)) ((S D (!b)).symm x) = a := by
  obtain ⟨x, hx⟩ := he
  refine ⟨-S D (!b) ((S D b).symm x), ?_⟩
  rw [Bool.not_not, map_neg, LinearEquiv.symm_apply_apply, map_neg,
    LinearEquiv.apply_symm_apply, neg_sub_neg]
  exact hx

theorem normalized_switch {a : E D} {G : LinearMap.BilinForm ℚ (E D)}
    (hG : Normalized (S D b) (S D (!b)) a G) :
    Normalized (S D (!b)) (S D (!(!b))) a G := by
  rw [Bool.not_not]
  exact ⟨hG.symm, hG.pos, hG.inv₁, hG.inv₀, hG.norm⟩

/-- All vectors of square two in the orbit lattice. -/
def roots (G : LinearMap.BilinForm ℚ (E D)) : Set (E D) :=
  {x | x ∈ lattice D b a ∧ G x x = 2}

variable {G : LinearMap.BilinForm ℚ (E D)} (hG : Normalized (S D b) (S D (!b)) a G)

include hG in
theorem R_isometry (x y : E D) : G (R D b x) (R D b y) = G x y := by
  simp only [R_apply, map_neg, LinearMap.neg_apply, neg_neg, hG.inv₀]

include hG in
theorem orbit_norm (k : ℤ) : G ((R D b ^ k) a) ((R D b ^ k) a) = 2 := by
  refine zpow_induction_left (g := R D b) (P := fun A => G (A a) (A a) = 2) hG.norm ?_ ?_ k
  · intro A hA
    rw [LinearEquiv.mul_apply, R_isometry D b a hG, hA]
  · intro A hA
    change G ((R D b).symm (A a)) ((R D b).symm (A a)) = 2
    rw [← R_isometry D b a hG, LinearEquiv.apply_symm_apply, hA]

include hG in
theorem roots_span : Submodule.span ℤ (roots D b a G) = lattice D b a := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) (Submodule.span_mono ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨orbit_mem D b a k, orbit_norm D b a hG k⟩

include hG in
theorem R_normalizes : R D b '' roots D b a G = roots D b a G := by
  have h (x : E D) : R D b x ∈ roots D b a G ↔ x ∈ roots D b a G := by
    simp only [roots, Set.mem_setOf_eq, R_mem_iff, R_isometry D b a hG]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mpr hy
  · obtain ⟨y, rfl⟩ := (R D b).surjective x
    exact fun hx => ⟨y, (h y).mp hx, rfl⟩

theorem neg_normalizes : Neg.neg '' roots D b a G = roots D b a G := by
  have h (x : E D) : -x ∈ roots D b a G ↔ x ∈ roots D b a G := by
    simp only [roots, Set.mem_setOf_eq, Submodule.neg_mem_iff, map_neg, LinearMap.neg_apply, neg_neg]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mpr hy
  · intro hx
    exact ⟨-x, (h x).mpr hx, neg_neg x⟩

end HGM.Lorentzian.RationalCore
