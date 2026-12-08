import HGM.Lorentzian.RationalCore.IntegralRealLattice
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The vertical orbit lattice in the Cusp Quotient Lemma

The lattice is the integer span of the entire two-sided orbit. Adjoining the
sphere root keeps the pairing integral because the cusp pairs to one with
every orbit point. The enlargement equals the original lattice whenever the
root is already in the orbit span.
-/

noncomputable section

namespace HGM.Lorentzian.VerticalOrbitLattice

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two-sided orbit lattice $L_0$. -/
def orbitLattice (X : V ≃ₗ[ℝ] V) (e : V) : Submodule ℤ V :=
  Submodule.span ℤ (Set.range fun i : ℤ => (X ^ i) e)

/-- Adjoin the single root $r$ to $L_0$. -/
def enlargement (X : V ≃ₗ[ℝ] V) (e r : V) : Submodule ℤ V :=
  orbitLattice X e ⊔ Submodule.span ℤ {r}

theorem orbit_mem (X : V ≃ₗ[ℝ] V) (e : V) (i : ℤ) :
    (X ^ i) e ∈ orbitLattice X e :=
  Submodule.subset_span ⟨i, rfl⟩

theorem base_mem (X : V ≃ₗ[ℝ] V) (e : V) : e ∈ orbitLattice X e :=
  orbit_mem X e 0

theorem root_mem (X : V ≃ₗ[ℝ] V) (e r : V) : r ∈ enlargement X e r :=
  (show Submodule.span ℤ {r} ≤ enlargement X e r from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton r))

theorem enlargement_eq_of_mem {X : V ≃ₗ[ℝ] V} {e r : V} (h : r ∈ orbitLattice X e) :
    enlargement X e r = orbitLattice X e :=
  sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))

theorem pow_toLinearMap_apply (X : V ≃ₗ[ℝ] V) (e : V) (n : ℕ) :
    (X.toLinearMap ^ n) e = (X ^ n) e := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]
      rfl

/-- Integer polynomials in the orbit generator act on the basepoint inside $L_0$. -/
theorem aeval_mem (X : V ≃ₗ[ℝ] V) (e : V) (p : Polynomial ℤ) :
    Polynomial.aeval X.toLinearMap (p.map (Int.castRingHom ℝ)) e ∈ orbitLattice X e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.map_add, map_add, LinearMap.add_apply]
      exact (orbitLattice X e).add_mem hp hq
  | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
        pow_toLinearMap_apply, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
      exact (orbitLattice X e).smul_mem a (orbit_mem X e n)

private theorem integral_right (Q : LinearMap.BilinForm ℝ V) (x : V) (s : Set V)
    (h : ∀ y ∈ s, ∃ a : ℤ, Q x y = a) {y : V} (hy : y ∈ Submodule.span ℤ s) :
    ∃ a : ℤ, Q x y = a := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ihy ihz =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨b, hb⟩ := ihz
      exact ⟨a + b, by rw [map_add, ha, hb, Int.cast_add]⟩
  | smul k y _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨k * a, by rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul, ha, Int.cast_mul]⟩

/-- Integral pairings and even norms on generators suffice for the integer span. -/
theorem integral_even_span (Q : LinearMap.BilinForm ℝ V) (s : Set V)
    (hs : ∀ x y, Q x y = Q y x)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ∃ a : ℤ, Q x y = a)
    (he : ∀ x ∈ s, ∃ a : ℤ, Q x x = 2 * a) :
    (∀ x ∈ Submodule.span ℤ s, ∀ y ∈ Submodule.span ℤ s, ∃ a : ℤ, Q x y = a) ∧
    (∀ x ∈ Submodule.span ℤ s, ∃ a : ℤ, Q x x = 2 * a) := by
  have hi' : ∀ x ∈ Submodule.span ℤ s, ∀ y ∈ Submodule.span ℤ s, ∃ a : ℤ, Q x y = a := by
    intro x hx y hy
    refine integral_right Q x s ?_ hy
    intro z hz
    rw [hs x z]
    exact integral_right Q z s (hi z hz) hx
  refine ⟨hi', ?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact he x hx
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨a, ha⟩ := ihx
      obtain ⟨b, hb⟩ := ihy
      obtain ⟨c, hc⟩ := hi' x hx y hy
      refine ⟨a + c + b, ?_⟩
      simp only [map_add, LinearMap.add_apply, hs y x, ha, hb, hc, Int.cast_add]
      ring
  | smul k x _ ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨k * k * a, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, LinearMap.BilinForm.smul_left, map_smul,
        smul_eq_mul, ha, Int.cast_mul, Int.cast_mul]
      ring

theorem isometry_zpow (Q : LinearMap.BilinForm ℝ V) (X : V ≃ₗ[ℝ] V)
    (hX : ∀ x y, Q (X x) (X y) = Q x y) (i : ℤ) (x y : V) :
    Q ((X ^ i) x) ((X ^ i) y) = Q x y := by
  refine zpow_induction_left (g := X) (P := fun A => Q (A x) (A y) = Q x y) rfl ?_ ?_ i
  · intro A hA
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hX, hA]
  · intro A hA
    change Q (X.symm (A x)) (X.symm (A y)) = Q x y
    rw [← hX, X.apply_symm_apply, X.apply_symm_apply, hA]

theorem fixed_zpow (X : V ≃ₗ[ℝ] V) (c : V) (hc : X c = c) (i : ℤ) :
    (X ^ i) c = c := by
  refine zpow_induction_left (g := X) (P := fun A => A c = c) rfl ?_ ?_ i
  · intro A hA
    rw [LinearEquiv.mul_apply, hA, hc]
  · intro A hA
    change X.symm (A c) = c
    rw [hA, X.symm_apply_eq, hc]

/-- For a symmetric form, the nonnegative moments determine every orbit pairing. -/
theorem integral_orbit_pair (Q : LinearMap.BilinForm ℝ V) (X : V ≃ₗ[ℝ] V) (e : V)
    (hs : ∀ x y, Q x y = Q y x) (hX : ∀ x y, Q (X x) (X y) = Q x y)
    (hm : ∀ i : ℕ, ∃ a : ℤ, Q e ((X ^ i) e) = a) (i j : ℤ) :
    ∃ a : ℤ, Q ((X ^ i) e) ((X ^ j) e) = a := by
  have hordered (k l : ℤ) (hle : k ≤ l) :
      ∃ a : ℤ, Q ((X ^ k) e) ((X ^ l) e) = a := by
    let n := (l - k).toNat
    have hl : l = k + (n : ℤ) := by dsimp [n]; omega
    rw [hl, zpow_add, LinearEquiv.mul_apply, isometry_zpow Q X hX, zpow_natCast]
    exact hm n
  rcases le_total i j with h | h
  · exact hordered i j h
  · rw [hs]
    exact hordered j i h

private theorem maps_span (A : V ≃ₗ[ℝ] V) (s : Set V) (L : Submodule ℤ V)
    (h : ∀ x ∈ s, A x ∈ L) {x : V} (hx : x ∈ Submodule.span ℤ s) : A x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact L.add_mem ihx ihy
  | smul k x _ ih => rw [map_zsmul]; exact L.smul_mem k ih

theorem zpow_mem_orbitLattice (X : V ≃ₗ[ℝ] V) (e : V) (i : ℤ)
    {x : V} (hx : x ∈ orbitLattice X e) : (X ^ i) x ∈ orbitLattice X e := by
  refine maps_span (X ^ i) _ _ ?_ hx
  rintro _ ⟨j, rfl⟩
  simpa only [zpow_add, LinearEquiv.mul_apply] using orbit_mem X e (i + j)

private theorem preserves_of_zpow (X : V ≃ₗ[ℝ] V) (L : Submodule ℤ V)
    (h : ∀ i : ℤ, ∀ x ∈ L, (X ^ i) x ∈ L) (x : V) : X x ∈ L ↔ x ∈ L := by
  constructor
  · intro hx
    have h' := h (-1) _ hx
    rw [zpow_neg_one] at h'
    change X.symm (X x) ∈ L at h'
    rwa [X.symm_apply_apply] at h'
  · intro hx
    simpa only [zpow_one] using h 1 x hx

private theorem preserves_of_involutive (A : V ≃ₗ[ℝ] V) (L : Submodule ℤ V)
    (h : ∀ x ∈ L, A x ∈ L) (hinv : ∀ x, A (A x) = x) (x : V) :
    A x ∈ L ↔ x ∈ L :=
  ⟨fun hx => hinv x ▸ h _ hx, h x⟩

private theorem preserves_J (Q : LinearMap.BilinForm ℝ V) (J : V ≃ₗ[ℝ] V)
    (L : Submodule ℤ V) (e : V) (he : e ∈ L) (hee : Q e e = 2)
    (hJ : ∀ x, J x = Q e x • e - x) (hi : ∀ x ∈ L, ∃ a : ℤ, Q e x = a) :
    ∀ x, J x ∈ L ↔ x ∈ L := by
  refine preserves_of_involutive J L ?_ ?_
  · intro x hx
    obtain ⟨a, ha⟩ := hi x hx
    rw [hJ, ha, Int.cast_smul_eq_zsmul]
    exact L.sub_mem (L.smul_mem a he) hx
  · intro x
    rw [hJ, hJ, map_sub, map_smul, smul_eq_mul, hee]
    module

private theorem preserves_S (Q : LinearMap.BilinForm ℝ V) (S : V ≃ₗ[ℝ] V)
    (L : Submodule ℤ V) (r : V) (hr : r ∈ L) (hrr : Q r r = -2)
    (hS : ∀ x, S x = x + Q r x • r) (hi : ∀ x ∈ L, ∃ a : ℤ, Q r x = a) :
    ∀ x, S x ∈ L ↔ x ∈ L := by
  refine preserves_of_involutive S L ?_ ?_
  · intro x hx
    obtain ⟨a, ha⟩ := hi x hx
    rw [hS, ha, Int.cast_smul_eq_zsmul]
    exact L.add_mem hx (L.smul_mem a hr)
  · intro x
    rw [hS, hS, map_add, map_smul, smul_eq_mul, hrr]
    module

theorem sphere_norm (Q : LinearMap.BilinForm ℝ V) (e c : V)
    (hs : ∀ x y, Q x y = Q y x) (hee : Q e e = 2) (hce : Q c e = 1) (hcc : Q c c = 0) :
    Q (e - (2 : ℝ) • c) (e - (2 : ℝ) • c) = -2 := by
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hs e c, hee, hce, hcc]
  ring

theorem sphere_orbit_pair (Q : LinearMap.BilinForm ℝ V) (X : V ≃ₗ[ℝ] V) (e c : V)
    (hX : ∀ x y, Q (X x) (X y) = Q x y) (hc : X c = c) (hce : Q c e = 1) (i : ℤ) :
    Q (e - (2 : ℝ) • c) ((X ^ i) e) = Q e ((X ^ i) e) - 2 := by
  have h := isometry_zpow Q X hX i c e
  rw [fixed_zpow X c hc, hce] at h
  rw [map_sub, LinearMap.sub_apply, LinearMap.BilinForm.smul_left, h, mul_one]

theorem zpow_sphere (X : V ≃ₗ[ℝ] V) (e c : V) (hc : X c = c) (i : ℤ) :
    (X ^ i) (e - (2 : ℝ) • c) = (e - (2 : ℝ) • c) + (X ^ i) e - e := by
  rw [map_sub, map_smul, fixed_zpow X c hc]
  abel

theorem J_sphere (Q : LinearMap.BilinForm ℝ V) (J : V ≃ₗ[ℝ] V) (e c : V)
    (hee : Q e e = 2) (hec : Q e c = 1) (hJ : ∀ x, J x = Q e x • e - x) :
    J (e - (2 : ℝ) • c) = -(e - (2 : ℝ) • c) := by
  rw [hJ, map_sub, map_smul, smul_eq_mul, hee, hec, mul_one, sub_self, zero_smul, zero_sub]

private theorem enlargement_eq_span (X : V ≃ₗ[ℝ] V) (e r : V) :
    enlargement X e r = Submodule.span ℤ ((Set.range fun i : ℤ => (X ^ i) e) ∪ {r}) :=
  (Submodule.span_union _ _).symm

theorem zpow_mem_enlargement (X : V ≃ₗ[ℝ] V) (e c : V) (hc : X c = c) (i : ℤ)
    {x : V} (hx : x ∈ enlargement X e (e - (2 : ℝ) • c)) :
    (X ^ i) x ∈ enlargement X e (e - (2 : ℝ) • c) := by
  let r := e - (2 : ℝ) • c
  let L := enlargement X e r
  have hle : orbitLattice X e ≤ L := le_sup_left
  rw [enlargement_eq_span] at hx
  refine maps_span (X ^ i) _ L ?_ hx
  rintro _ (⟨j, rfl⟩ | rfl)
  · exact hle (zpow_mem_orbitLattice X e i (orbit_mem X e j))
  · rw [zpow_sphere X e c hc]
    exact L.sub_mem (L.add_mem (root_mem X e r) (hle (orbit_mem X e i))) (hle (base_mem X e))

private theorem full_of_orbit (X : V ≃ₗ[ℝ] V) (e : V) (L : Submodule ℤ V)
    (hle : orbitLattice X e ≤ L)
    (hfull : Submodule.span ℝ (Set.range fun i : ℤ => (X ^ i) e) = ⊤) :
    Submodule.span ℝ (L : Set V) = ⊤ := by
  apply top_unique
  rw [← hfull]
  exact Submodule.span_mono (fun _ hx => hle (Submodule.subset_span hx))

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Full even integral lattice invariant under the two monodromy generators. -/
structure OrbitProperties (Q : LinearMap.BilinForm ℝ V) (X J : V ≃ₗ[ℝ] V)
    (L : Submodule ℤ V) : Prop where
  full : Submodule.span ℝ (L : Set V) = ⊤
  discrete : DiscreteTopology L
  integral : ∀ x ∈ L, ∀ y ∈ L, ∃ a : ℤ, Q x y = a
  even : ∀ x ∈ L, ∃ a : ℤ, Q x x = 2 * a
  preserves_X : ∀ x, X x ∈ L ↔ x ∈ L
  preserves_J : ∀ x, J x ∈ L ↔ x ∈ L

theorem OrbitProperties.isZLattice {Q : LinearMap.BilinForm ℝ V} {X J : V ≃ₗ[ℝ] V}
    {L : Submodule ℤ V} (h : OrbitProperties Q X J L) :
    letI := h.discrete
    IsZLattice ℝ L := by
  letI := h.discrete
  exact ⟨h.full⟩

/-- Invariance under the sphere reflection $S$ and the cusp symmetry $Z$ as well. -/
structure CuspLattice (Q : LinearMap.BilinForm ℝ V) (X J S Z : V ≃ₗ[ℝ] V)
    (L : Submodule ℤ V) : Prop extends OrbitProperties Q X J L where
  preserves_S : ∀ x, S x ∈ L ↔ x ∈ L
  preserves_Z : ∀ x, Z x ∈ L ↔ x ∈ L

variable [FiniteDimensional ℝ V]

/-- The original orbit lattice is full, even, integral and invariant under $X,J$
independently of the sphere-root criterion. -/
theorem orbitLattice_properties (Q : LinearMap.BilinForm ℝ V) (X J : V ≃ₗ[ℝ] V) (e : V)
    (hs : ∀ x y, Q x y = Q y x) (hn : ∀ x, (∀ y, Q y x = 0) → x = 0)
    (hX : ∀ x y, Q (X x) (X y) = Q x y) (hee : Q e e = 2)
    (hJ : ∀ x, J x = Q e x • e - x)
    (hfull : Submodule.span ℝ (Set.range fun i : ℤ => (X ^ i) e) = ⊤)
    (hm : ∀ i : ℕ, ∃ a : ℤ, Q e ((X ^ i) e) = a) :
    OrbitProperties Q X J (orbitLattice X e) := by
  let L := orbitLattice X e
  have hf := full_of_orbit X e L le_rfl hfull
  obtain ⟨hi, he⟩ := integral_even_span Q (Set.range fun i : ℤ => (X ^ i) e) hs
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact integral_orbit_pair Q X e hs hX hm i j)
    (by
      rintro _ ⟨i, rfl⟩
      exact ⟨1, by simp [isometry_zpow Q X hX, hee]⟩)
  exact ⟨hf, discreteTopology_of_integral L Q hn hf hi, hi, he,
    preserves_of_zpow X L (fun i _ hx => zpow_mem_orbitLattice X e i hx),
    preserves_J Q J L e (base_mem X e) hee hJ (hi _ (base_mem X e))⟩

/-- Lemma 10.1(a). The canonical enlargement is a full even integral lattice
preserved by all four vertical symmetries. -/
theorem cuspLattice (Q : LinearMap.BilinForm ℝ V) (X J S Z : V ≃ₗ[ℝ] V) (e c : V)
    (hs : ∀ x y, Q x y = Q y x) (hn : ∀ x, (∀ y, Q y x = 0) → x = 0)
    (hX : ∀ x y, Q (X x) (X y) = Q x y) (hc : X c = c)
    (hee : Q e e = 2) (hce : Q c e = 1) (hcc : Q c c = 0)
    (hJ : ∀ x, J x = Q e x • e - x)
    (hS : ∀ x, S x = x + Q (e - (2 : ℝ) • c) x • (e - (2 : ℝ) • c))
    (hZ : Z = J * S)
    (hfull : Submodule.span ℝ (Set.range fun i : ℤ => (X ^ i) e) = ⊤)
    (hm : ∀ i : ℕ, ∃ a : ℤ, Q e ((X ^ i) e) = a) :
    CuspLattice Q X J S Z (enlargement X e (e - (2 : ℝ) • c)) := by
  let r := e - (2 : ℝ) • c
  let L := enlargement X e r
  have hle : orbitLattice X e ≤ L := le_sup_left
  have he : e ∈ L := hle (base_mem X e)
  have hr : r ∈ L := root_mem X e r
  have hf := full_of_orbit X e L hle hfull
  have hrr : Q r r = -2 := sphere_norm Q e c hs hee hce hcc
  have hri (i : ℤ) : ∃ a : ℤ, Q r ((X ^ i) e) = a := by
    obtain ⟨a, ha⟩ := integral_orbit_pair Q X e hs hX hm 0 i
    change Q e ((X ^ i) e) = a at ha
    refine ⟨a - 2, ?_⟩
    dsimp only [r]
    rw [sphere_orbit_pair Q X e c hX hc hce, ha, Int.cast_sub, Int.cast_ofNat]
  have hie : (∀ x ∈ L, ∀ y ∈ L, ∃ a : ℤ, Q x y = a) ∧
      (∀ x ∈ L, ∃ a : ℤ, Q x x = 2 * a) := by
    unfold L
    rw [enlargement_eq_span]
    apply integral_even_span Q _ hs
    · rintro _ (⟨i, rfl⟩ | rfl) _ (⟨j, rfl⟩ | rfl)
      · exact integral_orbit_pair Q X e hs hX hm i j
      · rw [hs]
        exact hri i
      · exact hri j
      · exact ⟨-2, by simp [hrr]⟩
    · rintro _ (⟨i, rfl⟩ | rfl)
      · exact ⟨1, by simp [isometry_zpow Q X hX, hee]⟩
      · exact ⟨-1, by simp [hrr]⟩
  have hj := preserves_J Q J L e he hee hJ (hie.1 _ he)
  have hσ := preserves_S Q S L r hr hrr hS (hie.1 _ hr)
  refine ⟨⟨hf, discreteTopology_of_integral L Q hn hf hie.1, hie.1, hie.2,
    preserves_of_zpow X L (fun i _ hx => zpow_mem_enlargement X e c hc i hx), hj⟩, hσ, ?_⟩
  intro x
  rw [hZ, LinearEquiv.mul_apply]
  exact (hj _).trans (hσ x)

omit [FiniteDimensional ℝ V] in
/-- When the root already lies in $L_0$, all four symmetries preserve $L_0$. -/
theorem CuspLattice.of_root_mem {Q : LinearMap.BilinForm ℝ V} {X J S Z : V ≃ₗ[ℝ] V}
    {e r : V} (h : CuspLattice Q X J S Z (enlargement X e r)) (hr : r ∈ orbitLattice X e) :
    CuspLattice Q X J S Z (orbitLattice X e) :=
  enlargement_eq_of_mem hr ▸ h

end HGM.Lorentzian.VerticalOrbitLattice
