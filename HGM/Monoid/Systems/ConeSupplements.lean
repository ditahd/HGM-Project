import HGM.Monoid.Main
import HGM.Monoid.Systems.IteratesOrbit
import HGM.Monoid.Systems.PositivityEven
import HGM.Monoid.Products.LiftCone
import HGM.Core.Reversible.ConeCertificates
import HGM.Core.Model.Lorentz
import HGM.Core.Model.LorentzIndex
import HGM.Core.Blocks.Basic

/-! # Monoid cone supplements (Sections 3 and 5 of Part I)

Complements the existing positivity, cone-certificate, and signature modules with
exact Lean statements matching the printed Part I manuscript:

1. **Theorem 3.2 (`thm:odd-cones`)**: maximal observable cone
   `𝒪 = {v | ∀ g ∈ S.signedGroup, 0 ≤ S.c (g v)}`, two-sided sandwich
   `ℛ ⊆ K ⊆ 𝒪` for every invariant cone `K`, and equivalence between `S.PositiveOdd`,
   `ℛ ≤ 𝒪`, and existence of an invariant cone, together with the `d = 1` case `(1, 1, 1)`.
2. **Definition 3.9, Lemma 3.10, and Theorem 3.11 (`thm:finite-cones`)**:
   nonclosed convex finite-order certificates (`RawEvenFiniteCert`, `RawOddFiniteCert`),
   automatic sign propagation (Lemma 3.10), closure bridges to `EvenFiniteOrder` / `OddFiniteOrder`,
   and the minimal odd finite-order cone `C₀ = cl cone 𝒞_m` decomposing `ℛ = ∑_{k < m} X^k C₀`.
3. **Manuscript orbit wrappers (`FromOrbit`)**: `finite_certificate_from_paper`,
   `base_triple_thin_families_from_manuscript`, and `finite_order_products_from_manuscript` assuming only the
   single-antiperiod orbit observation condition of Definition 3.9(a).
4. **Lemma 5.3 & dimension `1` boundary**: arbitrary normalized-cone `-E`-invariance
   (`normalized_cone_reverser_clause`) and `(1, 1, 1)` non-Lorentzian `d = 1` boundary
   (`elementary_not_lorentzian`, `elementary_is_not_a_block`).
-/

noncomputable section

open Set Polynomial HGM HGM.ConeSystems HGM.OddOrbitCone HGM.FinitePhaseOrbit
open scoped Pointwise Topology BigOperators

namespace HGM.Monoid.ConeSupplements

/-! ### 1. Odd-dimensional maximal observable cone & Theorem 3.2 (`thm:odd-cones`) -/

section OddMaximalCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (S : HGM.RankOneSystem V)

/-- The maximal observable cone `𝒪 = {v | ∀ g ∈ S.signedGroup, 0 ≤ S.c (g v)}`. -/
def maximalObservableCone : PointedCone ℝ V where
  carrier := {v : V | ∀ g ∈ S.signedGroup, 0 ≤ S.c (g v)}
  zero_mem' := fun g _ => by simp
  add_mem' := fun {u v} hu hv g hg => by
    rw [map_add, map_add]
    exact add_nonneg (hu g hg) (hv g hg)
  smul_mem' := fun a {v} hv g hg => by
    change 0 ≤ S.c (g ((a : ℝ) • v))
    rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg a.property (hv g hg)

theorem mem_maximalObservableCone {v : V} :
    v ∈ maximalObservableCone S ↔ ∀ g ∈ S.signedGroup, 0 ≤ S.c (g v) := Iff.rfl

theorem maximalObservableCone_isClosed [FiniteDimensional ℝ V] :
    IsClosed (maximalObservableCone S : Set V) := by
  have heq : (maximalObservableCone S : Set V) =
      ⋂ g ∈ S.signedGroup, ((fun v : V => S.c (g v)) ⁻¹' Set.Ici 0) := by
    ext v
    simp [mem_maximalObservableCone]
  rw [heq]
  refine isClosed_biInter fun g _ => isClosed_Ici.preimage ?_
  let f : V →ₗ[ℝ] ℝ := S.c.comp g.toLinearMap
  exact f.continuous_of_finiteDimensional

theorem maximalObservableCone_X_mem {v : V} (hv : v ∈ maximalObservableCone S) :
    S.X v ∈ maximalObservableCone S := by
  intro g hg
  have hmul : g * S.X ∈ S.signedGroup := S.signedGroup.mul_mem hg S.X_mem_signedGroup
  simpa only [LinearEquiv.mul_apply] using hv (g * S.X) hmul

theorem maximalObservableCone_X_image :
    S.X '' (maximalObservableCone S : Set V) = maximalObservableCone S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact maximalObservableCone_X_mem S hv
  · intro v hv
    refine ⟨S.X.symm v, ?_, S.X.apply_symm_apply v⟩
    intro g hg
    have hmul : g * S.X⁻¹ ∈ S.signedGroup :=
      S.signedGroup.mul_mem hg (S.signedGroup.inv_mem S.X_mem_signedGroup)
    have hinv : (g * S.X⁻¹) v = g (S.X.symm v) := rfl
    simpa only [hinv] using hv (g * S.X⁻¹) hmul

theorem maximalObservableCone_reflection_mem {v : V} (hv : v ∈ maximalObservableCone S) :
    S.signedReflection v ∈ maximalObservableCone S := by
  intro g hg
  have hmul : g * S.signedReflection ∈ S.signedGroup :=
    S.signedGroup.mul_mem hg S.signedReflection_mem_signedGroup
  simpa only [LinearEquiv.mul_apply] using hv (g * S.signedReflection) hmul

theorem maximalObservableCone_reflection_image :
    S.signedReflection '' (maximalObservableCone S : Set V) = maximalObservableCone S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact maximalObservableCone_reflection_mem S hv
  · intro v hv
    refine ⟨S.signedReflection.symm v, ?_, S.signedReflection.apply_symm_apply v⟩
    intro g hg
    have hmul : g * S.signedReflection⁻¹ ∈ S.signedGroup :=
      S.signedGroup.mul_mem hg (S.signedGroup.inv_mem S.signedReflection_mem_signedGroup)
    have hinv : (g * S.signedReflection⁻¹) v = g (S.signedReflection.symm v) := rfl
    simpa only [hinv] using hv (g * S.signedReflection⁻¹) hmul

theorem maximalObservableCone_negativeReverser_mem (hν : S.ν = -1) {v : V}
    (hv : v ∈ maximalObservableCone S) :
    S.negativeReverser v ∈ maximalObservableCone S := by
  intro g hg
  let gConj : V ≃ₗ[ℝ] V := S.negativeReverser * g * S.negativeReverser⁻¹
  have hgConj : gConj ∈ S.signedGroup := S.negativeReverser_normalizes hν g hg
  let g' : V ≃ₗ[ℝ] V := S.X⁻¹ * gConj
  have hg' : g' ∈ S.signedGroup :=
    S.signedGroup.mul_mem (S.signedGroup.inv_mem S.X_mem_signedGroup) hgConj
  have hid : S.c (g (S.negativeReverser v)) = S.c (g' v) := by
    have hEinv : S.negativeReverser (S.negativeReverser (g (S.negativeReverser v))) =
        g (S.negativeReverser v) := S.negativeReverser_involutive _
    have hcomm : S.negativeReverser (g (S.negativeReverser v)) = gConj v := by
      change S.negativeReverser (g (S.negativeReverser v)) =
        S.negativeReverser (g (S.negativeReverser⁻¹ v))
      have hsymm : S.negativeReverser⁻¹ v = S.negativeReverser v := by
        change S.negativeReverser.symm v = S.negativeReverser v
        rw [S.negativeReverser_symm]
      rw [hsymm]
    have hneg : S.c (g (S.negativeReverser v)) =
        S.c (S.negativeReverser (gConj v)) := by
      rw [← hcomm, hEinv]
    have hcneg : S.c (S.negativeReverser (gConj v)) = S.h (gConj v) := by
      change S.c (-(S.E (gConj v))) = S.h (gConj v)
      rw [map_neg, S.h_eq_neg_c_E]
    rw [hneg, hcneg, S.h_apply]
    rfl
  rw [hid]
  exact hv g' hg'

theorem maximalObservableCone_negativeReverser_image (hν : S.ν = -1) :
    S.negativeReverser '' (maximalObservableCone S : Set V) = maximalObservableCone S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact maximalObservableCone_negativeReverser_mem S hν hv
  · intro v hv
    refine ⟨S.negativeReverser v, maximalObservableCone_negativeReverser_mem S hν hv,
      S.negativeReverser_involutive v⟩

theorem maximalObservableCone_c_nonneg {v : V} (hv : v ∈ maximalObservableCone S) :
    0 ≤ S.c v := by
  simpa using hv 1 S.signedGroup.one_mem

theorem maximalObservableCone_h_nonneg {v : V} (hv : v ∈ maximalObservableCone S) :
    0 ≤ S.h v := by
  rw [S.h_apply]
  exact hv S.X⁻¹ (S.signedGroup.inv_mem S.X_mem_signedGroup)

theorem maximalObservableCone_salient (hsep : S.ObservationSeparates) :
    HGM.ConeSystems.Salient (maximalObservableCone S : Set V) := by
  intro v hv hneg
  apply hsep v
  intro n
  have hmem : S.X ^ n ∈ S.signedGroup := S.signedGroup.zpow_mem S.X_mem_signedGroup n
  have h1 : 0 ≤ S.c ((S.X ^ n) v) := hv (S.X ^ n) hmem
  have h2 : 0 ≤ S.c ((S.X ^ n) (-v)) := hneg (S.X ^ n) hmem
  rw [map_neg, map_neg] at h2
  linarith

/-- Manuscript Definition 3.1(b) / Definition 4.4: an odd-dimensional invariant cone in `V`. -/
structure IsOddInvariantCone (K : PointedCone ℝ V) : Prop where
  closed : IsClosed (K : Set V)
  salient : HGM.ConeSystems.Salient (K : Set V)
  interior_nonempty : (interior (K : Set V)).Nonempty
  seed_mem : S.e ∈ K
  X_image_eq : S.X '' (K : Set V) = K
  reflection_image_eq : S.signedReflection '' (K : Set V) = K
  negativeReverser_image_eq : S.negativeReverser '' (K : Set V) = K
  c_nonneg : ∀ v ∈ K, 0 ≤ S.c v
  h_nonneg : ∀ v ∈ K, 0 ≤ S.h v

theorem IsOddInvariantCone.signedGroup_mem {K : PointedCone ℝ V}
    (hK : IsOddInvariantCone S K) {g : V ≃ₗ[ℝ] V} (hg : g ∈ S.signedGroup)
    {v : V} (hv : v ∈ K) : g v ∈ K := by
  let H : Subgroup (V ≃ₗ[ℝ] V) :=
    { carrier := {L | L '' (K : Set V) = K}
      mul_mem' := fun {a b} ha hb => by
        change (a * b) '' (K : Set V) = K
        have himg : ((a * b : V ≃ₗ[ℝ] V) '' (K : Set V)) = a '' (b '' (K : Set V)) := by
          ext x
          simp [LinearEquiv.mul_apply]
        rw [himg, hb, ha]
      one_mem' := Set.image_id _
      inv_mem' := fun {a} ha => by
        apply Set.Subset.antisymm
        · rintro _ ⟨u, hu, rfl⟩
          have hu' : u ∈ a '' (K : Set V) := ha.symm ▸ hu
          rcases hu' with ⟨w, hw, rfl⟩
          simpa using hw
        · intro u hu
          refine ⟨a u, ha ▸ Set.mem_image_of_mem a hu, a.symm_apply_apply u⟩ }
  have hle : S.signedGroup ≤ H := by
    change Subgroup.closure _ ≤ H
    rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hK.X_image_eq
    · rw [Set.mem_singleton_iff.mp hx]
      exact hK.reflection_image_eq
  have heq : g '' (K : Set V) = K := hle hg
  change g v ∈ (K : Set V)
  rw [← heq]
  exact Set.mem_image_of_mem g hv

/-- Two-sided cone sandwich of Theorem 3.2: every invariant cone `K` satisfies `ℛ ⊆ K ⊆ 𝒪`. -/
theorem odd_invariantCone_sandwich [FiniteDimensional ℝ V] {K : PointedCone ℝ V}
    (hK : IsOddInvariantCone S K) :
    S.oddOrbitCone ≤ K ∧ K ≤ maximalObservableCone S := by
  refine ⟨?_, ?_⟩
  · apply closedHull_minimal hK.closed
    rintro _ ⟨g, hg, rfl⟩
    exact hK.signedGroup_mem S hg hK.seed_mem
  · intro v hv g hg
    exact hK.c_nonneg _ (hK.signedGroup_mem S hg hv)

theorem oddOrbitCone_isOddInvariantCone [FiniteDimensional ℝ V] (hν : S.ν = -1)
    (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates)
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    IsOddInvariantCone S S.oddOrbitCone where
  closed := S.oddOrbitCone_closed
  salient := S.oddOrbitCone_salient hpos hsep
  interior_nonempty := S.oddOrbitCone_interior_nonempty hcyc
  seed_mem := S.e_mem_oddOrbitCone
  X_image_eq := S.oddOrbitCone_X_image
  reflection_image_eq := S.oddOrbitCone_reflection_image
  negativeReverser_image_eq := S.oddOrbitCone_negativeReverser_image hν
  c_nonneg := S.c_nonneg_oddOrbitCone hpos
  h_nonneg := S.h_nonneg_oddOrbitCone hpos

theorem maximalObservableCone_isOddInvariantCone [FiniteDimensional ℝ V] (hν : S.ν = -1)
    (hpos : S.PositiveOdd) (hsep : S.ObservationSeparates)
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    IsOddInvariantCone S (maximalObservableCone S) :=
  have hle : S.oddOrbitCone ≤ maximalObservableCone S := by
    apply closedHull_minimal (maximalObservableCone_isClosed S)
    rintro _ ⟨g, hg, rfl⟩ g' hg'
    exact hpos (g' * g) (S.signedGroup.mul_mem hg' hg)
  { closed := maximalObservableCone_isClosed S
    salient := maximalObservableCone_salient S hsep
    interior_nonempty :=
      (S.oddOrbitCone_interior_nonempty hcyc).mono (interior_mono hle)
    seed_mem := fun g hg => hpos g hg
    X_image_eq := maximalObservableCone_X_image S
    reflection_image_eq := maximalObservableCone_reflection_image S
    negativeReverser_image_eq := maximalObservableCone_negativeReverser_image S hν
    c_nonneg := fun _ hv => maximalObservableCone_c_nonneg S hv
    h_nonneg := fun _ hv => maximalObservableCone_h_nonneg S hv }

/-- **Theorem 3.2 (`thm:odd-cones`)**: equivalence of odd positivity, `ℛ ≤ 𝒪`, and existence
of an invariant cone `K` (plus invariant cones `ℛ`, `𝒪` and sandwich `ℛ ≤ K ≤ 𝒪`). -/
theorem odd_positive_tfae [FiniteDimensional ℝ V] (hν : S.ν = -1) (hsep : S.ObservationSeparates)
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    List.TFAE
      [ S.PositiveOdd
      , S.oddOrbitCone ≤ maximalObservableCone S
      , ∃ K : PointedCone ℝ V, IsOddInvariantCone S K ] := by
  tfae_have 1 → 2 := fun hpos => by
    apply closedHull_minimal (maximalObservableCone_isClosed S)
    rintro _ ⟨g, hg, rfl⟩ g' hg'
    exact hpos (g' * g) (S.signedGroup.mul_mem hg' hg)
  tfae_have 2 → 3 := fun hle => by
    have hpos : S.PositiveOdd := hle S.e_mem_oddOrbitCone
    exact ⟨S.oddOrbitCone, oddOrbitCone_isOddInvariantCone S hν hpos hsep hcyc⟩
  tfae_have 3 → 1 := by
    rintro ⟨K, hK⟩ g hg
    exact (odd_invariantCone_sandwich S hK).2 hK.seed_mem g hg
  tfae_finish

/-- For `d = 1`, `(1, 1, 1)` admits an invariant cone `ℛ = Triple.elementary.system.oddOrbitCone`. -/
theorem elementary_oddInvariantCone :
    IsOddInvariantCone HGM.Triple.elementary.system
      HGM.Triple.elementary.system.oddOrbitCone := by
  have hsep : HGM.Triple.elementary.system.ObservationSeparates := by
    intro v hv
    have hinv : v ∈ HGM.Triple.elementary.system.invisible :=
      (HGM.Triple.elementary.system.mem_invisible v).mpr hv
    rw [HGM.Triple.elementary.system_observable] at hinv
    simpa using hinv
  exact oddOrbitCone_isOddInvariantCone HGM.Triple.elementary.system
    (HGM.Triple.elementary.system_sign_odd (by decide : Odd HGM.Triple.elementary.d))
    HGM.LiftCone.elementary_positive hsep
    (by
      have hpow : ∀ (n : ℕ) (w : HGM.Triple.elementary.ModelSpace),
          (HGM.Triple.elementary.system.A ^ n) w =
            (HGM.Triple.elementary.system.A.toLinearMap ^ n) w := by
        intro n
        induction n with
        | zero => intro w; rfl
        | succ n ih => intro w; simp [pow_succ, ih]
      have hcyc : Submodule.span ℝ (Set.range fun n : ℕ =>
          (HGM.Triple.elementary.system.A.toLinearMap ^ n) HGM.Triple.elementary.e) = ⊤ :=
        HGM.Triple.elementary.model_cyclic_A_B.1
      change Submodule.span ℝ (Set.range fun n : ℕ =>
        (HGM.Triple.elementary.system.A ^ n) HGM.Triple.elementary.system.e) = ⊤
      simpa only [Triple.system_e, hpow _ HGM.Triple.elementary.e] using hcyc)

end OddMaximalCone

/-! ### 2. Finite-order certificates without closedness, Lemma 3.10, Theorem 3.11 -/

section FiniteOrderCones

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (S : HGM.RankOneSystem V)

private theorem le_pow_apply (L : V ≃ₗ[ℝ] V) (k : ℕ) (v : V) :
    (L.toLinearMap ^ k) v = (L ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]
    rfl

private theorem X_pow_X_symm_pow (X : V ≃ₗ[ℝ] V) (j : ℕ) (w : V) :
    (X.toLinearMap ^ j) ((X.symm ^ j) w) = w := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ, LinearEquiv.mul_apply]
    change X ((X.toLinearMap ^ j) ((X.symm ^ j) (X.symm w))) = w
    rw [ih, X.apply_symm_apply]

private theorem E_X_pow_E (j : ℕ) (w : V) :
    S.E ((S.X.toLinearMap ^ j) (S.E w)) = (S.X.symm ^ j) w := by
  induction j with
  | zero => simp [S.E_involutive w]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change S.E (S.X ((S.X.toLinearMap ^ j) (S.E w))) = _
    rw [S.E_X, ih, pow_succ', LinearEquiv.mul_apply]

private theorem E_X_pow_self (j : ℕ) (w : V) :
    S.E ((S.X.toLinearMap ^ j) w) = (S.X.symm ^ j) (S.E w) := by
  simpa only [S.E_involutive w] using E_X_pow_E S j (S.E w)

private theorem X_symm_pow_sub_of_anti {n k : ℕ}
    (hanti : S.X.toLinearMap ^ n = -LinearMap.id) (hkn : k ≤ n) (v : V) :
    (S.X.symm ^ (n - k)) v = -((S.X.toLinearMap ^ k) v) := by
  have h1 := congrArg (S.X.toLinearMap ^ k) (X_pow_X_symm_pow S.X (n - k) v)
  rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hkn, hanti] at h1
  have hneg : (-LinearMap.id : V →ₗ[ℝ] V) ((S.X.symm ^ (n - k)) v) = -((S.X.symm ^ (n - k)) v) := rfl
  rw [hneg] at h1
  rw [← h1, neg_neg]

private theorem X_symm_pow_sub_of_period {m k : ℕ}
    (hper : S.X.toLinearMap ^ m = LinearMap.id) (hkm : k ≤ m) (v : V) :
    (S.X.symm ^ (m - k)) v = (S.X.toLinearMap ^ k) v := by
  have h1 := congrArg (S.X.toLinearMap ^ k) (X_pow_X_symm_pow S.X (m - k) v)
  rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hkm, hper] at h1
  exact h1

/-- Manuscript Definition 3.9(a) without pre-requiring closedness or nonempty interior. -/
structure RawEvenFiniteCert (n : ℕ) where
  antiperiod_pos : 0 < n
  antiperiod : S.X.toLinearMap ^ n = -LinearMap.id
  least_antiperiod : ∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → n ≤ k
  C : PointedCone ℝ V
  seed : S.e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ S.c v
  phi_C : ∀ v ∈ C, 0 ≤ S.φ v
  negU_X_C : ∀ k, 0 < k → k < n → ∀ v ∈ C, -(S.U ((S.X.toLinearMap ^ k) v)) ∈ C
  negU_X_E_C : ∀ k, 0 < k → k < n → ∀ v ∈ C, -(S.U ((S.X.toLinearMap ^ k) (S.E v))) ∈ C

namespace RawEvenFiniteCert

variable {S} {n : ℕ} (R : RawEvenFiniteCert S n)

/-- Lemma 3.10: `UC ⊆ C` for any even finite-order cone certificate. -/
theorem U_mem {v : V} (hv : v ∈ R.C) : S.U v ∈ R.C := by
  rw [S.U_apply]
  exact R.C.add_mem hv (R.C.smul_mem (R.phi_C v hv) R.seed)

/-- Lemma 3.10: `h ≥ 0` on `X^k C` (`0 < k < n`). -/
theorem h_X_pow_nonneg {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {v : V} (hv : v ∈ R.C) :
    0 ≤ S.h ((S.X.toLinearMap ^ k) v) := by
  have hret := R.c_C _ (R.negU_X_C k hk0 hkn v hv)
  simpa only [map_neg, S.c_U, neg_neg] using hret

/-- Lemma 3.10: `h ≥ 0` on `X^k E C` (`0 < k < n`). -/
theorem h_X_pow_E_nonneg {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {v : V} (hv : v ∈ R.C) :
    0 ≤ S.h ((S.X.toLinearMap ^ k) (S.E v)) := by
  have hret := R.c_C _ (R.negU_X_E_C k hk0 hkn v hv)
  simpa only [map_neg, S.c_U, neg_neg] using hret

/-- Lemma 3.10: `c ≥ 0` on `X^k C` (`0 < k < n`). -/
theorem c_X_pow_nonneg {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {v : V} (hv : v ∈ R.C) :
    0 ≤ S.c ((S.X.toLinearMap ^ k) v) := by
  have hret := R.h_X_pow_E_nonneg (by omega) (by omega : n - k < n) hv
  rw [S.h_eq_neg_c_E, E_X_pow_E, X_symm_pow_sub_of_anti S R.antiperiod hkn.le,
    map_neg, neg_neg] at hret
  exact hret

/-- Lemma 3.10: `c ≥ 0` on `X^k E C` (`0 < k < n`). -/
theorem c_X_pow_E_nonneg {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {v : V} (hv : v ∈ R.C) :
    0 ≤ S.c ((S.X.toLinearMap ^ k) (S.E v)) := by
  have hret := R.h_X_pow_nonneg (by omega) (by omega : n - k < n) hv
  rw [S.h_eq_neg_c_E, E_X_pow_self, X_symm_pow_sub_of_anti S R.antiperiod hkn.le,
    map_neg, neg_neg] at hret
  exact hret

/-- Lemma 3.10: `c, h ≥ 0` on `Y_k = X^k(C ∪ EC)` for `0 < k < n`. -/
theorem c_h_evenPhase_nonneg {k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {w : V} (hw : w ∈ evenPhase S.X.toLinearMap S.E.toLinearMap (R.C : Set V) k) :
    0 ≤ S.c w ∧ 0 ≤ S.h w := by
  rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨R.c_X_pow_nonneg hk0 hkn hv, R.h_X_pow_nonneg hk0 hkn hv⟩
  · exact ⟨R.c_X_pow_E_nonneg hk0 hkn hv, R.h_X_pow_E_nonneg hk0 hkn hv⟩

/-- Theorem 3.11(a): taking the closure of a `RawEvenFiniteCert` produces a proper
`EvenFiniteOrder` certificate (when `2 ≤ n` and `(A, e)` is cyclic; properness = closed +
salient + solid under forward observability). -/
def toEvenPhased [FiniteDimensional ℝ V] (hn2 : 2 ≤ n)
    (hcyc : Submodule.span ℝ (Set.range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ n where
  antiperiod_pos := R.antiperiod_pos
  antiperiod := R.antiperiod
  least_antiperiod := R.least_antiperiod
  C := R.C.closure
  closed_C := isClosed_closure
  interior_C := by
    apply cone_interior_nonempty R.C.closure
    rw [eq_top_iff, ← hcyc]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hmem : ∀ m : ℕ, (S.A.toLinearMap ^ m) S.e ∈ R.C := by
      intro m
      induction m with
      | zero => simpa using R.seed
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply]
        change -(S.U (S.X ((S.A.toLinearMap ^ m) S.e))) ∈ R.C
        simpa only [pow_one] using R.negU_X_C 1 (by omega) (by omega) _ ih
    exact Submodule.subset_span (subset_closure (hmem k))
  seed := subset_closure R.seed
  c_C := fun v hv => by
    have hsub : (R.C.closure : Set V) ⊆ S.c ⁻¹' Set.Ici 0 :=
      closure_minimal (fun u hu => R.c_C u hu) (isClosed_Ici.preimage S.c.continuous_of_finiteDimensional)
    exact hsub hv
  phi_C := fun v hv => by
    have hsub : (R.C.closure : Set V) ⊆ S.φ ⁻¹' Set.Ici 0 :=
      closure_minimal (fun u hu => R.phi_C u hu) (isClosed_Ici.preimage S.φ.continuous_of_finiteDimensional)
    exact hsub hv
  c_Y := by
    rintro k hk0 hkn _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · let f : V →ₗ[ℝ] ℝ := S.c.comp (S.X.toLinearMap ^ k)
      have hsub : (R.C.closure : Set V) ⊆ f ⁻¹' Set.Ici 0 :=
        closure_minimal (fun u hu => R.c_X_pow_nonneg hk0 hkn hu)
          (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
      exact hsub hv
    · let f : V →ₗ[ℝ] ℝ := S.c.comp ((S.X.toLinearMap ^ k).comp S.E.toLinearMap)
      have hsub : (R.C.closure : Set V) ⊆ f ⁻¹' Set.Ici 0 :=
        closure_minimal (fun u hu => R.c_X_pow_E_nonneg hk0 hkn hu)
          (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
      exact hsub hv
  h_Y := by
    rintro k hk0 hkn _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · let f : V →ₗ[ℝ] ℝ := S.h.comp (S.X.toLinearMap ^ k)
      have hsub : (R.C.closure : Set V) ⊆ f ⁻¹' Set.Ici 0 :=
        closure_minimal (fun u hu => R.h_X_pow_nonneg hk0 hkn hu)
          (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
      exact hsub hv
    · let f : V →ₗ[ℝ] ℝ := S.h.comp ((S.X.toLinearMap ^ k).comp S.E.toLinearMap)
      have hsub : (R.C.closure : Set V) ⊆ f ⁻¹' Set.Ici 0 :=
        closure_minimal (fun u hu => R.h_X_pow_E_nonneg hk0 hkn hu)
          (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
      exact hsub hv
  U_C := fun v hv => by
    have hcont : Continuous S.U.toLinearMap := S.U.toLinearMap.continuous_of_finiteDimensional
    have hsub : S.U.toLinearMap '' (R.C.closure : Set V) ⊆ R.C.closure := by
      refine (image_closure_subset_closure_image hcont).trans (closure_mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact R.U_mem hu
    exact hsub ⟨v, hv, rfl⟩
  negU_Y := by
    rintro k hk0 hkn _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · let T : V →ₗ[ℝ] V := -(S.U.toLinearMap.comp (S.X.toLinearMap ^ k))
      have hsub : T '' (R.C.closure : Set V) ⊆ R.C.closure := by
        refine (image_closure_subset_closure_image T.continuous_of_finiteDimensional).trans
          (closure_mono ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact R.negU_X_C k hk0 hkn u hu
      exact hsub ⟨v, hv, rfl⟩
    · let T : V →ₗ[ℝ] V := -(S.U.toLinearMap.comp ((S.X.toLinearMap ^ k).comp S.E.toLinearMap))
      have hsub : T '' (R.C.closure : Set V) ⊆ R.C.closure := by
        refine (image_closure_subset_closure_image T.continuous_of_finiteDimensional).trans
          (closure_mono ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact R.negU_X_E_C k hk0 hkn u hu
      exact hsub ⟨v, hv, rfl⟩

/-- Theorem 3.11(a): the closed cone `(R.toEvenPhased ...).C` is salient under forward
observability. -/
theorem closure_salient [FiniteDimensional ℝ V] (hn2 : 2 ≤ n)
    (hcyc : Submodule.span ℝ (Set.range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤)
    (hsep : ∀ v, (∀ k : ℕ, S.c ((S.X.toLinearMap ^ k) v) = 0) → v = 0) :
    Salient (R.C.closure : Set V) := by
  let P := R.toEvenPhased hn2 hcyc
  intro v hv hneg
  apply hsep v
  intro k
  have hk_pow : ∀ m : ℕ, ∃ s ∈ ({1, -1} : Set ℝ), ∃ j : ℕ, j < n ∧
      (S.X.toLinearMap ^ m) v = s • (S.X.toLinearMap ^ j) v := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hmn : m < n
      · exact ⟨1, Or.inl rfl, m, hmn, by simp⟩
      · have hle : n ≤ m := Nat.le_of_not_lt hmn
        obtain ⟨s, hs, j, hjn, hid⟩ := ih (m - n) (Nat.sub_lt_of_pos_le R.antiperiod_pos hle)
        refine ⟨-s, ?_, j, hjn, ?_⟩
        · rcases hs with rfl | rfl <;> simp
        · rw [show m = (m - n) + n by omega, pow_add, Module.End.mul_apply, R.antiperiod]
          simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg, hid, neg_smul]
  obtain ⟨s, hs, j, hjn, hid⟩ := hk_pow k
  have hcj : S.c ((S.X.toLinearMap ^ j) v) = 0 := by
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : 0 ≤ S.c v := P.c_C v hv
      have h2 : 0 ≤ S.c (-v) := P.c_C (-v) hneg
      rw [map_neg] at h2
      simpa using (by linarith : S.c v = 0)
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have h1 : 0 ≤ S.c ((S.X.toLinearMap ^ j) v) :=
        P.c_Y j hj_pos hjn _ (Or.inl ⟨v, hv, rfl⟩)
      have h2 : 0 ≤ S.c ((S.X.toLinearMap ^ j) (-v)) :=
        P.c_Y j hj_pos hjn _ (Or.inl ⟨-v, hneg, rfl⟩)
      rw [map_neg, map_neg] at h2
      linarith
  rw [hid, map_smul, smul_eq_mul, hcj, mul_zero]

end RawEvenFiniteCert

/-- Manuscript Definition 3.9(b) without pre-requiring closedness or `c_Y, h_Y`
(since `-E C = C` and `-U X^k C ⊆ C` automatically imply `c_Y, h_Y`!). -/
structure RawOddFiniteCert (d m : ℕ) where
  dimension_at_least_three : 3 ≤ d
  dimension_odd : Odd d
  period_pos : 0 < m
  period : S.X.toLinearMap ^ m = LinearMap.id
  least_period : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k
  C : PointedCone ℝ V
  seed : S.e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ S.c v
  h_C : ∀ v ∈ C, 0 ≤ S.h v
  negE_C_eq : (fun v => -(S.E v)) '' (C : Set V) = C
  negU_Y : ∀ k, 0 < k → k < m → ∀ v ∈ C, -(S.U ((S.X.toLinearMap ^ k) v)) ∈ C

namespace RawOddFiniteCert

variable {S} {d m : ℕ} (R : RawOddFiniteCert S d m)

/-- Automatic sign propagation in odd finite-order certificates: `h ≥ 0` on `X^k C`. -/
theorem h_X_pow_nonneg {k : ℕ} (hk0 : 0 < k) (hkm : k < m) {v : V} (hv : v ∈ R.C) :
    0 ≤ S.h ((S.X.toLinearMap ^ k) v) := by
  have hret := R.c_C _ (R.negU_Y k hk0 hkm v hv)
  simpa only [map_neg, S.c_U, neg_neg] using hret

/-- Automatic sign propagation in odd finite-order certificates: `c ≥ 0` on `X^k C`. -/
theorem c_X_pow_nonneg {k : ℕ} (hk0 : 0 < k) (hkm : k < m) {v : V} (hv : v ∈ R.C) :
    0 ≤ S.c ((S.X.toLinearMap ^ k) v) := by
  have hEv : -(S.E v) ∈ R.C := by
    have him : -(S.E v) ∈ (fun w => -(S.E w)) '' (R.C : Set V) := Set.mem_image_of_mem _ hv
    rw [R.negE_C_eq] at him
    exact him
  have hret := R.h_X_pow_nonneg (by omega) (by omega : m - k < m) hEv
  rw [S.h_eq_neg_c_E, E_X_pow_self, map_neg, S.E_involutive,
    X_symm_pow_sub_of_period S R.period hkm.le, map_neg, map_neg, neg_neg] at hret
  exact hret

/-- Theorem 3.11(b): taking closure converts a nonclosed convex `RawOddFiniteCert`
into a closed `OddFiniteOrder` certificate. -/
def toOddPhased [FiniteDimensional ℝ V] :
    OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m where
  dimension_at_least_three := R.dimension_at_least_three
  dimension_odd := R.dimension_odd
  period_pos := R.period_pos
  period := R.period
  least_period := R.least_period
  C := R.C.closure
  closed_C := isClosed_closure
  seed := subset_closure R.seed
  c_C := fun v hv => by
    have hsub : (R.C.closure : Set V) ⊆ S.c ⁻¹' Set.Ici 0 :=
      closure_minimal (fun u hu => R.c_C u hu) (isClosed_Ici.preimage S.c.continuous_of_finiteDimensional)
    exact hsub hv
  h_C := fun v hv => by
    have hsub : (R.C.closure : Set V) ⊆ S.h ⁻¹' Set.Ici 0 :=
      closure_minimal (fun u hu => R.h_C u hu) (isClosed_Ici.preimage S.h.continuous_of_finiteDimensional)
    exact hsub hv
  negE_C_eq := by
    have himg : S.negativeReverser '' (R.C.closure : Set V) = (R.C.closure : Set V) := by
      change S.negativeReverser.toContinuousLinearEquiv.toHomeomorph '' closure (R.C : Set V) = _
      rw [Homeomorph.image_closure]
      have hset : S.negativeReverser.toContinuousLinearEquiv.toHomeomorph '' (R.C : Set V) =
          (R.C : Set V) := R.negE_C_eq
      rw [hset]
      rfl
    exact himg
  c_Y := by
    rintro k hk0 hkm _ ⟨v, hv, rfl⟩
    let f : V →ₗ[ℝ] ℝ := S.c.comp (S.X.toLinearMap ^ k)
    have hsub : (R.C.closure : Set V) ⊆ f ⁻¹' Set.Ici 0 :=
      closure_minimal (fun u hu => R.c_X_pow_nonneg hk0 hkm hu)
        (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
    exact hsub hv
  h_Y := by
    rintro k hk0 hkm _ ⟨v, hv, rfl⟩
    let f : V →ₗ[ℝ] ℝ := S.h.comp (S.X.toLinearMap ^ k)
    have hsub : (R.C.closure : Set V) ⊆ f ⁻¹' Set.Ici 0 :=
      closure_minimal (fun u hu => R.h_X_pow_nonneg hk0 hkm hu)
        (isClosed_Ici.preimage f.continuous_of_finiteDimensional)
    exact hsub hv
  negU_Y := by
    rintro k hk0 hkm _ ⟨v, hv, rfl⟩
    let T : V →ₗ[ℝ] V := -(S.U.toLinearMap.comp (S.X.toLinearMap ^ k))
    have hsub : T '' (R.C.closure : Set V) ⊆ R.C.closure := by
      refine (image_closure_subset_closure_image T.continuous_of_finiteDimensional).trans
        (closure_mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact R.negU_Y k hk0 hkm u hu
    exact hsub ⟨v, hv, rfl⟩

end RawOddFiniteCert

/-- The minimal odd finite-order cone `C₀ = cl cone 𝒞_m` (`ReturnState S.X S.U S.e m`). -/
def minimalOddFiniteCone (m : ℕ) : PointedCone ℝ V :=
  closedHull {v | ReturnState S.X S.U.toLinearMap S.e m v}

/-- The return orbit is already stable under the additional generator −E. -/
theorem returnState_negativeReverser (hν : S.ν = -1) {m : ℕ} (_hm : 0 < m)
    (hp : S.X.toLinearMap ^ m = LinearMap.id) {v : V}
    (hv : ReturnState S.X S.U.toLinearMap S.e m v) :
    ReturnState S.X S.U.toLinearMap S.e m (S.negativeReverser v) := by
  induction hv with
  | seed => simpa only [S.negativeReverser_e hν] using ReturnState.seed
  | @ret v k hk0 hkm _ ih =>
    have hsub : (S.X.symm ^ k) (S.E v) = (S.X ^ (m - k)) (S.E v) := by
      rw [show (S.X.symm ^ k) = S.X.symm ^ (m - (m - k)) by congr 1; omega]
      rw [X_symm_pow_sub_of_period S hp (by omega : m - k ≤ m)]
      exact le_pow_apply S.X (m - k) (S.E v)
    have heq : S.negativeReverser (-S.U.toLinearMap ((S.X ^ k) v)) =
        -S.U.toLinearMap ((S.X ^ (m - k)) (S.negativeReverser v)) := by
      change -S.E (-S.U ((S.X ^ k) v)) = -S.U ((S.X ^ (m - k)) (-S.E v))
      rw [map_neg, neg_neg, S.E_U_commute_of_odd hν, ← le_pow_apply S.X k v,
        E_X_pow_self, map_neg, map_neg, neg_neg, hsub]
    rw [heq]
    exact ReturnState.ret (m - k) (by omega) (by omega) ih

private theorem returnState_mem_oddOrbitCone {m : ℕ}
    {v : V} (hv : ReturnState S.X S.U.toLinearMap S.e m v) :
    v ∈ S.oddOrbitCone := by
  apply orbit_subset_groupCone
  induction hv with
  | seed => exact ⟨1, S.signedGroup.one_mem, rfl⟩
  | @ret v k _ _ _ ih =>
    rcases ih with ⟨g, hg, rfl⟩
    refine ⟨S.signedReflection * S.X ^ k * g, ?_, ?_⟩
    · exact S.signedGroup.mul_mem
        (S.signedGroup.mul_mem S.signedReflection_mem_signedGroup
          (S.signedGroup.pow_mem S.X_mem_signedGroup k)) hg
    · simp only [LinearEquiv.mul_apply, LinearEquiv.pow_apply]
      rfl

/-- **Theorem 3.11(b)**: when `S.PositiveOdd`, `S.ObservationSeparates`, and `X^m = I`, the
minimal odd finite-order cone `C₀ = minimalOddFiniteCone S m` is an `OddFiniteOrder` certificate and
decomposes the minimal invariant cone as `ℛ = ∑_{k < m} X^k C₀`. -/
def minimalOddFiniteCone_oddPhased [FiniteDimensional ℝ V] (hν : S.ν = -1) (hpos : S.PositiveOdd)
    {d m : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hm : 0 < m)
    (hp : S.X.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k) :
    OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m where
  dimension_at_least_three := hd
  dimension_odd := hodd
  period_pos := hm
  period := hp
  least_period := hleast
  C := minimalOddFiniteCone S m
  closed_C := closedHull_isClosed _
  seed := subset_closedHull ReturnState.seed
  c_C := fun v hv => by
    have hle : minimalOddFiniteCone S m ≤ S.oddOrbitCone :=
      closedHull_minimal S.oddOrbitCone_closed fun _ h => returnState_mem_oddOrbitCone S h
    exact S.c_nonneg_oddOrbitCone hpos v (hle hv)
  h_C := fun v hv => by
    have hle : minimalOddFiniteCone S m ≤ S.oddOrbitCone :=
      closedHull_minimal S.oddOrbitCone_closed fun _ h => returnState_mem_oddOrbitCone S h
    exact S.h_nonneg_oddOrbitCone hpos v (hle hv)
  negE_C_eq := by
    let E' : V →ₗ[ℝ] V := S.negativeReverser.toLinearMap
    have himg1 : E' '' (minimalOddFiniteCone S m : Set V) ⊆ minimalOddFiniteCone S m := by
      rintro _ ⟨v, hv, rfl⟩
      exact closedHull_transition E' E'.continuous_of_finiteDimensional (fun u hu =>
        returnState_negativeReverser S hν hm hp hu) v hv
    apply Set.Subset.antisymm
    · exact himg1
    · intro v hv
      refine ⟨E' v, himg1 ⟨v, hv, rfl⟩, S.negativeReverser_involutive v⟩
  c_Y := by
    rintro k _ _ _ ⟨v, hv, rfl⟩
    have hle : minimalOddFiniteCone S m ≤ S.oddOrbitCone :=
      closedHull_minimal S.oddOrbitCone_closed fun _ h => returnState_mem_oddOrbitCone S h
    have hx : (S.X.toLinearMap ^ k) v ∈ S.oddOrbitCone := by
      have hk := S.oddOrbitCone_group_invariant (S.X ^ k)
        (S.signedGroup.pow_mem S.X_mem_signedGroup k) v (hle hv)
      simpa only [← le_pow_apply] using hk
    exact S.c_nonneg_oddOrbitCone hpos _ hx
  h_Y := by
    rintro k _ _ _ ⟨v, hv, rfl⟩
    have hle : minimalOddFiniteCone S m ≤ S.oddOrbitCone :=
      closedHull_minimal S.oddOrbitCone_closed fun _ h => returnState_mem_oddOrbitCone S h
    have hx : (S.X.toLinearMap ^ k) v ∈ S.oddOrbitCone := by
      have hk := S.oddOrbitCone_group_invariant (S.X ^ k)
        (S.signedGroup.pow_mem S.X_mem_signedGroup k) v (hle hv)
      simpa only [← le_pow_apply] using hk
    exact S.h_nonneg_oddOrbitCone hpos _ hx
  negU_Y := by
    rintro k hk0 hkm _ ⟨v, hv, rfl⟩
    let T : V →ₗ[ℝ] V := -(S.U.toLinearMap.comp (S.X.toLinearMap ^ k))
    have hsub : T '' (minimalOddFiniteCone S m : Set V) ⊆ minimalOddFiniteCone S m := by
      rintro _ ⟨u, hu, rfl⟩
      exact closedHull_transition T T.continuous_of_finiteDimensional (fun w hw => by
        change -(S.U ((S.X.toLinearMap ^ k) w)) ∈ {v | ReturnState S.X S.U.toLinearMap S.e m v}
        rw [le_pow_apply]
        exact ReturnState.ret k hk0 hkm hw) u hu
    exact hsub ⟨v, hv, rfl⟩

theorem oddOrbitCone_eq_sup_minimalOddFiniteCone [FiniteDimensional ℝ V]
    (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hsep : S.ObservationSeparates) {m : ℕ} (hm : 0 < m)
    (hp : S.X.toLinearMap ^ m = LinearMap.id) :
    S.oddOrbitCone =
      (Finset.range m).sup fun k => (minimalOddFiniteCone S m).map (S.X.toLinearMap ^ k) := by
  let summand : ℕ → PointedCone ℝ V := fun k =>
    (minimalOddFiniteCone S m).map (S.X.toLinearMap ^ k)
  let R : PointedCone ℝ V := (Finset.range m).sup summand
  have hC0_le : minimalOddFiniteCone S m ≤ S.oddOrbitCone :=
    closedHull_minimal S.oddOrbitCone_closed fun _ h => returnState_mem_oddOrbitCone S h
  have hle_R : ∀ k ∈ Finset.range m, summand k ≤ S.oddOrbitCone := by
    rintro k _ _ ⟨v, hv, rfl⟩
    have hx := S.oddOrbitCone_group_invariant (S.X ^ k)
      (S.signedGroup.pow_mem S.X_mem_signedGroup k) v (hC0_le hv)
    simpa only [← le_pow_apply] using hx
  have hR_le : R ≤ S.oddOrbitCone := Finset.sup_le hle_R
  have hclosed_summand : ∀ k ∈ Finset.range m, IsClosed ((summand k : PointedCone ℝ V) : Set V) := fun k _ => by
    have himg : (summand k : Set V) = (S.X ^ k) '' (minimalOddFiniteCone S m : Set V) := by
      ext y
      simp only [summand, SetLike.mem_coe, PointedCone.mem_map, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (le_pow_apply S.X k x).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, le_pow_apply S.X k x⟩
    rw [himg]
    exact ((S.X ^ k).toContinuousLinearEquiv.toHomeomorph.isClosed_image).mpr
      (closedHull_isClosed _)
  have hR_set : (R : Set V) = ∑ i ∈ Finset.range m, (summand i : Set V) := by
    dsimp [R]
    induction (Finset.range m) using Finset.induction with
    | empty =>
      simp only [Finset.sup_empty, Finset.sum_empty]
      rfl
    | @insert a s has ih =>
      rw [Finset.sup_insert, Finset.sum_insert has]
      rw [← ih]
      ext x
      simp only [SetLike.mem_coe, Submodule.mem_sup, Set.mem_add]
  have hR_closed : IsClosed (R : Set V) := by
    rw [hR_set]
    exact isClosed_finset_sum_of_positive S.oddOrbitCone S.oddOrbitCone_closed S.μ
      (fun v hv hv0 => S.μ_pos_oddOrbitCone hpos hsep hv hv0)
      (Finset.range m) (fun k => (summand k : Set V)) hclosed_summand hle_R
  apply le_antisymm _ hR_le
  apply closedHull_minimal hR_closed
  intro v hv
  have hso : SignedOrbit S.X S.U.toLinearMap S.e v := (S.signedOrbit_iff_orbit hν v).mpr hv
  have hper' : S.X ^ m = 1 := by
    apply LinearEquiv.toLinearMap_injective
    have hpow : ∀ t : ℕ, (S.X ^ t).toLinearMap = S.X.toLinearMap ^ t := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, pow_succ]
        change (S.X ^ k).toLinearMap * S.X.toLinearMap = _
        rw [ih]
    rw [hpow m, hp]; rfl
  obtain ⟨k, hkm, w, hw, rfl⟩ :=
    signedOrbit_normal hm hper' (S.U_involutive_of_odd hν) (by simpa [hν] using S.U_e) hso
  have hmem : (S.X ^ k) w ∈ summand k := by
    refine ⟨w, subset_closedHull hw, ?_⟩
    exact le_pow_apply S.X k w
  exact (Finset.le_sup (f := summand) (Finset.mem_range.mpr hkm)) hmem

end FiniteOrderCones

/-! ### 3. Manuscript orbit wrappers (`FromOrbit`) -/

section FromOrbit

open HGM.Monoid.Triples HGM.Reversible

/-- On a reduced even system the orbit observations alone force the
transvection signs, by iterating U on the same orbit. -/
theorem evenPhased_of_orbit_observations {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : RankOneSystem V) (hν : S.ν = 1) (hred : Reduced S) {n : ℕ} (hn : 0 < n)
    (ha : S.X.toLinearMap ^ n = -LinearMap.id)
    (least : ∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, PhasedMonoidOrbit S n v →
      ∀ j : ℕ, j < n → 0 ≤ S.observation v (j : ℤ)) :
    Nonempty (SymplecticPhasedTable S n) :=
  HGM.Monoid.evenPhased_of_orbit_observations S hν hred hn ha least obs

/-- Derive the preselected least-antiperiod certificate from precisely the orbit
observations of manuscript Definition 3.9(a); no cone or extra `φ` signs supplied. -/
theorem finite_certificate_from_paper (T : HGM.Monoid.Triples.Triple)
    (hb : T.Base) {n : ℕ} (hn : 0 < n)
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (least : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, PhasedMonoidOrbit T.system n v →
      ∀ j : ℕ, j < n → 0 ≤ T.system.observation v (j : ℤ)) :
    Nonempty (T.toTriple.EvenPhasedSystem n) :=
  evenPhased_of_orbit_observations T.system (T.toTriple.system_sign_even (T.toTriple.base_even hb))
    T.system_reduced hn ha least obs

theorem base_triple_thin_families_from_manuscript (T : HGM.Monoid.Triples.Triple) (hb : T.Base) {n : ℕ}
    (hn : 2 ≤ n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (least : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, PhasedMonoidOrbit T.system n v →
      ∀ j : ℕ, j < n → 0 ≤ T.system.observation v (j : ℤ))
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    BaseCompanionStructure T.toTriple n ∧ BaseLiftCompanionStructure T.toTriple n ∧
    (∀ d : ℕ, max T.d 4 ≤ d →
      (T.toTriple.raise (d - T.d)).d = d ∧
      HGM.CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ) ∧
    (∀ k : ℕ, 2 ≤ k → CompanionFamilyStructure (T.toTriple.raise k)) :=
  HGM.Monoid.base_triple_thin_families_from_manuscript T hb hn ha least obs P Q hP hQ

theorem finite_order_products_from_manuscript (T S : HGM.Monoid.Triples.Triple)
    (hT : T.Positive) (hodd : Odd T.d) (hb : S.Base) {n : ℕ} (hn : 2 ≤ n)
    (ha : S.system.X.toLinearMap ^ n = -LinearMap.id)
    (least : ∀ k, 0 < k → S.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, PhasedMonoidOrbit S.system n v →
      ∀ j : ℕ, j < n → 0 ≤ S.system.observation v (j : ℤ))
    (hX : T.system.X.toLinearMap ^ n = 1) (hc : IsCoprime T.q.poly S.p.poly) :
    FiniteOddCompanionStructure (T.product S).toTriple (2 * n) ∧
    (∀ (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = (T.product S).p.poly)
      (hQ : Q.map (Int.castRingHom ℝ) = (T.product S).q.poly),
      5 ≤ (T.product S).d →
      HGM.CompanionCoordinates.Thin (T.product S).toTriple P Q hP hQ ∧
      HGM.Zariski.linearClosure (HGM.CompanionCoordinates.complexBasis (T.product S).toTriple)
         (HGM.CompanionCoordinates.complexGeneratedGroup (T.product S).toTriple) =
         HGM.OrthogonalGeneration.orthogonalGroup (T.product S).toTriple.companionComplexOmega) :=
  HGM.Monoid.finite_order_products_from_manuscript T S hT hodd hb hn ha least obs hX hc

end FromOrbit

/-! ### 4. Lemma 5.3 arbitrary-cone `-E` clause & `d = 1` Lorentzian boundary -/

/-- **Lemma 5.3**: for any normalized proper cone `K`, `-E` up-to-sign invariance forces
actual `-E K = K` (because `-E e = e ∈ K` and `K` is salient). -/
theorem normalized_cone_reverser_clause (T : HGM.Triple) (ho : Odd T.d)
    (K : ProperCone ℝ T.ModelSpace) (hK : T.NormalizedCone K)
    (hs : HGM.ConeSystems.Salient (K : Set T.ModelSpace))
    (hE : HGM.ModelLorentz.UpToSign T.system.negativeReverser (K : Set T.ModelSpace)) :
    T.system.negativeReverser '' (K : Set T.ModelSpace) = K := by
  rcases hE with hsame | hop
  · exact hsame
  exfalso
  have he : T.e ∈ (K : Set T.ModelSpace) := interior_subset hK.seed_interior
  have hfix : T.system.negativeReverser T.e = T.e := by
    simpa only [T.system_e] using T.system.negativeReverser_e (T.system_sign_odd ho)
  have he' : T.e ∈ -(K : Set T.ModelSpace) := by
    rw [← hop, ← hfix]
    exact Set.mem_image_of_mem _ he
  have hzero := hs T.e he he'
  exact T.system.e_ne_zero (T.system_e.trans hzero)

/-- Dimension `d = 1` boundary: `(1, 1, 1)` has `d = 1 < 3`, so it is neither
`Triple.Lorentzian` nor a hyperbolic block (matching `part1-monoid.tex` Definition 5.2). -/
theorem elementary_not_lorentzian : ¬ HGM.Triple.elementary.Lorentzian := by
  intro h
  have hdim : 3 ≤ HGM.Triple.elementary.d := h.2.2.2
  change 3 ≤ 1 at hdim
  omega

theorem elementary_is_not_a_block : ¬ HGM.Blocks.IsHyperbolicBlock HGM.Triple.elementary := by
  intro h
  have hdim := h.dimension_ge_three
  change 3 ≤ 1 at hdim
  omega

end HGM.Monoid.ConeSupplements
