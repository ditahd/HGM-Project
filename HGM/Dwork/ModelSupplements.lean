import HGM.Dwork.Main

/-!
# Dwork Section 13 Model Supplements

Supplementary results for the Dwork Lagrangian and orthogonal lift models.

* Proposition 13.1. Transport of the normalized forms and uniqueness of the state given
  its inverse-power moments. The latter assumes the moments of the competing state.
* Proposition 13.3. The interleaved basis, Jordan filtration and extreme rays.
* Proposition 13.4. The ambient determinant pairing, signed matrix congruences and
  the action of `-U^+` on `VPlus`.
* Proposition 13.5. Construction of kernel cone data from weak domination.
-/

namespace HGM.Dwork

open HGM

section Prop13_1

/-- **Proposition 13.1 (`sympForm_eq_omegaForm`):** `C.realizationEquiv` intertwines the
Lagrangian symplectic form `C.sympForm` with the normalized polynomial-model invariant
alternating form `C.baseTriple.omegaForm` for every `AngleConfig r`. -/
theorem AngleConfig.sympForm_eq_omegaForm {r : ℕ} (C : AngleConfig r)
    (p q : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.sympForm p q = C.baseTriple.omegaForm (C.realizationEquiv p) (C.realizationEquiv q) := by
  let T := C.baseTriple
  let e := C.realizationEquiv
  have he_left : ∀ v : (Fin r → ℝ) × (Fin r → ℝ),
      C.sympForm C.eVec v = T.omegaForm (e C.eVec) (e v) := by
    intro v
    have hsymp : C.sympForm C.eVec v = C.lagrangianSystem.φ v := by
      have hL : C.sympForm C.eVec v = C.lambdaTheta v.1 := by
        change C.lambdaTheta (fun i => C.eVec.2 i * v.1 i - C.eVec.1 i * v.2 i) = C.lambdaTheta v.1
        congr 1; ext i; simp [AngleConfig.eVec, AngleConfig.oneA]
      have hR : C.lagrangianSystem.φ v = C.lambdaTheta v.1 := by
        rw [RankOneSystem.φ_apply]
        change -(C.cLin v + C.cLin (C.XEquiv.symm v)) = C.lambdaTheta v.1
        change -(C.lambdaTheta v.2 + C.lambdaTheta (C.XEquiv.symm v).2) = C.lambdaTheta v.1
        rw [← map_add, ← map_neg]
        congr 1; ext i; simp [AngleConfig.XEquiv]
      exact hL.trans hR.symm
    rw [hsymp, C.realizationEquiv_e, T.omegaForm_e_left, C.realizationEquiv_φ]
  have hB_inv : ∀ u v : (Fin r → ℝ) × (Fin r → ℝ),
      C.sympForm (-C.lagrangianSystem.X u) (-C.lagrangianSystem.X v) = C.sympForm u v := by
    intro u v
    change C.sympForm (-(C.XEquiv u)) (-(C.XEquiv v)) = C.sympForm u v
    rw [LinearMap.map_neg₂, map_neg, neg_neg, C.sympForm_X]
  have he_B_inv : ∀ u v : (Fin r → ℝ) × (Fin r → ℝ),
      T.omegaForm (e (-C.lagrangianSystem.X u)) (e (-C.lagrangianSystem.X v)) =
        T.omegaForm (e u) (e v) := by
    intro u v
    change T.omegaForm (e (-(C.XEquiv u))) (e (-(C.XEquiv v))) = T.omegaForm (e u) (e v)
    have hmu : e (-(C.XEquiv u)) = -e (C.XEquiv u) := map_neg e (C.XEquiv u)
    have hmv : e (-(C.XEquiv v)) = -e (C.XEquiv v) := map_neg e (C.XEquiv v)
    rw [hmu, hmv, C.realizationEquiv_X, C.realizationEquiv_X,
      LinearMap.map_neg₂, map_neg, neg_neg]
    have h1 : T.system.X (e u) = -T.system.B (e u) := by
      change T.system.X (e u) = -(-T.system.X (e u)); simp
    have h2 : T.system.X (e v) = -T.system.B (e v) := by
      change T.system.X (e v) = -(-T.system.X (e v)); simp
    rw [h1, h2, LinearMap.map_neg₂, map_neg, neg_neg, T.omegaForm_B]
  let Bop := -C.lagrangianSystem.X.toLinearMap
  have hB_pow_left : ∀ (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)),
      C.sympForm ((Bop ^ k) C.eVec) v = T.omegaForm (e ((Bop ^ k) C.eVec)) (e v) := by
    intro k
    induction k with
    | zero => intro v; simpa using he_left v
    | succ k ih =>
      intro v
      have hsurj : Function.Surjective (-C.lagrangianSystem.X.toLinearMap) := by
        intro w
        refine ⟨-C.lagrangianSystem.X.symm w, ?_⟩
        simp
      rcases hsurj v with ⟨w, rfl⟩
      rw [pow_succ', Module.End.mul_apply]
      calc
        C.sympForm (-C.lagrangianSystem.X.toLinearMap ((Bop ^ k) C.eVec))
            (-C.lagrangianSystem.X.toLinearMap w)
          = C.sympForm ((Bop ^ k) C.eVec) w := hB_inv _ w
        _ = T.omegaForm (e ((Bop ^ k) C.eVec)) (e w) := ih w
        _ = T.omegaForm (e (-C.lagrangianSystem.X ((Bop ^ k) C.eVec)))
              (e (-C.lagrangianSystem.X w)) := (he_B_inv _ w).symm
  let M : Submodule ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
    { carrier := {u | ∀ v, C.sympForm u v = T.omegaForm (e u) (e v)}
      zero_mem' := fun v => by simp
      add_mem' := fun hu₁ hu₂ v => by simp [map_add, hu₁ v, hu₂ v]
      smul_mem' := fun a u hu v => by simp [map_smul, hu v] }
  have hM_top : M = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu_mem : e u ∈ Submodule.span ℝ (Set.range fun k : ℕ => (T.system.B.toLinearMap ^ k) T.e) := by
      have h := T.model_cyclic_A_B.2
      change Submodule.span ℝ (Set.range fun k : ℕ => (T.system.B.toLinearMap ^ k) T.e) = ⊤ at h
      rw [h]; trivial
    have hres : e.symm (e u) ∈ M := by
      refine Submodule.span_induction (p := fun w _ => e.symm w ∈ M) ?_ ?_ ?_ ?_ hu_mem
      · rintro _ ⟨k, rfl⟩
        have hBk : (T.system.B.toLinearMap ^ k) T.e = e ((Bop ^ k) C.eVec) := by
          induction k with
          | zero => exact C.realizationEquiv_e.symm
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
            change -T.system.X (e ((Bop ^ k) C.eVec)) = e (-(C.XEquiv ((Bop ^ k) C.eVec)))
            rw [map_neg, C.realizationEquiv_X]
        change e.symm ((T.system.B.toLinearMap ^ k) T.e) ∈ M
        rw [hBk, LinearEquiv.symm_apply_apply]
        exact hB_pow_left k
      · change e.symm 0 ∈ M; rw [map_zero]; exact M.zero_mem
      · intro x y _ _ hx hy; change e.symm (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      · intro a x _ hx; change e.symm (a • x) ∈ M; rw [map_smul]; exact M.smul_mem a hx
    simpa using hres
  have hp : p ∈ M := by rw [hM_top]; trivial
  exact hp q

/-- **Proposition 13.1 (Lift form transport):** Re-export `C.QPlus_eq_orthogonalForm` for the
normalized lifted orthogonal form. -/
theorem AngleConfig.lift_QPlus_eq_orthogonalForm {r : ℕ} (C : AngleConfig r) (p q : C.VPlus) :
    C.QPlus p q = C.baseTriple.lift.orthogonalForm (C.liftRealizationEquiv p) (C.liftRealizationEquiv q) :=
  C.QPlus_eq_orthogonalForm p q

private theorem AngleConfig.basis_coeff_top {r : ℕ} (C : AngleConfig r) (k : Fin r) :
    (Lagrange.basis Finset.univ C.w k).coeff (r - 1) =
      (∏ j ∈ Finset.univ.erase k, (C.w k - C.w j))⁻¹ := by
  have hcard : (Finset.univ.erase k : Finset (Fin r)).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  let Q : Polynomial ℝ := ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (C.w j))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = r - 1 := by
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp [hcard]
  have hbasis : Lagrange.basis Finset.univ C.w k =
      Polynomial.C ((∏ j ∈ Finset.univ.erase k, (C.w k - C.w j))⁻¹) * Q := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, ← Finset.prod_inv_distrib]
  rw [hbasis, Polynomial.coeff_C_mul, ← hQ_deg, hQ_monic.coeff_natDegree, mul_one]

/-- `C.lambdaTheta` has unit total mass on `C.oneA` and vanishes on `(C.w)⁻¹ ^ m` for `1 ≤ m < r`. -/
theorem AngleConfig.lambdaTheta_inv_pow {r : ℕ} (C : AngleConfig r)
    {m : ℕ} (hm : m < r) :
    C.lambdaTheta (fun i => (C.w i)⁻¹ ^ m) = if m = 0 then 1 else 0 := by
  have hdeg : (Polynomial.X ^ (r - 1 - m) : Polynomial ℝ).degree < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
    exact_mod_cast (by have := C.hr; omega : r - 1 - m < r)
  have hlag := congrArg (fun P : Polynomial ℝ => P.coeff (r - 1))
    (C.lagrange_sum_basis Finset.univ (Polynomial.X ^ (r - 1 - m)) hdeg)
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at hlag
  change ∑ k : Fin r, C.weight k * (C.w k)⁻¹ ^ m = if m = 0 then 1 else 0
  have hterm : ∀ k : Fin r, C.weight k * (C.w k)⁻¹ ^ m =
      C.w k ^ (r - 1 - m) * (Lagrange.basis Finset.univ C.w k).coeff (r - 1) := by
    intro k
    rw [C.basis_coeff_top k]
    unfold AngleConfig.weight AngleConfig.subWeight
    rw [if_pos (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]
    have hw_ne : C.w k ≠ 0 := (C.w_pos k).ne'
    have hpow : C.w k ^ (r - 1) * (C.w k)⁻¹ ^ m = C.w k ^ (r - 1 - m) := by
      have hm_le : m ≤ r - 1 := by omega
      calc
        C.w k ^ (r - 1) * (C.w k)⁻¹ ^ m
          = (C.w k ^ (r - 1 - m) * C.w k ^ m) * (C.w k)⁻¹ ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hm_le]
        _ = C.w k ^ (r - 1 - m) * (C.w k * (C.w k)⁻¹) ^ m := by
            rw [mul_pow]; ring
        _ = C.w k ^ (r - 1 - m) := by rw [mul_inv_cancel₀ hw_ne, one_pow, mul_one]
    calc
      C.w k ^ (r - 1) * (∏ j ∈ Finset.univ.erase k, (C.w k - C.w j))⁻¹ * (C.w k)⁻¹ ^ m
        = (C.w k ^ (r - 1) * (C.w k)⁻¹ ^ m) * (∏ j ∈ Finset.univ.erase k, (C.w k - C.w j))⁻¹ := by ring
      _ = C.w k ^ (r - 1 - m) * (∏ j ∈ Finset.univ.erase k, (C.w k - C.w j))⁻¹ := by rw [hpow]
  simp only [hterm]
  rw [hlag]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have := C.hr
    have hne : r - 1 - m ≠ r - 1 := by omega
    simp [hm0, hne.symm]

/-- **Proposition 13.1 (Moment uniqueness).** `C.lambdaTheta` is uniquely determined among
linear functionals `(Fin r → ℝ) →ₗ[ℝ] ℝ` by its inverse-power moments `1, 0, ..., 0`. -/
theorem AngleConfig.lambdaTheta_unique_of_inv_moments {r : ℕ} (C : AngleConfig r)
    (ℓ : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    (hmom : ∀ m : ℕ, m < r → ℓ (fun i => (C.w i)⁻¹ ^ m) = if m = 0 then 1 else 0) :
    ℓ = C.lambdaTheta := by
  apply LinearMap.ext
  intro f
  let winv : Fin r → ℝ := fun i => (C.w i)⁻¹
  have hwinv_inj : Set.InjOn winv (Finset.univ : Finset (Fin r)) := by
    intro a _ b _ hab
    apply C.w_injective
    have := congrArg Inv.inv hab
    simpa [winv] using this
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ winv f
  have hdeg : P.degree < r := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (v := winv) (r := f) hwinv_inj
  have hP_eval : ∀ i : Fin r, P.eval (winv i) = f i :=
    fun i => Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := winv) (r := f)
      hwinv_inj (Finset.mem_univ i)
  have hP_sum : P = ∑ m ∈ Finset.range r, Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
    have hnat : P.natDegree < r := by
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.natDegree_zero]; exact C.hr
      · exact Polynomial.natDegree_lt_iff_degree_lt hP0 |>.mpr hdeg
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P r hnat
  have hx_eq : f = ∑ m ∈ Finset.range r, P.coeff m • (fun i => (C.w i)⁻¹ ^ m) := by
    ext i
    rw [← hP_eval i]
    conv_lhs => rw [hP_sum]
    simp [winv, Polynomial.eval_finset_sum, smul_eq_mul]
  calc
    ℓ f = ∑ m ∈ Finset.range r, P.coeff m * ℓ (fun i => (C.w i)⁻¹ ^ m) := by
          conv_lhs => rw [hx_eq]
          simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ m ∈ Finset.range r, P.coeff m * C.lambdaTheta (fun i => (C.w i)⁻¹ ^ m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hmom m (Finset.mem_range.mp hm), C.lambdaTheta_inv_pow (Finset.mem_range.mp hm)]
    _ = C.lambdaTheta f := by
          conv_rhs => rw [hx_eq]
          simp [map_sum, map_smul, smul_eq_mul]

end Prop13_1

section Prop13_3

/-- Tail sum of flag basis vectors strictly above index `s`: `∑_{i > s} C.flagE i`. -/
noncomputable def AngleConfig.flagTail {r : ℕ} (C : AngleConfig r) (s : Fin r) : Fin r → ℝ :=
  ∑ i : Fin r, if s < i then C.flagE i else 0

/-- **Lemma 13.2 / Proposition 13.3 identity:** `C.dOp (C.partialUnit s) = C.flagTail s`. -/
theorem AngleConfig.dOp_partialUnit {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.dOp (C.partialUnit s) = C.flagTail s := by
  have hexp := C.dOp_expand_flagE (C.partialUnit s)
  rw [← C.tailState_zero] at hexp
  calc
    C.dOp (C.partialUnit s)
      = ∑ i : Fin r, (C.tailState ⟨0, C.hr⟩ (C.partialUnit s) - C.tailState i (C.partialUnit s)) •
          C.flagE i := hexp
    _ = ∑ i : Fin r, (if s < i then C.flagE i else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [C.tailState_partialUnit ⟨0, C.hr⟩ s, C.tailState_partialUnit i s]
          by_cases hi : i ≤ s
          · have hnot : ¬ (s < i) := not_lt.mpr hi
            simp [hi, hnot]
          · have hlt : s < i := lt_of_not_ge hi
            simp [hi, hlt]

/-- **Proposition 13.3 (`flag_columns`):** Action of `A - I` on the flag basis columns
`(0, C.flagE s)` and `(C.partialUnit s, 0)`. -/
theorem AngleConfig.flag_columns {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    (C.lagrangianSystem.A (0, C.flagE s) - (0, C.flagE s) =
      (C.w s • C.partialUnit s, C.w s • C.flagTail s)) ∧
    (C.lagrangianSystem.A (C.partialUnit s, 0) - (C.partialUnit s, 0) =
      (0, C.flagTail s)) := by
  constructor
  · have hA : C.lagrangianSystem.A (0, C.flagE s) =
        (C.mulW (C.flagE s), C.flagE s + C.dOp (C.mulW (C.flagE s))) := by
      rw [C.lagrangianSystem_A_apply]
      ext i <;> (simp [AngleConfig.uMinus, AngleConfig.uPlus]; try ring)
    rw [hA, C.w_mul_flagE s, map_smul, C.dOp_partialUnit s]
    ext i <;> simp
  · have hA : C.lagrangianSystem.A (C.partialUnit s, 0) =
        (C.partialUnit s, C.dOp (C.partialUnit s)) := by
      rw [C.lagrangianSystem_A_apply]
      ext i <;> simp [AngleConfig.uMinus, AngleConfig.uPlus]
    rw [hA, C.dOp_partialUnit s]
    ext i <;> simp

/-- `C.flagE` forms a basis of `Fin r → ℝ` with coordinate map `x ↦ (fun s => C.tailState s x)`. -/
noncomputable def AngleConfig.flagEBasis {r : ℕ} (C : AngleConfig r) :
    Module.Basis (Fin r) ℝ (Fin r → ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun x s => C.tailState s x
      invFun := fun c => ∑ s : Fin r, c s • C.flagE s
      map_add' := fun x y => by ext s; simp [map_add]
      map_smul' := fun a x => by ext s; simp [map_smul]
      left_inv := fun x => (C.expand_flagE x).symm
      right_inv := fun c => by
        ext s
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single s]
        · rw [C.tailState_flagE s s, if_pos rfl, mul_one]
        · intro i _ his
          rw [C.tailState_flagE s i, if_neg (Ne.symm his), mul_zero]
        · intro hs; exact absurd (Finset.mem_univ s) hs }

theorem AngleConfig.flagEBasis_apply {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.flagEBasis s = C.flagE s := by
  rw [AngleConfig.flagEBasis, Module.Basis.coe_ofEquivFun]
  dsimp
  simp

private noncomputable def AngleConfig.mulWEquiv {r : ℕ} (C : AngleConfig r) : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) where
  toFun := C.mulW
  invFun x i := (C.w i)⁻¹ * x i
  map_add' := C.mulW.map_add
  map_smul' := C.mulW.map_smul
  left_inv x := by
    ext i
    simp [AngleConfig.mulW, (C.w_pos i).ne']
  right_inv x := by
    ext i
    simp [AngleConfig.mulW, (C.w_pos i).ne']

/-- `C.partialUnit` forms a basis of `Fin r → ℝ`. -/
noncomputable def AngleConfig.partialUnitBasis {r : ℕ} (C : AngleConfig r) :
    Module.Basis (Fin r) ℝ (Fin r → ℝ) :=
  (C.flagEBasis.map C.mulWEquiv).unitsSMul (fun s => Units.mk0 (C.w s)⁻¹ (inv_ne_zero (C.w_pos s).ne'))

theorem AngleConfig.partialUnitBasis_apply {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.partialUnitBasis s = C.partialUnit s := by
  rw [AngleConfig.partialUnitBasis, Module.Basis.unitsSMul_apply, Module.Basis.map_apply,
    AngleConfig.flagEBasis_apply]
  change (C.w s)⁻¹ • C.mulW (C.flagE s) = C.partialUnit s
  rw [C.w_mul_flagE s, smul_smul, inv_mul_cancel₀ (C.w_pos s).ne', one_smul]

private def interleavedIndexEquiv (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) where
  toFun
    | Sum.inl s => ⟨2 * s.val + 1, by omega⟩
    | Sum.inr s => ⟨2 * s.val, by omega⟩
  invFun m :=
    if h : Even m.val then
      Sum.inr ⟨m.val / 2, by omega⟩
    else
      Sum.inl ⟨m.val / 2, by omega⟩
  left_inv
    | Sum.inl s => by
      have hnot : ¬ Even (2 * s.val + 1) := by
        rw [Nat.even_iff]; omega
      simp [hnot]; ext; dsimp; omega
    | Sum.inr s => by
      have hev : Even (2 * s.val) := ⟨s.val, by ring⟩
      simp [hev]
  right_inv m := by
    ext
    by_cases h : Even m.val
    · have hmod := Nat.even_iff.mp h
      simp only [dif_pos h]
      omega
    · have hmod : m.val % 2 ≠ 0 := fun h0 => h (Nat.even_iff.mpr h0)
      simp only [dif_neg h]
      omega

/-- **Proposition 13.3 (`interleavedBasis`):** The interleaved basis of `(Fin r → ℝ) × (Fin r → ℝ)`
mapping `2*s ↦ (0, C.flagE s)` and `2*s + 1 ↦ (C.partialUnit s, 0)`. -/
noncomputable def AngleConfig.interleavedBasis {r : ℕ} (C : AngleConfig r) :
    Module.Basis (Fin (2 * r)) ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
  (C.partialUnitBasis.prod C.flagEBasis).reindex (interleavedIndexEquiv r)

theorem AngleConfig.interleavedBasis_even {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.interleavedBasis ⟨2 * s.val, by omega⟩ = (0, C.flagE s) := by
  have heq : (⟨2 * s.val, by omega⟩ : Fin (2 * r)) = interleavedIndexEquiv r (Sum.inr s) := rfl
  rw [heq, AngleConfig.interleavedBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  exact Prod.ext (Module.Basis.prod_apply_inr_fst _ _ s)
    ((Module.Basis.prod_apply_inr_snd _ _ s).trans (C.flagEBasis_apply s))

theorem AngleConfig.interleavedBasis_odd {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.interleavedBasis ⟨2 * s.val + 1, by omega⟩ = (C.partialUnit s, 0) := by
  have heq : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * r)) = interleavedIndexEquiv r (Sum.inl s) := rfl
  rw [heq, AngleConfig.interleavedBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  exact Prod.ext ((Module.Basis.prod_apply_inl_fst _ _ s).trans (C.partialUnitBasis_apply s))
    (Module.Basis.prod_apply_inl_snd _ _ s)

theorem AngleConfig.interleavedBasis_repr_even {r : ℕ} (C : AngleConfig r)
    (x y : Fin r → ℝ) (s : Fin r) :
    C.interleavedBasis.repr (x, y) ⟨2 * s.val, by omega⟩ = C.flagEBasis.repr y s := by
  have heq : (⟨2 * s.val, by omega⟩ : Fin (2 * r)) = interleavedIndexEquiv r (Sum.inr s) := rfl
  rw [heq, AngleConfig.interleavedBasis, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply, Module.Basis.prod_repr_inr]

theorem AngleConfig.interleavedBasis_repr_odd {r : ℕ} (C : AngleConfig r)
    (x y : Fin r → ℝ) (s : Fin r) :
    C.interleavedBasis.repr (x, y) ⟨2 * s.val + 1, by omega⟩ = C.partialUnitBasis.repr x s := by
  have heq : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * r)) = interleavedIndexEquiv r (Sum.inl s) := rfl
  rw [heq, AngleConfig.interleavedBasis, Module.Basis.repr_reindex_apply,
    Equiv.symm_apply_apply, Module.Basis.prod_repr_inl]

/-- Nilpotent operator `A - I` on the Lagrangian model `(Fin r → ℝ) × (Fin r → ℝ)`. -/
noncomputable def AngleConfig.AminusI {r : ℕ} (C : AngleConfig r) :
    ((Fin r → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) :=
  C.lagrangianSystem.A.toLinearMap - LinearMap.id

theorem AngleConfig.AminusI_interleaved_even {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.AminusI (C.interleavedBasis ⟨2 * s.val, by omega⟩) =
      C.w s • C.interleavedBasis ⟨2 * s.val + 1, by omega⟩ +
        ∑ i : Fin r, (if s < i then C.w s else 0) •
          C.interleavedBasis ⟨2 * i.val, by omega⟩ := by
  rw [C.interleavedBasis_even s]
  change C.lagrangianSystem.A (0, C.flagE s) - (0, C.flagE s) = _
  rw [(C.flag_columns s).1, C.interleavedBasis_odd s]
  simp only [AngleConfig.interleavedBasis_even]
  have hsum : (0, C.w s • C.flagTail s) =
      ∑ i : Fin r, (if s < i then C.w s else 0) • ((0 : Fin r → ℝ), C.flagE i) := by
    simp only [AngleConfig.flagTail, Finset.smul_sum]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
  calc
    (C.w s • C.partialUnit s, C.w s • C.flagTail s)
      = C.w s • (C.partialUnit s, (0 : Fin r → ℝ)) + (0, C.w s • C.flagTail s) := by
        ext k <;> simp
    _ = C.w s • (C.partialUnit s, (0 : Fin r → ℝ)) +
          ∑ i : Fin r, (if s < i then C.w s else 0) • ((0 : Fin r → ℝ), C.flagE i) := by
        rw [hsum]

theorem AngleConfig.AminusI_interleaved_odd {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    C.AminusI (C.interleavedBasis ⟨2 * s.val + 1, by omega⟩) =
      ∑ i : Fin r, (if s < i then (1 : ℝ) else 0) •
        C.interleavedBasis ⟨2 * i.val, by omega⟩ := by
  rw [C.interleavedBasis_odd s]
  change C.lagrangianSystem.A (C.partialUnit s, 0) - (C.partialUnit s, 0) = _
  rw [(C.flag_columns s).2]
  simp only [AngleConfig.interleavedBasis_even, AngleConfig.flagTail]
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
  · simp only [Prod.snd_sum, Prod.smul_snd]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

private theorem AminusI_repr_nonneg_and_tri {r : ℕ} (C : AngleConfig r) (i j : Fin (2 * r)) :
    0 ≤ C.interleavedBasis.repr (C.AminusI (C.interleavedBasis i)) j ∧
      (j.val ≤ i.val → C.interleavedBasis.repr (C.AminusI (C.interleavedBasis i)) j = 0) ∧
      (j.val = i.val + 1 → 0 < C.interleavedBasis.repr (C.AminusI (C.interleavedBasis i)) j) := by
  by_cases hi : Even i.val
  · have hi_mod : i.val % 2 = 0 := Nat.even_iff.mp hi
    let s : Fin r := ⟨i.val / 2, by have := i.isLt; omega⟩
    have hi_eq : i = ⟨2 * s.val, by have := i.isLt; dsimp [s]; omega⟩ := by
      ext; dsimp [s]; omega
    rw [hi_eq, C.AminusI_interleaved_even s]
    simp only [map_add, map_smul, map_sum, Finsupp.coe_add, Finsupp.coe_smul,
      Finsupp.coe_finset_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hs_pos : 0 < C.w s := C.w_pos s
    refine ⟨?_, ?_, ?_⟩
    · refine add_nonneg ?_ (Finset.sum_nonneg fun k _ => ?_)
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · intro hj
      have hj1 : ¬ ((⟨2 * s.val + 1, by omega⟩ : Fin (2 * r)) = j) := by
        intro he; have := congrArg Fin.val he; dsimp at this hi_eq; omega
      rw [if_neg hj1, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hsk : s < k
      · have hne : ¬ ((⟨2 * k.val, by omega⟩ : Fin (2 * r)) = j) := by
          intro he; have := congrArg Fin.val he; dsimp [s] at this; omega
        simp [hne]
      · simp [hsk]
    · intro hj1
      dsimp [s] at hj1
      have hj_eq : (⟨2 * s.val + 1, by have := i.isLt; dsimp [s]; omega⟩ : Fin (2 * r)) = j := by
        ext; dsimp [s]; omega
      have hsum_ge : 0 ≤ ∑ k : Fin r,
          if (⟨2 * k.val, by omega⟩ : Fin (2 * r)) = j then if s < k then C.w s else 0 else 0 := by
        refine Finset.sum_nonneg fun k _ => ?_
        split_ifs <;> linarith
      rw [if_pos hj_eq]
      linarith
  · have hi_mod : i.val % 2 = 1 := by rw [Nat.even_iff] at hi; omega
    let s : Fin r := ⟨i.val / 2, by have := i.isLt; omega⟩
    have hi_eq : i = ⟨2 * s.val + 1, by have := i.isLt; dsimp [s]; omega⟩ := by
      ext; dsimp [s]; omega
    rw [hi_eq, C.AminusI_interleaved_odd s]
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sum_nonneg fun k _ => ?_
      split_ifs <;> norm_num
    · intro hj
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hsk : s < k
      · have hne : ¬ ((⟨2 * k.val, by omega⟩ : Fin (2 * r)) = j) := by
          intro he; have := congrArg Fin.val he; dsimp [s] at this; omega
        simp [hne]
      · simp [hsk]
    · intro hj1
      dsimp [s] at hj1
      have hlt : 2 * (i.val / 2) + 2 < 2 * r := by
        have := j.isLt; omega
      let s' : Fin r := ⟨s.val + 1, by dsimp [s]; omega⟩
      have hss' : s < s' := by change s.val < s.val + 1; omega
      have hjs' : (⟨2 * s'.val, by dsimp [s', s]; omega⟩ : Fin (2 * r)) = j := by
        ext; dsimp [s', s]; omega
      have hsum_single :
          (∑ k : Fin r,
            if (⟨2 * k.val, by omega⟩ : Fin (2 * r)) = j then if s < k then (1 : ℝ) else 0 else 0) = 1 := by
        rw [Finset.sum_eq_single s']
        · simp [hjs', hss']
        · intro k _ hks
          have hne : ¬ ((⟨2 * k.val, by omega⟩ : Fin (2 * r)) = j) := by
            intro he
            apply hks
            ext
            have h1 := congrArg Fin.val he
            have h2 := congrArg Fin.val hjs'
            dsimp at h1 h2
            omega
          simp [hne]
        · intro hs'; exact absurd (Finset.mem_univ s') hs'
      rw [hsum_single]
      norm_num

private theorem AminusI_pow_interleaved {r : ℕ} (C : AngleConfig r) (k : ℕ) (i j : Fin (2 * r)) :
    0 ≤ C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) j ∧
      (j.val < i.val + k →
        C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) j = 0) ∧
      (j.val = i.val + k →
        0 < C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) j) := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Module.Basis.repr_self, Finsupp.single_apply,
      add_zero]
    refine ⟨by split_ifs <;> norm_num, ?_, ?_⟩
    · intro hj
      rw [if_neg (by intro he; subst he; omega)]
    · intro hj
      rw [if_pos (by ext; exact hj.symm)]
      norm_num
  | succ k ih =>
    have hsum : C.interleavedBasis.repr ((C.AminusI ^ (k + 1)) (C.interleavedBasis i)) j =
        ∑ p : Fin (2 * r),
          C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p *
            C.interleavedBasis.repr (C.AminusI (C.interleavedBasis p)) j := by
      have hexp : (C.AminusI ^ k) (C.interleavedBasis i) =
          ∑ p : Fin (2 * r),
            C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p •
              C.interleavedBasis p :=
        (C.interleavedBasis.sum_repr _).symm
      rw [pow_succ', Module.End.mul_apply]
      conv_lhs => rw [hexp, map_sum]
      simp only [map_smul, map_sum, Finsupp.coe_finset_sum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sum_nonneg fun p _ =>
        mul_nonneg (ih p).1 (AminusI_repr_nonneg_and_tri C p j).1
    · intro hj
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hp : p.val < i.val + k
      · rw [(ih p).2.1 hp, zero_mul]
      · have hjp : j.val ≤ p.val := by omega
        rw [(AminusI_repr_nonneg_and_tri C p j).2.1 hjp, mul_zero]
    · intro hj
      let p0 : Fin (2 * r) := ⟨i.val + k, by omega⟩
      have hp0_pos : 0 < C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p0 :=
        (ih p0).2.2 rfl
      have hstep_pos : 0 < C.interleavedBasis.repr (C.AminusI (C.interleavedBasis p0)) j :=
        (AminusI_repr_nonneg_and_tri C p0 j).2.2 (by dsimp [p0]; omega)
      have hterm_pos : 0 < C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p0 *
          C.interleavedBasis.repr (C.AminusI (C.interleavedBasis p0)) j :=
        mul_pos hp0_pos hstep_pos
      have hrest : 0 ≤ ∑ p ∈ Finset.univ.erase p0,
          C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) p *
            C.interleavedBasis.repr (C.AminusI (C.interleavedBasis p)) j :=
        Finset.sum_nonneg fun p _ =>
          mul_nonneg (ih p).1 (AminusI_repr_nonneg_and_tri C p j).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0)]
      linarith

/-- **Proposition 13.3 (`AminusI_regular_unipotent`):** `(A - I) ^ (2 * r) = 0`, while
`((A - I) ^ (2 * r - 1)) (0, C.flagE 0) ≠ 0`. -/
theorem AngleConfig.AminusI_regular_unipotent {r : ℕ} (C : AngleConfig r) :
    C.AminusI ^ (2 * r) = 0 ∧
      (C.AminusI ^ (2 * r - 1)) (0, C.flagE ⟨0, C.hr⟩) ≠ 0 := by
  constructor
  · apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply, ← C.interleavedBasis.sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    suffices h0 : (C.AminusI ^ (2 * r)) (C.interleavedBasis i) = 0 by rw [h0, smul_zero]
    apply C.interleavedBasis.ext_elem
    intro j
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact (AminusI_pow_interleaved C (2 * r) i j).2.1 (by omega)
  · intro hzero
    have hlast : (C.AminusI ^ (2 * r - 1)) (0, C.flagE ⟨0, C.hr⟩) =
        (C.AminusI ^ (2 * r - 1)) (C.interleavedBasis ⟨0, by have := C.hr; omega⟩) := by
      rw [← C.interleavedBasis_even ⟨0, C.hr⟩]
      rfl
    have hcoeff := congrArg (fun w => C.interleavedBasis.repr w ⟨2 * r - 1, by have := C.hr; omega⟩)
      (hlast.symm.trans hzero)
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hpos := (AminusI_pow_interleaved C (2 * r - 1) ⟨0, by have := C.hr; omega⟩
      ⟨2 * r - 1, by have := C.hr; omega⟩).2.2 (by dsimp; omega)
    linarith

/-- **Proposition 13.3 (Jordan kernel filtration):** `v ∈ ker ((A - I) ^ k)` iff all
coordinates below index `2 * r - k` in `C.interleavedBasis` vanish. -/
theorem AngleConfig.mem_ker_AminusI_pow_iff {r : ℕ} (C : AngleConfig r) (k : ℕ)
    (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    v ∈ LinearMap.ker (C.AminusI ^ k) ↔
      ∀ j : Fin (2 * r), j.val < 2 * r - k → C.interleavedBasis.repr v j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv j hj
    have hlt : ∀ m : ℕ, ∀ (hm : m ≤ j.val),
        C.interleavedBasis.repr v ⟨m, lt_of_le_of_lt hm j.isLt⟩ = 0 := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        let pm : Fin (2 * r) := ⟨m, lt_of_le_of_lt hm j.isLt⟩
        let jm : Fin (2 * r) := ⟨m + k, by have := j.isLt; omega⟩
        have hrepr : C.interleavedBasis.repr ((C.AminusI ^ k) v) jm =
            ∑ i : Fin (2 * r), C.interleavedBasis.repr v i *
              C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) jm := by
          conv_lhs => rw [← C.interleavedBasis.sum_repr v, map_sum]
          simp only [map_smul, map_sum, Finsupp.coe_finset_sum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hzero_jm : C.interleavedBasis.repr ((C.AminusI ^ k) v) jm = 0 := by
          rw [hv, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        have hsingle : (∑ i : Fin (2 * r), C.interleavedBasis.repr v i *
            C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) jm) =
            C.interleavedBasis.repr v pm *
              C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis pm)) jm := by
          rw [Finset.sum_eq_single pm]
          · intro i _ hipm
            rcases Nat.lt_trichotomy i.val m with hlt_i | heq_i | hgt_i
            · have hi_val : i = ⟨i.val, lt_of_le_of_lt (le_trans hlt_i.le hm) j.isLt⟩ :=
                Fin.ext rfl
              rw [hi_val, ihm i.val hlt_i (le_trans hlt_i.le hm), zero_mul]
            · exact absurd (Fin.ext heq_i) hipm
            · have h0 : C.interleavedBasis.repr ((C.AminusI ^ k) (C.interleavedBasis i)) jm = 0 :=
                (AminusI_pow_interleaved C k i jm).2.1 (by dsimp [jm]; omega)
              rw [h0, mul_zero]
          · intro hpm; exact absurd (Finset.mem_univ pm) hpm
        rw [hrepr, hsingle] at hzero_jm
        have hpos := (AminusI_pow_interleaved C k pm jm).2.2 (by dsimp [pm, jm])
        exact (mul_eq_zero.mp hzero_jm).resolve_right hpos.ne'
    simpa using hlt j.val le_rfl
  · intro hvan
    rw [← C.interleavedBasis.sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < 2 * r - k
    · rw [hvan i hi, zero_smul, map_zero]
    · rw [map_smul]
      suffices h0 : (C.AminusI ^ k) (C.interleavedBasis i) = 0 by rw [h0, smul_zero]
      apply C.interleavedBasis.ext_elem
      intro j
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact (AminusI_pow_interleaved C k i j).2.1 (by omega)

/-- **Proposition 13.3 (Extreme-ray kernel intersections):**
1. `ker (A - I)` is spanned by `(C.partialUnit (r - 1), 0) = (C.oneA, 0)`.
2. `ker ((A - I)^2) ⊓ (0 × (Fin r → ℝ))` is spanned by `(0, C.flagE (r - 1))`. -/
theorem AngleConfig.ker_AminusI_extreme_rays {r : ℕ} (C : AngleConfig r) :
    LinearMap.ker C.AminusI =
      Submodule.span ℝ {(C.partialUnit ⟨r - 1, by have := C.hr; omega⟩, (0 : Fin r → ℝ))} ∧
    (LinearMap.ker (C.AminusI ^ 2) ⊓
      Submodule.map (LinearMap.inr ℝ (Fin r → ℝ) (Fin r → ℝ)) ⊤) =
      Submodule.span ℝ {((0 : Fin r → ℝ), C.flagE ⟨r - 1, by have := C.hr; omega⟩)} := by
  let lastIdx : Fin r := ⟨r - 1, by have := C.hr; omega⟩
  have hoddLast : (⟨2 * lastIdx.val + 1, by have := C.hr; omega⟩ : Fin (2 * r)) =
      ⟨2 * r - 1, by have := C.hr; omega⟩ := by
    ext; dsimp [lastIdx]; have := C.hr; omega
  have hevenLast : (⟨2 * lastIdx.val, by have := C.hr; omega⟩ : Fin (2 * r)) =
      ⟨2 * r - 2, by have := C.hr; omega⟩ := by
    ext; dsimp [lastIdx]; have := C.hr; omega
  constructor
  · ext v
    rw [show C.AminusI = C.AminusI ^ 1 from (pow_one _).symm, C.mem_ker_AminusI_pow_iff 1 v]
    constructor
    · intro hvan
      have hv_eq : v = C.interleavedBasis.repr v ⟨2 * r - 1, by have := C.hr; omega⟩ •
          C.interleavedBasis ⟨2 * r - 1, by have := C.hr; omega⟩ := by
        conv_lhs => rw [← C.interleavedBasis.sum_repr v]
        rw [Finset.sum_eq_single ⟨2 * r - 1, by have := C.hr; omega⟩]
        · intro i _ hi
          have hlt : i.val < 2 * r - 1 := by
            have := i.isLt
            have hne : i.val ≠ 2 * r - 1 := fun h => hi (Fin.ext h)
            omega
          rw [hvan i hlt, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hv_eq, ← hoddLast, C.interleavedBasis_odd lastIdx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · intro hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨a, rfl⟩
      rw [← C.interleavedBasis_odd lastIdx, hoddLast]
      intro j hj
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        smul_zero]
  · ext v
    simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_top, true_and,
      LinearMap.inr_apply, C.mem_ker_AminusI_pow_iff 2 v]
    constructor
    · rintro ⟨hvan, ⟨y, rfl⟩⟩
      have hv1 : C.interleavedBasis.repr ((0 : Fin r → ℝ), y)
          ⟨2 * r - 1, by have := C.hr; omega⟩ = 0 := by
        rw [← hoddLast, C.interleavedBasis_repr_odd 0 y lastIdx, map_zero,
          Finsupp.coe_zero, Pi.zero_apply]
      have hv_eq : ((0 : Fin r → ℝ), y) =
          C.interleavedBasis.repr ((0 : Fin r → ℝ), y) ⟨2 * r - 2, by have := C.hr; omega⟩ •
            C.interleavedBasis ⟨2 * r - 2, by have := C.hr; omega⟩ := by
        conv_lhs => rw [← C.interleavedBasis.sum_repr ((0 : Fin r → ℝ), y)]
        rw [Finset.sum_eq_single ⟨2 * r - 2, by have := C.hr; omega⟩]
        · intro i _ hi
          have hi_ne : i.val ≠ 2 * r - 2 := fun h => hi (Fin.ext h)
          by_cases hlast : i.val = 2 * r - 1
          · have : i = ⟨2 * r - 1, by have := C.hr; omega⟩ := Fin.ext hlast
            rw [this, hv1, zero_smul]
          · have hlt : i.val < 2 * r - 2 := by have := i.isLt; omega
            rw [hvan i hlt, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hv_eq, ← hevenLast, C.interleavedBasis_even lastIdx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · intro hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨a, rfl⟩
      refine ⟨?_, a • C.flagE lastIdx, Prod.ext (by simp) (by dsimp [lastIdx])⟩
      rw [← C.interleavedBasis_even lastIdx, hevenLast]
      intro j hj
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
        smul_zero]

end Prop13_3

section Prop13_4

/-- **Proposition 13.4 (`detBilin` on ambient `A3 r`):** Determinant bilinear form on the full
ambient space `A3 r = (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ)` extending `C.QPlus`. Defining it
on all of `A3 r` validates intermediate steps that do not preserve `VPlus` for `r ≥ 2`. -/
noncomputable def AngleConfig.detBilin {r : ℕ} (C : AngleConfig r) :
    LinearMap.BilinForm ℝ (AngleConfig.A3 r) :=
  LinearMap.mk₂ ℝ
    (fun p q => C.lambdaTheta (fun i =>
      p.2.1 i * q.2.2 i + p.2.2 i * q.2.1 i - 2 * p.1 i * q.1 i / C.w i))
    (fun p₁ p₂ q => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have h : (fun i => (p₁.2.1 i + p₂.2.1 i) * q.2.2 i + (p₁.2.2 i + p₂.2.2 i) * q.2.1 i -
          2 * (p₁.1 i + p₂.1 i) * q.1 i / C.w i) =
          (fun i => p₁.2.1 i * q.2.2 i + p₁.2.2 i * q.2.1 i - 2 * p₁.1 i * q.1 i / C.w i) +
          (fun i => p₂.2.1 i * q.2.2 i + p₂.2.2 i * q.2.1 i - 2 * p₂.1 i * q.1 i / C.w i) := by
        ext i; dsimp; ring
      change C.lambdaTheta _ = C.lambdaTheta _ + C.lambdaTheta _
      rw [h, map_add])
    (fun a p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have h : (fun i => (a * p.2.1 i) * q.2.2 i + (a * p.2.2 i) * q.2.1 i -
          2 * (a * p.1 i) * q.1 i / C.w i) =
          a • (fun i => p.2.1 i * q.2.2 i + p.2.2 i * q.2.1 i - 2 * p.1 i * q.1 i / C.w i) := by
        ext i; dsimp; ring
      change C.lambdaTheta _ = a * C.lambdaTheta _
      rw [h, map_smul, smul_eq_mul])
    (fun p q₁ q₂ => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      have h : (fun i => p.2.1 i * (q₁.2.2 i + q₂.2.2 i) + p.2.2 i * (q₁.2.1 i + q₂.2.1 i) -
          2 * p.1 i * (q₁.1 i + q₂.1 i) / C.w i) =
          (fun i => p.2.1 i * q₁.2.2 i + p.2.2 i * q₁.2.1 i - 2 * p.1 i * q₁.1 i / C.w i) +
          (fun i => p.2.1 i * q₂.2.2 i + p.2.2 i * q₂.2.1 i - 2 * p.1 i * q₂.1 i / C.w i) := by
        ext i; dsimp; ring
      change C.lambdaTheta _ = C.lambdaTheta _ + C.lambdaTheta _
      rw [h, map_add])
    (fun a p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have h : (fun i => p.2.1 i * (a * q.2.2 i) + p.2.2 i * (a * q.2.1 i) -
          2 * p.1 i * (a * q.1 i) / C.w i) =
          a • (fun i => p.2.1 i * q.2.2 i + p.2.2 i * q.2.1 i - 2 * p.1 i * q.1 i / C.w i) := by
        ext i; dsimp; ring
      change C.lambdaTheta _ = a * C.lambdaTheta _
      rw [h, map_smul, smul_eq_mul])

theorem AngleConfig.detBilin_restrict_VPlus {r : ℕ} (C : AngleConfig r) (p q : C.VPlus) :
    C.detBilin p.val q.val = C.QPlus p q := by
  change C.lambdaTheta _ = C.lambdaTheta _
  congr 1

open scoped Matrix

/-- The symmetric matrix for one coordinate in Proposition 13.4. -/
noncomputable def AngleConfig.liftMatrix {r : ℕ} (C : AngleConfig r)
    (p : AngleConfig.A3 r) (i : Fin r) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.2.1 i, p.1 i / C.tau i; p.1 i / C.tau i, p.2.2 i]

/-- The ambient action agrees pointwise with literal matrix congruence. -/
theorem AngleConfig.congSigma_eq_matrix {r : ℕ} (C : AngleConfig r)
    (g : Fin r → Matrix (Fin 2) (Fin 2) ℝ) (p : AngleConfig.A3 r) (i : Fin r) :
    C.liftMatrix (C.congSigma (fun j => g j 0 0) (fun j => g j 0 1)
      (fun j => g j 1 0) (fun j => g j 1 1) p) i =
      g i * C.liftMatrix p i * (g i).transpose := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [AngleConfig.liftMatrix, AngleConfig.congSigma, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply] <;>
    field_simp [(C.tau_pos i).ne'] <;> ring

/-- Ambient action of `J₀ = [[0, -1], [1, 0]]`: negate the off-diagonal
coordinate and exchange the diagonal entries. The image can leave `VPlus`. -/
def ambJ0 (r : ℕ) : AngleConfig.A3 r →ₗ[ℝ] AngleConfig.A3 r where
  toFun p := (-p.1, p.2.2, p.2.1)
  map_add' p q := by simp [add_comm]
  map_smul' a p := by simp

/-- Determinant invariance alone would also hold for an unsigned swap. -/
theorem AngleConfig.ambJ0_eq_congSigma {r : ℕ} (C : AngleConfig r) :
    ambJ0 r = C.congSigma 0 (-C.oneA) C.oneA 0 := by
  apply LinearMap.ext
  intro p
  ext i <;> simp [ambJ0, AngleConfig.congSigma, AngleConfig.oneA]

/-- The shift acts on the image of the signed congruence and brings it back to `VPlus`. -/
theorem AngleConfig.neg_UPlus_eq_shiftD_ambJ0 {r : ℕ} (C : AngleConfig r)
    (p : C.VPlus) :
    (-(C.liftSystem.U p)).val = C.shiftD (ambJ0 r p.val) := by
  change -(C.liftSystem.U p).val = _
  rw [C.liftSystem_U_apply]
  simp [AngleConfig.shiftD, ambJ0, map_neg, sub_eq_add_neg]

/-- Equation (13.18) on the full ambient space. The powers are natural,
including zero. The kernel indices are integers, so at zero the second
matrix entry uses index -1. -/
theorem AngleConfig.ambient_lift_pow_apply {r : ℕ} (C : AngleConfig r)
    (j : ℕ) (p : AngleConfig.A3 r) :
    C.shiftD (ambJ0 r ((C.XPlusAmb ^ j) p)) =
      C.shiftD (C.congSigma (C.Vk j) (C.Vk ((j : ℤ) - 1)) (C.Vk (j + 1)) (C.Vk j) p) := by
  rw [C.ambJ0_eq_congSigma, C.XPlusAmb_pow_eq_congSigma j]
  congr 1
  ext i <;> simp [AngleConfig.congSigma, AngleConfig.oneA]
  ring

theorem AngleConfig.detBilin_ambJ0 {r : ℕ} (C : AngleConfig r) (p q : AngleConfig.A3 r) :
    C.detBilin (ambJ0 r p) (ambJ0 r q) = C.detBilin p q := by
  change C.lambdaTheta _ = C.lambdaTheta _
  congr 1; ext i
  simp only [ambJ0, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
  ring

/-- Ambient `XPlusAmb` preserves `C.detBilin` on all of `A3 r`. -/
theorem AngleConfig.detBilin_XPlusAmb {r : ℕ} (C : AngleConfig r) (p q : AngleConfig.A3 r) :
    C.detBilin (C.XPlusAmb p) (C.XPlusAmb q) = C.detBilin p q := by
  change C.lambdaTheta _ = C.lambdaTheta _
  congr 1; ext i
  simp only [AngleConfig.XPlusAmb, LinearMap.coe_mk, AddHom.coe_mk]
  have hw := (C.w_pos i).ne'
  field_simp [hw]; ring

/-- Restriction of `-U^+` to `VPlus` preserves `C.QPlus` (`Prop. 13.4`). -/
theorem AngleConfig.QPlus_neg_UPlus {r : ℕ} (C : AngleConfig r) (p q : C.VPlus) :
    C.QPlus (-C.liftSystem.U p) (-C.liftSystem.U q) = C.QPlus p q := by
  have hU : ∀ v : C.VPlus,
      C.liftRealizationEquiv (C.liftSystem.U v) =
        C.baseTriple.lift.system.U (C.liftRealizationEquiv v) :=
    HGM.Realization.equivOfFinrankEq_U _ _ _ _ _ _ _
  rw [LinearMap.map_neg₂, map_neg, neg_neg, C.QPlus_eq_orthogonalForm,
    C.QPlus_eq_orthogonalForm, hU p, hU q]
  exact C.baseTriple.lift.system.orthogonalForm_U C.baseTriple.lift.modelLaurentCyclic _ _

end Prop13_4

section Prop13_5

/-- `C.weight k` is nonzero for every index `k : Fin r`. -/
theorem AngleConfig.weight_ne_zero {r : ℕ} (C : AngleConfig r) (k : Fin r) :
    C.weight k ≠ 0 := by
  unfold AngleConfig.weight AngleConfig.subWeight
  rw [if_pos (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  refine div_ne_zero (pow_ne_zero _ (C.w_pos k).ne') ?_
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (C.w_injective h).symm

/-- `C.partialUnit s` is strictly positive on every coordinate `k ≤ s` (hence on `s` itself). -/
theorem AngleConfig.partialUnit_pos_of_le {r : ℕ} (C : AngleConfig r) :
    ∀ d : ℕ, ∀ (t : ℕ) (ht : t < r), r - 1 - t = d →
      ∀ k : Fin r, k.val ≤ t → 0 < C.partialUnit ⟨t, ht⟩ k := by
  intro d
  induction d with
  | zero =>
    intro t ht hd k _
    have ht_eq : (⟨t, ht⟩ : Fin r) = ⟨r - 1, by have := C.hr; omega⟩ := by
      ext; dsimp; have := C.hr; omega
    rw [ht_eq, C.partialUnit_last]
    norm_num [AngleConfig.oneA]
  | succ d ih =>
    intro t ht hd k hk
    let s : Fin r := ⟨t + 1, by have := C.hr; omega⟩
    have hs : 0 < s.val := Nat.succ_pos t
    have hstep := C.partialUnit_step hs k
    have hprev := ih (t + 1) (by omega) (by omega) k (by omega)
    have hk_lt_s : k < s := by change k.val < t + 1; omega
    have hw_lt : C.w s < C.w k := C.w_strictAnti hk_lt_s
    have hw_pos : 0 < C.w k := C.w_pos k
    have hfac : 0 < 1 - C.w s / C.w k := sub_pos.mpr ((div_lt_one hw_pos).mpr hw_lt)
    have hs_pred : (⟨s.val - 1, by omega⟩ : Fin r) = ⟨t, ht⟩ := by ext; simp [s]
    rw [← hs_pred, hstep]
    exact mul_pos hfac hprev

theorem AngleConfig.partialUnit_diag_pos {r : ℕ} (C : AngleConfig r) (s : Fin r) :
    0 < C.partialUnit s s :=
  C.partialUnit_pos_of_le (r - 1 - s.val) s.val s.isLt rfl s le_rfl

/-- Under weak domination, vanishing at a prefix forces every earlier prefix to
vanish. Triangular support then gives vanishing of the entire prefix vector. -/
theorem AngleConfig.prefix_eq_zero_of_weak_domination {r : ℕ} (C : AngleConfig r) (f : Fin r → ℝ)
    (hnonneg : ∀ s : Fin r, 0 ≤ C.lambdaTheta (fun k => f k * C.partialUnit s k))
    (hdom2 : ∀ hs : 1 < r, ∀ s : Fin r,
      C.tailState ⟨1, hs⟩ (fun k => f k * C.partialUnit s k) ≤
        C.lambdaTheta (fun k => f k * C.partialUnit s k))
    (j : Fin r) (hf0 : C.lambdaTheta (fun k => f k * C.partialUnit j k) = 0) :
    (fun k => f k * C.partialUnit j k) = 0 := by
  have hpart_zero : ∀ d : ℕ, ∀ (t : ℕ) (ht : t < r), t + d = j.val →
      C.lambdaTheta (fun k => f k * C.partialUnit ⟨t, ht⟩ k) = 0 := by
    intro d
    induction d with
    | zero =>
      intro t ht hd
      have ht_eq : (⟨t, ht⟩ : Fin r) = j := by ext; dsimp; omega
      rwa [ht_eq]
    | succ d ih =>
      intro t ht hd
      have hr_gt : 1 < r := by have := j.isLt; omega
      let s : Fin r := ⟨t + 1, by omega⟩
      have hs : 0 < s.val := Nat.succ_pos t
      let xs : Fin r → ℝ := fun k => f k * C.partialUnit s k
      have hxs0 : C.lambdaTheta xs = 0 := ih (t + 1) (by omega) (by omega)
      let xprev : Fin r → ℝ := fun k => f k * C.partialUnit ⟨t, ht⟩ k
      have hxprev_eq : xprev = xs - C.w s • (fun k => (C.w k)⁻¹ * xs k) := by
        ext k
        have hstep := C.partialUnit_step hs k
        have hs_pred : (⟨s.val - 1, by omega⟩ : Fin r) = ⟨t, ht⟩ := by ext; simp [s]
        rw [hs_pred] at hstep
        dsimp [xprev, xs]
        rw [hstep]
        ring
      have hwinv := C.w_mul_tailState_inv ⟨0, C.hr⟩ xs
      rw [C.tailState_zero] at hwinv
      dsimp only at hwinv
      rw [dif_pos hr_gt] at hwinv
      have hge : 0 ≤ C.lambdaTheta (fun k => (C.w k)⁻¹ * xs k) := by
        have hdom_xs := hdom2 hr_gt s
        change C.tailState ⟨1, hr_gt⟩ xs ≤ C.lambdaTheta xs at hdom_xs
        have hmul_nonneg : 0 ≤ C.w ⟨0, C.hr⟩ * C.lambdaTheta (fun k => (C.w k)⁻¹ * xs k) := by
          linarith [hwinv, hxs0, hdom_xs]
        exact nonneg_of_mul_nonneg_right hmul_nonneg (C.w_pos ⟨0, C.hr⟩)
      have hle : C.lambdaTheta (fun k => (C.w k)⁻¹ * xs k) ≤ 0 := by
        have hxprev_ge : 0 ≤ C.lambdaTheta xprev := hnonneg ⟨t, ht⟩
        rw [hxprev_eq, map_sub, map_smul, smul_eq_mul, hxs0, zero_sub] at hxprev_ge
        have hmul_nonpos : 0 ≤ -(C.w s * C.lambdaTheta (fun k => (C.w k)⁻¹ * xs k)) := hxprev_ge
        nlinarith [C.w_pos s]
      have hinv0 : C.lambdaTheta (fun k => (C.w k)⁻¹ * xs k) = 0 := le_antisymm hle hge
      change C.lambdaTheta xprev = 0
      rw [hxprev_eq, map_sub, map_smul, smul_eq_mul, hxs0, hinv0, mul_zero, sub_zero]
  have hvan : ∀ m : ℕ, ∀ (hm : m < r), m ≤ j.val → f ⟨m, hm⟩ = 0 := by
    intro m hm hmj
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      let ms : Fin r := ⟨m, hm⟩
      have hzero := hpart_zero (j.val - m) m hm (by omega)
      have hsingle : C.lambdaTheta (fun k => f k * C.partialUnit ms k) =
          C.weight ms * (f ms * C.partialUnit ms ms) := by
        change ∑ k : Fin r, C.weight k * (f k * C.partialUnit ms k) = _
        rw [Finset.sum_eq_single ms]
        · intro k _ hkms
          rcases Nat.lt_trichotomy k.val m with hlt | heq | hgt
          · have hk_val : k = ⟨k.val, by omega⟩ := Fin.ext rfl
            rw [hk_val, ihm k.val hlt (by omega) (by omega), zero_mul, mul_zero]
          · exact absurd (Fin.ext heq) hkms
          · rw [C.partialUnit_zero_of_gt hgt, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ ms) hmem
      rw [hsingle] at hzero
      have hprod0 := (mul_eq_zero.mp hzero).resolve_left (C.weight_ne_zero ms)
      exact (mul_eq_zero.mp hprod0).resolve_right (C.partialUnit_diag_pos ms).ne'
  ext i
  change f i * C.partialUnit j i = 0
  by_cases hi : i.val ≤ j.val
  · rw [show f i = 0 from hvan i.val i.isLt hi, zero_mul]
  · rw [C.partialUnit_zero_of_gt (by omega : j.val < i.val), mul_zero]

/-- **Proposition 13.5.** Under weak one-sided domination
(`0 ≤ C.lambdaTheta y` and `C.tailState 1 y ≤ C.lambdaTheta y` on `f * C.partialUnit s`),
`C.lambdaTheta f = 0` forces `f = 0`. Hence nonzero cone elements satisfy `0 < C.lambdaTheta f`
without needing strict positivity as an extra hypothesis. -/
theorem AngleConfig.strict_of_weak_domination {r : ℕ} (C : AngleConfig r) (f : Fin r → ℝ)
    (hnonneg : ∀ s : Fin r, 0 ≤ C.lambdaTheta (fun k => f k * C.partialUnit s k))
    (hdom2 : ∀ hs : 1 < r, ∀ s : Fin r,
      C.tailState ⟨1, hs⟩ (fun k => f k * C.partialUnit s k) ≤
        C.lambdaTheta (fun k => f k * C.partialUnit s k))
    (hf0 : C.lambdaTheta f = 0) :
    f = 0 := by
  let j : Fin r := ⟨r - 1, by have := C.hr; omega⟩
  have hj : (fun k => f k * C.partialUnit j k) = f := by
    ext k
    rw [show C.partialUnit j = C.oneA from C.partialUnit_last]
    simp [AngleConfig.oneA]
  rw [← hj]
  exact C.prefix_eq_zero_of_weak_domination f hnonneg hdom2 j (by rw [hj, hf0])

/-- Build the certificate data of Proposition 13.5 for the given generators.
Weak domination on their prefixes supplies the strict positivity field. -/
def AngleConfig.KernelConeData.ofWeakDomination {r : ℕ} (C : AngleConfig r)
    (K_gens : Finset (Fin r → ℝ))
    (K_mul_closed : ∀ a ∈ K_gens, ∀ b ∈ K_gens,
      (fun i => a i * b i) ∈ HGM.FiniteCertificates.finiteCone K_gens)
    (one_mem : C.oneA ∈ HGM.FiniteCertificates.finiteCone K_gens)
    (w_mem : C.w ∈ HGM.FiniteCertificates.finiteCone K_gens)
    (domination_gens : ∀ f ∈ K_gens, ∀ s : Fin r,
      0 ≤ C.lambdaTheta (fun i => f i * C.partialUnit s i) ∧
      ∀ k : Fin r, C.tailState k (fun i => f i * C.partialUnit s i) ≤
        C.lambdaTheta (fun i => f i * C.partialUnit s i)) :
    C.KernelConeData where
  K_gens := K_gens
  K_mul_closed := K_mul_closed
  one_mem := one_mem
  w_mem := w_mem
  domination_gens := domination_gens
  K_gens_pos := by
    intro f hf s hne
    have hd := domination_gens f hf
    by_contra! hzero
    exact hne (C.prefix_eq_zero_of_weak_domination f (fun t => (hd t).1)
      (fun hs t => (hd t).2 ⟨1, hs⟩) s (le_antisymm hzero (hd s).1))

end Prop13_5

end HGM.Dwork
