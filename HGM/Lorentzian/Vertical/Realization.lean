import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar

/-!
# The restricted vertical realization

The ambient upper-half-space maps act on the subspace whose middle coordinate
lies in an invariant Euclidean subspace. Matching the forward moments identifies
the orbit Gram matrix with that of the model basis. The dimension bound then
gives an isometric equivalence intertwining the generators, and hence the
annihilating polynomial on the entire restricted space.
-/

noncomputable section

namespace HGM.Lorentzian.VerticalRealization

section MarkedIsometry

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

private theorem orbit_gram (T : HGM.Triple) (hodd : Odd T.d)
    (B : LinearMap.BilinForm ℝ W) (hBsymm : B.IsSymm)
    (X : W ≃ₗ[ℝ] W) (hXisom : ∀ x y, B (X x) (X y) = B x y)
    (e : W) (hmom : ∀ k : ℕ, B e ((X ^ k) e) = PowerSeries.coeff k (1 + T.functionSeries))
    (i j : ℕ) :
    B ((X ^ i) e) ((X ^ j) e) =
      T.orthogonalForm ((T.system.X ^ i) T.e) ((T.system.X ^ j) T.e) := by
  induction i generalizing j with
  | zero =>
    simp only [pow_zero, LinearEquiv.coe_one, id_eq, hmom,
      orthogonalForm_e_X_pow T hodd]
  | succ i ih =>
    cases j with
    | zero =>
      rw [hBsymm.eq, orthogonalForm_symm T hodd]
      simp only [pow_zero, LinearEquiv.coe_one, id_eq, hmom,
        orthogonalForm_e_X_pow T hodd]
    | succ j =>
      simp only [pow_succ', LinearEquiv.mul_apply, hXisom, T.orthogonalForm_X, ih]

/-- Matching moments and the dimension bound suffice to recover the entire
model, including the action on the last vector of the orbit basis. -/
theorem marked_isometry_of_moments [FiniteDimensional ℝ W]
    (T : HGM.Triple) (hodd : Odd T.d)
    (B : LinearMap.BilinForm ℝ W) (hBsymm : B.IsSymm)
    (X : W ≃ₗ[ℝ] W) (hXisom : ∀ x y, B (X x) (X y) = B x y)
    (e : W) (hmom : ∀ k : ℕ, B e ((X ^ k) e) = PowerSeries.coeff k (1 + T.functionSeries))
    (J : W ≃ₗ[ℝ] W) (hJ : ∀ x, J x = B x e • e - x)
    (hdim : Module.finrank ℝ W ≤ T.d) :
    ∃ f : T.ModelSpace ≃ₗ[ℝ] W,
      (∀ u v, B (f u) (f v) = T.orthogonalForm u v) ∧ f T.e = e ∧
      (∀ v, f (T.system.X v) = X (f v)) ∧
      (∀ v, f (T.system.U v) = -J (f v)) := by
  let F := realizationMap T X e
  have hb (i : Fin T.d) : F (orbitBasis T i) = (X ^ i.val) e :=
    (orbitBasis T).constr_basis ℝ (fun j : Fin T.d => (X ^ j.val) e) i
  have hB : B.comp F F = T.orthogonalForm := by
    apply (orbitBasis T).ext
    intro i
    apply (orbitBasis T).ext
    intro j
    change B (F (orbitBasis T i)) (F (orbitBasis T j)) = _
    rw [hb, hb, orbitBasis_apply, orbitBasis_apply,
      orbit_gram T hodd B hBsymm X hXisom e hmom]
  have hisom (u v : T.ModelSpace) : B (F u) (F v) = T.orthogonalForm u v :=
    congrArg (fun B : LinearMap.BilinForm ℝ T.ModelSpace => B u v) hB
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply (orthogonalForm_nondegenerate T).1 u
    intro v
    simp only [← hisom, hu, map_zero, LinearMap.zero_apply]
  have htop : F.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [LinearMap.finrank_range_of_inj hinj, T.model_finrank]
    exact hdim
  let f := LinearEquiv.ofBijective F ⟨hinj, LinearMap.range_eq_top.mp htop⟩
  have he : F T.e = e := realizationMap_e T X e
  have horb (k : ℕ) : F ((T.system.X ^ k) T.e) = (X ^ k) e := by
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp htop ((X ^ k) e)
    have hpair : T.orthogonalForm ((T.system.X ^ k) T.e) = T.orthogonalForm v := by
      apply (orbitBasis T).ext
      intro j
      rw [← hisom v, hv, hb, orbitBasis_apply,
      orbit_gram T hodd B hBsymm X hXisom e hmom]
    have hv' : (T.system.X ^ k) T.e = v := by
      apply sub_eq_zero.mp
      apply (orthogonalForm_nondegenerate T).1
      intro w
      rw [map_sub, hpair, sub_self, LinearMap.zero_apply]
    rw [hv', hv]
  refine ⟨f, hisom, he, ?_, ?_⟩
  · have hX : F.comp T.system.X.toLinearMap = X.toLinearMap.comp F := by
      apply (orbitBasis T).ext
      intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, orbitBasis_apply]
      rw [← LinearEquiv.mul_apply, ← pow_succ', horb, horb, pow_succ', LinearEquiv.mul_apply]
    exact fun v => congrArg (fun L : T.ModelSpace →ₗ[ℝ] W => L v) hX
  · intro v
    change F (T.system.U v) = -J (F v)
    have hU : T.system.U v = v - T.orthogonalForm v T.e • T.e :=
      T.system.U_reflection T.modelLaurentCyclic (T.system_sign_odd hodd) v
    rw [hU, map_sub, map_smul, ← hisom, he, hJ, neg_sub]

end MarkedIsometry

/-- The invariant vertical subspace data of Theorem 8.2(c) in the combined manuscript. -/
structure Data (N : ℕ) where
  R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)
  hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v
  β : EuclideanSpace ℝ (Fin N)
  S : Submodule ℝ (EuclideanSpace ℝ (Fin N))
  hβ : β ∈ S
  hRS : ∀ u ∈ S, R u ∈ S
  hRinvS : ∀ u ∈ S, R.symm u ∈ S

namespace Data

variable {N : ℕ} (D : Data N)

/-- The vertical subspace ℝ × S × ℝ inside the ambient model. -/
def V : Submodule ℝ (HatR N) where
  carrier := {x | x.2.1 ∈ D.S}
  add_mem' := fun hx hy => D.S.add_mem hx hy
  zero_mem' := D.S.zero_mem
  smul_mem' := fun a _ hx => D.S.smul_mem a hx

theorem finrank_V : Module.finrank ℝ D.V = Module.finrank ℝ D.S + 2 := by
  let f : D.V ≃ₗ[ℝ] (ℝ × D.S × ℝ) :=
    { toFun := fun v => (v.val.1, ⟨v.val.2.1, v.property⟩, v.val.2.2)
      invFun := fun z => ⟨(z.1, z.2.1.val, z.2.2), z.2.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [f.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  omega

def B : LinearMap.BilinForm ℝ D.V := (Q2R N).comp D.V.subtype D.V.subtype

theorem B_apply (x y : D.V) : D.B x y = Q2R N x.val y.val := rfl

theorem B_symm : D.B.IsSymm := ⟨fun x y => (Q2R_isSymm N).eq x.val y.val⟩

def e : D.V := ⟨eHatR N, D.S.zero_mem⟩

def c : D.V := ⟨(2, 0, 0), D.S.zero_mem⟩

def r : D.V := ⟨(-2, 0, 1), D.S.zero_mem⟩

theorem r_eq : D.r = D.e - (2 : ℝ) • D.c := by
  apply Subtype.ext
  change (-2, 0, 1) = (2, 0, 1) - (2 : ℝ) • ((2, 0, 0) : HatR N)
  norm_num

theorem B_ee : D.B D.e D.e = 2 := Q2R_eHatR_eHatR N

theorem B_ce : D.B D.c D.e = 1 := by simp [B_apply, Q2R_apply, c, e, eHatR]

theorem B_cc : D.B D.c D.c = 0 := by simp [B_apply, Q2R_apply, c]

theorem B_rr : D.B D.r D.r = -2 := by norm_num [B_apply, Q2R_apply, r]

/-- Restrict the screw motion, including its inverse. -/
def X : D.V ≃ₗ[ℝ] D.V where
  toFun x := ⟨XHatR D.R D.hR D.β x.val,
    D.S.add_mem (D.hRS _ x.property) (D.S.smul_mem _ D.hβ)⟩
  invFun x := ⟨(XHatR D.R D.hR D.β).symm x.val,
    D.hRinvS _ (D.S.sub_mem x.property (D.S.smul_mem _ D.hβ))⟩
  left_inv x := Subtype.ext ((XHatR D.R D.hR D.β).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((XHatR D.R D.hR D.β).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' a x := Subtype.ext (map_smul _ a x.val)

theorem X_isom (x y : D.V) : D.B (D.X x) (D.X y) = D.B x y :=
  XHatR_isom D.R D.hR D.β x.val y.val

theorem X_c : D.X D.c = D.c := by
  apply Subtype.ext
  change XHatR D.R D.hR D.β (2, 0, 0) = (2, 0, 0)
  simp [XHatR]

theorem X_pow_val (k : ℕ) (x : D.V) :
    ((D.X ^ k) x).val = ((XHatR D.R D.hR D.β) ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    exact congrArg (XHatR D.R D.hR D.β) ih

def J : D.V ≃ₗ[ℝ] D.V where
  toFun x := ⟨JHatR N x.val, D.S.neg_mem x.property⟩
  invFun x := ⟨(JHatR N).symm x.val, D.S.neg_mem x.property⟩
  left_inv x := Subtype.ext ((JHatR N).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((JHatR N).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' a x := Subtype.ext (map_smul _ a x.val)

theorem J_apply (x : D.V) : D.J x = D.B x D.e • D.e - x :=
  Subtype.ext (JHatR_eq_refl x.val)

theorem J_isom (x y : D.V) : D.B (D.J x) (D.J y) = D.B x y := JHatR_isom _ _

def σ : D.V ≃ₗ[ℝ] D.V :=
  HGM.Core.CoxeterTits.rootReflEquiv D.B D.r D.B_rr

theorem σ_apply (x : D.V) : D.σ x = x + D.B x D.r • D.r := rfl

theorem σ_isom (x y : D.V) : D.B (D.σ x) (D.σ y) = D.B x y :=
  HGM.Core.CoxeterTits.rootRefl_isometry D.B_symm D.B_rr x y

theorem σ_val (x : D.V) : (D.σ x).val = (2 * x.val.2.2, x.val.2.1, x.val.1 / 2) := by
  rw [σ_apply, Submodule.coe_add, Submodule.coe_smul, B_apply, Q2R_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [r] <;> ring

def Z : D.V ≃ₗ[ℝ] D.V := D.J * D.σ

theorem J_eq : D.J = D.Z * D.σ := by
  apply LinearEquiv.ext
  intro x
  change D.J x = D.J (D.σ (D.σ x))
  exact congrArg D.J (HGM.Core.CoxeterTits.rootRefl_involutive D.B_rr x).symm

theorem Z_val (x : D.V) : (D.Z x).val = (x.val.1, -x.val.2.1, x.val.2.2) := by
  change JHatR N (D.σ x).val = _
  rw [σ_val]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [JHatR]
  ring

theorem Z_c : D.Z D.c = D.c := by
  apply Subtype.ext
  simp [Z_val, c]

theorem Z_isom (x y : D.V) : D.B (D.Z x) (D.Z y) = D.B x y := by
  rw [Z, LinearEquiv.mul_apply, LinearEquiv.mul_apply, J_isom, σ_isom]

/-- Moment comparison in the ambient space, as in the universal ADE model. -/
def Moments (T : HGM.Triple) : Prop :=
  ∀ k : ℕ, Q2R N (eHatR N) (((XHatR D.R D.hR D.β) ^ k) (eHatR N)) =
    PowerSeries.coeff k (1 + T.functionSeries)

theorem moments_restrict {T : HGM.Triple} (hmom : D.Moments T) (k : ℕ) :
    D.B D.e ((D.X ^ k) D.e) = PowerSeries.coeff k (1 + T.functionSeries) := by
  rw [B_apply, X_pow_val]
  exact hmom k

/-- Matching moments and the dimension bound suffice to recover the entire
model, including the action on the last vector of the orbit basis. -/
theorem realization (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) :
    ∃ f : T.ModelSpace ≃ₗ[ℝ] D.V,
      (∀ u v, D.B (f u) (f v) = T.orthogonalForm u v) ∧ f T.e = D.e ∧
      (∀ v, f (T.system.X v) = D.X (f v)) ∧
      (∀ v, f (T.system.U v) = -D.J (f v)) := by
  apply marked_isometry_of_moments T hodd D.B D.B_symm D.X D.X_isom D.e
    (D.moments_restrict hmom) D.J D.J_apply
  rwa [D.finrank_V]

theorem B_c (x : D.V) : D.B D.c x = x.val.2.2 := by
  simp [B_apply, Q2R_apply, c]

theorem B_e (x : D.V) : D.B D.e x = x.val.2.2 + x.val.1 / 2 := by
  simp [B_apply, Q2R_apply, e, eHatR]
  ring

theorem B_nondegenerate : D.B.Nondegenerate := by
  have hr (x : D.V) (hx : ∀ y, D.B y x = 0) : x = 0 := by
    have ht : x.val.2.2 = 0 := D.B_c x ▸ hx D.c
    have hs : x.val.1 = 0 := by
      have h := hx D.e
      rw [B_e, ht] at h
      linarith
    have hu : x.val.2.1 = 0 := by
      have h := hx x
      rw [B_apply, Q2R_apply, ht, hs] at h
      exact inner_self_eq_zero.mp (show inner ℝ x.val.2.1 x.val.2.1 = 0 by linarith)
    exact Subtype.ext (Prod.ext hs (Prod.ext hu ht))
  exact ⟨fun x hx => hr x fun y => (D.B_symm.eq y x).trans (hx y), hr⟩

theorem orbit_span (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) :
    Submodule.span ℝ (Set.range fun i : ℕ => (D.X ^ i) D.e) = ⊤ := by
  obtain ⟨f, _, he, hX, _⟩ := D.realization T hodd hmom hdim
  have hp (i : ℕ) : f ((T.system.X ^ i) T.e) = (D.X ^ i) D.e := by
    induction i with
    | zero => exact he
    | succ i ih => rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hX, ih]
  apply top_unique
  rw [← ((orbitBasis T).map f).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.val, by rw [Module.Basis.map_apply, orbitBasis_apply, hp]⟩

theorem orbit_span_int (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) :
    Submodule.span ℝ (Set.range fun i : ℤ => (D.X ^ i) D.e) = ⊤ := by
  apply top_unique
  rw [← D.orbit_span T hodd hmom hdim]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i, rfl⟩

theorem orbit_separates (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) (v : D.V)
    (h : ∀ i : ℕ, D.B v ((D.X ^ i) D.e) = 0) : v = 0 := by
  have hker : ⊤ ≤ LinearMap.ker (D.B v) := by
    rw [← D.orbit_span T hodd hmom hdim, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact D.B_nondegenerate.1 v (fun w => hker (Submodule.mem_top : w ∈ ⊤))

private theorem intertwine_poly {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (f : U →ₗ[ℝ] W)
    (Y : U ≃ₗ[ℝ] U) (Y' : W ≃ₗ[ℝ] W) (hf : ∀ v, f (Y v) = Y' (f v))
    (p : Polynomial ℝ) (v : U) :
    f (Polynomial.aeval Y.toLinearMap p v) = Polynomial.aeval Y'.toLinearMap p (f v) := by
  have hp (i : ℕ) : f ((Y ^ i) v) = (Y' ^ i) (f v) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hf, ih]
  simp only [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree),
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    linearEquiv_toLinearMap_pow_apply, hp]

theorem annihilates (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) (v : D.V) :
    Polynomial.aeval D.X.toLinearMap (charpolyX T) v = 0 := by
  obtain ⟨f, _, _, hX, _⟩ := D.realization T hodd hmom hdim
  obtain ⟨u, rfl⟩ := f.surjective v
  have h := intertwine_poly f.toLinearMap T.system.X D.X hX (charpolyX T) u
  rw [aeval_charpolyX_eq_zero, map_zero] at h
  exact h.symm

/-- In the ambient notation this removes the annihilator hypothesis of
`universal_ade_vertical_thin`. -/
theorem annihilates_vertical (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) (v : HatR N) (hv : v.2.1 ∈ D.S) :
    Polynomial.aeval (XHatR D.R D.hR D.β).toLinearMap T.delta v = 0 := by
  have h := intertwine_poly D.V.subtype D.X (XHatR D.R D.hR D.β) (fun _ => rfl)
    (charpolyX T) ⟨v, hv⟩
  rw [D.annihilates T hodd hmom hdim, map_zero, charpolyX, map_neg, LinearMap.neg_apply] at h
  exact neg_eq_zero.mp h.symm

theorem X_zpow_val (i : ℤ) (x : D.V) :
    ((D.X ^ i) x).val = ((XHatR D.R D.hR D.β) ^ i) x.val := by
  rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
  · exact D.X_pow_val k x
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  apply ((XHatR D.R D.hR D.β) ^ k).injective
  rw [← D.X_pow_val]
  simp only [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]

/-- The real span in the ambient space is precisely the prescribed vertical subspace. -/
theorem ambient_orbit_span (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) :
    D.V = Submodule.span ℝ (Set.range fun i : ℤ => ((XHatR D.R D.hR D.β) ^ i) (eHatR N)) := by
  let W := Submodule.span ℝ (Set.range fun i : ℤ => ((XHatR D.R D.hR D.β) ^ i) (eHatR N))
  have hle : ⊤ ≤ W.comap D.V.subtype := by
    rw [← D.orbit_span_int T hodd hmom hdim, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ((D.X ^ i) D.e).val ∈ W
    rw [X_zpow_val]
    exact Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · intro v hv
    exact hle (Submodule.mem_top : (⟨v, hv⟩ : D.V) ∈ ⊤)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change ((XHatR D.R D.hR D.β) ^ i) D.e.val ∈ D.V
    rw [← D.X_zpow_val]
    exact ((D.X ^ i) D.e).property

/-- The rotation orbit of the translation spans the middle coordinate. -/
theorem rotation_orbit_span (T : HGM.Triple) (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) :
    D.S = Submodule.span ℝ (Set.range fun i : ℤ => (D.R ^ i) D.β) := by
  let W := Submodule.span ℝ (Set.range fun i : ℤ => (D.R ^ i) D.β)
  let mid : D.V →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun v => v.val.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : ⊤ ≤ W.comap mid := by
    rw [← D.orbit_span T hodd hmom hdim, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ((D.X ^ i) D.e).val.2.1 ∈ W
    rw [X_pow_val]
    change (((XHatR D.R D.hR D.β) ^ i) (eHatR N)).2.1 ∈ W
    rw [XHatR_pow_eHatR]
    change ∑ k ∈ Finset.range i, (D.R ^ k) D.β ∈ W
    apply W.sum_mem
    intro k _
    exact Submodule.subset_span ⟨(k : ℤ), rfl⟩
  apply le_antisymm
  · intro v hv
    exact hle (Submodule.mem_top : (⟨(0, v, 0), hv⟩ : D.V) ∈ ⊤)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hp (g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
        (hg : ∀ u ∈ D.S, g u ∈ D.S) (k : ℕ) : (g ^ k) D.β ∈ D.S := by
      induction k with
      | zero => exact D.hβ
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact hg _ ih
    rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
    · exact hp D.R D.hRS k
    change (D.R ^ (-(k : ℤ))) D.β ∈ D.S
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hp D.R⁻¹ D.hRinvS k

end Data

end HGM.Lorentzian.VerticalRealization
