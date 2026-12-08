import HGM.Core.Zariski.Linear
import HGM.Core.Lattices.Index
import Mathlib.Tactic.Group
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Push

/-! # Transport and finite central extensions of actual Zariski closures -/

noncomputable section

namespace HGM

/-- Conjugation of automorphism groups by a linear equivalence. -/
def linearAutConj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    (V ≃ₗ[K] V) ≃* (W ≃ₗ[K] W) where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' f g := by ext x; simp

@[simp] theorem linearAutConj_apply {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (g : V ≃ₗ[K] V) (x : W) :
    linearAutConj e g x = e (g (e.symm x)) := rfl

/-- Polynomial coordinates commute with simultaneous change of basis. -/
theorem Zariski.linearCoord_conjugate {K V W n : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype n] [DecidableEq n] (b : Module.Basis n K V) (e : V ≃ₗ[K] W)
    (g : V ≃ₗ[K] V) :
    Zariski.linearCoord (b.map e) (linearAutConj e g) = Zariski.linearCoord b g := by
  funext i
  rcases i with ⟨d, i, j⟩
  cases d <;> simp [Zariski.linearCoord_forward, Zariski.linearCoord_inverse,
    Module.Basis.map, linearAutConj]

/-- Conjugation carries actual polynomial closure to the transported basis. -/
theorem Zariski.linearClosure_conjugate {K V W n : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype n] [DecidableEq n] (b : Module.Basis n K V) (e : V ≃ₗ[K] W)
    (Γ : Subgroup (V ≃ₗ[K] V)) :
    (Zariski.linearClosure b Γ).map (linearAutConj e).toMonoidHom =
      Zariski.linearClosure (b.map e) (Γ.map (linearAutConj e).toMonoidHom) := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    apply (Zariski.mem_linearClosure_iff _ _ _).mpr
    intro P hP
    have hvan : ∀ h ∈ Γ, MvPolynomial.eval (Zariski.linearCoord b h) P = 0 := by
      intro h hh
      simpa only [Zariski.linearCoord_conjugate] using hP (linearAutConj e h) ⟨h, hh, rfl⟩
    change MvPolynomial.eval (Zariski.linearCoord (b.map e) (linearAutConj e f)) P = 0
    rw [Zariski.linearCoord_conjugate]
    exact (Zariski.mem_linearClosure_iff b Γ f).mp hf P hvan
  · intro hg
    refine ⟨(linearAutConj e).symm g, ?_, (linearAutConj e).apply_symm_apply g⟩
    apply (Zariski.mem_linearClosure_iff _ _ _).mpr
    intro P hP
    have hcoord := Zariski.linearCoord_conjugate b e ((linearAutConj e).symm g)
    rw [(linearAutConj e).apply_symm_apply] at hcoord
    rw [← hcoord]
    apply (Zariski.mem_linearClosure_iff _ _ _).mp hg P
    rintro _ ⟨h, hh, rfl⟩
    change MvPolynomial.eval (Zariski.linearCoord (b.map e) (linearAutConj e h)) P = 0
    rw [Zariski.linearCoord_conjugate]
    exact hP h hh

end HGM
namespace HGM.Zariski

open Module Polynomial

variable {K V n m : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Coordinate changes between finite bases are polynomial in both forward
and inverse matrix entries. -/
def basisChangePolys (b : Basis n K V) (c : Basis m K V) :
    Bool × m × m → MvPolynomial (Bool × n × n) K
  | (flag, i, j) => ∑ l, ∑ k,
      MvPolynomial.C (b.repr (c j) l) * MvPolynomial.X (flag, k, l) *
        MvPolynomial.C (c.repr (b k) i)

omit [DecidableEq n] in
theorem observation_basis_expansion (b : Basis n K V) (l : V →ₗ[K] K) (x : V) :
    l x = ∑ i, b.repr x i * l (b i) := by
  have h := congrArg l (b.sum_repr x)
  simpa only [map_sum, map_smul, smul_eq_mul] using h.symm

omit [Fintype m] [DecidableEq m] in
omit [DecidableEq n] in
theorem basisChange_formula (b : Basis n K V) (c : Basis m K V)
    (F : V →ₗ[K] V) (i j : m) :
    c.repr (F (c j)) i = ∑ l, ∑ k,
      b.repr (c j) l * b.repr (F (b l)) k * c.repr (b k) i := by
  have h := observation_basis_expansion b ((c.coord i).comp F) (c j)
  simp only [LinearMap.comp_apply, Module.Basis.coord_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro l _
  have hi := observation_basis_expansion b (c.coord i) (F (b l))
  simp only [Module.Basis.coord_apply] at hi
  rw [hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem eval_basisChangePolys (b : Basis n K V) (c : Basis m K V)
    (g : V ≃ₗ[K] V) (i : Bool × m × m) :
    linearCoord c g i = MvPolynomial.eval (linearCoord b g) (basisChangePolys b c i) := by
  rcases i with ⟨flag, i, j⟩
  cases flag <;> simp only [basisChangePolys, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, linearCoord_forward, linearCoord_inverse]
  · exact basisChange_formula b c g.toLinearMap i j
  · exact basisChange_formula b c g.symm.toLinearMap i j

set_option maxHeartbeats 1000000 in
/-- The actual polynomial-vanishing closure is independent of the chosen
finite coordinates. This lets cyclic-basis density return to the canonical
initial-value coordinates used by the even theorem. -/
theorem linearClosure_basis_independent (b : Basis n K V) (c : Basis m K V)
    (Γ : Subgroup (V ≃ₗ[K] V)) : linearClosure b Γ = linearClosure c Γ := by
  apply le_antisymm
  · intro g hg
    apply (mem_linearClosure_iff c Γ g).mpr
    intro P hP
    have hvan : ∀ h ∈ Γ, MvPolynomial.eval (linearCoord b h)
        (pullback (basisChangePolys b c) P) = 0 := by
      intro h hh
      rw [eval_pullback]
      simpa only [← eval_basisChangePolys b c h] using hP h hh
    have h := (mem_linearClosure_iff b Γ g).mp hg (pullback (basisChangePolys b c) P) hvan
    rw [eval_pullback] at h
    simpa only [← eval_basisChangePolys b c g] using h
  · intro g hg
    apply (mem_linearClosure_iff b Γ g).mpr
    intro P hP
    have hvan : ∀ h ∈ Γ, MvPolynomial.eval (linearCoord c h)
        (pullback (basisChangePolys c b) P) = 0 := by
      intro h hh
      rw [eval_pullback]
      simpa only [← eval_basisChangePolys c b h] using hP h hh
    have h := (mem_linearClosure_iff c Γ g).mp hg (pullback (basisChangePolys c b) P) hvan
    rw [eval_pullback] at h
    simpa only [← eval_basisChangePolys c b g] using h

end HGM.Zariski


namespace HGM.Zariski

open Module

variable {K α V W n m : Type*} [Field K]

/-- Finite unions commute with polynomial-vanishing closure. -/
theorem closure_union (coord : α → n → K) (s t : Set α) :
    closure coord (s ∪ t) = closure coord s ∪ closure coord t := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hs : x ∈ closure coord s
    · exact Or.inl hs
    by_cases ht : x ∈ closure coord t
    · exact Or.inr ht
    simp only [closure, Set.mem_setOf_eq, not_forall] at hs ht
    obtain ⟨P, hPs, hPx⟩ := hs
    obtain ⟨Q, hQt, hQx⟩ := ht
    have hzero := hx (P * Q) (by
      intro y hy
      rcases hy with hy | hy
      · rw [map_mul, hPs y hy, zero_mul]
      · rw [map_mul, hQt y hy, mul_zero])
    exact False.elim ((mul_ne_zero hPx hQx) (by simpa only [map_mul] using hzero))
  · intro x hx
    rcases hx with hx | hx
    · exact closure_mono coord Set.subset_union_left hx
    · exact closure_mono coord Set.subset_union_right hx

section Linear

variable [AddCommGroup V] [Module K V] [Fintype n] [DecidableEq n]

/-- Left translation is polynomial in forward and inverse coordinates. -/
theorem linearCoord_mul_left (b : Basis n K V) (g h : V ≃ₗ[K] V)
    (i : Bool × n × n) :
    linearCoord b (g * h) i = MvPolynomial.eval (linearCoord b h)
      (leftPolys (matrixOfEquiv b g) i) := by
  simpa only [linearCoord, map_mul] using
    matrixCoord_mul_left (matrixOfEquiv b g) (matrixOfEquiv b h) i

/-- Actual polynomial closure commutes with left translation. -/
theorem closure_image_left_mul (b : Basis n K V) (g : V ≃ₗ[K] V)
    (s : Set (V ≃ₗ[K] V)) :
    closure (linearCoord b) ((fun h => g * h) '' s) =
      (fun h => g * h) '' closure (linearCoord b) s := by
  apply Set.Subset.antisymm
  · intro h hh
    refine ⟨g⁻¹ * h, ?_, by simp⟩
    apply map_mem_closure (linearCoord b) (linearCoord b) (fun h => g⁻¹ * h)
      (leftPolys (matrixOfEquiv b g⁻¹)) (linearCoord_mul_left b g⁻¹)
      (s := (fun h => g * h) '' s) (t := s) _ hh
    rintro _ ⟨h, hs, rfl⟩
    simpa using hs
  · rintro _ ⟨h, hh, rfl⟩
    exact map_mem_closure (linearCoord b) (linearCoord b) (fun h => g * h)
      (leftPolys (matrixOfEquiv b g)) (linearCoord_mul_left b g)
      (s := s) (t := (fun h => g * h) '' s)
      (fun h hs => ⟨h, hs, rfl⟩) hh

/-- Conjugation may use any finite coordinate bases on source and target. -/
theorem linearClosure_conjugate_basis [AddCommGroup W] [Module K W]
    [Fintype m] [DecidableEq m] (b : Basis n K V) (c : Basis m K W)
    (e : V ≃ₗ[K] W) (Γ : Subgroup (V ≃ₗ[K] V)) :
    (linearClosure b Γ).map (HGM.linearAutConj e).toMonoidHom =
      linearClosure c (Γ.map (HGM.linearAutConj e).toMonoidHom) := by
  rw [linearClosure_conjugate, linearClosure_basis_independent (b.map e) c]

end Linear

end HGM.Zariski

namespace HGM

section CentralExtension

variable {G : Type*} [Group G]

/-- Adjoining a central involution is the union of the original subgroup
and one scalar coset. -/
def centralExtension (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) : Subgroup G where
  carrier := {g | g ∈ H ∨ z * g ∈ H}
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    intro g h hg hh
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · exact Or.inl (H.mul_mem hg hh)
    · right
      have heq : z * (g * h) = g * (z * h) := by rw [← mul_assoc, hc g, mul_assoc]
      rw [heq]
      exact H.mul_mem hg hh
    · exact Or.inr (by simpa only [mul_assoc] using H.mul_mem hg hh)
    · left
      have heq : (z * g) * (z * h) = g * h := by
        calc
          (z * g) * (z * h) = z * (g * z) * h := by simp only [mul_assoc]
          _ = z * (z * g) * h := by rw [← hc g]
          _ = g * h := by rw [← mul_assoc z z g, hz, one_mul]
      rw [← heq]
      exact H.mul_mem hg hh
  inv_mem' := by
    intro g hg
    rcases hg with hg | hg
    · exact Or.inl (H.inv_mem hg)
    · right
      have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
      have heq : z * g⁻¹ = (z * g)⁻¹ := by
        calc
          z * g⁻¹ = g⁻¹ * z := hc _
          _ = (z * g)⁻¹ := by rw [mul_inv_rev, hzi]
      rw [heq]
      exact H.inv_mem hg

theorem le_centralExtension (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) : H ≤ centralExtension H z hz hc := fun _ h => Or.inl h

theorem mem_centralExtension_self (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) : z ∈ centralExtension H z hz hc :=
  Or.inr (by simpa only [hz] using H.one_mem)

theorem centralExtension_carrier (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) :
    (centralExtension H z hz hc : Set G) = (H : Set G) ∪ (fun g => z * g) '' (H : Set G) := by
  ext g
  change (g ∈ H ∨ z * g ∈ H) ↔ g ∈ H ∨ ∃ h ∈ H, z * h = g
  constructor
  · rintro (hg | hg)
    · exact Or.inl hg
    · exact Or.inr ⟨z * g, hg, by rw [← mul_assoc, hz, one_mul]⟩
  · rintro (hg | ⟨h, hh, rfl⟩)
    · exact Or.inl hg
    · exact Or.inr (by simpa only [← mul_assoc, hz, one_mul] using hh)

theorem centralExtension_eq_sup_zpowers (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) :
    centralExtension H z hz hc = H ⊔ Subgroup.zpowers z := by
  have hLH : H ≤ H ⊔ Subgroup.zpowers z := le_sup_left
  have hRH : Subgroup.zpowers z ≤ H ⊔ Subgroup.zpowers z := le_sup_right
  apply le_antisymm
  · intro g hg
    rcases hg with hg | hg
    · exact hLH hg
    · have hzmem : z ∈ H ⊔ Subgroup.zpowers z := hRH (Subgroup.mem_zpowers z)
      have h := (H ⊔ Subgroup.zpowers z).mul_mem hzmem (hLH hg)
      simpa only [← mul_assoc, hz, one_mul] using h
  · exact sup_le (le_centralExtension H z hz hc)
      (Subgroup.zpowers_le.mpr (mem_centralExtension_self H z hz hc))

/-- The actual relative index of adjoining a central involution is one or two. -/
theorem relIndex_centralExtension_eq_one_or_two (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) :
    H.relIndex (centralExtension H z hz hc) = 1 ∨
      H.relIndex (centralExtension H z hz hc) = 2 := by
  by_cases hzH : z ∈ H
  · left
    apply Subgroup.relIndex_eq_one.mpr
    intro g hg
    rcases hg with hg | hg
    · exact hg
    · have h := H.mul_mem hzH hg
      simpa only [← mul_assoc, hz, one_mul] using h
  · right
    apply Subgroup.relIndex_eq_two_iff_exists_notMem_and'.mpr
    exact ⟨z, mem_centralExtension_self H z hz hc, hzH, fun _ h => h.symm⟩

theorem centralExtension_commensurable (H : Subgroup G) (z : G) (hz : z * z = 1)
    (hc : ∀ g : G, z * g = g * z) : H.Commensurable (centralExtension H z hz hc) := by
  constructor
  · rcases relIndex_centralExtension_eq_one_or_two H z hz hc with h | h <;> omega
  · rw [Subgroup.relIndex_eq_one.mpr (le_centralExtension H z hz hc)]
    exact one_ne_zero

end CentralExtension

end HGM

namespace HGM.Zariski

open Module

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]

/-- Polynomial closure commutes with adjoining a central involution. -/
theorem linearClosure_centralExtension (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (z : V ≃ₗ[K] V) (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z) :
    linearClosure b (HGM.centralExtension Γ z hz hc) =
      HGM.centralExtension (linearClosure b Γ) z hz hc := by
  apply Subgroup.ext
  intro g
  rw [mem_linearClosure_iff]
  rw [HGM.centralExtension_carrier, closure_union, closure_image_left_mul]
  have hset : closure (linearCoord b) (Γ : Set _) = (linearClosure b Γ : Set _) := by
    ext h
    exact (mem_linearClosure_iff b Γ h).symm
  rw [hset, ← HGM.centralExtension_carrier (linearClosure b Γ) z hz hc]
  rfl

theorem linearClosure_sup_zpowers (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (z : V ≃ₗ[K] V) (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z) :
    linearClosure b (Γ ⊔ Subgroup.zpowers z) = linearClosure b Γ ⊔ Subgroup.zpowers z := by
  rw [← HGM.centralExtension_eq_sup_zpowers Γ z hz hc,
    linearClosure_centralExtension, HGM.centralExtension_eq_sup_zpowers]

theorem linearClosure_commensurable_sup_zpowers (b : Basis n K V)
    (Γ : Subgroup (V ≃ₗ[K] V)) (z : V ≃ₗ[K] V) (hz : z * z = 1)
    (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z) :
    (linearClosure b Γ).Commensurable (linearClosure b (Γ ⊔ Subgroup.zpowers z)) := by
  rw [← HGM.centralExtension_eq_sup_zpowers Γ z hz hc, linearClosure_centralExtension]
  exact HGM.centralExtension_commensurable _ z hz hc

end HGM.Zariski

namespace HGM.Zariski

open Module

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]

/-- The two actual closures have relative index one or two after adjoining
a central involution. -/
theorem linearClosure_relIndex_sup_zpowers_eq_one_or_two
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (z : V ≃ₗ[K] V)
    (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z) :
    (linearClosure b Γ).relIndex (linearClosure b (Γ ⊔ Subgroup.zpowers z)) = 1 ∨
      (linearClosure b Γ).relIndex (linearClosure b (Γ ⊔ Subgroup.zpowers z)) = 2 := by
  rw [linearClosure_sup_zpowers b Γ z hz hc,
    ← HGM.centralExtension_eq_sup_zpowers _ z hz hc]
  exact HGM.relIndex_centralExtension_eq_one_or_two _ z hz hc

theorem linearClosure_relIndex_sup_zpowers_le_two
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) (z : V ≃ₗ[K] V)
    (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z) :
    (linearClosure b Γ).relIndex (linearClosure b (Γ ⊔ Subgroup.zpowers z)) ≤ 2 := by
  rcases linearClosure_relIndex_sup_zpowers_eq_one_or_two b Γ z hz hc with h | h <;> omega

/-- Equal scalar extensions give commensurable actual algebraic closures. -/
theorem linearClosure_commensurable_of_sup_zpowers_eq
    (b : Basis n K V) (Γ Δ : Subgroup (V ≃ₗ[K] V)) (z : V ≃ₗ[K] V)
    (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z)
    (hΓΔ : Γ ⊔ Subgroup.zpowers z = Δ ⊔ Subgroup.zpowers z) :
    (linearClosure b Γ).Commensurable (linearClosure b Δ) := by
  have hΓ := linearClosure_commensurable_sup_zpowers b Γ z hz hc
  have hΔ := linearClosure_commensurable_sup_zpowers b Δ z hz hc
  rw [hΓΔ] at hΓ
  exact hΓ.trans hΔ.symm

omit [Fintype n] [DecidableEq n] in
/-- The scalar `-I` is a central involution, including in zero dimension. -/
theorem negAut_mul_self : (LinearEquiv.neg K : V ≃ₗ[K] V) * LinearEquiv.neg K = 1 := by
  ext x
  simp [LinearEquiv.neg_apply]

omit [Fintype n] [DecidableEq n] in
theorem negAut_central (g : V ≃ₗ[K] V) :
    (LinearEquiv.neg K : V ≃ₗ[K] V) * g = g * LinearEquiv.neg K := by
  ext x
  simp [LinearEquiv.neg_apply, map_neg]

/-- Actual closure of the union `Γ ∪ (-Γ)` equals the union of the two
corresponding cosets of its actual closure. -/
theorem closure_union_neg (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) :
    closure (linearCoord b) ((Γ : Set _) ∪
      (fun g => (LinearEquiv.neg K : V ≃ₗ[K] V) * g) '' (Γ : Set _)) =
    (linearClosure b Γ : Set _) ∪
      (fun g => (LinearEquiv.neg K : V ≃ₗ[K] V) * g) '' (linearClosure b Γ : Set _) := by
  rw [closure_union, closure_image_left_mul]
  have h : closure (linearCoord b) (Γ : Set _) = (linearClosure b Γ : Set _) := by
    ext g
    exact (mem_linearClosure_iff b Γ g).symm
  rw [h]

theorem linearClosure_sup_neg (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) :
    linearClosure b (Γ ⊔ Subgroup.zpowers (LinearEquiv.neg K : V ≃ₗ[K] V)) =
      linearClosure b Γ ⊔ Subgroup.zpowers (LinearEquiv.neg K : V ≃ₗ[K] V) :=
  linearClosure_sup_zpowers b Γ _ negAut_mul_self negAut_central

theorem linearClosure_commensurable_sup_neg (b : Basis n K V)
    (Γ : Subgroup (V ≃ₗ[K] V)) :
    (linearClosure b Γ).Commensurable
      (linearClosure b (Γ ⊔ Subgroup.zpowers (LinearEquiv.neg K : V ≃ₗ[K] V))) :=
  linearClosure_commensurable_sup_zpowers b Γ _ negAut_mul_self negAut_central

/-- Intersecting the pulled-back closures with a fixed lattice stabilizer
preserves their finite-index comparison. -/
theorem integral_ambient_commensurable_of_sup_zpowers_eq
    {R : Type*} [Group R] (b : Basis n K V) (Γ Δ : Subgroup (V ≃ₗ[K] V))
    (z : V ≃ₗ[K] V) (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z)
    (hΓΔ : Γ ⊔ Subgroup.zpowers z = Δ ⊔ Subgroup.zpowers z)
    (ρ : R →* (V ≃ₗ[K] V)) (L : Subgroup R) :
    ((linearClosure b Γ).comap ρ ⊓ L).Commensurable
      ((linearClosure b Δ).comap ρ ⊓ L) :=
  HGM.Core.LatticeIndex.commensurable_inf_right
    (HGM.Core.LatticeIndex.commensurable_comap
      (linearClosure_commensurable_of_sup_zpowers_eq b Γ Δ z hz hc hΓΔ) ρ) L

/-- Infinite relative index transfers through the common arithmetic
ambient obtained from the two actual closures and one lattice stabilizer. -/
theorem integral_relIndex_eq_zero_iff_of_sup_zpowers_eq
    {R : Type*} [Group R] (b : Basis n K V) (Γ Δ : Subgroup (V ≃ₗ[K] V))
    (z : V ≃ₗ[K] V) (hz : z * z = 1) (hc : ∀ g : V ≃ₗ[K] V, z * g = g * z)
    (hΓΔ : Γ ⊔ Subgroup.zpowers z = Δ ⊔ Subgroup.zpowers z)
    (ρ : R →* (V ≃ₗ[K] V)) (L J : Subgroup R) :
    J.relIndex ((linearClosure b Γ).comap ρ ⊓ L) = 0 ↔
      J.relIndex ((linearClosure b Δ).comap ρ ⊓ L) = 0 :=
  HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
    (integral_ambient_commensurable_of_sup_zpowers_eq b Γ Δ z hz hc hΓΔ ρ L)

end HGM.Zariski
