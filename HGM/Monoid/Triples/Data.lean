import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.TransferMinimality
import HGM.Core.Model.Lorentz

/-!
# Unit-circle triples and their canonical reversible linear systems

Part I reserves the word defect for unit-circle polynomials.
The older, more general reciprocal defects remain available as `HGM.CorePoly`.
The subtypes below impose the new root condition explicitly. The polynomial
constructor shows that this presentation includes every monic real polynomial
allowed by the paper's definition, without adding a reciprocity hypothesis.
-/

noncomputable section

namespace HGM.Monoid.Triples

abbrev CorePoly := {p : HGM.CorePoly // HGM.UnitCircle.UnitCircleRoots p.poly}

namespace CorePoly

abbrev toDefect (p : CorePoly) : HGM.CorePoly := p.val
abbrev poly (p : CorePoly) : Polynomial ℝ := p.toDefect.poly
theorem unitCircle (p : CorePoly) : HGM.UnitCircle.UnitCircleRoots p.poly := p.property

/-- The literal monic/unit-circle/no-endpoint-zero definition of a defect. -/
def ofPolynomial (p : Polynomial ℝ) (hm : p.Monic)
    (hu : HGM.UnitCircle.UnitCircleRoots p)
    (h₁ : p.eval 1 ≠ 0) (hm₁ : p.eval (-1) ≠ 0) : CorePoly := by
  let h := HGM.UnitCircle.exists_corePolyProduct hm hu h₁ hm₁
  let n := Classical.choose h
  have hn : p = HGM.FunctionGroup.defectProduct n := Classical.choose_spec h
  exact ⟨HGM.FunctionGroup.productDefect n, by
    change HGM.UnitCircle.UnitCircleRoots (HGM.FunctionGroup.defectProduct n)
    rw [← hn]
    exact hu⟩

@[simp] theorem ofPolynomial_poly (p : Polynomial ℝ) (hm hu h₁ hm₁) :
    (ofPolynomial p hm hu h₁ hm₁).poly = p := by
  exact (Classical.choose_spec (HGM.UnitCircle.exists_corePolyProduct hm hu h₁ hm₁)).symm

theorem reciprocal (p : CorePoly) : p.poly.reverse = p.poly := p.toDefect.reciprocal
theorem even_degree (p : CorePoly) : Even p.poly.natDegree := p.toDefect.even_degree

end CorePoly

abbrev Triple := {T : HGM.Triple // T.UnitCircle}

namespace Triple

abbrev toTriple (T : Triple) : HGM.Triple := T.val
theorem unitCircle (T : Triple) : T.toTriple.UnitCircle := T.property
abbrev p (T : Triple) : CorePoly := ⟨T.toTriple.p, T.unitCircle.1⟩
abbrev q (T : Triple) : CorePoly := ⟨T.toTriple.q, T.unitCircle.2⟩
abbrev d (T : Triple) : ℕ := T.toTriple.d
abbrev Admissible (T : Triple) : Prop := T.toTriple.Admissible
abbrev Base (T : Triple) : Prop := T.toTriple.Base
abbrev ModelSpace (T : Triple) := T.toTriple.ModelSpace
abbrev system (T : Triple) : HGM.Reversible.System T.ModelSpace := T.toTriple.system

/-- A triple from the exact defect, coprimality and degree data of the paper. -/
def ofCorePolys (p q : CorePoly) (d : ℕ) (hc : IsCoprime p.poly q.poly)
    (hp : p.poly.natDegree < d) (hq : q.poly.natDegree ≤ d) : Triple :=
  ⟨⟨p.toDefect, q.toDefect, d, hc, hp, hq⟩, p.unitCircle, q.unitCircle⟩

end Triple
end HGM.Monoid.Triples

namespace HGM.Triple

/-- The canonical sequence realization is reduced before any positivity or
unit-circle hypothesis is imposed. -/
theorem system_reversible_reduced (T : HGM.Triple) : HGM.Reversible.Reduced T.system :=
  ⟨T.system_reachable, T.system_observable⟩

/-- Both endpoint spectral exclusions hold for the canonical realization.
Together with minimality this is `prop:triple-system`'s Standing assertion. -/
theorem system_levelt_standing (T : HGM.Triple) : HGM.Reversible.Standing T.system := by
  refine ⟨T.system_reversible_reduced, ?_, ?_⟩
  · simpa only [T.model_one_add_X_equiv_apply] using T.model_one_add_X_equiv.bijective
  · have hi : Function.Injective
        ((LinearMap.id : T.ModelSpace →ₗ[ℝ] T.ModelSpace) + T.system.A.toLinearMap) := by
      apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro v hv
      apply T.model_A_no_neg_one v
      change v + T.system.A v = 0 at hv
      exact eq_neg_of_add_eq_zero_right hv
    exact (LinearEquiv.ofInjectiveEndo
      ((LinearMap.id : T.ModelSpace →ₗ[ℝ] T.ModelSpace) + T.system.A.toLinearMap) hi).bijective

end HGM.Triple

namespace HGM.Monoid.Triples.Triple

theorem system_reduced (T : Triple) : HGM.Reversible.Reduced T.system :=
  T.toTriple.system_reversible_reduced

theorem system_standing (T : Triple) : HGM.Reversible.Standing T.system :=
  T.toTriple.system_levelt_standing

end HGM.Monoid.Triples.Triple
