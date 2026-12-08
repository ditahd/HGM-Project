import HGM.Monoid.Systems.FormsBasic
import HGM.Monoid.Systems.SequencesCyclicity

/-!
# The normalized form of every reduced reversible linear system

This is Proposition `prop:levelt-form` of Part I. The form is
constructed for every reduced system. Nondegeneracy is a separate conclusion
under the spectral coprimality hypothesis.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The normalized invariant form of a reduced system, including degenerate
systems such as the one-dimensional unit. -/
def normalizedForm (S : System V) (h : Reduced S) : LinearMap.BilinForm ℝ V :=
  S.invariantForm h.laurentCyclic

/-- The odd-type normalization `Q = -Ω`. -/
def orthogonalForm (S : System V) (h : Reduced S) : LinearMap.BilinForm ℝ V :=
  -normalizedForm S h

@[simp] theorem normalizedForm_e_left (S : System V) (h : Reduced S) (v : V) :
    normalizedForm S h S.e v = S.φ v := S.invariantForm_e_left h.laurentCyclic v

theorem normalizedForm_skew (S : System V) (h : Reduced S) (u v : V) :
    normalizedForm S h u v = -S.ν * normalizedForm S h v u :=
  S.invariantForm_skew h.laurentCyclic u v

theorem normalizedForm_A (S : System V) (h : Reduced S) (u v : V) :
    normalizedForm S h (S.A u) (S.A v) = normalizedForm S h u v :=
  S.invariantForm_A h.laurentCyclic u v

theorem normalizedForm_B (S : System V) (h : Reduced S) (u v : V) :
    normalizedForm S h (S.B u) (S.B v) = normalizedForm S h u v :=
  S.invariantForm_B h.laurentCyclic u v

theorem normalizedForm_U (S : System V) (h : Reduced S) (u v : V) :
    normalizedForm S h (S.U u) (S.U v) = normalizedForm S h u v :=
  S.invariantForm_U h.laurentCyclic u v

theorem normalizedForm_X (S : System V) (h : Reduced S) (u v : V) :
    normalizedForm S h (S.X u) (S.X v) = normalizedForm S h u v :=
  invariantForm_X S h.laurentCyclic u v

theorem normalizedForm_E (S : System V) (h : Reduced S) (u v : V) :
    normalizedForm S h (S.E u) (S.E v) = -S.ν * normalizedForm S h u v :=
  invariantForm_E S h.laurentCyclic u v

theorem normalizedForm_unique (S : System V) (h : Reduced S)
    (B : LinearMap.BilinForm ℝ V)
    (hA : ∀ u v, B (S.A u) (S.A v) = B u v)
    (he : ∀ v, B S.e v = S.φ v) : B = normalizedForm S h :=
  normalized_bilinear_eq S h.laurentCyclic B hA he

/-- Existence and uniqueness need no spectral exclusions. -/
theorem existsUnique_normalizedForm (S : System V) (h : Reduced S) :
    ∃! B : LinearMap.BilinForm ℝ V,
      (∀ u v, B (S.A u) (S.A v) = B u v) ∧ (∀ v, B S.e v = S.φ v) :=
  existsUnique_normalized_form_of_laurentCyclic S h.laurentCyclic

theorem normalizedForm_nondegenerate_of_coprime (S : System V) (h : Reduced S)
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    (normalizedForm S h).Nondegenerate :=
  normalized_form_nondegenerate_of_coprime S h.laurentCyclic hcop

theorem normalizedForm_symmetric (S : System V) (h : Reduced S) (hν : S.ν = -1) :
    (normalizedForm S h).IsSymm := S.invariantForm_symmetric h.laurentCyclic hν

theorem normalizedForm_alternating (S : System V) (h : Reduced S) (hν : S.ν = 1) :
    (normalizedForm S h).IsAlt := S.invariantForm_alternating h.laurentCyclic hν

@[simp] theorem orthogonalForm_apply (S : System V) (h : Reduced S) (u v : V) :
    orthogonalForm S h u v = -normalizedForm S h u v := rfl

@[simp] theorem orthogonalForm_e_left (S : System V) (h : Reduced S) (v : V) :
    orthogonalForm S h S.e v = S.μ v := S.orthogonalForm_e_left h.laurentCyclic v

theorem orthogonalForm_e_e (S : System V) (h : Reduced S) (hν : S.ν = -1) :
    orthogonalForm S h S.e S.e = 2 := S.orthogonalForm_e_e h.laurentCyclic hν

theorem orthogonalForm_symmetric (S : System V) (h : Reduced S) (hν : S.ν = -1) :
    (orthogonalForm S h).IsSymm := S.orthogonalForm_symmetric h.laurentCyclic hν

theorem U_orthogonal_reflection (S : System V) (h : Reduced S) (hν : S.ν = -1)
    (v : V) : S.U v = v - (orthogonalForm S h v S.e) • S.e :=
  S.U_reflection h.laurentCyclic hν v

theorem orthogonalForm_A (S : System V) (h : Reduced S) (u v : V) :
    orthogonalForm S h (S.A u) (S.A v) = orthogonalForm S h u v :=
  S.orthogonalForm_A h.laurentCyclic u v

theorem orthogonalForm_B (S : System V) (h : Reduced S) (u v : V) :
    orthogonalForm S h (S.B u) (S.B v) = orthogonalForm S h u v :=
  S.orthogonalForm_B h.laurentCyclic u v

theorem orthogonalForm_U (S : System V) (h : Reduced S) (u v : V) :
    orthogonalForm S h (S.U u) (S.U v) = orthogonalForm S h u v :=
  S.orthogonalForm_U h.laurentCyclic u v

theorem orthogonalForm_X (S : System V) (h : Reduced S) (u v : V) :
    orthogonalForm S h (S.X u) (S.X v) = orthogonalForm S h u v := by
  simp only [orthogonalForm_apply, normalizedForm_X]

theorem orthogonalForm_E (S : System V) (h : Reduced S) (hν : S.ν = -1) (u v : V) :
    orthogonalForm S h (S.E u) (S.E v) = orthogonalForm S h u v := by
  simp only [orthogonalForm_apply, normalizedForm_E, hν, neg_neg, one_mul]

theorem orthogonalForm_nondegenerate_of_coprime (S : System V) (h : Reduced S)
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    (orthogonalForm S h).Nondegenerate := by
  obtain ⟨_, hirred, hAB⟩ := S.invariantForm_data_of_coprime_charpoly hcop
  exact S.orthogonalForm_nondegenerate h.laurentCyclic hirred hAB

/-- The full normalized-form conclusion apart from its separately stated
nondegeneracy implication. -/
theorem normalizedForm_properties (S : System V) (h : Reduced S) :
    (∀ v, normalizedForm S h S.e v = S.φ v) ∧
    (∀ u v, normalizedForm S h u v = -S.ν * normalizedForm S h v u) ∧
    (∀ u v, normalizedForm S h (S.A u) (S.A v) = normalizedForm S h u v) ∧
    (∀ u v, normalizedForm S h (S.B u) (S.B v) = normalizedForm S h u v) ∧
    (∀ u v, normalizedForm S h (S.U u) (S.U v) = normalizedForm S h u v) ∧
    (∀ u v, normalizedForm S h (S.X u) (S.X v) = normalizedForm S h u v) ∧
    (∀ u v, normalizedForm S h (S.E u) (S.E v) =
      -S.ν * normalizedForm S h u v) :=
  ⟨normalizedForm_e_left S h, normalizedForm_skew S h, normalizedForm_A S h,
    normalizedForm_B S h, normalizedForm_U S h, normalizedForm_X S h,
    normalizedForm_E S h⟩

/-- The exceptional group unit has the zero normalized form. -/
theorem unitSystem_normalizedForm_eq_zero (h : Reduced unitSystem) :
    normalizedForm unitSystem h = 0 := by
  symm
  apply normalizedForm_unique unitSystem h 0
  · intro u v
    rfl
  · intro v
    simp [RankOneSystem.φ_apply, RankOneSystem.h_apply, unitSystem]

end HGM.Reversible
