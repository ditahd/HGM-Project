import HGM.Core.Zariski.Basic
import Mathlib.Data.Complex.BigOperators

/-!
# Real points in a complex Zariski closure

Every complex polynomial is tested, including those with nonreal
coefficients. Coefficientwise real and imaginary parts reduce its
vanishing on real points to two real polynomial equations.
-/

noncomputable section

namespace HGM.Core.ZariskiRealComplex

open HGM.Zariski

variable {α σ : Type*}

/-- Applying an additive coefficient map to a multivariate polynomial. -/
def coefficientPart (l : ℂ →+ ℝ) :
    MvPolynomial σ ℂ →+ MvPolynomial σ ℝ :=
  Finsupp.mapRange.addMonoidHom l

theorem coefficientPart_monomial (l : ℂ →+ ℝ) (d : σ →₀ ℕ) (z : ℂ) :
    coefficientPart l (MvPolynomial.monomial d z) =
      MvPolynomial.monomial d (l z) := by
  change Finsupp.mapRange l l.map_zero (Finsupp.single d z) = Finsupp.single d (l z)
  exact Finsupp.mapRange_single

private theorem coefficientPart_eval (l : ℂ →+ ℝ)
    (hl : ∀ (z : ℂ) (r : ℝ), l (z * (r : ℂ)) = l z * r)
    (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (coefficientPart l P) =
      l (MvPolynomial.eval (fun i => (x i : ℂ)) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d z =>
      rw [coefficientPart_monomial, MvPolynomial.eval_monomial,
        MvPolynomial.eval_monomial]
      have hp : d.prod (fun i n => (x i : ℂ) ^ n) =
          ((d.prod (fun i n => x i ^ n) : ℝ) : ℂ) := by
        simp only [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
      rw [hp, hl]
  | add P Q hP hQ =>
      simp only [map_add, hP, hQ]

def realPartPolynomial (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  coefficientPart Complex.reAddGroupHom P

def imagPartPolynomial (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  coefficientPart Complex.imAddGroupHom P

theorem eval_realPartPolynomial (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (realPartPolynomial P) =
      (MvPolynomial.eval (fun i => (x i : ℂ)) P).re :=
  coefficientPart_eval Complex.reAddGroupHom Complex.re_mul_ofReal x P

theorem eval_imagPartPolynomial (x : σ → ℝ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval x (imagPartPolynomial P) =
      (MvPolynomial.eval (fun i => (x i : ℂ)) P).im :=
  coefficientPart_eval Complex.imAddGroupHom Complex.im_mul_ofReal x P

/-- A complex polynomial vanishes on a set of real points exactly when
both its real coefficient polynomials vanish there. -/
theorem complex_vanishing_iff_real_imag (coord : α → σ → ℝ) (s : Set α)
    (P : MvPolynomial σ ℂ) :
    (∀ a ∈ s, MvPolynomial.eval (fun i => (coord a i : ℂ)) P = 0) ↔
      (∀ a ∈ s, MvPolynomial.eval (coord a) (realPartPolynomial P) = 0) ∧
      (∀ a ∈ s, MvPolynomial.eval (coord a) (imagPartPolynomial P) = 0) := by
  constructor
  · intro h
    constructor <;> intro a ha
    · rw [eval_realPartPolynomial, h a ha]
      rfl
    · rw [eval_imagPartPolynomial, h a ha]
      rfl
  · rintro ⟨hr, hi⟩ a ha
    apply Complex.ext
    · simpa only [eval_realPartPolynomial, Complex.zero_re] using hr a ha
    · simpa only [eval_imagPartPolynomial, Complex.zero_im] using hi a ha

theorem eval_map_ofReal (x : σ → ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom P) =
      (MvPolynomial.eval x P : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom x P).symm

/-- On an arbitrary real point set, the real and complex polynomial
vanishing closures have exactly the same real points. -/
theorem real_closure_eq_complex_closure (coord : α → σ → ℝ) (s : Set α) :
    closure coord s = closure (fun a i => (coord a i : ℂ)) s := by
  ext a
  constructor
  · intro ha P hP
    obtain ⟨hr, hi⟩ := (complex_vanishing_iff_real_imag coord s P).mp hP
    apply Complex.ext
    · simpa only [eval_realPartPolynomial, Complex.zero_re] using
        ha (realPartPolynomial P) hr
    · simpa only [eval_imagPartPolynomial, Complex.zero_im] using
        ha (imagPartPolynomial P) hi
  · intro ha P hP
    have h := ha (MvPolynomial.map Complex.ofRealHom P) (by
      intro b hb
      rw [eval_map_ofReal, hP b hb]
      rfl)
    rw [eval_map_ofReal] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_zero] using h)

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matrixCoord_map_ofReal (g : Matrix.GeneralLinearGroup n ℝ)
    (i : Bool × n × n) :
    matrixCoord (Matrix.GeneralLinearGroup.map Complex.ofRealHom g) i =
      (matrixCoord (K := ℝ) g i : ℂ) := by
  rcases i with ⟨b, i, j⟩
  cases b <;> rfl

theorem matrixCoord_map_ofReal_fun (g : Matrix.GeneralLinearGroup n ℝ) :
    matrixCoord (Matrix.GeneralLinearGroup.map Complex.ofRealHom g) =
      fun i => (matrixCoord (K := ℝ) g i : ℂ) := by
  funext i
  exact matrixCoord_map_ofReal g i

/-- The real matrix group closure is exactly the real-point intersection
of the actual complex group closure. -/
theorem mem_matrixClosure_iff_map_ofReal_mem
    (Γ : Subgroup (Matrix.GeneralLinearGroup n ℝ))
    (g : Matrix.GeneralLinearGroup n ℝ) :
    g ∈ matrixClosure Γ ↔
      Matrix.GeneralLinearGroup.map Complex.ofRealHom g ∈
        matrixClosure (Γ.map (Matrix.GeneralLinearGroup.map Complex.ofRealHom)) := by
  constructor
  · intro hg P hP
    change g ∈ closure (matrixCoord (K := ℝ)) (Γ : Set _) at hg
    rw [real_closure_eq_complex_closure] at hg
    have h := hg P (by
      intro h hh
      have hp := hP (Matrix.GeneralLinearGroup.map Complex.ofRealHom h) ⟨h, hh, rfl⟩
      simpa only [matrixCoord_map_ofReal_fun] using hp)
    simpa only [matrixCoord_map_ofReal_fun] using h
  · intro hg
    have hc : g ∈ closure (fun a i => (matrixCoord (K := ℝ) a i : ℂ))
        (Γ : Set (Matrix.GeneralLinearGroup n ℝ)) := by
      intro P hP
      have h := hg P (by
        rintro h ⟨r, hr, rfl⟩
        simpa only [matrixCoord_map_ofReal_fun] using hP r hr)
      simpa only [matrixCoord_map_ofReal_fun] using h
    rw [← real_closure_eq_complex_closure] at hc
    exact hc

end HGM.Core.ZariskiRealComplex
