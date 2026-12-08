import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.IntrinsicADE.CompanionCore
import HGM.Lorentzian.IntrinsicADE.ExceptionalSeeds
import HGM.Lorentzian.Vertical.OrbitCartanSum

/-!
# Proposition 8.1, the universal ADE orbit lattice

Extract a primitive core and apply the McKee–Smyth classification. Integral
seed isometries give the Cartan coordinates of each residue class, for either
order of the literal companions. All the components have the same type.
-/

noncomputable section

namespace HGM.Lorentzian

open Polynomial Classification McKeeSmyth

/-- The irreducible simply-laced Cartan matrices, with the usual rank ranges. -/
def IsADECartan (m : ℕ) (K : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (1 ≤ m ∧ K = aCartan m) ∨ (4 ≤ m ∧ K = dCartan m) ∨
  ((m = 6 ∨ m = 7 ∨ m = 8) ∧ K = eCartan m)

/-- The Dynkin diagram of a primitive seed. D₃ is identified with A₃. -/
def seedCartanMatrix (s : GenericSeed ⊕ SporadicSeed) :
    let m := Sum.elim GenericSeed.rank SporadicSeed.rank s
    Matrix (Fin m) (Fin m) ℤ :=
  match s with
  | .inl (.A m _) => aCartan m
  | .inl (.D m _) => if m = 3 then aCartan m else dCartan m
  | .inr t => if t = .A then dCartan t.rank else eCartan t.rank

private theorem exceptional_seed_cartan (s : SporadicSeed) (hs : s ≠ .A) (neg : Bool) :
    SeedCartan (seedPolyPair (.inr s) neg) s.rank (eCartan s.rank) := by
  let p := (seedPolyPair (.inr s) false).1
  let q := (seedPolyPair (.inr s) false).2
  obtain ⟨f, hf⟩ := exceptionalSeeds s hs
  cases neg
  · exact ⟨p, q, Or.inl rfl, f, hf⟩
  · rw [sporadic_preSign]
    let sign := fun z : ℤ[X] => C (if Even s.rank then 1 else -1) * z.comp (-X)
    obtain ⟨e, he⟩ := preSign_isometry p q s.rank
    refine ⟨sign p, sign q, ?_, e.trans f, fun x y => (hf (e x) (e y)).trans (he x y).symm⟩
    by_cases h : (sign p).eval 1 = 0
    · exact Or.inr (if_pos h).symm
    · exact Or.inl (if_neg h).symm

/-- Integral simple-root coordinates for every seed and pre-dilation sign. -/
theorem seed_ade_cartan (s : GenericSeed ⊕ SporadicSeed) (neg : Bool)
    (hs : match s with | .inl g => g.Admissible | .inr _ => True) :
    let m := Sum.elim GenericSeed.rank SporadicSeed.rank s
    IsADECartan m (seedCartanMatrix s) ∧
      SeedCartan (seedPolyPair s neg) m (seedCartanMatrix s) := by
  cases s with
  | inl g =>
    cases g with
    | A m j =>
      exact ⟨Or.inl ⟨hs.1, rfl⟩, (genericA_seed_isometry hs neg).aCartan⟩
    | D m j =>
      by_cases h3 : m = 3
      · subst m
        exact ⟨Or.inl ⟨show 1 ≤ 3 by decide, rfl⟩, (genericD3_seed_isometry hs neg).aCartan⟩
      · have hm : 4 ≤ m := by have := hs.1; omega
        simp only [seedCartanMatrix, if_neg h3]
        exact ⟨Or.inr (Or.inl ⟨hm, rfl⟩), (genericD_seed_isometry hs neg).dCartan hm⟩
  | inr t =>
    by_cases hA : t = .A
    · subst t
      exact ⟨Or.inr (Or.inl ⟨le_refl 4, rfl⟩), (sporadicA_seed_isometry neg).dCartan (le_refl 4)⟩
    · have hr : t.rank = 6 ∨ t.rank = 7 ∨ t.rank = 8 := by
        cases t <;> first | exact False.elim (hA rfl) | decide
      simp only [seedCartanMatrix, if_neg hA]
      exact ⟨Or.inr (Or.inr ⟨hr, rfl⟩), exceptional_seed_cartan t hA neg⟩

namespace RationalCore

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool) (a : E D)

/-- The integral orbit lattice is an orthogonal sum of copies of an irreducible
ADE lattice. The isometry is onto and matches the norm-two sets. -/
def ADEDecomposition (G : LinearMap.BilinForm ℚ (E D)) : Prop :=
  ∃ (m ℓ : ℕ) (K : Matrix (Fin m) (Fin m) ℤ),
    0 < ℓ ∧ D.m = m * ℓ ∧ IsADECartan m K ∧ CartanSum D b a G m ℓ K

/-- For a specified origin, identify the actual component matrix, rank and
multiplicity, including all dilations of the exceptional seeds. -/
theorem origin_cartan_sum (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    {G : LinearMap.BilinForm ℚ (E D)} (hG : Normalized (S D b) (S D (!b)) a G)
    (s : GenericSeed ⊕ SporadicSeed) (neg : Bool) (ℓ : ℕ)
    (hs : match s with | .inl g => g.Admissible | .inr _ => True) (hℓ : 0 < ℓ)
    (hP : P = (seedPolyPair s neg).1.comp (X ^ ℓ))
    (hQ : Q = (seedPolyPair s neg).2.comp (X ^ ℓ)) :
    let m := Sum.elim GenericSeed.rank SporadicSeed.rank s
    D.m = m * ℓ ∧ IsADECartan m (seedCartanMatrix s) ∧
      CartanSum D b a G m ℓ (seedCartanMatrix s) := by
  have hm : D.m = Sum.elim GenericSeed.rank SporadicSeed.rank s * ℓ := by
    rw [← D.hPd, hP, natDegree_comp, natDegree_X_pow, (seedPolyPair_monic_natDegree s neg hs).2.2.1]
  obtain ⟨ht, hk⟩ := seed_ade_cartan s neg hs
  exact ⟨hm, ht, cartanSum_of_seed D b a ha he hG hP hQ hm hℓ hk⟩

/-- Integral ADE decomposition without a primitivity, rank or surgery hypothesis. -/
theorem core_ade_decomposition (ha : a ≠ 0)
    (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    {G : LinearMap.BilinForm ℚ (E D)} (hG : Normalized (S D b) (S D (!b)) a G) :
    ADEDecomposition D b a G := by
  have hi : InterlacingPair P Q :=
    ⟨D.m, D.hm, D.hPm, D.hQm, D.hPd, D.hQd, D.θ, D.φ, D.hθ0, D.hθφ, D.hφ2π,
      D.hφθ, D.hQfac, D.hPfac⟩
  obtain ⟨ℓ, p, q, hℓ, hpq, hP, hQ⟩ := ClassificationBridge.exists_primitive_dilation P Q hi
  obtain ⟨s, neg, hs, hseed⟩ := mcKeeSmythExhaustive_proved p q hpq
  rw [show p = (seedPolyPair s neg).1 from congrArg Prod.fst hseed] at hP
  rw [show q = (seedPolyPair s neg).2 from congrArg Prod.snd hseed] at hQ
  exact ⟨_, ℓ, seedCartanMatrix s, hℓ, origin_cartan_sum D b a ha he hG s neg ℓ hs hℓ hP hQ⟩

/-- Proposition 8.1 for either order and any prescribed exceptional vector.
The model includes uniqueness, the reflection formula, the full even orbit
lattice and its root system preserved by the rotation and negation. -/
theorem universal_ade_decomposition (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a) :
    ∃ M : Model D b a, ADEDecomposition D b a M.form := by
  obtain ⟨M⟩ := exists_model D b a ha he
  exact ⟨M, core_ade_decomposition D b a ha he M.normalized⟩

end RationalCore
end HGM.Lorentzian
