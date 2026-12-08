import HGM.Lorentzian.IntrinsicADE.SeedLatticeDefs
import HGM.Lorentzian.IntrinsicADE.SeedLatticeA
import HGM.Lorentzian.IntrinsicADE.DilatedLatticeSign
import HGM.Lorentzian.IntrinsicADE.GenericALattice
import HGM.Lorentzian.IntrinsicADE.GenericDLattice
import HGM.Lorentzian.IntrinsicADE.SmallADLattice

/-! # Integral isometries for primitive A/D cores

The raw pair uses its first polynomial as denominator. Simultaneous
negation of both spectra changes signs in alternate coordinates.
The pre-dilation sign convention may also reorder the two polynomials.
-/

namespace HGM.Lorentzian

open Polynomial Classification HGM.Core.RootLatticeADE

variable {m j d : ℕ} {L : Submodule ℤ (Fin d → ℤ)}

private lemma HasSeedIsometry.swap {P Q : ℤ[X]} (h : HasSeedIsometry (P, Q) m L) :
    HasSeedIsometry (Q, P) m L := by
  obtain ⟨p, q, hpq, Φ, hΦ⟩ := h
  refine ⟨p, q, ?_, Φ, hΦ⟩
  rcases hpq with h | h
  · exact Or.inr (congrArg Prod.swap h)
  · exact Or.inl (congrArg Prod.swap h)

private lemma HasSeedIsometry.neg {P Q : ℤ[X]} (h : HasSeedIsometry (P, Q) m L) :
    HasSeedIsometry (C (if Even m then 1 else -1) * P.comp (-X),
      C (if Even m then 1 else -1) * Q.comp (-X)) m L := by
  let f := fun p : ℤ[X] => C (if Even m then 1 else -1) * p.comp (-X)
  obtain ⟨p, q, hpq, Φ, hΦ⟩ := h
  obtain ⟨e, he⟩ := preSign_isometry p q m
  refine ⟨f p, f q, ?_, e.trans Φ, ?_⟩
  · exact hpq.imp (congrArg (Prod.map f f)) (congrArg (Prod.map f f))
  · intro u v
    exact (hΦ (e u) (e v)).trans (he u v).symm

private lemma HasSeedIsometry.generic (g : GenericSeed) (h : HasSeedIsometry g.rawPair g.rank L)
    (b : Bool) : HasSeedIsometry (seedPolyPair (.inl g) b) g.rank L := by
  cases b
  · exact h
  · have hn := HasSeedIsometry.neg (P := g.rawPair.1) (Q := g.rawPair.2) h
    simp only [seedPolyPair, preSignPair]
    by_cases hz : (C (if Even g.rank then 1 else -1) * g.rawPair.1.comp (-X)).eval 1 = 0
    · rw [if_pos hz]
      exact hn.swap
    · rw [if_neg hz]
      exact hn

/-- Both pre-dilation signs of a generic A seed give the full sum-zero lattice. -/
theorem genericA_seed_isometry (h : (GenericSeed.A m j).Admissible) (b : Bool) :
    HasSeedIsometry (seedPolyPair (.inl (.A m j)) b) m (AM_lat m) := by
  apply HasSeedIsometry.generic (.A m j) _ b
  obtain ⟨Φ, hΦ⟩ := genericA_lattice h
  let g := GenericSeed.A m j
  have he : momentGram g.rawPair.2 g.rawPair.1 m = genericAGram m j := by
    ext i k
    have hi := i.isLt
    have hk := k.isLt
    have hj := h.2.2.1
    exact genericA_moment h.2.1 (by omega) (by omega)
  refine ⟨g.rawPair.2, g.rawPair.1, Or.inr rfl, Φ, ?_⟩
  change ∀ u v, stdDot (Φ u).val (Φ v).val = BZ (momentGram g.rawPair.2 g.rawPair.1 m) u v
  rw [he]
  exact hΦ

/-- Both pre-dilation signs of a generic D seed give the full even-sum lattice. -/
theorem genericD_seed_isometry (h : (GenericSeed.D m j).Admissible) (b : Bool) :
    HasSeedIsometry (seedPolyPair (.inl (.D m j)) b) m (DM_lat m) := by
  apply HasSeedIsometry.generic (.D m j) _ b
  obtain ⟨Φ, hΦ⟩ := genericD_lattice h
  let g := GenericSeed.D m j
  exact ⟨g.rawPair.2, g.rawPair.1, Or.inr rfl, Φ, hΦ⟩

/-- The rank-three D seed also has the A₃ description. -/
theorem genericD3_seed_isometry (h : (GenericSeed.D 3 j).Admissible) (b : Bool) :
    HasSeedIsometry (seedPolyPair (.inl (.D 3 j)) b) 3 (AM_lat 3) := by
  obtain ⟨p, q, hpq, Φ, hΦ⟩ := genericD_seed_isometry h b
  exact ⟨p, q, hpq, Φ.trans D3A3Equiv,
    fun u v => (D3A3Equiv_dot (Φ u) (Φ v)).trans (hΦ u v)⟩

/-- Sporadic seed A gives the full D₄ lattice for either sign. -/
theorem sporadicA_seed_isometry (b : Bool) :
    HasSeedIsometry (seedPolyPair (.inr .A) b) 4 (DM_lat 4) := by
  let g := seedPolyPair (.inr .A) false
  have h : HasSeedIsometry g 4 (DM_lat 4) := by
    refine ⟨g.2, g.1, Or.inr rfl, sporadicAEquiv, ?_⟩
    have he : sporadicAGram = momentGram g.2 g.1 4 := by
      ext i k
      exact sporadicAGram_apply i k
    rw [← he]
    exact sporadicAEquiv_dot
  cases b
  · exact h
  · rw [sporadicA_neg]
    simpa only [if_pos (show Even (4 : ℕ) by decide), map_one, one_mul] using
      HasSeedIsometry.neg (P := g.1) (Q := g.2) h

end HGM.Lorentzian
