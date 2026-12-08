import HGM.Monoid.Heights.Factorization
import HGM.Monoid.Heights.SignedWord

/-! The level-crossing factorization with the actual spectral thresholds.
The product is recorded by its exact defects, sum of dimensions, and pairwise
cross-coprimality; thus every factor multiplies without cancellation. -/

noncomputable section

namespace HGM.Height
open FunctionGroup

/-- Every coprime pair of defects can be carried by an admissible triple;
this auxiliary choice does not enter its height or block threshold. -/
def defectCarrier (p q : HGM.CorePoly) (hcop : IsCoprime p.poly q.poly) : HGM.Triple where
  p := p
  q := q
  d := p.poly.natDegree + q.poly.natDegree + 1
  coprime := hcop
  p_degree_lt := by omega
  q_degree_le := by omega

@[simp] theorem defectCarrier_p (p q : HGM.CorePoly) (hcop) :
    (defectCarrier p q hcop).p = p := rfl
@[simp] theorem defectCarrier_q (p q : HGM.CorePoly) (hcop) :
    (defectCarrier p q hcop).q = q := rfl

theorem defectCarrier_admissible (p q : HGM.CorePoly) (hcop) :
    (defectCarrier p q hcop).Admissible := by
  apply (defectCarrier p q hcop).admissible_iff.mpr
  change q.poly.natDegree < p.poly.natDegree + q.poly.natDegree + 1
  omega

/-- `prop:construction`, with the original pair of defects supplied by any
triple carrying them.  The source dimension plays no role in the construction. -/
theorem level_crossing_factorization (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    let n := UnitCircle.angleMultiplicity T.p hp
    let m := UnitCircle.angleMultiplicity T.q hq
    let a := UnitCircle.tripleData T hp hq
    let S := chainEdges (rootDirection n) (rootWord n m)
    let B := fun k : S => (rootWordBlock n m k k.property).toTriple
    Nonempty S ∧
    (∀ k, Blocks.IsHyperbolicBlock (B k)) ∧
    (∏ k, (B k).p.poly) = T.p.poly ∧
    (∏ k, (B k).q.poly) = T.q.poly ∧
    (∑ k, ((B k).d : ℤ)) = a.threshold ∧
    (∀ i j, IsCoprime (B i).p.poly (B j).q.poly) ∧
    (Fintype.card S : ℤ) = a.height.upper - a.height.lower := by
  classical
  dsimp only
  let n := UnitCircle.angleMultiplicity T.p hp
  let m := UnitCircle.angleMultiplicity T.q hq
  have hcop : IsCoprime (defectProduct n) (defectProduct m) := by
    simpa only [n, m, ← UnitCircle.angleMultiplicity_factorization T.p hp,
      ← UnitCircle.angleMultiplicity_factorization T.q hq] using T.coprime
  have hd : DisjointMultiplicities n m := UnitCircle.multiplicities_disjoint hcop
  have ha : (UnitCircle.tripleData T hp hq).angles =
      UnitCircle.angleCast n - UnitCircle.angleCast m := rfl
  obtain ⟨hb, hpp, hqq, hdim, hcross, hcard⟩ := level_crossing_family n m hcop
  have hword : rootWord n m ≠ [] := by
    intro hw
    obtain ⟨hn, hm⟩ := (rootWord_eq_nil_iff n m).mp hw
    have hpp : T.p.poly = 1 := by
      rw [UnitCircle.angleMultiplicity_factorization T.p hp]
      change defectProduct n = 1
      simp [hn, defectProduct]
    have hqq : T.q.poly = 1 := by
      rw [UnitCircle.angleMultiplicity_factorization T.q hq]
      change defectProduct m = 1
      simp [hm, defectProduct]
    exact hne.elim (fun h => h hpp) (fun h => h hqq)
  have hs : Nonempty (chainEdges (rootDirection n) (rootWord n m)) := by
    cases hw : rootWord n m with
    | nil => exact False.elim (hword hw)
    | cons θ w =>
      refine ⟨⟨edge (rootDirection n) 0 θ, ?_⟩⟩
      rw [mem_chainEdges]
      simp [crossings]
  refine ⟨hs, hb, ?_, ?_, ?_, hcross, ?_⟩
  · exact hpp.trans (UnitCircle.angleMultiplicity_factorization T.p hp).symm
  · exact hqq.trans (UnitCircle.angleMultiplicity_factorization T.q hq).symm
  · rw [data_threshold_eq_word _ n m hd ha]
    exact hdim
  · rw [data_height_upper _ n m hd ha, data_height_lower _ n m hd ha]
    exact hcard

/-- The dimension obtained by the factorization is the dimension of an actual
admissible triple carrying the original defects. -/
theorem level_crossing_target_exists (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    ∃ U : HGM.Triple, U.p = T.p ∧ U.q = T.q ∧ U.Admissible ∧
      (U.d : ℤ) = (UnitCircle.tripleData T hp hq).threshold := by
  classical
  let n := UnitCircle.angleMultiplicity T.p hp
  let m := UnitCircle.angleMultiplicity T.q hq
  let S := chainEdges (rootDirection n) (rootWord n m)
  let B := fun k : S => (rootWordBlock n m k k.property).toTriple
  obtain ⟨hs, hblock, hpp, hqq, hdim, _, _⟩ := level_crossing_factorization T hp hq hne
  letI : Nonempty S := hs
  have hpdeg : T.p.poly.natDegree = ∑ k : S, (B k).p.poly.natDegree := by
    rw [← hpp, Polynomial.natDegree_prod_of_monic _ _
      (fun (k : S) _ => (B k).p.monic)]
  have hqdeg : T.q.poly.natDegree = ∑ k : S, (B k).q.poly.natDegree := by
    rw [← hqq, Polynomial.natDegree_prod_of_monic _ _
      (fun (k : S) _ => (B k).q.monic)]
  have hp_lt : T.p.poly.natDegree < ∑ k : S, (B k).d := by
    rw [hpdeg]
    apply Finset.sum_lt_sum
    · intro k _
      exact (B k).p_degree_lt.le
    · exact ⟨Classical.choice (inferInstance : Nonempty S), Finset.mem_univ _,
        (B _).p_degree_lt⟩
  have hq_lt : T.q.poly.natDegree < ∑ k : S, (B k).d := by
    rw [hqdeg]
    apply Finset.sum_lt_sum
    · intro k _
      exact ((B k).admissible_iff.mp (hblock k).admissible).le
    · refine ⟨Classical.choice (inferInstance : Nonempty S), Finset.mem_univ _, ?_⟩
      exact (B _).admissible_iff.mp (hblock _).admissible
  let U : HGM.Triple :=
    { p := T.p, q := T.q, d := ∑ k : S, (B k).d,
      coprime := T.coprime, p_degree_lt := hp_lt, q_degree_le := hq_lt.le }
  refine ⟨U, rfl, rfl, U.admissible_iff.mpr hq_lt, ?_⟩
  change ((∑ k : S, (B k).d : ℕ) : ℤ) = _
  simpa only [Nat.cast_sum] using hdim

end HGM.Height
