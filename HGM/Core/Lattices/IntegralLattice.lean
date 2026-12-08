import HGM.Core.Lattices.Integral

/-! # Standard integer lattices for integer companion pairs

The two-sided statement includes inverse words in the actual generated group.
-/

noncomputable section

open scoped Matrix

namespace HGM.Core.IntegralCompanion

open HGM.LeveltTheorem Polynomial

variable {K : Type*} [Field K]

def integerVectorLattice (n : ℕ) : Submodule ℤ (Coordinates K n) where
  carrier := {v | ∀ i, ∃ z : ℤ, (z : K) = v i}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro v w hv hw i
    obtain ⟨a, ha⟩ := hv i
    obtain ⟨b, hb⟩ := hw i
    exact ⟨a + b, by simp [ha, hb]⟩
  smul_mem' := by
    intro z v hv i
    obtain ⟨a, ha⟩ := hv i
    refine ⟨z * a, ?_⟩
    simp only [Int.cast_mul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul K,
      smul_eq_mul, ha]

theorem companion_integer_lattice_iff {n : ℕ} (a : Coordinates K n)
    (ha : ∀ i, ∃ z : ℤ, (z : K) = a i) (h0 : a 0 * a 0 = 1)
    (v : Coordinates K n) :
    companion a v ∈ integerVectorLattice (K := K) n ↔
      v ∈ integerVectorLattice (K := K) n := by
  constructor
  · intro hv
    obtain ⟨r, hr⟩ := ha 0
    obtain ⟨z, hz⟩ := hv 0
    have hlast : ∃ z : ℤ, (z : K) = v (Fin.last n) := by
      refine ⟨-r * z, ?_⟩
      rw [Int.cast_mul, Int.cast_neg, hr, hz, companion_zero]
      calc
        -a 0 * (-a 0 * v (Fin.last n)) = (a 0 * a 0) * v (Fin.last n) := by ring
        _ = v (Fin.last n) := by rw [h0, one_mul]
    intro i
    refine Fin.lastCases hlast (fun j => ?_) i
    obtain ⟨u, hu⟩ := hv j.succ
    obtain ⟨rj, hrj⟩ := ha j.succ
    obtain ⟨w, hw⟩ := hlast
    refine ⟨u + rj * w, ?_⟩
    rw [Int.cast_add, Int.cast_mul, hu, hrj, hw, companion_succ]
    ring
  · intro hv i
    obtain ⟨w, hw⟩ := hv (Fin.last n)
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨r, hr⟩ := ha 0
      exact ⟨-r * w, by simp [hr, hw]⟩
    · obtain ⟨u, hu⟩ := hv j.castSucc
      obtain ⟨r, hr⟩ := ha j.succ
      exact ⟨u - r * w, by simp [hr, hu, hw]⟩

theorem companionMatrix_mulVec {n : ℕ} (P : K[X]) (v : Coordinates K n) :
    companionMatrix P n *ᵥ v = companion (coefficients P n) v :=
  congrArg (fun D : Coordinates K n →ₗ[K] Coordinates K n => D v)
    (Matrix.toLin'_toMatrix' (companion (coefficients P n)))

/-- A monic integer polynomial with unit constant coefficient has an actual
companion matrix preserving the standard integer lattice in both directions. -/
theorem integer_polynomial_companion_lattice_iff {n : ℕ} (P : ℤ[X])
    (h0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) (v : Coordinates K n) :
    companionMatrix (P.map (Int.castRingHom K)) n *ᵥ v ∈ integerVectorLattice (K := K) n ↔
      v ∈ integerVectorLattice (K := K) n := by
  rw [companionMatrix_mulVec]
  apply companion_integer_lattice_iff
  · intro i
    exact ⟨P.coeff i, by simp [coefficients]⟩
  · rcases h0 with h0 | h0 <;> simp [coefficients, h0]

theorem integer_polynomial_constant_ne_zero (P : ℤ[X])
    (h0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) :
    (P.map (Int.castRingHom K)).coeff 0 ≠ 0 := by
  rcases h0 with h0 | h0 <;> simp [h0]

def integerLatticeStabilizer (n : ℕ) :
    Subgroup (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ where
  carrier u := ∀ v : Coordinates K n,
    (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v ∈ integerVectorLattice (K := K) n ↔
      v ∈ integerVectorLattice (K := K) n
  one_mem' := by intro v; simp
  mul_mem' := by
    intro a b ha hb v
    change ((a : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      (b : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) *ᵥ v ∈ _ ↔ _
    rw [← Matrix.mulVec_mulVec]
    exact (ha _).trans (hb v)
  inv_mem' := by
    intro a ha v
    have hmul : (a : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
        (↑(a⁻¹) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 := a.val_inv
    simpa only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using
      (ha ((↑(a⁻¹) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v)).symm

/-- All words in an integer companion pair with unit constant terms preserve
the literal standard integer-coordinate lattice. -/
theorem integer_companionGroup_preserves_lattice {n : ℕ} (P Q : ℤ[X])
    (hP0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1)
    (hQ0 : Q.coeff 0 = 1 ∨ Q.coeff 0 = -1)
    (hp0 : (P.map (Int.castRingHom K)).coeff 0 ≠ 0)
    (hq0 : (Q.map (Int.castRingHom K)).coeff 0 ≠ 0)
    (M : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ)
    (hM : M ∈ companionGroup (n := n)
      (P.map (Int.castRingHom K)) (Q.map (Int.castRingHom K)) hp0 hq0) :
    ∀ v : Coordinates K n,
      (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v ∈ integerVectorLattice (K := K) n ↔
      v ∈ integerVectorLattice (K := K) n := by
  have hle : companionGroup (n := n)
      (P.map (Int.castRingHom K)) (Q.map (Int.castRingHom K)) hp0 hq0 ≤
      integerLatticeStabilizer (K := K) n := by
    apply (Subgroup.closure_le (integerLatticeStabilizer (K := K) n)).mpr
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · intro v
      rw [companionUnit_val]
      exact integer_polynomial_companion_lattice_iff P hP0 v
    · intro v
      rw [companionUnit_val]
      exact integer_polynomial_companion_lattice_iff Q hQ0 v
  exact hle hM

theorem epsilon_mem_integerVectorLattice {n : ℕ} (j : Fin (n + 1)) :
    epsilon (K := K) j ∈ integerVectorLattice (K := K) n := by
  classical
  intro i
  by_cases h : i = j
  · exact ⟨1, by simp [epsilon_apply, h]⟩
  · exact ⟨0, by simp [epsilon_apply, h]⟩

/-- In particular the matrices of all group words have literal integer
entries, as well as preserving the standard integer lattice. -/
theorem integer_companionGroup_entries_integer {n : ℕ} (P Q : ℤ[X])
    (hP0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1)
    (hQ0 : Q.coeff 0 = 1 ∨ Q.coeff 0 = -1)
    (hp0 : (P.map (Int.castRingHom K)).coeff 0 ≠ 0)
    (hq0 : (Q.map (Int.castRingHom K)).coeff 0 ≠ 0)
    (M : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ)
    (hM : M ∈ companionGroup (n := n)
      (P.map (Int.castRingHom K)) (Q.map (Int.castRingHom K)) hp0 hq0) :
    ∀ i j, ∃ z : ℤ, (z : K) = (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j := by
  intro i j
  have hm := (integer_companionGroup_preserves_lattice P Q hP0 hQ0 hp0 hq0 M hM
    (epsilon j)).mpr (epsilon_mem_integerVectorLattice (K := K) j)
  obtain ⟨z, hz⟩ := hm i
  exact ⟨z, by simpa [epsilon, Matrix.mulVec_single_one] using hz⟩

/-- No separate nonvanishing assumption is needed for integer unit constant
terms: they construct the companion units and their lattice-preserving group. -/
theorem integer_companionGroup_exists_lattice {n : ℕ} (P Q : ℤ[X])
    (hP0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1)
    (hQ0 : Q.coeff 0 = 1 ∨ Q.coeff 0 = -1) :
    ∃ (hp0 : (P.map (Int.castRingHom K)).coeff 0 ≠ 0)
      (hq0 : (Q.map (Int.castRingHom K)).coeff 0 ≠ 0),
      ∀ M ∈ companionGroup (n := n)
        (P.map (Int.castRingHom K)) (Q.map (Int.castRingHom K)) hp0 hq0,
        ∀ v : Coordinates K n,
          (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ v ∈ integerVectorLattice (K := K) n ↔
            v ∈ integerVectorLattice (K := K) n := by
  refine ⟨integer_polynomial_constant_ne_zero (K := K) P hP0,
    integer_polynomial_constant_ne_zero (K := K) Q hQ0, ?_⟩
  intro M hM
  exact integer_companionGroup_preserves_lattice P Q hP0 hQ0
    (integer_polynomial_constant_ne_zero (K := K) P hP0)
    (integer_polynomial_constant_ne_zero (K := K) Q hQ0) M hM

end HGM.Core.IntegralCompanion
