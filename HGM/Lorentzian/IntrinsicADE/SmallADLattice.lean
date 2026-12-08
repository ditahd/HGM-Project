import HGM.Lorentzian.Classification.McKeeSmythLattice

/-!
# Integral models for the small A and D cases of Theorem 8.6

The first four orbit vectors of sporadic seed A span the full even-sum lattice
in four coordinates. In rank three the even-sum lattice is isometric to the
zero-sum lattice in four coordinates.
-/

namespace HGM.Lorentzian
open HGM.Core.RootLatticeADE
open Classification CyclotomicTable McKeeSmyth.InterlacingData Polynomial

noncomputable section

/-- Toeplitz matrix of sporadic seed A before sign substitution and dilation. -/
def sporadicAGram : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 1, 1, 0;
     1, 2, 1, 1;
     1, 1, 2, 1;
     0, 1, 1, 2]

private def sporadicAMap : (Fin 4 → ℤ) →ₗ[ℤ] DM_lat 4 where
  toFun x := ⟨![x 0 + x 1 + x 2 + x 3, x 0 - x 3, x 1, x 2], by
    refine ⟨x 0 + x 1 + x 2, ?_⟩
    simp [Fin.sum_univ_four]
    ring⟩
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private lemma sporadicAMap_bijective : Function.Bijective sporadicAMap := by
  constructor
  · intro x y h
    have h0 := congrArg (fun z : DM_lat 4 => z.val 0) h
    have h1 := congrArg (fun z : DM_lat 4 => z.val 1) h
    have h2 := congrArg (fun z : DM_lat 4 => z.val 2) h
    have h3 := congrArg (fun z : DM_lat 4 => z.val 3) h
    simp [sporadicAMap] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp <;> omega
  · intro y
    obtain ⟨k, hk⟩ := y.property
    rw [Fin.sum_univ_four] at hk
    refine ⟨![k - y.val 2 - y.val 3, y.val 2, y.val 3, y.val 0 - k], ?_⟩
    ext i
    fin_cases i <;> simp [sporadicAMap] <;> omega

/-- Identify the four orbit vectors with `e₀ + e₁, e₀ + e₂, e₀ + e₃, e₀ - e₁`. -/
def sporadicAEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] DM_lat 4 :=
  LinearEquiv.ofBijective sporadicAMap sporadicAMap_bijective

theorem sporadicAEquiv_dot (x y : Fin 4 → ℤ) :
    stdDot (sporadicAEquiv x).val (sporadicAEquiv y).val = BZ sporadicAGram x y := by
  change stdDot (sporadicAMap x).val (sporadicAMap y).val = _
  simp [stdDot, BZ, sporadicAGram, sporadicAMap, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- In even rank the negative seed is obtained by substitution in both polynomials. -/
theorem sporadicA_neg :
    seedPolyPair (.inr .A) true =
      ((seedPolyPair (.inr .A) false).1.comp (-X),
       (seedPolyPair (.inr .A) false).2.comp (-X)) := by
  change (polyOfList [1, 0, -1, 0, 1], polyOfList [-1, 1, 0, -1, 1]) =
    ((polyOfList [1, 0, -1, 0, 1]).comp (-X), (polyOfList [-1, -1, 0, 1, 1]).comp (-X))
  rw [← polyOfList_listCompNeg, ← polyOfList_listCompNeg]
  rfl

/-- The Gram entries use the finite-core moment recurrence with denominator P. -/
theorem sporadicAGram_apply (i k : Fin 4) :
    sporadicAGram i k =
      momentSeq (seedPolyPair (.inr .A) false).2 (seedPolyPair (.inr .A) false).1
        4 (Int.natAbs ((i.val : ℤ) - k.val)) := by
  let P := polyOfList [1, 0, -1, 0, 1]
  let Q := polyOfList [-1, -1, 0, 1, 1]
  change sporadicAGram i k = momentSeq Q P 4 (Int.natAbs ((i.val : ℤ) - k.val))
  have h0 : momentSeq Q P 4 0 = 2 := by rw [momentSeq]
  have h1 : momentSeq Q P 4 1 = 1 := by
    rw [momentSeq_succ_le Q P 4 0 (by decide)]
    norm_num [P, Q, polyOfList, coeff_X_mul, coeff_one]
  have h2 : momentSeq Q P 4 2 = 1 := by
    rw [momentSeq_succ_le Q P 4 1 (by decide), show Finset.Ico 1 (1 + 1) = {1} by decide]
    norm_num [P, Q, polyOfList, coeff_X_mul, coeff_one]
  have h3 : momentSeq Q P 4 3 = 0 := by
    rw [momentSeq_succ_le Q P 4 2 (by decide), show Finset.Ico 1 (2 + 1) = {1, 2} by decide]
    simp [h1, h2]
    norm_num [P, Q, polyOfList, coeff_X_mul, coeff_one]
  fin_cases i <;> fin_cases k <;> simp [sporadicAGram, h0, h1, h2, h3]

private lemma sumA3 (x : AM_lat 3) :
    x.val 0 + x.val 1 + x.val 2 + x.val 3 = 0 := by
  have h : ∑ i : Fin 4, x.val i = 0 := x.property
  simpa only [Fin.sum_univ_four] using h

private def a3d3Map : AM_lat 3 →ₗ[ℤ] DM_lat 3 where
  toFun x := ⟨![x.val 0 + x.val 1, x.val 0 + x.val 2, x.val 0 + x.val 3], by
    refine ⟨x.val 0, ?_⟩
    simp [Fin.sum_univ_three]
    linarith [sumA3 x]⟩
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private lemma a3d3Map_bijective : Function.Bijective a3d3Map := by
  constructor
  · intro x y h
    have h0 := congrArg (fun z : DM_lat 3 => z.val 0) h
    have h1 := congrArg (fun z : DM_lat 3 => z.val 1) h
    have h2 := congrArg (fun z : DM_lat 3 => z.val 2) h
    simp [a3d3Map] at h0 h1 h2
    have hx := sumA3 x
    have hy := sumA3 y
    ext i
    fin_cases i <;> simp <;> omega
  · intro y
    obtain ⟨k, hk⟩ := y.property
    rw [Fin.sum_univ_three] at hk
    refine ⟨⟨![k, y.val 0 - k, y.val 1 - k, y.val 2 - k], ?_⟩, ?_⟩
    · simp [AM_lat, Fin.sum_univ_four]
      omega
    · ext i
      fin_cases i <;> simp [a3d3Map]

/-- The inverse takes the three pair sums with the first coordinate in the zero-sum model. -/
def D3A3Equiv : DM_lat 3 ≃ₗ[ℤ] AM_lat 3 :=
  (LinearEquiv.ofBijective a3d3Map a3d3Map_bijective).symm

theorem D3A3Equiv_dot (x y : DM_lat 3) :
    stdDot (D3A3Equiv x).val (D3A3Equiv y).val = stdDot x.val y.val := by
  obtain ⟨x, rfl⟩ := D3A3Equiv.symm.surjective x
  obtain ⟨y, rfl⟩ := D3A3Equiv.symm.surjective y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change stdDot x.val y.val = stdDot (a3d3Map x).val (a3d3Map y).val
  simp [stdDot, Fin.sum_univ_four, Fin.sum_univ_three, a3d3Map]
  linear_combination - x.val 0 * sumA3 y - y.val 0 * sumA3 x

end

end HGM.Lorentzian
