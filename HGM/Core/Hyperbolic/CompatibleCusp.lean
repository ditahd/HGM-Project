import HGM.Core.Hyperbolic.HoroballCusp

/-!
# Arithmetic compatibility of the two cusps in the BM certificate route

This is a generic consequence of the actual Lorentz normal form attached to a
`HoroballCert`.  It excludes a separating `(-2)` root using the integral pairing
and one coordinate of the target cusp.  It does not assume the desired chamber
compatibility or any reflection-group index conclusion.
-/

noncomputable section

namespace HGM.Core.HoroballCusp.HoroballCert

open LinearMap (BilinForm)

variable {n : ℕ} (C : HoroballCert n)

/-- The orthogonal complement of the certificate cusp is negative semidefinite,
with radical exactly the cusp line.  This uses the existing explicit UHS
coordinates and the positive-definite reduced form. -/
theorem u_perp_nonpos_and_eq_smul (x : Fin n → ℝ)
    (hux : matBilin ℝ C.G (castVec ℝ C.uVec) x = 0) :
    matBilin ℝ C.G x x ≤ 0 ∧
      (matBilin ℝ C.G x x = 0 → ∃ t : ℝ, x = t • castVec ℝ C.uVec) := by
  let p := C.uhsEquiv x
  have hx : x = C.uhsSynth p := (C.uhsEquiv.symm_apply_apply x).symm
  have hu : castVec ℝ C.uVec = C.uhsSynth (0, 1, 0) := by
    simp [uhsSynth]
  have hp1 : p.1 = 0 := by
    have h := hux
    rw [hu, hx, C.uhsSynth_pairing] at h
    simpa using h
  have hquad : matBilin ℝ C.G x x =
      -(inner ℝ (C.choleskyMap p.2.2) (C.choleskyMap p.2.2)) := by
    rw [hx, C.uhsSynth_pairing, hp1]
    simp
  refine ⟨?_, ?_⟩
  · rw [hquad]
    exact neg_nonpos.mpr real_inner_self_nonneg
  · intro hzero
    have hinner : inner ℝ (C.choleskyMap p.2.2) (C.choleskyMap p.2.2) = 0 := by
      rw [hquad] at hzero
      exact neg_eq_zero.mp hzero
    have hpy : p.2.2 = 0 :=
      C.choleskyMap_injective (by simpa using inner_self_eq_zero.mp hinner)
    refine ⟨p.2.1, ?_⟩
    rw [hx]
    simp [uhsSynth, hp1, hpy]

/-- `G c = (2,...,2)` makes the pairing with `c` twice the coordinate sum. -/
theorem target_pair_eq_two_sum (c : Fin n → ℤ)
    (hGc : ∀ i : Fin n, (∑ j : Fin n, C.G i j * c j) = 2)
    (r : Fin n → ℤ) : intPair C.G c r = 2 * ∑ i : Fin n, r i := by
  have hsym : intPair C.G c r = intPair C.G r c := by
    rw [← C.matBilin_int_eq_intPair, ← C.matBilin_int_eq_intPair]
    exact (matBilin_isSymm ℤ C.G_symm).eq c r
  rw [hsym]
  calc
    intPair C.G r c = ∑ i : Fin n, r i * (∑ j : Fin n, C.G i j * c j) := by
      unfold intPair
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin n, r i * 2 := by simp_rw [hGc]
    _ = 2 * ∑ i : Fin n, r i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The certificate cusp `u` and an integral null cusp `c` cannot be separated by
a `(-2)` root if `Q(u,c)=2`, `G c=(2,...,2)`, and one coordinate of `c` is `1`.

Only `Q(c,r)` is initially even.  If the product were negative, the Lorentz
inequality would force it to equal `-2`.  Its equality case gives
`2 r = Q(u,r)c + Q(c,r)u`; the unit coordinate then makes `Q(u,r)` even as well,
contradicting divisibility by four. -/
theorem compatible_cusp_no_separating_root
    (c : Fin n → ℤ)
    (hc_iso : intPair C.G c c = 0)
    (huc : intPair C.G C.uVec c = 2)
    (hGc : ∀ i : Fin n, (∑ j : Fin n, C.G i j * c j) = 2)
    (i0 : Fin n) (hci0 : c i0 = 1)
    (r : Fin n → ℤ) (hr : intPair C.G r r = -2) :
    0 ≤ intPair C.G C.uVec r * intPair C.G c r := by
  let a : ℤ := intPair C.G C.uVec r
  let b : ℤ := intPair C.G c r
  let s : ℤ := ∑ i : Fin n, r i
  let U : Fin n → ℝ := castVec ℝ C.uVec
  let V : Fin n → ℝ := castVec ℝ c
  let R : Fin n → ℝ := castVec ℝ r
  let Q := matBilin ℝ C.G
  have hsym : Q.IsSymm := matBilin_isSymm ℝ C.G_symm
  have huu : Q U U = 0 := by
    dsimp [Q, U]
    rw [C.matBilin_cast, C.u_iso, Int.cast_zero]
  have hvv : Q V V = 0 := by
    dsimp [Q, V]
    rw [C.matBilin_cast, C.matBilin_int_eq_intPair, hc_iso, Int.cast_zero]
  have huv : Q U V = 2 := by
    dsimp [Q, U, V]
    rw [C.matBilin_cast, C.matBilin_int_eq_intPair, huc]
    norm_num
  have hvu : Q V U = 2 := (hsym.eq V U).trans huv
  have hur : Q U R = (a : ℝ) := by
    dsimp [Q, U, R, a]
    rw [C.matBilin_cast, C.matBilin_int_eq_intPair]
  have hru : Q R U = (a : ℝ) := (hsym.eq R U).trans hur
  have hvr : Q V R = (b : ℝ) := by
    dsimp [Q, V, R, b]
    rw [C.matBilin_cast, C.matBilin_int_eq_intPair]
  have hrv : Q R V = (b : ℝ) := (hsym.eq R V).trans hvr
  have hrr : Q R R = -2 := by
    dsimp [Q, R]
    rw [C.matBilin_cast, C.matBilin_int_eq_intPair, hr]
    norm_num
  let z : Fin n → ℝ := (2 : ℝ) • R - (a : ℝ) • V - (b : ℝ) • U
  have huz : Q U z = 0 := by
    dsimp [z]
    simp only [BilinForm.sub_right, BilinForm.smul_right, hur, huv, huu]
    ring
  have hvz : Q V z = 0 := by
    dsimp [z]
    simp only [BilinForm.sub_right, BilinForm.smul_right, hvr, hvv, hvu]
    ring
  have hzz : Q z z = -8 - 4 * (a : ℝ) * (b : ℝ) := by
    dsimp [z]
    simp only [BilinForm.sub_left, BilinForm.sub_right,
      BilinForm.smul_left, BilinForm.smul_right,
      hrr, hrv, hru, hvr, hvv, hvu, hur, huv, huu]
    ring
  have hperp := C.u_perp_nonpos_and_eq_smul z huz
  have hab_ge_real : (-2 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    have hle : Q z z ≤ 0 := hperp.1
    rw [hzz] at hle
    linarith
  have hab_ge : (-2 : ℤ) ≤ a * b := by exact_mod_cast hab_ge_real
  have hb : b = 2 * s := C.target_pair_eq_two_sum c hGc r
  change 0 ≤ a * b
  by_contra hnonneg
  have hab_lt : a * b < 0 := lt_of_not_ge hnonneg
  have heven : a * b = 2 * (a * s) := by rw [hb]; ring
  have hab_eq : a * b = -2 := by omega
  have hab_eq_real : (a : ℝ) * (b : ℝ) = -2 := by exact_mod_cast hab_eq
  have hznull : Q z z = 0 := by rw [hzz]; nlinarith [hab_eq_real]
  obtain ⟨t, hzt⟩ := hperp.2 hznull
  have ht : t = 0 := by
    have h := hvz
    rw [hzt, BilinForm.smul_right, hvu] at h
    linarith
  have hz0 : z = 0 := by simpa only [ht, zero_smul] using hzt
  have hzcoordR : (2 : ℝ) * (r i0 : ℝ) -
      (a : ℝ) * (c i0 : ℝ) - (b : ℝ) * (C.uVec i0 : ℝ) = 0 := by
    have h := congrFun hz0 i0
    simpa only [z, R, V, U, castVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using h
  have hzcoordZ : (2 : ℤ) * r i0 - a * c i0 - b * C.uVec i0 = 0 := by
    exact_mod_cast hzcoordR
  have ha : a = 2 * (r i0 - s * C.uVec i0) := by
    rw [hci0, hb] at hzcoordZ
    nlinarith [hzcoordZ]
  have hfour : a * b = 4 * ((r i0 - s * C.uVec i0) * s) := by
    rw [ha, hb]
    ring
  omega

end HGM.Core.HoroballCusp.HoroballCert
