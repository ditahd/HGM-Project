import HGM.Dwork.ModelSupplements

/-!
# Proposition 13.4 — signed powers in the orthogonal lift

Congruence by a matrix and its negative gives the same action. Here we compute
the powers over the pointwise algebra before passing to congruence. Natural
powers include zero, and the kernel subscripts use integer subtraction.
-/

namespace HGM.Dwork.AngleConfig

open scoped Matrix

noncomputable section

variable {r : ℕ} (C : AngleConfig r)

/-- The matrix `R_τ` over the algebra of functions on the angle set. -/
def halfAngleMatrix : Matrix (Fin 2) (Fin 2) (Fin r → ℝ) :=
  !![C.tau, 1; -1, 0]

/-- The signed left factor `J₀`. -/
def liftJ0 (r : ℕ) : Matrix (Fin 2) (Fin 2) (Fin r → ℝ) :=
  !![0, -1; 1, 0]

/-- The kernel matrix `G_j` of Proposition 13.4. -/
def liftReturnMatrix (j : ℕ) : Matrix (Fin 2) (Fin 2) (Fin r → ℝ) :=
  !![C.Vk j, C.Vk ((j : ℤ) - 1); C.Vk (j + 1), C.Vk j]

theorem halfAngleMatrix_quadratic :
    C.halfAngleMatrix ^ 2 - C.tau • C.halfAngleMatrix + 1 = 0 := by
  rw [pow_two, halfAngleMatrix, Matrix.mul_fin_two]
  ext a b i
  fin_cases a <;> fin_cases b <;> simp

private theorem Vk_recurrence_eq (k : ℤ) :
    C.Vk (k + 1) = C.tau * C.Vk k - C.Vk (k - 1) :=
  funext (C.Vk_recurrence k)

theorem Vk_neg_one : C.Vk (-1) = -1 := by
  have h := C.Vk_recurrence_eq 0
  simpa [oneA] using congrArg Neg.neg h.symm

/-- Signed power formula over the pointwise algebra, including `R_τ ^ 0 = I`. -/
theorem halfAngleMatrix_pow (j : ℕ) :
    C.halfAngleMatrix ^ j =
      !![C.Vk (j + 1), C.Vk j; -C.Vk j, -C.Vk ((j : ℤ) - 1)] := by
  induction j with
  | zero =>
    simp [Matrix.one_fin_two, Vk_neg_one, show C.oneA = 1 from rfl]
  | succ j ih =>
    rw [pow_succ', ih, halfAngleMatrix, Matrix.mul_fin_two]
    simp only [Nat.cast_succ, add_sub_cancel_right, one_mul, neg_one_mul, zero_mul, add_zero,
      ← sub_eq_add_neg]
    rw [C.Vk_recurrence_eq ((j : ℤ) + 1), add_sub_cancel_right, ← C.Vk_recurrence_eq j]

/-- `J₀` multiplies on the left, fixing the sign of the return matrix. -/
theorem liftReturnMatrix_eq (j : ℕ) :
    C.liftReturnMatrix j = liftJ0 r * C.halfAngleMatrix ^ j := by
  rw [halfAngleMatrix_pow, liftJ0, Matrix.mul_fin_two]
  simp [liftReturnMatrix]

theorem det_halfAngleMatrix : C.halfAngleMatrix.det = 1 := by
  simp [halfAngleMatrix, Matrix.det_fin_two]

theorem det_liftJ0 (r : ℕ) : (liftJ0 r).det = 1 := by
  simp [liftJ0, Matrix.det_fin_two]

theorem det_liftReturnMatrix (j : ℕ) : (C.liftReturnMatrix j).det = 1 := by
  rw [liftReturnMatrix_eq, Matrix.det_mul, Matrix.det_pow, det_liftJ0,
    det_halfAngleMatrix, one_pow, one_mul]

/-- The signed identity in the special linear group itself. -/
theorem liftReturnMatrix_eq_SL (j : ℕ) :
    let R : Matrix.SpecialLinearGroup (Fin 2) (Fin r → ℝ) :=
      ⟨C.halfAngleMatrix, C.det_halfAngleMatrix⟩
    let J : Matrix.SpecialLinearGroup (Fin 2) (Fin r → ℝ) := ⟨liftJ0 r, det_liftJ0 r⟩
    let G : Matrix.SpecialLinearGroup (Fin 2) (Fin r → ℝ) :=
      ⟨C.liftReturnMatrix j, C.det_liftReturnMatrix j⟩
    G = J * R ^ j := by
  apply Subtype.ext
  exact C.liftReturnMatrix_eq j

theorem liftReturnMatrix_zero : C.liftReturnMatrix 0 = liftJ0 r := by
  rw [liftReturnMatrix_eq, pow_zero, mul_one]

theorem liftReturnMatrix_one : C.liftReturnMatrix 1 = !![1, 0; C.tau, 1] := by
  rw [liftReturnMatrix_eq, pow_one, liftJ0, halfAngleMatrix, Matrix.mul_fin_two]
  simp

theorem liftReturnMatrix_two :
    C.liftReturnMatrix 2 = !![C.tau, 1; C.tau ^ 2 - 1, C.tau] := by
  rw [liftReturnMatrix_eq, pow_two, liftJ0, halfAngleMatrix, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  simp [pow_two, sub_eq_add_neg]

/-- Reversing the factors already changes the first return. -/
theorem liftReturnMatrix_one_ne_reversed :
    C.liftReturnMatrix 1 ≠ C.halfAngleMatrix * liftJ0 r := by
  rw [liftReturnMatrix_one, halfAngleMatrix, liftJ0, Matrix.mul_fin_two]
  let i : Fin r := ⟨0, C.hr⟩
  intro h
  have he := congrArg (fun g : Matrix (Fin 2) (Fin 2) (Fin r → ℝ) => g 1 0 i) h
  exact (C.tau_pos i).ne' (by simpa using he)

/-- The negative representative is distinct at every exponent. -/
theorem liftReturnMatrix_ne_neg (j : ℕ) :
    C.liftReturnMatrix j ≠ -(liftJ0 r * C.halfAngleMatrix ^ j) := by
  rw [← liftReturnMatrix_eq]
  intro h
  have hz : C.liftReturnMatrix j = 0 := by
    ext a b i
    have he := congrArg (fun g : Matrix (Fin 2) (Fin 2) (Fin r → ℝ) => g a b i) h
    change (C.liftReturnMatrix j) a b i = -(C.liftReturnMatrix j) a b i at he
    change (C.liftReturnMatrix j) a b i = 0
    linarith
  have hd := congrFun (C.det_liftReturnMatrix j) (⟨0, C.hr⟩ : Fin r)
  simp [hz, Matrix.det_fin_two] at hd

/-- Evaluation of a matrix over the function ring in a real fiber. -/
def liftMatrixEval (i : Fin r) :
    Matrix (Fin 2) (Fin 2) (Fin r → ℝ) →+* Matrix (Fin 2) (Fin 2) ℝ :=
  (Pi.evalRingHom (fun _ : Fin r => ℝ) i).mapMatrix

private theorem liftMatrixEval_entries (i : Fin r) (a b c d : Fin r → ℝ) :
    liftMatrixEval i !![a, b; c, d] = !![a i, b i; c i, d i] := by
  ext k l
  fin_cases k <;> fin_cases l <;> rfl

theorem halfAngleMatrix_quadratic_fiber (i : Fin r) :
    !![C.tau i, 1; -1, 0] ^ 2 - C.tau i • !![C.tau i, 1; -1, 0] + 1 = 0 := by
  rw [pow_two, Matrix.mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The fiberwise version with real entries and ordinary matrix powers. -/
theorem halfAngleMatrix_pow_fiber (j : ℕ) (i : Fin r) :
    !![C.tau i, 1; -1, 0] ^ j =
      !![C.Vk (j + 1) i, C.Vk j i; -C.Vk j i, -C.Vk ((j : ℤ) - 1) i] := by
  simpa only [map_pow, halfAngleMatrix, liftMatrixEval_entries, Pi.neg_apply, Pi.one_apply,
    Pi.zero_apply] using congrArg (liftMatrixEval i) (C.halfAngleMatrix_pow j)

theorem liftReturnMatrix_eq_fiber (j : ℕ) (i : Fin r) :
    !![C.Vk j i, C.Vk ((j : ℤ) - 1) i; C.Vk (j + 1) i, C.Vk j i] =
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![C.tau i, 1; -1, 0] ^ j := by
  simpa only [map_mul, map_pow, liftReturnMatrix, halfAngleMatrix, liftJ0,
    liftMatrixEval_entries, Pi.neg_apply, Pi.one_apply, Pi.zero_apply] using
    congrArg (liftMatrixEval i) (C.liftReturnMatrix_eq j)

theorem det_liftReturnMatrix_fiber (j : ℕ) (i : Fin r) :
    Matrix.det !![C.Vk j i, C.Vk ((j : ℤ) - 1) i; C.Vk (j + 1) i, C.Vk j i] = 1 := by
  simpa only [liftReturnMatrix, Matrix.det_fin_two_of, Pi.mul_apply, Pi.sub_apply,
    Pi.one_apply] using congrFun (C.det_liftReturnMatrix j) i

/-- Congruence in ambient coordinates by a matrix over the function ring. -/
def liftSigma (g : Matrix (Fin 2) (Fin 2) (Fin r → ℝ)) : A3 r →ₗ[ℝ] A3 r :=
  C.congSigma (g 0 0) (g 0 1) (g 1 0) (g 1 1)

theorem liftSigma_eq_matrix (g : Matrix (Fin 2) (Fin 2) (Fin r → ℝ))
    (p : A3 r) (i : Fin r) :
    C.liftMatrix (C.liftSigma g p) i =
      liftMatrixEval i g * C.liftMatrix p i * (liftMatrixEval i g).transpose :=
  C.congSigma_eq_matrix (fun k => liftMatrixEval k g) p i

theorem XPlusAmb_pow_eq_matrix (j : ℕ) :
    C.XPlusAmb ^ j = C.liftSigma (C.halfAngleMatrix ^ j) := by
  rw [halfAngleMatrix_pow]
  exact C.XPlusAmb_pow_eq_congSigma j

/-- Apply the shift after congruence by the signed product on the ambient space. -/
theorem ambient_lift_pow_eq_matrix (j : ℕ) (p : A3 r) :
    C.shiftD (ambJ0 r ((C.XPlusAmb ^ j) p)) =
      C.shiftD (C.liftSigma (liftJ0 r * C.halfAngleMatrix ^ j) p) := by
  rw [← liftReturnMatrix_eq]
  exact C.ambient_lift_pow_apply j p

/-- The same product gives the return of the lifted rank-one system on `VPlus`. -/
theorem neg_UPlus_XPlus_pow_eq_matrix (j : ℕ) (p : C.VPlus) :
    (-(C.liftSystem.U ((C.XPlusEquiv ^ j) p))).val =
      C.shiftD (C.liftSigma (liftJ0 r * C.halfAngleMatrix ^ j) p.val) := by
  rw [← liftReturnMatrix_eq]
  exact C.neg_UPlus_XPlus_pow_apply j p

end

end HGM.Dwork.AngleConfig
