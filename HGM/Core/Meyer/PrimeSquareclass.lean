import HGM.Core.Meyer.PrimeSelection
import HGM.Core.Meyer.PrimeApproximation
import HGM.Core.Meyer.Square

/-!
# A positive rational in prescribed local squareclasses

Square rescaling normalizes every prescribed local value to valuation zero
or one. A finite product of prime powers carries these parities. Dirichlet
prime approximation then chooses a prime factor with the needed unit parts.
The resulting positive rational is a unit outside the prescribed finite
set and one fresh prime. No rational quadratic isotropy is asserted here.
-/

noncomputable section

namespace HGM.Core.MeyerPrimeSelection

open HGM.Core.MeyerValuation

local instance squareclassPrimeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

/-- Positive squareclass selection with at most one new prime divisor. -/
theorem prime_squareclass_selection (s : Finset Nat.Primes)
    (b : ∀ p : Nat.Primes, p ∈ s → ℚ_[p])
    (hb : ∀ p h, b p h ≠ 0) (B : ℕ) :
    ∃ t : ℚ, ∃ q : ℕ, 0 < t ∧ B < q ∧ q.Prime ∧
      (∀ p ∈ s, (p : ℕ) < q) ∧
      (∀ p (h : p ∈ s), ∃ r : ℚ_[p], r ≠ 0 ∧ (t : ℚ_[p]) = b p h * r ^ 2) ∧
      (∀ p : Nat.Primes, p ∉ s → (p : ℕ) ≠ q → ‖(t : ℚ_[p])‖ = 1) := by
  classical
  let e : Nat.Primes → ℕ := fun p =>
    if h : p ∈ s then ((b p h).valuation % 2).toNat else 0
  have hparity (p : Nat.Primes) (hp : p ∈ s) :
      ((b p hp).valuation - (e p : ℤ)) % 2 = 0 := by
    dsimp only [e]
    rw [dif_pos hp, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    omega
  let D : ℕ := primeProduct s e
  have hD : 0 < D := primeProduct_pos s e
  let target (p : Nat.Primes) (hp : p ∈ s) : ℚ_[p] :=
    (((p : ℕ) : ℚ_[p]) ^ e p / (D : ℚ_[p])) * normalizedCoefficient (b p hp) (e p)
  have htarget (p : Nat.Primes) (hp : p ∈ s) : ‖target p hp‖ = 1 :=
    normalized_target_norm_one s e p hp (b p hp) (hb p hp) (hparity p hp)
  let targetInt (p : Nat.Primes) (hp : p ∈ s) : ℤ_[p] :=
    ⟨target p hp, (htarget p hp).le⟩
  have htargetUnit (p : Nat.Primes) (hp : p ∈ s) : IsUnit (targetInt p hp) :=
    PadicInt.isUnit_iff.mpr (htarget p hp)
  let U : HGM.Core.MeyerPrimeApproximation.UnitTargets s :=
    fun p hp => (htargetUnit p hp).unit
  have hU (p : Nat.Primes) (hp : p ∈ s) :
      ((U p hp : ℤ_[p]) : ℚ_[p]) = target p hp := by
    exact congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (htargetUnit p hp).unit_spec
  let ε (p : Nat.Primes) (_hp : p ∈ s) : ℝ := ‖(2 : ℚ_[p])‖ ^ 2
  have hε (p : Nat.Primes) (hp : p ∈ s) : 0 < ε p hp := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (by norm_num))
  obtain ⟨q, hqB, hqprime, hqs, hqclose⟩ :=
    HGM.Core.MeyerPrimeApproximation.prime_unit_approximation_outside s U ε hε B
  let t : ℚ := (D : ℚ) * (q : ℚ)
  have ht : 0 < t := mul_pos (by exact_mod_cast hD) (by exact_mod_cast hqprime.pos)
  refine ⟨t, q, ht, hqB, hqprime, hqs, ?_, ?_⟩
  · intro p hp
    have hnear : ‖(q : ℚ_[p]) - target p hp‖ <
        ‖target p hp‖ * ‖(2 : ℚ_[p])‖ ^ 2 := by
      simpa only [hU, ε, htarget, one_mul] using hqclose p hp
    have htargetne : target p hp ≠ 0 := norm_ne_zero_iff.mp (by rw [htarget]; norm_num)
    obtain ⟨r, hrne, hr⟩ := HGM.Core.MeyerSquare.exists_square_factor_of_close
      (q : ℚ_[p]) (target p hp) htargetne hnear
    have hpne : (((p : ℕ) : ℚ_[p])) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have hDne : (D : ℚ_[p]) ≠ 0 := by exact_mod_cast hD.ne'
    refine ⟨((p : ℕ) : ℚ_[p]) ^ scaleExponent (b p hp) (e p) * r,
      mul_ne_zero (zpow_ne_zero _ hpne) hrne, ?_⟩
    simp only [t, Rat.cast_mul, Rat.cast_natCast]
    rw [hr]
    dsimp only [target, normalizedCoefficient]
    rw [zpow_neg, zpow_natCast]
    field_simp [hDne, hpne]
  · intro p hp hpq
    simp only [t, Rat.cast_mul, Rat.cast_natCast]
    rw [norm_mul, norm_primeProduct_of_not_mem s e p hp]
    have hcop : (p : ℕ).Coprime q := (Nat.coprime_primes p.property hqprime).mpr hpq
    rw [Padic.norm_natCast_eq_one_iff.mpr hcop, one_mul]

end HGM.Core.MeyerPrimeSelection
