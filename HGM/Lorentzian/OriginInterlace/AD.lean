import HGM.Lorentzian.OriginInterlace.Turns

/-!
# Interlacing for the raw generic seeds

Measure angles in full turns. For both families the first polynomial has equally spaced roots
at (i + r) / N. In each gap either j times the angle crosses an integer, or (N - j) times
the angle crosses an integer plus r. Coprimality excludes crossings at either endpoint.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.Classification

private theorem gap_crossing {x y : ℝ} {N j : ℕ}
    (hx : 0 < x) (hj : 0 < j) (hjN : j < N) (hgap : y * N = x * N + 1)
    (hxj : ∀ a : ℕ, x * j ≠ (a : ℝ)) (hyj : ∀ a : ℕ, y * j ≠ (a : ℝ)) :
    ∃ t : ℝ, x < t ∧ t < y ∧ (turn t ^ j = 1 ∨ turn t ^ (N - j) = turn (x * N)) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hk' : 0 < ((N - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjN
  let a : ℕ := ⌊x * j⌋₊
  have ha : (a : ℝ) < x * j :=
    lt_of_le_of_ne (Nat.floor_le (mul_pos hx hj').le) (hxj a).symm
  have ha' : x * j < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hne : y * j ≠ (a : ℝ) + 1 := by simpa using hyj (a + 1)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(x * N - a) / ((N - j : ℕ) : ℝ), (lt_div_iff₀ hk').mpr ?_,
      (div_lt_iff₀ hk').mpr ?_, Or.inr ?_⟩
    · rw [Nat.cast_sub hjN.le, mul_sub]; linarith
    · rw [Nat.cast_sub hjN.le, mul_sub]; linarith
    · rw [turn_pow, div_mul_cancel₀ _ hk'.ne']
      have he := turn_add (x * N - a) (a : ℝ)
      simpa only [sub_add_cancel, turn_nat, mul_one] using he.symm
  · refine ⟨((a : ℝ) + 1) / j, (lt_div_iff₀ hj').mpr ha',
      (div_lt_iff₀ hj').mpr h, Or.inl ?_⟩
    rw [turn_pow, div_mul_cancel₀ _ hj'.ne']
    simpa using turn_nat (a + 1)

private theorem coprime_not_integer {p q j : ℕ} (hp : 0 < p) (hpq : p < q)
    (hc : Nat.Coprime j q) (a : ℕ) : (p : ℝ) / q * j ≠ (a : ℝ) := by
  intro he
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [div_mul_eq_mul_div, div_eq_iff hq] at he
  have he' : p * j = a * q := by exact_mod_cast he
  exact Nat.not_dvd_of_pos_of_lt hp hpq
    (hc.symm.dvd_of_dvd_mul_right (he' ▸ dvd_mul_left q a))

private theorem turns_of_grid {P Q : ℤ[X]} {m N j : ℕ} {r : ℝ}
    (hj : 0 < j) (hjN : j < N) (hr : 0 < r)
    (hb : ∀ i : Fin m, (i.val : ℝ) + r < N)
    (hc : ∀ (i : Fin m) (a : ℕ), ((i.val : ℝ) + r) / N * j ≠ (a : ℝ))
    (hP : ∀ t : ℝ, 0 < t → t < 1 → turn t ^ N = turn r →
      (P.map (Int.castRingHom ℂ)).eval (turn t) = 0)
    (hQ : ∀ t : ℝ, (turn t ^ j = 1 ∨ (0 < t ∧ t < 1 ∧ turn t ^ (N - j) = turn r)) →
      (Q.map (Int.castRingHom ℂ)).eval (turn t) = 0) :
    Turns P Q m := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_trans hj hjN)
  let φ (i : Fin m) := ((i.val : ℝ) + r) / N
  have hpos (i : Fin m) : 0 < φ i := div_pos (by positivity) hN
  have hlt (i : Fin m) : φ i < 1 := (div_lt_one hN).mpr (hb i)
  have hmul (i : Fin m) : φ i * N = (i.val : ℝ) + r := div_mul_cancel₀ _ hN.ne'
  have he (i : Fin m) : turn (φ i * N) = turn r := by
    rw [hmul, turn_add, turn_nat, one_mul]
  have ht (i : Fin m) : ∃ t : ℝ, (i.val = 0 → t = 0) ∧ t < φ i ∧
      (∀ k : Fin m, k < i → φ k < t) ∧ (Q.map (Int.castRingHom ℂ)).eval (turn t) = 0 := by
    by_cases hi : i.val = 0
    · refine ⟨0, fun _ => rfl, hpos i, fun k hk => by omega, hQ _ (Or.inl ?_)⟩
      rw [show turn 0 = 1 by simpa using turn_nat 0, one_pow]
    · let l : Fin m := ⟨i.val - 1, by omega⟩
      have hl : l.val + 1 = i.val := by dsimp [l]; omega
      have hg : φ i * N = φ l * N + 1 := by
        rw [hmul, hmul, ← hl, Nat.cast_add, Nat.cast_one]; ring
      obtain ⟨t, h₁, h₂, h₃⟩ := gap_crossing (hpos l) hj hjN hg (hc l) (hc i)
      refine ⟨t, fun hi' => (hi hi').elim, h₂, ?_, hQ t ?_⟩
      · intro k hk
        have hkl : (k.val : ℝ) ≤ l.val := by exact_mod_cast (show k.val ≤ l.val by omega)
        exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hN).mpr (add_le_add_left hkl r)) h₁
      · exact h₃.imp_right (fun h => ⟨(hpos l).trans h₁, h₂.trans (hlt i), h.trans (he l)⟩)
  choose θ h₀ h₁ h₂ h₃ using ht
  exact ⟨θ, φ, h₀, h₁, hlt, fun i k hik => h₂ k i hik, h₃,
    fun i => hP _ (hpos i) (hlt i) ((turn_pow _ _).trans (he i))⟩

private theorem geomSum_root {t : ℝ} {k : ℕ} (h₀ : 0 < t) (h₁ : t < 1)
    (ht : turn t ^ k = turn 1) :
    ((geomSum k).map (Int.castRingHom ℂ)).eval (turn t) = 0 := by
  have hz : turn t ≠ 1 := by
    intro he
    apply h₀.ne'
    exact turn_inj ⟨h₀.le, h₁⟩ (by simp) (he.trans (by simpa using (turn_nat 0).symm))
  have he := congrArg (fun F : ℤ[X] => (F.map (Int.castRingHom ℂ)).eval (turn t))
    (X_sub_one_mul_geomSum k)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_pow, eval_mul, eval_sub, eval_X, eval_one, eval_pow, ht,
    show turn 1 = 1 by simpa using turn_nat 1, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

/-- Both generic families interlace, starting with the second polynomial's root at 1. -/
theorem GenericSeed.turns_rawPair (g : GenericSeed) (hg : g.Admissible) :
    Turns g.rawPair.1 g.rawPair.2 g.rank := by
  cases g with
  | A m j =>
    obtain ⟨hm, hj, hjm, hc⟩ := hg
    change Turns (geomSum (m + 1)) ((X ^ j - 1) * geomSum (m + 1 - j)) m
    apply turns_of_grid (N := m + 1) (j := j) (r := 1) hj (by omega) one_pos
    · intro i
      exact_mod_cast (show i.val + 1 < m + 1 by omega)
    · intro i a
      simpa only [Nat.cast_add, Nat.cast_one] using
        coprime_not_integer (p := i.val + 1) (by omega) (by omega) hc a
    · exact fun t h₀ h₁ ht => geomSum_root h₀ h₁ ht
    · intro t ht
      rw [Polynomial.map_mul, eval_mul, mul_eq_zero]
      rcases ht with ht | ⟨h₀, h₁, ht⟩
      · left; simp [ht]
      · exact Or.inr (geomSum_root h₀ h₁ ht)
  | D m j =>
    obtain ⟨hm, hj, hjm, hc⟩ := hg
    change Turns (X ^ m + 1) ((X ^ j - 1) * (X ^ (m - j) + 1)) m
    apply turns_of_grid (N := m) (j := j) (r := 1 / 2) hj hjm (by norm_num)
    · intro i
      have h : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast (show i.val + 1 ≤ m by omega)
      linarith
    · intro i a
      have he : ((i.val : ℝ) + 1 / 2) / m =
          ((2 * i.val + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
        push_cast
        ring
      rw [he]
      exact coprime_not_integer (by omega) (by omega) hc a
    · intro t _ _ ht
      rw [turn_half] at ht
      simp [ht]
    · intro t ht
      rw [Polynomial.map_mul, eval_mul, mul_eq_zero]
      rcases ht with ht | ⟨_, _, ht⟩
      · left; simp [ht]
      · rw [turn_half] at ht
        right; simp [ht]

end HGM.Lorentzian.Classification
