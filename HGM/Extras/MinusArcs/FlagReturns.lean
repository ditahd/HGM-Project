import HGM.Extras.MinusArcs.Flag

/-!
# Exact facets of the even spectral return

The algebraic facet identities for the last step of the minus-floor flag.
These are identities for the explicit interpolation weights and generators;
no sign or cone-preservation hypothesis is used.
-/

noncomputable section

namespace HGM.Dwork

variable {m : ℕ}

 theorem average_singleton (x : ℝ) (H : ℝ → ℝ) : average {x} H = H x := by
  classical
  simp [average,epsilon]

/-- The final tail of a prefix consists of its newly inserted node. -/
 theorem prefixSet_last_sdiff (θ : Fin m → ℝ) (hinj : Function.Injective θ) (t : Fin m) :
    prefixSet θ (t.val+1) \ prefixSet θ t.val = {θ t} := by
  classical
  have ht : θ t ∉ prefixSet θ t.val := by
    rw [prefixSet_mem_iff θ hinj]
    omega
  rw [prefixSet_insert]
  ext a
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨ha,hnot⟩
    exact ha.resolve_right hnot
  · intro ha
    subst a
    exact ⟨Or.inl rfl,ht⟩

/-- The exact old-facet formula on the new insertion generator. -/
 theorem facet_ee_flagF (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ j, 0 < θ j ∧ θ j < Real.pi) (s t : Fin m) (hst : s.val ≤ t.val) (k i : ℕ) :
    facet θ s (eeMap θ (prefixEpsilon θ (t.val+1)) k i (flagF θ t)) =
      w (θ t) * (average (prefixSet θ (t.val+1)) (U (k : ℤ)) -
        average (prefixSet θ (t.val+1) \ prefixSet θ s.val)
          (fun a => D (i : ℤ) a / w a)) := by
  classical
  have hf : flagF θ t = w (θ t) •
      (fun j => (1/w (θ j))*prefixEpsilon θ (t.val+1) j) := by
    ext j
    rw [flagF_formula θ hinj hθ]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [hf,map_smul,map_smul,smul_eq_mul]
  change w (θ t) * facet θ s
    (rankOneMap (prefixEpsilon θ (t.val+1))
      (fun j => -D (i : ℤ) (θ j)) (fun j => w (θ j)*U (k : ℤ) (θ j))
      (fun j => (1/w (θ j))*prefixEpsilon θ (t.val+1) j)) = _
  rw [facet_rankOneMap_prefixEpsilon θ hinj hθ s (t.val+1) (by omega)
    (fun a => -D (i : ℤ) a) (fun a => w a*U (k : ℤ) a) (fun a => 1/w a)]
  have hfirst :
      average (prefixSet θ (t.val+1) \ prefixSet θ s.val)
        (fun a => -D (i : ℤ) a*(1/w a)) =
      -average (prefixSet θ (t.val+1) \ prefixSet θ s.val) (fun a => D (i : ℤ) a/w a) := by
    have heq : (fun a => -D (i : ℤ) a*(1/w a)) =
        fun a => (-1 : ℝ)*(D (i : ℤ) a/w a) := by funext a; ring
    rw [heq,average_mul_left]
    ring
  have hsecond : average (prefixSet θ (t.val+1)) (fun a => (w a*U (k : ℤ) a)*(1/w a)) =
      average (prefixSet θ (t.val+1)) (U (k : ℤ)) := by
    apply average_congr
    intro a ha
    have hw := (w_pos (prefixSet_angles θ hθ (t.val+1) a ha)).ne'
    field_simp [hw]
  rw [hfirst,hsecond]
  ring

/-- The exact old-facet formula on the compensating generator. -/
 theorem facet_ee_flagG (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ j, 0 < θ j ∧ θ j < Real.pi) (s t : Fin m) (hst : s.val ≤ t.val) (k i : ℕ) :
    facet θ s (eeMap θ (prefixEpsilon θ (t.val+1)) k i (flagG θ t)) =
      w (θ t) * (average (prefixSet θ (t.val+1)) (fun a => (w a-1)*U (k : ℤ) a) -
        average (prefixSet θ (t.val+1) \ prefixSet θ s.val)
          (fun a => (w a-1)*D (i : ℤ) a/w a)) := by
  classical
  have hg : flagG θ t = w (θ t) •
      (fun j => ((w (θ j)-1)/w (θ j))*prefixEpsilon θ (t.val+1) j) := by
    ext j
    rw [flagG_formula θ hinj hθ]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [hg,map_smul,map_smul,smul_eq_mul]
  change w (θ t) * facet θ s
    (rankOneMap (prefixEpsilon θ (t.val+1))
      (fun j => -D (i : ℤ) (θ j)) (fun j => w (θ j)*U (k : ℤ) (θ j))
      (fun j => ((w (θ j)-1)/w (θ j))*prefixEpsilon θ (t.val+1) j)) = _
  rw [facet_rankOneMap_prefixEpsilon θ hinj hθ s (t.val+1) (by omega)
    (fun a => -D (i : ℤ) a) (fun a => w a*U (k : ℤ) a) (fun a => (w a-1)/w a)]
  have hfirst :
      average (prefixSet θ (t.val+1) \ prefixSet θ s.val)
        (fun a => -D (i : ℤ) a*((w a-1)/w a)) =
      -average (prefixSet θ (t.val+1) \ prefixSet θ s.val)
        (fun a => (w a-1)*D (i : ℤ) a/w a) := by
    have heq : (fun a => -D (i : ℤ) a*((w a-1)/w a)) =
        fun a => (-1 : ℝ)*((w a-1)*D (i : ℤ) a/w a) := by funext a; ring
    rw [heq,average_mul_left]
    ring
  have hsecond :
      average (prefixSet θ (t.val+1)) (fun a => (w a*U (k : ℤ) a)*((w a-1)/w a)) =
      average (prefixSet θ (t.val+1)) (fun a => (w a-1)*U (k : ℤ) a) := by
    apply average_congr
    intro a ha
    have hw := (w_pos (prefixSet_angles θ hθ (t.val+1) a ha)).ne'
    field_simp [hw]
  rw [hfirst,hsecond]
  ring

/-- On the newly inserted node, the tail average evaluates at that node. -/
 theorem facet_ee_flagF_last (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ j, 0 < θ j ∧ θ j < Real.pi) (t : Fin m) (k i : ℕ) :
    facet θ t (eeMap θ (prefixEpsilon θ (t.val+1)) k i (flagF θ t)) =
      w (θ t)*average (prefixSet θ (t.val+1)) (U (k : ℤ)) - D (i : ℤ) (θ t) := by
  rw [facet_ee_flagF θ hinj hθ t t le_rfl k i,prefixSet_last_sdiff θ hinj,average_singleton]
  field_simp [(w_pos (hθ t)).ne']

/-- The compensating generator's last facet, with its exact coefficient. -/
 theorem facet_ee_flagG_last (θ : Fin m → ℝ) (hinj : Function.Injective θ)
    (hθ : ∀ j, 0 < θ j ∧ θ j < Real.pi) (t : Fin m) (k i : ℕ) :
    facet θ t (eeMap θ (prefixEpsilon θ (t.val+1)) k i (flagG θ t)) =
      w (θ t)*average (prefixSet θ (t.val+1)) (fun a => (w a-1)*U (k : ℤ) a) +
        (1-w (θ t))*D (i : ℤ) (θ t) := by
  rw [facet_ee_flagG θ hinj hθ t t le_rfl k i,prefixSet_last_sdiff θ hinj,average_singleton]
  field_simp [(w_pos (hθ t)).ne']; ring

end HGM.Dwork
