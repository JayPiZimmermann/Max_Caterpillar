import research.sN.fiber_counts.c64.Flip

/-! # Two comparison neurons of opposite orientation -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

lemma dot_lin (l l' : Feat) (s : ℝ) (φ : Feat) :
    dot (fun c => l c + s * l' c) φ = dot l φ + s * dot l' φ := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- No nontrivial combination of the two endpoint rows has vanishing code part. -/
lemma code_combo_ne (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (s t : ℝ)
    (h : s ≠ 0 ∨ t ≠ 0) :
    s * inverseCode U 0 0 + t * inverseCode U 1 0 ≠ 0 ∨
      s * inverseCode U 0 1 + t * inverseCode U 1 1 ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := inverseCode_rightInverse U hU
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2⟩ := hc
  have E : (U 0 0 * U 1 1 - U 0 1 * U 1 0) *
      (inverseCode U 0 0 * inverseCode U 1 1 - inverseCode U 0 1 * inverseCode U 1 0) = 1 := by
    linear_combination (U 1 0 * inverseCode U 0 1 + U 1 1 * inverseCode U 1 1) * h1 + h4 -
      (U 1 0 * inverseCode U 0 0 + U 1 1 * inverseCode U 1 0) * h2
  have hs : s = 0 := by
    linear_combination (-s) * E + (U 0 0 * U 1 1 - U 0 1 * U 1 0) *
      (inverseCode U 1 1 * c1 - inverseCode U 1 0 * c2)
  have ht : t = 0 := by
    linear_combination (-t) * E + (U 0 0 * U 1 1 - U 0 1 * U 1 0) *
      (inverseCode U 0 0 * c2 - inverseCode U 0 1 * c1)
  rcases h with h | h
  · exact h hs
  · exact h ht

lemma rest_sum (U : Fin 2 → Fin 2 → ℝ) (W : Fin 4 → Feat) (w : Fin 4 → ℝ)
    (hex : ExactK U W w) (α β : ℝ) (hα : 0 < α) (hβ : β < 0)
    (h0 : W 0 = α • comparisonRow U) (h1 : W 1 = β • comparisonRow U)
    (hj : w 0 * α + w 1 * (-β) = 1) (φ : Feat) (hφ : InK φ) :
    w 2 * relu (dot (W 2) φ) + w 3 * relu (dot (W 3) φ) =
      dot (baselineRow U) φ + (w 1 * (-β)) * dot (comparisonRow U) φ := by
  have h := hex φ hφ
  unfold KSum at h
  have e : β * dot (comparisonRow U) φ = (-β) * (-dot (comparisonRow U) φ) := by ring
  rw [Fin.sum_univ_four, h0, h1, dot_smul, dot_smul, relu_mul_pos hα, e,
    relu_mul_pos (neg_pos.mpr hβ), target_eq_pos] at h
  have h1r := relu_sub_relu_neg (dot (comparisonRow U) φ)
  linear_combination h + (w 1 * (-β)) * h1r - relu (dot (comparisonRow U) φ) * hj

lemma two_atoms_real (t w0 w1 α β JN x b ρ ν ρ' ν' x2 y2 x3 y3 w2 w3 : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα : 0 < α) (hβ : β < 0) (hJN : JN = w1 * (-β))
    (hj : w0 * α + JN = 1) (hρ : 0 ≤ ρ) (hν : 0 ≤ ν) (hρ' : 0 ≤ ρ') (hν' : 0 ≤ ν')
    (hL : ρ - ν = b + JN * x) (hB : ρ' - ν' = b)
    (hsol : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w2 * relu (x2 * ρ + y2 * ν) + w3 * relu (x3 * ρ + y3 * ν) = ρ - ν) :
    (w0 + t * ((w0 + JN / α) - w0)) * relu (α * x + t * (α * x - α * x)) +
      (w1 + t * (0 - w1)) * relu (β * x + t * (β * x - β * x)) +
      (w2 + t * (w2 - w2)) *
        relu ((x2 * ρ + y2 * ν) + t * ((x2 * ρ' + y2 * ν') - (x2 * ρ + y2 * ν))) +
      (w3 + t * (w3 - w3)) *
        relu ((x3 * ρ + y3 * ν) + t * ((x3 * ρ' + y3 * ν') - (x3 * ρ + y3 * ν)))
      = relu x + b := by
  have e0 : α * x + t * (α * x - α * x) = α * x := by ring
  have e1 : β * x + t * (β * x - β * x) = (-β) * (-x) := by ring
  have e2 : (x2 * ρ + y2 * ν) + t * ((x2 * ρ' + y2 * ν') - (x2 * ρ + y2 * ν)) =
      x2 * ((1 - t) * ρ + t * ρ') + y2 * ((1 - t) * ν + t * ν') := by ring
  have e3 : (x3 * ρ + y3 * ν) + t * ((x3 * ρ' + y3 * ν') - (x3 * ρ + y3 * ν)) =
      x3 * ((1 - t) * ρ + t * ρ') + y3 * ((1 - t) * ν + t * ν') := by ring
  rw [e0, e1, e2, e3, relu_mul_pos hα, relu_mul_pos (neg_pos.mpr hβ)]
  have ht : 0 ≤ 1 - t := by linarith
  have hs := hsol ((1 - t) * ρ + t * ρ') ((1 - t) * ν + t * ν')
    (add_nonneg (mul_nonneg ht hρ) (mul_nonneg ht0 hρ'))
    (add_nonneg (mul_nonneg ht hν) (mul_nonneg ht0 hν'))
  have hd : JN / α * α = JN := div_mul_cancel _ hα.ne'
  have h1 := relu_sub_relu_neg x
  linear_combination hs + (t * relu x) * hd - ((1 - t) * relu (-x)) * hJN -
    ((1 - t) * JN) * h1 + relu x * hj + (1 - t) * hL + t * hB

/-- Two comparison neurons of opposite orientation whose jumps add up to one: the jump of
the negatively oriented one can be moved to the positively oriented one. -/
theorem two_atoms (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) (α β : ℝ) (hα : 0 < α) (hβ : β < 0)
    (h0 : W 0 = α • comparisonRow U) (h1 : W 1 = β • comparisonRow U)
    (hj : w 0 * α + w 1 * (-β) = 1) :
    Conn U (W, w) (Epos U) := by
  classical
  have hL : ∃ L : Feat, L = fun c => baselineRow U c + (w 1 * (-β)) * comparisonRow U c :=
    ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ := hL
  have hdotL : ∀ φ, dot L φ =
      dot (baselineRow U) φ + (w 1 * (-β)) * dot (comparisonRow U) φ := by
    intro φ
    rw [hLdef, dot_lin]
  have hS : ∀ φ, InK φ →
      ∑ k in ({2, 3} : Finset (Fin 4)), w k * relu (dot (W k) φ) = dot L φ := by
    intro φ hφ
    rw [Finset.sum_pair (by decide), hdotL]
    exact rest_sum U W w hex α β hα hβ h0 h1 hj φ hφ
  have hip : ∃ ip : Fin 6, (ip = 0 ∨ ip = 1) ∧ 0 < L ip := by
    by_cases hJ : 0 < w 1 * (-β)
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [hLdef]
      show (0:ℝ) < 0 + w 1 * (-β) * 1
      linarith
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [hLdef]
      show (0:ℝ) < 1 + w 1 * (-β) * (-1)
      linarith
  obtain ⟨ip, hip, hLip⟩ := hip
  have h3 : L 3 = -L 2 := by
    rw [hLdef]
    show -inverseCode U 1 0 + w 1 * (-β) * -(inverseCode U 0 0 - inverseCode U 1 0) =
      -(inverseCode U 1 0 + w 1 * (-β) * (inverseCode U 0 0 - inverseCode U 1 0))
    ring
  have h5 : L 5 = -L 4 := by
    rw [hLdef]
    show -inverseCode U 1 1 + w 1 * (-β) * -(inverseCode U 0 1 - inverseCode U 1 1) =
      -(inverseCode U 1 1 + w 1 * (-β) * (inverseCode U 0 1 - inverseCode U 1 1))
    ring
  have hcode : L 2 ≠ 0 ∨ L 4 ≠ 0 := by
    have hst : w 1 * (-β) ≠ 0 ∨ 1 - w 1 * (-β) ≠ 0 := by
      by_cases hz : w 1 * (-β) = 0
      · right
        rw [hz]
        norm_num
      · exact Or.inl hz
    rcases code_combo_ne U hU (w 1 * (-β)) (1 - w 1 * (-β)) hst with h | h
    · left
      intro h'
      apply h
      rw [← h', hLdef]
      show _ = inverseCode U 1 0 + w 1 * (-β) * (inverseCode U 0 0 - inverseCode U 1 0)
      ring
    · right
      intro h'
      apply h
      rw [← h', hLdef]
      show _ = inverseCode U 1 1 + w 1 * (-β) * (inverseCode U 0 1 - inverseCode U 1 1)
      ring
  obtain ⟨im, p, hLim, hLp, hp0, hp1, hfree⟩ := collapse_data L h3 h5 hcode
  have hpip : p ≠ ip := by
    rcases hip with rfl | rfl
    · exact hp0
    · exact hp1
  have hc := collapse U W w hex {2, 3} L ip im p hip hLip hLim hLp hpip hfree hS
  have e : (fun k => if k ∈ ({2, 3} : Finset (Fin 4)) then
        colRow L (W k ip / L ip) (W k im / (-L im)) else W k) =
      ![W 0, W 1, colRow L (W 2 ip / L ip) (W 2 im / (-L im)),
        colRow L (W 3 ip / L ip) (W 3 im / (-L im))] := by
    funext k
    fin_cases k
    · show (if (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) then _ else _) = _
      rw [if_neg (by decide)]
      rfl
    · show (if (1 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) then _ else _) = _
      rw [if_neg (by decide)]
      rfl
    · show (if (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) then _ else _) = _
      rw [if_pos (by decide)]
      rfl
    · show (if (3 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) then _ else _) = _
      rw [if_pos (by decide)]
      rfl
  rw [e] at hc
  have hexc := hc.exact_iff'.mp hex
  have hsol : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w 2 * relu (W 2 ip / L ip * ρ + W 2 im / (-L im) * ν) +
        w 3 * relu (W 3 ip / L ip * ρ + W 3 im / (-L im) * ν) = ρ - ν := by
    intro ρ ν hρ hν
    obtain ⟨φ, hφ, q1, q2⟩ := quadrant_point L ip im p hip hLip hLim hpip hfree ρ ν hρ hν
    have hr := rest_sum U _ w hexc α β hα hβ h0 h1 hj φ hφ
    change w 2 * relu (dot (colRow L (W 2 ip / L ip) (W 2 im / (-L im))) φ) +
      w 3 * relu (dot (colRow L (W 3 ip / L ip) (W 3 im / (-L im))) φ) = _ at hr
    rw [dot_colRow, dot_colRow, q1, q2, ← hdotL, ← dot_posPart_sub, q1, q2] at hr
    exact hr
  have hseg : Conn U
      (![W 0, W 1, colRow L (W 2 ip / L ip) (W 2 im / (-L im)),
        colRow L (W 3 ip / L ip) (W 3 im / (-L im))], w)
      (![W 0, W 1, colRow (baselineRow U) (W 2 ip / L ip) (W 2 im / (-L im)),
        colRow (baselineRow U) (W 3 ip / L ip) (W 3 im / (-L im))],
        ![w 0 + w 1 * (-β) / α, 0, w 2, w 3]) := by
    apply conn_seg
    intro t ht0 ht1 φ hφ
    rw [Fin.sum_univ_four, target_eq_pos]
    show (w 0 + t * ((w 0 + w 1 * (-β) / α) - w 0)) *
        relu (dot (W 0) φ + t * (dot (W 0) φ - dot (W 0) φ)) +
      (w 1 + t * (0 - w 1)) * relu (dot (W 1) φ + t * (dot (W 1) φ - dot (W 1) φ)) +
      (w 2 + t * (w 2 - w 2)) *
        relu (dot (colRow L (W 2 ip / L ip) (W 2 im / (-L im))) φ +
          t * (dot (colRow (baselineRow U) (W 2 ip / L ip) (W 2 im / (-L im))) φ -
            dot (colRow L (W 2 ip / L ip) (W 2 im / (-L im))) φ)) +
      (w 3 + t * (w 3 - w 3)) *
        relu (dot (colRow L (W 3 ip / L ip) (W 3 im / (-L im))) φ +
          t * (dot (colRow (baselineRow U) (W 3 ip / L ip) (W 3 im / (-L im))) φ -
            dot (colRow L (W 3 ip / L ip) (W 3 im / (-L im))) φ)) = _
    rw [h0, h1]
    simp only [dot_smul, dot_colRow]
    exact two_atoms_real t (w 0) (w 1) α β (w 1 * (-β)) (dot (comparisonRow U) φ)
      (dot (baselineRow U) φ) (dot (posPart L) φ) (dot (negPart L) φ)
      (dot (posPart (baselineRow U)) φ) (dot (negPart (baselineRow U)) φ) _ _ _ _ (w 2) (w 3)
      ht0 ht1 hα hβ rfl hj
      (dot_nonneg _ _ (posPart_nonneg L) hφ.1) (dot_nonneg _ _ (negPart_nonneg L) hφ.1)
      (dot_nonneg _ _ (posPart_nonneg _) hφ.1) (dot_nonneg _ _ (negPart_nonneg _) hφ.1)
      (by rw [dot_posPart_sub, hdotL]) (dot_posPart_sub _ _) hsol
  have hexs := hseg.exact_iff'.mp hexc
  have hfin := unit_atom_any U hU _ _ hexs 0 α hα.ne' h0
    (by
      show (w 0 + w 1 * (-β) / α) * |α| = 1
      rw [abs_of_pos hα, add_mul, div_mul_cancel _ hα.ne']
      exact hj)
  exact hc.trans (hseg.trans hfin)

#print axioms two_atoms
end MaxCaterpillar.Fiber.C64
