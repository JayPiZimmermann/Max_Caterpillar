import research.sN.wip_counts.z4.Overlap

/-! # z4 / DiagKink: kink balance along the diagonal

`diag_kink` : at a point `y` at which no second-hidden-layer preactivation vanishes, the
diagonal second difference of an exact bias-free network vanishes, so
`Σₖ dₖ [preₖ(y) > 0] Σ_{j : Aⱼ·y = 0} Wₖⱼ |sⱼ| = 0`.
Zero-sum rows are constant along the diagonal, so only the nonzero-sum rows vanishing at
`y` contribute (at a point of a class hyperplane `u·y = 0` off the other classes this is
`Σₖ dₖ [preₖ(y) > 0] Ωₖ(u) = 0`). Consumer: the facet step of `cform4` (NOTES.md).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ4

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier

variable {N h₁ h₂ : ℕ}

lemma relu_step (a s t : ℝ) (ht : 0 < t) (hsm : a ≠ 0 → |t * s| < |a|) :
    relu (a + t * s) = relu a + t * (if 0 < a then s else if a = 0 then relu s else 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h1 := hsm ha.ne
    rw [abs_of_neg ha] at h1
    have h2 := (abs_lt.1 h1).2
    rw [relu_of_nonpos (by linarith), relu_of_nonpos ha.le, if_neg (by linarith),
      if_neg ha.ne]
    ring
  · subst ha
    rw [zero_add, relu_mul_pos ht, if_neg (lt_irrefl 0), if_pos rfl]
    simp [relu]
  · have h1 := hsm ha.ne'
    rw [abs_of_pos ha] at h1
    have h2 := (abs_lt.1 h1).1
    rw [relu_of_nonneg (by linarith), relu_of_nonneg ha.le, if_pos ha]

lemma relu_add_relu_neg' (u : ℝ) : relu u + relu (-u) = |u| := by
  rcases le_total 0 u with hu | hu
  · rw [relu_of_nonneg hu, relu_of_nonpos (neg_nonpos.mpr hu), abs_of_nonneg hu]
    ring
  · rw [relu_of_nonpos hu, relu_of_nonneg (neg_nonneg.mpr hu), abs_of_nonpos hu]
    ring

lemma relu_near (P R t : ℝ) (hP : P ≠ 0) (hsm : |t * R| < |P|) :
    relu (P + t * R) = if 0 < P then P + t * R else 0 := by
  rcases lt_or_gt_of_ne hP with h | h
  · rw [abs_of_neg h] at hsm
    have := (abs_lt.1 hsm).2
    rw [relu_of_nonpos (by linarith), if_neg (by linarith)]
  · rw [abs_of_pos h] at hsm
    have := (abs_lt.1 hsm).1
    rw [relu_of_nonneg (by linarith), if_pos h]

/-- **Kink balance along the diagonal.** -/
theorem diag_kink [NeZero N] (net : ZNet N h₁ h₂) (h : ∀ x, net.eval x = Maximum N x)
    (y : Point N) (hpre : ∀ k, (∑ j, net.W k j * relu (lin (net.A j) y)) ≠ 0) :
    ∑ k, net.d k * (if 0 < ∑ j, net.W k j * relu (lin (net.A j) y) then
      ∑ j, net.W k j * (if lin (net.A j) y = 0 then |net.s j| else 0) else 0) = 0 := by
  classical
  set P : Fin h₂ → ℝ := fun k => ∑ j, net.W k j * relu (lin (net.A j) y) with hP
  set Rp : Fin h₂ → ℝ := fun k => ∑ j, net.W k j * (if 0 < lin (net.A j) y then net.s j
    else if lin (net.A j) y = 0 then relu (net.s j) else 0) with hRp
  set Rm : Fin h₂ → ℝ := fun k => ∑ j, net.W k j * (if 0 < lin (net.A j) y then -net.s j
    else if lin (net.A j) y = 0 then relu (-net.s j) else 0) with hRm
  set Q : Fin h₂ → ℝ := fun k =>
    ∑ j, net.W k j * (if lin (net.A j) y = 0 then |net.s j| else 0) with hQ
  -- small parameters
  have hrows : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, lin (net.A j) y ≠ 0 →
      |t * net.s j| < |lin (net.A j) y| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : lin (net.A j) y = 0
    · exact Filter.eventually_of_forall fun t h0 => absurd hj h0
    · exact (eventually_small (net.s j) (abs_pos.2 hj)).mono fun t ht _ => ht
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, |t * Rp k| < |P k| :=
    Filter.eventually_all.2 fun k => eventually_small _ (abs_pos.2 (hpre k))
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, |t * Rm k| < |P k| :=
    Filter.eventually_all.2 fun k => eventually_small _ (abs_pos.2 (hpre k))
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, ht⟩ := (((hrows.and hp).and hm).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  -- the preactivations at `y ± t·1`
  have eplus : ∀ k, (∑ j, net.W k j * relu (lin (net.A j) (y + diag t))) = P k + t * Rp k := by
    intro k
    simp only [hP, hRp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [net.lin_add_diag, mul_comm t (net.s j), ← mul_comm t]
    rw [relu_step _ _ _ ht0 (h1 j)]
    ring
  have eminus : ∀ k, (∑ j, net.W k j * relu (lin (net.A j) (y + diag (-t)))) =
      P k + t * Rm k := by
    intro k
    simp only [hP, hRm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [net.lin_add_diag, show -t * net.s j = t * (-net.s j) by ring]
    rw [relu_step _ _ _ ht0 (fun hj => by rw [mul_neg, abs_neg]; exact h1 j hj)]
    ring
  have hRQ : ∀ k, Rp k + Rm k = Q k := by
    intro k
    simp only [hRp, hRm, hQ, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hpos : 0 < lin (net.A j) y
    · rw [if_pos hpos, if_pos hpos, if_neg hpos.ne']
      ring
    · by_cases h0 : lin (net.A j) y = 0
      · rw [if_neg hpos, if_neg hpos, if_pos h0, if_pos h0, if_pos h0,
          relu_add_relu_neg']
      · rw [if_neg hpos, if_neg hpos, if_neg h0, if_neg h0, if_neg h0]
        ring
  -- the second difference of the network along the diagonal
  have hsd : net.eval (y + diag t) + net.eval (y + diag (-t)) = 2 * net.eval y := by
    rw [h, h, h, Maximum_add_diag, Maximum_add_diag]
    ring
  have hev : ∀ x, net.eval x = ∑ k, net.d k * relu (∑ j, net.W k j * relu (lin (net.A j) x)) :=
    fun x => rfl
  rw [hev, hev, hev] at hsd
  simp only [eplus, eminus] at hsd
  have hterm : ∀ k, net.d k * relu (P k + t * Rp k) + net.d k * relu (P k + t * Rm k) -
      2 * (net.d k * relu (P k)) =
      t * (net.d k * (if 0 < P k then Q k else 0)) := by
    intro k
    rw [relu_near _ _ _ (hpre k) (h2 k), relu_near _ _ _ (hpre k) (h3 k)]
    by_cases hk : 0 < P k
    · rw [if_pos hk, if_pos hk, if_pos hk, relu_of_nonneg hk.le, ← hRQ k]
      ring
    · rw [if_neg hk, if_neg hk, if_neg hk,
        relu_of_nonpos (le_of_not_lt hk)]
      ring
  have htot : t * ∑ k, net.d k * (if 0 < P k then Q k else 0) = 0 := by
    have e1 : ∑ k, (net.d k * relu (P k + t * Rp k) + net.d k * relu (P k + t * Rm k) -
        2 * (net.d k * relu (P k))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have e2 : ∑ k, (net.d k * relu (P k + t * Rp k) + net.d k * relu (P k + t * Rm k) -
        2 * (net.d k * relu (P k))) = t * ∑ k, net.d k * (if 0 < P k then Q k else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hterm k
    rw [← e2, e1]
  rcases mul_eq_zero.1 htot with h0 | h0
  · exact absurd h0 ht0.ne'
  · exact h0

end MaxCaterpillar.Fiber.WipZ4
