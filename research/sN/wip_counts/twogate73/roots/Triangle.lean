import research.sN.wip_counts.twogate73.roots.TripleRay

/-! # No exact network has all its invariant rows inside one triangle of roots

If every translation-invariant first-hidden-layer row of an exact network is supported on a
pair of coordinates inside `{a, b, c}` (i.e. it is a multiple of `e_a - e_b`, `e_b - e_c` or
`e_a - e_c`), and `k0` is the only possible positive stationary second-hidden-layer neuron,
we reach a contradiction (`triangle_exclusion`): the pairs `{a,d}, {b,d}, {c,d}` are free, the
intercept `Gp k0` vanishes at `-e_a, -e_b, -e_c, -e_b-e_c, -e_a-e_c, -e_a-e_b`, and these six
linear conditions force `Gp k0` to vanish along `q1 + ε (e_a - e_d)`, `q1 = -e_b - 2 e_c`,
against the crease of the maximum on the wedge `x_a = x_d`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {N h₁ h₂ : ℕ}

lemma pick_zero_of_ne {s : ℝ} (hs : s ≠ 0) (x : ℝ) : pick s 0 x = 0 := by
  unfold pick
  rcases lt_or_gt_of_ne hs with h1 | h1
  · rw [if_neg (not_lt.2 h1.le), if_pos h1]
  · rw [if_pos h1]

lemma hinge_congr (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) (f : Fin h₁ → ℝ)
    (hf : ∀ j, nt.s j = 0 → lin (nt.A j) x = f j) :
    hinge nt k x = ∑ j, nt.W k j * pick (nt.s j) 0 (relu (f j)) := by
  unfold hinge
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : nt.s j = 0
  · rw [hf j hs]
  · rw [pick_zero_of_ne hs, pick_zero_of_ne hs]

lemma hinge_congr' (nt : ZNet N h₁ h₂) (k : Fin h₂) (x : Point N) (f : Fin h₁ → ℝ)
    (hf : ∀ j, nt.s j = 0 → relu (lin (nt.A j) x) = f j) :
    hinge nt k x = ∑ j, nt.W k j * pick (nt.s j) 0 (f j) := by
  unfold hinge
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : nt.s j = 0
  · rw [hf j hs]
  · rw [pick_zero_of_ne hs, pick_zero_of_ne hs]

lemma sum_pick_lin (W s r n : Fin h₁ → ℝ) (α β : ℝ) :
    ∑ j, W j * pick (s j) 0 (α * r j + β * n j) =
      α * ∑ j, W j * pick (s j) 0 (r j) + β * ∑ j, W j * pick (s j) 0 (n j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pick
  split_ifs <;> ring

lemma relu_tri (α β γ ε : ℝ) (hε : 0 ≤ ε) (hs : α + β + γ = 0)
    (h0 : α = 0 ∨ β = 0 ∨ γ = 0) :
    relu (-β - 2 * γ + ε * α) = (1 + ε) * relu α + relu (-γ) := by
  have hr0 : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl
  rcases h0 with h | h | h
  · have e : -β - 2 * γ + ε * α = -γ := by linear_combination -hs + (1 + ε) * h
    rw [e, h, hr0]
    ring
  · have e : -β - 2 * γ + ε * α = (2 + ε) * α := by linear_combination -2 * hs + h
    have e2 : -γ = α := by linear_combination -hs + h
    have hpos : (0 : ℝ) < 2 + ε := by linarith
    rw [e, relu_mul_pos hpos, e2]
    ring
  · have e : -β - 2 * γ + ε * α = (1 + ε) * α := by linear_combination -hs - h
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    rw [e, relu_mul_pos hpos, h, neg_zero, hr0]
    ring

/-- **Triangle exclusion.** -/
theorem triangle_exclusion (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hrows : ∀ j, net.s j = 0 →
      net.A j d = 0 ∧ (net.A j a = 0 ∨ net.A j b = 0 ∨ net.A j c = 0)) : False := by
  classical
  have hsum : ∀ j, net.s j = net.A j a + net.A j b + net.A j c + net.A j d := fun j =>
    sum_four' (net.A j) a b c d hab hac had hbc hbd hcd hcov
  have hz : ∀ j, net.s j = 0 → net.A j a + net.A j b + net.A j c = 0 := by
    intro j hs
    have e := hsum j
    rw [hs, (hrows j hs).1] at e
    linarith
  have fad : FreePair net a d b c := by
    intro j hs hb hc
    have e := hz j hs
    rw [(hrows j hs).1]
    linarith
  have fbd : FreePair net b d a c := by
    intro j hs ha hc
    have e := hz j hs
    rw [(hrows j hs).1]
    linarith
  have fcd : FreePair net c d a b := by
    intro j hs ha hb
    have e := hz j hs
    rw [(hrows j hs).1]
    linarith
  -- the crease point
  set q1 : Point 4 := (-1 : ℝ) • unitVec b + (-2 : ℝ) • unitVec c with hq1
  have hlq1 : ∀ A : Point 4, lin A q1 = -A b - 2 * A c := by
    intro A
    rw [hq1, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
    ring
  have hq1a : q1 a = 0 := by
    simp only [hq1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab,
      if_neg hac]
    ring
  have hq1d : q1 d = 0 := by
    simp only [hq1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hbd.symm,
      if_neg hcd.symm]
    ring
  have hq1max : ∀ i, q1 i ≤ q1 a := by
    intro i
    rw [hq1a]
    simp only [hq1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    split_ifs <;> linarith
  have hgen : ∀ j, net.s j = 0 → lin (net.A j) q1 ≠ 0 ∨ net.A j a = net.A j d := by
    intro j hs
    by_cases h0 : lin (net.A j) q1 = 0
    · right
      rw [hlq1] at h0
      have e := hz j hs
      rw [(hrows j hs).1]
      rcases (hrows j hs).2 with h1 | h1 | h1
      · exact h1
      · rw [h1] at h0 e
        linarith
      · rw [h1] at h0 e
        linarith
    · exact Or.inl h0
  obtain ⟨hT, -, -, ε0, hε0, hne⟩ := crease_point net h k0 hk0 a d had q1
    (hq1a.trans hq1d.symm) hq1max hgen
  apply hne ε0 hε0 le_rfl
  -- notation
  obtain ⟨L, hLdef⟩ : ∃ L : Point 4, L = ellp net k0 := ⟨_, rfl⟩
  have hL : L a + L b + L c + L d = 0 := by
    rw [← sum_four' L a b c d hab hac had hbc hbd hcd hcov, hLdef, sum_ellp, hT]
  obtain ⟨S1, hS1⟩ : ∃ S : ℝ, S = ∑ j, net.W k0 j * pick (net.s j) 0 (relu (net.A j a)) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : ℝ, S = ∑ j, net.W k0 j * pick (net.s j) 0 (relu (-net.A j a)) :=
    ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S : ℝ, S = ∑ j, net.W k0 j * pick (net.s j) 0 (relu (net.A j b)) :=
    ⟨_, rfl⟩
  obtain ⟨S4, hS4⟩ : ∃ S : ℝ, S = ∑ j, net.W k0 j * pick (net.s j) 0 (relu (-net.A j b)) :=
    ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S : ℝ, S = ∑ j, net.W k0 j * pick (net.s j) 0 (relu (net.A j c)) :=
    ⟨_, rfl⟩
  obtain ⟨S6, hS6⟩ : ∃ S : ℝ, S = ∑ j, net.W k0 j * pick (net.s j) 0 (relu (-net.A j c)) :=
    ⟨_, rfl⟩
  -- the sum relation
  have HR : S1 - S2 + S3 - S4 + S5 - S6 = 0 := by
    have e : S1 - S2 + S3 - S4 + S5 - S6 = ∑ j, net.W k0 j * pick (net.s j) 0
        (net.A j a + net.A j b + net.A j c) := by
      rw [hS1, hS2, hS3, hS4, hS5, hS6, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have ha := relu_sub_relu_neg (net.A j a)
      have hb := relu_sub_relu_neg (net.A j b)
      have hc := relu_sub_relu_neg (net.A j c)
      unfold pick
      split_ifs
      · ring
      · ring
      · linear_combination net.W k0 j * ha + net.W k0 j * hb + net.W k0 j * hc
    rw [e]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hs : net.s j = 0
    · rw [hz j hs]
      simp [pick]
    · rw [pick_zero_of_ne hs, mul_zero]
  -- per-row values at the test points
  have r4 : ∀ j, net.s j = 0 →
      lin (net.A j) ((-1 : ℝ) • unitVec b + (-1 : ℝ) • unitVec c) = net.A j a := by
    intro j hs
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    have := hz j hs
    linarith
  have r5 : ∀ j, net.s j = 0 →
      lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = net.A j b := by
    intro j hs
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    have := hz j hs
    linarith
  have r6 : ∀ j, net.s j = 0 →
      lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = net.A j c := by
    intro j hs
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    have := hz j hs
    linarith
  -- the six vanishing conditions
  have E1 : -L a + S2 = 0 := by
    have e := wedge_zero net h k0 hk0 b d a c hbd hab.symm hbc had.symm hcd.symm fbd
      ((-1 : ℝ) • unitVec a)
      (by simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm,
            if_neg had.symm])
      (by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm]
        split_ifs <;> norm_num)
    rw [Gp_split, ← hLdef, lin_neg_unit,
      hinge_congr net k0 ((-1 : ℝ) • unitVec a) (fun j => -net.A j a)
        (fun j _ => lin_neg_unit _ _), ← hS2] at e
    exact e
  have E2 : -L b + S4 = 0 := by
    have e := wedge_zero net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm fad
      ((-1 : ℝ) • unitVec b)
      (by simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab, if_neg hbd.symm])
      (by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab]
        split_ifs <;> norm_num)
    rw [Gp_split, ← hLdef, lin_neg_unit,
      hinge_congr net k0 ((-1 : ℝ) • unitVec b) (fun j => -net.A j b)
        (fun j _ => lin_neg_unit _ _), ← hS4] at e
    exact e
  have E3 : -L c + S6 = 0 := by
    have e := wedge_zero net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm fad
      ((-1 : ℝ) • unitVec c)
      (by simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac, if_neg hcd.symm])
      (by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac]
        split_ifs <;> norm_num)
    rw [Gp_split, ← hLdef, lin_neg_unit,
      hinge_congr net k0 ((-1 : ℝ) • unitVec c) (fun j => -net.A j c)
        (fun j _ => lin_neg_unit _ _), ← hS6] at e
    exact e
  have E4 : -L b - L c + S1 = 0 := by
    have e := wedge_zero net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm fad
      ((-1 : ℝ) • unitVec b + (-1 : ℝ) • unitVec c)
      (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab,
            if_neg hac, if_neg hbd.symm, if_neg hcd.symm])
      (by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab,
          if_neg hac]
        split_ifs <;> norm_num)
    rw [Gp_split, ← hLdef, lin_add_right, lin_neg_unit, lin_neg_unit,
      hinge_congr net k0 _ (fun j => net.A j a) r4, ← hS1] at e
    linarith
  have E5 : -L a - L c + S3 = 0 := by
    have e := wedge_zero net h k0 hk0 b d a c hbd hab.symm hbc had.symm hcd.symm fbd
      ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c)
      (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm,
            if_neg hbc, if_neg had.symm, if_neg hcd.symm])
      (by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm,
          if_neg hbc]
        split_ifs <;> norm_num)
    rw [Gp_split, ← hLdef, lin_add_right, lin_neg_unit, lin_neg_unit,
      hinge_congr net k0 _ (fun j => net.A j b) r5, ← hS3] at e
    linarith
  have E6 : -L a - L b + S5 = 0 := by
    have e := wedge_zero net h k0 hk0 c d a b hcd hac.symm hbc.symm had.symm hbd.symm fcd
      ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b)
      (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac.symm,
            if_neg hbc.symm, if_neg had.symm, if_neg hbd.symm])
      (by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac.symm,
          if_neg hbc.symm]
        split_ifs <;> norm_num)
    rw [Gp_split, ← hLdef, lin_add_right, lin_neg_unit, lin_neg_unit,
      hinge_congr net k0 _ (fun j => net.A j c) r6, ← hS5] at e
    linarith
  -- evaluation along the crease direction
  have hlin : lin L (q1 + ε0 • (unitVec a - unitVec d)) =
      -L b - 2 * L c + ε0 * (L a - L d) := by
    rw [lin_add_right, hlq1, lin_smul_right, lin_sub_right, lin_unitVec, lin_unitVec]
  have hrow : ∀ j, net.s j = 0 →
      relu (lin (net.A j) (q1 + ε0 • (unitVec a - unitVec d))) =
        (1 + ε0) * relu (net.A j a) + 1 * relu (-net.A j c) := by
    intro j hs
    rw [lin_add_right, hlq1, lin_smul_right, lin_sub_right, lin_unitVec, lin_unitVec,
      (hrows j hs).1, sub_zero, one_mul]
    exact relu_tri (net.A j a) (net.A j b) (net.A j c) ε0 hε0.le (hz j hs) (hrows j hs).2
  have hhin : hinge net k0 (q1 + ε0 • (unitVec a - unitVec d)) = (1 + ε0) * S1 + S6 := by
    rw [hinge_congr' net k0 _ (fun j => (1 + ε0) * relu (net.A j a) + 1 * relu (-net.A j c))
      hrow, sum_pick_lin, one_mul, ← hS1, ← hS6]
  rw [Gp_split, ← hLdef, hlin, hhin]
  linear_combination (2 * ε0) * HR - (2 * ε0) * E4 + (2 * ε0) * E1 - (2 * ε0) * E5 +
    (2 * ε0) * E2 - (2 * ε0) * E6 + (2 * ε0) * E3 - ε0 * hL + (1 + ε0) * E4 + E3

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
