import research.sN.wip_counts.twogate73.roots.Wedge

/-! # Triple-tie rays: two independent invariant rows omit a coordinate

Let `net` be exact for `max₄`, `k0` the only possible positive stationary second-hidden-layer
neuron, and `d` a coordinate such that the three pairs of the other coordinates `a, b, c` are
free.  Then the translation-invariant rows with zero `d`-entry are NOT all multiples of a
single vector (`triple_ray`).  Near the ray `-T e_d` the intercept `Gp k0` would be
`M·y + cp σ(u·y) + cm σ(-u·y)`; vanishing on the three wedges through the ray forces this form
to vanish identically, contradicting the crease of the maximum on the wedge `x_a = x_b`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma sum_four' (f : Fin 4 → ℝ) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) :
    ∑ i, f i = f a + f b + f c + f d := by
  have hu : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcov i
  rw [hu, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  ring

lemma lin_neg_unit (M : Point 4) (x : Fin 4) : lin M ((-1 : ℝ) • unitVec x) = -M x := by
  rw [lin_smul_right, lin_unitVec]
  ring

/-- **Triple-tie rays.** -/
theorem triple_ray (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fbc : FreePair net b c a d)
    (u : Point 4) (hud : u d = 0) (hus : ∑ i, u i = 0)
    (hrows : ∀ j, net.s j = 0 → net.A j d = 0 → ∃ t : ℝ, net.A j = t • u) : False := by
  classical
  have hrows' : ∀ j, ∃ t : ℝ, net.s j = 0 → net.A j d = 0 → net.A j = t • u := by
    intro j
    by_cases hj : net.s j = 0 ∧ net.A j d = 0
    · obtain ⟨t, ht⟩ := hrows j hj.1 hj.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose t ht using hrows'
  obtain ⟨T0, hT0, M, cp, cm, hMsum, hfar⟩ := far_form net k0 d u t ht 0
  have hsplit := hfar T0 le_rfl
  -- test vectors
  have hy0 : ∀ i, |(0 : Point 4) i| ≤ 3 := fun i => by
    simp only [Pi.zero_apply, abs_zero]
    norm_num
  have hyx : ∀ x i, |((-1 : ℝ) • unitVec x : Point 4) i| ≤ 3 := by
    intro x i
    simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply]
    split_ifs <;> norm_num
  -- crease point on the wedge `x_a = x_b`
  set q : Point 4 := (-1 : ℝ) • unitVec c + (-T0) • unitVec d with hqdef
  have hqa : q a = 0 := by
    simp only [hqdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac,
      if_neg had]
    ring
  have hqb : q b = 0 := by
    simp only [hqdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hbc,
      if_neg hbd]
    ring
  have hqmax : ∀ i, q i ≤ q a := by
    intro i
    rw [hqa]
    simp only [hqdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    split_ifs <;> linarith
  have hgen : ∀ j, net.s j = 0 → lin (net.A j) q ≠ 0 ∨ net.A j a = net.A j b := by
    intro j hs
    by_cases hd0 : net.A j d = 0
    · have hl : lin (net.A j) q = -net.A j c := by
        rw [hqdef, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec,
          hd0]
        ring
      by_cases hc0 : net.A j c = 0
      · exact Or.inr (fab j hs hc0 hd0)
      · left
        rw [hl]
        exact neg_ne_zero.2 hc0
    · left
      have hb : 0 < |lin (net.A j) q| := (hsplit ((-1 : ℝ) • unitVec c) (hyx c)).2 j hs hd0
      intro h0
      rw [h0, abs_zero] at hb
      exact lt_irrefl 0 hb
  obtain ⟨hT, -, -, ε0, hε0, hne⟩ := crease_point net h k0 hk0 a b hab q (hqa.trans hqb.symm)
    hqmax hgen
  -- the four vanishing conditions
  have e0 : net.Gp k0 ((0 : Point 4) + (-T0) • unitVec d) = 0 := by
    apply wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab
    · simp [unitVec_apply, had, hbd]
    · intro i
      simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply,
        if_neg had]
      split_ifs <;> linarith
  have ec : net.Gp k0 ((-1 : ℝ) • unitVec c + (-T0) • unitVec d) = 0 :=
    wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab q (hqa.trans hqb.symm) hqmax
  have eb : net.Gp k0 ((-1 : ℝ) • unitVec b + (-T0) • unitVec d) = 0 := by
    apply wedge_zero net h k0 hk0 a c b d hac hab had hbc.symm hcd fac
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab,
        if_neg had, if_neg hbc.symm, if_neg hcd]
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab,
        if_neg had]
      split_ifs <;> linarith
  have ea : net.Gp k0 ((-1 : ℝ) • unitVec a + (-T0) • unitVec d) = 0 := by
    apply wedge_zero net h k0 hk0 b c a d hbc hab.symm hbd hac.symm hcd fbc
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm,
        if_neg hbd, if_neg hac.symm, if_neg hcd]
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm,
        if_neg hbd]
      split_ifs <;> linarith
  rw [(hsplit _ hy0).1] at e0
  rw [(hsplit _ (hyx c)).1, lin_neg_unit, lin_neg_unit] at ec
  rw [(hsplit _ (hyx b)).1, lin_neg_unit, lin_neg_unit] at eb
  rw [(hsplit _ (hyx a)).1, lin_neg_unit, lin_neg_unit] at ea
  simp only [lin_zero_right, neg_zero] at e0
  have hr0 : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl
  rw [hr0] at e0
  have hMd : M d = 0 := by
    have : T0 * M d = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hT0.ne'
    · exact h1
  rw [hMd, mul_zero, sub_zero] at ec eb ea
  simp only [neg_neg] at ec eb ea
  have hMs := sum_four' M a b c d hab hac had hbc hbd hcd hcov
  have hus' := sum_four' u a b c d hab hac had hbc hbd hcd hcov
  rw [hMsum, hT, hMd] at hMs
  rw [hus, hud] at hus'
  -- the local form vanishes identically
  have hlocal : ∀ y : Point 4, (∀ i, |y i| ≤ 3) → net.Gp k0 (y + (-T0) • unitVec d) = 0 := by
    intro y hy
    rw [(hsplit y hy).1, hMd, mul_zero, sub_zero]
    have hlM := sum_four' (fun i => M i * y i) a b c d hab hac had hbc hbd hcd hcov
    have hlu := sum_four' (fun i => u i * y i) a b c d hab hac had hbc hbd hcd hcov
    have eM : lin M y = M a * y a + M b * y b + M c * y c + M d * y d := hlM
    have eu : lin u y = u a * y a + u b * y b + u c * y c + u d * y d := hlu
    by_cases hcpm : cp + cm = 0
    · have hcm : cm = -cp := by linarith
      have hsr := relu_sub_relu_neg (lin u y)
      have ha' := relu_sub_relu_neg (u a)
      have hb' := relu_sub_relu_neg (u b)
      have hc' := relu_sub_relu_neg (u c)
      have hMa : M a = -cp * u a := by rw [hcm] at ea; linear_combination -ea - cp * ha'
      have hMb : M b = -cp * u b := by rw [hcm] at eb; linear_combination -eb - cp * hb'
      have hMc : M c = -cp * u c := by rw [hcm] at ec; linear_combination -ec - cp * hc'
      rw [hcm, eM, hMa, hMb, hMc, hMd]
      linear_combination cp * hsr + cp * eu + cp * y d * hud
    · have ha' := relu_sub_relu_neg (u a)
      have hb' := relu_sub_relu_neg (u b)
      have hc' := relu_sub_relu_neg (u c)
      have hP : (cp + cm) * (relu (u a) + relu (u b) + relu (u c)) = 0 := by
        linear_combination ea + eb + ec + cp * ha' + cp * hb' + cp * hc' - cp * hus' - hMs
      have hP0 : relu (u a) + relu (u b) + relu (u c) = 0 := by
        rcases mul_eq_zero.1 hP with h1 | h1
        · exact absurd h1 hcpm
        · exact h1
      have n1 := relu_nonneg (u a)
      have n2 := relu_nonneg (u b)
      have n3 := relu_nonneg (u c)
      have n4 := relu_nonneg (-u a)
      have n5 := relu_nonneg (-u b)
      have n6 := relu_nonneg (-u c)
      have hua : u a = 0 := by linarith
      have hub : u b = 0 := by linarith
      have huc : u c = 0 := by linarith
      have hMa : M a = 0 := by
        rw [hua, neg_zero, hr0] at ea
        linarith
      have hMb : M b = 0 := by
        rw [hub, neg_zero, hr0] at eb
        linarith
      have hMc : M c = 0 := by
        rw [huc, neg_zero, hr0] at ec
        linarith
      rw [eM, eu, hMa, hMb, hMc, hMd, hua, hub, huc, hud]
      simp [hr0]
  -- contradiction with the crease
  set ε : ℝ := min ε0 1 with hεdef
  have hεpos : 0 < ε := lt_min hε0 one_pos
  have hεle : ε ≤ ε0 := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  apply hne ε hεpos hεle
  have hpt : q + ε • (unitVec a - unitVec b) =
      ((-1 : ℝ) • unitVec c + ε • (unitVec a - unitVec b)) + (-T0) • unitVec d := by
    rw [hqdef]
    abel
  rw [hpt]
  apply hlocal
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec_apply]
  rw [abs_le]
  constructor <;> split_ifs <;> linarith

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
