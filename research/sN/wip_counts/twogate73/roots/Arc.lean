import research.sN.wip_counts.twogate73.roots.Triangle

/-! # Hinges crossing a free wedge cancel

Let `{a,b}` be a free pair and `q` a point of the relative interior of the wedge
`x_a = x_b > x_c, x_d`.  The intercept `F = Gp k0` vanishes on the wedge (`wedge_zero`), so its
second difference at `q` along any direction `v` tangent to the wedge (`v_a = v_b`) is zero.
Only the translation-invariant rows vanishing at `q` contribute to that second difference, each
with `δ |A_j v|`.  Hence (`arc_sum`)

  `Σ_{j : s_j = 0, A_j q = 0} W k0 j * |A_j v| = 0`.

Also: `Gp_zero` (`Gp k 0 = 0`) and `omit_affine`: if `F` is affine along `e_a`, `F(-e_a) = 0`
and `{a,y}` is free, then the crease on the wedge `x_a = x_y` is impossible.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {N h₁ h₂ : ℕ}

lemma relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [relu_of_nonneg ht, relu_of_nonpos (by linarith), abs_of_nonneg ht]
    ring
  · rw [relu_of_nonpos ht, relu_of_nonneg (by linarith), abs_of_nonpos ht]
    ring

lemma Gp_zero (nt : ZNet N h₁ h₂) (k : Fin h₂) : nt.Gp k 0 = 0 := by
  unfold ZNet.Gp
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [lin_zero_right, relu_of_nonpos le_rfl]
  unfold pick
  split_ifs <;> simp

/-- **Arc cancellation.** -/
theorem arc_sum (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (hfree : FreePair net a b c d)
    (q : Point 4) (hq : q a = q b) (hqc : q c < q a) (hqd : q d < q a)
    (v : Point 4) (hv : v a = v b) :
    ∑ j, net.W k0 j * (if net.s j = 0 ∧ lin (net.A j) q = 0 then |lin (net.A j) v| else 0)
      = 0 := by
  classical
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ j, lin (net.A j) q ≠ 0 →
      |δ * lin (net.A j) v| < |lin (net.A j) q|) ∧
      |δ * (v c - v a)| < q a - q c ∧ |δ * (v d - v a)| < q a - q d := by
    refine (Filter.eventually_all.2 fun j => ?_).and
      ((eventually_small (v c - v a) (by linarith)).and
        (eventually_small (v d - v a) (by linarith)))
    by_cases hq0 : lin (net.A j) q = 0
    · exact Filter.eventually_of_forall fun δ hne => absurd hq0 hne
    · exact (eventually_small (lin (net.A j) v) (abs_pos.2 hq0)).mono fun δ hδ _ => hδ
  obtain ⟨δ, ⟨hrow, hc, hd⟩, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδpos
  -- the three points lie on the wedge
  have hwedge : ∀ σ : ℝ, (σ = δ ∨ σ = -δ ∨ σ = 0) →
      net.Gp k0 (q + σ • v) = 0 := by
    intro σ hσ
    have hσ' : |σ * (v c - v a)| < q a - q c ∧ |σ * (v d - v a)| < q a - q d := by
      rcases hσ with rfl | rfl | rfl
      · exact ⟨hc, hd⟩
      · rw [neg_mul, abs_neg, neg_mul, abs_neg]
        exact ⟨hc, hd⟩
      · simp only [zero_mul, abs_zero]
        exact ⟨by linarith, by linarith⟩
    apply wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd hfree
    · show q a + σ * v a = q b + σ * v b
      rw [hq, hv]
    · intro i
      show q i + σ * v i ≤ q a + σ * v a
      rcases hcov i with rfl | rfl | rfl | rfl
      · exact le_rfl
      · rw [← hq, ← hv]
      · have := (abs_lt.1 hσ'.1).2
        nlinarith
      · have := (abs_lt.1 hσ'.2).2
        nlinarith
  have e1 := hwedge δ (Or.inl rfl)
  have e2 := hwedge (-δ) (Or.inr (Or.inl rfl))
  have e3 := hwedge 0 (Or.inr (Or.inr rfl))
  rw [zero_smul, add_zero] at e3
  -- the second difference
  have hsd : net.Gp k0 (q + δ • v) + net.Gp k0 (q + (-δ) • v) - 2 * net.Gp k0 q =
      δ * ∑ j, net.W k0 j *
        (if net.s j = 0 ∧ lin (net.A j) q = 0 then |lin (net.A j) v| else 0) := by
    unfold ZNet.Gp
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lin_add_right, lin_add_right, lin_smul_right, lin_smul_right]
    by_cases hs : net.s j = 0
    · have hp : ∀ u w : ℝ, pick (net.s j) u w = w := fun u w => by
        unfold pick
        rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
      rw [hp, hp, hp]
      by_cases hq0 : lin (net.A j) q = 0
      · have h1 : relu (δ * lin (net.A j) v) = δ * relu (lin (net.A j) v) :=
          relu_mul_pos hδ _
        have h2 : relu (-(δ * lin (net.A j) v)) = δ * relu (-lin (net.A j) v) := by
          rw [← relu_mul_pos hδ, mul_neg]
        rw [if_pos ⟨hs, hq0⟩, hq0, zero_add, zero_add, relu_of_nonpos (le_refl (0 : ℝ)),
          neg_mul, h1, h2, ← relu_add_relu_neg]
        ring
      · rw [if_neg (fun hh => hq0 hh.2)]
        have hz := relu_second_diff_zero (α := lin (net.A j) q) (β := δ * lin (net.A j) v)
          (Or.inl (hrow j hq0))
        rw [neg_mul, ← sub_eq_add_neg]
        linear_combination net.W k0 j * hz
    · rw [if_neg (fun hh => hs hh.1)]
      unfold pick
      split_ifs with g1 g2
      · ring
      · ring
      · exact absurd (le_antisymm (not_lt.1 g1) (not_lt.1 g2)) hs
  rw [e1, e2, e3] at hsd
  have : δ * ∑ j, net.W k0 j *
      (if net.s j = 0 ∧ lin (net.A j) q = 0 then |lin (net.A j) v| else 0) = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hδ.ne'
  · exact h0

/-- **Affine along `e_a` contradicts a free wedge through `a`.** -/
theorem omit_affine (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a y c d : Fin 4) (hay : a ≠ y) (hac : a ≠ c) (had : a ≠ d)
    (hyc : y ≠ c) (hyd : y ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = y ∨ i = c ∨ i = d)
    (hfree : FreePair net a y c d)
    (hva : net.Gp k0 ((-1 : ℝ) • unitVec a) = 0)
    (μ : ℝ) (haff : ∀ x : Point 4, ∀ t : ℝ, net.Gp k0 (x + t • unitVec a) =
      net.Gp k0 x + t * μ) : False := by
  classical
  have hμ : μ = 0 := by
    have e := haff ((-1 : ℝ) • unitVec a) 1
    rw [hva, one_smul, neg_one_smul, neg_add_self, Gp_zero] at e
    linarith
  -- a generic point of the wedge `x_a = x_y`
  let B : Finset ℝ := Finset.univ.image (fun j : Fin h₁ => -net.A j c / net.A j d)
  obtain ⟨lam, hlam, hlamB⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset B
  have hlam' : (0 : ℝ) < lam := hlam
  set q : Point 4 := (-1 : ℝ) • unitVec c + (-lam) • unitVec d with hqdef
  have hqi : ∀ i, q i = -(if i = c then 1 else 0) - lam * (if i = d then 1 else 0) := by
    intro i
    simp only [hqdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    ring
  have hqa : q a = 0 := by rw [hqi, if_neg hac, if_neg had]; ring
  have hqy : q y = 0 := by rw [hqi, if_neg hyc, if_neg hyd]; ring
  have hqmax : ∀ i, q i ≤ q a := by
    intro i
    rw [hqa, hqi]
    split_ifs <;> linarith
  have hgen : ∀ j, net.s j = 0 → lin (net.A j) q ≠ 0 ∨ net.A j a = net.A j y := by
    intro j hs
    have hl : lin (net.A j) q = -(net.A j c + lam * net.A j d) := by
      rw [hqdef, lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
      ring
    by_cases h0 : lin (net.A j) q = 0
    · right
      rw [hl] at h0
      by_cases hd0 : net.A j d = 0
      · have hc0 : net.A j c = 0 := by
          rw [hd0, mul_zero, add_zero] at h0
          linarith
        exact hfree j hs hc0 hd0
      · exfalso
        apply hlamB
        rw [Finset.mem_image]
        refine ⟨j, Finset.mem_univ j, ?_⟩
        field_simp
        linarith
    · exact Or.inl h0
  obtain ⟨-, -, -, ε0, hε0, hne⟩ := crease_point net h k0 hk0 a y hay q
    (hqa.trans hqy.symm) hqmax hgen
  set ε : ℝ := min ε0 (min 1 lam) / 2 with hεdef
  have hεpos : 0 < ε := by
    have : 0 < min ε0 (min 1 lam) := lt_min hε0 (lt_min one_pos hlam')
    linarith
  have hεle : ε ≤ ε0 := by
    have := min_le_left ε0 (min 1 lam)
    have h2 : 0 < min ε0 (min 1 lam) := lt_min hε0 (lt_min one_pos hlam')
    linarith
  have hε1 : ε < 1 := by
    have := min_le_right ε0 (min 1 lam)
    have h3 := min_le_left 1 lam
    have h2 : 0 < min ε0 (min 1 lam) := lt_min hε0 (lt_min one_pos hlam')
    linarith
  have hεl : ε < lam := by
    have := min_le_right ε0 (min 1 lam)
    have h3 := min_le_right 1 lam
    have h2 : 0 < min ε0 (min 1 lam) := lt_min hε0 (lt_min one_pos hlam')
    linarith
  apply hne ε hεpos hεle
  -- move along `e_a` twice
  set p : Point 4 := q + (-ε) • unitVec y + (-ε) • unitVec a with hpdef
  have hpt : q + ε • (unitVec a - unitVec y) = p + (2 * ε) • unitVec a := by
    rw [hpdef]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hpt, haff, hμ, mul_zero, add_zero]
  have hpi : ∀ i, p i = q i - ε * (if i = y then 1 else 0) - ε * (if i = a then 1 else 0) := by
    intro i
    simp only [hpdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    ring
  have hpa : p a = -ε := by
    rw [hpi, if_neg hay, if_pos (rfl : a = a), hqa]
    ring
  apply wedge_zero net h k0 hk0 a y c d hay hac had hyc hyd hfree
  · rw [hpa, hpi, if_pos (rfl : y = y), if_neg hay.symm, hqy]
    ring
  · intro i
    rw [hpa, hpi, hqi]
    rcases hcov i with hi | hi | hi | hi <;> rw [hi]
    · rw [if_neg hac, if_neg had, if_neg hay, if_pos (rfl : a = a)]
      linarith
    · rw [if_neg hyc, if_neg hyd, if_pos (rfl : y = y), if_neg hay.symm]
      linarith
    · rw [if_pos (rfl : c = c), if_neg hcd, if_neg hyc.symm, if_neg hac.symm]
      linarith
    · rw [if_neg hcd.symm, if_pos (rfl : d = d), if_neg hyd.symm, if_neg had.symm]
      linarith

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
