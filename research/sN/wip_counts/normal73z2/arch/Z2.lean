import research.sN.wip_counts.normal73z2.arch.Ends
import research.sN.wip_counts.normal73z2.arch.Strata

/-! # Seven rows, two translation-invariant rows: the comparison neuron at both ends

* `z2_twoFrame` : an exact `Network 4 7 3` with exactly two zero-sum rows is a two-frame
  network (`TwoFrame`, from `C74.max4_seven_two_invariant_frame`).
* `max4_7_3_z2_comparator` : in that case the roles `n, m, c` exist and the far field of the
  comparison neuron at `+∞` is `μ (max (x_p, x_q) - max (x_r, x_s))`, `μ ≠ 0`.
* `crease_ge` (any first width, two-frame, roles): `1 ≤ d_c |μ|`, with equality when the
  neuron `m` is not stationary at `+∞`.
* `comparator_both_ends` : if moreover `c` is stationary at `-∞` and `n` is not, the far field
  of `c` at `-∞` is the same function `μ (max (x_p, x_q) - max (x_r, x_s))`, and the linear
  form `Gp c - Gm c` vanishes.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2.R1S73

open BigOperators
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ : ℕ}

lemma lin_root (c : ℝ) (p q : Fin 4) (W : Point 4)
    (hW : ∀ i, W i = c * (if i = p then 1 else 0) - c * (if i = q then 1 else 0))
    (x : Point 4) : lin W x = c * (x p - x q) := by
  unfold lin
  simp only [hW, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **Two invariant rows give a two-frame.** -/
theorem z2_twoFrame (net : Network 4 7 3) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card = 2) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      TwoFrame net.toZ p q r s := by
  obtain ⟨j, k, p, q, r, s, ca, cb, -, hset, hpq, hrs, hpr, hps, hqr, hqs, -, -, hAj, hAk, -⟩ :=
    C74.max4_seven_two_invariant_frame net hnet hz
  refine ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, ?_⟩
  intro e he
  have he' : (∑ i, net.W₁ e i) = 0 := he
  have hm : e ∈ Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0 := by simp [he']
  rw [hset] at hm
  rcases Finset.mem_insert.1 hm with rfl | hm'
  · exact ⟨ca, Or.inl fun x => lin_root ca p q _ hAj x⟩
  · rw [Finset.mem_singleton.1 hm']
    exact ⟨cb, Or.inr fun x => lin_root cb r s _ hAk x⟩

/-- **The comparison neuron of an exact (7,3) network with two invariant rows** (far field at
`+∞`). -/
theorem max4_7_3_z2_comparator (net : Network 4 7 3) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hz : (Finset.univ.filter fun j : Fin 7 => (∑ i, net.W₁ j i) = 0).card = 2) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      TwoFrame net.toZ p q r s ∧
      ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
        0 < net.toZ.Tp n ∧ 0 < net.w₃ n ∧
        0 < net.toZ.negIn.Tp m ∧ net.w₃ m < 0 ∧
        net.toZ.Tp c = 0 ∧ 0 < net.w₃ c ∧
        (net.toZ.negIn.Tp c = 0 ∨ net.toZ.negIn.Tp n = 0) ∧
        ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x, net.toZ.Gp c x = μ * (max (x p) (x q) - max (x r) (x s)) := by
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hfr⟩ := z2_twoFrame net hnet hz
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hor⟩ :=
    max4_7_3_roles net hnet
  have hz' := net.toZ_eval_of_max hnet
  have hk0 : ∀ k, k ≠ c → net.toZ.Tp k = 0 → net.toZ.d k ≤ 0 := by
    intro k hk hT
    rcases fin3_cases n m c k hnm hnc hmc with e | e | e
    · rw [e] at hT
      linarith
    · rw [e]
      exact hdm.le
    · exact absurd e hk
  obtain ⟨μ, hμ, hform⟩ :=
    comparator_plus net.toZ hz' p q r s hpq hpr hps hqr hqs hrs hfr c hTc hk0
  exact ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hfr, n, m, c, hnm, hnc, hmc, hTn, hdn,
    hTm, hdm, hTc, hdc, hor, μ, hμ, hform⟩

/-! ## The crease normalization -/

/-- Test points on the free wedge `x_p = x_r ≥ x_q = x_s`. -/
noncomputable def ptZ (p r : Fin 4) (t : ℝ) : Point 4 :=
  fun i => if i = p then t else if i = r then -t else -1

section frame

lemma ptZ_p (p r : Fin 4) (t : ℝ) : ptZ p r t p = t := by simp [ptZ]

lemma ptZ_r (p r : Fin 4) (hpr : p ≠ r) (t : ℝ) : ptZ p r t r = -t := by simp [ptZ, hpr.symm]

lemma ptZ_q (p q r : Fin 4) (hpq : p ≠ q) (hqr : q ≠ r) (t : ℝ) : ptZ p r t q = -1 := by
  simp [ptZ, hpq.symm, hqr]

lemma ptZ_s (p r s : Fin 4) (hps : p ≠ s) (hrs : r ≠ s) (t : ℝ) : ptZ p r t s = -1 := by
  simp [ptZ, hps.symm, hrs.symm]

lemma ptZ_le (p r : Fin 4) (t : ℝ) (ht : 0 ≤ t) (i : Fin 4) : ptZ p r t i ≤ t := by
  simp only [ptZ]
  split_ifs <;> linarith

lemma ptZ_le' (p r : Fin 4) (t : ℝ) (ht : t ≤ 0) (ht1 : -1 ≤ t) (i : Fin 4) :
    ptZ p r t i ≤ -t := by
  simp only [ptZ]
  split_ifs <;> linarith

lemma Gp_ptZ {h₂ : ℕ} (nt : ZNet 4 h₁ h₂) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (hfr : TwoFrame nt p q r s)
    (k : Fin h₂) (t : ℝ) (ht : -1 < t) (ht1 : t < 1) :
    nt.Gp k (ptZ p r t) = (t + 1) * nt.Gp k (unitVec p) + (1 - t) * nt.Gp k (unitVec r) -
      nt.Gp k (unitVec p + unitVec q) - nt.Gp k (unitVec r + unitVec s) := by
  rw [Gp_decomp nt p q r s hpq hpr hps hqr hqs hrs hfr k (ptZ p r t), ptZ_p,
    ptZ_r p r hpr, ptZ_q p q r hpq hqr, ptZ_s p r s hps hrs]
  have e1 : t - -1 = t + 1 := by ring
  have e2 : -t - -1 = 1 - t := by ring
  rw [e1, e2, relu_of_nonneg (by linarith : 0 ≤ t + 1), relu_of_nonneg (by linarith : 0 ≤ 1 - t),
    relu_of_nonpos (by linarith : -(t + 1) ≤ 0), relu_of_nonpos (by linarith : -(1 - t) ≤ 0)]
  ring

lemma cmp_ptZ (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hrs : r ≠ s) (t : ℝ) (ht : -1 ≤ t) (ht1 : t ≤ 1) :
    max (ptZ p r t p) (ptZ p r t q) - max (ptZ p r t r) (ptZ p r t s) = 2 * t := by
  rw [ptZ_p, ptZ_r p r hpr, ptZ_q p q r hpq hqr, ptZ_s p r s hps hrs,
    max_eq_left ht, max_eq_left (by linarith : (-1 : ℝ) ≤ -t)]
  ring

lemma pick_second_diff_nonneg (T a1 a2 a0 : ℝ) (h : a1 + a2 = 2 * a0) :
    0 ≤ pick T a1 (relu a1) + pick T a2 (relu a2) - 2 * pick T a0 (relu a0) := by
  rcases lt_trichotomy T 0 with hT | hT | hT
  · rw [pick_neg hT, pick_neg hT, pick_neg hT]
    norm_num
  · rw [pick_zero hT, pick_zero hT, pick_zero hT]
    have := relu_midpoint a1 a2 a0 h
    linarith
  · rw [pick_pos hT, pick_pos hT, pick_pos hT]
    linarith

lemma pick_second_diff_zero (T a1 a2 a0 : ℝ) (h : a1 + a2 = 2 * a0) (hT0 : T ≠ 0) :
    pick T a1 (relu a1) + pick T a2 (relu a2) - 2 * pick T a0 (relu a0) = 0 := by
  rcases lt_or_gt_of_ne hT0 with hT | hT
  · rw [pick_neg hT, pick_neg hT, pick_neg hT]
    norm_num
  · rw [pick_pos hT, pick_pos hT, pick_pos hT]
    linarith

lemma relu_add_relu_neg' (μ : ℝ) : relu μ + relu (-μ) = |μ| := by
  rcases le_total 0 μ with hμ0 | hμ0
  · rw [relu_of_nonneg hμ0, relu_of_nonpos (by linarith), abs_of_nonneg hμ0]
    ring
  · rw [relu_of_nonpos hμ0, relu_of_nonneg (by linarith), abs_of_nonpos hμ0]
    ring

/-- **Crease normalization at `+∞`.** -/
theorem crease_ge (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) (hfr : TwoFrame net p q r s) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c)
    (hmc : m ≠ c) (hTn : 0 < net.Tp n) (hTc : net.Tp c = 0) (hdm : net.d m < 0) {μ : ℝ}
    (hμ : ∀ x, net.Gp c x = μ * (max (x p) (x q) - max (x r) (x s))) :
    1 ≤ net.d c * |μ| ∧ (net.Tp m ≠ 0 → net.d c * |μ| = 1) := by
  have E := fun t => max_eq_plus net h hnm hnc hmc hTn hTc (ptZ p r t)
  have M1 : Maximum 4 (ptZ p r (1 / 2)) = 1 / 2 :=
    Maximum_eq_of _ _ p (ptZ_p p r _) (ptZ_le p r _ (by norm_num))
  have M2 : Maximum 4 (ptZ p r (-(1 / 2))) = 1 / 2 := by
    have := Maximum_eq_of (ptZ p r (-(1 / 2))) (-(-(1 / 2))) r (ptZ_r p r hpr _)
      (ptZ_le' p r _ (by norm_num) (by norm_num))
    rw [this]
    norm_num
  have M0 : Maximum 4 (ptZ p r 0) = 0 :=
    Maximum_eq_of _ _ p (ptZ_p p r _) (ptZ_le p r _ le_rfl)
  have C1 : net.Gp c (ptZ p r (1 / 2)) = μ := by
    rw [hμ, cmp_ptZ p q r s hpq hpr hps hqr hrs (1 / 2) (by norm_num) (by norm_num)]
    ring
  have C2 : net.Gp c (ptZ p r (-(1 / 2))) = -μ := by
    rw [hμ, cmp_ptZ p q r s hpq hpr hps hqr hrs (-(1 / 2)) (by norm_num) (by norm_num)]
    ring
  have C0 : net.Gp c (ptZ p r 0) = 0 := by
    rw [hμ, cmp_ptZ p q r s hpq hpr hps hqr hrs 0 (by norm_num) (by norm_num)]
    ring
  have G := fun k t ht ht1 => Gp_ptZ net p q r s hpq hpr hps hqr hqs hrs hfr k t ht ht1
  have Gn : net.Gp n (ptZ p r (1 / 2)) + net.Gp n (ptZ p r (-(1 / 2))) =
      2 * net.Gp n (ptZ p r 0) := by
    rw [G n (1 / 2) (by norm_num) (by norm_num), G n (-(1 / 2)) (by norm_num) (by norm_num),
      G n 0 (by norm_num) (by norm_num)]
    ring
  have Gm' : net.Gp m (ptZ p r (1 / 2)) + net.Gp m (ptZ p r (-(1 / 2))) =
      2 * net.Gp m (ptZ p r 0) := by
    rw [G m (1 / 2) (by norm_num) (by norm_num), G m (-(1 / 2)) (by norm_num) (by norm_num),
      G m 0 (by norm_num) (by norm_num)]
    ring
  have D := pick_second_diff_nonneg (net.Tp m) _ _ _ Gm'
  have D0 := pick_second_diff_zero (net.Tp m) _ _ _ Gm'
  have e1 := E (1 / 2)
  have e2 := E (-(1 / 2))
  have e0 := E 0
  rw [M1, C1] at e1
  rw [M2, C2] at e2
  rw [M0, C0, relu_of_nonpos (le_refl (0 : ℝ))] at e0
  have key : 1 = net.d m * (pick (net.Tp m) (net.Gp m (ptZ p r (1 / 2)))
        (relu (net.Gp m (ptZ p r (1 / 2)))) +
      pick (net.Tp m) (net.Gp m (ptZ p r (-(1 / 2)))) (relu (net.Gp m (ptZ p r (-(1 / 2))))) -
      2 * pick (net.Tp m) (net.Gp m (ptZ p r 0)) (relu (net.Gp m (ptZ p r 0)))) +
      net.d c * |μ| := by
    rw [← relu_add_relu_neg' μ]
    linear_combination e1 + e2 - 2 * e0 + net.d n * Gn
  constructor
  · have := mul_nonpos_of_nonpos_of_nonneg hdm.le D
    linarith
  · intro hT0
    rw [D0 hT0, mul_zero, zero_add] at key
    linarith

/-- **The comparison neuron at both ends.** If `c` is stationary at `-∞` and `n` is not, the far
field of `c` at `-∞` is the same multiple of `max (x_p, x_q) - max (x_r, x_s)` as at `+∞`, and
`Gp c - Gm c` vanishes identically. -/
theorem comparator_both_ends (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) (hfr : TwoFrame net p q r s) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c)
    (hmc : m ≠ c) (hdm : net.d m < 0) (hTc' : net.negIn.Tp c = 0) (hTn' : net.negIn.Tp n ≠ 0)
    {μ : ℝ} (hμ : ∀ x, net.Gp c x = μ * (max (x p) (x q) - max (x r) (x s))) :
    (∀ x, Gm net c x = μ * (max (x p) (x q) - max (x r) (x s))) ∧
      ∀ x, lin (ellD net c) x = 0 := by
  have hk0 : ∀ k, k ≠ c → net.negIn.Tp k = 0 → net.d k ≤ 0 := by
    intro k hk hT
    rcases fin3_cases n m c k hnm hnc hmc with e | e | e
    · rw [e] at hT
      exact absurd hT hTn'
    · rw [e]
      exact hdm.le
    · exact absurd e hk
  obtain ⟨μ', -, hform⟩ :=
    comparator_minus net h p q r s hpq hpr hps hqr hqs hrs hfr c hTc' hk0
  have hGm : ∀ x, Gm net c x = μ' * (max (x p) (x q) - max (x r) (x s)) := hform
  have hdiff : ∀ x, lin (ellD net c) x = (μ - μ') * (max (x p) (x q) - max (x r) (x s)) := by
    intro x
    rw [← Gp_sub_Gm net c x, hμ x, hGm x]
    ring
  have a1 := hdiff (unitVec p)
  have a2 := hdiff (-unitVec p)
  rw [lin_unitVec] at a1
  rw [lin_neg_right, lin_unitVec] at a2
  have u1 : (unitVec p : Point 4) p = 1 := by simp [unitVec_apply]
  have u2 : (unitVec p : Point 4) q = 0 := by simp [unitVec_apply, hpq.symm]
  have u3 : (unitVec p : Point 4) r = 0 := by simp [unitVec_apply, hpr.symm]
  have u4 : (unitVec p : Point 4) s = 0 := by simp [unitVec_apply, hps.symm]
  have w1 : (-unitVec p : Point 4) p = -1 := by simp [unitVec_apply]
  have w2 : (-unitVec p : Point 4) q = 0 := by simp [unitVec_apply, hpq.symm]
  have w3 : (-unitVec p : Point 4) r = 0 := by simp [unitVec_apply, hpr.symm]
  have w4 : (-unitVec p : Point 4) s = 0 := by simp [unitVec_apply, hps.symm]
  rw [u1, u2, u3, u4, max_eq_left zero_le_one, max_self] at a1
  rw [w1, w2, w3, w4, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), max_self] at a2
  have he : μ = μ' := by linarith
  subst he
  refine ⟨hGm, fun x => ?_⟩
  rw [hdiff x]
  ring

end frame

end MaxCaterpillar.Fiber.WipNormal73z2.R1S73
