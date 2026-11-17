import research.sN.wip_counts.normal73z2.Core

/-! # Code containment and the crease normalization at `-∞`

* `code_partner` : without positively proportional rows, a nonzero-sum row with nonzero
  comparison weight and vanishing class weight has exactly one partner in its class, a
  negative multiple `-c₁ A_a`, and the weights cancel: `W_a + c₁ W_{a'} = 0`.
* `crease_le` : if the comparison neuron is stationary at `-∞` with far field
  `μ (max (x_p,x_q) - max (x_r,x_s))`, then `d_c |μ| ≤ 1` (the `-∞` analogue of the archived
  `crease_ge`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Classical MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-- No first-layer row is a nonnegative multiple of another one. -/
def NoProp (nt : ZNet 4 7 3) : Prop :=
  ∀ j j' : Fin 7, j ≠ j' → ∀ t : ℝ, 0 ≤ t → ¬ ∀ i, nt.A j' i = t * nt.A j i

lemma fhat_eq_imp (nt : ZNet 4 7 3) (j j' : Fin 7) (hs : nt.s j ≠ 0) (hs' : nt.s j' ≠ 0)
    (he : fhat nt j' = fhat nt j) : ∀ i, nt.A j' i = (nt.s j' / nt.s j) * nt.A j i := by
  intro i
  have e := congrFun he i
  unfold fhat at e
  rw [neg_div, neg_div] at e
  have e2 : nt.A j' i / nt.s j' = nt.A j i / nt.s j := neg_inj.1 e
  calc nt.A j' i = nt.s j' * (nt.A j' i / nt.s j') := by field_simp; ring
    _ = nt.s j' * (nt.A j i / nt.s j) := by rw [e2]
    _ = nt.s j' / nt.s j * nt.A j i := by ring

lemma neg_ratio (nt : ZNet 4 7 3) (hnp : NoProp nt) (j j' : Fin 7) (hjj : j ≠ j')
    (hs : nt.s j ≠ 0) (hs' : nt.s j' ≠ 0) (he : fhat nt j' = fhat nt j) :
    nt.s j' / nt.s j < 0 := by
  by_contra hle
  push_neg at hle
  exact hnp j j' hjj _ hle (fhat_eq_imp nt j j' hs hs' he)

/-- **Code containment.** -/
theorem code_partner (nt : ZNet 4 7 3) (hnp : NoProp nt) (c : Fin 3) (a : Fin 7)
    (hsa : nt.s a ≠ 0) (hK : nt.W c a ≠ 0) (hcw : cw nt c (fhat nt a) = 0) :
    ∃ a' : Fin 7, a' ≠ a ∧ nt.s a' ≠ 0 ∧ fhat nt a' = fhat nt a ∧ ∃ c1 : ℝ, 0 < c1 ∧
      (∀ i, nt.A a' i = -c1 * nt.A a i) ∧ nt.W c a + c1 * nt.W c a' = 0 ∧
      ∀ j, nt.s j ≠ 0 → fhat nt j = fhat nt a → j = a ∨ j = a' := by
  obtain ⟨a', ha'a, hsa', he⟩ : ∃ a' : Fin 7, a' ≠ a ∧ nt.s a' ≠ 0 ∧ fhat nt a' = fhat nt a := by
    by_contra hno
    push_neg at hno
    have hset : Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = fhat nt a) = {a} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hs, he⟩
        by_contra hja
        exact hno j hja hs he
      · rintro rfl
        exact ⟨Finset.mem_univ _, hsa, rfl⟩
    unfold cw at hcw
    rw [hset, Finset.sum_singleton] at hcw
    rcases mul_eq_zero.1 hcw with h0 | h0
    · exact hK h0
    · exact hsa (abs_eq_zero.1 h0)
  have hneg := neg_ratio nt hnp a a' ha'a.symm hsa hsa' he
  set c1 := -(nt.s a' / nt.s a) with hc1
  have hc1pos : 0 < c1 := by rw [hc1]; linarith
  have hA : ∀ i, nt.A a' i = -c1 * nt.A a i := by
    intro i
    rw [fhat_eq_imp nt a a' hsa hsa' he i, hc1]
    ring
  have hsrel : nt.s a' = -c1 * nt.s a := by
    rw [hc1]
    field_simp
  have hclass : ∀ j, nt.s j ≠ 0 → fhat nt j = fhat nt a → j = a ∨ j = a' := by
    intro j hs hj
    by_contra hno
    push_neg at hno
    have r1 := neg_ratio nt hnp a j hno.1.symm hsa hs hj
    have hj' : fhat nt j = fhat nt a' := by rw [hj, he]
    have r2 := neg_ratio nt hnp a' j hno.2.symm hsa' hs hj'
    have e : nt.s j / nt.s a' = (nt.s j / nt.s a) / (nt.s a' / nt.s a) := by
      field_simp
    rw [e] at r2
    have := div_pos_of_neg_of_neg r1 hneg
    linarith
  refine ⟨a', ha'a, hsa', he, c1, hc1pos, hA, ?_, hclass⟩
  have hset : Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = fhat nt a) = {a, a'} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hs, hj⟩
      exact hclass j hs hj
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_univ _, hsa, rfl⟩
      · exact ⟨Finset.mem_univ _, hsa', he⟩
  unfold cw at hcw
  rw [hset, Finset.sum_pair ha'a.symm, hsrel, abs_mul, abs_neg, abs_of_pos hc1pos] at hcw
  have habs : 0 < |nt.s a| := abs_pos.2 hsa
  have : |nt.s a| * (nt.W c a + c1 * nt.W c a') = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 habs.ne'
  · exact h0

/-! ## The crease normalization at `-∞` -/

lemma ptZ_mid (p r : Fin 4) :
    ptZ p r (1 / 2) + ptZ p r (-(1 / 2)) = (2 : ℝ) • ptZ p r 0 := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ptZ]
  split_ifs <;> norm_num

lemma Gm_ptZ_mid {h₁ : ℕ} (nt : ZNet 4 h₁ 3) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hrs : r ≠ s) (hfr : TwoFrame nt p q r s) (k : Fin 3) :
    Gm nt k (ptZ p r (1 / 2)) + Gm nt k (ptZ p r (-(1 / 2))) = 2 * Gm nt k (ptZ p r 0) := by
  rw [Gm_eq, Gm_eq, Gm_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlin : lin (nt.A j) (ptZ p r (1 / 2)) + lin (nt.A j) (ptZ p r (-(1 / 2))) =
      2 * lin (nt.A j) (ptZ p r 0) := by
    rw [← lin_add_right, ptZ_mid, lin_smul_right]
  by_cases hs : nt.s j = 0
  · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
    rw [pick_zero hs', pick_zero hs', pick_zero hs']
    obtain ⟨c, hc | hc⟩ := hfr j hs
    · rw [hc, hc, hc, ptZ_p, ptZ_q p q r hpq hqr, ptZ_p, ptZ_q p q r hpq hqr, ptZ_p,
        ptZ_q p q r hpq hqr]
      have := C73.relu_second_diff_zero (α := c * (0 - -1)) (β := c * (1 / 2))
        (by
          rcases eq_or_ne c 0 with h0 | h0
          · right; rw [h0]; constructor <;> ring
          · left
            rw [abs_mul, abs_mul]
            have : |(1 / 2 : ℝ)| < |(0 - -1 : ℝ)| := by
              rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_of_pos (by norm_num : (0:ℝ) < 0 - -1)]
              norm_num
            exact mul_lt_mul_of_pos_left this (abs_pos.2 h0))
      have e1 : c * (1 / 2 - -1) = c * (0 - -1) + c * (1 / 2) := by ring
      have e2 : c * (-(1 / 2) - -1) = c * (0 - -1) - c * (1 / 2) := by ring
      rw [e1, e2]
      linear_combination nt.W k j * this
    · rw [hc, hc, hc, ptZ_r p r hpr, ptZ_s p r s hps hrs, ptZ_r p r hpr, ptZ_s p r s hps hrs,
        ptZ_r p r hpr, ptZ_s p r s hps hrs]
      have := C73.relu_second_diff_zero (α := c * (-0 - -1)) (β := c * (1 / 2))
        (by
          rcases eq_or_ne c 0 with h0 | h0
          · right; rw [h0]; constructor <;> ring
          · left
            rw [abs_mul, abs_mul]
            have : |(1 / 2 : ℝ)| < |(-0 - -1 : ℝ)| := by
              rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_of_pos (by norm_num : (0:ℝ) < -0 - -1)]
              norm_num
            exact mul_lt_mul_of_pos_left this (abs_pos.2 h0))
      have e1 : c * (-(-(1 / 2)) - -1) = c * (-0 - -1) + c * (1 / 2) := by ring
      have e2 : c * (-(1 / 2) - -1) = c * (-0 - -1) - c * (1 / 2) := by ring
      rw [e1, e2] at *
      linear_combination nt.W k j * this
  · have hT : -nt.s j ≠ 0 := neg_ne_zero.2 hs
    have := pick_second_diff_zero (-nt.s j) _ _ _ hlin hT
    linear_combination nt.W k j * this

/-- **Crease normalization at `-∞`.** -/
theorem crease_le {h₁ : ℕ} (net : ZNet 4 h₁ 3) (h : ∀ x, net.eval x = Maximum 4 x)
    (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) (hfr : TwoFrame net p q r s) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c)
    (hmc : m ≠ c) (hTm : 0 < net.negIn.Tp m) (hdn : 0 < net.d n) (hTc' : net.negIn.Tp c = 0)
    {μ : ℝ} (hGm : ∀ x, Gm net c x = μ * (max (x p) (x q) - max (x r) (x s))) :
    net.d c * |μ| ≤ 1 := by
  have E := fun t => max_eq_minus net h hnm hnc hmc hTm (ptZ p r t)
  have M1 : Maximum 4 (ptZ p r (1 / 2)) = 1 / 2 :=
    Maximum_eq_of _ _ p (ptZ_p p r _) (ptZ_le p r _ (by norm_num))
  have M2 : Maximum 4 (ptZ p r (-(1 / 2))) = 1 / 2 := by
    have := Maximum_eq_of (ptZ p r (-(1 / 2))) (-(-(1 / 2))) r (ptZ_r p r hpr _)
      (ptZ_le' p r _ (by norm_num) (by norm_num))
    rw [this]
    norm_num
  have M0 : Maximum 4 (ptZ p r 0) = 0 :=
    Maximum_eq_of _ _ p (ptZ_p p r _) (ptZ_le p r _ le_rfl)
  have C1 : Gm net c (ptZ p r (1 / 2)) = μ := by
    rw [hGm, cmp_ptZ p q r s hpq hpr hps hqr hrs (1 / 2) (by norm_num) (by norm_num)]
    ring
  have C2 : Gm net c (ptZ p r (-(1 / 2))) = -μ := by
    rw [hGm, cmp_ptZ p q r s hpq hpr hps hqr hrs (-(1 / 2)) (by norm_num) (by norm_num)]
    ring
  have C0 : Gm net c (ptZ p r 0) = 0 := by
    rw [hGm, cmp_ptZ p q r s hpq hpr hps hqr hrs 0 (by norm_num) (by norm_num)]
    ring
  have Gn := Gm_ptZ_mid net p q r s hpq hpr hps hqr hrs hfr n
  have Gm' := Gm_ptZ_mid net p q r s hpq hpr hps hqr hrs hfr m
  have D := pick_second_diff_nonneg (net.negIn.Tp n) _ _ _ Gn
  have e1 := E (1 / 2)
  have e2 := E (-(1 / 2))
  have e0 := E 0
  rw [M1, C1, pick_zero hTc'] at e1
  rw [M2, C2, pick_zero hTc'] at e2
  rw [M0, C0, pick_zero hTc', relu_of_nonpos (le_refl (0 : ℝ))] at e0
  have key : 1 = net.d n * (pick (net.negIn.Tp n) (Gm net n (ptZ p r (1 / 2)))
        (relu (Gm net n (ptZ p r (1 / 2)))) +
      pick (net.negIn.Tp n) (Gm net n (ptZ p r (-(1 / 2)))) (relu (Gm net n (ptZ p r (-(1 / 2))))) -
      2 * pick (net.negIn.Tp n) (Gm net n (ptZ p r 0)) (relu (Gm net n (ptZ p r 0)))) +
      net.d c * |μ| := by
    rw [← relu_add_relu_neg' μ]
    linear_combination e1 + e2 - 2 * e0 + net.d m * Gm'
  have := mul_nonneg hdn.le D
  linarith

end MaxCaterpillar.Fiber.WipNormal73z2
