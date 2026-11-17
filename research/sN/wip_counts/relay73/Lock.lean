import research.sN.wip_counts.relay73.Comparator

/-! # relay73 / Lock: the diagonal crossing below a facet (sub-step `a3b` of F3)

Let `y` lie on the open facet of a class `u` (`OnFacet nt u y`). Below the facet, along
`y + t·1` with `t ≤ 0`, as long as every other class stays negative (`fhat_j·y < t`), every
preactivation is affine: `preact k (y + t·1) = Gp_k(y) + t (τ_k - Ω_k(u))` (`preact_below`).

For the neuron `c` (`τ_c = 0`, `d_c > 0`) with `Ω_c(u) ≠ 0`, the preactivation of `c` crosses
zero at `t₀ = Gp_c(y) / Ω_c(u)`. If `t₀ < 0` and the zone condition holds at `t₀`, the output
`max(y + t·1) = max y + t` is affine in `t`, so the kink of `d_c σ(preact_c)` at `t₀` (size
`d_c |Ω_c(u)| > 0`) must be cancelled. The neuron `n` (`d_n ≥ 0`) only adds a convex kink, so
the neuron `m` must cross zero at `t₀` with nonzero slope (`facet_lock`):
`τ_m - Ω_m(u) ≠ 0` and `Gp_m(y) + t₀ (τ_m - Ω_m(u)) = 0`.

`lock73`: with the comparator `d_c Gp_c = A - B` of `comparator73` (`A = max(x_p,x_q)`,
`B = max(x_r,x_s)`), for an exact `(7,3)` network with `OneGateEnd`: if `Ω_c(u) ≠ 0`, then at
every facet point `y` with `t₀ = (A - B)(y) / (d_c Ω_c(u)) < 0` and the zone condition at `t₀`,
`m` is locked to the comparator: `Gp_m(y) = -t₀ (τ_m - Ω_m(u))`, with `τ_m ≠ Ω_m(u)`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-- Row form of `preact_below`. -/
lemma row_below (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) {t : ℝ} (ht : t ≤ 0)
    (hz : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u → lin (fhat nt j) y < t) (W : ℝ) (j : Fin h₁) :
    W * relu (lin (nt.A j) y + t * nt.s j) =
      W * pick (nt.s j) (lin (nt.A j) y) (relu (lin (nt.A j) y)) +
        t * (W * pick (nt.s j) (nt.s j) 0) -
        t * (W * (if nt.s j ≠ 0 ∧ fhat nt j = u then |nt.s j| else 0)) := by
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, pick_neg hs]
    by_cases he : fhat nt j = u
    · have ha := lin_A_eq_zero_of_class nt hf.1 hs.ne he
      rw [if_pos ⟨hs.ne, he⟩, ha, zero_add, abs_of_neg hs,
        relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ht hs.le)]
      ring
    · have hl := hz j hs.ne he
      rw [lin_fhat, div_lt_iff_of_neg hs] at hl
      rw [if_neg (fun h => he h.2), relu_of_nonpos (by linarith)]
      ring
  · have hc : ¬ (nt.s j ≠ 0 ∧ fhat nt j = u) := fun h => h.1 hs
    rw [pick_zero hs, pick_zero hs, if_neg hc, hs]
    ring
  · rw [pick_pos hs, pick_pos hs]
    by_cases he : fhat nt j = u
    · have ha := lin_A_eq_zero_of_class nt hf.1 hs.ne' he
      rw [if_pos ⟨hs.ne', he⟩, ha, zero_add, abs_of_pos hs,
        relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ht hs.le)]
      ring
    · have hl := hz j hs.ne' he
      rw [lin_fhat, div_lt_iff hs] at hl
      rw [if_neg (fun h => he h.2), relu_of_nonneg (by linarith)]
      ring

/-- **Affine preactivations below a facet.** For `t ≤ 0` with every other class negative at
`y + t·1` (`fhat_j·y < t`): `preact k (y + t·1) = Gp_k(y) + t (τ_k - Ω_k(u))`. -/
theorem preact_below (nt : ZNet 4 h₁ 3) {u y : Point 4} (hf : OnFacet nt u y) {t : ℝ}
    (ht : t ≤ 0) (hz : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u → lin (fhat nt j) y < t) (k : Fin 3) :
    preact nt k (y + diag t) = nt.Gp k y + t * (nt.Tp k - Omega nt k u) := by
  unfold preact ZNet.Gp ZNet.Tp Omega
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nt.lin_add_diag, row_below nt hf ht hz (nt.W k j) j]
  ring

lemma relu_add_le' (a b : ℝ) : relu (a + b) ≤ relu a + relu b :=
  max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Convexity of `σ`: the second difference is nonnegative. -/
lemma relu_second_nonneg (P δ : ℝ) : 0 ≤ relu (P + δ) + relu (P - δ) - 2 * relu P := by
  have h := relu_add_le' (P + δ) (P - δ)
  rw [show P + δ + (P - δ) = 2 * P by ring, relu_mul_pos two_pos] at h
  linarith

/-- The second difference vanishes away from the kink. -/
lemma relu_second_zero {P δ b : ℝ} (hP : P ≠ 0) (hδ : |δ * b| < |P|) :
    relu (P + δ * b) + relu (P - δ * b) - 2 * relu P = 0 := by
  have h2 : |δ * -b| < |P| := by rwa [mul_neg, abs_neg]
  rw [WipZ4.relu_near P b δ hP hδ, show P - δ * b = P + δ * -b by ring,
    WipZ4.relu_near P (-b) δ hP h2]
  rcases lt_or_gt_of_ne hP with h | h
  · rw [if_neg (not_lt.2 h.le), if_neg (not_lt.2 h.le), relu_of_nonpos h.le]
    ring
  · rw [if_pos h, if_pos h, relu_of_nonneg h.le]
    ring

/-- The second difference at the kink. -/
lemma relu_second_kink (δ b : ℝ) (hδ : 0 < δ) :
    relu (0 + δ * b) + relu (0 - δ * b) - 2 * relu 0 = δ * |b| := by
  rw [zero_add, zero_sub, relu_of_nonneg (le_refl (0 : ℝ)), mul_zero, sub_zero]
  rcases le_total 0 b with hb | hb
  · rw [relu_of_nonneg (mul_nonneg hδ.le hb), relu_of_nonpos (by nlinarith), abs_of_nonneg hb]
    ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ.le hb), relu_of_nonneg (by nlinarith),
      abs_of_nonpos hb]
    ring

/-- **The lock below a facet.** `n, m, c` distinct, `d_n ≥ 0 < d_c`, `τ_c = 0`, `y` on the open
facet of `u`, `Ω_c(u) ≠ 0`, `t₀ = Gp_c(y)/Ω_c(u) < 0`, and every other class is below `t₀` at
`y`. Then `τ_m - Ω_m(u) ≠ 0` and `Gp_m(y) + t₀ (τ_m - Ω_m(u)) = 0`. -/
theorem facet_lock (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdn : 0 ≤ nt.d n) (hdc : 0 < nt.d c)
    (hTc : nt.Tp c = 0) {u y : Point 4} (hf : OnFacet nt u y) (hΩ : Omega nt c u ≠ 0)
    (ht0 : nt.Gp c y / Omega nt c u < 0)
    (hz : ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u → lin (fhat nt j) y < nt.Gp c y / Omega nt c u) :
    nt.Tp m - Omega nt m u ≠ 0 ∧
      nt.Gp m y + nt.Gp c y / Omega nt c u * (nt.Tp m - Omega nt m u) = 0 := by
  set t0 := nt.Gp c y / Omega nt c u with ht0def
  set bm := nt.Tp m - Omega nt m u
  set Pm := nt.Gp m y + t0 * bm
  -- choice of the step `δ`
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, nt.s j ≠ 0 → fhat nt j ≠ u →
      lin (fhat nt j) y < t0 - δ := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : nt.s j ≠ 0 ∧ fhat nt j ≠ u
    · have hpos : 0 < t0 - lin (fhat nt j) y := by linarith [hz j hj.1 hj.2]
      have := (eventually_small 1 hpos)
      filter_upwards [this, self_mem_nhdsWithin] with δ hδ hδ0
      intro _ _
      have hδ0' : (0 : ℝ) < δ := hδ0
      rw [mul_one, abs_of_pos hδ0'] at hδ
      linarith
    · exact Filter.eventually_of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ hj
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ -t0 := by
    have hpos : 0 < -t0 := by linarith
    filter_upwards [eventually_small 1 hpos, self_mem_nhdsWithin] with δ hδ hδ0
    have hδ0' : (0 : ℝ) < δ := hδ0
    rw [mul_one, abs_of_pos hδ0'] at hδ
    exact hδ.le
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Pm ≠ 0 → |δ * bm| < |Pm| := by
    by_cases hP : Pm = 0
    · exact Filter.eventually_of_forall fun δ h0 => absurd hP h0
    · exact (eventually_small bm (abs_pos.2 hP)).mono fun δ hδ _ => hδ
  obtain ⟨δ, ⟨⟨hzδ, hδle⟩, hδm⟩, hδ0⟩ :=
    (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ0
  -- the three diagonal points lie in the affine zone
  have hzone : ∀ t, t0 - δ ≤ t → t ≤ t0 + δ →
      ∀ k, preact nt k (y + diag t) = nt.Gp k y + t * (nt.Tp k - Omega nt k u) := by
    intro t h1 h2 k
    refine preact_below nt hf (by linarith) (fun j hj he => ?_) k
    linarith [hzδ j hj he]
  have hM : ∀ t, nt.eval (y + diag t) = Maximum 4 y + t := fun t => by
    rw [h, Maximum_add_diag]
  -- second difference of the output
  have hsd : ∀ k, nt.d k * (relu ((nt.Gp k y + t0 * (nt.Tp k - Omega nt k u)) +
      δ * (nt.Tp k - Omega nt k u)) + relu ((nt.Gp k y + t0 * (nt.Tp k - Omega nt k u)) -
      δ * (nt.Tp k - Omega nt k u)) - 2 * relu (nt.Gp k y + t0 * (nt.Tp k - Omega nt k u))) =
      nt.d k * relu (preact nt k (y + diag (t0 + δ))) +
        nt.d k * relu (preact nt k (y + diag (t0 - δ))) -
        2 * (nt.d k * relu (preact nt k (y + diag t0))) := by
    intro k
    rw [hzone (t0 + δ) (by linarith) le_rfl k, hzone (t0 - δ) le_rfl (by linarith) k,
      hzone t0 (by linarith) (by linarith) k]
    ring_nf
  have htot : ∑ k, nt.d k * (relu ((nt.Gp k y + t0 * (nt.Tp k - Omega nt k u)) +
      δ * (nt.Tp k - Omega nt k u)) + relu ((nt.Gp k y + t0 * (nt.Tp k - Omega nt k u)) -
      δ * (nt.Tp k - Omega nt k u)) - 2 * relu (nt.Gp k y + t0 * (nt.Tp k - Omega nt k u))) =
      0 := by
    rw [Finset.sum_congr rfl fun k _ => hsd k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have a1 := hM (t0 + δ)
    have a2 := hM (t0 - δ)
    have a3 := hM t0
    rw [eval_eq_preact] at a1 a2 a3
    rw [a1, a2, a3]
    ring
  rw [sum3 _ hnm hnc hmc] at htot
  -- the three brackets
  have hPc : nt.Gp c y + t0 * (nt.Tp c - Omega nt c u) = 0 := by
    rw [hTc, ht0def, zero_sub, mul_neg, div_mul_cancel _ hΩ, add_neg_self]
  have hc : relu ((nt.Gp c y + t0 * (nt.Tp c - Omega nt c u)) + δ * (nt.Tp c - Omega nt c u)) +
      relu ((nt.Gp c y + t0 * (nt.Tp c - Omega nt c u)) - δ * (nt.Tp c - Omega nt c u)) -
      2 * relu (nt.Gp c y + t0 * (nt.Tp c - Omega nt c u)) = δ * |Omega nt c u| := by
    rw [hPc, relu_second_kink δ _ hδ, hTc, zero_sub, abs_neg]
  have hn := relu_second_nonneg (nt.Gp n y + t0 * (nt.Tp n - Omega nt n u))
    (δ * (nt.Tp n - Omega nt n u))
  have hkey : relu (Pm + δ * bm) + relu (Pm - δ * bm) - 2 * relu Pm ≠ 0 := by
    intro h0
    rw [hc] at htot
    have h0' : relu ((nt.Gp m y + t0 * (nt.Tp m - Omega nt m u)) +
        δ * (nt.Tp m - Omega nt m u)) + relu ((nt.Gp m y + t0 * (nt.Tp m - Omega nt m u)) -
        δ * (nt.Tp m - Omega nt m u)) - 2 * relu (nt.Gp m y + t0 * (nt.Tp m - Omega nt m u)) =
        0 := h0
    rw [h0', mul_zero, add_zero] at htot
    have hpos : 0 < nt.d c * (δ * |Omega nt c u|) :=
      mul_pos hdc (mul_pos hδ (abs_pos.2 hΩ))
    have := mul_nonneg hdn hn
    linarith
  refine ⟨fun hb => hkey ?_, ?_⟩
  · rw [hb, mul_zero, add_zero, sub_zero]
    ring
  · by_contra hP
    exact hkey (relu_second_zero hP (hδm hP))

/-- **F3, lock part (`a3b`).** For an exact `(7,3)` network with `OneGateEnd`, with the roles and
the comparator of `comparator73`: if `Ω_c(u) ≠ 0`, then at every facet point `y` of `u` with
`t₀ = (A - B)(y) / (d_c Ω_c(u)) < 0` and every other class below `t₀` at `y`, the neuron `m` is
locked: `τ_m - Ω_m(u) ≠ 0` and `Gp_m(y) + t₀ (τ_m - Ω_m(u)) = 0`. -/
theorem lock73 (net : ExactFiber 4 7 3) (h1 : OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧ OneGateAt net.val.toZ m ∧
      ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
        (∀ x, net.val.w₃ c * net.val.toZ.Gp c x = max (x p) (x q) - max (x r) (x s)) ∧
        (∀ x, net.val.w₃ n * net.val.toZ.Gp n x + net.val.w₃ m *
          pick (net.val.toZ.Tp m) (net.val.toZ.Gp m x) (relu (net.val.toZ.Gp m x)) =
          max (x r) (x s)) ∧
        ∀ u y : Point 4, OnFacet net.val.toZ u y → Omega net.val.toZ c u ≠ 0 →
          (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * Omega net.val.toZ c u) < 0 →
          (∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j ≠ u → lin (fhat net.val.toZ j) y <
            (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * Omega net.val.toZ c u)) →
          net.val.toZ.Tp m - Omega net.val.toZ m u ≠ 0 ∧
            net.val.toZ.Gp m y + (max (y p) (y q) - max (y r) (y s)) /
              (net.val.w₃ c * Omega net.val.toZ c u) *
              (net.val.toZ.Tp m - Omega net.val.toZ m u) = 0 := by
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB⟩ := comparator73 net h1
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm, hdm, hTc, hdc, hog, p, q, r, s, hpq, hpr, hps,
    hqr, hqs, hrs, hcomp, hB, fun u y hf hΩ ht0 hz => ?_⟩
  have hz' : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have e : (max (y p) (y q) - max (y r) (y s)) / (net.val.w₃ c * Omega net.val.toZ c u) =
      net.val.toZ.Gp c y / Omega net.val.toZ c u := by
    rw [← hcomp y, mul_div_mul_left _ _ hdc.ne']
  rw [e] at ht0 hz ⊢
  exact facet_lock net.val.toZ hz' hnm hnc hmc hdn.le hdc hTc hf hΩ ht0 hz

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.preact_below
#print axioms MaxCaterpillar.Fiber.WipRelay73.facet_lock
#print axioms MaxCaterpillar.Fiber.WipRelay73.lock73
