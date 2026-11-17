import research.sN.wip_counts.twogate73.TVisible
import research.sN.wip_counts.twogate73.TFacet
import research.sN.wip_counts.relay73.StarInv241

/-! # twogate73 / Z4Unpaired: `z = 4` without a proportional zero-sum pair is impossible

Step `b2j_z4_unpaired` of lane B.

`z4_unpaired_false`: a role package `TRoles net n m c p q r s` with four zero-sum rows and
`¬ PairZ net p q` is inconsistent (`NoProp` is not needed).

Route.
* `linPart_pq` (`¬ PairZ`) gives `d_c((L_c)_p + (L_c)_q) = 1`. The strata (`z4_facets`) leave
  either one positive row (then `L_c = 0` by `τ_c = 0`: contradiction) or two positive rows
  `a, b` and one negative row `k`, all classes on `[fhat a, fhat b]` (`SegFacets`), and
  `two_rows_conclusion`: `W_ca s_a + W_cb s_b = 0`, `d_c W_ca s_a (δ_p + δ_q) = 1` with
  `δ = fhat b - fhat a`. Hence `w := W_ca s_a ≠ 0`, `fhat a ≠ fhat b`, and `Ω_c(fhat a) = w`
  unless `fhat k = fhat a`, in which case `Ω_c(fhat b) = -w`. So it suffices to kill both
  extreme classes.
* Star roots (`Star4`: two non-free cross walls sharing an endpoint): `tstar_core`, the port of
  lane A's `WipRelay73.star241_false` without `Roles73` (it never used `OneGateAt`): at the `-∞`
  end the gated neuron that must supply the kink of `max` on the free tie wall is neither `m`
  (`β_m > 0`) nor `c` (even part of the comparator), and `n` cannot vanish on both free walls.
* No star: `cover_of_not_star` gives `FreeCover`. Since `Σ δ = 0`, `δ ≠ 0`, there are
  coordinates `i` with `δ_i > 0` and `i'` with `δ_i' < 0`. `kill_class`: for a class `u` whose
  facet is `{x : v·x < u·x}` (lifted) and a coordinate `i` with `u_i < v_i`, a free cross wall
  `(a,b)` whose complement contains `i` carries a point `x_a = x_b = 0`, `x_i = -1`,
  `x_other = -t` (small generic `t > 0`) on the facet of `u` and off every zero-sum hyperplane
  (the only zero-sum rows vanishing identically on the wall are roots of `(a,b)`); then
  `t_facet_kill` gives `Ω_c(u) = 0`. Applied to `(fhat a, fhat b, i)` and `(fhat b, fhat a, i')`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (Gm Gm_eq pick_pos pick_zero pick_neg)
open MaxCaterpillar.Fiber.WipRelay73 (sum_five241 sum_four142 relu_pm241 lin_rootRow starPt
  starPt_z starPt_z' starPt_v1 starPt_v2 rootRow_neg241 wall_core241 rootRow_swap four_pts241)

/-! ## Star roots with one negative-sum row -/

/-- **Star roots with exactly one negative-sum row are impossible** (port of lane A's
`WipRelay73.star241_false`; only the roles `n, m, c`, `β_m > 0`, `d_c > 0`, the comparator in
star coordinates and the two frame roots are used, no `OneGateAt`). -/
theorem tstar_core (net : ExactFiber 4 7 3) {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c)
    (hmc : m ≠ c) (hTm : 0 < net.val.toZ.negIn.Tp m) (hdc : 0 < net.val.w₃ c)
    (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4)
    {z z' w1 w2 : Fin 4} (hzz' : z ≠ z') (hzw1 : z ≠ w1) (hzw2 : z ≠ w2) (hz'w1 : z' ≠ w1)
    (hz'w2 : z' ≠ w2) (hw12 : w1 ≠ w2) {e : ℝ} (he : e ≠ 0)
    (hcomp' : ∀ x : Point 4, net.val.w₃ c * net.val.toZ.Gp c x =
      e * (max (x z) (x z') - max (x w1) (x w2)))
    {j1 j2 : Fin 7} (hj1 : WipRelay73.RootRow net.val.toZ z z' j1)
    (hj2 : WipRelay73.RootRow net.val.toZ w1 w2 j2)
    (hst : ¬ FreePair net.val.toZ z w1 z' w2 ∧ ¬ FreePair net.val.toZ z w2 z' w1)
    {N : Fin 7} (hNneg : net.val.toZ.s N < 0) (honlyN : ∀ j, net.val.toZ.s j < 0 → j = N) :
    False := by
  obtain ⟨j3, hj3⟩ := WipRelay73.rootRow_of_not_freePair hzw1 hzz' hzw2 hz'w1.symm hw12 hz'w2
    hst.1
  obtain ⟨j4, hj4⟩ := WipRelay73.rootRow_of_not_freePair hzw2 hzz' hzw1 hz'w2.symm hw12.symm
    hz'w1 hst.2
  have h12 : j1 ≠ j2 := hj1.ne hj2 w1 hzw1.symm hz'w1.symm (Or.inl rfl)
  have h13 : j1 ≠ j3 := hj1.ne hj3 w1 hzw1.symm hz'w1.symm (Or.inr rfl)
  have h14 : j1 ≠ j4 := hj1.ne hj4 w2 hzw2.symm hz'w2.symm (Or.inr rfl)
  have h23 : j2 ≠ j3 := hj2.ne hj3 z hzw1 hzw2 (Or.inl rfl)
  have h24 : j2 ≠ j4 := hj2.ne hj4 z hzw1 hzw2 (Or.inl rfl)
  have h34 : j3 ≠ j4 := hj3.ne hj4 w2 hzw2.symm hw12.symm (Or.inr rfl)
  have hzero : ∀ j, net.val.toZ.s j = 0 → j = j1 ∨ j = j2 ∨ j = j3 ∨ j = j4 := by
    intro j hj
    by_contra hne
    push_neg at hne
    have h5 := WipRelay73.five_le_card hj1.1 hj2.1 hj3.1 hj4.1 hj h12 h13 h14 hne.1.symm h23
      h24 hne.2.1.symm h34 hne.2.2.1.symm hne.2.2.2.symm
    rw [hz] at h5
    norm_num at h5
  have hN1 : N ≠ j1 := fun h' => by rw [h', hj1.1] at hNneg; exact lt_irrefl _ hNneg
  have hN2 : N ≠ j2 := fun h' => by rw [h', hj2.1] at hNneg; exact lt_irrefl _ hNneg
  have hN3 : N ≠ j3 := fun h' => by rw [h', hj3.1] at hNneg; exact lt_irrefl _ hNneg
  have hN4 : N ≠ j4 := fun h' => by rw [h', hj4.1] at hNneg; exact lt_irrefl _ hNneg
  -- the `-∞` intercepts: the four star hinges and the linear term of `N`
  have hGm : ∀ k x, Gm net.val.toZ k x = net.val.toZ.W k N * lin (net.val.toZ.A N) x +
      net.val.toZ.W k j1 * relu (lin (net.val.toZ.A j1) x) +
      net.val.toZ.W k j2 * relu (lin (net.val.toZ.A j2) x) +
      net.val.toZ.W k j3 * relu (lin (net.val.toZ.A j3) x) +
      net.val.toZ.W k j4 * relu (lin (net.val.toZ.A j4) x) := by
    intro k x
    rw [Gm_eq, sum_five241 hN1 hN2 hN3 hN4 h12 h13 h14 h23 h24 h34]
    · rw [pick_pos (neg_pos.2 hNneg), pick_zero (neg_eq_zero.2 hj1.1),
        pick_zero (neg_eq_zero.2 hj2.1), pick_zero (neg_eq_zero.2 hj3.1),
        pick_zero (neg_eq_zero.2 hj4.1)]
    · intro j hjN hj1' hj2' hj3' hj4'
      have hs0 : net.val.toZ.s j ≠ 0 := by
        intro h0
        rcases hzero j h0 with h | h | h | h
        · exact hj1' h
        · exact hj2' h
        · exact hj3' h
        · exact hj4' h
      have hsn : ¬ net.val.toZ.s j < 0 := fun h' => hjN (honlyN j h')
      have hsp : 0 < net.val.toZ.s j := lt_of_le_of_ne (not_lt.1 hsn) (Ne.symm hs0)
      rw [pick_neg (neg_neg_of_pos hsp), mul_zero]
  -- `β_k = W_kN |s_N|`
  have hβ : ∀ k, net.val.toZ.negIn.Tp k = 0 → net.val.toZ.W k N = 0 := by
    intro k hk
    have hT : net.val.toZ.negIn.Tp k = net.val.toZ.W k N * (-net.val.toZ.s N) := by
      unfold ZNet.Tp
      rw [Finset.sum_eq_single N]
      · rw [ZNet.negIn_s, pick_pos (neg_pos.2 hNneg)]
        rfl
      · intro j _ hjN
        rw [ZNet.negIn_s]
        have hsn : ¬ net.val.toZ.s j < 0 := fun h' => hjN (honlyN j h')
        rcases (not_lt.1 hsn).lt_or_eq with h' | h'
        · rw [pick_neg (neg_neg_of_pos h'), mul_zero]
        · rw [pick_zero (show -net.val.toZ.s j = 0 by rw [← h', neg_zero]), mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ N) h'
    rw [hT] at hk
    exact (mul_eq_zero.1 hk).resolve_right (neg_ne_zero.2 hNneg.ne)
  -- the even part of `Gp_c` is the hinge sum of the absolute values
  have hev : ∀ x, net.val.toZ.Gp c x + net.val.toZ.Gp c (-x) =
      net.val.toZ.W c j1 * |lin (net.val.toZ.A j1) x| +
      net.val.toZ.W c j2 * |lin (net.val.toZ.A j2) x| +
      net.val.toZ.W c j3 * |lin (net.val.toZ.A j3) x| +
      net.val.toZ.W c j4 * |lin (net.val.toZ.A j4) x| := by
    intro x
    unfold ZNet.Gp
    rw [← Finset.sum_add_distrib, sum_four142 h12 h13 h14 h23 h24 h34]
    · simp only [pick_zero hj1.1, pick_zero hj2.1, pick_zero hj3.1, pick_zero hj4.1,
        lin_neg_right]
      rw [← relu_pm241 (lin (net.val.toZ.A j1) x), ← relu_pm241 (lin (net.val.toZ.A j2) x),
        ← relu_pm241 (lin (net.val.toZ.A j3) x), ← relu_pm241 (lin (net.val.toZ.A j4) x)]
      ring
    · intro j hj1' hj2' hj3' hj4'
      have hs0 : net.val.toZ.s j ≠ 0 := by
        intro h0
        rcases hzero j h0 with h | h | h | h
        · exact hj1' h
        · exact hj2' h
        · exact hj3' h
        · exact hj4' h
      rcases lt_or_gt_of_ne hs0 with h' | h'
      · rw [pick_neg h', pick_neg h']
        ring
      · rw [pick_pos h', pick_pos h', lin_neg_right]
        ring
  have key : ∀ A B C D : ℝ, net.val.w₃ c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z * (A - B)| +
      net.val.toZ.W c j2 * |net.val.toZ.A j2 w1 * (C - D)| +
      net.val.toZ.W c j3 * |net.val.toZ.A j3 z * (A - C)| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z * (A - D)|) =
      e * (max A B - max C D) + e * (max (-A) (-B) - max (-C) (-D)) := by
    intro A B C D
    have k1 := hcomp' (starPt z z' w1 w2 A B C D)
    have k2 := hcomp' (-(starPt z z' w1 w2 A B C D))
    have k3 := hev (starPt z z' w1 w2 A B C D)
    rw [lin_rootRow hzz' hj1, lin_rootRow hw12 hj2, lin_rootRow hzw1 hj3,
      lin_rootRow hzw2 hj4] at k3
    simp only [Pi.neg_apply, starPt_z, starPt_z' hzz', starPt_v1 hzw1 hz'w1,
      starPt_v2 hzw2 hz'w2 hw12] at k1 k2 k3
    rw [← k3]
    linear_combination k1 + k2
  have hm01 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have hm10 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have hm_10 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  have hm0_1 : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
  have E1 : net.val.w₃ c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z|) = e := by
    have h := key 0 1 0 0
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have E2 : net.val.w₃ c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1| +
      net.val.toZ.W c j3 * |net.val.toZ.A j3 z|) = -e := by
    have h := key 0 0 1 0
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have E3 : net.val.w₃ c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z|) = -e := by
    have h := key 0 0 0 1
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have E4 : net.val.w₃ c * (net.val.toZ.W c j3 * |net.val.toZ.A j3 z| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z|) = 0 := by
    have h := key 0 0 1 1
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have hdc0 : net.val.w₃ c ≠ 0 := hdc.ne'
  have hα : 0 < |net.val.toZ.A j3 z| := abs_pos.2 hj3.2.1
  have hβ4 : 0 < |net.val.toZ.A j4 z| := abs_pos.2 hj4.2.1
  have e34 : net.val.toZ.W c j3 * |net.val.toZ.A j3 z| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z| = 0 :=
    (mul_eq_zero.1 E4).resolve_left hdc0
  have e3m4 : net.val.toZ.W c j3 * |net.val.toZ.A j3 z| -
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z| = 0 := by
    rcases mul_eq_zero.1 (show net.val.w₃ c * (net.val.toZ.W c j3 * |net.val.toZ.A j3 z| -
        net.val.toZ.W c j4 * |net.val.toZ.A j4 z|) = 0 by linear_combination E2 - E3) with h0 | h0
    · exact absurd h0 hdc0
    · exact h0
  have hc3 : net.val.toZ.W c j3 = 0 := by
    have : net.val.toZ.W c j3 * |net.val.toZ.A j3 z| = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hα.ne'
  have hc4 : net.val.toZ.W c j4 = 0 := by
    have : net.val.toZ.W c j4 * |net.val.toZ.A j4 z| = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hβ4.ne'
  have hc1 : net.val.toZ.d c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z|) = e := by
    show net.val.w₃ c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z|) = e
    linear_combination E1
  have hc2 : net.val.toZ.d c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1|) = -e := by
    show net.val.w₃ c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1|) = -e
    rw [hc3] at E2
    linear_combination E2
  have hc2' : net.val.toZ.d c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w2|) = -e := by
    rw [rootRow_neg241 hw12 hj2, abs_neg]
    exact hc2
  have hzn : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  -- the wall `(z', w1)`
  have W1 := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) =>
    wall_core241 hzn hnm hnc hmc hTm hzz' hzw1 hzw2 hz'w1 hz'w2 hw12 hj1 hj2 hj3 hj4 hGm hβ
      hc3 hc4 he hc1 hc2 ha hb hab
  -- the wall `(z', w2)`
  have hGm' : ∀ k x, Gm net.val.toZ k x = net.val.toZ.W k N * lin (net.val.toZ.A N) x +
      net.val.toZ.W k j1 * relu (lin (net.val.toZ.A j1) x) +
      net.val.toZ.W k j2 * relu (lin (net.val.toZ.A j2) x) +
      net.val.toZ.W k j4 * relu (lin (net.val.toZ.A j4) x) +
      net.val.toZ.W k j3 * relu (lin (net.val.toZ.A j3) x) := by
    intro k x
    rw [hGm k x]
    ring
  have W2 := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) =>
    wall_core241 hzn hnm hnc hmc hTm hzz' hzw2 hzw1 hz'w2 hz'w1 hw12.symm hj1 (rootRow_swap hj2)
      hj4 hj3 hGm' hβ hc4 hc3 he hc1 hc2' ha hb hab
  obtain ⟨-, g12, hDn⟩ := W1 1 2 one_pos two_pos (by norm_num)
  obtain ⟨-, g13, -⟩ := W1 1 3 one_pos (by norm_num) (by norm_num)
  obtain ⟨-, g21, -⟩ := W1 2 1 two_pos one_pos (by norm_num)
  obtain ⟨-, g31, -⟩ := W1 3 1 (by norm_num) one_pos (by norm_num)
  obtain ⟨-, hPa, hQa⟩ := four_pts241 hj4.2.1 g12 g13 g21 g31
  have hW3 : net.val.toZ.W n j3 ≠ 0 := by
    intro h0
    apply hDn
    rw [h0] at hPa ⊢
    linarith
  obtain ⟨-, g12', -⟩ := W2 1 2 one_pos two_pos (by norm_num)
  obtain ⟨-, g13', -⟩ := W2 1 3 one_pos (by norm_num) (by norm_num)
  obtain ⟨-, g21', -⟩ := W2 2 1 two_pos one_pos (by norm_num)
  obtain ⟨-, g31', -⟩ := W2 3 1 (by norm_num) one_pos (by norm_num)
  obtain ⟨hW3', -, -⟩ := four_pts241 hj3.2.1 g12' g13' g21' g31'
  exact hW3 hW3'

/-! ## Killing an extreme class through a free cross wall -/

/-- The cross tuple of a cross pair `(a, b)` and its complement `(c0, d0)`. -/
lemma ct_of {p q r s a b c0 d0 : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s)
    (hc : c0 = p ∨ c0 = q) (hd : d0 = r ∨ d0 = s) (hac : a ≠ c0) (hbd : b ≠ d0) :
    CrossTuple p q r s c0 d0 a b := by
  unfold CrossTuple
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    first
    | exact absurd rfl hac
    | exact absurd rfl hbd
    | exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    | exact ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- **Kill through one free cross wall.** `u` is a class whose (lifted) open facet is the
half-space `v·x < u·x`, `(a, b)` a free cross pair with complement `(c0, d0)`, and `u_c0 < v_c0`.
The point `x_a = x_b = 0`, `x_c0 = -1`, `x_d0 = -t` (generic small `t > 0`), lifted to `u·y = 0`,
lies on the facet, on the cross wall, and off every nonzero zero-sum hyperplane, so
`t_facet_kill` gives `Ω_c(u) = 0`. -/
theorem kill_core (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) {u v : Point 4} (hu : ∑ i, u i = -1)
    (hF : ∀ x, WipRelay73.OnFacet net.val.toZ u (x + diag (lin u x)) ↔
      v = u ∨ lin v x < lin u x)
    {a b c0 d0 : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c0)
    (had : a ≠ d0) (hbc : b ≠ c0) (hbd : b ≠ d0) (hcd : c0 ≠ d0)
    (hfree : FreePair net.val.toZ a b c0 d0) (hi : u c0 < v c0) :
    WipRelay73.Omega net.val.toZ c u = 0 := by
  have hR0 := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hqr, hqs, hrs, -, -⟩ := hR0
  obtain ⟨δc, hδc⟩ : ∃ d : ℝ, d = v c0 - u c0 := ⟨_, rfl⟩
  obtain ⟨δd, hδd⟩ : ∃ d : ℝ, d = v d0 - u d0 := ⟨_, rfl⟩
  have hδc0 : 0 < δc := by rw [hδc]; linarith
  have hD : 0 < |δd| + 1 := by positivity
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = δc / (|δd| + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact div_pos hδc0 hD
  have hεD : ε * (|δd| + 1) = δc := by rw [hε]; exact div_mul_cancel δc hD.ne'
  obtain ⟨t, ⟨ht0, htε⟩, htS⟩ := (Set.Ioo_infinite hε0).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin 7 => -net.val.toZ.A j c0 / net.val.toZ.A j d0))
  obtain ⟨x, hx⟩ : ∃ x : Point 4, x = WipRelay73.pt2 c0 d0 (-1) (-t) := ⟨_, rfl⟩
  have xc : x c0 = -1 := by rw [hx]; exact WipRelay73.pt2_i _ _ _ _
  have xd : x d0 = -t := by rw [hx]; exact WipRelay73.pt2_j hcd.symm _ _
  have xa : x a = 0 := by rw [hx]; exact WipRelay73.pt2_o hac had _ _
  have xb : x b = 0 := by rw [hx]; exact WipRelay73.pt2_o hbc hbd _ _
  have hlin : ∀ w : Point 4, lin w x = -w c0 - t * w d0 := by
    intro w
    unfold lin
    rw [WipNormal73z2.R1S73.sum4 a b c0 d0 hab hac had hbc hbd hcd (fun i => w i * x i)]
    simp only [xa, xb, xc, xd]
    ring
  obtain ⟨y0, hy0⟩ : ∃ y : Point 4, y = x + diag (lin u x) := ⟨_, rfl⟩
  have hyi : ∀ i, y0 i = x i + lin u x := fun i => by rw [hy0]; rfl
  -- `y0` is on the open facet of `u`
  have hf : WipRelay73.OnFacet net.val.toZ u y0 := by
    rw [hy0, hF x]
    right
    rw [hlin v, hlin u]
    have h1 : -|δd| * t ≤ δd * t := mul_le_mul_of_nonneg_right (neg_abs_le_self δd) ht0.le
    have h2 : t * (|δd| + 1) < δc := by
      rw [← hεD]
      exact mul_lt_mul_of_pos_right htε hD
    have e1 : δd * t = t * v d0 - t * u d0 := by rw [hδd]; ring
    linarith
  -- on the cross wall
  have hy : y0 a = y0 b := by rw [hyi, hyi, xa, xb]
  have hyc : y0 c0 < y0 a := by rw [hyi, hyi, xc, xa]; linarith
  have hyd : y0 d0 < y0 a := by rw [hyi, hyi, xd, xa]; linarith
  -- off the nonzero zero-sum hyperplanes
  have hgen : ∀ j, net.val.toZ.s j = 0 → net.val.toZ.A j ≠ 0 →
      lin (net.val.toZ.A j) y0 ≠ 0 := by
    intro j hs hA h0
    rw [hy0, lin_add_right, lin_diag, hlin (net.val.toZ.A j)] at h0
    have hs' : ∑ i, net.val.toZ.A j i = 0 := hs
    rw [hs', mul_zero, add_zero] at h0
    by_cases hd0 : net.val.toZ.A j d0 = 0
    · rw [hd0, mul_zero, sub_zero, neg_eq_zero] at h0
      exact WipRelay73.not_free_of_row hab hac had hbc hbd hcd hs hA h0 hd0 hfree
    · apply htS
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      show -net.val.toZ.A j c0 / net.val.toZ.A j d0 = t
      rw [div_eq_iff hd0]
      linarith
  rcases WipRelay73.compl_split hpq hpr hps hqr hqs hrs ha hb hac had hbc hbd hcd with
    ⟨hc, hd⟩ | ⟨hd, hc⟩
  · exact t_facet_kill hR hu hf (ct_of ha hb hc hd hac hbd) hy hyc hyd hgen
  · exact t_facet_kill hR hu hf (ct_of ha hb hd hc had hbc) hy hyd hyc hgen

/-- **Kill through a free cover.** -/
theorem kill_class (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : TRoles net n m c p q r s) {u v : Point 4} (hu : ∑ i, u i = -1)
    (hF : ∀ x, WipRelay73.OnFacet net.val.toZ u (x + diag (lin u x)) ↔
      v = u ∨ lin v x < lin u x)
    (hcov : WipRelay73.FreeCover net.val.toZ p q r s) {i : Fin 4} (hi : u i < v i) :
    WipRelay73.Omega net.val.toZ c u = 0 := by
  obtain ⟨a, b, c', d', ha, hb, hab, hac, had, hbc, hbd, hcd, hfree, hi'⟩ := hcov i
  rcases hi' with rfl | rfl
  · exact kill_core net hR hu hF ha hb hab hac had hbc hbd hcd hfree hi
  · exact kill_core net hR hu hF ha hb hab had hac hbd hbc hcd.symm
      (WipRelay73.freePair_swap34.1 hfree) hi

/-- Two distinct points with coordinate sum `-1`: some coordinate of the second is larger. -/
lemma exists_lt_coord {u v : Point 4} (hu : ∑ i, u i = -1) (hv : ∑ i, v i = -1) (huv : v ≠ u) :
    ∃ i, u i < v i := by
  by_contra hno
  push_neg at hno
  apply huv
  have h0 : ∑ i, (u i - v i) = 0 := by rw [Finset.sum_sub_distrib, hu, hv]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hno i))).1 h0
  funext i
  have := hall i (Finset.mem_univ i)
  linarith

/-! ## The step theorem -/

set_option maxHeartbeats 1000000 in
/-- **Step `b2j_z4_unpaired`.** Four zero-sum rows without a proportional zero-sum pair of
nonzero `(p+q)`-sum: impossible. -/
theorem z4_unpaired_false (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : TRoles net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ) (hz : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4) (hT : ¬ PairZ net p q) : False := by
  have hR0 := hR
  obtain ⟨hnm, hnc, hmc, -, -, hTm, -, -, hTc, hdc, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ :=
    hR0
  have hA := linPart_pq net hpq hpr hps hqr hqs hcomp hT
  obtain ⟨a, b, k, hab, hak, hbk, hsg, hcov, -, hSF⟩ := WipRelay73.z4_facets net hz
  rcases hsg with ⟨ha, hb, hkn⟩ | ⟨ha, hb, hkp⟩
  swap
  · -- one positive row: `L_c = 0`
    have hpos : ∀ j, 0 < net.val.toZ.s j → j = k := by
      intro j hj
      rcases hcov j hj.ne' with e | e | e
      · rw [e] at hj
        linarith
      · rw [e] at hj
        linarith
      · exact e
    obtain ⟨hT1, hL1⟩ := tp_one net.val.toZ c hpos
    have hW : net.val.toZ.W c k = 0 := by
      have e : net.val.toZ.W c k * net.val.toZ.s k = 0 := by
        rw [hTc] at hT1
        simp only [pick, if_pos hkp] at hT1
        linarith
      rcases mul_eq_zero.1 e with h | h
      · exact h
      · linarith
    rw [hL1 p, hL1 q, hW, zero_mul, zero_mul, add_zero, mul_zero] at hA
    norm_num at hA
  -- two positive rows `a, b` and one negative row `k`
  have hpos : ∀ j, 0 < net.val.toZ.s j → j = a ∨ j = b := by
    intro j hj
    rcases hcov j hj.ne' with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e] at hj
      linarith
  have honlyN : ∀ j, net.val.toZ.s j < 0 → j = k := by
    intro j hj
    rcases hcov j hj.ne with e | e | e
    · rw [e] at hj
      linarith
    · rw [e] at hj
      linarith
    · exact e
  obtain ⟨hsum, hone⟩ := two_rows_conclusion net.val.toZ c (net.val.w₃ c) hab hpos ha hb hTc hA
  -- the frame rows as root rows
  obtain ⟨j0, hs0, -, κ0, hκ0, hA0⟩ :=
    WipRelay73.frame_core net.val.toZ c (net.val.w₃ c) hpq hpr hps hqr hqs hrs hcomp
  obtain ⟨k0, hsk0, -, κ1, hκ1, hA1⟩ :=
    WipRelay73.frame_core net.val.toZ c (-net.val.w₃ c) hrs hpr.symm hqr.symm hps.symm
      hqs.symm hpq (fun x => by rw [neg_mul, hcomp x]; ring)
  have hJ0 := WipRelay73.rootRow_of_frame hpq hs0 hκ0 hA0
  have hK0 := WipRelay73.rootRow_of_frame hrs hsk0 hκ1 hA1
  by_cases hst : WipRelay73.Star4 net.val.toZ p q r s
  · -- star roots: `tstar_core` at the centre of the star
    have sw : ∀ {a b c' d' : Fin 4}, ¬ FreePair net.val.toZ a b c' d' →
        ¬ FreePair net.val.toZ b a d' c' :=
      fun h h' => h (WipRelay73.freePair_swap12.1 (WipRelay73.freePair_swap34.1 h'))
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact tstar_core net hnm hnc hmc hTm hdc hz hpq hpr hps hqr hqs hrs (e := 1) one_ne_zero
        (fun x => by rw [hcomp x, one_mul]) hJ0 hK0 ⟨h1, h2⟩ hkn honlyN
    · exact tstar_core net hnm hnc hmc hTm hdc hz hpq.symm hqr hqs hpr hps hrs (e := 1)
        one_ne_zero (fun x => by rw [hcomp x, one_mul, max_comm (x q)])
        (rootRow_swap hJ0) hK0 ⟨h1, h2⟩ hkn honlyN
    · exact tstar_core net hnm hnc hmc hTm hdc hz hrs hpr.symm hqr.symm hps.symm hqs.symm hpq
        (e := -1) (neg_ne_zero.2 one_ne_zero) (fun x => by rw [hcomp x]; ring) hK0 hJ0
        ⟨sw h1, sw h2⟩ hkn honlyN
    · exact tstar_core net hnm hnc hmc hTm hdc hz hrs.symm hps.symm hqs.symm hpr.symm hqr.symm
        hpq (e := -1) (neg_ne_zero.2 one_ne_zero)
        (fun x => by rw [hcomp x, max_comm (x s)]; ring) (rootRow_swap hK0) hJ0
        ⟨sw h1, sw h2⟩ hkn honlyN
  -- no star: both extreme classes are killed through the free cover
  have hFC := WipRelay73.cover_of_not_star hpq hpr hps hqr hqs hrs hst
  have hsa := WipNormal73z2.sum_fhat net.val.toZ a ha.ne'
  have hsb := WipNormal73z2.sum_fhat net.val.toZ b hb.ne'
  have hw0 : net.val.toZ.W c a * net.val.toZ.s a ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hone
    exact zero_ne_one hone
  have hne : WipNormal73z2.fhat net.val.toZ b ≠ WipNormal73z2.fhat net.val.toZ a := by
    intro e
    rw [e, sub_self, sub_self, add_zero, mul_zero] at hone
    exact zero_ne_one hone
  obtain ⟨i, hi⟩ := exists_lt_coord hsa hsb hne
  obtain ⟨i', hi'⟩ := exists_lt_coord hsb hsa hne.symm
  have hKa := kill_class net hR hsa hSF.2.2.2.1 hFC hi
  have hKb := kill_class net hR hsb hSF.2.2.2.2.1 hFC hi'
  -- evaluate `Ω_c` on the three nonzero-sum rows
  have hzr : ∀ j, j ≠ a → j ≠ b → j ≠ k → net.val.toZ.s j = 0 := by
    intro j h1 h2 h3
    by_contra h
    rcases hcov j h with e | e | e
    · exact h1 e
    · exact h2 e
    · exact h3 e
  have hOm : ∀ u : Point 4, WipRelay73.Omega net.val.toZ c u =
      net.val.toZ.W c a * (if net.val.toZ.s a ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ a = u
        then |net.val.toZ.s a| else 0) +
      net.val.toZ.W c b * (if net.val.toZ.s b ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ b = u
        then |net.val.toZ.s b| else 0) +
      net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧ WipNormal73z2.fhat net.val.toZ k = u
        then |net.val.toZ.s k| else 0) := by
    intro u
    unfold WipRelay73.Omega
    rw [WipRelay73.sum_three73 hab hak hbk]
    intro j h1 h2 h3
    rw [if_neg (fun h => h.1 (hzr j h1 h2 h3)), mul_zero]
  have hΩa : WipRelay73.Omega net.val.toZ c (WipNormal73z2.fhat net.val.toZ a) =
      net.val.toZ.W c a * net.val.toZ.s a +
      net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧
        WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ a
        then |net.val.toZ.s k| else 0) := by
    rw [hOm, if_pos ⟨ha.ne', rfl⟩, if_neg (fun h => hne h.2), abs_of_pos ha]
    ring
  have hΩb : WipRelay73.Omega net.val.toZ c (WipNormal73z2.fhat net.val.toZ b) =
      net.val.toZ.W c b * net.val.toZ.s b +
      net.val.toZ.W c k * (if net.val.toZ.s k ≠ 0 ∧
        WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ b
        then |net.val.toZ.s k| else 0) := by
    rw [hOm, if_neg (fun h => hne h.2.symm), if_pos ⟨hb.ne', rfl⟩, abs_of_pos hb]
    ring
  have hKa' := hΩa.symm.trans hKa
  have hKb' := hΩb.symm.trans hKb
  by_cases hka : WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ a
  · have hX : (if net.val.toZ.s k ≠ 0 ∧
        WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ b
        then |net.val.toZ.s k| else 0) = 0 :=
      if_neg (fun h => hne (h.2.symm.trans hka))
    exact hw0 (by linear_combination hsum - hKb' + net.val.toZ.W c k * hX)
  · have hX : (if net.val.toZ.s k ≠ 0 ∧
        WipNormal73z2.fhat net.val.toZ k = WipNormal73z2.fhat net.val.toZ a
        then |net.val.toZ.s k| else 0) = 0 :=
      if_neg (fun h => hka h.2)
    exact hw0 (by linear_combination hKa' - net.val.toZ.W c k * hX)

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.tstar_core
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.kill_core
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.kill_class
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.z4_unpaired_false
