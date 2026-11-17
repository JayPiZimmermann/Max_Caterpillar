import research.sN.fiber_counts.c64.AtomsB

/-! # Every exact (6,4) configuration over a fixed code joins the signed endpoint -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier Function
open MaxCaterpillar.Fiber.Count65.Paired

lemma dot_single (l : Feat) (c : Fin 6) : dot l (update 0 c 1) = l c := by
  have z : dot l 0 = 0 := by simp [dot]
  rw [dot_update_right, z]
  simp

lemma exact_single {m : ℕ} (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ)
    (hex : ExactK U W w) :
    (∑ k, w k * relu (W k 0) = 1) ∧ (∑ k, w k * relu (W k 1) = 1) := by
  constructor
  · have h := hex _ (inK_single 0)
    unfold KSum target at h
    simp only [dot_single] at h
    have e : max (leftEndpointRow U 0) (baselineRow U 0) = 1 := by
      show max (1:ℝ) 0 = 1
      exact max_eq_left zero_le_one
    rw [e] at h
    exact h
  · have h := hex _ (inK_single 1)
    unfold KSum target at h
    simp only [dot_single] at h
    have e : max (leftEndpointRow U 1) (baselineRow U 1) = 1 := by
      show max (0:ℝ) 1 = 1
      exact max_eq_right zero_le_one
    rw [e] at h
    exact h

lemma no_single (a r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : a * r = 2) (h2 : a * s = -1) :
    False := by
  rcases le_total 0 a with h | h
  · nlinarith [mul_nonneg h hs]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h) hr]

lemma main_aux (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) :
    ∀ n : ℕ, ∀ (W : Fin 4 → Feat) (w : Fin 4 → ℝ), ExactK U W w →
      (Finset.univ.filter (fun k => w k ≠ 0)).card = n → Conn U (W, w) (Epos U) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W w hex hn
  have hmerge : ∀ i1 i2 : Fin 4, i1 ≠ i2 → jw W w i1 ≠ 0 → jw W w i2 ≠ 0 →
      W i1 = (W i1 0) • comparisonRow U → W i2 = (W i2 0) • comparisonRow U →
      0 < W i1 0 * W i2 0 → Conn U (W, w) (Epos U) := by
    intro i1 i2 hne h1 h2 r1 r2 hpos
    obtain ⟨_, a1, hw1⟩ := jw_ne h1
    obtain ⟨_, _, hw2⟩ := jw_ne h2
    have hc : 0 < W i2 0 / W i1 0 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨p1, p2⟩ | ⟨q1, q2⟩
      · exact div_pos p2 p1
      · exact div_pos_of_neg_of_neg q2 q1
    have hrow : W i2 = (W i2 0 / W i1 0) • W i1 := by
      funext c
      have e1 : W i1 c = W i1 0 * comparisonRow U c := congrFun r1 c
      have e2 : W i2 c = W i2 0 * comparisonRow U c := congrFun r2 c
      show W i2 c = W i2 0 / W i1 0 * W i1 c
      rw [e2, e1, ← mul_assoc, div_mul_cancel _ a1]
    have hcm := conn_merge U W w hex i1 i2 hne _ hc hrow
    have hex' := hcm.exact_iff'.mp hex
    have hsub : Finset.univ.filter (fun k =>
        update (update w i1 (w i1 + W i2 0 / W i1 0 * w i2)) i2 0 k ≠ 0) ⊆
        Finset.univ.filter (fun k => w k ≠ 0) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hk2 : k = i2
      · rw [hk2]
        exact hw2
      · by_cases hk1 : k = i1
        · rw [hk1]
          exact hw1
        · rw [update_noteq hk2, update_noteq hk1] at hk'
          exact hk'
    have hcard : (Finset.univ.filter (fun k =>
        update (update w i1 (w i1 + W i2 0 / W i1 0 * w i2)) i2 0 k ≠ 0)).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨i2, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2⟩
      · intro h
        exact (Finset.mem_filter.mp h).2 (update_same _ _ _)
    exact hcm.trans (ih _ hcard _ _ hex' rfl)
  have hfin : ∀ p q : Fin 4, p ≠ q → 0 < W p 0 → W q 0 < 0 →
      W p = (W p 0) • comparisonRow U → W q = (W q 0) • comparisonRow U →
      w p * W p 0 + w q * (-W q 0) = 1 → Conn U (W, w) (Epos U) := by
    intro p q hpq hp0 hq0 rp rq hj
    obtain ⟨σ, s0, s1⟩ := exists_perm2 p q hpq
    have hp := conn_perm U W w σ
    have hex' := hp.exact_iff'.mp hex
    exact hp.trans (two_atoms U hU _ _ hex' (W p 0) (W q 0) hp0 hq0
      (by show W (σ 0) = _; rw [s0]; exact rp) (by show W (σ 1) = _; rw [s1]; exact rq)
      (by show w (σ 0) * W p 0 + w (σ 1) * (-W q 0) = 1; rw [s0, s1]; exact hj))
  rcases atoms_cases U hU W w hex with hA | ⟨k, hk1, hrow⟩ |
    ⟨k0, k1, k2, h01, h02, h12, j0, j1, j2, hoff⟩
  · -- all effective atoms are multiples of the comparison row
    by_cases hpair : ∃ i1 i2, i1 ≠ i2 ∧ jw W w i1 ≠ 0 ∧ jw W w i2 ≠ 0
    · obtain ⟨i1, i2, hne, h1, h2⟩ := hpair
      obtain ⟨s1, a1, _⟩ := jw_ne h1
      obtain ⟨s2, a2, _⟩ := jw_ne h2
      by_cases hs : 0 < W i1 0 * W i2 0
      · exact hmerge i1 i2 hne h1 h2 (hA i1 h1) (hA i2 h2) hs
      · have n1 : W i1 0 * W i2 0 < 0 := lt_of_le_of_ne (not_lt.mp hs) (mul_ne_zero a1 a2)
        by_cases hthird : ∃ k, k ≠ i1 ∧ k ≠ i2 ∧ jw W w k ≠ 0
        · obtain ⟨k, hk1, hk2, hk⟩ := hthird
          obtain ⟨_, ak, _⟩ := jw_ne hk
          by_cases hks : 0 < W i1 0 * W k 0
          · exact hmerge i1 k hk1.symm h1 hk (hA i1 h1) (hA k hk) hks
          · refine hmerge i2 k hk2.symm h2 hk (hA i2 h2) (hA k hk) ?_
            have n2 : W i1 0 * W k 0 < 0 :=
              lt_of_le_of_ne (not_lt.mp hks) (mul_ne_zero a1 ak)
            have h3 := mul_pos_of_neg_of_neg n1 n2
            have sq := mul_self_pos.mpr a1
            by_contra hc
            push_neg at hc
            nlinarith [mul_nonneg sq.le (neg_nonneg.mpr hc)]
        · push_neg at hthird
          have hsum := jw_sum U hU W w hex
          have hrest : ∑ k in (Finset.univ.erase i1).erase i2, jw W w k = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            obtain ⟨hk2, hk1'⟩ := Finset.mem_erase.mp hk
            exact hthird k (Finset.mem_erase.mp hk1').1 hk2
          rw [sum_two_rest i1 i2 hne, hrest, jw_eq W w i1 s1, jw_eq W w i2 s2] at hsum
          rcases lt_or_gt_of_ne a1 with hneg | hposi
          · have p2 : 0 < W i2 0 := by
              by_contra hc
              push_neg at hc
              nlinarith [mul_nonneg (neg_nonneg.mpr hneg.le) (neg_nonneg.mpr hc)]
            rw [abs_of_neg hneg, abs_of_pos p2] at hsum
            exact hfin i2 i1 hne.symm p2 hneg (hA i2 h2) (hA i1 h1) (by linarith)
          · have p2 : W i2 0 < 0 := by
              by_contra hc
              push_neg at hc
              nlinarith [mul_nonneg hposi.le hc]
            rw [abs_of_pos hposi, abs_of_neg p2] at hsum
            exact hfin i1 i2 hne hposi p2 (hA i1 h1) (hA i2 h2) (by linarith)
    · push_neg at hpair
      have hsum := jw_sum U hU W w hex
      have hex1 : ∃ i, jw W w i ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_eq_zero (fun k _ => hc k)] at hsum
        norm_num at hsum
      obtain ⟨i, hi⟩ := hex1
      have hi1 : jw W w i = 1 := by
        rw [Finset.sum_eq_single i (fun k _ hk => hpair i k (Ne.symm hk) hi)
          (fun h => absurd (Finset.mem_univ i) h)] at hsum
        exact hsum
      obtain ⟨hs, hα, _⟩ := jw_ne hi
      rw [jw_eq W w i hs] at hi1
      exact unit_atom_any U hU W w hex i (W i 0) hα (hA i hi) hi1
  · -- a unit atom
    obtain ⟨hsum, hα, _⟩ := jw_ne (W := W) (w := w) (k := k) (by rw [hk1]; exact one_ne_zero)
    rw [jw_eq W w k hsum] at hk1
    exact unit_atom_any U hU W w hex k (W k 0) hα hrow hk1
  · -- a switching triple
    obtain ⟨s0, a0, _⟩ := jw_ne (W := W) (w := w) (k := k0) (by rw [j0]; exact one_ne_zero)
    obtain ⟨s1, a1, _⟩ := jw_ne (W := W) (w := w) (k := k1) (by rw [j1]; exact one_ne_zero)
    obtain ⟨s2, a2, _⟩ := jw_ne (W := W) (w := w) (k := k2) (by rw [j2]; norm_num)
    rw [jw_eq W w k0 s0] at j0
    rw [jw_eq W w k1 s1] at j1
    rw [jw_eq W w k2 s2] at j2
    by_cases c12 : 0 < W k1 0 * W k2 0
    · have hsw := conn_switch U W w hex k1 k2 h12 (W k1 0) (W k2 0) c12 j1 j2
        (fun φ hφ => by
          obtain ⟨o0, o1, ho, _, d1, d2⟩ := hoff φ hφ
          exact ⟨o0, o1, ho, d1, d2⟩)
      have hex' := hsw.exact_iff'.mp hex
      refine hsw.trans (unit_atom_any U hU _ _ hex' k1 (W k1 0) a1 ?_ j1)
      rw [update_noteq h12, update_same]
    · by_cases c02 : 0 < W k0 0 * W k2 0
      · have hsw := conn_switch U W w hex k0 k2 h02 (W k0 0) (W k2 0) c02 j0 j2
          (fun φ hφ => by
            obtain ⟨o0, o1, ho, d0, _, d2⟩ := hoff φ hφ
            exact ⟨o1, o0, by rw [mul_comm]; exact ho, d0, by rw [add_comm]; exact d2⟩)
        have hex' := hsw.exact_iff'.mp hex
        refine hsw.trans (unit_atom_any U hU _ _ hex' k0 (W k0 0) a0 ?_ j0)
        rw [update_noteq h02, update_same]
      · exfalso
        have hn12 : W k1 0 * W k2 0 < 0 := lt_of_le_of_ne (not_lt.mp c12) (mul_ne_zero a1 a2)
        have hn02 : W k0 0 * W k2 0 < 0 := lt_of_le_of_ne (not_lt.mp c02) (mul_ne_zero a0 a2)
        obtain ⟨ks, hks⟩ := exists_pos_slope U hU W w hex
        have d0 : k0 ≠ ks := by
          intro h
          rw [← h] at hks
          linarith
        have d1 : k1 ≠ ks := by
          intro h
          rw [← h] at hks
          linarith
        have d2 : k2 ≠ ks := by
          intro h
          rw [← h] at hks
          linarith
        obtain ⟨E0, E1⟩ := exact_single U W w hex
        rw [sum_four_distinct k0 k1 k2 ks h01 h02 d0 h12 d1 d2] at E0 E1
        have e0 : W k0 1 = -W k0 0 := by linarith
        have e1 : W k1 1 = -W k1 0 := by linarith
        have e2 : W k2 1 = -W k2 0 := by linarith
        rw [e0, e1, e2] at E1
        rcases lt_or_gt_of_ne a2 with h2n | h2p
        · have p0 : 0 < W k0 0 := by
            by_contra hc
            push_neg at hc
            nlinarith [mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr h2n.le)]
          have p1 : 0 < W k1 0 := by
            by_contra hc
            push_neg at hc
            nlinarith [mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr h2n.le)]
          rw [abs_of_pos p0] at j0
          rw [abs_of_pos p1] at j1
          rw [abs_of_neg h2n] at j2
          rw [relu_of_nonneg p0.le, relu_of_nonneg p1.le, relu_of_nonpos h2n.le] at E0
          rw [relu_of_nonpos (by linarith : -W k0 0 ≤ 0),
            relu_of_nonpos (by linarith : -W k1 0 ≤ 0),
            relu_of_nonneg (by linarith : 0 ≤ -W k2 0)] at E1
          exact no_single (w ks) (relu (W ks 1)) (relu (W ks 0)) (relu_nonneg _)
            (relu_nonneg _) (by linarith) (by linarith)
        · have p0 : W k0 0 < 0 := by
            by_contra hc
            push_neg at hc
            nlinarith [mul_nonneg hc h2p.le]
          have p1 : W k1 0 < 0 := by
            by_contra hc
            push_neg at hc
            nlinarith [mul_nonneg hc h2p.le]
          rw [abs_of_neg p0] at j0
          rw [abs_of_neg p1] at j1
          rw [abs_of_pos h2p] at j2
          rw [relu_of_nonpos p0.le, relu_of_nonpos p1.le, relu_of_nonneg h2p.le] at E0
          rw [relu_of_nonneg (by linarith : 0 ≤ -W k0 0),
            relu_of_nonneg (by linarith : 0 ≤ -W k1 0),
            relu_of_nonpos (by linarith : -W k2 0 ≤ 0)] at E1
          exact no_single (w ks) (relu (W ks 0)) (relu (W ks 1)) (relu_nonneg _)
            (relu_nonneg _) (by linarith) (by linarith)

/-- **Fixed-code connectivity.** Every exact configuration is connected to `Epos U`. -/
theorem conn_Epos (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (W : Fin 4 → Feat)
    (w : Fin 4 → ℝ) (hex : ExactK U W w) : Conn U (W, w) (Epos U) :=
  main_aux U hU _ W w hex rfl

#print axioms conn_Epos
end MaxCaterpillar.Fiber.C64
