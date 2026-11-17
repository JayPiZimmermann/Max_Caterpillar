import research.sN.wip_counts.z5.OG0

/-! # z5 / OG1: the odd-part vector of a one-gate identity is `±(e_p + e_q - e_r - e_s)`

* `pair_cond` : if two entries `L c`, `L d` of the odd-part vector have opposite signs, the
  other two entries sum to zero (the kernel of `L` meets the open tie wedge `C_ab` only at its
  midpoint).
* `matching_ov` : `L = α (e_p + e_q - e_r - e_s)` for a perfect matching, with `α = ±1`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier

variable {h : ℕ}

lemma cover4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d := by decide

lemma compl2 : ∀ i j : Fin 4, i ≠ j →
    ∃ a b : Fin 4, i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ a ≠ b := by decide

lemma univ4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by decide

lemma sum4' (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (f : Fin 4 → ℝ) : ∑ i, f i = f a + f b + f c + f d := by
  have h1 : a ∉ ({b, c, d} : Finset (Fin 4)) := by simp [hab, hac, had]
  have h2 : b ∉ ({c, d} : Finset (Fin 4)) := by simp [hbc, hbd]
  rw [univ4 a b c d hab hac had hbc hbd hcd, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_pair hcd]
  ring

/-- The point with coordinates `va, vb, vc, vd` at `a, b, c, d`. -/
def pt (a b c : Fin 4) (va vb vc vd : ℝ) : Point 4 :=
  fun k => if k = a then va else if k = b then vb else if k = c then vc else vd

section Pt

variable (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
  (hbd : b ≠ d) (hcd : c ≠ d)

lemma pt_a (va vb vc vd : ℝ) : pt a b c va vb vc vd a = va := by simp [pt]
lemma pt_b (va vb vc vd : ℝ) : pt a b c va vb vc vd b = vb := by simp [pt, hab.symm]
lemma pt_c (va vb vc vd : ℝ) : pt a b c va vb vc vd c = vc := by
  simp [pt, hac.symm, hbc.symm]
lemma pt_d (va vb vc vd : ℝ) : pt a b c va vb vc vd d = vd := by
  simp [pt, had.symm, hbd.symm, hcd.symm]

lemma lin_pt (L : Point 4) (va vb vc vd : ℝ) :
    lin L (pt a b c va vb vc vd) = L a * va + L b * vb + L c * vc + L d * vd := by
  unfold lin
  rw [sum4' a b c d hab hac had hbc hbd hcd, pt_a, pt_b a b c hab, pt_c a b c hac hbc,
    pt_d a b c d had hbd hcd]

lemma neg_pt (va vb vc vd : ℝ) :
    -pt a b c va vb vc vd = pt a b c (-va) (-vb) (-vc) (-vd) := by
  funext k
  simp only [Pi.neg_apply, pt]
  split_ifs <;> rfl

/-- The maximum of a point whose `a`- and `b`-coordinates dominate. -/
lemma max_pt (va vb vc vd : ℝ) (h3 : vc ≤ max va vb) (h4 : vd ≤ max va vb) :
    Maximum 4 (pt a b c va vb vc vd) = max va vb := by
  refine le_antisymm ((Maximum_le_iff _ _).2 fun k => ?_) (max_le ?_ ?_)
  · rcases cover4 a b c d hab hac had hbc hbd hcd k with rfl | rfl | rfl | rfl
    · rw [pt_a]; exact le_max_left _ _
    · rw [pt_b _ _ _ hab]; exact le_max_right _ _
    · rw [pt_c _ _ _ hac hbc]; exact h3
    · rw [pt_d _ _ _ _ had hbd hcd]; exact h4
  · have := le_Maximum (pt a b c va vb vc vd) a
    rwa [pt_a] at this
  · have := le_Maximum (pt a b c va vb vc vd) b
    rwa [pt_b _ _ _ hab] at this

/-- The maximum of a point whose `c`- and `d`-coordinates dominate. -/
lemma max_pt' (va vb vc vd : ℝ) (h1 : va ≤ max vc vd) (h2 : vb ≤ max vc vd) :
    Maximum 4 (pt a b c va vb vc vd) = max vc vd := by
  refine le_antisymm ((Maximum_le_iff _ _).2 fun k => ?_) (max_le ?_ ?_)
  · rcases cover4 a b c d hab hac had hbc hbd hcd k with rfl | rfl | rfl | rfl
    · rw [pt_a]; exact h1
    · rw [pt_b _ _ _ hab]; exact h2
    · rw [pt_c _ _ _ hac hbc]; exact le_max_left _ _
    · rw [pt_d _ _ _ _ had hbd hcd]; exact le_max_right _ _
  · have := le_Maximum (pt a b c va vb vc vd) c
    rwa [pt_c _ _ _ hac hbc] at this
  · have := le_Maximum (pt a b c va vb vc vd) d
    rwa [pt_d _ _ _ _ had hbd hcd] at this

end Pt

lemma max_add_max_neg (p q : ℝ) (h : max p q + max (-p) (-q) = 0) : p = q := by
  have h1 := le_max_left p q
  have h2 := le_max_right p q
  have h3 := le_max_left (-p) (-q)
  have h4 := le_max_right (-p) (-q)
  linarith

/-- The core of `pair_cond`, with `L c > 0 > L d`. -/
theorem pair_cond_pos {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hc : 0 < ov A W c) (hd : ov A W d < 0) : ov A W a + ov A W b = 0 := by
  obtain ⟨L, hL⟩ : ∃ L, ov A W = L := ⟨_, rfl⟩
  rw [hL] at hc hd
  rw [hL]
  obtain ⟨la, hla⟩ : ∃ la, la = -L d := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = L c := ⟨_, rfl⟩
  have hla0 : 0 < la := by rw [hla]; linarith
  have hmu0 : 0 < mu := by rw [hmu]; exact hc
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = min la mu := ⟨_, rfl⟩
  have hm0p : 0 < m0 := by rw [hm0]; exact lt_min hla0 hmu0
  have hm0la : m0 ≤ la := by rw [hm0]; exact min_le_left _ _
  have hm0mu : m0 ≤ mu := by rw [hm0]; exact min_le_right _ _
  obtain ⟨B, hB⟩ : ∃ B, B = |L a| + |L b| + 1 := ⟨_, rfl⟩
  have hBp : 0 < B := by rw [hB]; linarith [abs_nonneg (L a), abs_nonneg (L b)]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = m0 / (2 * B) := ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; exact div_pos hm0p (by linarith)
  have hεB : ε * B = m0 / 2 := by rw [hε]; field_simp; ring
  have hBa : |L a| ≤ B := by rw [hB]; linarith [abs_nonneg (L b)]
  have hBb : |L b| ≤ B := by rw [hB]; linarith [abs_nonneg (L a)]
  have ba1 : ε * L a ≤ m0 / 2 :=
    calc ε * L a ≤ ε * |L a| := mul_le_mul_of_nonneg_left (le_abs_self _) hεp.le
      _ ≤ ε * B := mul_le_mul_of_nonneg_left hBa hεp.le
      _ = m0 / 2 := hεB
  have ba2 : -(m0 / 2) ≤ ε * L a := by
    have i1 : -(ε * |L a|) ≤ ε * L a := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le_self (L a)) hεp.le
      rwa [mul_neg] at this
    have i2 : ε * |L a| ≤ ε * B := mul_le_mul_of_nonneg_left hBa hεp.le
    linarith
  have bb1 : ε * L b ≤ m0 / 2 :=
    calc ε * L b ≤ ε * |L b| := mul_le_mul_of_nonneg_left (le_abs_self _) hεp.le
      _ ≤ ε * B := mul_le_mul_of_nonneg_left hBb hεp.le
      _ = m0 / 2 := hεB
  have bb2 : -(m0 / 2) ≤ ε * L b := by
    have i1 : -(ε * |L b|) ≤ ε * L b := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le_self (L b)) hεp.le
      rwa [mul_neg] at this
    have i2 : ε * |L b| ≤ ε * B := mul_le_mul_of_nonneg_left hBb hεp.le
    linarith
  -- the three points of the kernel
  have k0 := kernel_identity hid (pt a b c 0 0 (-la) (-mu)) (by
    rw [hL, lin_pt a b c d hab hac had hbc hbd hcd, hla, hmu]; ring)
  have k1 := kernel_identity hid (pt a b c (ε * L b) (-(ε * L a)) (-la) (-mu)) (by
    rw [hL, lin_pt a b c d hab hac had hbc hbd hcd, hla, hmu]; ring)
  have k2 := kernel_identity hid (pt a b c (-(ε * L b)) (ε * L a) (-la) (-mu)) (by
    rw [hL, lin_pt a b c d hab hac had hbc hbd hcd, hla, hmu]; ring)
  rw [lin_pt a b c d hab hac had hbc hbd hcd] at k0 k1 k2
  rw [neg_pt a b c] at k0 k1 k2
  simp only [neg_neg, neg_zero] at k0 k1 k2
  rw [max_pt a b c d hab hac had hbc hbd hcd _ _ _ _ (by rw [max_self]; linarith)
      (by rw [max_self]; linarith),
    max_pt' a b c d hab hac had hbc hbd hcd _ _ _ _ (le_trans hla0.le (le_max_left _ _))
      (le_trans hla0.le (le_max_left _ _))] at k0
  rw [max_pt a b c d hab hac had hbc hbd hcd _ _ _ _
      (le_trans (by linarith) (le_max_left _ _)) (le_trans (by linarith) (le_max_left _ _)),
    max_pt' a b c d hab hac had hbc hbd hcd _ _ _ _
      (le_trans (by linarith) (le_max_left _ _)) (le_trans (by linarith) (le_max_left _ _))]
    at k1
  rw [max_pt a b c d hab hac had hbc hbd hcd _ _ _ _
      (le_trans (by linarith) (le_max_right _ _)) (le_trans (by linarith) (le_max_right _ _)),
    max_pt' a b c d hab hac had hbc hbd hcd _ _ _ _
      (le_trans (by linarith) (le_max_left _ _)) (le_trans (by linarith) (le_max_left _ _))]
    at k2
  have key : max (ε * L b) (-(ε * L a)) + max (-(ε * L b)) (ε * L a) = 0 := by
    rw [max_self] at k0
    linarith
  have e := max_add_max_neg (ε * L b) (-(ε * L a)) (by rw [neg_neg]; exact key)
  have : ε * (L a + L b) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hεp.ne'
  · exact h0

/-- **Pair condition.** -/
theorem pair_cond {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hneg : ov A W c * ov A W d < 0) : ov A W a + ov A W b = 0 := by
  have hc0 : ov A W c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hneg
    exact lt_irrefl 0 hneg
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · have hd : 0 < ov A W d := by
      by_contra hd
      push_neg at hd
      have := mul_nonneg_of_nonpos_of_nonpos hc.le hd
      linarith
    exact pair_cond_pos hid a b d c hab had hac hbd hbc hcd.symm hd hc
  · have hd : ov A W d < 0 := by
      by_contra hd
      push_neg at hd
      have := mul_nonneg hc.le hd
      linarith
    exact pair_cond_pos hid a b c d hab hac had hbc hbd hcd hc hd

lemma max_unit (i : Fin 4) : Maximum 4 (unitVec i) = 1 := by
  refine Maximum_eq_of _ 1 i (by simp [unitVec]) fun k => ?_
  simp only [unitVec]
  split_ifs <;> norm_num

lemma exists_ne4 : ∀ i : Fin 4, ∃ k : Fin 4, k ≠ i := by decide

lemma max_neg_unit (i : Fin 4) : Maximum 4 (-unitVec i) = 0 := by
  obtain ⟨k, hk⟩ := exists_ne4 i
  refine Maximum_eq_of _ 0 k (by simp [unitVec, hk]) fun j => ?_
  simp only [Pi.neg_apply, unitVec]
  split_ifs <;> norm_num

lemma max_unit2 (i j : Fin 4) (hij : i ≠ j) : Maximum 4 (unitVec i + unitVec j) = 1 := by
  refine Maximum_eq_of _ 1 i (by simp [unitVec, hij]) fun k => ?_
  simp only [Pi.add_apply, unitVec]
  by_cases h1 : k = i
  · subst h1; simp [hij]
  · by_cases h2 : k = j
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma max_neg_unit2 (i j : Fin 4) (hij : i ≠ j) : Maximum 4 (-(unitVec i + unitVec j)) = 0 := by
  obtain ⟨a, b, h1, h2, h3, h4, -⟩ := compl2 i j hij
  refine Maximum_eq_of _ 0 a (by simp [unitVec, Ne.symm h1, Ne.symm h3]) fun k => ?_
  simp only [Pi.neg_apply, Pi.add_apply, unitVec]
  split_ifs <;> norm_num

/-- Two coordinates of the kernel cannot both be unit directions. -/
theorem not_two_kernel {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (k l : Fin 4) (hkl : k ≠ l) (hk : ov A W k = 0)
    (hl : ov A W l = 0) : False := by
  have e1 := kernel_identity hid (unitVec k) (by rw [lin_unitVec]; exact hk)
  have e2 := kernel_identity hid (unitVec l) (by rw [lin_unitVec]; exact hl)
  have e3 := kernel_identity hid (unitVec k + unitVec l)
    (by rw [lin_add_right, lin_unitVec, lin_unitVec, hk, hl]; ring)
  rw [max_unit, max_neg_unit, lin_unitVec] at e1 e2
  rw [max_unit2 k l hkl, max_neg_unit2 k l hkl, lin_add_right, lin_unitVec, lin_unitVec] at e3
  linarith

lemma sum_ov (A : Fin h → Point 4) (W : Fin h → ℝ)
    (hW : ∀ j, W j ≠ 0 → ∑ i, A j i = 0) : ∑ i, ov A W i = 0 := by
  unfold ov
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum]
  by_cases hj : W j = 0
  · rw [hj, zero_mul]
  · rw [hW j hj, mul_zero]

/-- The shallow odd-part vector at a unit vector. -/
theorem mv_unit {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (i : Fin 4) : mv A V c0 i = 1 - relu (ov A W i) := by
  have e := odd_identity hid (unitVec i)
  rw [max_unit, max_neg_unit, hs_unit hid, lin_unitVec, lin_unitVec, sub_self,
    relu_of_nonpos le_rfl] at e
  linarith

/-- **The odd-part vector of a one-gate identity.** -/
theorem matching_ov {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (hW : ∀ j, W j ≠ 0 → ∑ i, A j i = 0) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ov A W p = 1 ∧ ov A W q = 1 ∧ ov A W r = -1 ∧ ov A W s = -1 := by
  classical
  have hsum := sum4' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (ov A W)
  rw [sum_ov A W hW] at hsum
  -- a positive and a negative entry
  have hpos : ∃ i, 0 < ov A W i := by
    by_contra hno
    push_neg at hno
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    have h3 := hno 3
    exact not_two_kernel hid 0 1 (by decide) (by linarith) (by linarith)
  have hneg : ∃ j, ov A W j < 0 := by
    by_contra hno
    push_neg at hno
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    have h3 := hno 3
    exact not_two_kernel hid 0 1 (by decide) (by linarith) (by linarith)
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hij : i ≠ j := fun e => by rw [e] at hi; linarith
  obtain ⟨a, b, h1, h2, h3, h4, hab⟩ := compl2 i j hij
  have hsum4 := sum4' i j a b hij h1 h2 h3 h4 hab (ov A W)
  rw [sum_ov A W hW] at hsum4
  have pc := pair_cond hid a b i j hab (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) hij
    (mul_neg_of_pos_of_neg hi hj)
  have hji : ov A W j = -ov A W i := by linarith
  have hα : relu (ov A W i) + relu (-ov A W i) = 1 := by
    have e := kernel_identity hid (unitVec i + unitVec j)
      (by rw [lin_add_right, lin_unitVec, lin_unitVec, hji]; ring)
    rw [max_unit2 i j hij, max_neg_unit2 i j hij, lin_add_right, lin_unitVec, lin_unitVec,
      mv_unit hid, mv_unit hid, hji] at e
    linarith
  have hone : ov A W i = 1 := by
    rw [relu_of_nonneg hi.le, relu_of_nonpos (by linarith)] at hα
    linarith
  -- the entry at `a`
  rcases lt_trichotomy (ov A W a) 0 with ha | ha | ha
  · have pc2 := pair_cond hid j b i a h4 hij.symm h3 (Ne.symm h2) hab.symm h1
      (mul_neg_of_pos_of_neg hi ha)
    -- matching `{i, b} | {j, a}`
    have hb : ov A W b = 1 := by linarith
    have ha' : ov A W a = -1 := by linarith
    exact ⟨i, b, j, a, h2, hij, h1, Ne.symm h4, hab.symm, h3, hone, hb,
      by rw [hji, hone], ha'⟩
  · exact absurd (not_two_kernel hid a b hab ha (by linarith)) id
  · have pc2 := pair_cond hid i b a j h2 h1 hij (Ne.symm hab) (Ne.symm h4) (Ne.symm h3)
      (mul_neg_of_pos_of_neg ha hj)
    -- matching `{i, a} | {j, b}`
    have hb : ov A W b = -1 := by linarith
    have ha' : ov A W a = 1 := by linarith
    exact ⟨i, a, j, b, h1, hij, h2, Ne.symm h3, hab, h4, hone, ha',
      by rw [hji, hone], hb⟩

end MaxCaterpillar.Fiber.WipZ5
