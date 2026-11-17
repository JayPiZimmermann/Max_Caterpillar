import research.sN.wip_counts.twogate73.roots.TR4

/-! # Helpers for the triangle case with four invariant rows

* `fourth_elem`, `sum_four_rows` : bookkeeping for exactly four invariant rows.
* `two_lin` : two parallel hinges whose weights cancel in absolute value add up to a linear
  function.
* `linear_false` : the comparison intercept cannot be linear when `{a,b}`, `{a,c}` are free.
* `single_hinge_false` : nor can it be `L·x + w σ(X·x)` when `{a,b}`, `{a,c}`, `{a,d}` are free.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma fourth_elem {α : Type*} [DecidableEq α] {Z : Finset α} (hz : Z.card = 4) {x1 x2 x3 : α}
    (m1 : x1 ∈ Z) (m2 : x2 ∈ Z) (m3 : x3 ∈ Z) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) :
    ∃ x4, x4 ∈ Z ∧ x4 ≠ x1 ∧ x4 ≠ x2 ∧ x4 ≠ x3 ∧
      ∀ y ∈ Z, y = x1 ∨ y = x2 ∨ y = x3 ∨ y = x4 := by
  have m2' : x2 ∈ Z.erase x1 := Finset.mem_erase.2 ⟨h12.symm, m2⟩
  have m3' : x3 ∈ (Z.erase x1).erase x2 :=
    Finset.mem_erase.2 ⟨h23.symm, Finset.mem_erase.2 ⟨h13.symm, m3⟩⟩
  have hc : (((Z.erase x1).erase x2).erase x3).card = 1 := by
    rw [Finset.card_erase_of_mem m3', Finset.card_erase_of_mem m2',
      Finset.card_erase_of_mem m1, hz]
  obtain ⟨x4, hx4⟩ := Finset.card_eq_one.1 hc
  have hm : x4 ∈ ((Z.erase x1).erase x2).erase x3 := by
    rw [hx4]; exact Finset.mem_singleton_self _
  simp only [Finset.mem_erase] at hm
  obtain ⟨h43, h42, h41, m4⟩ := hm
  refine ⟨x4, m4, h41, h42, h43, fun y hy => ?_⟩
  by_cases e1 : y = x1
  · exact Or.inl e1
  by_cases e2 : y = x2
  · exact Or.inr (Or.inl e2)
  by_cases e3 : y = x3
  · exact Or.inr (Or.inr (Or.inl e3))
  right; right; right
  have hy' : y ∈ ((Z.erase x1).erase x2).erase x3 := by
    simp only [Finset.mem_erase]
    exact ⟨e3, e2, e1, hy⟩
  rw [hx4] at hy'
  exact Finset.mem_singleton.1 hy'

lemma sum_four_rows (net : ZNet 4 h₁ h₂) (f : Fin h₁ → ℝ) (Y1 Y2 Y3 X : Fin h₁)
    (h12 : Y1 ≠ Y2) (h13 : Y1 ≠ Y3) (h1X : Y1 ≠ X) (h23 : Y2 ≠ Y3) (h2X : Y2 ≠ X)
    (h3X : Y3 ≠ X) (hall : ∀ j, net.s j = 0 → j = Y1 ∨ j = Y2 ∨ j = Y3 ∨ j = X)
    (hf : ∀ j, net.s j ≠ 0 → f j = 0) :
    ∑ j, f j = f Y1 + f Y2 + f Y3 + f X := by
  classical
  have e := Finset.sum_subset (Finset.subset_univ ({Y1, Y2, Y3, X} : Finset (Fin h₁)))
    (f := f) (fun j _ hj => by
      apply hf
      intro hs
      apply hj
      rcases hall j hs with rfl | rfl | rfl | rfl <;> simp)
  rw [← e, Finset.sum_insert (by simp [h12, h13, h1X]), Finset.sum_insert (by simp [h23, h2X]),
    Finset.sum_pair h3X]
  ring

lemma two_lin (w1 w2 α β u : ℝ) (h : w1 * |α| + w2 * |β| = 0) :
    w1 * relu (α * u) + w2 * relu (β * u) = (w1 * relu α + w2 * relu β) * u := by
  rw [relu_mul_expand, relu_mul_expand]
  linear_combination relu (-u) * h

lemma relu_add_eq_nonneg {p q : ℝ} (h : relu p + relu q = relu (p + q)) : 0 ≤ p * q := by
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq
  · exact mul_nonneg hp hq
  · rw [relu_of_nonneg hp, relu_of_nonpos hq] at h
    rcases le_total 0 (p + q) with hpq | hpq
    · rw [relu_of_nonneg hpq] at h
      have : q = 0 := by linarith
      rw [this, mul_zero]
    · rw [relu_of_nonpos hpq] at h
      have : p = 0 := by linarith
      rw [this, zero_mul]
  · rw [relu_of_nonpos hp, relu_of_nonneg hq] at h
    rcases le_total 0 (p + q) with hpq | hpq
    · rw [relu_of_nonneg hpq] at h
      have : p = 0 := by linarith
      rw [this, zero_mul]
    · rw [relu_of_nonpos hpq] at h
      have : q = 0 := by linarith
      rw [this, mul_zero]
  · exact mul_nonneg_of_nonpos_of_nonpos hp hq

/-- **A linear comparison intercept is impossible.** -/
theorem linear_false (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d)
    (L : Point 4) (hL : ∑ i, L i = 0) (hF : ∀ x, net.Gp k0 x = lin L x) : False := by
  have ec : L c = 0 := by
    have e := wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab ((-1 : ℝ) • unitVec c)
      (by simp [unitVec_apply, hac, hbc])
      (by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hac]
        split_ifs <;> norm_num)
    rw [hF, lin_neg_unit] at e
    linarith
  have ed : L d = 0 := by
    have e := wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab ((-1 : ℝ) • unitVec d)
      (by simp [unitVec_apply, had, hbd])
      (by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg had]
        split_ifs <;> norm_num)
    rw [hF, lin_neg_unit] at e
    linarith
  have eb : L b = 0 := by
    have e := wedge_zero net h k0 hk0 a c b d hac hab had hbc.symm hcd fac
      ((-1 : ℝ) • unitVec b)
      (by simp [unitVec_apply, hab, hbc.symm])
      (by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab]
        split_ifs <;> norm_num)
    rw [hF, lin_neg_unit] at e
    linarith
  have ea : L a = 0 := by
    have := sum_four' L a b c d hab hac had hbc hbd hcd hcov
    linarith
  refine omit_affine net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab
    (by rw [hF, lin_neg_unit, ea, neg_zero]) 0 fun x t => ?_
  rw [hF, hF, lin_add_right, lin_smul_right, lin_unitVec, ea]

/-- **A single hinge is impossible.** -/
theorem single_hinge_false (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fad : FreePair net a d b c)
    (L X : Point 4) (w : ℝ) (hL : ∑ i, L i = 0) (hX : ∑ i, X i = 0)
    (hXcd : ¬ (X c = 0 ∧ X d = 0))
    (hF : ∀ x, net.Gp k0 x = lin L x + w * relu (lin X x))
    (hgen : ∀ j, net.s j = 0 →
      lin (net.A j) ((-1 : ℝ) • unitVec c + (-1 : ℝ) • unitVec d) ≠ 0 ∨
        net.A j a = net.A j b ∨ net.A j = X) : False := by
  have hr0 : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl
  have pab : ∀ y : Point 4, y a = 0 → y b = 0 → (∀ i, y i ≤ 0) → net.Gp k0 y = 0 := by
    intro y ha hb hle
    exact wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab y (ha.trans hb.symm)
      (fun i => by rw [ha]; exact hle i)
  have pac : ∀ y : Point 4, y a = 0 → y c = 0 → (∀ i, y i ≤ 0) → net.Gp k0 y = 0 := by
    intro y ha hc hle
    exact wedge_zero net h k0 hk0 a c b d hac hab had hbc.symm hcd fac y (ha.trans hc.symm)
      (fun i => by rw [ha]; exact hle i)
  have pad : ∀ y : Point 4, y a = 0 → y d = 0 → (∀ i, y i ≤ 0) → net.Gp k0 y = 0 := by
    intro y ha hd hle
    exact wedge_zero net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm fad y (ha.trans hd.symm)
      (fun i => by rw [ha]; exact hle i)
  have u1 : ∀ x i, ((-1 : ℝ) • unitVec x : Point 4) i ≤ 0 := by
    intro x i
    simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply]
    split_ifs <;> norm_num
  have u2 : ∀ x y i, ((-1 : ℝ) • unitVec x + (-1 : ℝ) • unitVec y : Point 4) i ≤ 0 := by
    intro x y i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec_apply]
    split_ifs <;> norm_num
  have v1 : ∀ x i, x ≠ i → ((-1 : ℝ) • unitVec x : Point 4) i = 0 := by
    intro x i hxi
    simp [unitVec_apply, Ne.symm hxi]
  have v2 : ∀ x y i, x ≠ i → y ≠ i →
      ((-1 : ℝ) • unitVec x + (-1 : ℝ) • unitVec y : Point 4) i = 0 := by
    intro x y i hxi hyi
    simp [unitVec_apply, Ne.symm hxi, Ne.symm hyi]
  have l2 : ∀ (M : Point 4) (x y : Fin 4),
      lin M ((-1 : ℝ) • unitVec x + (-1 : ℝ) • unitVec y) = -M x - M y := by
    intro M x y
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    ring
  have E1 := pab _ (v1 c a hac.symm) (v1 c b hbc.symm) (u1 c)
  have E2 := pab _ (v1 d a had.symm) (v1 d b hbd.symm) (u1 d)
  have E3 := pab _ (v2 c d a hac.symm had.symm) (v2 c d b hbc.symm hbd.symm) (u2 c d)
  have E4 := pac _ (v1 b a hab.symm) (v1 b c hbc) (u1 b)
  have E5 := pac _ (v2 b d a hab.symm had.symm) (v2 b d c hbc hcd.symm) (u2 b d)
  have E6 := pad _ (v2 b c a hab.symm hac.symm) (v2 b c d hbd hcd) (u2 b c)
  rw [hF, lin_neg_unit, lin_neg_unit] at E1 E2 E4
  rw [hF, l2, l2] at E3 E5 E6
  have hLs := sum_four' L a b c d hab hac had hbc hbd hcd hcov
  have hXs := sum_four' X a b c d hab hac had hbc hbd hcd hcov
  by_cases hw : w = 0
  · refine linear_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac L hL
      fun x => ?_
    rw [hF, hw, zero_mul, add_zero]
  -- pairwise sign conditions
  have scd : 0 ≤ (-X c) * (-X d) := by
    apply relu_add_eq_nonneg
    have : w * (relu (-X c) + relu (-X d) - relu (-X c + -X d)) = 0 := by
      have e3 : -L c - L d + w * relu (-X c - X d) = 0 := E3
      have e3' : relu (-X c + -X d) = relu (-X c - X d) := by ring_nf
      rw [e3']
      linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hw
    · linarith
  have sbd : 0 ≤ (-X b) * (-X d) := by
    apply relu_add_eq_nonneg
    have : w * (relu (-X b) + relu (-X d) - relu (-X b + -X d)) = 0 := by
      have e5 : -L b - L d + w * relu (-X b - X d) = 0 := E5
      have e5' : relu (-X b + -X d) = relu (-X b - X d) := by ring_nf
      rw [e5']
      linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hw
    · linarith
  have sbc : 0 ≤ (-X b) * (-X c) := by
    apply relu_add_eq_nonneg
    have : w * (relu (-X b) + relu (-X c) - relu (-X b + -X c)) = 0 := by
      have e6 : -L b - L c + w * relu (-X b - X c) = 0 := E6
      have e6' : relu (-X b + -X c) = relu (-X b - X c) := by ring_nf
      rw [e6']
      linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hw
    · linarith
  -- all of `X b, X c, X d` have one weak sign
  have hsign : (0 ≤ X b ∧ 0 ≤ X c ∧ 0 ≤ X d) ∨ (X b ≤ 0 ∧ X c ≤ 0 ∧ X d ≤ 0) := by
    rcases lt_trichotomy (X b) 0 with hb | hb | hb
    · right
      refine ⟨hb.le, ?_, ?_⟩ <;> nlinarith
    · rcases le_total 0 (X c) with hc | hc
      · rcases le_total 0 (X d) with hd | hd
        · exact Or.inl ⟨hb.ge, hc, hd⟩
        · have : X c = 0 ∨ X d = 0 := by
            by_contra hh
            push_neg at hh
            have h1 : 0 < X c := lt_of_le_of_ne hc (Ne.symm hh.1)
            have h2 : X d < 0 := lt_of_le_of_ne hd hh.2
            nlinarith
          rcases this with h0 | h0
          · exact Or.inr ⟨hb.le, h0.le, hd⟩
          · exact Or.inl ⟨hb.ge, hc, h0.ge⟩
      · rcases le_total 0 (X d) with hd | hd
        · have : X c = 0 ∨ X d = 0 := by
            by_contra hh
            push_neg at hh
            have h1 : X c < 0 := lt_of_le_of_ne hc hh.1
            have h2 : 0 < X d := lt_of_le_of_ne hd (Ne.symm hh.2)
            nlinarith
          rcases this with h0 | h0
          · exact Or.inl ⟨hb.ge, h0.ge, hd⟩
          · exact Or.inr ⟨hb.le, hc, h0.le⟩
        · exact Or.inr ⟨hb.le, hc, hd⟩
    · left
      refine ⟨hb.le, ?_, ?_⟩ <;> nlinarith
  -- the crease point `q = -e_c - e_d`
  set q : Point 4 := (-1 : ℝ) • unitVec c + (-1 : ℝ) • unitVec d with hqdef
  have hqa : q a = 0 := v2 c d a hac.symm had.symm
  have hqb : q b = 0 := v2 c d b hbc.symm hbd.symm
  have hXq : lin X q ≠ 0 := by
    rw [l2]
    intro h0
    apply hXcd
    rcases hsign with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hg : ∀ j, net.s j = 0 → lin (net.A j) q ≠ 0 ∨ net.A j a = net.A j b := by
    intro j hs
    rcases hgen j hs with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · left
      rw [h1]
      exact hXq
  obtain ⟨-, -, -, ε0, hε0, hne⟩ := crease_point net h k0 hk0 a b hab q (hqa.trans hqb.symm)
    (fun i => by rw [hqa]; exact u2 c d i) hg
  have hpos : 0 < |lin X q| := abs_pos.2 hXq
  set ε : ℝ := min ε0 (|lin X q| / (|X a - X b| + 1)) with hεdef
  have hεpos : 0 < ε := lt_min hε0 (div_pos hpos (by positivity))
  have hεle : ε ≤ ε0 := min_le_left _ _
  have hεsmall : ε * |X a - X b| < |lin X q| := by
    have h1 : ε ≤ |lin X q| / (|X a - X b| + 1) := min_le_right _ _
    have h2 : ε * (|X a - X b| + 1) ≤ |lin X q| := (le_div_iff (by positivity)).1 h1
    nlinarith
  apply hne ε hεpos hεle
  have hlinX : lin X (q + ε • (unitVec a - unitVec b)) = lin X q + ε * (X a - X b) := by
    rw [lin_add_right, lin_smul_right, lin_sub_right, lin_unitVec, lin_unitVec]
  have hlinL : lin L (q + ε • (unitVec a - unitVec b)) = lin L q + ε * (L a - L b) := by
    rw [lin_add_right, lin_smul_right, lin_sub_right, lin_unitVec, lin_unitVec]
  have habs : |ε * (X a - X b)| < |lin X q| := by
    rw [abs_mul, abs_of_pos hεpos]
    exact hεsmall
  rw [hF, hlinX, hlinL]
  rcases hsign with ⟨hb, hc, hd⟩ | ⟨hb, hc, hd⟩
  · -- `L = 0`, `X q < 0`
    have eLc : L c = 0 := by
      rw [relu_of_nonpos (by linarith : -X c ≤ 0)] at E1
      linarith
    have eLd : L d = 0 := by
      rw [relu_of_nonpos (by linarith : -X d ≤ 0)] at E2
      linarith
    have eLb : L b = 0 := by
      rw [relu_of_nonpos (by linarith : -X b ≤ 0)] at E4
      linarith
    have eLa : L a = 0 := by linarith
    have hXqneg : lin X q < 0 := by
      have : lin X q ≤ 0 := by rw [l2]; linarith
      exact lt_of_le_of_ne this hXq
    rw [abs_of_neg hXqneg] at habs
    have : lin X q + ε * (X a - X b) ≤ 0 := by
      have := le_abs_self (ε * (X a - X b))
      linarith
    rw [relu_of_nonpos this, l2, eLa, eLb, eLc, eLd]
    ring
  · -- `L = -w X`, `X q > 0`
    have eLc : L c = -w * X c := by
      rw [relu_of_nonneg (by linarith : 0 ≤ -X c)] at E1
      linarith
    have eLd : L d = -w * X d := by
      rw [relu_of_nonneg (by linarith : 0 ≤ -X d)] at E2
      linarith
    have eLb : L b = -w * X b := by
      rw [relu_of_nonneg (by linarith : 0 ≤ -X b)] at E4
      linarith
    have hLs' : L a + L b + L c + L d = 0 := by rw [← hLs]; exact hL
    have hXs' : X a + X b + X c + X d = 0 := by rw [← hXs]; exact hX
    have eLa : L a = -w * X a := by
      linear_combination hLs' - eLb - eLc - eLd + w * hXs'
    have hXqpos : 0 < lin X q := by
      have : 0 ≤ lin X q := by rw [l2]; linarith
      exact lt_of_le_of_ne this (Ne.symm hXq)
    rw [abs_of_pos hXqpos] at habs
    have hge : 0 ≤ lin X q + ε * (X a - X b) := by
      have := (abs_le.1 (le_refl |ε * (X a - X b)|)).1
      linarith
    rw [relu_of_nonneg hge, l2, l2, eLa, eLb, eLc, eLd]
    ring

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
