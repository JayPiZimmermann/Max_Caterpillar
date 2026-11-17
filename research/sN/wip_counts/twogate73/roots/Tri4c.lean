import research.sN.wip_counts.twogate73.roots.Tri4b

/-! # The triangle configuration: the fourth row through one or two wedge centers -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma coord_sm (x i : Fin 4) (t : ℝ) : ((t • unitVec x : Point 4) i) = if i = x then t else 0 := by
  simp [unitVec_apply]

lemma lin_unitVec_left (i : Fin 4) (x : Point 4) : lin (unitVec i) x = x i := by
  simp [lin, unitVec_apply]

lemma lin_sub_left (c c' x : Point 4) : lin (c - c') x = lin c x - lin c' x := by
  simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma sum_add_root (L : Point 4) (κ : ℝ) (c d : Fin 4) :
    ∑ i, (L + κ • (unitVec c - unitVec d)) i = ∑ i, L i := by
  have hu : ∀ x : Fin 4, ∑ k, (unitVec x : Point 4) k = 1 := fun x => by simp [unitVec_apply]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hu, hu]
  ring

lemma sgn_neg_l {x y : ℝ} (h : x * y < 0) (hx : x < 0) : 0 < y := by nlinarith
lemma sgn_neg_r {x y : ℝ} (h : x * y < 0) (hx : 0 < x) : y < 0 := by nlinarith
lemma sgn_pos_l {x y : ℝ} (h : x * y > 0) (hx : x < 0) : y < 0 := by nlinarith
lemma sgn_pos_r {x y : ℝ} (h : x * y > 0) (hx : 0 < x) : 0 < y := by nlinarith

lemma tp_zero (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) (fab : FreePair net a b c d) :
    net.Tp k0 = 0 := by
  obtain ⟨⟨k, hT, hd⟩, -⟩ := exists_pos_zero_tail net h a b c d hab hac had hbc hbd hcd hcov fab
  rw [← hk0 k hT hd]
  exact hT

/-- The fourth row through exactly the center of the wedge `x_a = x_b`. -/
theorem one_center_false (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fad : FreePair net a d b c)
    {Y1 Y2 Y3 X : Fin h₁} (D : TriData net a b c d Y1 Y2 Y3 X)
    (z1 : net.A X c + net.A X d = 0) (nz2 : net.A X b + net.A X d ≠ 0)
    (nz3 : net.A X b + net.A X c ≠ 0) : False := by
  classical
  obtain ⟨hF, arc_ab, arc_ac, arc_ad⟩ :=
    tri_setup net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad D
  rw [if_neg nz2, mul_zero, add_zero] at arc_ac
  rw [if_neg nz3, mul_zero, add_zero] at arc_ad
  rw [if_pos z1] at arc_ab
  have W2 : net.W k0 Y2 = 0 := by
    rcases mul_eq_zero.1 arc_ac with h0 | h0
    · exact h0
    · exact absurd (abs_eq_zero.1 h0) D.b2
  have W1 : net.W k0 Y1 = 0 := by
    rcases mul_eq_zero.1 arc_ad with h0 | h0
    · exact h0
    · exact absurd (abs_eq_zero.1 h0) D.b1
  have hT := tp_zero net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab
  have hXs := sum_four' (net.A X) a b c d hab hac had hbc hbd hcd hcov
  have zX : ∑ i, net.A X i = 0 := D.sX
  have hXa : net.A X a = -net.A X b := by linarith
  -- once the hinge of `X` is dead, the intercept is linear
  have lin_case : net.W k0 X = 0 → False := by
    intro WX
    have W3 : net.W k0 Y3 = 0 := by
      rw [WX, zero_mul, add_zero] at arc_ab
      rcases mul_eq_zero.1 arc_ab with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) D.c3
    refine linear_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac
      (ellp net k0) (by rw [sum_ellp, hT]) fun x => ?_
    rw [hF, W1, W2, W3, WX]
    ring
  by_cases hb0 : net.A X b = 0
  · -- `X` is parallel to the root on `{c,d}`
    have ha0 : net.A X a = 0 := by rw [hXa, hb0, neg_zero]
    have hlX : ∀ x, lin (net.A X) x = net.A X c * (x c - x d) := fun x =>
      lin_root (net.A X) x a c d b hac had hab hcd hbc.symm hbd.symm
        (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.sX ha0 hb0
    have h2 := two_lin (net.W k0 Y3) (net.W k0 X) (net.A Y3 c) (net.A X c)
    refine linear_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac
      (ellp net k0 + (net.W k0 Y3 * relu (net.A Y3 c) + net.W k0 X * relu (net.A X c)) •
        (unitVec c - unitVec d)) (by rw [sum_add_root, sum_ellp, hT]) fun x => ?_
    rw [hF, W1, W2, hlX, lin_add_left, lin_smul_left, lin_sub_left, lin_unitVec_left,
      lin_unitVec_left]
    have e := h2 (x c - x d) arc_ab
    linear_combination e
  · -- `X` crosses a second free wedge, alone
    have hc0 : net.A X c ≠ 0 := by
      intro hc0
      have hd0 : net.A X d = 0 := by linarith
      have := fab X D.sX hc0 hd0
      apply hb0
      linarith
    have hd' : net.A X d = -net.A X c := by linarith
    apply lin_case
    have hrow : ∀ x, lin (net.A Y1) x = net.A Y1 b * (x b - x c) := fun x =>
      lin_root (net.A Y1) x a b c d hab hac had hbc hbd hcd hcov D.s1 D.a1 D.d1
    have hrow2 : ∀ x, lin (net.A Y2) x = net.A Y2 b * (x b - x d) := fun x =>
      lin_root (net.A Y2) x a b d c hab had hac hbd hbc hcd.symm
        (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.s2 D.a2 D.c2
    have hrow3 : ∀ x, lin (net.A Y3) x = net.A Y3 c * (x c - x d) := fun x =>
      lin_root (net.A Y3) x a c d b hac had hab hcd hbc.symm hbd.symm
        (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.s3 D.a3 D.b3
    have hXl : ∀ x, lin (net.A X) x = net.A X a * x a + net.A X b * x b + net.A X c * x c +
        net.A X d * x d := fun x =>
      sum_four' (fun i => net.A X i * x i) a b c d hab hac had hbc hbd hcd hcov
    have S := fun f hf => sum_four_rows net f Y1 Y2 Y3 X D.d12 D.d13 D.d1X D.d23 D.d2X D.d3X
      D.hall hf
    have hf : ∀ (q v : Point 4) (j : Fin h₁), net.s j ≠ 0 →
        net.W k0 j * (if net.s j = 0 ∧ lin (net.A j) q = 0 then |lin (net.A j) v| else 0)
          = 0 := fun q v j hs => by rw [if_neg (fun hh => hs hh.1), mul_zero]
    have hpos1 : 0 < |net.A X c| := abs_pos.2 hc0
    have hpos2 : 0 < |net.A X b| := abs_pos.2 hb0
    rcases lt_or_gt_of_ne (mul_ne_zero hb0 hc0) with hneg | hposm
    · -- `X b * X c < 0`: crossing of the wedge `x_a = x_d`
      set q : Point 4 := (-|net.A X c|) • unitVec b + (-|net.A X b|) • unitVec c with hqdef
      have qa : q a = 0 := by simp [hqdef, unitVec_apply, hab, hac]
      have qb : q b = -|net.A X c| := by simp [hqdef, unitVec_apply, hbc]
      have qc : q c = -|net.A X b| := by simp [hqdef, unitVec_apply, hbc.symm]
      have qd : q d = 0 := by simp [hqdef, unitVec_apply, hbd.symm, hcd.symm]
      have e := arc_sum net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm
        (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fad q
        (qa.trans qd.symm) (by rw [qb, qa]; linarith) (by rw [qc, qa]; linarith)
        (unitVec b) (by simp [unitVec_apply, hab, hbd.symm])
      rw [S _ (hf _ _)] at e
      beta_reduce at e
      have hXq : lin (net.A X) q = 0 := by
        rw [hXl, qa, qb, qc, qd]
        rcases lt_or_gt_of_ne hb0 with hb1 | hb1
        · have hc1 : 0 < net.A X c := sgn_neg_l hneg hb1
          rw [abs_of_pos hc1, abs_of_neg hb1]
          ring
        · have hc1 : net.A X c < 0 := sgn_neg_r hneg hb1
          rw [abs_of_neg hc1, abs_of_pos hb1]
          ring
      have n1 : lin (net.A Y1) q ≠ 0 := by
        rw [hrow, qb, qc]
        apply mul_ne_zero D.b1
        intro h0
        apply nz3
        rcases lt_or_gt_of_ne hb0 with hb1 | hb1
        · have hc1 : 0 < net.A X c := sgn_neg_l hneg hb1
          rw [abs_of_pos hc1, abs_of_neg hb1] at h0
          linarith
        · have hc1 : net.A X c < 0 := sgn_neg_r hneg hb1
          rw [abs_of_neg hc1, abs_of_pos hb1] at h0
          linarith
      have n2 : lin (net.A Y2) q ≠ 0 := by
        rw [hrow2, qb, qd]
        exact mul_ne_zero D.b2 (by intro h0; linarith)
      have n3 : lin (net.A Y3) q ≠ 0 := by
        rw [hrow3, qc, qd]
        exact mul_ne_zero D.c3 (by intro h0; linarith)
      rw [if_neg (fun hh => n1 hh.2), if_neg (fun hh => n2 hh.2), if_neg (fun hh => n3 hh.2),
        if_pos ⟨D.sX, hXq⟩, lin_unitVec] at e
      have e' : net.W k0 X * |net.A X b| = 0 := by linarith
      rcases mul_eq_zero.1 e' with h0 | h0
      · exact h0
      · exact absurd h0 hpos2.ne'
    · -- `X b * X c > 0`: crossing of the wedge `x_a = x_c`
      set q : Point 4 := (-|net.A X c|) • unitVec b + (-|net.A X b|) • unitVec d with hqdef
      have qa : q a = 0 := by simp [hqdef, unitVec_apply, hab, had]
      have qb : q b = -|net.A X c| := by simp [hqdef, unitVec_apply, hbd]
      have qc : q c = 0 := by simp [hqdef, unitVec_apply, hbc.symm, hcd]
      have qd : q d = -|net.A X b| := by simp [hqdef, unitVec_apply, hbd.symm]
      have e := arc_sum net h k0 hk0 a c b d hac hab had hbc.symm hcd
        (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fac q
        (qa.trans qc.symm) (by rw [qb, qa]; linarith) (by rw [qd, qa]; linarith)
        (unitVec b) (by simp [unitVec_apply, hab, hbc.symm])
      rw [S _ (hf _ _)] at e
      beta_reduce at e
      have hXq : lin (net.A X) q = 0 := by
        rw [hXl, qa, qb, qc, qd, hd']
        rcases lt_or_gt_of_ne hb0 with hb1 | hb1
        · have hc1 : net.A X c < 0 := sgn_pos_l hposm hb1
          rw [abs_of_neg hc1, abs_of_neg hb1]
          ring
        · have hc1 : 0 < net.A X c := sgn_pos_r hposm hb1
          rw [abs_of_pos hc1, abs_of_pos hb1]
          ring
      have n1 : lin (net.A Y1) q ≠ 0 := by
        rw [hrow, qb, qc]
        exact mul_ne_zero D.b1 (by intro h0; linarith)
      have n2 : lin (net.A Y2) q ≠ 0 := by
        rw [hrow2, qb, qd]
        apply mul_ne_zero D.b2
        intro h0
        apply nz2
        rw [hd']
        rcases lt_or_gt_of_ne hb0 with hb1 | hb1
        · have hc1 : net.A X c < 0 := sgn_pos_l hposm hb1
          rw [abs_of_neg hc1, abs_of_neg hb1] at h0
          linarith
        · have hc1 : 0 < net.A X c := sgn_pos_r hposm hb1
          rw [abs_of_pos hc1, abs_of_pos hb1] at h0
          linarith
      have n3 : lin (net.A Y3) q ≠ 0 := by
        rw [hrow3, qc, qd]
        exact mul_ne_zero D.c3 (by intro h0; linarith)
      rw [if_neg (fun hh => n1 hh.2), if_neg (fun hh => n2 hh.2), if_neg (fun hh => n3 hh.2),
        if_pos ⟨D.sX, hXq⟩, lin_unitVec] at e
      have e' : net.W k0 X * |net.A X b| = 0 := by linarith
      rcases mul_eq_zero.1 e' with h0 | h0
      · exact h0
      · exact absurd h0 hpos2.ne'

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
