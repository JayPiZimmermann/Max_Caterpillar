import research.sN.wip_counts.twogate73.roots.Tri4d

/-! # Four invariant rows: the roots are not exactly a triangle (`tri_four`) -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

theorem tri_four (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (hz : (Finset.univ.filter fun j => net.s j = 0).card = 4)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (rbc : ¬ FreePair net b c a d) (rbd : ¬ FreePair net b d a c)
    (rcd : ¬ FreePair net c d a b)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fad : FreePair net a d b c) :
    False := by
  classical
  have cov_bc : ∀ i : Fin 4, i = b ∨ i = c ∨ i = a ∨ i = d := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_bd : ∀ i : Fin 4, i = b ∨ i = d ∨ i = a ∨ i = c := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_cd : ∀ i : Fin 4, i = c ∨ i = d ∨ i = a ∨ i = b := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_abdc : ∀ i : Fin 4, i = a ∨ i = b ∨ i = d ∨ i = c := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_acbd : ∀ i : Fin 4, i = a ∨ i = c ∨ i = b ∨ i = d := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  have cov_adcb : ∀ i : Fin 4, i = a ∨ i = d ∨ i = c ∨ i = b := by
    intro i; rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]
  obtain ⟨Y1, s1, a1, d1, b1, c1⟩ :=
    root_witness net b c a d hbc hab.symm hbd hac.symm hcd had cov_bc rbc
  obtain ⟨Y2, s2, a2, c2, b2, d2⟩ :=
    root_witness net b d a c hbd hab.symm hbc had.symm hcd.symm hac cov_bd rbd
  obtain ⟨Y3, s3, a3, b3, c3, d3⟩ :=
    root_witness net c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab cov_cd rcd
  have h12 : Y1 ≠ Y2 := (ne_of_coord net c2 c1).symm
  have h13 : Y1 ≠ Y3 := (ne_of_coord net b3 b1).symm
  have h23 : Y2 ≠ Y3 := (ne_of_coord net b3 b2).symm
  obtain ⟨X, mX, hX1, hX2, hX3, hall'⟩ :=
    fourth_elem hz (mem_Z net s1) (mem_Z net s2) (mem_Z net s3) h12 h13 h23
  have sX : net.s X = 0 := by simpa using mX
  have hall : ∀ j, net.s j = 0 → j = Y1 ∨ j = Y2 ∨ j = Y3 ∨ j = X := fun j hs =>
    hall' j (mem_Z net hs)
  have D : TriData net a b c d Y1 Y2 Y3 X :=
    ⟨h12, h13, hX1.symm, h23, hX2.symm, hX3.symm, hall, s1, s2, s3, sX, a1, d1, b1, a2, c2,
      b2, a3, b3, c3⟩
  -- relabelled data
  have Dbd : TriData net a b d c Y2 Y1 Y3 X :=
    ⟨h12.symm, h23, hX2.symm, h13, hX1.symm, hX3.symm,
      fun j hs => by rcases hall j hs with e | e | e | e <;> simp [e],
      s2, s1, s3, sX, a2, c2, b2, a1, d1, b1, a3, b3, d3⟩
  have Dcb : TriData net a c b d Y1 Y3 Y2 X :=
    ⟨h13, h12, hX1.symm, h23.symm, hX3.symm, hX2.symm,
      fun j hs => by rcases hall j hs with e | e | e | e <;> simp [e],
      s1, s3, s2, sX, a1, d1, c1, a3, b3, c3, a2, c2, b2⟩
  have Ddb : TriData net a d c b Y3 Y2 Y1 X :=
    ⟨h23.symm, h13.symm, hX3.symm, h12.symm, hX2.symm, hX1.symm,
      fun j hs => by rcases hall j hs with e | e | e | e <;> simp [e],
      s3, s2, s1, sX, a3, b3, d3, a2, c2, d2, a1, d1, c1⟩
  have hXs := sum_four' (net.A X) a b c d hab hac had hbc hbd hcd hcov
  have zX : ∑ i, net.A X i = 0 := sX
  by_cases z1 : net.A X c + net.A X d = 0 <;> by_cases z2 : net.A X b + net.A X d = 0 <;>
    by_cases z3 : net.A X b + net.A X c = 0
  · -- `X = 0`: every hinge dies
    have hd0 : net.A X d = 0 := by linarith
    have hc0 : net.A X c = 0 := by linarith
    have hb0 : net.A X b = 0 := by linarith
    have ha0 : net.A X a = 0 := by linarith
    obtain ⟨hF, arc_ab, arc_ac, arc_ad⟩ :=
      tri_setup net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad D
    rw [if_pos z1, hc0, abs_zero, mul_zero, add_zero] at arc_ab
    rw [if_pos z2, hb0, abs_zero, mul_zero, add_zero] at arc_ac
    rw [if_pos z3, hb0, abs_zero, mul_zero, add_zero] at arc_ad
    have W3 : net.W k0 Y3 = 0 := by
      rcases mul_eq_zero.1 arc_ab with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) c3
    have W2 : net.W k0 Y2 = 0 := by
      rcases mul_eq_zero.1 arc_ac with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) b2
    have W1 : net.W k0 Y1 = 0 := by
      rcases mul_eq_zero.1 arc_ad with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) b1
    have hT := tp_zero net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab
    refine linear_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac
      (ellp net k0) (by rw [sum_ellp, hT]) fun x => ?_
    have hlX : lin (net.A X) x = 0 := by
      have e : lin (net.A X) x = net.A X a * x a + net.A X b * x b + net.A X c * x c +
          net.A X d * x d := sum_four' (fun i => net.A X i * x i) a b c d hab hac had hbc hbd
            hcd hcov
      rw [e, ha0, hb0, hc0, hd0]
      ring
    rw [hF, W1, W2, W3, hlX, relu_of_nonpos le_rfl]
    ring
  · -- centers of `x_a = x_b` and `x_a = x_c`
    refine two_center_false net h k0 hk0 a b d c hab had hac hbd hbc hcd.symm cov_abdc
      (freePair_swap_cd net a b c d fab) fad fac Dbd (by linarith) (by linarith) ?_
    intro h0
    apply z3
    linarith
  · -- centers of `x_a = x_b` and `x_a = x_d`
    refine two_center_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad D
      z1 z3 ?_
    intro h0
    apply z2
    linarith
  · exact one_center_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad D
      z1 z2 z3
  · -- centers of `x_a = x_c` and `x_a = x_d`
    refine two_center_false net h k0 hk0 a c b d hac hab had hbc.symm hcd hbd cov_acbd fac fab
      (freePair_swap_cd net a d b c fad) Dcb z2 (by linarith) ?_
    intro h0
    apply z1
    linarith
  · exact one_center_false net h k0 hk0 a c b d hac hab had hbc.symm hcd hbd cov_acbd fac fab
      (freePair_swap_cd net a d b c fad) Dcb z2 (by intro h0; apply z1; linarith)
      (by intro h0; apply z3; linarith)
  · exact one_center_false net h k0 hk0 a d c b had hac hab hcd.symm hbd.symm hbc.symm
      cov_adcb (freePair_swap_cd net a d b c fad) (freePair_swap_cd net a c b d fac)
      (freePair_swap_cd net a b c d fab) Ddb (by linarith) (by intro h0; apply z2; linarith)
      (by intro h0; apply z1; linarith)
  · -- no center: a single hinge
    obtain ⟨hF, arc_ab, arc_ac, arc_ad⟩ :=
      tri_setup net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad D
    rw [if_neg z1, mul_zero, add_zero] at arc_ab
    rw [if_neg z2, mul_zero, add_zero] at arc_ac
    rw [if_neg z3, mul_zero, add_zero] at arc_ad
    have W3 : net.W k0 Y3 = 0 := by
      rcases mul_eq_zero.1 arc_ab with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) c3
    have W2 : net.W k0 Y2 = 0 := by
      rcases mul_eq_zero.1 arc_ac with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) b2
    have W1 : net.W k0 Y1 = 0 := by
      rcases mul_eq_zero.1 arc_ad with h0 | h0
      · exact h0
      · exact absurd (abs_eq_zero.1 h0) b1
    have hT := tp_zero net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab
    have l2 : ∀ (A : Point 4), lin A ((-1 : ℝ) • unitVec c + (-1 : ℝ) • unitVec d) =
        -A c + -A d := by
      intro A
      rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    refine single_hinge_false net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad
      (ellp net k0) (net.A X) (net.W k0 X) (by rw [sum_ellp, hT]) sX
      (fun hh => z1 (by simp [hh.1, hh.2])) (fun x => by rw [hF, W1, W2, W3]; ring)
      fun j hs => ?_
    rcases hall j hs with rfl | rfl | rfl | rfl
    · left
      rw [l2, d1]
      intro h0
      exact c1 (by linarith)
    · left
      rw [l2, c2]
      intro h0
      exact d2 (by linarith)
    · right; left
      rw [a3, b3]
    · right; right; rfl

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
