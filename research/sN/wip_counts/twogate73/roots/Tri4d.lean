import research.sN.wip_counts.twogate73.roots.Tri4c

/-! # The triangle configuration: two wedge centers, and the full dispatch

`two_center_false` : the fourth row `X = ν (e_a - e_b + e_c - e_d)` (through the centers of
the wedges `x_a = x_b` and `x_a = x_d`) is impossible: five values of the intercept on the free
wedges and one arc relation force the intercept to vanish along `q' + ε (e_a - e_b)`,
`q' = -2 e_c - e_d`, against the crease there.
`tri_four` : with exactly four invariant rows, the roots cannot be exactly the triangle on
`{b,c,d}` with the three pairs through `a` free.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

theorem two_center_false (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fad : FreePair net a d b c)
    {Y1 Y2 Y3 X : Fin h₁} (D : TriData net a b c d Y1 Y2 Y3 X)
    (z1 : net.A X c + net.A X d = 0) (z3 : net.A X b + net.A X c = 0)
    (hν : net.A X c ≠ 0) : False := by
  classical
  obtain ⟨hF, -, arc_ac, arc_ad⟩ :=
    tri_setup net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab fac fad D
  have hXs := sum_four' (net.A X) a b c d hab hac had hbc hbd hcd hcov
  have zX : ∑ i, net.A X i = 0 := D.sX
  have Xd : net.A X d = -net.A X c := by linarith
  have Xb : net.A X b = -net.A X c := by linarith
  have Xa : net.A X a = net.A X c := by linarith
  have nz2 : net.A X b + net.A X d ≠ 0 := by
    rw [Xb, Xd]
    intro h0
    apply hν
    linarith
  rw [if_neg nz2, mul_zero, add_zero] at arc_ac
  rw [if_pos z3, Xb, abs_neg] at arc_ad
  have W2 : net.W k0 Y2 = 0 := by
    rcases mul_eq_zero.1 arc_ac with h0 | h0
    · exact h0
    · exact absurd (abs_eq_zero.1 h0) D.b2
  have hT := tp_zero net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab
  set L : Point 4 := ellp net k0 with hLdef
  have hS : L a + L b + L c + L d = 0 := by
    rw [← sum_four' L a b c d hab hac had hbc hbd hcd hcov, hLdef, sum_ellp, hT]
  set β := net.A Y1 b with hβ
  set γ := net.A Y3 c with hγ
  set ν := net.A X c with hνdef
  set W1 := net.W k0 Y1 with hW1
  set W3 := net.W k0 Y3 with hW3
  set W4 := net.W k0 X with hW4
  have lX : ∀ x : Point 4, lin (net.A X) x = ν * (x a - x b + x c - x d) := by
    intro x
    have e : lin (net.A X) x = net.A X a * x a + net.A X b * x b + net.A X c * x c +
        net.A X d * x d := sum_four' (fun i => net.A X i * x i) a b c d hab hac had hbc hbd
          hcd hcov
    rw [e, Xa, Xb, Xd]
    ring
  have lL : ∀ x : Point 4, lin L x = L a * x a + L b * x b + L c * x c + L d * x d := fun x =>
    sum_four' (fun i => L i * x i) a b c d hab hac had hbc hbd hcd hcov
  -- evaluation at a point with known coordinates
  have FE : ∀ (p : Point 4) (pa pb pc pd : ℝ), p a = pa → p b = pb → p c = pc → p d = pd →
      net.Gp k0 p = L a * pa + L b * pb + L c * pc + L d * pd + W1 * relu (β * (pb - pc)) +
        W3 * relu (γ * (pc - pd)) + W4 * relu (ν * (pa - pb + pc - pd)) := by
    intro p pa pb pc pd ha hb hc hd
    rw [hF, W2, lL, lX, ha, hb, hc, hd]
    ring
  have r1 : relu (1 : ℝ) = 1 := relu_of_nonneg zero_le_one
  have r0 : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl
  have cs := coord_sm
  -- the three wedge values
  have hA : -L c + W1 * relu β + W3 * relu (-γ) + W4 * relu (-ν) = 0 := by
    have e := wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab ((-1 : ℝ) • unitVec c)
      (by simp [unitVec_apply, hac, hbc])
      (by intro i; rw [cs, cs, if_neg hac]; split_ifs <;> norm_num)
    rw [FE _ 0 0 (-1) 0 (by rw [cs, if_neg hac]) (by rw [cs, if_neg hbc])
      (by rw [cs, if_pos rfl]) (by rw [cs, if_neg hcd.symm])] at e
    rw [show β * ((0 : ℝ) - -1) = β by ring, show γ * ((-1 : ℝ) - 0) = -γ by ring,
      show ν * ((0 : ℝ) - 0 + -1 - 0) = -ν by ring] at e
    linarith
  have hC : -L c - L d + W1 * relu β = 0 := by
    have e := wedge_zero net h k0 hk0 a b c d hab hac had hbc hbd fab
      ((-1 : ℝ) • unitVec c + (-1 : ℝ) • unitVec d)
      (by simp [unitVec_apply, hac, hbc, had, hbd])
      (by
        intro i
        simp only [Pi.add_apply]
        rw [cs, cs, cs, cs, if_neg hac, if_neg had]
        split_ifs <;> norm_num)
    rw [FE _ 0 0 (-1) (-1) (by simp [unitVec_apply, hac, had])
      (by simp [unitVec_apply, hbc, hbd]) (by simp [unitVec_apply, hcd])
      (by simp [unitVec_apply, hcd.symm])] at e
    rw [show β * ((0 : ℝ) - -1) = β by ring, show γ * ((-1 : ℝ) - -1) = 0 by ring,
      show ν * ((0 : ℝ) - 0 + -1 - -1) = 0 by ring, r0] at e
    linarith
  have hD : -L b + W1 * relu (-β) + W4 * relu ν = 0 := by
    have e := wedge_zero net h k0 hk0 a c b d hac hab had hbc.symm hcd fac
      ((-1 : ℝ) • unitVec b)
      (by simp [unitVec_apply, hab, hbc.symm])
      (by intro i; rw [cs, cs, if_neg hab]; split_ifs <;> norm_num)
    rw [FE _ 0 (-1) 0 0 (by rw [cs, if_neg hab]) (by rw [cs, if_pos rfl])
      (by rw [cs, if_neg hbc.symm]) (by rw [cs, if_neg hbd.symm])] at e
    rw [show β * ((-1 : ℝ) - 0) = -β by ring, show γ * ((0 : ℝ) - 0) = 0 by ring,
      show ν * ((0 : ℝ) - -1 + 0 - 0) = ν by ring, r0] at e
    linarith
  have h1 : W1 * (relu β + relu (-β)) + W4 * (relu ν + relu (-ν)) = 0 := by
    rw [relu_add_relu_neg, relu_add_relu_neg]
    exact arc_ad
  -- the crease point
  set q : Point 4 := (-2 : ℝ) • unitVec c + (-1 : ℝ) • unitVec d with hqdef
  have qa : q a = 0 := by simp [hqdef, unitVec_apply, hac, had]
  have qb : q b = 0 := by simp [hqdef, unitVec_apply, hbc, hbd]
  have qc : q c = -2 := by simp [hqdef, unitVec_apply, hcd]
  have qd : q d = -1 := by simp [hqdef, unitVec_apply, hcd.symm]
  have hrow : ∀ x, lin (net.A Y1) x = β * (x b - x c) := fun x =>
    lin_root (net.A Y1) x a b c d hab hac had hbc hbd hcd hcov D.s1 D.a1 D.d1
  have hrow2 : ∀ x, lin (net.A Y2) x = net.A Y2 b * (x b - x d) := fun x =>
    lin_root (net.A Y2) x a b d c hab had hac hbd hbc hcd.symm
      (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.s2 D.a2 D.c2
  have hrow3 : ∀ x, lin (net.A Y3) x = γ * (x c - x d) := fun x =>
    lin_root (net.A Y3) x a c d b hac had hab hcd hbc.symm hbd.symm
      (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.s3 D.a3 D.b3
  have hgen : ∀ j, net.s j = 0 → lin (net.A j) q ≠ 0 ∨ net.A j a = net.A j b := by
    intro j hs
    left
    rcases D.hall j hs with rfl | rfl | rfl | rfl
    · rw [hrow, qb, qc]
      exact mul_ne_zero D.b1 (by norm_num)
    · rw [hrow2, qb, qd]
      exact mul_ne_zero D.b2 (by norm_num)
    · rw [hrow3, qc, qd]
      exact mul_ne_zero D.c3 (by norm_num)
    · rw [lX, qa, qb, qc, qd]
      exact mul_ne_zero hν (by norm_num)
  obtain ⟨-, -, -, ε0, hε0, hne⟩ := crease_point net h k0 hk0 a b hab q (qa.trans qb.symm)
    (fun i => by
      rw [qa]
      simp only [hqdef, Pi.add_apply]
      rw [cs, cs]
      split_ifs <;> norm_num) hgen
  set ε : ℝ := min ε0 (1 / 4) with hεdef
  have hεpos : 0 < ε := lt_min hε0 (by norm_num)
  have hεle : ε ≤ ε0 := min_le_left _ _
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  apply hne ε hεpos hεle
  have pa : (q + ε • (unitVec a - unitVec b)) a = ε := by
    simp [hqdef, unitVec_apply, hac, had, hab]
  have pb : (q + ε • (unitVec a - unitVec b)) b = -ε := by
    simp [hqdef, unitVec_apply, hbc, hbd, hab.symm]
  have pc : (q + ε • (unitVec a - unitVec b)) c = -2 := by
    simp [hqdef, unitVec_apply, hcd, hac.symm, hbc.symm]
  have pd : (q + ε • (unitVec a - unitVec b)) d = -1 := by
    simp [hqdef, unitVec_apply, hcd.symm, had.symm, hbd.symm]
  rw [FE _ ε (-ε) (-2) (-1) pa pb pc pd]
  rw [show β * (-ε - -2) = (2 - ε) * β by ring, show γ * ((-2 : ℝ) - -1) = -γ by ring,
    show ν * (ε - -ε + -2 - -1) = (1 - 2 * ε) * (-ν) by ring,
    relu_mul_pos (by linarith : (0 : ℝ) < 2 - ε), relu_mul_pos (by linarith : (0 : ℝ) < 1 - 2 * ε)]
  linear_combination ε * hS + ε * hC + 2 * ε * hD - 2 * ε * h1 + hA + hC

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
