import research.sN.wip_counts.twogate73.roots.Tri4a

/-! # The triangle configuration with four invariant rows

Rows `Y1 ∝ e_b - e_c`, `Y2 ∝ e_b - e_d`, `Y3 ∝ e_c - e_d` and a fourth invariant row `X`; the
pairs `{a,b}, {a,c}, {a,d}` are free.  `tri_setup` writes the comparison intercept with these
four hinges and records the arc relations at the centers of the three free wedges.
`one_center_false`, `two_center_false` exclude the cases where `X` passes through one,
respectively two, of these centers.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

/-- Data of the triangle configuration. -/
structure TriData (net : ZNet 4 h₁ h₂) (a b c d : Fin 4) (Y1 Y2 Y3 X : Fin h₁) : Prop where
  d12 : Y1 ≠ Y2
  d13 : Y1 ≠ Y3
  d1X : Y1 ≠ X
  d23 : Y2 ≠ Y3
  d2X : Y2 ≠ X
  d3X : Y3 ≠ X
  hall : ∀ j, net.s j = 0 → j = Y1 ∨ j = Y2 ∨ j = Y3 ∨ j = X
  s1 : net.s Y1 = 0
  s2 : net.s Y2 = 0
  s3 : net.s Y3 = 0
  sX : net.s X = 0
  a1 : net.A Y1 a = 0
  d1 : net.A Y1 d = 0
  b1 : net.A Y1 b ≠ 0
  a2 : net.A Y2 a = 0
  c2 : net.A Y2 c = 0
  b2 : net.A Y2 b ≠ 0
  a3 : net.A Y3 a = 0
  b3 : net.A Y3 b = 0
  c3 : net.A Y3 c ≠ 0

lemma lin_root (A x : Point 4) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) (hs : ∑ i, A i = 0)
    (ha : A a = 0) (hd : A d = 0) : lin A x = A b * (x b - x c) := by
  have e : ∑ i, A i * x i = A a * x a + A b * x b + A c * x c + A d * x d :=
    sum_four' (fun i => A i * x i) a b c d hab hac had hbc hbd hcd hcov
  have e2 := sum_four' A a b c d hab hac had hbc hbd hcd hcov
  have hc : A c = -A b := by rw [ha, hd] at e2; linarith
  show ∑ i, A i * x i = _
  rw [e, ha, hd, hc]
  ring

/-- **Setup.** -/
theorem tri_setup (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fab : FreePair net a b c d) (fac : FreePair net a c b d) (fad : FreePair net a d b c)
    {Y1 Y2 Y3 X : Fin h₁} (D : TriData net a b c d Y1 Y2 Y3 X) :
    (∀ x, net.Gp k0 x = lin (ellp net k0) x +
      net.W k0 Y1 * relu (net.A Y1 b * (x b - x c)) +
      net.W k0 Y2 * relu (net.A Y2 b * (x b - x d)) +
      net.W k0 Y3 * relu (net.A Y3 c * (x c - x d)) +
      net.W k0 X * relu (lin (net.A X) x)) ∧
    net.W k0 Y3 * |net.A Y3 c| +
      net.W k0 X * (if net.A X c + net.A X d = 0 then |net.A X c| else 0) = 0 ∧
    net.W k0 Y2 * |net.A Y2 b| +
      net.W k0 X * (if net.A X b + net.A X d = 0 then |net.A X b| else 0) = 0 ∧
    net.W k0 Y1 * |net.A Y1 b| +
      net.W k0 X * (if net.A X b + net.A X c = 0 then |net.A X b| else 0) = 0 := by
  classical
  have hp : ∀ j, net.s j = 0 → ∀ w : ℝ, pick (net.s j) 0 w = w := fun j hs w => by
    unfold pick
    rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
  have S := fun f hf => sum_four_rows net f Y1 Y2 Y3 X D.d12 D.d13 D.d1X D.d23 D.d2X D.d3X
    D.hall hf
  -- entries
  have E1 := sum_four' (net.A Y1) a b c d hab hac had hbc hbd hcd hcov
  have E2 := sum_four' (net.A Y2) a b c d hab hac had hbc hbd hcd hcov
  have E3 := sum_four' (net.A Y3) a b c d hab hac had hbc hbd hcd hcov
  have z1 : ∑ i, net.A Y1 i = 0 := D.s1
  have z2 : ∑ i, net.A Y2 i = 0 := D.s2
  have z3 : ∑ i, net.A Y3 i = 0 := D.s3
  have Y1c : net.A Y1 c = -net.A Y1 b := by rw [D.a1, D.d1] at E1; linarith
  have Y2d : net.A Y2 d = -net.A Y2 b := by rw [D.a2, D.c2] at E2; linarith
  have Y3d : net.A Y3 d = -net.A Y3 c := by rw [D.a3, D.b3] at E3; linarith
  have l2 : ∀ (A : Point 4) (x y : Fin 4),
      lin A ((-1 : ℝ) • unitVec x + (-1 : ℝ) • unitVec y) = -A x + -A y := by
    intro A x y
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
  -- the hinge part
  have hY1 : ∀ x, lin (net.A Y1) x = net.A Y1 b * (x b - x c) := fun x =>
    lin_root (net.A Y1) x a b c d hab hac had hbc hbd hcd hcov D.s1 D.a1 D.d1
  have hY2 : ∀ x, lin (net.A Y2) x = net.A Y2 b * (x b - x d) := fun x =>
    lin_root (net.A Y2) x a b d c hab had hac hbd hbc hcd.symm
      (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.s2 D.a2 D.c2
  have hY3 : ∀ x, lin (net.A Y3) x = net.A Y3 c * (x c - x d) := fun x =>
    lin_root (net.A Y3) x a c d b hac had hab hcd hbc.symm hbd.symm
      (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) D.s3 D.a3 D.b3
  have hf : ∀ (q v : Point 4) (j : Fin h₁), net.s j ≠ 0 →
      net.W k0 j * (if net.s j = 0 ∧ lin (net.A j) q = 0 then |lin (net.A j) v| else 0)
        = 0 := fun q v j hs => by rw [if_neg (fun hh => hs hh.1), mul_zero]
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · rw [Gp_split]
    have hh : hinge net k0 x = net.W k0 Y1 * relu (lin (net.A Y1) x) +
        net.W k0 Y2 * relu (lin (net.A Y2) x) + net.W k0 Y3 * relu (lin (net.A Y3) x) +
        net.W k0 X * relu (lin (net.A X) x) := by
      unfold hinge
      rw [S (fun j => net.W k0 j * pick (net.s j) 0 (relu (lin (net.A j) x)))
        (fun j hs => by
          show net.W k0 j * pick (net.s j) 0 (relu (lin (net.A j) x)) = 0
          rw [pick_zero_of_ne hs, mul_zero])]
      beta_reduce
      rw [hp Y1 D.s1, hp Y2 D.s2, hp Y3 D.s3, hp X D.sX]
    rw [hh, hY1, hY2, hY3]
    ring
  · -- center of the wedge `x_a = x_b`
    have e := arc_sum net h k0 hk0 a b c d hab hac had hbc hbd hcov fab
      ((-1 : ℝ) • unitVec c + (-1 : ℝ) • unitVec d)
      (by simp [unitVec_apply, hac, had, hbc, hbd])
      (by simp [unitVec_apply, hac, had, hcd])
      (by simp [unitVec_apply, hac, had, hcd.symm])
      (unitVec c) (by simp [unitVec_apply, hac, hbc])
    rw [S _ (hf _ _)] at e
    beta_reduce at e
    rw [if_neg (fun hh => by rw [l2, Y1c, D.d1] at hh; exact D.b1 (by linarith [hh.2])),
      if_neg (fun hh => by rw [l2, Y2d, D.c2] at hh; exact D.b2 (by linarith [hh.2])),
      if_pos ⟨D.s3, by rw [l2, Y3d]; ring⟩, lin_unitVec] at e
    by_cases hX : net.A X c + net.A X d = 0
    · rw [if_pos ⟨D.sX, by rw [l2]; linarith⟩, lin_unitVec] at e
      rw [if_pos hX]
      linarith
    · rw [if_neg (fun hh => by rw [l2] at hh; exact hX (by linarith [hh.2]))] at e
      rw [if_neg hX]
      linarith
  · -- center of the wedge `x_a = x_c`
    have e := arc_sum net h k0 hk0 a c b d hac hab had hbc.symm hcd
      (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fac
      ((-1 : ℝ) • unitVec b + (-1 : ℝ) • unitVec d)
      (by simp [unitVec_apply, hab, had, hbc.symm, hcd])
      (by simp [unitVec_apply, hab, had, hbd])
      (by simp [unitVec_apply, hab, had, hbd.symm])
      (unitVec b) (by simp [unitVec_apply, hab, hbc.symm])
    rw [S _ (hf _ _)] at e
    beta_reduce at e
    rw [if_neg (fun hh => by rw [l2, D.d1] at hh; exact D.b1 (by linarith [hh.2])),
      if_pos ⟨D.s2, by rw [l2, Y2d]; ring⟩,
      if_neg (fun hh => by rw [l2, D.b3, Y3d] at hh; exact D.c3 (by linarith [hh.2])),
      lin_unitVec] at e
    by_cases hX : net.A X b + net.A X d = 0
    · rw [if_pos ⟨D.sX, by rw [l2]; linarith⟩, lin_unitVec] at e
      rw [if_pos hX]
      linarith
    · rw [if_neg (fun hh => by rw [l2] at hh; exact hX (by linarith [hh.2]))] at e
      rw [if_neg hX]
      linarith
  · -- center of the wedge `x_a = x_d`
    have e := arc_sum net h k0 hk0 a d b c had hab hac hbd.symm hcd.symm
      (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fad
      ((-1 : ℝ) • unitVec b + (-1 : ℝ) • unitVec c)
      (by simp [unitVec_apply, hab, hac, hbd.symm, hcd.symm])
      (by simp [unitVec_apply, hab, hac, hbc])
      (by simp [unitVec_apply, hab, hac, hbc.symm])
      (unitVec b) (by simp [unitVec_apply, hab, hbd.symm])
    rw [S _ (hf _ _)] at e
    beta_reduce at e
    rw [if_pos ⟨D.s1, by rw [l2, Y1c]; ring⟩,
      if_neg (fun hh => by rw [l2, D.c2] at hh; exact D.b2 (by linarith [hh.2])),
      if_neg (fun hh => by rw [l2, D.b3] at hh; exact D.c3 (by linarith [hh.2])),
      lin_unitVec] at e
    by_cases hX : net.A X b + net.A X c = 0
    · rw [if_pos ⟨D.sX, by rw [l2]; linarith⟩, lin_unitVec] at e
      rw [if_pos hX]
      linarith
    · rw [if_neg (fun hh => by rw [l2] at hh; exact hX (by linarith [hh.2]))] at e
      rw [if_neg hX]
      linarith

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
