import research.sN.wip_counts.twogate73.roots.Arc

/-! # Roots through one coordinate: the intercept is affine along that coordinate

Assume the three pairs avoiding `a` are free and every translation-invariant row that is used by
the comparison neuron `k0` and reads `x_a` is supported on a pair `{a, y}`.  The root rows on
`{a,y}` cross the free wedge `x_z = x_w ≥ x_a, x_y` (`{z,w}` the complement) at its center
`-e_a - e_y`; by `arc_sum` their weights cancel in absolute value, so their hinges add up to a
linear function.  Hence `Gp k0` is affine along `e_a` (`star_affine`), and if moreover some pair
`{a,y}` is free we get a contradiction (`star_false`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73.R1R

open BigOperators Filter Topology
open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipNormal73z2.C73

variable {h₁ h₂ : ℕ}

lemma relu_mul_expand (α w : ℝ) : relu (α * w) = relu α * w + |α| * relu (-w) := by
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 w with hw | hw
  · rw [relu_of_nonneg (mul_nonneg ha hw), relu_of_nonneg ha, abs_of_nonneg ha,
      relu_of_nonpos (by linarith : -w ≤ 0)]
    ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hw), relu_of_nonneg ha,
      abs_of_nonneg ha, relu_of_nonneg (by linarith : 0 ≤ -w)]
    ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hw), relu_of_nonpos ha,
      abs_of_nonpos ha, relu_of_nonpos (by linarith : -w ≤ 0)]
    ring
  · rw [relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hw), relu_of_nonpos ha,
      abs_of_nonpos ha, relu_of_nonneg (by linarith : 0 ≤ -w)]
    ring

lemma root_shift (α u t : ℝ) :
    relu (α * (u + t)) - relu (α * u) - t * relu α =
      |α| * (relu (-u - t) - relu (-u)) := by
  rw [relu_mul_expand, relu_mul_expand]
  have e : -(u + t) = -u - t := by ring
  rw [e]
  ring

/-- The per-row shift identity along `e_a`. -/
lemma row_shift (A : Point 4) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d) (hs : ∑ i, A i = 0)
    (hroot : A a ≠ 0 → (A c = 0 ∧ A d = 0) ∨ (A b = 0 ∧ A d = 0) ∨ (A b = 0 ∧ A c = 0))
    (x : Point 4) (t : ℝ) :
    relu (lin A (x + t • unitVec a)) - relu (lin A x) - t * relu (A a) =
      (if lin A ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = 0 then |lin A (unitVec a)|
        else 0) * (relu (x b - x a - t) - relu (x b - x a)) +
      (if lin A ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = 0 then |lin A (unitVec a)|
        else 0) * (relu (x c - x a - t) - relu (x c - x a)) +
      (if lin A ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d) = 0 then |lin A (unitVec a)|
        else 0) * (relu (x d - x a - t) - relu (x d - x a)) := by
  have hsum := sum_four' A a b c d hab hac had hbc hbd hcd hcov
  have hlx := sum_four' (fun i => A i * x i) a b c d hab hac had hbc hbd hcd hcov
  have elx : lin A x = A a * x a + A b * x b + A c * x c + A d * x d := hlx
  have esh : lin A (x + t • unitVec a) = lin A x + t * A a := by
    rw [lin_add_right, lin_smul_right, lin_unitVec]
  have qb : lin A ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = -A a - A b := by
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    ring
  have qc : lin A ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = -A a - A c := by
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    ring
  have qd : lin A ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d) = -A a - A d := by
    rw [lin_add_right, lin_neg_unit, lin_neg_unit]
    ring
  rw [qb, qc, qd, lin_unitVec, esh]
  by_cases ha : A a = 0
  · rw [ha, mul_zero, add_zero, relu_of_nonpos (le_refl (0 : ℝ)), abs_zero]
    simp
  · have hr0 : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl
    rcases hroot ha with ⟨hc, hd⟩ | ⟨hb, hd⟩ | ⟨hb, hc⟩
    · have hb : A b = -A a := by rw [hc, hd] at hsum; linarith
      rw [if_pos (by rw [hb]; ring), if_neg (by rw [hc]; intro h0; apply ha; linarith),
        if_neg (by rw [hd]; intro h0; apply ha; linarith)]
      have e1 : lin A x + t * A a = A a * ((x a - x b) + t) := by
        rw [elx, hb, hc, hd]
        ring
      have e2 : lin A x = A a * (x a - x b) := by
        rw [elx, hb, hc, hd]
        ring
      rw [e1, e2, root_shift]
      have e3 : -(x a - x b) - t = x b - x a - t := by ring
      have e4 : -(x a - x b) = x b - x a := by ring
      rw [e3, e4]
      ring
    · have hc : A c = -A a := by rw [hb, hd] at hsum; linarith
      rw [if_neg (by rw [hb]; intro h0; apply ha; linarith), if_pos (by rw [hc]; ring),
        if_neg (by rw [hd]; intro h0; apply ha; linarith)]
      have e1 : lin A x + t * A a = A a * ((x a - x c) + t) := by
        rw [elx, hb, hc, hd]
        ring
      have e2 : lin A x = A a * (x a - x c) := by
        rw [elx, hb, hc, hd]
        ring
      rw [e1, e2, root_shift]
      have e3 : -(x a - x c) - t = x c - x a - t := by ring
      have e4 : -(x a - x c) = x c - x a := by ring
      rw [e3, e4]
      ring
    · have hd : A d = -A a := by rw [hb, hc] at hsum; linarith
      rw [if_neg (by rw [hb]; intro h0; apply ha; linarith),
        if_neg (by rw [hc]; intro h0; apply ha; linarith), if_pos (by rw [hd]; ring)]
      have e1 : lin A x + t * A a = A a * ((x a - x d) + t) := by
        rw [elx, hb, hc, hd]
        ring
      have e2 : lin A x = A a * (x a - x d) := by
        rw [elx, hb, hc, hd]
        ring
      rw [e1, e2, root_shift]
      have e3 : -(x a - x d) - t = x d - x a - t := by ring
      have e4 : -(x a - x d) = x d - x a := by ring
      rw [e3, e4]
      ring

/-- **The star lemma.** -/
theorem star_affine (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fbc : FreePair net b c a d) (fbd : FreePair net b d a c) (fcd : FreePair net c d a b)
    (hroot : ∀ j, net.s j = 0 → net.W k0 j ≠ 0 → net.A j a ≠ 0 →
      (net.A j c = 0 ∧ net.A j d = 0) ∨ (net.A j b = 0 ∧ net.A j d = 0) ∨
        (net.A j b = 0 ∧ net.A j c = 0)) :
    ∃ μ : ℝ, ∀ x : Point 4, ∀ t : ℝ,
      net.Gp k0 (x + t • unitVec a) = net.Gp k0 x + t * μ := by
  classical
  -- the three arc sums
  have arcb := arc_sum net h k0 hk0 c d a b hcd hac.symm hbc.symm had.symm hbd.symm
    (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fcd
    ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b)
    (by simp [unitVec_apply, hac.symm, hbc.symm, had.symm, hbd.symm])
    (by simp [unitVec_apply, hac.symm, hbc.symm, hab])
    (by simp [unitVec_apply, hac.symm, hbc.symm, hab.symm])
    (unitVec a) (by simp [unitVec_apply, hac.symm, had.symm])
  have arcc := arc_sum net h k0 hk0 b d a c hbd hab.symm hbc had.symm hcd.symm
    (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fbd
    ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c)
    (by simp [unitVec_apply, hab.symm, hbc, had.symm, hcd.symm])
    (by simp [unitVec_apply, hab.symm, hbc, hac])
    (by simp [unitVec_apply, hab.symm, hbc, hac.symm])
    (unitVec a) (by simp [unitVec_apply, hab.symm, had.symm])
  have arcd := arc_sum net h k0 hk0 b c a d hbc hab.symm hbd hac.symm hcd
    (fun i => by rcases hcov i with h1 | h1 | h1 | h1 <;> simp [h1]) fbc
    ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d)
    (by simp [unitVec_apply, hab.symm, hbd, hac.symm, hcd])
    (by simp [unitVec_apply, hab.symm, hbd, had])
    (by simp [unitVec_apply, hab.symm, hbd, had.symm])
    (unitVec a) (by simp [unitVec_apply, hab.symm, hac.symm])
  refine ⟨ellp net k0 a + ∑ j, net.W k0 j * pick (net.s j) 0 (relu (net.A j a)), ?_⟩
  intro x t
  rw [Gp_split, Gp_split]
  have hlin : lin (ellp net k0) (x + t • unitVec a) =
      lin (ellp net k0) x + t * ellp net k0 a := by
    rw [lin_add_right, lin_smul_right, lin_unitVec]
  have hhin : hinge net k0 (x + t • unitVec a) - hinge net k0 x -
      t * ∑ j, net.W k0 j * pick (net.s j) 0 (relu (net.A j a)) =
      ∑ j, net.W k0 j * (
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x b - x a - t) - relu (x b - x a)) +
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x c - x a - t) - relu (x c - x a)) +
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x d - x a - t) - relu (x d - x a)))
        := by
    unfold hinge
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hs : net.s j = 0
    · have hp : ∀ w : ℝ, pick (net.s j) 0 w = w := fun w => by
        unfold pick
        rw [hs, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
      rw [hp, hp, hp]
      simp only [hs, eq_self_iff_true, true_and]
      by_cases hW : net.W k0 j = 0
      · rw [hW]
        ring
      · have hrow := row_shift (net.A j) a b c d hab hac had hbc hbd hcd hcov hs
          (hroot j hs hW) x t
        rw [← hrow]
        ring
    · rw [pick_zero_of_ne hs, pick_zero_of_ne hs, pick_zero_of_ne hs]
      simp only [hs, false_and, if_false]
      ring
  have hsum0 : ∑ j, net.W k0 j * (
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x b - x a - t) - relu (x b - x a)) +
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x c - x a - t) - relu (x c - x a)) +
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x d - x a - t) - relu (x d - x a)))
        = 0 := by
    have e : ∀ j, net.W k0 j * (
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x b - x a - t) - relu (x b - x a)) +
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x c - x a - t) - relu (x c - x a)) +
        (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d) = 0
          then |lin (net.A j) (unitVec a)| else 0) * (relu (x d - x a - t) - relu (x d - x a)))
        = (relu (x b - x a - t) - relu (x b - x a)) * (net.W k0 j *
          (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec b) = 0
            then |lin (net.A j) (unitVec a)| else 0)) +
          (relu (x c - x a - t) - relu (x c - x a)) * (net.W k0 j *
          (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec c) = 0
            then |lin (net.A j) (unitVec a)| else 0)) +
          (relu (x d - x a - t) - relu (x d - x a)) * (net.W k0 j *
          (if net.s j = 0 ∧ lin (net.A j) ((-1 : ℝ) • unitVec a + (-1 : ℝ) • unitVec d) = 0
            then |lin (net.A j) (unitVec a)| else 0)) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, arcb, arcc, arcd]
    ring
  rw [hlin]
  linear_combination hhin + hsum0

/-- **The star contradiction.** -/
theorem star_false (net : ZNet 4 h₁ h₂) (h : ∀ x, net.eval x = Maximum 4 x)
    (k0 : Fin h₂) (hk0 : ∀ k, net.Tp k = 0 → 0 < net.d k → k = k0)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d)
    (fbc : FreePair net b c a d) (fbd : FreePair net b d a c) (fcd : FreePair net c d a b)
    (fab : FreePair net a b c d)
    (hroot : ∀ j, net.s j = 0 → net.W k0 j ≠ 0 → net.A j a ≠ 0 →
      (net.A j c = 0 ∧ net.A j d = 0) ∨ (net.A j b = 0 ∧ net.A j d = 0) ∨
        (net.A j b = 0 ∧ net.A j c = 0)) : False := by
  obtain ⟨μ, hμ⟩ := star_affine net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fbc fbd fcd
    hroot
  have hva : net.Gp k0 ((-1 : ℝ) • unitVec a) = 0 := by
    apply wedge_zero net h k0 hk0 b c a d hbc hab.symm hbd hac.symm hcd fbc
    · simp [unitVec_apply, hab.symm, hac.symm]
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, unitVec_apply, if_neg hab.symm]
      split_ifs <;> norm_num
  exact omit_affine net h k0 hk0 a b c d hab hac had hbc hbd hcd hcov fab hva μ hμ

end MaxCaterpillar.Fiber.WipTwoGate73.R1R
