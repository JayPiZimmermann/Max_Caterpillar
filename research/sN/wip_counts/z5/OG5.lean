import research.sN.wip_counts.z5.OG4

/-! # z5 / OG5: classification of one-gate identities for `max₄`

`one_gate_comparator` : if `max₄ x = c₀·x + Σⱼ Vⱼ σ(Aⱼ·x) + σ(Σⱼ Wⱼ σ(Aⱼ·x))` for all `x` and every
row with `Wⱼ ≠ 0` has zero coordinate sum, then the gate is `max(x_p,x_q) - max(x_r,x_s)` for a
perfect matching `{p,q},{r,s}` of the inputs.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier

variable {h : ℕ}

lemma max_eq_relu_add' (a b : ℝ) : max a b = relu (a - b) + b := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, relu_of_nonpos (by linarith)]; ring
  · rw [max_eq_left hab, relu_of_nonneg (by linarith)]; ring

/-- **Classification of one-gate identities.** -/
theorem one_gate_comparator {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (hW : ∀ j, W j ≠ 0 → ∑ i, A j i = 0) :
    ∃ p q r s : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧
      ∀ x, hs A W x = max (x p) (x q) - max (x r) (x s) := by
  classical
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hp, hq, hr, hs'⟩ := matching_ov hid hW
  refine ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, ?_⟩
  let n : Fin h ⊕ Fin 2 → Point 4 :=
    Sum.elim (fun j => if W j = 0 then 0 else A j) ![unitVec p - unitVec q, unitVec r - unitVec s]
  let c : Fin h ⊕ Fin 2 → ℝ := Sum.elim W ![-1, 1]
  have hn : ∀ i, ∑ k, n i k = 0 := by
    intro i
    rcases i with j | k
    · show ∑ k, (if W j = 0 then (0 : Point 4) else A j) k = 0
      by_cases hj : W j = 0
      · simp [hj]
      · simp only [hj, if_false]
        exact hW j hj
    · fin_cases k
      · show ∑ i, (unitVec p - unitVec q : Point 4) i = 0
        simp [Finset.sum_sub_distrib, unitVec]
      · show ∑ i, (unitVec r - unitVec s : Point 4) i = 0
        simp [Finset.sum_sub_distrib, unitVec]
  have hG : ∀ x, shal n c Finset.univ (unitVec s - unitVec q) x =
      hs A W x - (max (x p) (x q) - max (x r) (x s)) := by
    intro x
    unfold shal hs
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, max_eq_relu_add', max_eq_relu_add']
    have e1 : ∑ j, c (Sum.inl j) * relu (lin (n (Sum.inl j)) x) =
        ∑ j, W j * relu (lin (A j) x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      show W j * relu (lin (if W j = 0 then (0 : Point 4) else A j) x) = W j * relu (lin (A j) x)
      by_cases hj : W j = 0
      · rw [hj, zero_mul, zero_mul]
      · rw [if_neg hj]
    rw [e1]
    show lin (unitVec s - unitVec q) x + (∑ j, W j * relu (lin (A j) x) +
        ((-1 : ℝ) * relu (lin (unitVec p - unitVec q) x) +
          (1 : ℝ) * relu (lin (unitVec r - unitVec s) x))) = _
    simp only [lin_sub_left', lin_unitVec_left]
    ring
  have hzero := shal_zero p q r s hpq hpr hps hqr hqs hrs n c hn Finset.univ
    (unitVec s - unitVec q)
    (fun x hx => by
      rw [hG, gate_eq_Uplus hid p q r s hpq hpr hps hqr hqs hrs hp hq hr hs' x hx.1 hx.2]
      ring)
    (fun x hx => by
      rw [hG, gate_eq_Uminus hid p q r s hpq hpr hps hqr hqs hrs hp hq hr hs' x hx.1 hx.2]
      ring)
  intro x
  have := hzero x
  rw [hG] at this
  linarith

end MaxCaterpillar.Fiber.WipZ5
