import MaxCaterpillar.Fiber.First65.CarrierPair

/-! # z4 / Overlap: the diagonal breakpoints of an exact network overlap

`no_dead_diag` : between two diagonal shifts `x + a·1`, `x + b·1` (`a < b`) of an exact
bias-free network some positive-sum row is active at the upper point or some negative-sum
row is active at the lower point (otherwise both shifts have the same first hidden state).

`breakpoints_overlap` : with the normalized breakpoint `-A_j·x / s_j` of each nonzero-sum
row (the diagonal parameter at which row `j` switches), the smallest breakpoint of a
positive-sum row is at most the largest breakpoint of a negative-sum row.

At `z = 4` (strata `(1,4,2)`, `(2,4,1)`) this says that the normalized classes are collinear,
with the class of the single minority row between the two others.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ4

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier

variable {N h₁ h₂ : ℕ}

/-- **No dead diagonal interval.** -/
theorem no_dead_diag [NeZero N] (net : ZNet N h₁ h₂) (h : ∀ x, net.eval x = Maximum N x)
    (x : Point N) {a b : ℝ} (hab : a < b) :
    ∃ j, (0 < net.s j ∧ 0 < lin (net.A j) x + b * net.s j) ∨
      (net.s j < 0 ∧ 0 < lin (net.A j) x + a * net.s j) := by
  by_contra hc
  push_neg at hc
  have he : net.eval (x + diag a) = net.eval (x + diag b) := by
    apply net.eval_eq_of_first_activations_eq
    intro j
    rw [net.lin_add_diag, net.lin_add_diag]
    obtain ⟨h1, h2⟩ := hc j
    rcases lt_trichotomy (net.s j) 0 with hs | hs | hs
    · have ha := h2 hs
      have hb : lin (net.A j) x + b * net.s j ≤ lin (net.A j) x + a * net.s j := by nlinarith
      rw [relu_of_nonpos ha, relu_of_nonpos (hb.trans ha)]
    · rw [hs, mul_zero, mul_zero]
    · have hb := h1 hs
      have ha' : lin (net.A j) x + a * net.s j ≤ lin (net.A j) x + b * net.s j := by nlinarith
      rw [relu_of_nonpos hb, relu_of_nonpos (ha'.trans hb)]
  rw [h, h, Maximum_add_diag, Maximum_add_diag] at he
  linarith

/-- **The diagonal breakpoints overlap.** -/
theorem breakpoints_overlap [NeZero N] (net : ZNet N h₁ h₂) (h : ∀ x, net.eval x = Maximum N x)
    (x : Point N) :
    ∃ p q, 0 < net.s p ∧ net.s q < 0 ∧
      -lin (net.A p) x / net.s p ≤ -lin (net.A q) x / net.s q := by
  classical
  obtain ⟨p0, hp0⟩ := net.exists_pos h
  obtain ⟨q0, hq0⟩ := net.exists_neg h
  have hPn : (Finset.univ.filter fun j => 0 < net.s j).Nonempty := ⟨p0, by simp [hp0]⟩
  have hQn : (Finset.univ.filter fun j => net.s j < 0).Nonempty := ⟨q0, by simp [hq0]⟩
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image _ (fun j => -lin (net.A j) x / net.s j) hPn
  obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image _ (fun j => -lin (net.A j) x / net.s j) hQn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  refine ⟨p, q, hp, hq, ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨j, hj⟩ := no_dead_diag net h x hlt
  rcases hj with ⟨hs, hpos⟩ | ⟨hs, hpos⟩
  · have hm := hpmin j (by simp [hs])
    have h1 : (-lin (net.A p) x / net.s p) * net.s j ≤ (-lin (net.A j) x / net.s j) * net.s j :=
      mul_le_mul_of_nonneg_right hm hs.le
    rw [div_mul_cancel _ hs.ne'] at h1
    linarith
  · have hm := hqmax j (by simp [hs])
    have h1 : (-lin (net.A q) x / net.s q) * net.s j ≤ (-lin (net.A j) x / net.s j) * net.s j :=
      mul_le_mul_of_nonpos_right hm hs.le
    rw [div_mul_cancel _ hs.ne] at h1
    linarith

end MaxCaterpillar.Fiber.WipZ4
