import research.sN.fiber_counts.c64.TwoDClass

/-! # Two-neuron classification and the canonical endpoint of the quadrant problem -/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier

/-- A two-neuron solution containing a sign-changing row is a signed pair. -/
lemma two_mixed (x0 y0 w0 x1 y1 w1 : ℝ)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (x1 * ρ + y1 * ν) = ρ - ν)
    (hmix : x0 * y0 < 0) :
    w0 * x0 = 1 ∧ w0 * y0 = -1 ∧ w1 * x1 = 1 ∧ w1 * y1 = -1 ∧ w0 * w1 < 0 := by
  have E10 : w0 * relu x0 + w1 * relu x1 = 1 := by
    have := hS 1 0 zero_le_one le_rfl
    simpa using this
  have E01 : w0 * relu y0 + w1 * relu y1 = -1 := by
    have := hS 0 1 le_rfl zero_le_one
    simpa using this
  have hx0 : x0 ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hmix
    exact lt_irrefl _ hmix
  have hSol : Sol2 ![x0, x1, 0] ![y0, y1, 0] ![w0, w1, 0] := by
    intro ρ ν hρ hν
    rw [Sum2_three]
    have := hS ρ ν hρ hν
    show w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (x1 * ρ + y1 * ν) +
      0 * relu (0 * ρ + 0 * ν) = ρ - ν
    linear_combination this
  have hk3 : (if x0 * |y0| + y0 * |x0| = 0 then w0 * |x0| else 0) +
      (if x1 * |y0| + y1 * |x0| = 0 then w1 * |x1| else 0) +
      (if (0:ℝ) * |y0| + 0 * |x0| = 0 then (0:ℝ) * |0| else 0) = 0 := by
    have := kink3 ![x0, x1, 0] ![y0, y1, 0] ![w0, w1, 0] hSol 0 hmix
    rw [Fin.sum_univ_three] at this
    exact this
  have hz : (if (0:ℝ) * |y0| + 0 * |x0| = 0 then (0:ℝ) * |0| else 0) = 0 := by
    simp
  rw [if_pos (mixed_self _ _ hmix), hz, add_zero] at hk3
  have hax : |x0| ≠ 0 := (abs_pos.mpr hx0).ne'
  by_cases hb1 : x1 * |y0| + y1 * |x0| = 0
  · rw [if_pos hb1] at hk3
    obtain ⟨e1, e2⟩ := par_exists _ _ _ _ hmix hb1
    obtain ⟨c, e1, e2⟩ : ∃ c : ℝ, x1 = c * x0 ∧ y1 = c * y0 := ⟨_, e1, e2⟩
    rw [e1, abs_mul] at hk3
    have hk4 : w0 + w1 * |c| = 0 := by
      have h1 : (w0 + w1 * |c|) * |x0| = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 hax
    rcases lt_trichotomy c 0 with hc | hc | hc
    · rw [abs_of_neg hc] at hk4
      have hw1 : w1 = w0 / c := by
        rw [eq_div_iff hc.ne]
        linarith
      have hlin : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν → w0 * (x0 * ρ + y0 * ν) = ρ - ν := by
        intro ρ ν hρ hν
        have h' := hS ρ ν hρ hν
        have e : x1 * ρ + y1 * ν = c * (x0 * ρ + y0 * ν) := by
          rw [e1, e2]
          ring
        rw [e, hw1, relu_signed w0 c _ hc] at h'
        exact h'
      have h10 := hlin 1 0 zero_le_one le_rfl
      have h01 := hlin 0 1 le_rfl zero_le_one
      simp only [mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub] at h10 h01
      have hw0 : w0 ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at h10
        norm_num at h10
      refine ⟨h10, h01, ?_, ?_, ?_⟩
      · have e : w0 / c * (c * x0) = w0 * x0 := by
          field_simp [hc.ne]
          ring
        rw [hw1, e1, e]
        exact h10
      · have e : w0 / c * (c * y0) = w0 * y0 := by
          field_simp [hc.ne]
          ring
        rw [hw1, e2, e]
        exact h01
      · rw [hw1]
        have h3 : w0 * (w0 / c) = w0 * w0 / c := by ring
        rw [h3]
        exact div_neg_of_pos_of_neg (mul_self_pos.mpr hw0) hc
    · exfalso
      rw [hc, abs_zero, mul_zero, add_zero] at hk4
      rw [hk4, zero_mul, zero_add, e1, hc, zero_mul, relu_of_nonpos (le_refl (0:ℝ)),
        mul_zero] at E10
      norm_num at E10
    · exfalso
      rw [abs_of_pos hc] at hk4
      rw [e1, relu_mul_pos hc] at E10
      have : w0 * relu x0 + w1 * (c * relu x0) = (w0 + w1 * c) * relu x0 := by ring
      rw [this, hk4, zero_mul] at E10
      norm_num at E10
  · exfalso
    rw [if_neg hb1, add_zero] at hk3
    have hw0 : w0 = 0 := by
      rcases mul_eq_zero.mp hk3 with h2 | h2
      · exact h2
      · exact absurd h2 hax
    rw [hw0, zero_mul, zero_add] at E10 E01
    exact single_false _ _ _ E10 E01

/-- Two-neuron solutions are signed pairs or split pairs. -/
lemma two_class (x0 y0 w0 x1 y1 w1 : ℝ)
    (hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w0 * relu (x0 * ρ + y0 * ν) + w1 * relu (x1 * ρ + y1 * ν) = ρ - ν) :
    (w0 * x0 = 1 ∧ w0 * y0 = -1 ∧ w1 * x1 = 1 ∧ w1 * y1 = -1 ∧ w0 * w1 < 0) ∨
    (0 ≤ x0 ∧ 0 ≤ y0 ∧ 0 ≤ x1 ∧ 0 ≤ y1 ∧ w0 * x0 + w1 * x1 = 1 ∧
      w0 * y0 + w1 * y1 = -1) := by
  have E10 : w0 * relu x0 + w1 * relu x1 = 1 := by
    have := hS 1 0 zero_le_one le_rfl
    simpa using this
  have E01 : w0 * relu y0 + w1 * relu y1 = -1 := by
    have := hS 0 1 le_rfl zero_le_one
    simpa using this
  by_cases m0 : x0 * y0 < 0
  · exact Or.inl (two_mixed x0 y0 w0 x1 y1 w1 hS m0)
  by_cases m1 : x1 * y1 < 0
  · have hS' : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
        w1 * relu (x1 * ρ + y1 * ν) + w0 * relu (x0 * ρ + y0 * ν) = ρ - ν := by
      intro ρ ν hρ hν
      rw [add_comm]
      exact hS ρ ν hρ hν
    obtain ⟨a1, a2, a3, a4, a5⟩ := two_mixed x1 y1 w1 x0 y0 w0 hS' m1
    exact Or.inl ⟨a3, a4, a1, a2, by rw [mul_comm]; exact a5⟩
  by_cases d0 : x0 ≤ 0 ∧ y0 ≤ 0
  · exfalso
    rw [relu_of_nonpos d0.1, mul_zero, zero_add] at E10
    rw [relu_of_nonpos d0.2, mul_zero, zero_add] at E01
    exact single_false _ _ _ E10 E01
  by_cases d1 : x1 ≤ 0 ∧ y1 ≤ 0
  · exfalso
    rw [relu_of_nonpos d1.1, mul_zero, add_zero] at E10
    rw [relu_of_nonpos d1.2, mul_zero, add_zero] at E01
    exact single_false _ _ _ E10 E01
  obtain ⟨p0, q0⟩ := nonneg_of _ _ d0 m0
  obtain ⟨p1, q1⟩ := nonneg_of _ _ d1 m1
  rw [relu_of_nonneg p0, relu_of_nonneg p1] at E10
  rw [relu_of_nonneg q0, relu_of_nonneg q1] at E01
  exact Or.inr ⟨p0, q0, p1, q1, E10, E01⟩

/-- Step B: a solution with a vanishing output weight joins the canonical one. -/
theorem to_can3 (x y w : Fin 3 → ℝ) (h : Sol2 x y w) (i : Fin 3) (hi : w i = 0) :
    Conn2 (x, y, w) can3 := by
  obtain ⟨j, l, hji, hli, hjl⟩ := exists_two_others i
  have hS3 := sol2_three x y w h j l i hjl hji hli
  have hS : ∀ ρ ν : ℝ, 0 ≤ ρ → 0 ≤ ν →
      w j * relu (x j * ρ + y j * ν) + w l * relu (x l * ρ + y l * ν) = ρ - ν := by
    intro ρ ν hρ hν
    have h' := hS3 ρ ν hρ hν
    rw [hi, zero_mul, add_zero] at h'
    exact h'
  have hre := conn2_reorder x y w j l i hjl hji hli
  rw [hi] at hre
  have base := hre.trans (zero_row (x j) (x l) (x i) (y j) (y l) (y i) (w j) (w l) hS)
  rcases two_class (x j) (y j) (w j) (x l) (y l) (w l) hS with
    ⟨a1, a2, a3, a4, a5⟩ | ⟨b1, b2, b3, b4, b5, b6⟩
  · rcases mul_neg_iff.mp a5 with ⟨hwj, hwl⟩ | ⟨hwj, hwl⟩
    · have hs := conn2_scale3 (x j) (x l) 0 (y j) (y l) 0 (w j) (w l) 0 (w j) (-w l) 1 hwj
        (neg_pos.mpr hwl) one_pos
      have e3 : -w l * x l = -1 := by linarith
      have e4 : -w l * y l = 1 := by linarith
      have e5 : w l / -w l = -1 := by rw [div_neg, div_self hwl.ne]
      rw [a1, a2, e3, e4, div_self hwj.ne', e5, mul_zero, zero_div] at hs
      exact base.trans hs
    · have hs := conn2_scale3 (x j) (x l) 0 (y j) (y l) 0 (w j) (w l) 0 (-w j) (w l) 1
        (neg_pos.mpr hwj) hwl one_pos
      have e1 : -w j * x j = -1 := by linarith
      have e2 : -w j * y j = 1 := by linarith
      have e5 : w j / -w j = -1 := by rw [div_neg, div_self hwj.ne]
      rw [a3, a4, e1, e2, div_self hwl.ne', e5, mul_zero, zero_div] at hs
      have hp := conn2_reorder (![-1, 1, 0] : Fin 3 → ℝ) ![1, -1, 0] ![-1, 1, 0] 1 0 2
        (by decide) (by decide) (by decide)
      exact base.trans (hs.trans hp)
  · have A : 0 < w j ∨ 0 < w l := by
      by_contra hc
      push_neg at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.1 b1
      have := mul_nonpos_of_nonpos_of_nonneg hc.2 b3
      linarith
    have B : w j < 0 ∨ w l < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonneg hc.1 b2
      have := mul_nonneg hc.2 b4
      linarith
    have C : (0 < w j ∧ w l < 0) ∨ (w j < 0 ∧ 0 < w l) := by
      rcases A with a | a <;> rcases B with b | b
      · exact absurd a (not_lt.mpr b.le)
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
      · exact absurd a (not_lt.mpr b.le)
    rcases C with ⟨hwj, hwl⟩ | ⟨hwj, hwl⟩
    · have hs := conn2_scale3 (x j) (x l) 0 (y j) (y l) 0 (w j) (w l) 0 (w j) (-w l) 1 hwj
        (neg_pos.mpr hwl) one_pos
      have e5 : w l / -w l = -1 := by rw [div_neg, div_self hwl.ne]
      rw [div_self hwj.ne', e5, mul_zero, zero_div] at hs
      have hf := split_to_can3 (w j * x j) (w j * y j) (-w l * x l) (-w l * y l)
        (mul_nonneg hwj.le b1) (mul_nonneg hwj.le b2)
        (mul_nonneg (neg_nonneg.mpr hwl.le) b3) (mul_nonneg (neg_nonneg.mpr hwl.le) b4)
        (by linarith) (by linarith)
      exact base.trans (hs.trans hf)
    · have hs := conn2_scale3 (x j) (x l) 0 (y j) (y l) 0 (w j) (w l) 0 (-w j) (w l) 1
        (neg_pos.mpr hwj) hwl one_pos
      have e5 : w j / -w j = -1 := by rw [div_neg, div_self hwj.ne]
      rw [div_self hwl.ne', e5, mul_zero, zero_div] at hs
      have hp := conn2_reorder (![-w j * x j, w l * x l, 0] : Fin 3 → ℝ)
        ![-w j * y j, w l * y l, 0] ![-1, 1, 0] 1 0 2 (by decide) (by decide) (by decide)
      have hf := split_to_can3 (w l * x l) (w l * y l) (-w j * x j) (-w j * y j)
        (mul_nonneg hwl.le b3) (mul_nonneg hwl.le b4)
        (mul_nonneg (neg_nonneg.mpr hwj.le) b1) (mul_nonneg (neg_nonneg.mpr hwj.le) b2)
        (by linarith) (by linarith)
      exact base.trans (hs.trans (hp.trans hf))

/-- Every three-neuron solution of the quadrant problem is connected to the canonical
signed solution by solution segments, permutations and positive rescalings. -/
theorem sol2_conn_can3 (x y w : Fin 3 → ℝ) (h : Sol2 x y w) : Conn2 (x, y, w) can3 := by
  obtain ⟨x', y', w', hc, i, hi⟩ := exists_zero_weight x y w h
  exact hc.trans (to_can3 x' y' w' (hc.sol_iff.mp h) i hi)

lemma can3_sol : Sol2 can3.1 can3.2.1 can3.2.2 := by
  intro ρ ν _ _
  rw [Sum2_three]
  show 1 * relu (1 * ρ + -1 * ν) + -1 * relu (-1 * ρ + 1 * ν) + 0 * relu (0 * ρ + 0 * ν) = ρ - ν
  have e1 : (1:ℝ) * ρ + -1 * ν = ρ - ν := by ring
  have e2 : (-1:ℝ) * ρ + 1 * ν = -(ρ - ν) := by ring
  rw [e1, e2]
  linear_combination relu_sub_relu_neg (ρ - ν)

#print axioms sol2_conn_can3
end MaxCaterpillar.Fiber.C64
