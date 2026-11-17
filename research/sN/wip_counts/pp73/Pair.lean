import research.sN.wip_counts.pp73.Defs

/-! # pp73 / Pair: the comparison neuron reads an opposite pair with an `x₁` component

Setting (after deviation scaling): no row other than `j0` reads `x₀`, and the comparison
neuron `c` satisfies `Σ_{j ≠ j0} W_cj σ(A_j·x) = μ (x₁ - max(x₂,x₃))`.

`pair_exists` : either two distinct rows are nonnegatively proportional, or there are rows
`a ≠ b` (both `≠ j0`) with `A_b = -κ A_a`, `κ > 0`, and `A_a 1 ≠ 0`.

Proof: the odd part gives `Σ_{j ≠ j0} W_cj A_j1 = 2μ`, so some row `a` with `W_ca ≠ 0` has an
`x₁` component. If no other row lies on the line `ℝ A_a`, the second difference along `e₁` at a
point of `A_a^⊥` where all other rows are nonzero gives `W_ca |A_a1| = 0` (`kink_zero`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPP73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (preact eval_eq_preact sum3)

lemma sum_if_ne (f : Fin 7 → ℝ) (j0 : Fin 7) :
    ∑ j, (if j = j0 then 0 else f j) = ∑ j, f j - f j0 := by
  have e : ∀ j, f j = (if j = j0 then f j0 else 0) + (if j = j0 then 0 else f j) := by
    intro j
    by_cases h : j = j0
    · rw [if_pos h, if_pos h, h]; ring
    · rw [if_neg h, if_neg h]; ring
  conv_rhs => rw [Finset.sum_congr rfl fun j _ => e j]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  ring

section Pair

variable {N : ZNet 4 7 3} {j0 : Fin 7} {c : Fin 3} {μ : ℝ}

/-- The rest identity of the comparison neuron. -/
theorem rest_of {ca : ℝ} (hA : N.A j0 = ![ca, -ca, 0, 0]) (hca : 0 < ca) (hW : N.W c j0 = μ / ca)
    (hc : ∀ x, preact N c x = μ * (max (x 0) (x 1) - max (x 2) (x 3))) (x : Point 4) :
    ∑ j, (if j = j0 then 0 else N.W c j * relu (lin (N.A j) x)) =
      μ * (x 1 - max (x 2) (x 3)) := by
  rw [sum_if_ne, hW, hA, lin4]
  have h1 := hc x
  unfold preact at h1
  rw [h1, show ca * x 0 + -ca * x 1 + 0 * x 2 + 0 * x 3 = ca * (x 0 - x 1) by ring,
    relu_mul_pos hca, max_rel (x 0) (x 1)]
  field_simp
  ring

lemma unit1_2 : (unitVec 1 : Point 4) 2 = 0 := if_neg (by decide)
lemma unit1_3 : (unitVec 1 : Point 4) 3 = 0 := if_neg (by decide)
lemma unit1_1 : (unitVec 1 : Point 4) 1 = 1 := if_pos rfl

/-- **Odd part.** -/
theorem odd_row (hrest : ∀ x, ∑ j, (if j = j0 then 0 else N.W c j * relu (lin (N.A j) x)) =
      μ * (x 1 - max (x 2) (x 3))) (hμ : μ ≠ 0) :
    ∃ a, a ≠ j0 ∧ N.W c a ≠ 0 ∧ N.A a 1 ≠ 0 := by
  have e1 := hrest (unitVec 1)
  have e2 := hrest (-unitVec 1)
  simp only [lin_unitVec, lin_neg_right, Pi.neg_apply, unit1_1, unit1_2, unit1_3, neg_zero,
    max_self] at e1 e2
  have hsum : ∑ j, (if j = j0 then 0 else N.W c j * N.A j 1) = 2 * μ := by
    have e3 : ∑ j, (if j = j0 then 0 else N.W c j * N.A j 1) =
        ∑ j, (if j = j0 then 0 else N.W c j * relu (N.A j 1)) -
          ∑ j, (if j = j0 then 0 else N.W c j * relu (-N.A j 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · rw [← mul_sub, relu_sub_relu_neg]
    rw [e3, e1, e2]
    ring
  by_contra hno
  push_neg at hno
  have h0 : ∑ j, (if j = j0 then 0 else N.W c j * N.A j 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rfl
    · by_cases hw : N.W c j = 0
      · rw [hw, zero_mul]
      · rw [hno j hj hw, mul_zero]
  rw [h0] at hsum
  exact hμ (by linarith)

/-- **Kink cancellation on the hyperplane `A_a^⊥`.** -/
theorem kink_zero (hA0 : ∀ j, j ≠ j0 → N.A j 0 = 0)
    (hrest : ∀ x, ∑ j, (if j = j0 then 0 else N.W c j * relu (lin (N.A j) x)) =
      μ * (x 1 - max (x 2) (x 3)))
    {a : Fin 7} (ha : a ≠ j0) (hα : N.A a 1 ≠ 0)
    (hpar : ∀ j, j ≠ j0 → j ≠ a → ∀ t : ℝ, N.A j ≠ t • N.A a) : N.W c a = 0 := by
  classical
  have hAa0 : N.A a 0 = 0 := hA0 a ha
  -- the coefficients of the rows along the line of test points
  have hnz : ∀ j, j ≠ j0 → j ≠ a →
      (N.A j 2 - N.A j 1 * N.A a 2 / N.A a 1) ≠ 0 ∨
        (N.A j 3 - N.A j 1 * N.A a 3 / N.A a 1) ≠ 0 := by
    intro j hj hja
    by_contra h
    push_neg at h
    apply hpar j hj hja (N.A j 1 / N.A a 1)
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · show N.A j 0 = N.A j 1 / N.A a 1 * N.A a 0
      rw [hA0 j hj, hAa0, mul_zero]
    · show N.A j 1 = N.A j 1 / N.A a 1 * N.A a 1
      field_simp
    · show N.A j 2 = N.A j 1 / N.A a 1 * N.A a 2
      have h' := h.1
      rw [sub_eq_zero] at h'
      rw [h']
      ring
    · show N.A j 3 = N.A j 1 / N.A a 1 * N.A a 3
      have h' := h.2
      rw [sub_eq_zero] at h'
      rw [h']
      ring
  obtain ⟨B, hB⟩ : ∃ B : Finset ℝ, B = Finset.univ.image (fun j : Fin 7 =>
      -(N.A j 2 - N.A j 1 * N.A a 2 / N.A a 1) / (N.A j 3 - N.A j 1 * N.A a 3 / N.A a 1)) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := Infinite.exists_not_mem_finset B
  obtain ⟨Y, hY⟩ : ∃ Y : Point 4, Y = ![0, -(N.A a 2 + N.A a 3 * q) / N.A a 1, 1, q] :=
    ⟨_, rfl⟩
  have hlin : ∀ j, j ≠ j0 → lin (N.A j) Y =
      (N.A j 2 - N.A j 1 * N.A a 2 / N.A a 1) + (N.A j 3 - N.A j 1 * N.A a 3 / N.A a 1) * q := by
    intro j hj
    rw [hY, lin_exp, hA0 j hj, v40, v41, v42, v43]
    field_simp
    ring
  have hLa : lin (N.A a) Y = 0 := by
    rw [hlin a ha]
    field_simp
    ring
  have hgood : ∀ j, j ≠ j0 → j ≠ a → lin (N.A j) Y ≠ 0 := by
    intro j hj hja hz
    rw [hlin j hj] at hz
    by_cases h2 : N.A j 3 - N.A j 1 * N.A a 3 / N.A a 1 = 0
    · rw [h2, zero_mul, add_zero] at hz
      rcases hnz j hj hja with h1 | h1
      · exact h1 hz
      · exact h1 h2
    · apply hq
      rw [hB, Finset.mem_image]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [div_eq_iff h2]
      linear_combination -hz
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, j ≠ j0 → j ≠ a →
      |ε * N.A j 1| < |lin (N.A j) Y| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ≠ j0 ∧ j ≠ a
    · exact (eventually_small (N.A j 1) (abs_pos.2 (hgood j hj.1 hj.2))).mono
        fun ε h _ _ => h
    · exact Filter.eventually_of_forall fun ε h1 h2 => absurd ⟨h1, h2⟩ hj
  obtain ⟨ε, hε, hεpos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hεpos
  -- the second difference along `e₁`
  have hp : ∀ j, lin (N.A j) (Y + ε • unitVec 1) = lin (N.A j) Y + ε * N.A j 1 := by
    intro j
    rw [lin_add_right, lin_smul_right, lin_unitVec]
  have hm : ∀ j, lin (N.A j) (Y + (-ε) • unitVec 1) = lin (N.A j) Y - ε * N.A j 1 := by
    intro j
    rw [lin_add_right, lin_smul_right, lin_unitVec]
    ring
  have ep := hrest (Y + ε • unitVec 1)
  have em := hrest (Y + (-ε) • unitVec 1)
  have e0 := hrest Y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit1_1, unit1_2, unit1_3, mul_zero,
    add_zero, mul_one] at ep em
  simp only [hp] at ep
  simp only [hm] at em
  have hterm : ∀ j, (if j = j0 then 0 else N.W c j * relu (lin (N.A j) Y + ε * N.A j 1)) +
      (if j = j0 then 0 else N.W c j * relu (lin (N.A j) Y - ε * N.A j 1)) -
      2 * (if j = j0 then 0 else N.W c j * relu (lin (N.A j) Y)) =
      if j = a then N.W c a * |ε * N.A a 1| else 0 := by
    intro j
    by_cases hj : j = j0
    · have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [if_pos hj, if_pos hj, if_pos hj, if_neg hja]
      ring
    · rw [if_neg hj, if_neg hj, if_neg hj]
      by_cases hja : j = a
      · rw [if_pos hja, hja, hLa, zero_add, zero_sub, relu_of_nonpos (le_refl 0)]
        have h3 := relu_abs' (ε * N.A a 1)
        linear_combination N.W c a * h3
      · rw [if_neg hja]
        have h2 := WipNormal73z2.C73.relu_second_diff_zero (α := lin (N.A j) Y)
          (β := ε * N.A j 1) (Or.inl (hε j hj hja))
        linear_combination N.W c j * h2
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ep, em, e0,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hsum
  have h0 : N.W c a * |ε * N.A a 1| = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · exfalso
    rw [abs_eq_zero] at h
    rcases mul_eq_zero.1 h with h' | h'
    · exact hε0.ne' h'
    · exact hα h'

/-- **The opposite pair.** -/
theorem pair_exists (hA0 : ∀ j, j ≠ j0 → N.A j 0 = 0)
    (hrest : ∀ x, ∑ j, (if j = j0 then 0 else N.W c j * relu (lin (N.A j) x)) =
      μ * (x 1 - max (x 2) (x 3))) (hμ : μ ≠ 0) :
    (∃ j j' : Fin 7, j ≠ j' ∧ ∃ t : ℝ, 0 ≤ t ∧ N.A j' = t • N.A j) ∨
      ∃ a b : Fin 7, a ≠ j0 ∧ b ≠ j0 ∧ a ≠ b ∧ N.A a 1 ≠ 0 ∧
        ∃ κ : ℝ, 0 < κ ∧ N.A b = (-κ) • N.A a := by
  obtain ⟨a, ha, hWa, hαa⟩ := odd_row hrest hμ
  by_cases h : ∃ j, j ≠ j0 ∧ j ≠ a ∧ ∃ t : ℝ, N.A j = t • N.A a
  · obtain ⟨j, hj0, hja, t, ht⟩ := h
    rcases le_or_lt 0 t with h0 | h0
    · exact Or.inl ⟨a, j, hja.symm, t, h0, ht⟩
    · refine Or.inr ⟨a, j, ha, hj0, hja.symm, hαa, -t, by linarith, ?_⟩
      rw [neg_neg]
      exact ht
  · push_neg at h
    exact absurd (kink_zero hA0 hrest ha hαa h) hWa

end Pair

end MaxCaterpillar.Fiber.WipPP73
