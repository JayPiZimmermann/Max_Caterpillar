import MaxCaterpillar.Fiber.Symmetry
import research.sN.fiber_padding.Max4General
import research.sN.fiber_counts.c63.Compare

/-! # Every zero-bias exact (6,3) network is symmetric to a base-form network

Only the genuine symmetries (positive rescalings, hidden permutations, input permutations)
are used; no path is involved in this file.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired

abbrev Fib := ExactFiber 4 6 3

/-- Symmetry equivalence on the exact fiber. -/
abbrev Sym (x y : Fib) : Prop := EqvGen SymmetryStep x y

/-- Determinant of the anchor code. -/
def cdet (U : Code) : ℝ := U 0 0 * U 1 1 - U 0 1 * U 1 0

/-! ## Zero biases are preserved -/

lemma zb_permuteHidden {n : Network 4 6 3} (h : n.HasZeroBiases)
    (p : Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 3)) : (permuteHidden n p q).HasZeroBiases := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, h3⟩
  · funext j
    show n.b₁ (p j) = 0
    rw [h1]; rfl
  · funext k
    show n.b₂ (q k) = 0
    rw [h2]; rfl

lemma zb_permuteInputs {n : Network 4 6 3} (h : n.HasZeroBiases)
    (p : Equiv.Perm (Fin 4)) : (permuteInputs n p).HasZeroBiases := h

lemma zb_scaleFirst {n : Network 4 6 3} (h : n.HasZeroBiases)
    (s : Fin 6 → ℝ) : (scaleFirst n s).HasZeroBiases := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, h2, h3⟩
  funext j
  show s j * n.b₁ j = 0
  rw [h1]; simp

lemma zb_scaleSecond {n : Network 4 6 3} (h : n.HasZeroBiases)
    (s : Fin 3 → ℝ) : (scaleSecond n s).HasZeroBiases := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, h3⟩
  funext k
  show s k * n.b₂ k = 0
  rw [h2]; simp

/-! ## Step 1: the first matrix -/

theorem norm_first (x : Fib) (hz : x.val.HasZeroBiases) :
    ∃ U : Code, cdet U ≠ 0 ∧ ∃ y : Fib, Sym x y ∧ y.val.W₁ = pairedRows U ∧
      y.val.HasZeroBiases := by
  obtain ⟨a, b, c, d, had, s, hs, p, q, hrows⟩ :=
    Padding.max4_6_3_paired x.val x.property
  let U : Code := ![![a, b], ![c, d]]
  have hdet : cdet U ≠ 0 := had
  let invs : Fin 6 → ℝ := fun j => (s j)⁻¹
  have hpos : ∀ j, 0 < invs j := fun j => inv_pos.mpr (hs j)
  let y1 := scaleFirstFiber invs hpos x
  let y2 := permuteHiddenFiber p.symm (Equiv.refl _) y1
  let y3 := permuteInputsFiber q.symm y2
  refine ⟨U, hdet, y3, ?_, ?_, ?_⟩
  · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (SymmetryStep.first x invs hpos))
      (EqvGen.trans _ _ _ (EqvGen.rel _ _ (SymmetryStep.hidden y1 p.symm (Equiv.refl _)))
        (EqvGen.rel _ _ (SymmetryStep.input y2 q.symm)))
  · funext j i
    show (s (p.symm j))⁻¹ * x.val.W₁ (p.symm j) (q.symm i) = pairedRows U j i
    rw [hrows]
    simp only [p.apply_symm_apply, q.apply_symm_apply]
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt (hs (p.symm j))), one_mul]
    rfl
  · exact zb_permuteInputs (zb_permuteHidden (zb_scaleFirst hz invs) _ _) _

/-! ## Step 2: orientation of the comparison neuron -/

/-- Input permutation exchanging the two pairs. -/
def sigma : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Hidden permutation exchanging the two comparison features. -/
def p01 : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 2, 3, 4, 5]
  invFun := ![1, 0, 2, 3, 4, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The anchor code after exchanging the two pairs. -/
def swapCode (U : Code) : Code := ![![U 0 1, U 0 0], ![U 1 1, U 1 0]]

lemma cdet_swapCode (U : Code) : cdet (swapCode U) = -cdet U := by
  show U 0 1 * U 1 0 - U 0 0 * U 1 1 = -(U 0 0 * U 1 1 - U 0 1 * U 1 0)
  ring

lemma W1_pairswap (U : Code) :
    (fun (j : Fin 6) (i : Fin 4) => pairedRows U (p01 j) (sigma i)) = pairedRows (swapCode U) := by
  funext j i
  fin_cases j
  · show (![0, 0, 1, -1] : Point 4) (sigma i) = (![1, -1, 0, 0] : Point 4) i
    fin_cases i <;> rfl
  · show (![1, -1, 0, 0] : Point 4) (sigma i) = (![0, 0, 1, -1] : Point 4) i
    fin_cases i <;> rfl
  · show (![0, U 0 0, 0, U 0 1] : Point 4) (sigma i) = (![0, U 0 1, 0, U 0 0] : Point 4) i
    fin_cases i <;> rfl
  · show (![0, -U 0 0, 0, -U 0 1] : Point 4) (sigma i) = (![0, -U 0 1, 0, -U 0 0] : Point 4) i
    fin_cases i <;> rfl
  · show (![0, U 1 0, 0, U 1 1] : Point 4) (sigma i) = (![0, U 1 1, 0, U 1 0] : Point 4) i
    fin_cases i <;> rfl
  · show (![0, -U 1 0, 0, -U 1 1] : Point 4) (sigma i) = (![0, -U 1 1, 0, -U 1 0] : Point 4) i
    fin_cases i <;> rfl

lemma cI_pairswap (W : Fin 3 → Fin 6 → ℝ) (U : Code) (a b : ℝ) (k : Fin 3) :
    codeIntercept (fun k j => W k (p01 j)) (swapCode U) a b k = codeIntercept W U b a k := by
  unfold codeIntercept
  show W k 2 * relu (U 0 1 * a + U 0 0 * b) + W k 3 * relu (-(U 0 1 * a + U 0 0 * b)) +
      W k 4 * relu (U 1 1 * a + U 1 0 * b) + W k 5 * relu (-(U 1 1 * a + U 1 0 * b)) = _
  rw [add_comm (U 0 1 * a), add_comm (U 1 1 * a)]

/-- A comparison neuron with positive slope sits at index `k0`. -/
structure CompAt (U : Code) (n : Network 4 6 3) (k0 : Fin 3) : Prop where
  hW : n.W₁ = pairedRows U
  hb : n.HasZeroBiases
  pos : 0 < n.W₂ k0 0
  sum : n.W₂ k0 0 + n.W₂ k0 1 = 0
  one : n.w₃ k0 * n.W₂ k0 0 = 1
  cI : ∀ a b, codeIntercept n.W₂ U a b k0 = n.W₂ k0 0 * (a - b)

theorem norm_orient (x : Fib) (U : Code) (hdet : cdet U ≠ 0) (hW : x.val.W₁ = pairedRows U)
    (hz : x.val.HasZeroBiases) :
    ∃ U' : Code, cdet U' ≠ 0 ∧ ∃ y : Fib, Sym x y ∧ ∃ k0, CompAt U' y.val k0 := by
  obtain ⟨k0, hα, hsum, hone, hcI⟩ := exists_comparison x.val U hW hz x.property
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · let y1 := permuteInputsFiber sigma x
    let y2 := permuteHiddenFiber p01 (Equiv.refl _) y1
    refine ⟨swapCode U, ?_, y2, ?_, k0, ?_⟩
    · rw [cdet_swapCode]
      exact neg_ne_zero.mpr hdet
    · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (SymmetryStep.input x sigma))
        (EqvGen.rel _ _ (SymmetryStep.hidden y1 p01 (Equiv.refl _)))
    · have hW2 : y2.val.W₂ = fun k j => x.val.W₂ k (p01 j) := rfl
      refine ⟨?_, zb_permuteHidden (zb_permuteInputs hz _) _ _, ?_, ?_, ?_, ?_⟩
      · show (fun (j : Fin 6) (i : Fin 4) => x.val.W₁ (p01 j) (sigma i)) = pairedRows (swapCode U)
        rw [hW]
        exact W1_pairswap U
      · show 0 < x.val.W₂ k0 1
        linarith
      · show x.val.W₂ k0 1 + x.val.W₂ k0 0 = 0
        linarith
      · show x.val.w₃ k0 * x.val.W₂ k0 1 = 1
        rw [abs_of_neg hneg] at hone
        have e : x.val.W₂ k0 1 = -x.val.W₂ k0 0 := by linarith
        rw [e]
        exact hone
      · intro a b
        rw [hW2, cI_pairswap, hcI]
        show x.val.W₂ k0 0 * (b - a) = x.val.W₂ k0 1 * (a - b)
        have e : x.val.W₂ k0 1 = -x.val.W₂ k0 0 := by linarith
        rw [e]
        ring
  · refine ⟨U, hdet, x, EqvGen.refl _, k0, ⟨hW, hz, hpos, hsum, ?_, hcI⟩⟩
    rw [abs_of_pos hpos] at hone
    exact hone

/-! ## Step 3: second-layer order and scales -/

lemma CompAt.permuteSecond {U : Code} {n : Network 4 6 3} {k0 : Fin 3} (h : CompAt U n k0)
    (q : Equiv.Perm (Fin 3)) (k : Fin 3) (hk : q k = k0) :
    CompAt U (permuteHidden n (Equiv.refl _) q) k := by
  refine ⟨h.hW, zb_permuteHidden h.hb _ _, ?_, ?_, ?_, ?_⟩
  · show 0 < n.W₂ (q k) 0
    rw [hk]; exact h.pos
  · show n.W₂ (q k) 0 + n.W₂ (q k) 1 = 0
    rw [hk]; exact h.sum
  · show n.w₃ (q k) * n.W₂ (q k) 0 = 1
    rw [hk]; exact h.one
  · intro a b
    show codeIntercept n.W₂ U a b (q k) = n.W₂ (q k) 0 * (a - b)
    rw [hk]; exact h.cI a b

/-- With the comparison neuron at index `2`, the other two neurons realize `max(x2,x3)`. -/
lemma CompAt.rest {U : Code} {n : Network 4 6 3} (h : CompAt U n 2)
    (hex : ∀ x, n.eval x = Maximum 4 x) (a b q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    n.w₃ 0 * relu (pre n.W₂ U a b q r 0) + n.w₃ 1 * relu (pre n.W₂ U a b q r 1) = r + b := by
  have hid := network_two_increment_identity n U h.hW h.hb hex a b q r hq hr
  rw [Fin.sum_univ_three, h.cI] at hid
  have e1 : n.W₂ 2 1 = -n.W₂ 2 0 := by linarith [h.sum]
  have e2 : n.W₂ 2 0 * (a - b) + n.W₂ 2 0 * q + n.W₂ 2 1 * r =
      n.W₂ 2 0 * ((a + q) - (b + r)) := by rw [e1]; ring
  rw [e2, relu_mul_pos h.pos, ← mul_assoc, h.one, one_mul] at hid
  have hm := add_relu_sub (b + r) (a + q)
  unfold pre
  linarith

lemma CompAt.signs {U : Code} {n : Network 4 6 3} (h : CompAt U n 2)
    (hex : ∀ x, n.eval x = Maximum 4 x) :
    (0 < n.w₃ 0 ∧ n.w₃ 1 < 0) ∨ (n.w₃ 0 < 0 ∧ 0 < n.w₃ 1) := by
  have h1 := h.rest hex 0 0 0 1 le_rfl zero_le_one
  have h2 := h.rest hex 0 (-1) 0 0 le_rfl le_rfl
  have r1 := relu_nonneg (pre n.W₂ U 0 0 0 1 0)
  have r2 := relu_nonneg (pre n.W₂ U 0 0 0 1 1)
  have s1 := relu_nonneg (pre n.W₂ U 0 (-1) 0 0 0)
  have s2 := relu_nonneg (pre n.W₂ U 0 (-1) 0 0 1)
  rcases lt_trichotomy (n.w₃ 0) 0 with h0 | h0 | h0
  · right
    refine ⟨h0, ?_⟩
    by_contra hn
    push_neg at hn
    nlinarith [mul_nonneg (neg_nonneg.mpr h0.le) r1, mul_nonneg (neg_nonneg.mpr hn) r2]
  · rw [h0] at h1 h2
    exfalso
    rcases le_total 0 (n.w₃ 1) with h' | h'
    · nlinarith [mul_nonneg h' s2]
    · nlinarith [mul_nonneg (neg_nonneg.mpr h') r2]
  · left
    refine ⟨h0, ?_⟩
    by_contra hn
    push_neg at hn
    nlinarith [mul_nonneg h0.le s1, mul_nonneg hn s2]

/-- Hidden permutation exchanging the two base neurons. -/
def q01 : Equiv.Perm (Fin 3) where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma cI_scaleSecond (W : Fin 3 → Fin 6 → ℝ) (s : Fin 3 → ℝ) (U : Code) (a b : ℝ) (k : Fin 3) :
    codeIntercept (fun k j => s k * W k j) U a b k = s k * codeIntercept W U a b k := by
  unfold codeIntercept
  ring

lemma CompAt.scale {U : Code} {n : Network 4 6 3} (h : CompAt U n 2)
    (h0 : 0 < n.w₃ 0) (h1 : n.w₃ 1 < 0) :
    BaseForm U (scaleSecond n ![n.w₃ 0, -n.w₃ 1, 1 / n.W₂ 2 0]) := by
  have hα := h.pos.ne'
  have hW2 : (scaleSecond n ![n.w₃ 0, -n.w₃ 1, 1 / n.W₂ 2 0]).W₂ =
      fun k j => (![n.w₃ 0, -n.w₃ 1, 1 / n.W₂ 2 0] : Fin 3 → ℝ) k * n.W₂ k j := rfl
  refine ⟨h.hW, zb_scaleSecond h.hb _, ?_, ?_, ?_, ?_⟩
  · funext k
    show n.w₃ k / (![n.w₃ 0, -n.w₃ 1, 1 / n.W₂ 2 0] : Fin 3 → ℝ) k = (![1, -1, 1] : Fin 3 → ℝ) k
    fin_cases k
    · show n.w₃ 0 / n.w₃ 0 = 1
      exact div_self h0.ne'
    · show n.w₃ 1 / -n.w₃ 1 = -1
      rw [div_neg, div_self h1.ne]
    · show n.w₃ 2 / (1 / n.W₂ 2 0) = 1
      rw [div_div_eq_mul_div, div_one]
      exact h.one
  · show 1 / n.W₂ 2 0 * n.W₂ 2 0 = 1
    exact one_div_mul_cancel hα
  · show 1 / n.W₂ 2 0 * n.W₂ 2 1 = -1
    have e1 : n.W₂ 2 1 = -n.W₂ 2 0 := by linarith [h.sum]
    rw [e1, mul_neg, one_div_mul_cancel hα]
  · intro a b
    rw [hW2, cI_scaleSecond, h.cI]
    show 1 / n.W₂ 2 0 * (n.W₂ 2 0 * (a - b)) = a - b
    rw [← mul_assoc, one_div_mul_cancel hα, one_mul]

theorem norm_second (x : Fib) (U : Code) (k0 : Fin 3) (h : CompAt U x.val k0) :
    ∃ y : Fib, Sym x y ∧ BaseForm U y.val := by
  let y1 := permuteHiddenFiber (Equiv.refl _) (Equiv.swap 2 k0) x
  have h1 : CompAt U y1.val 2 := h.permuteSecond _ 2 (Equiv.swap_apply_left 2 k0)
  have s1 : Sym x y1 := EqvGen.rel _ _ (SymmetryStep.hidden x (Equiv.refl _) (Equiv.swap 2 k0))
  have key : ∀ z : Fib, CompAt U z.val 2 → 0 < z.val.w₃ 0 → z.val.w₃ 1 < 0 →
      ∃ y : Fib, Sym z y ∧ BaseForm U y.val := by
    intro z hz h0 h1
    have hs : ∀ k, 0 < (![z.val.w₃ 0, -z.val.w₃ 1, 1 / z.val.W₂ 2 0] : Fin 3 → ℝ) k := by
      intro k
      fin_cases k
      · exact h0
      · show 0 < -z.val.w₃ 1
        linarith
      · show 0 < 1 / z.val.W₂ 2 0
        exact one_div_pos.mpr hz.pos
    exact ⟨scaleSecondFiber _ hs z, EqvGen.rel _ _ (SymmetryStep.second z _ hs), hz.scale h0 h1⟩
  rcases h1.signs y1.property with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
  · obtain ⟨y, hy, hB⟩ := key y1 h1 h0 h1'
    exact ⟨y, EqvGen.trans _ _ _ s1 hy, hB⟩
  · let y2 := permuteHiddenFiber (Equiv.refl _) q01 y1
    have h2 : CompAt U y2.val 2 := h1.permuteSecond q01 2 rfl
    have s2 : Sym y1 y2 := EqvGen.rel _ _ (SymmetryStep.hidden y1 (Equiv.refl _) q01)
    obtain ⟨y, hy, hB⟩ := key y2 h2 h1' h0
    exact ⟨y, EqvGen.trans _ _ _ s1 (EqvGen.trans _ _ _ s2 hy), hB⟩

/-- **Normalization.** Every zero-bias exact (6,3) network is related by genuine symmetries
to an exact network in base form over an invertible anchor code. -/
theorem normalize (x : Fib) (hz : x.val.HasZeroBiases) :
    ∃ U : Code, cdet U ≠ 0 ∧ ∃ y : Fib, Sym x y ∧ BaseForm U y.val := by
  obtain ⟨U, hdet, y1, s1, hW, hz1⟩ := norm_first x hz
  obtain ⟨U', hdet', y2, s2, k0, hc⟩ := norm_orient y1 U hdet hW hz1
  obtain ⟨y3, s3, hB⟩ := norm_second y2 U' k0 hc
  exact ⟨U', hdet', y3, EqvGen.trans _ _ _ s1 (EqvGen.trans _ _ _ s2 s3), hB⟩

#print axioms normalize

end MaxCaterpillar.Fiber.C63
