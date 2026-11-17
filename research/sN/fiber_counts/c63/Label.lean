import MaxCaterpillar.Fiber.Bias
import research.sN.fiber_counts.c63.Normalize

/-! # A continuous symmetric invariant with a gap

`Phi n` sums the absolute zero-bias evaluation `Σ_k |w₃ k| relu(preactivation_k)` over all
coordinate permutations of the test point `(0,0,1,-1)`. It ignores biases, is invariant
under all genuine symmetries, equals the constant `cS` on signed-form networks and is at
least `cS + 2` on split-form and hybrid-form networks.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired

/-- The test point. -/
def x0 : Point 4 := ![0, 0, 1, -1]

/-- The invariant. -/
noncomputable def Phi (n : Network 4 6 3) : ℝ :=
  ∑ π : Equiv.Perm (Fin 4), absEval n (fun i => x0 (π i))

/-- The absolute evaluation of every signed-form network. -/
noncomputable def psiS (x : Point 4) : ℝ :=
  |max (x 2) (x 3)| + relu (max (x 0) (x 1) - max (x 2) (x 3))

/-- The value of the invariant on signed-form networks. -/
noncomputable def cS : ℝ := ∑ π : Equiv.Perm (Fin 4), psiS (fun i => x0 (π i))

/-! ## Invariance -/

lemma absEval_scaleFirst (n : Network 4 6 3) (s : Fin 6 → ℝ) (hs : ∀ j, 0 < s j)
    (x : Point 4) : absEval (scaleFirst n s) x = absEval n x := by
  have hin : ∀ k, (∑ j, n.W₂ k j / s j * relu (∑ i, s j * n.W₁ j i * x i)) =
      ∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x i) := by
    intro k
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (∑ i, s j * n.W₁ j i * x i) = s j * ∑ i, n.W₁ j i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, relu_mul_pos (hs j), ← mul_assoc, div_mul_cancel _ (hs j).ne']
  show (∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j / s j * relu (∑ i, s j * n.W₁ j i * x i))) =
    ∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x i))
  simp only [hin]

lemma absEval_scaleSecond (n : Network 4 6 3) (s : Fin 3 → ℝ) (hs : ∀ k, 0 < s k)
    (x : Point 4) : absEval (scaleSecond n s) x = absEval n x := by
  show (∑ k, |n.w₃ k / s k| * relu (∑ j, s k * n.W₂ k j * relu (∑ i, n.W₁ j i * x i))) =
    ∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x i))
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (∑ j, s k * n.W₂ k j * relu (∑ i, n.W₁ j i * x i)) =
      s k * ∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, relu_mul_pos (hs k), abs_div, abs_of_pos (hs k), ← mul_assoc,
    div_mul_cancel _ (hs k).ne']

lemma absEval_permuteHidden (n : Network 4 6 3) (p : Equiv.Perm (Fin 6))
    (q : Equiv.Perm (Fin 3)) (x : Point 4) :
    absEval (permuteHidden n p q) x = absEval n x := by
  have hin : ∀ k, (∑ j, n.W₂ (q k) (p j) * relu (∑ i, n.W₁ (p j) i * x i)) =
      ∑ j, n.W₂ (q k) j * relu (∑ i, n.W₁ j i * x i) :=
    fun k => Fintype.sum_equiv p _ _ (fun _ => rfl)
  show (∑ k, |n.w₃ (q k)| * relu (∑ j, n.W₂ (q k) (p j) * relu (∑ i, n.W₁ (p j) i * x i))) =
    ∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x i))
  simp only [hin]
  exact Fintype.sum_equiv q _ _ (fun _ => rfl)

lemma absEval_permuteInputs (n : Network 4 6 3) (p : Equiv.Perm (Fin 4)) (x : Point 4) :
    absEval (permuteInputs n p) x = absEval n (fun i => x (p.symm i)) := by
  have hin : ∀ j, (∑ i, n.W₁ j (p i) * x i) = ∑ i, n.W₁ j i * x (p.symm i) :=
    fun j => Fintype.sum_equiv p _ _ (fun i => by rw [p.symm_apply_apply])
  show (∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j * relu (∑ i, n.W₁ j (p i) * x i))) =
    ∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x (p.symm i)))
  simp only [hin]

lemma Phi_permuteInputs (n : Network 4 6 3) (p : Equiv.Perm (Fin 4)) :
    Phi (permuteInputs n p) = Phi n := by
  unfold Phi
  simp only [absEval_permuteInputs]
  exact Fintype.sum_equiv (Equiv.mulRight p.symm)
    (fun π : Equiv.Perm (Fin 4) => absEval n (fun i => x0 (π (p.symm i))))
    (fun π : Equiv.Perm (Fin 4) => absEval n (fun i => x0 (π i))) (fun _ => rfl)

lemma Phi_step {x y : Fib} (h : SymmetryStep x y) : Phi x.val = Phi y.val := by
  cases h with
  | first s hs =>
    show Phi x.val = Phi (scaleFirst x.val s)
    unfold Phi
    simp only [absEval_scaleFirst _ _ hs]
  | second s hs =>
    show Phi x.val = Phi (scaleSecond x.val s)
    unfold Phi
    simp only [absEval_scaleSecond _ _ hs]
  | hidden p q =>
    show Phi x.val = Phi (permuteHidden x.val p q)
    unfold Phi
    simp only [absEval_permuteHidden]
  | input p =>
    show Phi x.val = Phi (permuteInputs x.val p)
    rw [Phi_permuteInputs]

lemma Phi_sym {x y : Fib} (h : Sym x y) : Phi x.val = Phi y.val := by
  induction h with
  | rel _ _ h => exact Phi_step h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma Phi_zeroBias (x : Fib) : Phi (zeroBiasFiber x).val = Phi x.val := rfl

/-! ## Continuity -/

theorem continuous_absEval (x : Point 4) :
    Continuous (fun n : Network 4 6 3 => absEval n x) := by
  unfold absEval
  refine continuous_finset_sum _ fun k _ => ?_
  refine ((continuous_apply k).comp continuous_w₃).abs.mul ?_
  refine continuous_relu.comp ?_
  refine continuous_finset_sum _ fun j _ => ?_
  refine ((continuous_apply j).comp ((continuous_apply k).comp continuous_W₂)).mul ?_
  refine continuous_relu.comp ?_
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_apply i).comp ((continuous_apply j).comp continuous_W₁)).mul
    continuous_const

theorem continuous_Phi : Continuous Phi := by
  unfold Phi
  exact continuous_finset_sum _ fun π _ => continuous_absEval _

/-! ## Values on the three forms -/

lemma relu_add_relu_neg (u : ℝ) : relu u + relu (-u) = |u| := by
  rcases le_total 0 u with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith), abs_of_nonneg h, add_zero]
  · rw [relu_of_nonpos h, relu_of_nonneg (by linarith), abs_of_nonpos h, zero_add]

lemma SForm.absEval_eq {U : Code} {n : Network 4 6 3} (h : SForm U n) (x : Point 4) :
    absEval n x = psiS x := by
  rw [h.toBaseForm.absEval]
  unfold psiS pre
  rw [h.a0, h.a1, h.b0, h.b1, h.n1]
  have hr : 0 ≤ relu (x 2 - x 3) := relu_nonneg _
  have hB : x 3 + relu (x 2 - x 3) = max (x 2) (x 3) := add_relu_sub _ _
  have e1 : x 3 + 0 * relu (x 0 - x 1) + 1 * relu (x 2 - x 3) = max (x 2) (x 3) := by
    rw [← hB]; ring
  rw [e1]
  congr 1
  rcases lt_or_le (x 3) 0 with hx | hx
  · rw [h.n2neg _ _ hx]
    have e2 : -x 3 + 0 * relu (x 0 - x 1) + -1 * relu (x 2 - x 3) = -max (x 2) (x 3) := by
      rw [← hB]; ring
    rw [e2]
    exact relu_add_relu_neg _
  · have hn := h.n2pos (x 1) (x 3) hx
    have hB0 : 0 ≤ max (x 2) (x 3) := le_trans hx (le_max_right _ _)
    have hz : relu (codeIntercept n.W₂ U (x 1) (x 3) 1 + 0 * relu (x 0 - x 1) +
        -1 * relu (x 2 - x 3)) = 0 := relu_of_nonpos (by linarith)
    rw [hz, relu_of_nonneg hB0, abs_of_nonneg hB0, add_zero]

lemma absEval_lower {U : Code} {n : Network 4 6 3} (h : BaseForm U n)
    (hid : BaseIdentity U n.W₂)
    (hge : ∀ a b q r, 0 ≤ q → 0 ≤ r → r ≤ pre n.W₂ U a b q r 0) (x : Point 4) :
    psiS x ≤ absEval n x ∧
      2 * relu (x 2 - x 3) - max (x 2) (x 3) +
        relu (max (x 0) (x 1) - max (x 2) (x 3)) ≤ absEval n x := by
  rw [h.absEval]
  unfold psiS
  have hq : 0 ≤ relu (x 0 - x 1) := relu_nonneg _
  have hr : 0 ≤ relu (x 2 - x 3) := relu_nonneg _
  have hB : x 3 + relu (x 2 - x 3) = max (x 2) (x 3) := add_relu_sub _ _
  have h1 := hid (x 1) (x 3) _ _ hq hr
  have h2 := hge (x 1) (x 3) _ _ hq hr
  have h3 := le_relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 0)
  have h4 := relu_nonneg (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 0)
  have h5 := relu_nonneg (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 1)
  have habs : |max (x 2) (x 3)| ≤
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 0) +
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 1) := by
    rw [abs_le]
    constructor <;> linarith
  constructor <;> linarith

lemma P1Form.pre_ge {U : Code} {n : Network 4 6 3} (h : P1Form U n) (a b q r : ℝ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) : r ≤ pre n.W₂ U a b q r 0 := by
  unfold pre
  rw [h.a0, h.a1]
  nlinarith [mul_nonneg h.b0nn hq, mul_nonneg h.b1nn hr, h.n1nn a b]

lemma P2Form.pre_ge {U : Code} {n : Network 4 6 3} (h : P2Form U n) (a b q r : ℝ)
    (_hq : 0 ≤ q) (_hr : 0 ≤ r) : r ≤ pre n.W₂ U a b q r 0 := by
  unfold pre
  rw [h.a0, h.a1]
  nlinarith [h.n1nn a b]

lemma psiS_x0 : psiS x0 = 1 := by
  have e0 : x0 0 = 0 := rfl
  have e1 : x0 1 = 0 := rfl
  have e2 : x0 2 = 1 := rfl
  have e3 : x0 3 = -1 := rfl
  unfold psiS
  rw [e0, e1, e2, e3]
  norm_num [relu, max_def]

lemma lower_x0 : 2 * relu (x0 2 - x0 3) - max (x0 2) (x0 3) +
    relu (max (x0 0) (x0 1) - max (x0 2) (x0 3)) = 3 := by
  have e0 : x0 0 = 0 := rfl
  have e1 : x0 1 = 0 := rfl
  have e2 : x0 2 = 1 := rfl
  have e3 : x0 3 = -1 := rfl
  rw [e0, e1, e2, e3]
  norm_num [relu, max_def]

theorem SForm.Phi_eq {U : Code} {n : Network 4 6 3} (h : SForm U n) : Phi n = cS := by
  unfold Phi cS
  simp only [h.absEval_eq]

theorem Phi_ge_of_lower {n : Network 4 6 3}
    (hl : ∀ x : Point 4, psiS x ≤ absEval n x ∧
      2 * relu (x 2 - x 3) - max (x 2) (x 3) +
        relu (max (x 0) (x 1) - max (x 2) (x 3)) ≤ absEval n x) : cS + 2 ≤ Phi n := by
  have hsum : Phi n - cS =
      ∑ π : Equiv.Perm (Fin 4), (absEval n (fun i => x0 (π i)) - psiS (fun i => x0 (π i))) := by
    unfold Phi cS
    rw [Finset.sum_sub_distrib]
  have hone : absEval n (fun i => x0 ((1 : Equiv.Perm (Fin 4)) i)) -
      psiS (fun i => x0 ((1 : Equiv.Perm (Fin 4)) i)) ≤
      ∑ π : Equiv.Perm (Fin 4), (absEval n (fun i => x0 (π i)) - psiS (fun i => x0 (π i))) :=
    Finset.single_le_sum
      (f := fun π : Equiv.Perm (Fin 4) =>
        absEval n (fun i => x0 (π i)) - psiS (fun i => x0 (π i)))
      (fun π _ => sub_nonneg.mpr (hl _).1) (Finset.mem_univ 1)
  have hx : (fun i => x0 ((1 : Equiv.Perm (Fin 4)) i)) = x0 := rfl
  rw [hx, psiS_x0] at hone
  have h3 := (hl x0).2
  rw [lower_x0] at h3
  linarith

theorem P1Form.Phi_ge {U : Code} {n : Network 4 6 3} (h : P1Form U n) : cS + 2 ≤ Phi n :=
  Phi_ge_of_lower (absEval_lower h.toBaseForm h.identity h.pre_ge)

theorem P2Form.Phi_ge {U : Code} {n : Network 4 6 3} (h : P2Form U n) : cS + 2 ≤ Phi n :=
  Phi_ge_of_lower (absEval_lower h.toBaseForm h.identity h.pre_ge)

/-- **The gap.** On every exact (6,3) network the invariant is `cS` or at least `cS + 2`. -/
theorem Phi_dichotomy (x : Fib) : Phi x.val = cS ∨ cS + 2 ≤ Phi x.val := by
  obtain ⟨U, -, y, hs, hB⟩ := normalize (zeroBiasFiber x) x.val.zeroBias_hasZeroBiases
  have e : Phi x.val = Phi y.val := (Phi_zeroBias x).symm.trans (Phi_sym hs)
  rw [e]
  rcases hB.classify y.property with h | h | h
  · exact Or.inl h.Phi_eq
  · exact Or.inr h.Phi_ge
  · exact Or.inr h.Phi_ge

#print axioms Phi_dichotomy
#print axioms continuous_Phi

end MaxCaterpillar.Fiber.C63
