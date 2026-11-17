import MaxCaterpillar.Fiber.Count65.Paired.PhysicalAtoms
import MaxCaterpillar.Fiber.Basic
import research.sN.fiber_counts.c63.Base

/-! # Normal forms of exact (6,3) networks over a paired first matrix

`BaseForm U n`: first matrix `pairedRows U`, zero biases, output weights `(1,-1,1)`, and
second-hidden-layer neuron `2` computes `max(x0,x1) - max(x2,x3)`.
An exact network in base form is in signed form `SForm`, split form `P1Form`, or hybrid
form `P2Form`; each of the three forms is exact.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.C63

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Count65.Paired

abbrev Code := Fin 2 → Fin 2 → ℝ

lemma relu_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : relu (c * u) = c * relu u := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    simp [relu]
  · exact relu_mul_pos h u

/-- Second-hidden-layer preactivation in pair coordinates `a = x1`, `b = x3`,
`q = relu (x0 - x1)`, `r = relu (x2 - x3)`. -/
noncomputable def pre (W : Fin 3 → Fin 6 → ℝ) (U : Code) (a b q r : ℝ) (k : Fin 3) : ℝ :=
  codeIntercept W U a b k + W k 0 * q + W k 1 * r

lemma vec4 (a b c d : ℝ) (x : Point 4) :
    (∑ i, (![a, b, c, d] : Point 4) i * x i) = a * x 0 + b * x 1 + c * x 2 + d * x 3 := by
  rw [Fin.sum_univ_four]
  rfl

lemma row0 (U : Code) (x : Point 4) : (∑ i, pairedRows U 0 i * x i) = x 0 - x 1 := by
  have h : pairedRows U 0 = ![1, -1, 0, 0] := rfl
  rw [h, vec4]
  ring

lemma row1 (U : Code) (x : Point 4) : (∑ i, pairedRows U 1 i * x i) = x 2 - x 3 := by
  have h : pairedRows U 1 = ![0, 0, 1, -1] := rfl
  rw [h, vec4]
  ring

lemma row2 (U : Code) (x : Point 4) :
    (∑ i, pairedRows U 2 i * x i) = U 0 0 * x 1 + U 0 1 * x 3 := by
  have h : pairedRows U 2 = ![0, U 0 0, 0, U 0 1] := rfl
  rw [h, vec4]
  ring

lemma row3 (U : Code) (x : Point 4) :
    (∑ i, pairedRows U 3 i * x i) = -(U 0 0 * x 1 + U 0 1 * x 3) := by
  have h : pairedRows U 3 = ![0, -U 0 0, 0, -U 0 1] := rfl
  rw [h, vec4]
  ring

lemma row4 (U : Code) (x : Point 4) :
    (∑ i, pairedRows U 4 i * x i) = U 1 0 * x 1 + U 1 1 * x 3 := by
  have h : pairedRows U 4 = ![0, U 1 0, 0, U 1 1] := rfl
  rw [h, vec4]
  ring

lemma row5 (U : Code) (x : Point 4) :
    (∑ i, pairedRows U 5 i * x i) = -(U 1 0 * x 1 + U 1 1 * x 3) := by
  have h : pairedRows U 5 = ![0, -U 1 0, 0, -U 1 1] := rfl
  rw [h, vec4]
  ring

/-- The first-hidden-layer features feed neuron `k` exactly through `pre`. -/
lemma inner_eq (W : Fin 3 → Fin 6 → ℝ) (U : Code) (x : Point 4) (k : Fin 3) :
    (∑ j, W k j * relu (∑ i, pairedRows U j i * x i)) =
      pre W U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) k := by
  rw [Fin.sum_univ_six, row0, row1, row2, row3, row4, row5]
  unfold pre codeIntercept
  ring

/-- The absolute zero-bias evaluation used by the component label. -/
noncomputable def absEval (n : Network 4 6 3) (x : Point 4) : ℝ :=
  ∑ k, |n.w₃ k| * relu (∑ j, n.W₂ k j * relu (∑ i, n.W₁ j i * x i))

lemma eval_eq (n : Network 4 6 3) (U : Code) (hW : n.W₁ = pairedRows U)
    (hb : n.HasZeroBiases) (x : Point 4) :
    n.eval x = ∑ k, n.w₃ k *
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) k) := by
  rcases hb with ⟨h1, h2, h3⟩
  unfold Network.eval
  rw [hW, h1, h2, h3]
  simp only [Pi.zero_apply, add_zero, inner_eq]

lemma absEval_eq (n : Network 4 6 3) (U : Code) (hW : n.W₁ = pairedRows U) (x : Point 4) :
    absEval n x = ∑ k, |n.w₃ k| *
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) k) := by
  unfold absEval
  rw [hW]
  simp only [inner_eq]

lemma codeIntercept_smul (W : Fin 3 → Fin 6 → ℝ) (U : Code) {c : ℝ} (hc : 0 ≤ c)
    (a b : ℝ) (k : Fin 3) :
    codeIntercept W U (c * a) (c * b) k = c * codeIntercept W U a b k := by
  unfold codeIntercept
  have e1 : U 0 0 * (c * a) + U 0 1 * (c * b) = c * (U 0 0 * a + U 0 1 * b) := by ring
  have e2 : -(c * (U 0 0 * a + U 0 1 * b)) = c * (-(U 0 0 * a + U 0 1 * b)) := by ring
  have e3 : U 1 0 * (c * a) + U 1 1 * (c * b) = c * (U 1 0 * a + U 1 1 * b) := by ring
  have e4 : -(c * (U 1 0 * a + U 1 1 * b)) = c * (-(U 1 0 * a + U 1 1 * b)) := by ring
  rw [e1, e2, e3, e4, relu_mul_nonneg hc, relu_mul_nonneg hc, relu_mul_nonneg hc,
    relu_mul_nonneg hc]
  ring

lemma add_relu_sub (a c : ℝ) : a + relu (c - a) = max c a := by
  rcases le_total a c with h | h
  · rw [relu_of_nonneg (by linarith), max_eq_left h]
    ring
  · rw [relu_of_nonpos (by linarith), max_eq_right h]
    ring

/-- Base form: paired first matrix, zero biases, output weights `(1,-1,1)`, and the
comparison neuron at index `2`. -/
structure BaseForm (U : Code) (n : Network 4 6 3) : Prop where
  hW : n.W₁ = pairedRows U
  hb : n.HasZeroBiases
  hw : n.w₃ = ![1, -1, 1]
  c0 : n.W₂ 2 0 = 1
  c1 : n.W₂ 2 1 = -1
  cI : ∀ a b, codeIntercept n.W₂ U a b 2 = a - b

lemma BaseForm.pre2 {U : Code} {n : Network 4 6 3} (h : BaseForm U n) (a b q r : ℝ) :
    pre n.W₂ U a b q r 2 = (a + q) - (b + r) := by
  unfold pre
  rw [h.cI, h.c0, h.c1]
  ring

lemma BaseForm.eval {U : Code} {n : Network 4 6 3} (h : BaseForm U n) (x : Point 4) :
    n.eval x =
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 0) -
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 1) +
      relu (max (x 0) (x 1) - max (x 2) (x 3)) := by
  rw [eval_eq n U h.hW h.hb, Fin.sum_univ_three, h.hw, h.pre2, add_relu_sub, add_relu_sub]
  simp
  ring

lemma BaseForm.absEval {U : Code} {n : Network 4 6 3} (h : BaseForm U n) (x : Point 4) :
    absEval n x =
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 0) +
      relu (pre n.W₂ U (x 1) (x 3) (relu (x 0 - x 1)) (relu (x 2 - x 3)) 1) +
      relu (max (x 0) (x 1) - max (x 2) (x 3)) := by
  rw [absEval_eq n U h.hW, Fin.sum_univ_three, h.hw, h.pre2, add_relu_sub, add_relu_sub]
  simp

/-- The base identity of the two remaining neurons. -/
def BaseIdentity (U : Code) (W : Fin 3 → Fin 6 → ℝ) : Prop :=
  ∀ a b q r : ℝ, 0 ≤ q → 0 ≤ r → relu (pre W U a b q r 0) - relu (pre W U a b q r 1) = r + b

lemma BaseForm.exact_of_identity {U : Code} {n : Network 4 6 3} (h : BaseForm U n)
    (hid : BaseIdentity U n.W₂) : ∀ x, n.eval x = Maximum 4 x := by
  intro x
  rw [h.eval, hid _ _ _ _ (relu_nonneg _) (relu_nonneg _), Maximum_four]
  have e1 : relu (x 2 - x 3) + x 3 = max (x 2) (x 3) := by
    rw [add_comm]
    exact add_relu_sub _ _
  rw [e1, add_relu_sub]

lemma BaseForm.identity_of_exact {U : Code} {n : Network 4 6 3} (h : BaseForm U n)
    (hex : ∀ x, n.eval x = Maximum 4 x) : BaseIdentity U n.W₂ := by
  intro a b q r hq hr
  have hx := hex ![a + q, a, b + r, b]
  rw [h.eval, Maximum_four] at hx
  have e0 : (![a + q, a, b + r, b] : Point 4) 0 = a + q := rfl
  have e1 : (![a + q, a, b + r, b] : Point 4) 1 = a := rfl
  have e2 : (![a + q, a, b + r, b] : Point 4) 2 = b + r := rfl
  have e3 : (![a + q, a, b + r, b] : Point 4) 3 = b := rfl
  rw [e0, e1, e2, e3] at hx
  have eq' : a + q - a = q := by ring
  have er' : b + r - b = r := by ring
  rw [eq', er', relu_of_nonneg hq, relu_of_nonneg hr,
    max_eq_left (show a ≤ a + q by linarith), max_eq_left (show b ≤ b + r by linarith)] at hx
  have hm := add_relu_sub (b + r) (a + q)
  linarith

/-- Signed form. -/
structure SForm (U : Code) (n : Network 4 6 3) extends BaseForm U n : Prop where
  a0 : n.W₂ 0 0 = 0
  a1 : n.W₂ 0 1 = 1
  b0 : n.W₂ 1 0 = 0
  b1 : n.W₂ 1 1 = -1
  n1 : ∀ a b, codeIntercept n.W₂ U a b 0 = b
  n2neg : ∀ a b, b < 0 → codeIntercept n.W₂ U a b 1 = -b
  n2pos : ∀ a b, 0 ≤ b → codeIntercept n.W₂ U a b 1 ≤ 0

/-- Split form. -/
structure P1Form (U : Code) (n : Network 4 6 3) extends BaseForm U n : Prop where
  b1nn : 0 ≤ n.W₂ 1 1
  a1 : n.W₂ 0 1 = 1 + n.W₂ 1 1
  a0 : n.W₂ 0 0 = n.W₂ 1 0
  b0nn : 0 ≤ n.W₂ 1 0
  n1nn : ∀ a b, 0 ≤ codeIntercept n.W₂ U a b 0
  n2nn : ∀ a b, 0 ≤ codeIntercept n.W₂ U a b 1
  diff : ∀ a b, codeIntercept n.W₂ U a b 0 - codeIntercept n.W₂ U a b 1 = b

/-- Hybrid form. -/
structure P2Form (U : Code) (n : Network 4 6 3) extends BaseForm U n : Prop where
  a0 : n.W₂ 0 0 = 0
  a1 : n.W₂ 0 1 = 1
  b0 : n.W₂ 1 0 = 0
  b1 : n.W₂ 1 1 = 0
  n1nn : ∀ a b, 0 ≤ codeIntercept n.W₂ U a b 0
  star : ∀ a b, codeIntercept n.W₂ U a b 0 = b + relu (codeIntercept n.W₂ U a b 1)

theorem SForm.identity {U : Code} {n : Network 4 6 3} (h : SForm U n) :
    BaseIdentity U n.W₂ := by
  intro a b q r _ hr
  unfold pre
  rw [h.a0, h.a1, h.b0, h.b1, h.n1]
  have e := signed_pointwise b (codeIntercept n.W₂ U a b 1) r (h.n2neg a b) (h.n2pos a b) hr
  have e1 : b + 0 * q + 1 * r = b + r := by ring
  have e2 : codeIntercept n.W₂ U a b 1 + 0 * q + -1 * r = codeIntercept n.W₂ U a b 1 - r := by
    ring
  rw [e1, e2]
  exact e

theorem P1Form.identity {U : Code} {n : Network 4 6 3} (h : P1Form U n) :
    BaseIdentity U n.W₂ := by
  intro a b q r hq hr
  unfold pre
  rw [h.a0, h.a1]
  have e := split_pointwise (codeIntercept n.W₂ U a b 0) (codeIntercept n.W₂ U a b 1)
    (n.W₂ 1 0) (n.W₂ 1 1) q r (h.n1nn a b) (h.n2nn a b) h.b0nn h.b1nn hq hr
  rw [h.diff] at e
  exact e

theorem P2Form.identity {U : Code} {n : Network 4 6 3} (h : P2Form U n) :
    BaseIdentity U n.W₂ := by
  intro a b q r _ hr
  unfold pre
  rw [h.a0, h.a1, h.b0, h.b1]
  have e := hybrid_pointwise b (codeIntercept n.W₂ U a b 0) (codeIntercept n.W₂ U a b 1) r
    (h.star a b) (h.n1nn a b) hr
  have e1 : codeIntercept n.W₂ U a b 0 + 0 * q + 1 * r = codeIntercept n.W₂ U a b 0 + r := by
    ring
  have e2 : codeIntercept n.W₂ U a b 1 + 0 * q + 0 * r = codeIntercept n.W₂ U a b 1 := by ring
  rw [e1, e2]
  exact e

theorem SForm.exact {U : Code} {n : Network 4 6 3} (h : SForm U n) :
    ∀ x, n.eval x = Maximum 4 x := h.toBaseForm.exact_of_identity h.identity

theorem P1Form.exact {U : Code} {n : Network 4 6 3} (h : P1Form U n) :
    ∀ x, n.eval x = Maximum 4 x := h.toBaseForm.exact_of_identity h.identity

theorem P2Form.exact {U : Code} {n : Network 4 6 3} (h : P2Form U n) :
    ∀ x, n.eval x = Maximum 4 x := h.toBaseForm.exact_of_identity h.identity

/-- **Classification of base-form exact networks.** -/
theorem BaseForm.classify {U : Code} {n : Network 4 6 3} (h : BaseForm U n)
    (hex : ∀ x, n.eval x = Maximum 4 x) : SForm U n ∨ P1Form U n ∨ P2Form U n := by
  have hid := h.identity_of_exact hex
  have hcl := base_classification (E := ℝ × ℝ)
    (fun e => codeIntercept n.W₂ U e.1 e.2 0) (fun e => codeIntercept n.W₂ U e.1 e.2 1)
    (fun e => e.2) (n.W₂ 0 0) (n.W₂ 0 1) (n.W₂ 1 0) (n.W₂ 1 1)
    (fun c hc e => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact codeIntercept_smul _ _ hc _ _ _)
    (fun c hc e => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact codeIntercept_smul _ _ hc _ _ _)
    (fun c e => by simp only [Prod.smul_snd, smul_eq_mul])
    ⟨(0, 1), by norm_num⟩
    (fun e q r hq hr => hid e.1 e.2 q r hq hr)
  rcases hcl with ⟨g2, g1, a1, a2, hN1, hN2a, hN2b⟩ | ⟨g2, g1, a12, a2, hN1, hst, hor⟩
  · exact Or.inl
      { toBaseForm := h, a0 := a1, a1 := g1, b0 := a2, b1 := g2,
        n1 := fun a b => hN1 (a, b), n2neg := fun a b => hN2a (a, b),
        n2pos := fun a b => hN2b (a, b) }
  · rcases hor with hnn | ⟨g20, a20⟩
    · refine Or.inr (Or.inl
        { toBaseForm := h, b1nn := g2, a1 := g1, a0 := a12, b0nn := a2,
          n1nn := fun a b => hN1 (a, b), n2nn := fun a b => hnn (a, b),
          diff := fun a b => ?_ })
      have e := hst (a, b)
      have e2 := hnn (a, b)
      simp only at e e2
      rw [relu_of_nonneg e2] at e
      linarith
    · refine Or.inr (Or.inr
        { toBaseForm := h, a0 := by rw [a12, a20], a1 := by rw [g1, g20, add_zero],
          b0 := a20, b1 := g20, n1nn := fun a b => hN1 (a, b),
          star := fun a b => hst (a, b) })

end MaxCaterpillar.Fiber.C63
