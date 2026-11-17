import MaxCaterpillar.Fiber.Count65.Paired.CodeEndpointNetwork

/-! # The feature cone of a paired first hidden layer

For `W₁ = pairedRows U` with `codeDet U ≠ 0` and zero biases, the six first-hidden-layer
activations range exactly over the cone `InK`. Exactness of the network is therefore the
identity `KSum W w φ = target U φ` on that cone (`exact_iff`).
-/
set_option autoImplicit false
noncomputable section
namespace MaxCaterpillar.Fiber.C64
open BigOperators Frontier
open MaxCaterpillar.Fiber.Count65.Paired

abbrev Feat := Fin 6 → ℝ

/-- The value of a second-layer row on a feature vector. -/
def dot (l φ : Feat) : ℝ := ∑ j, l j * φ j

lemma dot_eq (l φ : Feat) :
    dot l φ = l 0*φ 0 + l 1*φ 1 + l 2*φ 2 + l 3*φ 3 + l 4*φ 4 + l 5*φ 5 := by
  rw [dot, Fin.sum_univ_six]

lemma dot_add (l l' φ : Feat) : dot (l + l') φ = dot l φ + dot l' φ := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_sub (l l' φ : Feat) : dot (l - l') φ = dot l φ - dot l' φ := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_neg (l φ : Feat) : dot (-l) φ = -dot l φ := by
  simp [dot, Finset.sum_neg_distrib]

lemma dot_smul (c : ℝ) (l φ : Feat) : dot (c • l) φ = c * dot l φ := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_zero (φ : Feat) : dot 0 φ = 0 := by
  simp [dot]

/-- The cone of attainable feature vectors: nonnegative, and the two signed code pairs
are never simultaneously active. -/
def InK (φ : Feat) : Prop := (∀ j, 0 ≤ φ j) ∧ φ 2 * φ 3 = 0 ∧ φ 4 * φ 5 = 0

lemma relu_mul_relu_neg (v : ℝ) : relu v * relu (-v) = 0 := by
  rcases le_total 0 v with h | h
  · rw [relu_of_nonpos (neg_nonpos.mpr h), mul_zero]
  · rw [relu_of_nonpos h, zero_mul]

lemma relu_sub_of_mul_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b = 0) :
    relu (a-b) = a ∧ relu (-(a-b)) = b := by
  rcases mul_eq_zero.mp h with h0 | h0
  · rw [h0]
    constructor
    · rw [relu_of_nonpos (by linarith)]
    · rw [relu_of_nonneg (by linarith)]; ring
  · rw [h0]
    constructor
    · rw [relu_of_nonneg (by linarith)]; ring
    · rw [relu_of_nonpos (by linarith)]

lemma endpointFeature_inK (U : Fin 2 → Fin 2 → ℝ) (x : Point 4) :
    InK (endpointFeature U x) := by
  refine ⟨fun j => relu_nonneg _, ?_, ?_⟩
  · rw [congrFun (endpointFeature_eq U x) 2, congrFun (endpointFeature_eq U x) 3]
    exact relu_mul_relu_neg _
  · rw [congrFun (endpointFeature_eq U x) 4, congrFun (endpointFeature_eq U x) 5]
    exact relu_mul_relu_neg _

/-- An input realizing a prescribed feature vector. -/
def kPoint (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) : Point 4 :=
  ![inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5)+φ 0,
    inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5),
    inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)+φ 1,
    inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)]

lemma endpointFeature_kPoint (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0)
    (φ : Feat) (hφ : InK φ) : endpointFeature U (kPoint U φ) = φ := by
  obtain ⟨h1, h2, h3, h4⟩ := inverseCode_rightInverse U hU
  have e0 : anchorCodeValue U (kPoint U φ) 0 = φ 2 - φ 3 := by
    change U 0 0 * (inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5)) +
      U 0 1 * (inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)) = _
    linear_combination (φ 2 - φ 3) * h1 + (φ 4 - φ 5) * h2
  have e1 : anchorCodeValue U (kPoint U φ) 1 = φ 4 - φ 5 := by
    change U 1 0 * (inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5)) +
      U 1 1 * (inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)) = _
    linear_combination (φ 2 - φ 3) * h3 + (φ 4 - φ 5) * h4
  have x01 : kPoint U φ 0 - kPoint U φ 1 = φ 0 := by
    change (inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5)+φ 0) -
      (inverseCode U 0 0*(φ 2-φ 3)+inverseCode U 0 1*(φ 4-φ 5)) = φ 0
    ring
  have x23 : kPoint U φ 2 - kPoint U φ 3 = φ 1 := by
    change (inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)+φ 1) -
      (inverseCode U 1 0*(φ 2-φ 3)+inverseCode U 1 1*(φ 4-φ 5)) = φ 1
    ring
  have p1 := relu_sub_of_mul_zero (hφ.1 2) (hφ.1 3) hφ.2.1
  have p2 := relu_sub_of_mul_zero (hφ.1 4) (hφ.1 5) hφ.2.2
  rw [endpointFeature_eq, e0, e1, x01, x23, relu_of_nonneg (hφ.1 0),
    relu_of_nonneg (hφ.1 1), p1.1, p1.2, p2.1, p2.2]
  funext j
  fin_cases j <;> rfl

/-- The ordinary network with paired first hidden layer, zero biases, second-layer rows
`W` and output weights `w`. -/
def cfgNet {m : ℕ} (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ) :
    Network 4 6 m where
  W₁ := pairedRows U
  b₁ := 0
  W₂ := W
  b₂ := 0
  w₃ := w
  b₃ := 0

/-- The function of the last two layers on feature vectors. -/
def KSum {m : ℕ} (W : Fin m → Feat) (w : Fin m → ℝ) (φ : Feat) : ℝ :=
  ∑ k, w k * relu (dot (W k) φ)

/-- MAX4 written on feature vectors. -/
def target (U : Fin 2 → Fin 2 → ℝ) (φ : Feat) : ℝ :=
  max (dot (leftEndpointRow U) φ) (dot (baselineRow U) φ)

/-- Exactness as an identity on the feature cone. -/
def ExactK {m : ℕ} (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ) : Prop :=
  ∀ φ, InK φ → KSum W w φ = target U φ

lemma cfgNet_eval {m : ℕ} (U : Fin 2 → Fin 2 → ℝ) (W : Fin m → Feat) (w : Fin m → ℝ)
    (x : Point 4) : (cfgNet U W w).eval x = KSum W w (endpointFeature U x) := by
  simp [Network.eval, cfgNet, KSum, dot, endpointFeature]

lemma maximum_eq_target (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0) (x : Point 4) :
    Maximum 4 x = target U (endpointFeature U x) := by
  have h1 := leftEndpointRow_form U hU x
  have h2 := baselineRow_form U hU x
  unfold endpointForm at h1 h2
  rw [Maximum_four]
  unfold target dot
  rw [h1, h2]

/-- A network with paired first hidden layer and zero biases is exact iff its last two
layers satisfy the cone identity. -/
theorem exact_iff {m : ℕ} (U : Fin 2 → Fin 2 → ℝ) (hU : codeDet U ≠ 0)
    (W : Fin m → Feat) (w : Fin m → ℝ) :
    (∀ x, (cfgNet U W w).eval x = Maximum 4 x) ↔ ExactK U W w := by
  constructor
  · intro h φ hφ
    have := h (kPoint U φ)
    rw [cfgNet_eval, maximum_eq_target U hU, endpointFeature_kPoint U hU φ hφ] at this
    exact this
  · intro h x
    rw [cfgNet_eval, maximum_eq_target U hU]
    exact h _ (endpointFeature_inK U x)

lemma cfgNet_of_zeroBias {m : ℕ} (net : Network 4 6 m) (U : Fin 2 → Fin 2 → ℝ)
    (hW : net.W₁ = pairedRows U) (hb : net.HasZeroBiases) :
    net = cfgNet U net.W₂ net.w₃ := by
  obtain ⟨h1, h2, h3⟩ := hb
  cases net
  simp only [cfgNet] at *
  subst hW h1 h2 h3
  rfl

#print axioms exact_iff
end MaxCaterpillar.Fiber.C64
