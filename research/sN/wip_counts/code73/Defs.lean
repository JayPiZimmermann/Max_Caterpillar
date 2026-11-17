import research.sN.fiber_padding.Paths
import MaxCaterpillar.Frontier.Constructions

/-! # Seven-row paired networks with an arbitrary invertible code

Interface definitions `P7Form`, `P7FormId`, `ref73` (copied verbatim from the assessment) and
the explicit parametrization `p7 U α β r g h` used by the code moves.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

def P7Form (net : Network 4 7 3) : Prop := net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧ α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧ net.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧ net.W₂ 2 = ![1, -1, α, -α, β, -β, 0]

def P7FormId (net : Network 4 7 3) : Prop := net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, 1, 0, 0] ∧ net.W₁ 3 = ![0, -1, 0, 0] ∧ net.W₁ 4 = ![0, 0, 0, 1] ∧ net.W₁ 5 = ![0, 0, 0, -1] ∧ net.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]

noncomputable def ref73 : ExactFiber 4 7 3 := ⟨maxFourNet.padFirst 1, fun x => (Network.padFirst_eval 1 maxFourNet x).trans (maxFourNet_eval x)⟩

/-! ## Explicit parametrization -/

abbrev Code := Fin 2 → Fin 2 → ℝ

def cdet (U : Code) : ℝ := U 0 0 * U 1 1 - U 0 1 * U 1 0

/-- The value of code row `i` at `x`. -/
def cl (U : Code) (i : Fin 2) (x : Point 4) : ℝ := U i 0 * x 1 + U i 1 * x 3

/-- The seven first-hidden-layer preactivations. -/
def pre1 (U : Code) (r x : Point 4) : Fin 7 → ℝ :=
  ![x 0 - x 1, x 2 - x 3, cl U 0 x, -cl U 0 x, cl U 1 x, -cl U 1 x, lin r x]

/-- A base neuron preactivation with coefficient vector `g`. -/
noncomputable def bf (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (x : Point 4) : ℝ :=
  ∑ j, g j * relu (pre1 U r x j)

/-- The base identity. -/
def BaseId (U : Code) (r : Point 4) (g h : Fin 7 → ℝ) : Prop :=
  ∀ x : Point 4, relu (bf U r g x) - relu (bf U r h x) = max (x 2) (x 3)

/-- The dual equations of the comparator. -/
def Dual (U : Code) (α β : ℝ) : Prop :=
  α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1

def rows (U : Code) (r : Point 4) : Fin 7 → Point 4 :=
  ![![1, -1, 0, 0], ![0, 0, 1, -1], ![0, U 0 0, 0, U 0 1], ![0, -U 0 0, 0, -U 0 1],
    ![0, U 1 0, 0, U 1 1], ![0, -U 1 0, 0, -U 1 1], r]

def cmp (α β : ℝ) : Fin 7 → ℝ := ![1, -1, α, -α, β, -β, 0]

def p7 (U : Code) (α β : ℝ) (r : Point 4) (g h : Fin 7 → ℝ) : Network 4 7 3 where
  W₁ := rows U r
  b₁ := 0
  W₂ := ![g, h, cmp α β]
  b₂ := 0
  w₃ := ![1, -1, 1]
  b₃ := 0

lemma vec4 (a b c d : ℝ) (x : Point 4) :
    (∑ i, (![a, b, c, d] : Point 4) i * x i) = a * x 0 + b * x 1 + c * x 2 + d * x 3 := by
  rw [Fin.sum_univ_four]
  rfl

lemma rows_apply (U : Code) (r x : Point 4) (j : Fin 7) :
    (∑ i, rows U r j i * x i) = pre1 U r x j := by
  fin_cases j
  · show (∑ i, (![1, -1, 0, 0] : Point 4) i * x i) = x 0 - x 1
    rw [vec4]; ring
  · show (∑ i, (![0, 0, 1, -1] : Point 4) i * x i) = x 2 - x 3
    rw [vec4]; ring
  · show (∑ i, (![0, U 0 0, 0, U 0 1] : Point 4) i * x i) = U 0 0 * x 1 + U 0 1 * x 3
    rw [vec4]; ring
  · show (∑ i, (![0, -U 0 0, 0, -U 0 1] : Point 4) i * x i) = -(U 0 0 * x 1 + U 0 1 * x 3)
    rw [vec4]; ring
  · show (∑ i, (![0, U 1 0, 0, U 1 1] : Point 4) i * x i) = U 1 0 * x 1 + U 1 1 * x 3
    rw [vec4]; ring
  · show (∑ i, (![0, -U 1 0, 0, -U 1 1] : Point 4) i * x i) = -(U 1 0 * x 1 + U 1 1 * x 3)
    rw [vec4]; ring
  · rfl

lemma sum7 (f : Fin 7 → ℝ) :
    (∑ j, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring_nf
  rfl

lemma add_relu_sub' (a c : ℝ) : a + relu (c - a) = max c a := by
  rcases le_total a c with h | h
  · rw [relu_of_nonneg (by linarith), max_eq_left h]; ring
  · rw [relu_of_nonpos (by linarith), max_eq_right h]; ring

/-- The comparator computes `max(x0,x1) - max(x2,x3)`. -/
lemma cmp_value (U : Code) (α β : ℝ) (hd : Dual U α β) (r x : Point 4) :
    (∑ j, cmp α β j * relu (pre1 U r x j)) = max (x 0) (x 1) - max (x 2) (x 3) := by
  rw [sum7]
  simp only [cmp, pre1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_succ]
  have e3 : (![1, -1, α, -α, β, -β, 0] : Fin 7 → ℝ) 3 = -α := rfl
  have e4 : (![1, -1, α, -α, β, -β, 0] : Fin 7 → ℝ) 4 = β := rfl
  have e5 : (![1, -1, α, -α, β, -β, 0] : Fin 7 → ℝ) 5 = -β := rfl
  have e6 : (![1, -1, α, -α, β, -β, 0] : Fin 7 → ℝ) 6 = 0 := rfl
  have f3 : (![x 0 - x 1, x 2 - x 3, cl U 0 x, -cl U 0 x, cl U 1 x, -cl U 1 x, lin r x] :
      Fin 7 → ℝ) 3 = -cl U 0 x := rfl
  have f4 : (![x 0 - x 1, x 2 - x 3, cl U 0 x, -cl U 0 x, cl U 1 x, -cl U 1 x, lin r x] :
      Fin 7 → ℝ) 4 = cl U 1 x := rfl
  have f5 : (![x 0 - x 1, x 2 - x 3, cl U 0 x, -cl U 0 x, cl U 1 x, -cl U 1 x, lin r x] :
      Fin 7 → ℝ) 5 = -cl U 1 x := rfl
  have f6 : (![x 0 - x 1, x 2 - x 3, cl U 0 x, -cl U 0 x, cl U 1 x, -cl U 1 x, lin r x] :
      Fin 7 → ℝ) 6 = lin r x := rfl
  rw [e3, e4, e5, e6, f3, f4, f5, f6]
  have h0 := relu_sub_relu_neg (cl U 0 x)
  have h1 := relu_sub_relu_neg (cl U 1 x)
  have hA := add_relu_sub' (x 1) (x 0)
  have hB := add_relu_sub' (x 3) (x 2)
  obtain ⟨d1, d2⟩ := hd
  have hl : α * cl U 0 x + β * cl U 1 x = x 1 - x 3 := by
    unfold cl
    linear_combination x 1 * d1 + x 3 * d2
  linear_combination α * h0 + β * h1 + hl + hA - hB

lemma p7_eval (U : Code) (α β : ℝ) (hd : Dual U α β) (r : Point 4) (g h : Fin 7 → ℝ)
    (x : Point 4) :
    (p7 U α β r g h).eval x =
      relu (bf U r g x) - relu (bf U r h x) + relu (max (x 0) (x 1) - max (x 2) (x 3)) := by
  unfold Network.eval
  simp only [p7, Pi.zero_apply, add_zero, rows_apply]
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [cmp_value U α β hd r x]
  unfold bf
  ring

theorem p7_exact {U : Code} {α β : ℝ} (hd : Dual U α β) {r : Point 4} {g h : Fin 7 → ℝ}
    (hb : BaseId U r g h) : ∀ x, (p7 U α β r g h).eval x = Maximum 4 x := by
  intro x
  rw [p7_eval U α β hd, hb x, Maximum_four]
  have e := add_relu_sub' (max (x 2) (x 3)) (max (x 0) (x 1))
  linarith [max_comm (max (x 0) (x 1)) (max (x 2) (x 3))]

theorem baseId_of_exact {U : Code} {α β : ℝ} (hd : Dual U α β) {r : Point 4}
    {g h : Fin 7 → ℝ} (he : ∀ x, (p7 U α β r g h).eval x = Maximum 4 x) : BaseId U r g h := by
  intro x
  have hx := he x
  rw [p7_eval U α β hd, Maximum_four] at hx
  have e := add_relu_sub' (max (x 2) (x 3)) (max (x 0) (x 1))
  linarith [max_comm (max (x 0) (x 1)) (max (x 2) (x 3))]

/-- The exact network `p7 U α β r g h` as a point of the fiber. -/
noncomputable def P (U : Code) (α β : ℝ) (r : Point 4) (g h : Fin 7 → ℝ)
    (hd : Dual U α β) (hb : BaseId U r g h) : ExactFiber 4 7 3 :=
  ⟨p7 U α β r g h, p7_exact hd hb⟩

/-- Component of the symmetry quotient. -/
noncomputable def qc (net : ExactFiber 4 7 3) : ConnectedComponents (SymmetryQuotient 4 7 3) :=
  ConnectedComponents.mk (quotientMk net)

end MaxCaterpillar.Fiber.WipCode73
