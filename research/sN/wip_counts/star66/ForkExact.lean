import research.sN.wip_counts.star66.ForkNet
import research.sN.wip_counts.sep66.SepForms
import MaxCaterpillar.Frontier.Constructions

/-! # The exact (6,6) fork network with `κ = 3/4`

`forkNet`: zero biases; first hidden layer `forkRows`, the normalized inward fork with
`α = β = 1/2`, `κ = 3/4` centred at `x₂` (its two fork rows scaled by `2` and `4`); second
hidden layer: two head neurons carrying `±(x₂ + (-U - V + 3Y₁ - 2Y₂)/2)` with output weights
`1, -1`, and four gates `Y₁ - U + V`, `Y₁ + U - V`, `Y₂ - 2Y₁ + U + V`, `Y₁ - U - V` with output
weights `1/2, 1/2, 1, -1/2`.

* `forkNet_exact`: it computes `Max4` on all real inputs (`fork_identity`);
* `forkNet_lowForkForm`: its first weight matrix is an inward fork with `κ < 1`
  (`LowForkForm`: the fork form of sep66 with `κ ≠ 1` strengthened to `κ < 1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace MaxCaterpillar.Fiber.WipStar66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipSep66
  MaxCaterpillar.Fiber.Count65

@[simp] lemma f6_0 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 0 = a :=
  rfl
@[simp] lemma f6_1 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 1 = b :=
  rfl
@[simp] lemma f6_2 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 2 = c :=
  rfl
@[simp] lemma f6_3 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 3 = d :=
  rfl
@[simp] lemma f6_4 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 4 = e :=
  rfl
@[simp] lemma f6_5 {α : Type*} (a b c d e f : α) : (![a, b, c, d, e, f] : Fin 6 → α) 5 = f :=
  rfl

/-! ## The first hidden layer -/

/-- The inward fork with `α = β = 1/2`, `κ = 3/4`, centred at `x₂`. -/
noncomputable def forkRows : Fin 6 → Fin 4 → ℝ :=
  ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2], ![-2, -2, 1, 3],
    ![0, 0, 1, 0], ![0, 0, -1, 0]]

/-- The six first-hidden-layer activations at zero bias. -/
noncomputable def forkVals (x : Point 4) : Fin 6 → ℝ :=
  ![relu (x 0 - x 2), relu (x 1 - x 2), relu (-x 0 - x 1 + 2 * x 3),
    relu (-2 * x 0 - 2 * x 1 + x 2 + 3 * x 3), relu (x 2), relu (-x 2)]

theorem forkRows_relu (x : Point 4) (j : Fin 6) :
    relu (∑ i, forkRows j i * x i) = forkVals x j := by
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp [forkRows, forkVals] <;> congr 1

/-! ## The network -/

/-- The signed lift: heads `±(x₂ + B)`, gates with output weights `1/2, 1/2, 1, -1/2`. -/
noncomputable def forkNet : Network 4 6 6 where
  W₁ := forkRows
  b₁ := 0
  W₂ := ![![-1/2, -1/2, 3/2, -1, 1, -1], ![1/2, 1/2, -3/2, 1, -1, 1],
    ![-1, 1, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0],
    ![1, 1, -2, 1, 0, 0], ![-1, -1, 1, 0, 0, 0]]
  b₂ := 0
  w₃ := ![1, -1, 1/2, 1/2, 1, -1/2]
  b₃ := 0

theorem forkNet_eval (x : Point 4) :
    2 * forkNet.eval x = 2 * x 2 + forkRHS (forkVals x 0) (forkVals x 1) (forkVals x 2)
      (forkVals x 3) := by
  simp only [Network.eval, forkNet, Pi.zero_apply, add_zero]
  simp_rw [forkRows_relu]
  simp only [Fin.sum_univ_six, f6_0, f6_1, f6_2, f6_3, f6_4, f6_5]
  unfold forkRHS
  set F0 := forkVals x 0
  set F1 := forkVals x 1
  set F2 := forkVals x 2
  set F3 := forkVals x 3
  set F4 := forkVals x 4
  set F5 := forkVals x 5
  have h4 : F4 - F5 = x 2 := relu_sub_relu_neg (x 2)
  set T := -1/2 * F0 + -1/2 * F1 + 3/2 * F2 + -1 * F3 + (F4 - F5) with hT
  have hh := relu_sub_relu_neg T
  have e0 : relu (-1/2 * F0 + -1/2 * F1 + 3/2 * F2 + -1 * F3 + 1 * F4 + -1 * F5) = relu T := by
    congr 1
    rw [hT]
    ring
  have e1 : relu (1/2 * F0 + 1/2 * F1 + -3/2 * F2 + 1 * F3 + -1 * F4 + 1 * F5) = relu (-T) := by
    congr 1
    rw [hT]
    ring
  have g1 : relu (-1 * F0 + 1 * F1 + 1 * F2 + 0 * F3 + 0 * F4 + 0 * F5) =
      relu (F2 - F0 + F1) := by
    congr 1
    ring
  have g2 : relu (1 * F0 + -1 * F1 + 1 * F2 + 0 * F3 + 0 * F4 + 0 * F5) =
      relu (F2 + F0 - F1) := by
    congr 1
    ring
  have g3 : relu (1 * F0 + 1 * F1 + -2 * F2 + 1 * F3 + 0 * F4 + 0 * F5) =
      relu (F3 - 2 * F2 + F0 + F1) := by
    congr 1
    ring
  have g4 : relu (-1 * F0 + -1 * F1 + 1 * F2 + 0 * F3 + 0 * F4 + 0 * F5) =
      relu (F2 - F0 - F1) := by
    congr 1
    ring
  rw [e0, e1, g1, g2, g3, g4]
  have hT' : T = -1/2 * F0 + -1/2 * F1 + 3/2 * F2 + -1 * F3 + x 2 := by rw [hT, h4]
  clear_value F0 F1 F2 F3 F4 F5 T
  linarith only [hh, hT']

/-- `Max₄` in coordinates centred at `x₂`. -/
theorem maximum_centred (x : Point 4) :
    Maximum 4 x = x 2 + max (max (x 0 - x 2) (x 1 - x 2)) (max (x 3 - x 2) 0) := by
  rw [Maximum_four]
  have h1 : max (x 0 - x 2) (x 1 - x 2) = max (x 0) (x 1) - x 2 := by
    rw [max_sub_sub_right]
  have h2 : max (x 3 - x 2) 0 = max (x 3) (x 2) - x 2 := by
    rw [← max_sub_sub_right, sub_self]
  rw [h1, h2, max_sub_sub_right, max_comm (x 2) (x 3)]
  ring

/-- **The fork network computes `Max4` on all real inputs.** -/
theorem forkNet_exact (x : Point 4) : forkNet.eval x = Maximum 4 x := by
  have h := forkNet_eval x
  have hid := fork_identity (x 0 - x 2) (x 1 - x 2) (x 3 - x 2)
  have e2 : forkVals x 2 = relu (2 * (x 3 - x 2) - (x 0 - x 2) - (x 1 - x 2)) := by
    show relu (-x 0 - x 1 + 2 * x 3) = _
    congr 1
    ring
  have e3 : forkVals x 3 =
      relu (3 * (x 3 - x 2) - 2 * (x 0 - x 2) - 2 * (x 1 - x 2)) := by
    show relu (-2 * x 0 - 2 * x 1 + x 2 + 3 * x 3) = _
    congr 1
    ring
  have e0 : forkVals x 0 = relu (x 0 - x 2) := rfl
  have e1 : forkVals x 1 = relu (x 1 - x 2) := rfl
  rw [e0, e1, e2, e3, ← hid] at h
  rw [maximum_centred]
  linarith only [h]

/-! ## The fork form with `κ < 1` -/

/-- The inward-fork form of sep66 with `κ < 1` (sep66 only asks `κ ≠ 1`). -/
def LowForkForm {h₂ : ℕ} (net : Network 4 6 h₂) : Prop :=
  ∃ α β κ : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ max α β ≤ κ ∧ κ < 1 ∧
    ∃ s : Fin 6 → ℝ, (∀ j, 0 < s j) ∧
    ∃ p : Equiv.Perm (Fin 6), ∃ q : Equiv.Perm (Fin 4),
      ∀ j i, net.W₁ j i = s j *
        PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ) (p j) (q i)

theorem LowForkForm.forkForm {h₂ : ℕ} {net : Network 4 6 h₂} (h : LowForkForm net) :
    ForkForm net := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, rest⟩ := h
  exact ⟨α, β, κ, hα, hβ, hαβ, hκ, ne_of_lt hκ1, rest⟩

/-- The row scaling of `forkRows` relative to the normalized template. -/
noncomputable def forkScale : Fin 6 → ℝ := ![1, 1, 2, 4, 1, 1]

theorem forkRows_eq (j : Fin 6) (i : Fin 4) : forkRows j i = forkScale j *
    PhysicalExtraction.carrierRows (ForkExclusion.invariantRows (1/2) (1/2) (3/4)) j i := by
  rw [forkTemplate_eq (1/2) (1/2) (3/4) (by norm_num)]
  fin_cases j <;> fin_cases i <;> simp [forkRows, forkScale, tplF] <;> norm_num

theorem forkNet_lowForkForm : LowForkForm forkNet := by
  refine ⟨1/2, 1/2, 3/4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    forkScale, ?_, Equiv.refl _, Equiv.refl _, fun j i => forkRows_eq j i⟩
  intro j
  fin_cases j <;> norm_num [forkScale]

end MaxCaterpillar.Fiber.WipStar66
