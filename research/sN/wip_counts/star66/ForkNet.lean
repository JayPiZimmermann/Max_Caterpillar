import MaxCaterpillar.Frontier.Basic

/-! # The four-gate residual identity of an inward fork with `κ < 1`

In coordinates `u = x₀ - x₂`, `v = x₁ - x₂`, `w = x₃ - x₂` put `U = σ(u)`, `V = σ(v)`,
`Y₁ = σ(2w - u - v)`, `Y₂ = σ(3w - 2u - 2v)` (the inward fork with `α = β = 1/2`, `κ = 3/4`,
rows scaled by `2` and `4`). Then (`fork_identity`)

`2 max(u, v, w, 0) = -U - V + 3Y₁ - 2Y₂ + σ(Y₁ - U + V) + σ(Y₁ + U - V)
    + 2σ(Y₂ - 2Y₁ + U + V) - σ(Y₁ - U - V)`.

The proof splits on the signs of `u`, `v`, `2w - u - v`, `3w - 2u - 2v` (`fork_case_*`); in each
case the remaining gates and maxima are resolved by `split_ifs` and `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace MaxCaterpillar.Fiber.WipStar66

open MaxCaterpillar.Frontier

/-- Twice the fork network minus `2x₂`, as a function of the four invariant feature values. -/
noncomputable def forkRHS (U V Y₁ Y₂ : ℝ) : ℝ :=
  -U - V + 3 * Y₁ - 2 * Y₂ + relu (Y₁ - U + V) + relu (Y₁ + U - V) +
    2 * relu (Y₂ - 2 * Y₁ + U + V) - relu (Y₁ - U - V)

theorem fork_case_0000 (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : 2 * w - u - v ≤ 0) (h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS u v 0 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0001 (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : 2 * w - u - v ≤ 0) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS u v 0 (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0010 (u v w : ℝ) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS u v (2 * w - u - v) 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0011 (u v w : ℝ) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS u v (2 * w - u - v) (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0100 (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ 0)
    (h1 : 2 * w - u - v ≤ 0) (h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS u 0 0 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0101 (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ 0)
    (h1 : 2 * w - u - v ≤ 0) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS u 0 0 (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0110 (u v w : ℝ) (_hu : 0 ≤ u) (hv : v ≤ 0)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS u 0 (2 * w - u - v) 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_0111 (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ 0)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS u 0 (2 * w - u - v) (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1000 (u v w : ℝ) (hu : u ≤ 0) (hv : 0 ≤ v)
    (h1 : 2 * w - u - v ≤ 0) (_h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS 0 v 0 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1001 (u v w : ℝ) (hu : u ≤ 0) (hv : 0 ≤ v)
    (h1 : 2 * w - u - v ≤ 0) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS 0 v 0 (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1010 (u v w : ℝ) (hu : u ≤ 0) (hv : 0 ≤ v)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS 0 v (2 * w - u - v) 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1011 (u v w : ℝ) (hu : u ≤ 0) (hv : 0 ≤ v)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS 0 v (2 * w - u - v) (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1100 (u v w : ℝ) (hu : u ≤ 0) (hv : v ≤ 0)
    (h1 : 2 * w - u - v ≤ 0) (_h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS 0 0 0 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1101 (u v w : ℝ) (hu : u ≤ 0) (hv : v ≤ 0)
    (h1 : 2 * w - u - v ≤ 0) (h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS 0 0 0 (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1110 (u v w : ℝ) (hu : u ≤ 0) (hv : v ≤ 0)
    (h1 : 0 ≤ 2 * w - u - v) (h2 : 3 * w - 2 * u - 2 * v ≤ 0) :
    2 * max (max u v) (max w 0) = forkRHS 0 0 (2 * w - u - v) 0 := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

theorem fork_case_1111 (u v w : ℝ) (hu : u ≤ 0) (hv : v ≤ 0)
    (h1 : 0 ≤ 2 * w - u - v) (_h2 : 0 ≤ 3 * w - 2 * u - 2 * v) :
    2 * max (max u v) (max w 0) = forkRHS 0 0 (2 * w - u - v) (3 * w - 2 * u - 2 * v) := by
  unfold forkRHS
  simp only [relu, max_def]
  split_ifs <;> linarith

/-- **The four-gate fork identity** (`α = β = 1/2`, `κ = 3/4`). -/
theorem fork_identity (u v w : ℝ) :
    2 * max (max u v) (max w 0) =
      forkRHS (relu u) (relu v) (relu (2 * w - u - v)) (relu (3 * w - 2 * u - 2 * v)) := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
  rcases le_total (2 * w - u - v) 0 with h1 | h1 <;>
  rcases le_total (3 * w - 2 * u - 2 * v) 0 with h2 | h2
  · rw [relu_of_nonneg hu, relu_of_nonneg hv, relu_of_nonpos h1, relu_of_nonpos h2]
    exact fork_case_0000 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonneg hv, relu_of_nonpos h1, relu_of_nonneg h2]
    exact fork_case_0001 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonneg hv, relu_of_nonneg h1, relu_of_nonpos h2]
    exact fork_case_0010 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonneg hv, relu_of_nonneg h1, relu_of_nonneg h2]
    exact fork_case_0011 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonpos hv, relu_of_nonpos h1, relu_of_nonpos h2]
    exact fork_case_0100 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonpos hv, relu_of_nonpos h1, relu_of_nonneg h2]
    exact fork_case_0101 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonpos hv, relu_of_nonneg h1, relu_of_nonpos h2]
    exact fork_case_0110 u v w hu hv h1 h2
  · rw [relu_of_nonneg hu, relu_of_nonpos hv, relu_of_nonneg h1, relu_of_nonneg h2]
    exact fork_case_0111 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonneg hv, relu_of_nonpos h1, relu_of_nonpos h2]
    exact fork_case_1000 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonneg hv, relu_of_nonpos h1, relu_of_nonneg h2]
    exact fork_case_1001 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonneg hv, relu_of_nonneg h1, relu_of_nonpos h2]
    exact fork_case_1010 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonneg hv, relu_of_nonneg h1, relu_of_nonneg h2]
    exact fork_case_1011 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonpos hv, relu_of_nonpos h1, relu_of_nonpos h2]
    exact fork_case_1100 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonpos hv, relu_of_nonpos h1, relu_of_nonneg h2]
    exact fork_case_1101 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonpos hv, relu_of_nonneg h1, relu_of_nonpos h2]
    exact fork_case_1110 u v w hu hv h1 h2
  · rw [relu_of_nonpos hu, relu_of_nonpos hv, relu_of_nonneg h1, relu_of_nonneg h2]
    exact fork_case_1111 u v w hu hv h1 h2

end MaxCaterpillar.Fiber.WipStar66
