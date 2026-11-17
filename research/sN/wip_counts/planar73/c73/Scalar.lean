import MaxCaterpillar.Fiber.Minimal63

/-! # Scalar identities behind the seven-row bridge

Each lemma is an identity `relu G - relu H = max y z` in two real variables `y = x₂`,
`z = x₃`, with `ρ` the value of the seventh row. The hypotheses `hρ`, `hG`, `hH` only name
subexpressions.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open Frontier

theorem pair_max (a b : ℝ) : relu (a - b) + relu b - relu (-b) = max a b := by
  have h := relu_sub_add b a
  rw [max_comm] at h
  linarith [relu_sub_relu_neg b]

/-- Switching on the seventh row `x₂` in the negative signed base neuron. -/
theorem seg2 (s y z ρ G H : ℝ) (hρ : ρ = y)
    (hG : G = relu (y - z) + relu z - relu (-z))
    (hH : H = -relu (y - z) - relu z + relu (-z) + s * relu ρ)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : relu G - relu H = max y z := by
  rw [hρ] at hH
  have hM := pair_max y z
  have hGM : G = max y z := by rw [hG, hM]
  have hHM : H = -max y z + s * relu y := by rw [hH, ← hM]; ring
  rcases le_total 0 (max y z) with hm | hm
  · have hy : relu y ≤ max y z := max_le hm (le_max_left _ _)
    have hry := relu_nonneg y
    have hs : s * relu y ≤ 1 * relu y := mul_le_mul_of_nonneg_right h1 hry
    have hH0 : H ≤ 0 := by rw [hHM]; linarith
    rw [relu_of_nonneg (by rw [hGM]; exact hm), relu_of_nonpos hH0, hGM, sub_zero]
  · have hy : y ≤ 0 := le_trans (le_max_left _ _) hm
    have hH0 : 0 ≤ H := by rw [hHM, relu_of_nonpos hy]; linarith
    rw [relu_of_nonpos (by rw [hGM]; exact hm), relu_of_nonneg hH0, hHM, relu_of_nonpos hy]
    ring

/-- Rotating the seventh row from `x₂` to `x₂ - x₃` while the positive base neuron loses
its `relu (-x₃)` term. -/
theorem seg3 (u y z ρ G H : ℝ) (hρ : ρ = y - u * z)
    (hG : G = relu (y - z) + relu z + (u - 1) * relu (-z))
    (hH : H = -relu (y - z) - relu z + relu (-z) + relu ρ)
    (h0 : 0 ≤ u) (h1 : u ≤ 1) : relu G - relu H = max y z := by
  rcases le_total 0 z with hz | hz
  · have ez : relu z = z := relu_of_nonneg hz
    have enz : relu (-z) = 0 := relu_of_nonpos (by linarith)
    have huz : 0 ≤ u * z := mul_nonneg h0 hz
    have huz1 : u * z ≤ z := by
      have := mul_le_mul_of_nonneg_right h1 hz
      linarith
    rcases le_total z y with hyz | hyz
    · have eq : relu (y - z) = y - z := relu_of_nonneg (by linarith)
      have eρ : relu ρ = y - u * z := by rw [hρ]; exact relu_of_nonneg (by linarith)
      have hGe : G = y := by rw [hG, eq, ez, enz]; ring
      have hHe : H = -(u * z) := by rw [hH, eq, ez, enz, eρ]; ring
      rw [relu_of_nonneg (by rw [hGe]; linarith), relu_of_nonpos (by rw [hHe]; linarith), hGe,
        max_eq_left hyz, sub_zero]
    · have eq : relu (y - z) = 0 := relu_of_nonpos (by linarith)
      have hρz : relu ρ ≤ z := by
        rw [hρ]; exact max_le hz (by linarith)
      have hGe : G = z := by rw [hG, eq, ez, enz]; ring
      have hHe : H = -z + relu ρ := by rw [hH, eq, ez, enz]; ring
      rw [relu_of_nonneg (by rw [hGe]; exact hz), relu_of_nonpos (by rw [hHe]; linarith), hGe,
        max_eq_right hyz, sub_zero]
  · have ez : relu z = 0 := relu_of_nonpos hz
    have enz : relu (-z) = -z := relu_of_nonneg (by linarith)
    have huz : u * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hz
    have huz1 : z ≤ u * z := by
      have := mul_le_mul_of_nonpos_right h1 hz
      linarith
    rcases le_total z y with hyz | hyz
    · have eq : relu (y - z) = y - z := relu_of_nonneg (by linarith)
      have hGe : G = ρ := by rw [hG, eq, ez, enz, hρ]; ring
      have hHe : H = -y + relu ρ := by rw [hH, eq, ez, enz]; ring
      rw [max_eq_left hyz, hGe, hHe]
      rcases le_total 0 ρ with hr | hr
      · rw [relu_of_nonneg hr, relu_of_nonneg (by rw [hρ]; linarith)]
        ring
      · rw [relu_of_nonpos hr, relu_of_nonneg (by rw [hρ] at hr; linarith)]
        ring
    · have eq : relu (y - z) = 0 := relu_of_nonpos (by linarith)
      have eρ : relu ρ = 0 := by rw [hρ]; exact relu_of_nonpos (by linarith)
      have hGe : G = (1 - u) * z := by rw [hG, eq, ez, enz]; ring
      have hHe : H = -z := by rw [hH, eq, ez, enz, eρ]; ring
      rw [relu_of_nonpos (by rw [hGe]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hz),
        relu_of_nonneg (by rw [hHe]; linarith), hHe,
        max_eq_right hyz]
      ring

/-- Merging the duplicate seventh row `x₂ - x₃` into the sixth-layer `relu (x₂ - x₃)` row,
and at the same time sliding the `relu x₃` coefficient `μ ≤ 0` of the negative neuron. -/
theorem seg4 (t μ y z ρ G H : ℝ) (hρ : ρ = y - z)
    (hG : G = relu (y - z) + relu z)
    (hH : H = -t * relu (y - z) + μ * relu z + relu (-z) + t * relu ρ)
    (hμ : μ ≤ 0) : relu G - relu H = max y z := by
  subst hρ
  have hM := pair_max y z
  have hHe : H = μ * relu z + relu (-z) := by rw [hH]; ring
  have hG0 : 0 ≤ G := by rw [hG]; exact add_nonneg (relu_nonneg _) (relu_nonneg _)
  rw [relu_of_nonneg hG0]
  rcases le_total 0 z with hz | hz
  · have ez : relu z = z := relu_of_nonneg hz
    have enz : relu (-z) = 0 := relu_of_nonpos (by linarith)
    rw [relu_of_nonpos (by rw [hHe, ez, enz, add_zero]; exact mul_nonpos_of_nonpos_of_nonneg hμ hz),
      hG, ← hM, enz]
  · have ez : relu z = 0 := relu_of_nonpos hz
    have enz : relu (-z) = -z := relu_of_nonneg (by linarith)
    rw [relu_of_nonneg (by rw [hHe, ez, enz]; linarith), hG, hHe, ← hM, ez, enz]
    ring

end MaxCaterpillar.Fiber.WipPlanar73.C73
