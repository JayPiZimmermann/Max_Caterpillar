module

public import ExponentialMax.Main

public section

/-!
# Proved solutions for Comparator

Supplies the complete sorry-free proofs matching `Challenge.lean`.
-/

theorem ExponentialMax.exponential_max (N : ℕ) [NeZero N] :
    ∃ h₂ : ℕ, (h₂ : ℝ) ≤ 2 + (Real.sqrt 17 - 1) / 8 *
        (((71 + 17 * Real.sqrt 17) / 16) ^ N - ((109 + 27 * Real.sqrt 17) / 32) ^ N) ∧
      ∃ net : ExponentialMax.Network N (ExponentialMax.firstWidth N) h₂,
        (∀ x, net.eval x = ExponentialMax.Maximum N x) ∧
          net.HasRationalWeights ∧ net.HasZeroBiases :=
  ExponentialMax.exponential_max_main N

theorem ExponentialMax.exponential_max_rat_matrices (N : ℕ) (hN : 0 < N) :
    ∃ (h₂ : ℕ)
      (W₁ : Fin (N.choose 2 + N + 1) → Fin N → ℚ)
      (W₂ : Fin h₂ → Fin (N.choose 2 + N + 1) → ℚ)
      (w₃ : Fin h₂ → ℚ),
      (h₂ : ℝ) ≤ 2 + (Real.sqrt 17 - 1) / 8 *
        (((71 + 17 * Real.sqrt 17) / 16) ^ N - ((109 + 27 * Real.sqrt 17) / 32) ^ N) ∧
      ∀ (x : Fin N → ℝ) (i₀ : Fin N),
        (∀ i : Fin N, x i ≤ x i₀) →
        (∑ k : Fin h₂, (w₃ k : ℝ) * max (0 : ℝ)
          (∑ j : Fin (N.choose 2 + N + 1), (W₂ k j : ℝ) * max (0 : ℝ)
            (∑ i : Fin N, (W₁ j i : ℝ) * x i))) = x i₀ :=
  ExponentialMax.exponential_max_rat_matrices_main N hN
