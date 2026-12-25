module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Two-hidden-layer ReLU networks and the N-input maximum

`ExponentialMax.Network N h₁ h₂` consists of the six real weight/bias arrays of an
ordinary feedforward network with input dimension `N`, first hidden layer width `h₁`,
second hidden layer width `h₂`, componentwise ReLU activations `max 0 ·` in both hidden
layers, a linear scalar output layer, and no skip connections.
-/

namespace ExponentialMax

/-- An input vector in `ℝ^N`. -/
abbrev Point (N : ℕ) := Fin N → ℝ

/-- The scalar ReLU activation `σ(t) = max(0, t)`. -/
noncomputable def relu (t : ℝ) : ℝ := max 0 t

/-- Real parameters of a scalar two-hidden-layer ReLU neural network without skip connections. -/
structure Network (N h₁ h₂ : ℕ) where
  W₁ : Fin h₁ → Fin N → ℝ
  b₁ : Fin h₁ → ℝ
  W₂ : Fin h₂ → Fin h₁ → ℝ
  b₂ : Fin h₂ → ℝ
  w₃ : Fin h₂ → ℝ
  b₃ : ℝ

/-- Forward evaluation `x ↦ w₃ᵀ σ(W₂ σ(W₁ x + b₁) + b₂) + b₃` of a two-hidden-layer ReLU network. -/
noncomputable def Network.eval {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) (x : Point N) : ℝ :=
  (∑ k, net.w₃ k * relu
    ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k))
    + net.b₃

/-- Every weight entry in `W₁`, `W₂`, and `w₃` lies in the image of `ℚ` in `ℝ`. -/
def Network.HasRationalWeights {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) : Prop :=
  (∀ j i, ∃ q : ℚ, (q : ℝ) = net.W₁ j i) ∧
  (∀ k j, ∃ q : ℚ, (q : ℝ) = net.W₂ k j) ∧
  ∀ k, ∃ q : ℚ, (q : ℝ) = net.w₃ k

/-- All three bias arrays `b₁`, `b₂`, `b₃` are identically zero. -/
def Network.HasZeroBiases {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) : Prop :=
  net.b₁ = 0 ∧ net.b₂ = 0 ∧ net.b₃ = 0

/-- The coordinate maximum `max_{i : Fin N} x i` on `ℝ^N` for positive arity `N`. -/
noncomputable def Maximum (N : ℕ) [NeZero N] (x : Point N) : ℝ :=
  Finset.univ.sup'
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x

/-- Quadratic width `C(N, 2) + N + 1` of the shared first hidden layer. -/
def firstWidth (N : ℕ) : ℕ := N.choose 2 + N + 1

end ExponentialMax
