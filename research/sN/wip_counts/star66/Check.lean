import research.sN.wip_counts.star66.Count

/-! # star66: receipt

Headline (namespace `MaxCaterpillar.Fiber.WipStar66`):

* `max4_6_6_components_ge_five` : at least 5 connected components of the MAX4 symmetry quotient
  at widths (6,6).

Representatives: padded star branch I, padded paired network, padded mixed chart A, padded
mixed chart B (pairwise separated in `WipBranch66.max4_6_6_components_ge_four`), and the
explicit network `forkNet`, whose first hidden layer is the inward fork with `α = β = 1/2`,
`κ = 3/4` and whose six second-hidden-layer neurons are a signed head pair and four gates.

The fifth separation is `component_ne_of_lowFork`: the inward forks with `κ < 1` form a clopen
(`isClopen_setLF`), symmetry-invariant (`setLF_symmetryInvariant`) subset of the exact fiber
for every second width; no star network belongs to it (`not_lowFork_of_starForm`).
The star branches I and II are not compared here.
-/

set_option autoImplicit false

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber MaxCaterpillar.Fiber.WipStar66

/-! ## Headline, fully qualified -/

example : ∃ f : Fin 5 → ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    Function.Injective f :=
  MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five

/-- Meaning for the exact count: any component count at (6,6) is at least 5. -/
example (n : ℕ) (h : MaxCaterpillar.Fiber.HasComponentCount 4 6 6 n) : 5 ≤ n := by
  obtain ⟨e⟩ : Nonempty
      (ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6) ≃ Fin n) := h
  obtain ⟨f, hf⟩ := MaxCaterpillar.Fiber.WipStar66.max4_6_6_components_ge_five
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa using hcard

/-! ## Supporting results -/

/-- The fork network: explicit first weight matrix, zero biases, exact. -/
example : forkNet.W₁ = ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2],
    ![-2, -2, 1, 3], ![0, 0, 1, 0], ![0, 0, -1, 0]] := rfl

example : forkNet.W₂ = ![![-1/2, -1/2, 3/2, -1, 1, -1], ![1/2, 1/2, -3/2, 1, -1, 1],
    ![-1, 1, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![1, 1, -2, 1, 0, 0],
    ![-1, -1, 1, 0, 0, 0]] := rfl

example : forkNet.w₃ = ![1, -1, 1/2, 1/2, 1, -1/2] := rfl

example : forkNet.HasZeroBiases := ⟨rfl, rfl, rfl⟩

example : ∀ x, forkNet.eval x = Maximum 4 x := forkNet_exact

example : LowForkForm forkNet := forkNet_lowForkForm

example (u v w : ℝ) :
    2 * max (max u v) (max w 0) =
      forkRHS (relu u) (relu v) (relu (2 * w - u - v)) (relu (3 * w - 2 * u - 2 * v)) :=
  fork_identity u v w

example (h₂ : ℕ) : IsClopen (setLF h₂) := isClopen_setLF h₂

example (h₂ : ℕ) : SymmetryInvariant (setLF h₂) := setLF_symmetryInvariant h₂

example (h₂ : ℕ) (a b : ExactFiber 4 6 h₂) (ha : LowForkForm a.val) (hb : ¬ LowForkForm b.val) :
    (ConnectedComponents.mk (quotientMk a) : ConnectedComponents (SymmetryQuotient 4 6 h₂)) ≠
      ConnectedComponents.mk (quotientMk b) :=
  component_ne_of_lowFork a b ha hb

example (h₂ : ℕ) (net : Network 4 6 h₂) (h : WipSep66.StarForm net) : ¬ LowForkForm net :=
  not_lowFork_of_starForm net h

#check @max4_6_6_components_ge_five
#print axioms max4_6_6_components_ge_five
#print axioms fork_identity
#print axioms forkNet_exact
#print axioms forkNet_lowForkForm
#print axioms isClopen_setLF
#print axioms setLF_symmetryInvariant
#print axioms component_ne_of_lowFork
#print axioms not_lowFork_of_starForm
