import research.sN.wip_counts.code73.Final

/-! # Receipt for `codeMoveToId`

The interface definitions are restated verbatim (checked by `Iff.rfl` / `rfl`), the headline is
restated with `example`, and its axioms are printed.
-/

set_option autoImplicit false

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

example (net : Network 4 7 3) : MaxCaterpillar.Fiber.WipCode73.P7Form net ↔ (net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧ α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧ net.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧ net.W₂ 2 = ![1, -1, α, -α, β, -β, 0]) :=
  Iff.rfl

example (net : Network 4 7 3) : MaxCaterpillar.Fiber.WipCode73.P7FormId net ↔ (net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, 1, 0, 0] ∧ net.W₁ 3 = ![0, -1, 0, 0] ∧ net.W₁ 4 = ![0, 0, 0, 1] ∧ net.W₁ 5 = ![0, 0, 0, -1] ∧ net.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]) :=
  Iff.rfl

example : (MaxCaterpillar.Fiber.WipCode73.ref73).val = maxFourNet.padFirst 1 := rfl

example (net : ExactFiber 4 7 3) (h : MaxCaterpillar.Fiber.WipCode73.P7Form net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk MaxCaterpillar.Fiber.WipCode73.ref73) ∨
      ∃ net' : ExactFiber 4 7 3, MaxCaterpillar.Fiber.WipCode73.P7FormId net'.val ∧
        (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (quotientMk net') :=
  MaxCaterpillar.Fiber.WipCode73.codeMoveToId net h

#print axioms MaxCaterpillar.Fiber.WipCode73.codeMoveToId
