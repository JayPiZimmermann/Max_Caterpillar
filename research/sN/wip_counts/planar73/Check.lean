import research.sN.wip_counts.planar73.Main

/-! # Receipt for planar73

The headline `baseConnectedId` restated with its exact type, the two interface definitions
unfolded (so that their meaning is checked by `Iff.rfl`/`rfl`), and the axiom audit.
-/

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-- The interface predicate is the one of the assessment. -/
example (net : Network 4 7 3) :
    MaxCaterpillar.Fiber.WipPlanar73.P7FormId net ↔
      (net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧
        net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, 1, 0, 0] ∧ net.W₁ 3 = ![0, -1, 0, 0] ∧
        net.W₁ 4 = ![0, 0, 0, 1] ∧ net.W₁ 5 = ![0, 0, 0, -1] ∧
        net.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]) :=
  Iff.rfl

/-- The reference point is the padded `maxFourNet`. -/
example : (MaxCaterpillar.Fiber.WipPlanar73.ref73).val = maxFourNet.padFirst 1 := rfl

/-- Nonvacuity: the reference point itself is in identity-code paired form. -/
example : MaxCaterpillar.Fiber.WipPlanar73.P7FormId (MaxCaterpillar.Fiber.WipPlanar73.ref73).val := by
  refine ⟨⟨?_, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl

/-- **Headline.** Every exact (7,3) network in identity-code paired form lies in the component
of the padded `maxFourNet` in the symmetry quotient. -/
example (net : ExactFiber 4 7 3) (h : MaxCaterpillar.Fiber.WipPlanar73.P7FormId net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk MaxCaterpillar.Fiber.WipPlanar73.ref73) :=
  MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId net h

#print axioms MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId
