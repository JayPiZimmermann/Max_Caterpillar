import research.sN.wip_counts.planar73.Main

/-! # Independent audit of planar73

The headline `MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId` restated twice, with no namespace
opened and every name fully qualified:

* `baseConnectedId_lib`: the package-local definitions `P7FormId`, `ref73` (and the library
  predicate `Network.HasZeroBiases`) are replaced by their bodies; the remaining notions are the
  library's `ExactFiber`, `SymmetryQuotient`, `quotientMk`.
* `baseConnectedId_unfolded`: in addition `ExactFiber` is the subtype of all-input exact networks,
  `SymmetryQuotient 4 7 3` is `Quotient (symmetrySetoid 4 7 3)`, `quotientMk` is `Quotient.mk`,
  and the topology of the quotient is written out explicitly as the quotient topology of the
  subspace topology of the parameter topology.

Both are proved by the package theorem itself, so they type-check only if the package's statement
is definitionally this one.
-/

set_option autoImplicit false

/-! ## The library notions in the statement -/

example : MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3 =
    Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) := rfl

example : (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3).r =
    EqvGen (@MaxCaterpillar.Fiber.SymmetryStep 4 7 3 _) := rfl

example (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3) :
    MaxCaterpillar.Fiber.quotientMk net =
      Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net := rfl

example : MaxCaterpillar.Fiber.ExactFiber 4 7 3 =
    {n : MaxCaterpillar.Network 4 7 3 //
      ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x} := rfl

example : (inferInstance : TopologicalSpace (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
    TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
      (TopologicalSpace.induced
        (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
        (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
          inferInstance)) := rfl

/-! ## The headline with the package-local definitions unfolded -/

theorem Planar73Audit.baseConnectedId_lib (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (h : (net.val.b₁ = 0 ∧ net.val.b₂ = 0 ∧ net.val.b₃ = 0) ∧ net.val.w₃ = ![1, -1, 1] ∧
      net.val.W₁ 0 = ![1, -1, 0, 0] ∧ net.val.W₁ 1 = ![0, 0, 1, -1] ∧
      net.val.W₁ 2 = ![0, 1, 0, 0] ∧ net.val.W₁ 3 = ![0, -1, 0, 0] ∧
      net.val.W₁ 4 = ![0, 0, 0, 1] ∧ net.val.W₁ 5 = ![0, 0, 0, -1] ∧
      net.val.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk
        (⟨MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet, fun x =>
          (MaxCaterpillar.Network.padFirst_eval 1 MaxCaterpillar.Frontier.maxFourNet x).trans
            (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩ :
          MaxCaterpillar.Fiber.ExactFiber 4 7 3)) :=
  MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId net h

/-! ## The headline with the quotient and its topology unfolded -/

theorem Planar73Audit.baseConnectedId_unfolded
    (net : {n : MaxCaterpillar.Network 4 7 3 //
      ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x})
    (h : (net.val.b₁ = 0 ∧ net.val.b₂ = 0 ∧ net.val.b₃ = 0) ∧ net.val.w₃ = ![1, -1, 1] ∧
      net.val.W₁ 0 = ![1, -1, 0, 0] ∧ net.val.W₁ 1 = ![0, 0, 1, -1] ∧
      net.val.W₁ 2 = ![0, 1, 0, 0] ∧ net.val.W₁ 3 = ![0, -1, 0, 0] ∧
      net.val.W₁ 4 = ![0, 0, 0, 1] ∧ net.val.W₁ 5 = ![0, 0, 0, -1] ∧
      net.val.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]) :
    @ConnectedComponents.mk (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
        (TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
          (TopologicalSpace.induced
            (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
            (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
              inferInstance)))
        (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net) =
      @ConnectedComponents.mk (Quotient (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
        (TopologicalSpace.coinduced (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3))
          (TopologicalSpace.induced
            (Subtype.val : MaxCaterpillar.Fiber.ExactFiber 4 7 3 → MaxCaterpillar.Network 4 7 3)
            (TopologicalSpace.induced (MaxCaterpillar.Fiber.networkEquivParameters 4 7 3)
              inferInstance)))
        (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3)
          ⟨MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet, fun x =>
            (MaxCaterpillar.Network.padFirst_eval 1 MaxCaterpillar.Frontier.maxFourNet x).trans
              (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩) :=
  MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId net h

/-! ## Nonvacuity: the reference network satisfies the unfolded hypothesis -/

example : (MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet).W₂ 2 =
    (![1, -1, 1, -1, -1, 1, 0] : Fin 7 → ℝ) := by
  funext j
  fin_cases j <;> rfl

#check @MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId
#print MaxCaterpillar.Fiber.WipPlanar73.P7FormId
#print MaxCaterpillar.Fiber.WipPlanar73.ref73
#print axioms MaxCaterpillar.Fiber.WipPlanar73.baseConnectedId
#print axioms Planar73Audit.baseConnectedId_lib
#print axioms Planar73Audit.baseConnectedId_unfolded
