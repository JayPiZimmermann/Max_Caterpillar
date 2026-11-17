import research.sN.wip_counts.code73.Final

/-! # Independent audit of code73

The headline `MaxCaterpillar.Fiber.WipCode73.codeMoveToId` is not a count statement, so there is no
`HasComponentCount` to unfold. It is restated twice, with no namespace opened and every name fully
qualified:

* `Code73Audit.codeMoveToId_lib`: the package-local definitions `P7Form`, `P7FormId`, `ref73` (and
  the library predicate `Network.HasZeroBiases`) are replaced by their bodies; the remaining
  notions are the library's `ExactFiber`, `SymmetryQuotient`, `quotientMk`.
* `Code73Audit.codeMoveToId_unfolded`: in addition `ExactFiber 4 7 3` is the subtype of all-input
  exact networks, `SymmetryQuotient 4 7 3` is `Quotient (symmetrySetoid 4 7 3)`, `quotientMk` is
  `Quotient.mk`, and the topology of the quotient is written out explicitly as the quotient
  topology of the subspace topology of the parameter topology.

Both are proved by the package theorem itself, so they type-check only if the package's statement
is definitionally this one. Nonvacuity: `ref73` satisfies `P7FormId`, and an exact network with the
non-identity code `[[1, 1], [1, -1]]` satisfies `P7Form` but not `P7FormId`.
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

theorem Code73Audit.codeMoveToId_lib (net : MaxCaterpillar.Fiber.ExactFiber 4 7 3)
    (h : (net.val.b₁ = 0 ∧ net.val.b₂ = 0 ∧ net.val.b₃ = 0) ∧ net.val.w₃ = ![1, -1, 1] ∧
      ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧
        α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧
        net.val.W₁ 0 = ![1, -1, 0, 0] ∧ net.val.W₁ 1 = ![0, 0, 1, -1] ∧
        net.val.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net.val.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧
        net.val.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net.val.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧
        net.val.W₂ 2 = ![1, -1, α, -α, β, -β, 0]) :
    (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk
          (⟨MaxCaterpillar.Network.padFirst 1 MaxCaterpillar.Frontier.maxFourNet, fun x =>
            (MaxCaterpillar.Network.padFirst_eval 1 MaxCaterpillar.Frontier.maxFourNet x).trans
              (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩ :
            MaxCaterpillar.Fiber.ExactFiber 4 7 3)) ∨
      ∃ net' : MaxCaterpillar.Fiber.ExactFiber 4 7 3,
        ((net'.val.b₁ = 0 ∧ net'.val.b₂ = 0 ∧ net'.val.b₃ = 0) ∧ net'.val.w₃ = ![1, -1, 1] ∧
          net'.val.W₁ 0 = ![1, -1, 0, 0] ∧ net'.val.W₁ 1 = ![0, 0, 1, -1] ∧
          net'.val.W₁ 2 = ![0, 1, 0, 0] ∧ net'.val.W₁ 3 = ![0, -1, 0, 0] ∧
          net'.val.W₁ 4 = ![0, 0, 0, 1] ∧ net'.val.W₁ 5 = ![0, 0, 0, -1] ∧
          net'.val.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]) ∧
        (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
            ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net') :=
  MaxCaterpillar.Fiber.WipCode73.codeMoveToId net h

/-! ## The headline with the quotient and its topology unfolded -/

theorem Code73Audit.codeMoveToId_unfolded
    (net : {n : MaxCaterpillar.Network 4 7 3 //
      ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x})
    (h : (net.val.b₁ = 0 ∧ net.val.b₂ = 0 ∧ net.val.b₃ = 0) ∧ net.val.w₃ = ![1, -1, 1] ∧
      ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧
        α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧
        net.val.W₁ 0 = ![1, -1, 0, 0] ∧ net.val.W₁ 1 = ![0, 0, 1, -1] ∧
        net.val.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net.val.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧
        net.val.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net.val.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧
        net.val.W₂ 2 = ![1, -1, α, -α, β, -β, 0]) :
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
              (MaxCaterpillar.Frontier.maxFourNet_eval x)⟩) ∨
    ∃ net' : {n : MaxCaterpillar.Network 4 7 3 //
        ∀ x : Fin 4 → ℝ, n.eval x = MaxCaterpillar.Maximum 4 x},
      ((net'.val.b₁ = 0 ∧ net'.val.b₂ = 0 ∧ net'.val.b₃ = 0) ∧ net'.val.w₃ = ![1, -1, 1] ∧
        net'.val.W₁ 0 = ![1, -1, 0, 0] ∧ net'.val.W₁ 1 = ![0, 0, 1, -1] ∧
        net'.val.W₁ 2 = ![0, 1, 0, 0] ∧ net'.val.W₁ 3 = ![0, -1, 0, 0] ∧
        net'.val.W₁ 4 = ![0, 0, 0, 1] ∧ net'.val.W₁ 5 = ![0, 0, 0, -1] ∧
        net'.val.W₂ 2 = ![1, -1, 1, -1, -1, 1, 0]) ∧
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
          (Quotient.mk (MaxCaterpillar.Fiber.symmetrySetoid 4 7 3) net') :=
  MaxCaterpillar.Fiber.WipCode73.codeMoveToId net h

/-! ## Nonvacuity -/

/-- The reference network `ref73` (padded `maxFourNet`) has the identity-code form. -/
example : MaxCaterpillar.Fiber.WipCode73.P7FormId MaxCaterpillar.Fiber.WipCode73.ref73.val := by
  refine ⟨⟨?_, ?_, rfl⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- An exact network with the non-identity code `[[1, 1], [1, -1]]` (no `x3` line) satisfies the
hypothesis `P7Form` but not `P7FormId`. -/
example : ∃ net : MaxCaterpillar.Fiber.ExactFiber 4 7 3,
    MaxCaterpillar.Fiber.WipCode73.P7Form net.val ∧
      ¬ MaxCaterpillar.Fiber.WipCode73.P7FormId net.val := by
  have hdet : MaxCaterpillar.Fiber.WipCode73.cdet ![![1, 1], ![1, -1]] ≠ 0 := by
    show (1 : ℝ) * -1 - 1 * 1 ≠ 0
    norm_num
  have hd : MaxCaterpillar.Fiber.WipCode73.Dual ![![1, 1], ![1, -1]] 0 1 := by
    constructor
    · show (0 : ℝ) * 1 + 1 * 1 = 1
      norm_num
    · show (0 : ℝ) * 1 + 1 * -1 = -1
      norm_num
  refine ⟨MaxCaterpillar.Fiber.WipCode73.P _ 0 1 0 _ _ hd
    (MaxCaterpillar.Fiber.WipCode73.baseId_of_AA (MaxCaterpillar.Fiber.WipCode73.AA_S hdet 0)),
    ⟨⟨rfl, rfl, rfl⟩, rfl, ![![1, 1], ![1, -1]], 0, 1, hdet, hd.1, hd.2, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩, ?_⟩
  intro hId
  have h3 := congrFun hId.2.2.2.2.1 3
  change (1 : ℝ) = 0 at h3
  norm_num at h3

#check @MaxCaterpillar.Fiber.WipCode73.codeMoveToId
#print MaxCaterpillar.Fiber.WipCode73.P7Form
#print MaxCaterpillar.Fiber.WipCode73.P7FormId
#print MaxCaterpillar.Fiber.WipCode73.ref73
#print axioms MaxCaterpillar.Fiber.WipCode73.codeMoveToId
#print axioms Code73Audit.codeMoveToId_lib
#print axioms Code73Audit.codeMoveToId_unfolded
