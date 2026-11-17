import research.sN.wip_counts.coord.R4
import research.sN.wip_counts.forkirr66.Main

/-! Coordinator check of round 5: the fork component at (6,6) is irreducible. -/

open MaxCaterpillar MaxCaterpillar.Fiber

namespace MaxCaterpillar.Fiber.WipCoord

example : (WipForkIrr66.forkPoint : ExactFiber 4 6 6).val = WipStar66.forkNet := rfl

/-- Some component of the (6,6) quotient contains no network with a removable neuron. -/
example : ∃ C : ConnectedComponents (SymmetryQuotient 4 6 6), ¬ Padding.IsReducibleComponent C :=
  WipForkIrr66.max4_6_6_exists_irreducible_component

/-- Unfolded: no exact (6,6) network in the fork component has a removable hidden neuron. -/
example : ∃ C : ConnectedComponents (SymmetryQuotient 4 6 6),
    ¬ ∃ net : ExactFiber 4 6 6,
      ((∃ j, (∀ k, net.val.W₂ k j = 0) ∨ ((∀ i, net.val.W₁ j i = 0) ∧ net.val.b₁ j = 0)) ∨
        ∃ k, net.val.w₃ k = 0 ∨ ((∀ j, net.val.W₂ k j = 0) ∧ net.val.b₂ k = 0)) ∧
      ((quotientMk net : SymmetryQuotient 4 6 6) : ConnectedComponents (SymmetryQuotient 4 6 6)) = C :=
  WipForkIrr66.max4_6_6_exists_irreducible_component

end MaxCaterpillar.Fiber.WipCoord

#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution
