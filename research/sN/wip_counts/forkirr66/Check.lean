import research.sN.wip_counts.forkirr66.Main
import research.sN.fiber_padding.Max4General

/-! # forkirr66: receipt

Headlines (namespace `MaxCaterpillar.Fiber.WipForkIrr66`):

* `max4_6_6_fork_irreducible`: the connected component of the MAX4 symmetry quotient at widths
  (6,6) containing the fork network `forkPoint` (star66's `forkNet`, inward fork with
  `κ = 3/4`) is not reducible: none of its networks has a removable hidden neuron;
* `max4_6_6_exists_irreducible_component`: some component at (6,6) is irreducible;
* strong versions: no network of the fork component is an expansion of an exact network of a
  strictly smaller architecture (`max4_6_6_fork_component_not_expandedSolution`), or has a
  mergeable or redundant hidden neuron (`max4_6_6_fork_component_not_mergeableOrRedundant`).
-/

set_option autoImplicit false

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

/-! ## Headlines, fully qualified -/

example : ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent
    (ConnectedComponents.mk
      (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipForkIrr66.forkPoint) :
      ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) :=
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible

example : ∃ C : ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
    ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent C :=
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component

example (net : MaxCaterpillar.Fiber.ExactFiber 4 6 6)
    (hC : (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) =
      ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipForkIrr66.forkPoint)) :
    ¬ MaxCaterpillar.Fiber.Padding.Strong.IsExpandedSolution net.val :=
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution net hC

example (net : MaxCaterpillar.Fiber.ExactFiber 4 6 6)
    (hC : (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk net) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) =
      ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipForkIrr66.forkPoint)) :
    ¬ MaxCaterpillar.Fiber.Padding.Strong.HasMergeableOrRedundantNeuron net.val :=
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_mergeableOrRedundant net hC

/-! ## Nonvacuity: (6,6) has reducible and irreducible components

The padded network `padSecond 1` of an exact (6,5) network has a zero second-hidden-layer
neuron (fiber_padding `max4_exists_reducible_component_succ_second`), so irreducibility of
the fork component is a genuine property of that component. -/

example : (∃ C : ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
      MaxCaterpillar.Fiber.Padding.IsReducibleComponent C) ∧
    ∃ C : ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6),
      ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent C :=
  ⟨MaxCaterpillar.Fiber.Padding.max4_exists_reducible_component_succ_second (h₁ := 6) (h₂ := 5)
    le_rfl (by norm_num),
    MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component⟩

/-! ## `forkPoint` is star66's fork network with its exactness proof -/

example : MaxCaterpillar.Fiber.WipForkIrr66.forkPoint =
    ⟨MaxCaterpillar.Fiber.WipStar66.forkNet, MaxCaterpillar.Fiber.WipStar66.forkNet_exact⟩ :=
  rfl

example : MaxCaterpillar.Fiber.WipForkIrr66.forkPoint.val.W₁ =
    ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 0, 2], ![-2, -2, 1, 3], ![0, 0, 1, 0],
      ![0, 0, -1, 0]] := rfl

example : MaxCaterpillar.Fiber.WipForkIrr66.forkPoint.val.W₂ =
    ![![-1/2, -1/2, 3/2, -1, 1, -1], ![1/2, 1/2, -3/2, 1, -1, 1], ![-1, 1, 1, 0, 0, 0],
      ![1, -1, 1, 0, 0, 0], ![1, 1, -2, 1, 0, 0], ![-1, -1, 1, 0, 0, 0]] := rfl

example : MaxCaterpillar.Fiber.WipForkIrr66.forkPoint.val.w₃ = ![1, -1, 1/2, 1/2, 1, -1/2] :=
  rfl

example : MaxCaterpillar.Fiber.WipForkIrr66.forkPoint.val.HasZeroBiases := ⟨rfl, rfl, rfl⟩

example : ∀ x, MaxCaterpillar.Fiber.WipForkIrr66.forkPoint.val.eval x = Maximum 4 x :=
  MaxCaterpillar.Fiber.WipStar66.forkNet_exact

/-! ## Unfolded meaning of the first headline

No exact network in the fork component has a hidden neuron with zero outgoing weights, or
with zero incoming weights and zero bias. -/

example (net : Network 4 6 6) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hC : (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk ⟨net, hnet⟩) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) =
      ConnectedComponents.mk
        (MaxCaterpillar.Fiber.quotientMk MaxCaterpillar.Fiber.WipForkIrr66.forkPoint)) :
    ¬ ((∃ j, (∀ k, net.W₂ k j = 0) ∨ ((∀ i, net.W₁ j i = 0) ∧ net.b₁ j = 0)) ∨
      ∃ k, net.w₃ k = 0 ∨ ((∀ j, net.W₂ k j = 0) ∧ net.b₂ k = 0)) := fun hrem =>
  MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible ⟨⟨net, hnet⟩, hrem, hC⟩

/-! ## Supporting results -/

example (net : Network 4 6 5) (hnet : ∀ x, net.eval x = Maximum 4 x) :
    ¬ MaxCaterpillar.Fiber.WipStar66.LowForkForm net :=
  MaxCaterpillar.Fiber.WipForkIrr66.not_lowFork_of_exact_six_five net hnet

example (net : Network 4 6 6) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hL : MaxCaterpillar.Fiber.WipStar66.LowForkForm net) :
    ¬ MaxCaterpillar.Fiber.Padding.HasRemovableNeuron net :=
  MaxCaterpillar.Fiber.WipForkIrr66.not_hasRemovableNeuron_of_lowFork net hnet hL

example (a : MaxCaterpillar.Fiber.ExactFiber 4 6 6)
    (ha : MaxCaterpillar.Fiber.WipStar66.LowForkForm a.val) :
    ¬ MaxCaterpillar.Fiber.Padding.IsReducibleComponent
      (ConnectedComponents.mk (MaxCaterpillar.Fiber.quotientMk a) :
        ConnectedComponents (MaxCaterpillar.Fiber.SymmetryQuotient 4 6 6)) :=
  MaxCaterpillar.Fiber.WipForkIrr66.not_isReducibleComponent_of_lowFork a ha

example (net : Network 4 6 6) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hL : MaxCaterpillar.Fiber.WipStar66.LowForkForm net) :
    ¬ MaxCaterpillar.Fiber.Padding.Strong.IsExpandedSolution net :=
  MaxCaterpillar.Fiber.WipForkIrr66.not_expandedSolution_of_lowFork net hnet hL

#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution
#check @MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_mergeableOrRedundant
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_irreducible
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_exists_irreducible_component
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_expandedSolution
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.max4_6_6_fork_component_not_mergeableOrRedundant
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_lowFork_of_exact_six_five
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_hasRemovableNeuron_of_lowFork
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_isReducibleComponent_of_lowFork
#print axioms MaxCaterpillar.Fiber.WipForkIrr66.not_expandedSolution_of_lowFork
