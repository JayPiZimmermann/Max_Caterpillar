import research.sN.first_nine.Main
import research.sN.fiber_counts.c63.Main
import research.sN.fiber_counts.c64.Main
import research.sN.fiber_padding.Max465
import research.sN.fiber_padding.Max4General
import research.sN.fiber_padding.strong.Main

/-! Receipt for the results kept from the 2026-11-11 session: exact statements, restated
with `example`, and their axioms. Compile with `lake env lean` on a compute node. -/

open MaxCaterpillar MaxCaterpillar.Fiber

/-- MAX5: minimal first hidden width is nine (construction of width (9,11) and lower bound). -/
example :
    (∃ h₂ : ℕ, ∃ net : Network 5 9 h₂, ∀ x, net.eval x = Maximum 5 x) ∧
    (∀ (h₁ h₂ : ℕ) (net : Network 5 h₁ h₂), (∀ x, net.eval x = Maximum 5 x) → 9 ≤ h₁) :=
  Frontier.FirstNine.max5_min_first_width

/-- MAX4 at widths (6,3): the symmetry quotient of the exact fiber has two components. -/
example : Nonempty (ConnectedComponents (SymmetryQuotient 4 6 3) ≃ Fin 2) :=
  max4_6_3_has_two_components

/-- MAX4 at widths (6,4): one component. -/
example : Nonempty (ConnectedComponents (SymmetryQuotient 4 6 4) ≃ Fin 1) :=
  C64.max4_6_4_component_count

/-- MAX4 at widths (6,5): exactly one of the 65 components contains a network with a removable
hidden neuron (zero outgoing weights, or zero incoming weights and zero bias). -/
example :
    Nat.card {C : ConnectedComponents (SymmetryQuotient 4 6 5) // Padding.IsReducibleComponent C}
      = 1 :=
  Padding.max4_6_5_reducible_component_count

example :
    Nat.card {C : ConnectedComponents (SymmetryQuotient 4 6 5) //
      ∀ (net : Network 4 6 5) (hnet : ∀ x, net.eval x = Maximum 4 x),
        ((quotientMk ⟨net, hnet⟩ : SymmetryQuotient 4 6 5) :
          ConnectedComponents (SymmetryQuotient 4 6 5)) = C →
        ¬ ((∃ j, (∀ k, net.W₂ k j = 0) ∨ ((∀ i, net.W₁ j i = 0) ∧ net.b₁ j = 0)) ∨
            ∃ k, net.w₃ k = 0 ∨ ((∀ j, net.W₂ k j = 0) ∧ net.b₂ k = 0))} = 64 :=
  Padding.max4_6_5_exactly_64_components_without_removable_neuron

/-- The same count with the stronger notion: no network in the component is an expansion of a
smaller exact network (duplicate, proportional, dead and constant neurons merged). -/
example :
    Nat.card {C : ConnectedComponents (SymmetryQuotient 4 6 5) //
      ∀ net : ExactFiber 4 6 5,
        ((quotientMk net : SymmetryQuotient 4 6 5) :
          ConnectedComponents (SymmetryQuotient 4 6 5)) = C →
        ¬ Padding.Strong.IsExpandedSolution net.val} = 64 :=
  Padding.Strong.Main.max4_6_5_exactly_64_components_without_expandedSolution

#print axioms Frontier.FirstNine.max5_min_first_width
#print axioms max4_6_3_has_two_components
#print axioms C64.max4_6_4_component_count
#print axioms Padding.max4_6_5_reducible_component_count
#print axioms Padding.max4_6_5_exactly_64_components_without_removable_neuron
#print axioms Padding.Strong.Main.max4_6_5_exactly_64_components_without_expandedSolution
