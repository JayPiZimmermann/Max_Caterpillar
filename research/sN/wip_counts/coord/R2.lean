import research.sN.wip_counts.coord.P7
import research.sN.wip_counts.normal73z2.Main
import research.sN.wip_counts.sep66.Count

/-! Coordinator check of round 2. -/

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

namespace MaxCaterpillar.Fiber.WipCoord

example (n : Network 4 7 3) : WipNormal73z2.P7Form n ↔ WipCode73.P7Form n := Iff.rfl
example : WipNormal73z2.ref73 = WipPlanar73.ref73 := rfl

/-- Every exact (7,3) network with exactly two first-layer rows of coordinate sum zero lies in
the component of the padded minimal network. -/
theorem z2_component (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  rcases WipNormal73z2.normalFormP7_z2 net hz with h | ⟨net', h', h2⟩
  · exact h
  · exact h2.trans (p7_component net' h')

/-- For every second width at least five, the Max4 fiber at first width six has at least
three components. -/
example (m : ℕ) :
    ∃ f : Fin 3 → ConnectedComponents (SymmetryQuotient 4 6 (5 + m)), Function.Injective f :=
  WipSep66.max4_6_components_ge_three m

end MaxCaterpillar.Fiber.WipCoord

#print axioms MaxCaterpillar.Fiber.WipCoord.z2_component
#print axioms MaxCaterpillar.Fiber.WipSep66.max4_6_components_ge_three
