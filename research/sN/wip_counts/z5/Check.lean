import research.sN.wip_counts.z5.Main

/-! # z5: check of the headline `z5_component` -/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

example (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) :=
  z5_component net hz

#print axioms z5_component

end MaxCaterpillar.Fiber.WipZ5
