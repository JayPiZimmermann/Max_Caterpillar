import research.sN.wip_counts.planar73.c73.Interior
import research.sN.wip_counts.planar73.c73.Discharge

/-! # Max4 fiber at widths (7,3): the reducible component (trimmed copy)

Trimmed copy of the archived `c73_83/Main.lean`: only the two statements consumed by the
planar classification are kept.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding MaxCaterpillar.Fiber.WipPlanar73.C74

/-- **Every exact (7,3) network with a removable hidden neuron lies in the component of the
padded `maxFourNet`.** -/
theorem max4_7_3_removable_component (net : ExactFiber 4 7 3)
    (h : HasRemovableNeuron net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  rw [mk_padFiber_eq_padFC]
  exact (max4_7_3_reducible_iff_eq _).1 ⟨net, h, rfl⟩

/-- **The (7,3) quotient is connected iff every component contains an exact network with a
removable hidden neuron.** -/
theorem max4_7_3_connected_iff :
    HasComponentCount 4 7 3 1 ↔
      ∀ C : ConnectedComponents (SymmetryQuotient 4 7 3), IsReducibleComponent C :=
  max4_7_3_count_one_iff

end MaxCaterpillar.Fiber.WipPlanar73.C73
