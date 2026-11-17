import research.sN.wip_counts.planar73.Main
import research.sN.wip_counts.code73.Final

/-! Coordinator check: the two (7,3) pieces fit together. Every exact (7,3) network in
seven-row paired form (any invertible code) lies in the component of the padded
`maxFourNet`. -/

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber

namespace MaxCaterpillar.Fiber.WipCoord

-- the interface definitions of the two packages agree
example (n : Network 4 7 3) : WipCode73.P7FormId n ↔ WipPlanar73.P7FormId n := Iff.rfl
example : WipCode73.ref73 = WipPlanar73.ref73 := rfl
example (n : Network 4 7 3) : WipCode73.P7Form n ↔
    n.HasZeroBiases ∧ n.w₃ = ![1, -1, 1] ∧ ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ),
      U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧ α * U 0 0 + β * U 1 0 = 1 ∧
      α * U 0 1 + β * U 1 1 = -1 ∧ n.W₁ 0 = ![1, -1, 0, 0] ∧ n.W₁ 1 = ![0, 0, 1, -1] ∧
      n.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ n.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧
      n.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ n.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧
      n.W₂ 2 = ![1, -1, α, -α, β, -β, 0] := Iff.rfl
example : (WipPlanar73.ref73 : ExactFiber 4 7 3).val = maxFourNet.padFirst 1 := rfl

theorem p7_component (net : ExactFiber 4 7 3) (h : WipCode73.P7Form net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) := by
  rcases WipCode73.codeMoveToId net h with h1 | ⟨net', h', h2⟩
  · exact h1
  · exact h2.trans (WipPlanar73.baseConnectedId net' h')

end MaxCaterpillar.Fiber.WipCoord

#print axioms MaxCaterpillar.Fiber.WipCoord.p7_component
