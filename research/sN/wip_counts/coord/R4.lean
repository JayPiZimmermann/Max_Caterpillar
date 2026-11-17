import research.sN.wip_counts.coord.R2
import research.sN.wip_counts.pp73.Main
import research.sN.wip_counts.star66.Count

/-! Coordinator check of round 4. -/

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

namespace MaxCaterpillar.Fiber.WipCoord

example (net : Network 4 7 3) : WipPP73.CForm net ↔
    net.HasZeroBiases ∧ ∃ (c : Fin 3) (j0 k0 : Fin 7) (ca cb μ : ℝ), 0 < ca ∧ 0 < cb ∧ 0 < μ ∧
      net.W₁ j0 = ![ca, -ca, 0, 0] ∧ net.W₁ k0 = ![0, 0, cb, -cb] ∧ net.w₃ c * μ = 1 ∧
      ∀ x : Fin 4 → ℝ, (∑ j, net.W₂ c j * relu (∑ i, net.W₁ j i * x i)) =
        μ * (max (x 0) (x 1) - max (x 2) (x 3)) := Iff.rfl

/-- Comparator form lies in the component of the padded minimal network. -/
example (net : ExactFiber 4 7 3) (h : WipPP73.CForm net.val) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) :=
  WipPP73.pp73 net h

theorem count_6_6_ge_five (n : ℕ) (h : HasComponentCount 4 6 6 n) : 5 ≤ n := by
  obtain ⟨f, hf⟩ := WipStar66.max4_6_6_components_ge_five
  obtain ⟨e⟩ := h
  have := Fintype.card_le_of_injective (fun i => e (f i)) (fun a b hab => hf (e.injective hab))
  simpa using this

end MaxCaterpillar.Fiber.WipCoord

#print axioms MaxCaterpillar.Fiber.WipPP73.pp73
#print axioms MaxCaterpillar.Fiber.WipCoord.count_6_6_ge_five
