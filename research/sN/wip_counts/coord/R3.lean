import research.sN.wip_counts.coord.R2
import research.sN.wip_counts.z5.Main
import research.sN.wip_counts.branch66.Count

/-! Coordinator check of round 3. -/

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

namespace MaxCaterpillar.Fiber.WipCoord

/-- Exactly five first rows of coordinate sum zero: the component of the padded minimal network. -/
example (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 5) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk WipPlanar73.ref73) :=
  WipZ5.z5_component net hz

/-- At least four components at (6,6). -/
example : ∃ f : Fin 4 → ConnectedComponents (SymmetryQuotient 4 6 6), Function.Injective f :=
  WipBranch66.max4_6_6_components_ge_four

theorem count_6_6_ge_four (n : ℕ) (h : HasComponentCount 4 6 6 n) : 4 ≤ n := by
  obtain ⟨f, hf⟩ := WipBranch66.max4_6_6_components_ge_four
  obtain ⟨e⟩ := h
  have := Fintype.card_le_of_injective (fun i => e (f i)) (fun a b hab => hf (e.injective hab))
  simpa using this

end MaxCaterpillar.Fiber.WipCoord

#print axioms MaxCaterpillar.Fiber.WipZ5.z5_component
#print axioms MaxCaterpillar.Fiber.WipBranch66.max4_6_6_components_ge_four
#print axioms MaxCaterpillar.Fiber.WipCoord.count_6_6_ge_four
