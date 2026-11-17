import research.sN.wip_counts.coord.R5
import research.sN.wip_counts.fork67.Main

/-! Coordinator check of round 6: the fork component persists at every second width ≥ 6. -/

open MaxCaterpillar MaxCaterpillar.Fiber

namespace MaxCaterpillar.Fiber.WipCoord

/-- At least four components at (6, 6+m) for every m. -/
example (m : ℕ) :
    ∃ f : Fin 4 → ConnectedComponents (SymmetryQuotient 4 6 (6 + m)), Function.Injective f :=
  WipFork67.max4_6_components_ge_four m

theorem count_6_7_ge_four (n : ℕ) (h : HasComponentCount 4 6 7 n) : 4 ≤ n := by
  obtain ⟨f, hf⟩ := WipFork67.max4_6_components_ge_four 1
  obtain ⟨e⟩ := h
  have := Fintype.card_le_of_injective (fun i => e (f i)) (fun a b hab => hf (e.injective hab))
  simpa using this

/-- The conjectured count 3 at (6,7) is false. -/
theorem not_count_6_7_three : ¬ HasComponentCount 4 6 7 3 := fun h => by
  have := count_6_7_ge_four 3 h
  exact absurd this (by norm_num)

end MaxCaterpillar.Fiber.WipCoord

#print axioms MaxCaterpillar.Fiber.WipFork67.max4_6_components_ge_four
#print axioms MaxCaterpillar.Fiber.WipCoord.not_count_6_7_three
