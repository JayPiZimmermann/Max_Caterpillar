import research.sN.wip_counts.normal73z2.Main
import research.sN.wip_counts.code73.Defs

/-! # Receipt for `normalFormP7_z2`

The interface definitions are restated verbatim (checked by `Iff.rfl` / `rfl`), the headline is
restated with `example`, and its axioms are printed.
-/

set_option autoImplicit false

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators

example (net : Network 4 7 3) : MaxCaterpillar.Fiber.WipNormal73z2.P7Form net ↔ (net.HasZeroBiases ∧ net.w₃ = ![1, -1, 1] ∧ ∃ (U : Fin 2 → Fin 2 → ℝ) (α β : ℝ), U 0 0 * U 1 1 - U 0 1 * U 1 0 ≠ 0 ∧ α * U 0 0 + β * U 1 0 = 1 ∧ α * U 0 1 + β * U 1 1 = -1 ∧ net.W₁ 0 = ![1, -1, 0, 0] ∧ net.W₁ 1 = ![0, 0, 1, -1] ∧ net.W₁ 2 = ![0, U 0 0, 0, U 0 1] ∧ net.W₁ 3 = ![0, -U 0 0, 0, -U 0 1] ∧ net.W₁ 4 = ![0, U 1 0, 0, U 1 1] ∧ net.W₁ 5 = ![0, -U 1 0, 0, -U 1 1] ∧ net.W₂ 2 = ![1, -1, α, -α, β, -β, 0]) :=
  Iff.rfl

example : (MaxCaterpillar.Fiber.WipNormal73z2.ref73).val = maxFourNet.padFirst 1 := rfl

/-- The interface coincides with the one used by `code73` (for the later assembly). -/
example (net : Network 4 7 3) :
    MaxCaterpillar.Fiber.WipNormal73z2.P7Form net ↔ MaxCaterpillar.Fiber.WipCode73.P7Form net :=
  Iff.rfl

example : MaxCaterpillar.Fiber.WipNormal73z2.ref73 = MaxCaterpillar.Fiber.WipCode73.ref73 := rfl

/-- Nonvacuity: the bridge point at `u = 0` (paired code plus the seventh row `x₂`) is an exact
(7,3) network with exactly two rows of zero coordinate sum. -/
example : ∃ net : ExactFiber 4 7 3,
    (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2 := by
  refine ⟨MaxCaterpillar.Fiber.WipPlanar73.C73.bridgePoint 0 le_rfl zero_le_one, ?_⟩
  have hset : (Finset.univ.filter fun j : Fin (6 + 1) =>
      (∑ i, (MaxCaterpillar.Fiber.WipPlanar73.C73.bridgePoint 0 le_rfl
        zero_le_one).val.W₁ j i) = 0) =
      {Fin.castAdd 1 (0 : Fin 6), Fin.castAdd 1 (1 : Fin 6)} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hW : (MaxCaterpillar.Fiber.WipPlanar73.C73.bridgePoint 0 le_rfl
          zero_le_one).val.W₁ (Fin.castAdd 1 i) = maxFourNet.W₁ i := by
        show Fin.append maxFourNet.W₁ (fun _ : Fin 1 => (![0, 0, 1, -0] : Point 4))
          (Fin.castAdd 1 i) = _
        rw [Fin.append_left]
      rw [hW]
      fin_cases i <;> simp [maxFourNet, Fin.sum_univ_four, Fin.ext_iff]
    · have hW : (MaxCaterpillar.Fiber.WipPlanar73.C73.bridgePoint 0 le_rfl
          zero_le_one).val.W₁ (Fin.natAdd 6 i) = ![0, 0, 1, -0] := by
        show Fin.append maxFourNet.W₁ (fun _ : Fin 1 => (![0, 0, 1, -0] : Point 4))
          (Fin.natAdd 6 i) = _
        rw [Fin.append_right]
      rw [hW]
      fin_cases i
      simp [Fin.sum_univ_four, Fin.ext_iff]
  rw [hset]
  decide

/-- **Headline.** Every exact (7,3) network with exactly two first-layer rows of zero coordinate
sum lies in the component of `ref73` or in the component of a `P7Form` network. -/
example (net : ExactFiber 4 7 3)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 2) :
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
        ConnectedComponents.mk (quotientMk MaxCaterpillar.Fiber.WipNormal73z2.ref73) ∨
      ∃ net' : ExactFiber 4 7 3, MaxCaterpillar.Fiber.WipNormal73z2.P7Form net'.val ∧
        (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
          ConnectedComponents.mk (quotientMk net') :=
  MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2 net hz

#print axioms MaxCaterpillar.Fiber.WipNormal73z2.normalFormP7_z2
