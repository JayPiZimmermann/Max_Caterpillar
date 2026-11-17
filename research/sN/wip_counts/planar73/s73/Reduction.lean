import research.sN.wip_counts.planar73.c73.Main

/-! # Reduction of the (7,3) count to two explicit statements about `paired7`

`C73.paired7 r g h a b` is the exact-network family with the six rows of the paired code
`maxFourNet.W₁` (`x0-x1, x2-x3, x1, -x1, x3, -x3`), an arbitrary seventh row `r`, the standard
comparison neuron `relu (max (x0,x1) - max (x2,x3))`, and two base neurons with
coefficients `g, a` and `h, b`; it is exact iff `C73.BaseExact r g h a b`
(`relu (g·φ + a relu (r·x)) - relu (h·φ + b relu (r·x)) = max (x2, x3)`).

* `NormalFormHyp` (H1, OPEN): every exact (7,3) network lies in the component of the symmetry
  quotient of some exact `paired7` network.
* `BaseConnectedHyp` (H2, OPEN): every exact `paired7` network lies in the component of the
  padded `maxFourNet`.
* `max4_7_3_count_one_of_hyps` : H1 ∧ H2 → `HasComponentCount 4 7 3 1`.
* Unconditional pieces of H2: `paired7_component_of_zero_out` (seventh coefficients `a = b = 0`),
  `paired7_component_of_zero_row` (seventh row `r = 0`).
* Nonvacuity of the quantified domain: `baseExact_nonempty`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.R1S73

open MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73 MaxCaterpillar.Fiber.Padding
  MaxCaterpillar.Fiber.WipPlanar73.C74

/-- **(H1, open)** Every exact (7,3) network is in the component of an exact `paired7`
network. -/
def NormalFormHyp : Prop :=
  ∀ net : ExactFiber 4 7 3, ∃ (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact r g h a b),
    (ConnectedComponents.mk (quotientMk net) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb))

/-- **(H2, open)** Every exact `paired7` network is in the component of the padded
`maxFourNet`. -/
def BaseConnectedHyp : Prop :=
  ∀ (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (hb : BaseExact r g h a b),
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63))

/-- **Conditional count.** H1 and H2 imply that the (7,3) quotient is connected. -/
theorem max4_7_3_count_one_of_hyps (h1 : NormalFormHyp) (h2 : BaseConnectedHyp) :
    HasComponentCount 4 7 3 1 := by
  rw [max4_7_3_connected_iff]
  intro C
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨net, rfl⟩ := quotientMk_surjective q
  obtain ⟨r, g, h, a, b, hb, e⟩ := h1 net
  have e2 := h2 r g h a b hb
  have e3 := mk_padFiber_eq_padFC sgn63
  rw [(max4_7_3_reducible_iff_eq _)]
  exact e.trans (e2.trans e3)

/-- The component of the padded `maxFourNet` is reducible (restated). -/
theorem reducible_pad_sgn63 :
    IsReducibleComponent (ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) :
      ConnectedComponents (SymmetryQuotient 4 7 3)) := by
  rw [mk_padFiber_eq_padFC]
  exact reducible_padFC_sgn63

/-- **H2 when both base neurons ignore the seventh row** (`a = b = 0`): the seventh
first-hidden-layer neuron has zero outgoing weights. -/
theorem paired7_component_of_zero_out (r : Point 4) (g h : Fin 6 → ℝ)
    (hb : BaseExact r g h 0 0) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber r g h 0 0 hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  apply max4_7_3_removable_component
  refine Or.inl ⟨Fin.natAdd 6 (0 : Fin 1), Or.inl ?_⟩
  intro k
  fin_cases k <;> simp [paired7Fiber, paired7]

/-- **H2 when the seventh row vanishes** (`r = 0`): the seventh first-hidden-layer neuron has
zero incoming weights and zero bias. -/
theorem paired7_component_of_zero_row (g h : Fin 6 → ℝ) (a b : ℝ)
    (hb : BaseExact 0 g h a b) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber 0 g h a b hb)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  apply max4_7_3_removable_component
  refine Or.inl ⟨Fin.natAdd 6 (0 : Fin 1), Or.inr ⟨fun i => ?_, ?_⟩⟩
  · simp [paired7Fiber, paired7]
  · simp [paired7Fiber, paired7]

/-- The hypotheses quantify over a nonempty set: the signed base with any seventh row and
zero seventh coefficients is exact. -/
theorem baseExact_nonempty (r : Point 4) : BaseExact r gS hS 0 0 := base_seg1 r

end MaxCaterpillar.Fiber.WipPlanar73.R1S73
