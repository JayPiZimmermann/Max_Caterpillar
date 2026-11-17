import research.sN.wip_counts.planar73.c73.Reducible

/-! # Exact (7,3) networks without removable neuron inside the reducible component

The interior points of the bridge use all seven first-hidden-layer neurons: the seventh row
`x₂ - u x₃` is not proportional to any other row for `0 < u < 1`, and no hidden neuron is
removable. They nevertheless lie in the component of the padded `maxFourNet`. So "having a
removable neuron" is not a property of whole components, and seven-row systems that are not
paddings of six-row systems do occur in the reducible component.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.C73

open BigOperators Frontier MaxCaterpillar.Fiber.Padding MaxCaterpillar.Fiber.WipPlanar73.C74

/-- The bridge network with seventh row `x₂ - u x₃`. -/
noncomputable def bridgePoint (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : ExactFiber 4 (6 + 1) 3 :=
  paired7Fiber ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1] hS 0 1 (base_seg3 u h0 h1)

theorem bridgePoint_W₁_last (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (bridgePoint u h0 h1).val.W₁ (Fin.natAdd 6 0) = ![0, 0, 1, -u] := by
  show Fin.append maxFourNet.W₁ (fun _ : Fin 1 => (![0, 0, 1, -u] : Point 4)) (Fin.natAdd 6 0) = _
  rw [Fin.append_right]

theorem paired7_not_firstRemovable (r : Point 4) (g h : Fin 6 → ℝ) (a b : ℝ) (hr : r ≠ 0)
    (hb : b ≠ 0) (j : Fin (6 + 1)) : ¬ FirstRemovable (paired7 r g h a b) j := by
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
  · rintro (ho | hi)
    · have h2 := ho 2
      simp only [paired7, Fin.append_left] at h2
      have h3 : pairedOuterCoefficients j' = 0 := h2
      fin_cases j' <;> norm_num [pairedOuterCoefficients] at h3
    · have h2 : ∀ i, maxFourNet.W₁ j' i = 0 := fun i => by
        have := hi.1 i
        simpa only [paired7, Fin.append_left] using this
      fin_cases j'
      · exact absurd (h2 0) (by norm_num [maxFourNet])
      · exact absurd (h2 2) (by norm_num [maxFourNet])
      · exact absurd (h2 1) (by norm_num [maxFourNet])
      · exact absurd (h2 1) (by norm_num [maxFourNet])
      · exact absurd (h2 3) (by norm_num [maxFourNet])
      · exact absurd (h2 3) (by norm_num [maxFourNet])
  · rintro (ho | hi)
    · have h2 := ho 1
      simp only [paired7, Fin.append_right] at h2
      exact hb h2
    · apply hr
      funext i
      have := hi.1 i
      simpa only [paired7, Fin.append_right] using this

/-- No hidden neuron of a bridge network is removable. -/
theorem bridgePoint_not_removable (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ¬ HasRemovableNeuron (bridgePoint u h0 h1).val := by
  rintro (⟨j, hj⟩ | ⟨k, hk⟩)
  · refine paired7_not_firstRemovable ![0, 0, 1, -u] _ hS 0 1 ?_ one_ne_zero j hj
    intro h
    have := congrFun h 2
    norm_num at this
  · exact not_secondRemovable_of_exact _ (bridgePoint u h0 h1).property k hk

/-- Every bridge network is joined to the padded `maxFourNet` inside the exact fiber. -/
theorem joined_bridgePoint (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Joined (padFiber 1 sgn63) (bridgePoint u h0 h1) := by
  have e1 : paired7Fiber 0 gS hS 0 0 (base_seg1 0) = padFiber 1 sgn63 :=
    Subtype.ext (paired7_zero gS hS)
  have j1 := joined_seg1
  have j2 := joined_seg2
  have j3 := joined_paired7 (fun t => ![0, 0, 1, -(t * u)])
    (fun t => ![0, 1, 0, 0, 1, t * u - 1]) (fun _ => hS) (fun _ => 0) (fun _ => 1)
    (continuous_vec4 continuous_const continuous_const continuous_const
      (continuous_id.mul continuous_const).neg)
    (continuous_vec6 continuous_const continuous_const continuous_const continuous_const
      continuous_const ((continuous_id.mul continuous_const).sub continuous_const))
    continuous_const continuous_const continuous_const
    (fun t ht0 ht1 => base_seg3 (t * u) (mul_nonneg ht0 h0) (by
      have := mul_le_mul ht1 h1 h0 zero_le_one
      linarith))
  have e23 : paired7Fiber ![0, 0, 1, 0] gS hS 0 1 (base_seg2 1 zero_le_one le_rfl) =
      paired7Fiber ![0, 0, 1, -(0 * u)] ![0, 1, 0, 0, 1, 0 * u - 1] hS 0 1
        (base_seg3 (0 * u) (by rw [zero_mul]) (by rw [zero_mul]; exact zero_le_one)) :=
    paired7Fiber_congr (by rw [zero_mul, neg_zero]) (by unfold gS; rw [zero_mul, zero_sub])
      rfl rfl rfl _ _
  have e3 : paired7Fiber ![0, 0, 1, -(1 * u)] ![0, 1, 0, 0, 1, 1 * u - 1] hS 0 1
        (base_seg3 (1 * u) (by rw [one_mul]; exact h0) (by rw [one_mul]; exact h1)) =
      bridgePoint u h0 h1 :=
    paired7Fiber_congr (by rw [one_mul]) (by rw [one_mul]) rfl rfl rfl _ _
  rw [e1] at j1
  rw [e23] at j2
  rw [e3] at j3
  exact (j1.trans j2).trans j3

/-- **Exact (7,3) networks without removable neuron in the reducible component.** For every
`u ∈ [0,1]` the bridge network is exact, has no removable hidden neuron, and lies in the
connected component of the padded `maxFourNet`, which is a reducible component. -/
theorem bridgePoint_component (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ¬ HasRemovableNeuron (bridgePoint u h0 h1).val ∧
    (ConnectedComponents.mk (quotientMk (bridgePoint u h0 h1)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      padFC (ConnectedComponents.mk (quotientMk sgn63)) ∧
    IsReducibleComponent (ConnectedComponents.mk (quotientMk (bridgePoint u h0 h1)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) := by
  have hc : (ConnectedComponents.mk (quotientMk (bridgePoint u h0 h1)) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      padFC (ConnectedComponents.mk (quotientMk sgn63)) := by
    rw [← mk_padFiber_eq_padFC]
    exact (component_mk_eq_of_joined (joined_bridgePoint u h0 h1)).symm
  refine ⟨bridgePoint_not_removable u h0 h1, hc, ?_⟩
  rw [hc]
  exact reducible_padFC_sgn63

end MaxCaterpillar.Fiber.WipPlanar73.C73
