import research.sN.wip_counts.planar73.s73.Segment

/-! # The full bridge family lies in the reducible component

C73's bridge network `bridgePoint u` has seventh row `x2 - u x3`, positive base neuron
`relu (relu (x2-x3) + relu x3 - (1-u) relu (-x3))` and negative base neuron
`relu (-relu (x2-x3) - relu x3 + relu (-x3) + relu (x2 - u x3))`. The coefficient `-1` of
`relu x3` in the negative base neuron can be replaced by any `c ≤ u - 1`: where `x3 > 0` the
negative base preactivation is then `≤ 0` (`relu` is monotone and 1-Lipschitz), so its relu does
not depend on `c` (`relu_bridgeNeg_indep`). Hence the whole family is exact
(`baseExact_bridgeFam`) and joined to `bridgePoint u` (`joined_bridgeFam`), so it lies in the
component of the padded `maxFourNet` (`bridgeFam_component`).

(By the hand classification in NOTES.md these are exactly the essential planar solutions with
seventh row `x2 - u x3`, `0 < u < 1`, up to rescaling of the seventh neuron; that
classification is not formalized.)
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.R1S73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73 MaxCaterpillar.Fiber.Padding
  MaxCaterpillar.Fiber.WipPlanar73.C74

/-- Negative base row of the bridge family: `(0, -1, 0, 0, c, 1)`. -/
noncomputable def hBr (c : ℝ) : Fin 6 → ℝ :=
  fun j => (![0, -1, 0, 0, 0, 1] : Fin 6 → ℝ) j + c * (![0, 0, 0, 0, 1, 0] : Fin 6 → ℝ) j

lemma hBr_lit (c : ℝ) : hBr c = ![0, -1, 0, 0, c, 1] := by
  funext j
  fin_cases j <;> simp [hBr]

lemma continuous_hBr : Continuous hBr :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

lemma relu_sub_relu_le {p q : ℝ} (h : q ≤ p) : relu p - relu q ≤ p - q := by
  rcases le_total 0 q with hq | hq
  · rw [relu_of_nonneg hq, relu_of_nonneg (le_trans hq h)]
  · rw [relu_of_nonpos hq]
    rcases le_total 0 p with hp | hp
    · rw [relu_of_nonneg hp]
      linarith
    · rw [relu_of_nonpos hp]
      linarith

lemma gPre_bridgeNeg (u c : ℝ) (x : Point 4) :
    gPre ![0, 0, 1, -u] (hBr c) 1 x =
      -relu (x 2 - x 3) + c * relu (x 3) + relu (-x 3) + relu (x 2 - u * x 3) := by
  rw [hBr_lit]
  unfold gPre
  rw [sum6_lit, lin_lit]
  have e : (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 + -u * x 3 = x 2 - u * x 3 := by ring
  rw [e]
  ring

lemma relu_bridgeNeg_indep (u c : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hc : c ≤ u - 1)
    (x : Point 4) :
    relu (gPre ![0, 0, 1, -u] (hBr c) 1 x) = relu (gPre ![0, 0, 1, -u] (hBr (-1)) 1 x) := by
  rw [gPre_bridgeNeg, gPre_bridgeNeg]
  rcases le_total (x 3) 0 with h3 | h3
  · rw [relu_of_nonpos h3]
    simp
  · have hlip : relu (x 2 - u * x 3) - relu (x 2 - x 3) ≤ (1 - u) * x 3 := by
      have := relu_sub_relu_le (show x 2 - x 3 ≤ x 2 - u * x 3 by nlinarith)
      linarith
    have hc' : c * x 3 ≤ (u - 1) * x 3 := mul_le_mul_of_nonneg_right hc h3
    have hux : 0 ≤ u * x 3 := mul_nonneg h0 h3
    have A1 : -relu (x 2 - x 3) + c * relu (x 3) + relu (-x 3) + relu (x 2 - u * x 3) ≤ 0 := by
      rw [relu_of_nonneg h3, relu_of_nonpos (by linarith : -x 3 ≤ 0)]
      linarith
    have A2 : -relu (x 2 - x 3) + -1 * relu (x 3) + relu (-x 3) + relu (x 2 - u * x 3) ≤ 0 := by
      rw [relu_of_nonneg h3, relu_of_nonpos (by linarith : -x 3 ≤ 0)]
      linarith
    rw [relu_of_nonpos A1, relu_of_nonpos A2]

lemma hBr_neg_one : hBr (-1) = hS := by
  rw [hBr_lit]
  rfl

/-- **The bridge family is exact.** -/
theorem baseExact_bridgeFam (u c : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hc : c ≤ u - 1) :
    BaseExact ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1] (hBr c) 0 1 := by
  intro x
  have e := base_seg3 u h0 h1 x
  have hi := relu_bridgeNeg_indep u c h0 h1 hc x
  rw [← hBr_neg_one] at e
  change relu (gPre ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1] 0 x) -
    relu (gPre ![0, 0, 1, -u] (hBr (-1)) 1 x) = max (x 2) (x 3) at e
  change relu (gPre ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1] 0 x) -
    relu (gPre ![0, 0, 1, -u] (hBr c) 1 x) = max (x 2) (x 3)
  rw [hi]
  exact e

/-- **Every member of the bridge family is joined to C73's bridge network.** -/
theorem joined_bridgeFam (u c : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hc : c ≤ u - 1) :
    Joined (paired7Fiber ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1] (hBr c) 0 1
      (baseExact_bridgeFam u c h0 h1 hc)) (bridgePoint u h0 h1) := by
  have hcu : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * c + t * (-1) ≤ u - 1 := by
    intro t ht0 ht1
    nlinarith
  have hJ := joined_paired7 (fun _ => ![0, 0, 1, -u]) (fun _ => ![0, 1, 0, 0, 1, u - 1])
    (fun t => hBr ((1 - t) * c + t * (-1))) (fun _ => 0) (fun _ => 1) continuous_const
    continuous_const
    (continuous_hBr.comp (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)))
    continuous_const continuous_const
    (fun t ht0 ht1 => baseExact_bridgeFam u _ h0 h1 (hcu t ht0 ht1))
  have e0 := paired7Fiber_congr (r := ![0, 0, 1, -u]) (r' := ![0, 0, 1, -u])
    (g := ![0, 1, 0, 0, 1, u - 1]) (g' := ![0, 1, 0, 0, 1, u - 1])
    (h := hBr ((1 - 0) * c + 0 * (-1))) (h' := hBr c) (a := 0) (a' := 0) (b := 1) (b' := 1)
    rfl rfl (by congr 1; ring) rfl rfl
    (baseExact_bridgeFam u _ h0 h1 (hcu 0 le_rfl zero_le_one)) (baseExact_bridgeFam u c h0 h1 hc)
  have e1 := paired7Fiber_congr (r := ![0, 0, 1, -u]) (r' := ![0, 0, 1, -u])
    (g := ![0, 1, 0, 0, 1, u - 1]) (g' := ![0, 1, 0, 0, 1, u - 1])
    (h := hBr ((1 - 1) * c + 1 * (-1))) (h' := hS) (a := 0) (a' := 0) (b := 1) (b' := 1)
    rfl rfl (by rw [← hBr_neg_one]; congr 1; ring) rfl rfl
    (baseExact_bridgeFam u _ h0 h1 (hcu 1 zero_le_one le_rfl)) (base_seg3 u h0 h1)
  rw [e0, e1] at hJ
  exact hJ

/-- **The bridge family lies in the component of the padded `maxFourNet`.** -/
theorem bridgeFam_component (u c : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (hc : c ≤ u - 1) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, 1, -u] ![0, 1, 0, 0, 1, u - 1]
        (hBr c) 0 1 (baseExact_bridgeFam u c h0 h1 hc))) :
        ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  rw [quotient_component_eq_of_joined (joined_bridgeFam u c h0 h1 hc),
    (bridgePoint_component u h0 h1).2.1, mk_padFiber_eq_padFC]

end MaxCaterpillar.Fiber.WipPlanar73.R1S73
