import research.sN.wip_counts.planar73.s73.BridgeFamily

/-! # The mirror bridge family lies in the reducible component

For `v ≥ 1` the planar `paired7` data
`r = (0,0,1,-v)` (seventh row `x2 - v x3`), positive base neuron
`G = v relu x3 - v relu (-x3) + relu (x2 - v x3) = max (x2, v x3)`, negative base neuron
`H = -relu (x2-x3) + (v-1) relu x3 + relu (-x3)` (seventh coefficients `a = 1`, `b = 0`)
is exact (`baseExact_mirror`, from the real identity `mirror_identity`). It is neither
signed- nor split-compatible for `v > 1` (hand check, not formalized), i.e. it is an essential
planar solution with seventh ray in `(0°,45°)`. Moving `v` to `1` (`joined_mirror_one`) makes the
seventh row equal to the row `x2 - x3`; the seventh coefficient is then transferred onto that
feature (`joined_mirror_transfer`), reaching the signed base with zero seventh coefficients, which
has a removable neuron. Hence the whole family lies in the component of the padded
`maxFourNet` (`mirrorFam_component`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73.R1S73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73 MaxCaterpillar.Fiber.Padding
  MaxCaterpillar.Fiber.WipPlanar73.C74

/-- The real identity behind the mirror family. -/
lemma mirror_identity (v y z : ℝ) (hv : 1 ≤ v) :
    relu (v * z + relu (y - v * z)) - relu (-relu (y - z) + (v - 1) * relu z + relu (-z)) =
      max y z := by
  rcases le_total 0 z with hz | hz
  · have hvz : z ≤ v * z := by
      have := mul_le_mul_of_nonneg_right hv hz
      linarith
    have hv1 : (v - 1) * z = v * z - z := by ring
    rw [relu_of_nonneg hz, relu_of_nonpos (by linarith : -z ≤ 0), hv1]
    rcases le_total z y with hyz | hyz
    · rw [max_eq_left hyz, relu_of_nonneg (by linarith : 0 ≤ y - z)]
      rcases le_total (v * z) y with h1 | h1
      · rw [relu_of_nonneg (by linarith : 0 ≤ y - v * z),
          relu_of_nonneg (by linarith : 0 ≤ v * z + (y - v * z)),
          relu_of_nonpos (by linarith : -(y - z) + (v * z - z) + 0 ≤ 0)]
        ring
      · rw [relu_of_nonpos (by linarith : y - v * z ≤ 0),
          relu_of_nonneg (by linarith : 0 ≤ v * z + 0),
          relu_of_nonneg (by linarith : 0 ≤ -(y - z) + (v * z - z) + 0)]
        ring
    · rw [max_eq_right hyz, relu_of_nonpos (by linarith : y - z ≤ 0),
        relu_of_nonpos (by linarith : y - v * z ≤ 0),
        relu_of_nonneg (by linarith : 0 ≤ v * z + 0),
        relu_of_nonneg (by linarith : 0 ≤ -0 + (v * z - z) + 0)]
      ring
  · have hvz : v * z ≤ z := by
      have := mul_le_mul_of_nonpos_right hv hz
      linarith
    rw [relu_of_nonpos hz, relu_of_nonneg (by linarith : 0 ≤ -z)]
    rcases le_total z y with hyz | hyz
    · rw [max_eq_left hyz, relu_of_nonneg (by linarith : 0 ≤ y - z),
        relu_of_nonneg (by linarith : 0 ≤ y - v * z)]
      have e1 : v * z + (y - v * z) = y := by ring
      have e2 : -(y - z) + (v - 1) * 0 + -z = -y := by ring
      rw [e1, e2]
      rcases le_total 0 y with hy | hy
      · rw [relu_of_nonneg hy, relu_of_nonpos (by linarith : -y ≤ 0)]
        ring
      · rw [relu_of_nonpos hy, relu_of_nonneg (by linarith : 0 ≤ -y)]
        ring
    · rw [max_eq_right hyz, relu_of_nonpos (by linarith : y - z ≤ 0)]
      have e2 : -0 + (v - 1) * 0 + -z = -z := by ring
      have hG : v * z + relu (y - v * z) ≤ 0 := by
        rcases le_total 0 (y - v * z) with h1 | h1
        · rw [relu_of_nonneg h1]
          linarith
        · rw [relu_of_nonpos h1]
          linarith
      rw [e2, relu_of_nonneg (by linarith : 0 ≤ -z), relu_of_nonpos hG]
      ring

/-- Seventh row `x2 - v x3`. -/
noncomputable def rMir (v : ℝ) : Point 4 :=
  fun i => (![0, 0, 1, 0] : Point 4) i + v * (![0, 0, 0, -1] : Point 4) i

/-- Positive base row `(0,0,0,0,v,-v)`. -/
noncomputable def gMir (v : ℝ) : Fin 6 → ℝ :=
  fun j => v * (![0, 0, 0, 0, 1, -1] : Fin 6 → ℝ) j

/-- Negative base row `(0,-1,0,0,v-1,1)`. -/
noncomputable def hMir (v : ℝ) : Fin 6 → ℝ :=
  fun j => (![0, -1, 0, 0, -1, 1] : Fin 6 → ℝ) j + v * (![0, 0, 0, 0, 1, 0] : Fin 6 → ℝ) j

lemma rMir_lit (v : ℝ) : rMir v = ![0, 0, 1, -v] := by
  funext i
  fin_cases i <;> simp [rMir]

lemma gMir_lit (v : ℝ) : gMir v = ![0, 0, 0, 0, v, -v] := by
  funext j
  fin_cases j <;> simp [gMir]

lemma hMir_lit (v : ℝ) : hMir v = ![0, -1, 0, 0, v - 1, 1] := by
  funext j
  fin_cases j <;> simp [hMir] <;> ring

lemma gPre_mirG (v : ℝ) (x : Point 4) :
    gPre (rMir v) (gMir v) 1 x = v * x 3 + relu (x 2 - v * x 3) := by
  rw [rMir_lit, gMir_lit]
  unfold gPre
  rw [sum6_lit, lin_lit]
  have e : (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 + -v * x 3 = x 2 - v * x 3 := by ring
  rw [e]
  linear_combination v * relu_sub_relu_neg (x 3)

lemma gPre_mirH (v : ℝ) (x : Point 4) :
    gPre (rMir v) (hMir v) 0 x = -relu (x 2 - x 3) + (v - 1) * relu (x 3) + relu (-x 3) := by
  rw [hMir_lit]
  unfold gPre
  rw [sum6_lit]
  ring

/-- **The mirror family is exact.** -/
theorem baseExact_mirror (v : ℝ) (hv : 1 ≤ v) : BaseExact (rMir v) (gMir v) (hMir v) 1 0 := by
  intro x
  change relu (gPre (rMir v) (gMir v) 1 x) - relu (gPre (rMir v) (hMir v) 0 x) = max (x 2) (x 3)
  rw [gPre_mirG, gPre_mirH]
  exact mirror_identity v (x 2) (x 3) hv

lemma continuous_rMir : Continuous rMir :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

lemma continuous_gMir : Continuous gMir :=
  continuous_pi fun _ => continuous_id.mul continuous_const

lemma continuous_hMir : Continuous hMir :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

/-- **Moving `v` down to `1` inside the family.** -/
theorem joined_mirror_one (v : ℝ) (hv : 1 ≤ v) :
    Joined (paired7Fiber (rMir v) (gMir v) (hMir v) 1 0 (baseExact_mirror v hv))
      (paired7Fiber (rMir 1) (gMir 1) (hMir 1) 1 0 (baseExact_mirror 1 le_rfl)) := by
  have hvt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 ≤ (1 - t) * v + t * 1 := by
    intro t ht0 ht1
    nlinarith
  have hc : Continuous fun t : ℝ => (1 - t) * v + t * 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hJ := joined_paired7 (fun t => rMir ((1 - t) * v + t * 1))
    (fun t => gMir ((1 - t) * v + t * 1)) (fun t => hMir ((1 - t) * v + t * 1))
    (fun _ => 1) (fun _ => 0) (continuous_rMir.comp hc) (continuous_gMir.comp hc)
    (continuous_hMir.comp hc) continuous_const continuous_const
    (fun t ht0 ht1 => baseExact_mirror _ (hvt t ht0 ht1))
  have e0 : (1 - 0) * v + 0 * 1 = v := by ring
  have e1 : (1 - 1) * v + 1 * 1 = (1 : ℝ) := by ring
  have E0 := paired7Fiber_congr (r := rMir ((1 - 0) * v + 0 * 1)) (r' := rMir v)
    (g := gMir ((1 - 0) * v + 0 * 1)) (g' := gMir v)
    (h := hMir ((1 - 0) * v + 0 * 1)) (h' := hMir v) (a := 1) (a' := 1) (b := 0) (b' := 0)
    (by rw [e0]) (by rw [e0]) (by rw [e0]) rfl rfl
    (baseExact_mirror _ (hvt 0 le_rfl zero_le_one)) (baseExact_mirror v hv)
  have E1 := paired7Fiber_congr (r := rMir ((1 - 1) * v + 1 * 1)) (r' := rMir 1)
    (g := gMir ((1 - 1) * v + 1 * 1)) (g' := gMir 1)
    (h := hMir ((1 - 1) * v + 1 * 1)) (h' := hMir 1) (a := 1) (a' := 1) (b := 0) (b' := 0)
    (by rw [e1]) (by rw [e1]) (by rw [e1]) rfl rfl
    (baseExact_mirror _ (hvt 1 zero_le_one le_rfl)) (baseExact_mirror 1 le_rfl)
  rw [E0, E1] at hJ
  exact hJ

/-- Positive base row of the transfer path: `(0, s, 0, 0, 1, -1)`. -/
noncomputable def gT (s : ℝ) : Fin 6 → ℝ :=
  fun j => (![0, 0, 0, 0, 1, -1] : Fin 6 → ℝ) j + s * (![0, 1, 0, 0, 0, 0] : Fin 6 → ℝ) j

lemma gT_lit (s : ℝ) : gT s = ![0, s, 0, 0, 1, -1] := by
  funext j
  fin_cases j <;> simp [gT]

lemma gPre_gT (s : ℝ) (x : Point 4) :
    gPre (rMir 1) (gT s) (1 - s) x = 1 * x 3 + relu (x 2 - 1 * x 3) := by
  rw [rMir_lit, gT_lit]
  unfold gPre
  rw [sum6_lit, lin_lit]
  have e : (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 + -1 * x 3 = x 2 - 1 * x 3 := by ring
  have e' : x 2 - 1 * x 3 = x 2 - x 3 := by ring
  rw [e, e']
  linear_combination relu_sub_relu_neg (x 3)

theorem baseExact_transfer (s : ℝ) : BaseExact (rMir 1) (gT s) (hMir 1) (1 - s) 0 := by
  intro x
  change relu (gPre (rMir 1) (gT s) (1 - s) x) - relu (gPre (rMir 1) (hMir 1) 0 x) =
    max (x 2) (x 3)
  rw [gPre_gT, gPre_mirH]
  exact mirror_identity 1 (x 2) (x 3) le_rfl

/-- **Transferring the seventh coefficient onto the duplicated feature `relu (x2 - x3)`.** -/
theorem joined_mirror_transfer :
    Joined (paired7Fiber (rMir 1) (gMir 1) (hMir 1) 1 0 (baseExact_mirror 1 le_rfl))
      (paired7Fiber (rMir 1) gS hS1 0 0 (baseExact_signed1 (rMir 1))) := by
  have hJ := joined_paired7 (fun _ => rMir 1) (fun s => gT s) (fun _ => hMir 1)
    (fun s => 1 - s) (fun _ => 0) continuous_const
    (continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const))
    continuous_const (continuous_const.sub continuous_id) continuous_const
    (fun s _ _ => baseExact_transfer s)
  have E0 := paired7Fiber_congr (r := rMir 1) (r' := rMir 1) (g := gT 0) (g' := gMir 1)
    (h := hMir 1) (h' := hMir 1) (a := 1 - 0) (a' := 1) (b := 0) (b' := 0)
    rfl (by rw [gT_lit, gMir_lit]) rfl (by ring) rfl
    (baseExact_transfer 0) (baseExact_mirror 1 le_rfl)
  have E1 := paired7Fiber_congr (r := rMir 1) (r' := rMir 1) (g := gT 1) (g' := gS)
    (h := hMir 1) (h' := hS1) (a := 1 - 1) (a' := 0) (b := 0) (b' := 0)
    rfl (by rw [gT_lit]; rfl) (by rw [hMir_lit]; funext j; fin_cases j <;> norm_num [hS1])
    (by ring) rfl (baseExact_transfer 1) (baseExact_signed1 (rMir 1))
  rw [E0, E1] at hJ
  exact hJ

/-- **The mirror family lies in the component of the padded `maxFourNet`.** -/
theorem mirrorFam_component (v : ℝ) (hv : 1 ≤ v) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber (rMir v) (gMir v) (hMir v) 1 0
        (baseExact_mirror v hv))) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  rw [quotient_component_eq_of_joined (joined_mirror_one v hv),
    quotient_component_eq_of_joined joined_mirror_transfer]
  exact paired7_component_of_zero_out (rMir 1) gS hS1 (baseExact_signed1 (rMir 1))

end MaxCaterpillar.Fiber.WipPlanar73.R1S73
