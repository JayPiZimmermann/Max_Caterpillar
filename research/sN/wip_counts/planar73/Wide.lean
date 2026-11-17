import research.sN.wip_counts.planar73.Seg

/-! # The wide bridge family

For `0 ≤ w ≤ 1` and `κ ≥ 1` the planar data
`G = κ σ(x₂-x₃) + σ(x₃) + κ(w-1) σ(-x₃)`,
`H = -σ(x₂-x₃) + κ(w-1) σ(x₃) + σ(-x₃) + κ σ(x₂ - w x₃)`
(seventh row `x₂ - w x₃`, seventh coefficients `0` and `κ`) is exact (`baseExact_wide`). At
`κ = 1` it is the bridge network with `c = w - 1`; moving `κ` to `1` inside the family joins every
member to it (`wideFam_component`). At `w = 0` this is the vertical family
`G = κσ(y−z) + σ(z) − κσ(−z)`, `H = −σ(y−z) − κσ(z) + σ(−z) + κσ(y)`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73
  MaxCaterpillar.Fiber.WipPlanar73.R1S73 MaxCaterpillar.Fiber.Padding

/-- The scalar identity behind the wide family. -/
theorem wide_scalar (w κ y z G H : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hκ : 1 ≤ κ)
    (hG : G = κ * relu (y - z) + relu z + κ * (w - 1) * relu (-z))
    (hH : H = -relu (y - z) + κ * (w - 1) * relu z + relu (-z) + κ * relu (y - w * z)) :
    relu G - relu H = max y z := by
  rcases le_total 0 z with hz | hz
  · rw [relu_of_nonneg hz, relu_of_nonpos (by linarith : -z ≤ 0)] at hG hH
    have hwz : 0 ≤ (1 - w) * z := mul_nonneg (by linarith) hz
    rcases le_total z y with hyz | hyz
    · rw [relu_of_nonneg (by linarith : 0 ≤ y - z)] at hG hH
      rw [relu_of_nonneg (by linarith : 0 ≤ y - w * z)] at hH
      have hG' : G = κ * (y - z) + z := by rw [hG]; ring
      have hH' : H = (κ - 1) * (y - z) := by rw [hH]; ring
      have h1 : 0 ≤ κ * (y - z) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (κ - 1) * (y - z) := mul_nonneg (by linarith) (by linarith)
      rw [relu_of_nonneg (show 0 ≤ G by rw [hG']; linarith),
        relu_of_nonneg (show 0 ≤ H by rw [hH']; exact h2), hG', hH', max_eq_left hyz]
      ring
    · rw [relu_of_nonpos (by linarith : y - z ≤ 0)] at hG hH
      have hb : relu (y - w * z) ≤ (1 - w) * z := by
        rcases le_total 0 (y - w * z) with h | h
        · rw [relu_of_nonneg h]
          linarith
        · rw [relu_of_nonpos h]
          exact hwz
      have hκb : κ * relu (y - w * z) ≤ κ * ((1 - w) * z) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      have hH0 : H ≤ 0 := by
        rw [hH]
        linarith
      rw [relu_of_nonpos hH0, relu_of_nonneg (show 0 ≤ G by rw [hG]; linarith), hG,
        max_eq_right hyz]
      ring
  · rw [relu_of_nonpos hz, relu_of_nonneg (by linarith : 0 ≤ -z)] at hG hH
    rcases le_total z y with hyz | hyz
    · rw [relu_of_nonneg (by linarith : 0 ≤ y - z)] at hG hH
      have hG' : G = κ * (y - w * z) := by rw [hG]; ring
      rcases le_total 0 (y - w * z) with hl | hl
      · rw [relu_of_nonneg hl] at hH
        have hH' : H = κ * (y - w * z) - y := by rw [hH]; ring
        have h1 : 0 ≤ (κ - 1) * (y - w * z) := mul_nonneg (by linarith) hl
        have h2 : w * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0 hz
        have hG0 : 0 ≤ G := by rw [hG']; exact mul_nonneg (by linarith) hl
        have hH0 : 0 ≤ H := by rw [hH']; linarith
        rw [relu_of_nonneg hG0, relu_of_nonneg hH0, hG', hH', max_eq_left hyz]
        ring
      · rw [relu_of_nonpos hl] at hH
        have hG0 : G ≤ 0 := by rw [hG']; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hl
        have h2 : w * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0 hz
        have hH' : H = -y := by rw [hH]; ring
        rw [relu_of_nonpos hG0, relu_of_nonneg (show 0 ≤ H by rw [hH']; linarith), hH',
          max_eq_left hyz]
        ring
    · rw [relu_of_nonpos (by linarith : y - z ≤ 0)] at hG hH
      have hl : y - w * z ≤ 0 := by
        have : 0 ≤ (1 - w) * (-z) := mul_nonneg (by linarith) (by linarith)
        linarith
      rw [relu_of_nonpos hl] at hH
      have hG0 : G ≤ 0 := by
        rw [hG]
        have : 0 ≤ κ * (1 - w) * (-z) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      rw [relu_of_nonpos hG0, relu_of_nonneg (show 0 ≤ H by rw [hH]; linarith), hH,
        max_eq_right hyz]
      ring

/-- Positive base row of the wide family: `(0, κ, 0, 0, 1, κ(w-1))`. -/
noncomputable def gW (w κ : ℝ) : Fin 6 → ℝ :=
  fun j => (![0, 0, 0, 0, 1, 0] : Fin 6 → ℝ) j + κ * (![0, 1, 0, 0, 0, w - 1] : Fin 6 → ℝ) j

/-- Negative base row of the wide family: `(0, -1, 0, 0, κ(w-1), 1)`. -/
noncomputable def hW (w κ : ℝ) : Fin 6 → ℝ :=
  fun j => (![0, -1, 0, 0, 0, 1] : Fin 6 → ℝ) j + κ * (![0, 0, 0, 0, w - 1, 0] : Fin 6 → ℝ) j

lemma gW_lit (w κ : ℝ) : gW w κ = ![0, κ, 0, 0, 1, κ * (w - 1)] := by
  funext j
  fin_cases j <;> simp [gW]

lemma hW_lit (w κ : ℝ) : hW w κ = ![0, -1, 0, 0, κ * (w - 1), 1] := by
  funext j
  fin_cases j <;> simp [hW]

lemma continuous_gW (w : ℝ) : Continuous (gW w) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

lemma continuous_hW (w : ℝ) : Continuous (hW w) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

/-- **The wide family is exact.** -/
theorem baseExact_wide (w κ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hκ : 1 ≤ κ) :
    BaseExact ![0, 0, 1, -w] (gW w κ) (hW w κ) 0 κ := by
  intro x
  rw [gW_lit, hW_lit, sum6_lit, sum6_lit, lin_lit,
    show (0 : ℝ) * x 0 + 0 * x 1 + 1 * x 2 + -w * x 3 = x 2 - w * x 3 by ring]
  exact wide_scalar w κ (x 2) (x 3) _ _ hw0 hw1 hκ (by ring) (by ring)

/-- **Moving `κ` down to `1` inside the wide family.** -/
theorem joined_wide (w κ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hκ : 1 ≤ κ) :
    Joined (paired7Fiber ![0, 0, 1, -w] (gW w κ) (hW w κ) 0 κ (baseExact_wide w κ hw0 hw1 hκ))
      (paired7Fiber ![0, 0, 1, -w] (gW w 1) (hW w 1) 0 1 (baseExact_wide w 1 hw0 hw1 le_rfl)) := by
  have hk : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 ≤ (1 - t) * κ + t * 1 := by
    intro t ht0 ht1
    nlinarith
  have hc : Continuous fun t : ℝ => (1 - t) * κ + t * 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hJ := joined_paired7 (fun _ => ![0, 0, 1, -w]) (fun t => gW w ((1 - t) * κ + t * 1))
    (fun t => hW w ((1 - t) * κ + t * 1)) (fun _ => 0) (fun t => (1 - t) * κ + t * 1)
    continuous_const ((continuous_gW w).comp hc) ((continuous_hW w).comp hc) continuous_const hc
    (fun t ht0 ht1 => baseExact_wide w _ hw0 hw1 (hk t ht0 ht1))
  have e0 : (1 - 0) * κ + 0 * 1 = κ := by ring
  have e1 : (1 - 1) * κ + 1 * 1 = (1 : ℝ) := by ring
  have E0 := C73.paired7Fiber_congr (r := ![0, 0, 1, -w]) (r' := ![0, 0, 1, -w])
    (g := gW w ((1 - 0) * κ + 0 * 1)) (g' := gW w κ)
    (h := hW w ((1 - 0) * κ + 0 * 1)) (h' := hW w κ) (a := 0) (a' := 0)
    (b := (1 - 0) * κ + 0 * 1) (b' := κ) rfl (by rw [e0]) (by rw [e0]) rfl e0
    (baseExact_wide w _ hw0 hw1 (hk 0 le_rfl zero_le_one)) (baseExact_wide w κ hw0 hw1 hκ)
  have E1 := C73.paired7Fiber_congr (r := ![0, 0, 1, -w]) (r' := ![0, 0, 1, -w])
    (g := gW w ((1 - 1) * κ + 1 * 1)) (g' := gW w 1)
    (h := hW w ((1 - 1) * κ + 1 * 1)) (h' := hW w 1) (a := 0) (a' := 0)
    (b := (1 - 1) * κ + 1 * 1) (b' := 1) rfl (by rw [e1]) (by rw [e1]) rfl e1
    (baseExact_wide w _ hw0 hw1 (hk 1 zero_le_one le_rfl)) (baseExact_wide w 1 hw0 hw1 le_rfl)
  rw [E0, E1] at hJ
  exact hJ

/-- **The wide family lies in the component of the padded `maxFourNet`.** -/
theorem wideFam_component (w κ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hκ : 1 ≤ κ) :
    (ConnectedComponents.mk (quotientMk (paired7Fiber ![0, 0, 1, -w] (gW w κ) (hW w κ) 0 κ
        (baseExact_wide w κ hw0 hw1 hκ))) : ConnectedComponents (SymmetryQuotient 4 7 3)) =
      ConnectedComponents.mk (quotientMk (padFiber 1 sgn63)) := by
  rw [quotient_component_eq_of_joined (joined_wide w κ hw0 hw1 hκ)]
  have e := C73.paired7Fiber_congr (r := ![0, 0, 1, -w]) (r' := ![0, 0, 1, -w])
    (g := gW w 1) (g' := ![0, 1, 0, 0, 1, w - 1]) (h := hW w 1) (h' := hBr (w - 1))
    (a := 0) (a' := 0) (b := 1) (b' := 1) rfl (by rw [gW_lit, one_mul])
    (by rw [hW_lit, hBr_lit, one_mul]) rfl rfl
    (baseExact_wide w 1 hw0 hw1 le_rfl) (baseExact_bridgeFam w (w - 1) hw0 hw1 le_rfl)
  rw [e]
  exact bridgeFam_component w (w - 1) hw0 hw1 le_rfl

end MaxCaterpillar.Fiber.WipPlanar73
