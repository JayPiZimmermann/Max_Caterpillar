import research.sN.wip_counts.planar73.Seg

/-! # Classification of the planar base identity

Planar data: `G = g₁σ(y-z) + g₄σ(z) + g₅σ(-z) + aσ(l)`, `H = h₁σ(y-z) + h₄σ(z) + h₅σ(-z) + bσ(l)`
with `σ(G) - σ(H) = max(y,z)` (`PlanarId`). After positive rescaling of the seventh neuron the
seventh form is `l = y - w z` (`ε = +1`) or `l = -y + w z` (`ε = -1`).

Each theorem evaluates the interval lemma (`planar_seg_pos`, `planar_seg_neg`) on the cones
between consecutive kink rays and solves the resulting linear system:

* `classify_wneg` (`ε = +1`, `w < 0`): split-type or signed-type parameters.
* `classify_w0` (`w = 0`): split-type, signed-type, or the wide (vertical) family.
* `classify_wmid` (`0 < w < 1`): split-type, signed-type, bridge family, or wide family.
* `classify_wbig` (`w > 1`): split-type (linear form), signed-type, or mirror family.
* `classify_eps_neg` (`ε = -1`, all `w`): both seventh coefficients vanish, or split-type.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipPlanar73

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.WipPlanar73.C73
  MaxCaterpillar.Fiber.WipPlanar73.R1S73

/-! ## Ray values, `ε = +1` (seventh form `1 * y + -w * z`) -/

lemma vA2 (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) (-1) (-1) = c5 + c7 * relu (w - 1) := by
  rw [pG_eval (relu_of_nonpos (by norm_num : ((-1 : ℝ) - -1) ≤ 0))
    (relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0))
    (relu_eq_of (by norm_num : -(-1 : ℝ) = 1) (by norm_num))
    (show relu (1 * -1 + -w * -1) = relu (w - 1) by congr 1; ring)]
  ring

lemma vA3 (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) 0 (-1) = c1 + c5 + c7 * relu w := by
  rw [pG_eval (relu_eq_of (by norm_num : (0 : ℝ) - -1 = 1) (by norm_num))
    (relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0))
    (relu_eq_of (by norm_num : -(-1 : ℝ) = 1) (by norm_num))
    (show relu (1 * 0 + -w * -1) = relu w by congr 1; ring)]
  ring

lemma vA4 (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) 1 0 = c1 + c7 := by
  rw [pG_eval (relu_eq_of (by norm_num : (1 : ℝ) - 0 = 1) (by norm_num))
    (relu_zero' : relu (0 : ℝ) = 0)
    (relu_of_nonpos (by norm_num : -(0 : ℝ) ≤ 0))
    (relu_eq_of (by ring : (1 : ℝ) * 1 + -w * 0 = 1) (by norm_num))]
  ring

lemma vA6 (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) 1 1 = c4 + c7 * relu (1 - w) := by
  rw [pG_eval (relu_of_nonpos (by norm_num : (1 : ℝ) - 1 ≤ 0))
    (relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    (relu_of_nonpos (by norm_num : -(1 : ℝ) ≤ 0))
    (show relu (1 * 1 + -w * 1) = relu (1 - w) by congr 1; ring)]
  ring

lemma vL (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) (-w) (-1) = c1 * relu (1 - w) + c5 := by
  rw [pG_eval (show relu (-w - -1) = relu (1 - w) by congr 1; ring)
    (relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0))
    (relu_eq_of (by norm_num : -(-1 : ℝ) = 1) (by norm_num))
    (relu_of_nonpos (le_of_eq (by ring) : (1 : ℝ) * -w + -w * -1 ≤ 0))]
  ring

lemma vU (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) w 1 = c1 * relu (w - 1) + c4 := by
  rw [pG_eval (rfl : relu (w - 1) = relu (w - 1))
    (relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    (relu_of_nonpos (by norm_num : -(1 : ℝ) ≤ 0))
    (relu_of_nonpos (le_of_eq (by ring) : (1 : ℝ) * w + -w * 1 ≤ 0))]
  ring

lemma vC5 (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 1 (-w) 0 1 = c4 + c7 * relu (-w) := by
  rw [pG_eval (relu_of_nonpos (by norm_num : (0 : ℝ) - 1 ≤ 0))
    (relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    (relu_of_nonpos (by norm_num : -(1 : ℝ) ≤ 0))
    (show relu (1 * 0 + -w * 1) = relu (-w) by congr 1; ring)]
  ring

/-! ## Ray values, `ε = -1` (seventh form `-1 * y + w * z`) -/

lemma vO (c1 c4 c5 c7 w : ℝ) : pG c1 c4 c5 c7 (-1) w (-1) 0 = c7 := by
  rw [pG_eval (relu_of_nonpos (by norm_num : (-1 : ℝ) - 0 ≤ 0))
    (relu_zero' : relu (0 : ℝ) = 0)
    (relu_of_nonpos (by norm_num : -(0 : ℝ) ≤ 0))
    (relu_eq_of (by ring : (-1 : ℝ) * -1 + w * 0 = 1) (by norm_num))]
  ring

lemma vUm (c1 c4 c5 c7 w m : ℝ) (hm : 1 ≤ m) (hmw : 0 ≤ m + w) :
    pG c1 c4 c5 c7 (-1) w (-m) 1 = c4 + c7 * (m + w) := by
  rw [pG_eval (relu_of_nonpos (by linarith : -m - 1 ≤ 0))
    (relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    (relu_of_nonpos (by norm_num : -(1 : ℝ) ≤ 0))
    (relu_eq_of (by ring : (-1 : ℝ) * -m + w * 1 = m + w) hmw)]
  ring

lemma vLm (c1 c4 c5 c7 w m : ℝ) (hm : 1 ≤ m) (hmw : 0 ≤ m - w) :
    pG c1 c4 c5 c7 (-1) w (-m) (-1) = c5 + c7 * (m - w) := by
  rw [pG_eval (relu_of_nonpos (by linarith : -m - -1 ≤ 0))
    (relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0))
    (relu_eq_of (by norm_num : -(-1 : ℝ) = 1) (by norm_num))
    (relu_eq_of (by ring : (-1 : ℝ) * -m + w * -1 = m - w) hmw)]
  ring

lemma vP1 (c1 c4 c5 c7 w : ℝ) :
    pG c1 c4 c5 c7 (-1) w 1 (-1) = 2 * c1 + c5 + c7 * relu (-1 - w) := by
  rw [pG_eval (relu_eq_of (by norm_num : (1 : ℝ) - -1 = 2) (by norm_num))
    (relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0))
    (relu_eq_of (by norm_num : -(-1 : ℝ) = 1) (by norm_num))
    (show relu (-1 * 1 + w * -1) = relu (-1 - w) by congr 1; ring)]
  ring

lemma vP2 (c1 c4 c5 c7 w : ℝ) :
    pG c1 c4 c5 c7 (-1) w (-1 / 2) (-1) = c1 / 2 + c5 + c7 * relu (1 / 2 - w) := by
  rw [pG_eval (relu_eq_of (by norm_num : (-1 / 2 : ℝ) - -1 = 1 / 2) (by norm_num))
    (relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0))
    (relu_eq_of (by norm_num : -(-1 : ℝ) = 1) (by norm_num))
    (show relu (-1 * (-1 / 2) + w * -1) = relu (1 / 2 - w) by congr 1; ring)]
  ring

/-! ## `ε = +1`, `w > 1` -/

theorem classify_wbig {g1 g4 g5 a h1 h4 h5 b w : ℝ} (hw : 1 < w)
    (P : PlanarId g1 g4 g5 a h1 h4 h5 b 1 (-w)) :
    ((g1 - h1) + (a - b) = 1 ∧ (g5 - h5) + (a - b) * (w - 1) = -1) ∨
    ((g1 = 1 ∧ g4 = 1 ∧ g5 = -1 ∧ a = 0 ∧ h1 = -1 ∧ h5 = 1) ∧ b = 0) ∨
    (g1 = 0 ∧ g4 = w ∧ g5 = -w ∧ a = 1 ∧ h1 = -1 ∧ h4 = w - 1 ∧ h5 = 1 ∧ b = 0) := by
  have r1 : relu (w - 1) = w - 1 := relu_of_nonneg (by linarith)
  have r2 : relu w = w := relu_of_nonneg (by linarith)
  have r3 : relu (1 - w) = 0 := relu_of_nonpos (by linarith)
  have gL : pG g1 g4 g5 a 1 (-w) (-w) (-1) = g5 := by rw [vL, r3]; ring
  have hL : pG h1 h4 h5 b 1 (-w) (-w) (-1) = h5 := by rw [vL, r3]; ring
  have g2 : pG g1 g4 g5 a 1 (-w) (-1) (-1) = g5 + a * (w - 1) := by rw [vA2, r1]
  have h2 : pG h1 h4 h5 b 1 (-w) (-1) (-1) = h5 + b * (w - 1) := by rw [vA2, r1]
  have g3 : pG g1 g4 g5 a 1 (-w) 0 (-1) = g1 + g5 + a * w := by rw [vA3, r2]
  have h3 : pG h1 h4 h5 b 1 (-w) 0 (-1) = h1 + h5 + b * w := by rw [vA3, r2]
  have g4' : pG g1 g4 g5 a 1 (-w) 1 0 = g1 + a := vA4 _ _ _ _ _
  have h4' : pG h1 h4 h5 b 1 (-w) 1 0 = h1 + b := vA4 _ _ _ _ _
  have g5' : pG g1 g4 g5 a 1 (-w) w 1 = g1 * (w - 1) + g4 := by rw [vU, r1]
  have h5' : pG h1 h4 h5 b 1 (-w) w 1 = h1 * (w - 1) + h4 := by rw [vU, r1]
  have g6 : pG g1 g4 g5 a 1 (-w) 1 1 = g4 := by rw [vA6, r3]; ring
  have h6 : pG h1 h4 h5 b 1 (-w) 1 1 = h4 := by rw [vA6, r3]; ring
  have S12 := planar_seg_neg P (-w) (-1) (-1) (-1) (le_of_eq (by ring)) (by norm_num)
    (le_of_eq (by ring)) gL g2 hL h2 (max_eq_right (by linarith)) (max_self _)
    (by norm_num) (by norm_num) (by norm_num)
  have S23 := planar_seg_neg P (-1) (-1) 0 (-1) (le_of_eq (by ring)) (by norm_num)
    (mul_nonneg (by linarith) (by linarith)) g2 g3 h2 h3 (max_self _)
    (max_eq_left (by norm_num)) (by norm_num) le_rfl (by norm_num)
  have S34 := planar_seg_pos P 0 (-1) 1 0 (by norm_num) (by norm_num)
    (mul_nonneg (by linarith) (by linarith)) g3 g4' h3 h4' (max_eq_left (by norm_num))
    (max_eq_left (by norm_num)) le_rfl (by norm_num) (by norm_num)
  have S45 := planar_seg_pos P 1 0 w 1 (mul_nonneg (by norm_num) (by linarith)) (by norm_num)
    (le_of_eq (by ring)) g4' g5' h4' h5' (max_eq_left (by norm_num)) (max_eq_left hw.le)
    (by norm_num) (by linarith) (by linarith)
  have S56 := planar_seg_pos P w 1 1 1 (le_of_eq (by ring)) (by norm_num) (le_of_eq (by ring))
    g5' g6 h5' h6 (max_eq_left hw.le) (max_self _) (by linarith) (by norm_num) (by linarith)
  rcases S23 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases S34 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · have hG2 : g5 + a * (w - 1) = -1 := by linarith
    have hH4 : h1 + b = -1 := by linarith
    rcases S12 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have hb0 : b = 0 := by
        have hm : b * (w - 1) = 0 := by linarith
        rcases mul_eq_zero.1 hm with h | h
        · exact h
        · linarith
      subst hb0
      have hh1 : h1 = -1 := by linarith
      subst hh1
      rcases S45 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
      · rcases S56 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · have hg1 : g1 = 1 := by
            have hm : (g1 - 1) * (w - 1) = 0 := by linarith
            rcases mul_eq_zero.1 hm with h | h
            · linarith
            · linarith
          have ha : a = 0 := by linarith
          subst ha
          right; left
          exact ⟨⟨hg1, e4, by linarith, rfl, rfl, by linarith⟩, rfl⟩
        · have hh4 : h4 = w - 1 := by linarith
          have hg4 : g4 = w := by linarith
          have hg1 : g1 = 0 := by
            have hm : g1 * (w - 1) = 0 := by linarith
            rcases mul_eq_zero.1 hm with h | h
            · exact h
            · linarith
          have ha : a = 1 := by linarith
          subst ha
          right; right
          exact ⟨hg1, hg4, by linarith, rfl, rfl, hh4, by linarith, rfl⟩
      · linarith
    · linarith
  · linarith
  · linarith
  · left
    exact ⟨by linarith, by linarith⟩

/-! ## `ε = +1`, `0 < w < 1` -/

theorem classify_wmid {g1 g4 g5 a h1 h4 h5 b w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (P : PlanarId g1 g4 g5 a h1 h4 h5 b 1 (-w)) :
    (g1 - h1 = 1 ∧ g5 - h5 = -1 ∧ a = b) ∨
    ((g1 = 1 ∧ g4 = 1 ∧ g5 = -1 ∧ a = 0 ∧ h1 = -1 ∧ h5 = 1) ∧ b = 0) ∨
    (g1 = 1 ∧ g4 = 1 ∧ g5 = w - 1 ∧ a = 0 ∧ h1 = -1 ∧ h4 ≤ w - 1 ∧ h5 = 1 ∧ b = 1) ∨
    (1 ≤ b ∧ g1 = b ∧ g4 = 1 ∧ g5 = b * (w - 1) ∧ a = 0 ∧ h1 = -1 ∧ h4 = b * (w - 1) ∧
      h5 = 1) := by
  have r1 : relu (w - 1) = 0 := relu_of_nonpos (by linarith)
  have r2 : relu w = w := relu_of_nonneg hw0.le
  have r3 : relu (1 - w) = 1 - w := relu_of_nonneg (by linarith)
  have g2 : pG g1 g4 g5 a 1 (-w) (-1) (-1) = g5 := by rw [vA2, r1]; ring
  have h2 : pG h1 h4 h5 b 1 (-w) (-1) (-1) = h5 := by rw [vA2, r1]; ring
  have gB : pG g1 g4 g5 a 1 (-w) (-w) (-1) = g1 * (1 - w) + g5 := by rw [vL, r3]
  have hB : pG h1 h4 h5 b 1 (-w) (-w) (-1) = h1 * (1 - w) + h5 := by rw [vL, r3]
  have g3 : pG g1 g4 g5 a 1 (-w) 0 (-1) = g1 + g5 + a * w := by rw [vA3, r2]
  have h3 : pG h1 h4 h5 b 1 (-w) 0 (-1) = h1 + h5 + b * w := by rw [vA3, r2]
  have g4' : pG g1 g4 g5 a 1 (-w) 1 0 = g1 + a := vA4 _ _ _ _ _
  have h4' : pG h1 h4 h5 b 1 (-w) 1 0 = h1 + b := vA4 _ _ _ _ _
  have g6 : pG g1 g4 g5 a 1 (-w) 1 1 = g4 + a * (1 - w) := by rw [vA6, r3]
  have h6 : pG h1 h4 h5 b 1 (-w) 1 1 = h4 + b * (1 - w) := by rw [vA6, r3]
  have g5' : pG g1 g4 g5 a 1 (-w) w 1 = g4 := by rw [vU, r1]; ring
  have h5' : pG h1 h4 h5 b 1 (-w) w 1 = h4 := by rw [vU, r1]; ring
  have S2B := planar_seg_neg P (-1) (-1) (-w) (-1) (le_of_eq (by ring)) (by norm_num)
    (le_of_eq (by ring)) g2 gB h2 hB (max_self _) (max_eq_left (by linarith))
    (by norm_num) (by linarith) (by linarith)
  have SB3 := planar_seg_neg P (-w) (-1) 0 (-1) (mul_nonneg (by linarith) (by norm_num))
    (by norm_num) (le_of_eq (by ring)) gB g3 hB h3 (max_eq_left (by linarith))
    (max_eq_left (by norm_num)) (by linarith) le_rfl (by linarith)
  have S34 := planar_seg_pos P 0 (-1) 1 0 (by norm_num) (by norm_num)
    (mul_nonneg (by linarith) (by linarith)) g3 g4' h3 h4' (max_eq_left (by norm_num))
    (max_eq_left (by norm_num)) le_rfl (by norm_num) (by norm_num)
  have S46 := planar_seg_pos P 1 0 1 1 (le_of_eq (by ring)) (by norm_num)
    (mul_nonneg (by linarith) (by linarith)) g4' g6 h4' h6 (max_eq_left (by norm_num))
    (max_self _) (by norm_num) (by norm_num) (by norm_num)
  have S65 := planar_seg_pos P 1 1 w 1 (le_of_eq (by ring)) (by norm_num) (le_of_eq (by ring))
    g6 g5' h6 h5' (max_self _) (max_eq_right hw1.le) (by norm_num) (by norm_num) (by norm_num)
  rcases SB3 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases S34 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · -- the signed side
    have e4 : w * (g1 + a) = w := by rw [b4, mul_one]
    have hGB : g1 * (1 - w) + g5 = -w := by linarith
    have hH4 : h1 + b = -1 := by
      have hm : w * (h1 + b + 1) = 0 := by linarith
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · linarith
    rcases S2B with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have hh1 : h1 = -1 := by
        have hm : (h1 + 1) * (1 - w) = 0 := by linarith
        rcases mul_eq_zero.1 hm with h | h
        · linarith
        · linarith
      have hb0 : b = 0 := by linarith
      subst hh1
      subst hb0
      rcases S46 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
      · have ha : a = 0 := by
          rcases S65 with ⟨e1, e2, e3, e4'⟩ | ⟨e1, e2, e3, e4'⟩
          · have hm : a * (1 - w) = 0 := by linarith
            rcases mul_eq_zero.1 hm with h | h
            · exact h
            · linarith
          · have hm : a * (1 - w) = 0 := by linarith
            rcases mul_eq_zero.1 hm with h | h
            · exact h
            · linarith
        subst ha
        have hg1 : g1 = 1 := by linarith
        subst hg1
        right; left
        exact ⟨⟨rfl, by linarith, by linarith, rfl, rfl, by linarith⟩, rfl⟩
      · linarith
    · linarith
  · -- impossible: `H` would change sign inside the cone `(B1, A4)`
    have := mul_nonneg hw0.le b2
    linarith
  · -- impossible: `G` would change sign inside the cone `(B1, A4)`
    have e4 : w * (g1 + a) = w := by rw [b4, mul_one]
    linarith
  · -- the split side
    rcases S2B with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have hGB : g1 * (1 - w) + g5 = 0 := by linarith
      have hh1 : h1 = -1 := by
        have hm : (h1 + 1) * (1 - w) = 0 := by linarith
        rcases mul_eq_zero.1 hm with h | h
        · linarith
        · linarith
      subst hh1
      have hsum : g1 + a = b := by linarith
      have hb1 : 1 ≤ b := by linarith
      rcases S65 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · have ha : a = 0 := by
          have hm : a * (1 - w) = 0 := by linarith
          rcases mul_eq_zero.1 hm with h | h
          · exact h
          · linarith
        subst ha
        have hg1 : g1 = b := by linarith
        rcases S46 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
        · have hb' : b = 1 := by linarith
          subst hb'
          subst hg1
          right; right; left
          exact ⟨rfl, e4, by linarith, rfl, rfl, by linarith, by linarith, rfl⟩
        · have hm : g1 * (1 - w) = b * (1 - w) := by rw [hg1]
          right; right; right
          exact ⟨hb1, hg1, e4, by linarith, rfl, rfl, by linarith, by linarith⟩
      · have hab : a = b := by
          have hm : (a - b) * (1 - w) = 0 := by linarith
          rcases mul_eq_zero.1 hm with h | h
          · linarith
          · linarith
        have hg1 : g1 = 0 := by linarith
        subst hg1
        left
        exact ⟨by linarith, by linarith, hab⟩
    · have hd : g1 - h1 = 1 := by
        have hm : (g1 - h1 - 1) * (1 - w) = 0 := by linarith
        rcases mul_eq_zero.1 hm with h | h
        · linarith
        · linarith
      left
      exact ⟨hd, by linarith, by linarith⟩

/-! ## `ε = +1`, `w = 0` -/

theorem classify_w0 {g1 g4 g5 a h1 h4 h5 b : ℝ} (P : PlanarId g1 g4 g5 a h1 h4 h5 b 1 (-0)) :
    (g1 - h1 = 1 ∧ g5 - h5 = -1 ∧ a = b) ∨
    (g1 = g4 ∧ g1 + a = 1 ∧ g1 + g5 = 0 ∧ h1 = -1 ∧ h5 = 1) ∨
    (1 ≤ b ∧ g1 = b ∧ g4 = 1 ∧ g5 = b * (0 - 1) ∧ a = 0 ∧ h1 = -1 ∧ h4 = b * (0 - 1) ∧
      h5 = 1) := by
  have r1 : relu ((0 : ℝ) - 1) = 0 := relu_of_nonpos (by norm_num)
  have r2 : relu (0 : ℝ) = 0 := relu_zero'
  have r3 : relu ((1 : ℝ) - 0) = 1 := relu_eq_of (by norm_num) (by norm_num)
  have r4 : relu (-(0 : ℝ)) = 0 := relu_of_nonpos (by norm_num)
  have g2 : pG g1 g4 g5 a 1 (-0) (-1) (-1) = g5 := by rw [vA2, r1]; ring
  have h2 : pG h1 h4 h5 b 1 (-0) (-1) (-1) = h5 := by rw [vA2, r1]; ring
  have g3 : pG g1 g4 g5 a 1 (-0) 0 (-1) = g1 + g5 := by rw [vA3, r2]; ring
  have h3 : pG h1 h4 h5 b 1 (-0) 0 (-1) = h1 + h5 := by rw [vA3, r2]; ring
  have g4' : pG g1 g4 g5 a 1 (-0) 1 0 = g1 + a := vA4 _ _ _ _ _
  have h4' : pG h1 h4 h5 b 1 (-0) 1 0 = h1 + b := vA4 _ _ _ _ _
  have g6 : pG g1 g4 g5 a 1 (-0) 1 1 = g4 + a := by rw [vA6, r3]; ring
  have h6 : pG h1 h4 h5 b 1 (-0) 1 1 = h4 + b := by rw [vA6, r3]; ring
  have gC : pG g1 g4 g5 a 1 (-0) 0 1 = g4 := by rw [vC5, r4]; ring
  have hC : pG h1 h4 h5 b 1 (-0) 0 1 = h4 := by rw [vC5, r4]; ring
  have S23 := planar_seg_neg P (-1) (-1) 0 (-1) (le_of_eq (by ring)) (by norm_num)
    (le_of_eq (by ring)) g2 g3 h2 h3 (max_self _) (max_eq_left (by norm_num)) (by norm_num)
    le_rfl (by norm_num)
  have S34 := planar_seg_pos P 0 (-1) 1 0 (by norm_num) (by norm_num) (le_of_eq (by ring))
    g3 g4' h3 h4' (max_eq_left (by norm_num)) (max_eq_left (by norm_num)) le_rfl (by norm_num)
    (by norm_num)
  have S46 := planar_seg_pos P 1 0 1 1 (le_of_eq (by ring)) (by norm_num) (by norm_num)
    g4' g6 h4' h6 (max_eq_left (by norm_num)) (max_self _) (by norm_num) (by norm_num)
    (by norm_num)
  have S6C := planar_seg_pos P 1 1 0 1 (le_of_eq (by ring)) (by norm_num) (le_of_eq (by ring))
    g6 gC h6 hC (max_self _) (max_eq_right (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num)
  rcases S23 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases S34 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · rcases S6C with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · right; left
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rcases S46 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
      · right; left
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · left
        exact ⟨by linarith, by linarith, by linarith⟩
  · rcases S6C with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · rcases S46 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
      · right; left
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · right; right
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith⟩
    · left
      exact ⟨by linarith, by linarith, by linarith⟩
  · rcases S6C with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · exfalso
      linarith
    · left
      exact ⟨by linarith, by linarith, by linarith⟩
  · left
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ## `ε = +1`, `w < 0` -/

theorem classify_wneg {g1 g4 g5 a h1 h4 h5 b w : ℝ} (hw : w < 0)
    (P : PlanarId g1 g4 g5 a h1 h4 h5 b 1 (-w)) :
    (g1 - h1 = 1 ∧ g5 - h5 = -1 ∧ a = b) ∨
    (g1 = 1 ∧ g4 = 1 ∧ g5 = -1 ∧ a = 0 ∧ h1 = -1 ∧ h5 = 1) := by
  have r1 : relu (w - 1) = 0 := relu_of_nonpos (by linarith)
  have r2 : relu w = 0 := relu_of_nonpos hw.le
  have r3 : relu (1 - w) = 1 - w := relu_of_nonneg (by linarith)
  have g2 : pG g1 g4 g5 a 1 (-w) (-1) (-1) = g5 := by rw [vA2, r1]; ring
  have h2 : pG h1 h4 h5 b 1 (-w) (-1) (-1) = h5 := by rw [vA2, r1]; ring
  have g3 : pG g1 g4 g5 a 1 (-w) 0 (-1) = g1 + g5 := by rw [vA3, r2]; ring
  have h3 : pG h1 h4 h5 b 1 (-w) 0 (-1) = h1 + h5 := by rw [vA3, r2]; ring
  have gD : pG g1 g4 g5 a 1 (-w) (-w) (-1) = g1 * (1 - w) + g5 := by rw [vL, r3]
  have hD : pG h1 h4 h5 b 1 (-w) (-w) (-1) = h1 * (1 - w) + h5 := by rw [vL, r3]
  have g4' : pG g1 g4 g5 a 1 (-w) 1 0 = g1 + a := vA4 _ _ _ _ _
  have h4' : pG h1 h4 h5 b 1 (-w) 1 0 = h1 + b := vA4 _ _ _ _ _
  have g6 : pG g1 g4 g5 a 1 (-w) 1 1 = g4 + a * (1 - w) := by rw [vA6, r3]
  have h6 : pG h1 h4 h5 b 1 (-w) 1 1 = h4 + b * (1 - w) := by rw [vA6, r3]
  have gU : pG g1 g4 g5 a 1 (-w) w 1 = g4 := by rw [vU, r1]; ring
  have hU : pG h1 h4 h5 b 1 (-w) w 1 = h4 := by rw [vU, r1]; ring
  have S23 := planar_seg_neg P (-1) (-1) 0 (-1) (le_of_eq (by ring)) (by norm_num)
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) g2 g3 h2 h3 (max_self _)
    (max_eq_left (by norm_num)) (by norm_num) le_rfl (by norm_num)
  have S3D := planar_seg_pos P 0 (-1) (-w) (-1) (mul_nonneg (by norm_num) (by linarith))
    (by norm_num) (le_of_eq (by ring)) g3 gD h3 hD (max_eq_left (by norm_num))
    (max_eq_left (by linarith)) le_rfl (by linarith) (by linarith)
  have SD4 := planar_seg_pos P (-w) (-1) 1 0 (mul_nonneg (by linarith) (by norm_num))
    (by norm_num) (le_of_eq (by ring)) gD g4' hD h4' (max_eq_left (by linarith))
    (max_eq_left (by norm_num)) (by linarith) (by norm_num) (by linarith)
  have S46 := planar_seg_pos P 1 0 1 1 (le_of_eq (by ring)) (by norm_num)
    (mul_nonneg (by linarith) (by linarith)) g4' g6 h4' h6 (max_eq_left (by norm_num))
    (max_self _) (by norm_num) (by norm_num) (by norm_num)
  have S6U := planar_seg_pos P 1 1 w 1 (le_of_eq (by ring)) (by norm_num) (le_of_eq (by ring))
    g6 gU h6 hU (max_self _) (max_eq_right (by linarith)) (by norm_num) (by norm_num)
    (by norm_num)
  rcases S23 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases S3D with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · have hh1 : h1 = -1 := by linarith
    have hg1 : g1 = 1 := by
      have hm : (g1 - 1) * w = 0 := by linarith
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · linarith
    subst hh1
    subst hg1
    rcases SD4 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · have ha : a = 0 := by linarith
      subst ha
      have hg4 : g4 = 1 := by
        rcases S6U with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · exact e4
        · have hb0 : b = 0 := by
            have hm : b * (1 - w) = 0 := by linarith
            rcases mul_eq_zero.1 hm with h | h
            · exact h
            · linarith
          subst hb0
          rcases S46 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3, d4⟩
          · linarith
          · linarith
      right
      exact ⟨rfl, hg4, by linarith, rfl, rfl, by linarith⟩
    · linarith
  · have hh1 : h1 = -1 := by linarith
    subst hh1
    linarith
  · have hg1 : g1 = 1 := by
      have hm : (g1 - 1) * w = 0 := by linarith
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · linarith
    linarith
  · rcases SD4 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · rcases S6U with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · have ha : a = 0 := by
          have hm : a * (1 - w) = 0 := by linarith
          rcases mul_eq_zero.1 hm with h | h
          · exact h
          · linarith
        subst ha
        have hh1 : h1 = 0 := by linarith
        subst hh1
        linarith
      · have hab : a = b := by
          have hm : (a - b) * (1 - w) = 0 := by linarith
          rcases mul_eq_zero.1 hm with h | h
          · linarith
          · linarith
        left
        exact ⟨by linarith, by linarith, hab⟩
    · left
      exact ⟨by linarith, by linarith, by linarith⟩

/-! ## `ε = -1` -/

theorem classify_eps_neg {g1 g4 g5 a h1 h4 h5 b w : ℝ}
    (P : PlanarId g1 g4 g5 a h1 h4 h5 b (-1) w) :
    (a = 0 ∧ b = 0) ∨ (g1 - h1 = 1 ∧ g5 - h5 = -1 ∧ a = b) := by
  obtain ⟨m, hm1, hmw, hmw'⟩ : ∃ m : ℝ, 1 ≤ m ∧ 0 ≤ m + w ∧ 0 ≤ m - w :=
    ⟨1 + |w|, by linarith [abs_nonneg w], by linarith [neg_abs_le_self w],
      by linarith [le_abs_self w]⟩
  have gO : pG g1 g4 g5 a (-1) w (-1) 0 = a := vO _ _ _ _ _
  have hO : pG h1 h4 h5 b (-1) w (-1) 0 = b := vO _ _ _ _ _
  have gU : pG g1 g4 g5 a (-1) w (-m) 1 = g4 + a * (m + w) := vUm _ _ _ _ _ _ hm1 hmw
  have hU : pG h1 h4 h5 b (-1) w (-m) 1 = h4 + b * (m + w) := vUm _ _ _ _ _ _ hm1 hmw
  have gL : pG g1 g4 g5 a (-1) w (-m) (-1) = g5 + a * (m - w) := vLm _ _ _ _ _ _ hm1 hmw'
  have hL : pG h1 h4 h5 b (-1) w (-m) (-1) = h5 + b * (m - w) := vLm _ _ _ _ _ _ hm1 hmw'
  have SOU := planar_seg_pos P (-1) 0 (-m) 1
    (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by linarith)) (le_of_eq (by ring))
    (mul_nonneg (by linarith) (by linarith)) gO gU hO hU (max_eq_right (by norm_num))
    (max_eq_right (by linarith)) le_rfl (by norm_num) (by norm_num)
  have SOL := planar_seg_neg P (-1) 0 (-m) (-1)
    (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by linarith)) (le_of_eq (by ring))
    (mul_nonneg (by linarith) (by linarith)) gO gL hO hL (max_eq_right (by norm_num))
    (max_eq_right (by linarith)) le_rfl (by norm_num) (by norm_num)
  rcases SOU with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases SOL with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · left
    exact ⟨a3, by linarith⟩
  · left
    exact ⟨a3, by linarith⟩
  · left
    exact ⟨by linarith, by linarith⟩
  · have hab : a = b := by linarith
    subst hab
    have h5' : g5 - h5 = -1 := by linarith
    have e1 := P 1 (-1)
    have e2 := P (-1 / 2) (-1)
    rw [vP1, vP1, max_eq_left (by norm_num : (-1 : ℝ) ≤ 1)] at e1
    rw [vP2, vP2, max_eq_left (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at e2
    have d1 := diff_ge e1 (by norm_num)
    have d2 := diff_le e2 (by norm_num)
    right
    exact ⟨by linarith, h5', rfl⟩

end MaxCaterpillar.Fiber.WipPlanar73
