import research.sN.wip_counts.twogate73.TRoles
import research.sN.wip_counts.twogate73.MainB

/-! # twogate73 / MainA: the main case `|κ| = 1` has no star term (`γ = 0`)

Step `b2i_mainA_gamma`. In the main case of `twoGate_classify_full` with `|κ| = 1`,
`d_c Gp_c = Expn κ γ = κ (A - B) + Σ γ_y φ_y` with `γ_y = d_c Gp_c(-e_y)` vanishing at the
vertices of every free cross wall. `mainA_gamma`: all four `γ_y` vanish, so
`d_c Gp_c = κ (max(x_p,x_q) - max(x_r,x_s))`.

Combinatorics (`star_false`). If `γ_p ≠ 0`, the two cross walls with vertex `p`
(`x_q = x_s ≥ x_p, x_r` and `x_q = x_r ≥ x_p, x_s`) are not free, so there are zero-sum
rows `j1 ∝ e_q - e_s` and `j2 ∝ e_q - e_r`. With the frame rows `j0 ∝ e_p - e_q`,
`k0 ∝ e_r - e_s` and `z ≤ 4` these are all zero-sum rows (the star with centre `q`).
The two other cross walls are then free, so `γ_q = γ_r = γ_s = 0` and
`d_c Gp_c = C := κ (A - B) + γ σ(x_q - x_p)`, `γ = γ_p ≠ 0`.
The star gives two facts on every far field `G = Gp_k`:
* `gp_affine_p`: on `{x_p ≤ x_q}` the field is affine along `-e_p` with a global slope
  (only the frame row `j0` involves `x_p`);
* `gp_crease_r`: across `x_r = x_s` (away from `x_q = x_r`) its second difference along `e_r`
  is a global constant (only `k0` vanishes there).

Analysis (`core_star`, abstract). Put `x_q = 0`, `x_p = -a` (`a ≥ 0`), `x_r = w₁`,
`x_s = w₂`. Along such an `a`-line `max` is constant, `G_n`, `G_m` are affine with slopes
`ℓ_n`, `ℓ_m`, and `C = γ a - κ max(w₁,w₂)`. Hence `|d_m| σ(G_m) - σ(C)` is affine in `a`.
1. `ℓ_m ≠ 0`: on the line `w₁ = w₂ = γ/κ` the function `σ(C) = σ(γ (a - 1))` kinks at
   `a = 1`, so `σ(G_m)` cannot be constant.
2. Beyond the kink of `C` the gate `G_m` has the sign of `-ℓ_m`: otherwise `G_m` has a zero
   `a_m > 0` where `C ≠ 0`, and the second difference at `a_m` gives `d_m |ℓ_m| h = 0`.
3. At `a = a₀` large, on the six lines `(w₁,w₂) = (1 ± ½, 1), (1, 1), (-1 ± ½, -1), (-1, -1)`
   both gates are therefore linear with the same activity, and the second differences along
   `e_r` at `(1, 1)` and at `(-1, -1)` agree for `G_n`, `G_m`, `C`, while that of `max` is
   `½` at `(1, 1)` (the tie `x_r = x_s` is on top) and `0` at `(-1, -1)`: `½ = 0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

variable {h₁ : ℕ}

/-! ## Elementary facts -/

lemma lin_two {a y : Point 4} {p q : Fin 4} (hpq : p ≠ q)
    (h : ∀ i, i ≠ p → i ≠ q → a i = 0) : lin a y = a p * y p + a q * y q := by
  unfold lin
  exact Fintype.sum_eq_add p q hpq (fun i hi => by rw [h i hi.1 hi.2, zero_mul])

lemma relu_tau {ℓ g : ℝ} (h : ℓ * g < 0) : relu g = (if ℓ < 0 then (1 : ℝ) else 0) * g := by
  split_ifs with hl
  · have hg : 0 < g := by nlinarith
    rw [relu_of_nonneg hg.le]
    ring
  · push_neg at hl
    have hg : g < 0 := by nlinarith
    rw [relu_of_nonpos hg.le]
    ring

lemma relu_tau' {γ C : ℝ} (h : 0 < γ * C) : relu C = (if 0 < γ then (1 : ℝ) else 0) * C := by
  split_ifs with hg
  · have hC : 0 < C := by nlinarith
    rw [relu_of_nonneg hC.le]
    ring
  · push_neg at hg
    have hC : C < 0 := by nlinarith
    rw [relu_of_nonpos hC.le]
    ring

/-! ## Far fields of the star -/

/-- **Affine along `-e_p`.** If every zero-sum row has `p`-entry `0` or is a multiple of
`e_p - e_q`, then on `{x_p ≤ x_q}` every far field is affine along `-e_p`, with a slope that
does not depend on the point. -/
theorem gp_affine_p (nt : ZNet 4 h₁ 3) (k : Fin 3) {p q : Fin 4} (hpq : p ≠ q)
    (hrow : ∀ j, nt.s j = 0 → nt.A j p = 0 ∨
      (nt.A j q = -nt.A j p ∧ ∀ i, i ≠ p → i ≠ q → nt.A j i = 0)) :
    ∃ ℓ : ℝ, ∀ y : Point 4, y p ≤ y q → ∀ t : ℝ, 0 ≤ t →
      nt.Gp k (y - t • unitVec p) = nt.Gp k y - t * ℓ := by
  classical
  refine ⟨∑ j, nt.W k j * (if 0 < nt.s j then nt.A j p else if nt.s j < 0 then 0 else
    if nt.A j p < 0 then nt.A j p else 0), fun y hy t ht => ?_⟩
  unfold ZNet.Gp
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_sub_right, lin_smul_right, lin_unitVec]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · have h1 : ¬ (0 < nt.s j) := not_lt.2 hs.le
    simp only [pick, if_neg h1, if_pos hs]
    ring
  · have h1 : ¬ (0 < nt.s j) := by rw [hs]; exact lt_irrefl 0
    have h2 : ¬ (nt.s j < 0) := by rw [hs]; exact lt_irrefl 0
    simp only [pick, if_neg h1, if_neg h2]
    rcases hrow j hs with h0 | ⟨hq, hz⟩
    · rw [h0]
      simp only [mul_zero, sub_zero, lt_irrefl, if_false]
    · have hL : lin (nt.A j) y = nt.A j p * (y p - y q) := by
        rw [lin_two hpq hz, hq]
        ring
      rw [hL]
      by_cases hap : nt.A j p < 0
      · rw [if_pos hap,
          relu_of_nonneg (show (0 : ℝ) ≤ nt.A j p * (y p - y q) - t * nt.A j p by nlinarith),
          relu_of_nonneg (show (0 : ℝ) ≤ nt.A j p * (y p - y q) by nlinarith)]
        ring
      · push_neg at hap
        rw [if_neg (not_lt.2 hap),
          relu_of_nonpos (show nt.A j p * (y p - y q) - t * nt.A j p ≤ 0 by nlinarith),
          relu_of_nonpos (show nt.A j p * (y p - y q) ≤ 0 by nlinarith)]
        ring
  · simp only [pick, if_pos hs]
    ring

/-- **Constant crease across `x_r = x_s`.** If every zero-sum row has `r`-entry `0` or is a
multiple of `e_r - e_s` or of `e_r - e_q`, then the second difference along `e_r` of every far
field at a point of `x_r = x_s` (step smaller than `|x_q - x_r|`) is a fixed multiple of the
step. -/
theorem gp_crease_r (nt : ZNet 4 h₁ 3) (k : Fin 3) {q r s : Fin 4} (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s)
    (hrow : ∀ j, nt.s j = 0 → nt.A j r = 0 ∨
      (nt.A j s = -nt.A j r ∧ ∀ i, i ≠ r → i ≠ s → nt.A j i = 0) ∨
      (nt.A j q = -nt.A j r ∧ ∀ i, i ≠ r → i ≠ q → nt.A j i = 0)) :
    ∃ ρ : ℝ, ∀ y : Point 4, y r = y s → ∀ δ : ℝ, 0 < δ → δ < |y q - y r| →
      nt.Gp k (y + δ • unitVec r) + nt.Gp k (y - δ • unitVec r) - 2 * nt.Gp k y = ρ * δ := by
  classical
  refine ⟨∑ j, nt.W k j * (if nt.s j = 0 ∧ nt.A j q = 0 then |nt.A j r| else 0),
    fun y hy δ hδ hδq => ?_⟩
  unfold ZNet.Gp
  rw [sum_second, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right, lin_sub_right, lin_smul_right, lin_unitVec]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · have h1 : ¬ (0 < nt.s j) := not_lt.2 hs.le
    rw [if_neg (fun h => hs.ne h.1)]
    simp only [pick, if_neg h1, if_pos hs]
    ring
  · have h1 : ¬ (0 < nt.s j) := by rw [hs]; exact lt_irrefl 0
    have h2 : ¬ (nt.s j < 0) := by rw [hs]; exact lt_irrefl 0
    simp only [pick, if_neg h1, if_neg h2]
    by_cases ha : nt.A j r = 0
    · rw [ha]
      simp only [mul_zero, add_zero, sub_zero, abs_zero, ite_self]
      ring
    · rcases hrow j hs with h0 | ⟨hsr, hz⟩ | ⟨hqr', hz⟩
      · exact absurd h0 ha
      · have hL : lin (nt.A j) y = 0 := by
          rw [lin_two hrs hz, hsr, hy]
          ring
        have hq0 : nt.A j q = 0 := hz q hqr hqs
        rw [hL, if_pos ⟨hs, hq0⟩]
        have hM := relu_add_relu_neg' (δ * nt.A j r)
        rw [abs_mul, abs_of_pos hδ] at hM
        have hR0 : relu (0 : ℝ) = 0 := relu_of_nonneg le_rfl
        rw [zero_add, zero_sub, hR0]
        linear_combination nt.W k j * hM
      · have hL : lin (nt.A j) y = nt.A j r * (y r - y q) := by
          rw [lin_two hqr.symm hz, hqr']
          ring
        have hq0 : ¬ (nt.s j = 0 ∧ nt.A j q = 0) := fun h => by
          rw [hqr'] at h
          exact ha (neg_eq_zero.1 h.2)
        rw [hL, if_neg hq0]
        have hsm : |δ * nt.A j r| < |nt.A j r * (y r - y q)| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ, abs_sub_comm, mul_comm |nt.A j r|]
          exact mul_lt_mul_of_pos_right hδq (abs_pos.2 ha)
        have hR := relu2_zero (nt.A j r * (y r - y q)) (δ * nt.A j r) hsm
        linear_combination nt.W k j * hR
  · rw [if_neg (fun h => hs.ne' h.1)]
    simp only [pick, if_pos hs]
    ring

/-! ## The analytic core -/

/-- **Core.** An identity `max = d_n G_n + d_m σ(G_m) + σ(κ (A - B) + γ σ(x_q - x_p))` with
`d_m < 0`, `κ ≠ 0`, `γ ≠ 0`, both fields affine along `-e_p` on `{x_p ≤ x_q}` and of constant
crease across `x_r = x_s`, is impossible. -/
theorem core_star {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (Gn Gm : Point 4 → ℝ) (dn dm κ γ : ℝ)
    (hdm : dm < 0) (hκ : κ ≠ 0) (hγ : γ ≠ 0)
    (hid : ∀ x : Point 4, max (max (x p) (x q)) (max (x r) (x s)) =
      dn * Gn x + dm * relu (Gm x) +
        relu (κ * (max (x p) (x q) - max (x r) (x s)) + γ * relu (x q - x p)))
    (hn1 : ∃ ℓ : ℝ, ∀ y : Point 4, y p ≤ y q → ∀ t : ℝ, 0 ≤ t →
      Gn (y - t • unitVec p) = Gn y - t * ℓ)
    (hm1 : ∃ ℓ : ℝ, ∀ y : Point 4, y p ≤ y q → ∀ t : ℝ, 0 ≤ t →
      Gm (y - t • unitVec p) = Gm y - t * ℓ)
    (hn2 : ∃ ρ : ℝ, ∀ y : Point 4, y r = y s → ∀ δ : ℝ, 0 < δ → δ < |y q - y r| →
      Gn (y + δ • unitVec r) + Gn (y - δ • unitVec r) - 2 * Gn y = ρ * δ)
    (hm2 : ∃ ρ : ℝ, ∀ y : Point 4, y r = y s → ∀ δ : ℝ, 0 < δ → δ < |y q - y r| →
      Gm (y + δ • unitVec r) + Gm (y - δ • unitVec r) - 2 * Gm y = ρ * δ) : False := by
  obtain ⟨ℓn, hℓn⟩ := hn1
  obtain ⟨ℓm, hℓm⟩ := hm1
  obtain ⟨ρn, hρn⟩ := hn2
  obtain ⟨ρm, hρm⟩ := hm2
  -- coordinates of the test points
  have ptp : ∀ α β γ' ε : ℝ, pt4 p q r α β γ' ε p = α := fun _ _ _ _ => by simp [pt4]
  have ptq : ∀ α β γ' ε : ℝ, pt4 p q r α β γ' ε q = β := fun _ _ _ _ => by
    simp [pt4, hpq.symm]
  have ptr : ∀ α β γ' ε : ℝ, pt4 p q r α β γ' ε r = γ' := fun _ _ _ _ => by
    simp [pt4, hpr.symm, hqr.symm]
  have pts : ∀ α β γ' ε : ℝ, pt4 p q r α β γ' ε s = ε := fun _ _ _ _ => by
    simp [pt4, hps.symm, hqs.symm, hrs.symm]
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have uvp : (unitVec p : Point 4) = pt4 p q r 1 0 0 0 := by
    funext i
    rcases hcov i with rfl | rfl | rfl | rfl
    · rw [ptp]; simp [unitVec]
    · rw [ptq]; simp [unitVec, hpq.symm]
    · rw [ptr]; simp [unitVec, hpr.symm]
    · rw [pts]; simp [unitVec, hps.symm]
  have uvr : (unitVec r : Point 4) = pt4 p q r 0 0 1 0 := by
    funext i
    rcases hcov i with rfl | rfl | rfl | rfl
    · rw [ptp]; simp [unitVec, hpr]
    · rw [ptq]; simp [unitVec, hqr]
    · rw [ptr]; simp [unitVec]
    · rw [pts]; simp [unitVec, hrs.symm]
  have shp : ∀ a w1 w2 : ℝ, pt4 p q r 0 0 w1 w2 - a • unitVec p = pt4 p q r (-a) 0 w1 w2 := by
    intro a w1 w2
    rw [uvp]
    funext i
    simp only [pt4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have shr1 : ∀ w1 w2 δ : ℝ,
      pt4 p q r 0 0 w1 w2 + δ • unitVec r = pt4 p q r 0 0 (w1 + δ) w2 := by
    intro w1 w2 δ
    rw [uvr]
    funext i
    simp only [pt4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have shr2 : ∀ w1 w2 δ : ℝ,
      pt4 p q r 0 0 w1 w2 - δ • unitVec r = pt4 p q r 0 0 (w1 - δ) w2 := by
    intro w1 w2 δ
    rw [uvr]
    funext i
    simp only [pt4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  -- the fields along the lines
  have hGn : ∀ a w1 w2 : ℝ, 0 ≤ a →
      Gn (pt4 p q r (-a) 0 w1 w2) = Gn (pt4 p q r 0 0 w1 w2) - a * ℓn := by
    intro a w1 w2 ha
    rw [← shp]
    exact hℓn _ (by rw [ptp, ptq]) a ha
  have hGm : ∀ a w1 w2 : ℝ, 0 ≤ a →
      Gm (pt4 p q r (-a) 0 w1 w2) = Gm (pt4 p q r 0 0 w1 w2) - a * ℓm := by
    intro a w1 w2 ha
    rw [← shp]
    exact hℓm _ (by rw [ptp, ptq]) a ha
  -- the identity along the lines
  have LI : ∀ a w1 w2 : ℝ, 0 ≤ a → max 0 (max w1 w2) =
      dn * (Gn (pt4 p q r 0 0 w1 w2) - a * ℓn) +
        dm * relu (Gm (pt4 p q r 0 0 w1 w2) - a * ℓm) + relu (γ * a - κ * max w1 w2) := by
    intro a w1 w2 ha
    have e := hid (pt4 p q r (-a) 0 w1 w2)
    rw [ptp, ptq, ptr, pts, hGn a w1 w2 ha, hGm a w1 w2 ha] at e
    rw [max_eq_right (by linarith : -a ≤ 0), show (0 : ℝ) - -a = a by ring,
      relu_of_nonneg ha] at e
    rw [show κ * (0 - max w1 w2) + γ * a = γ * a - κ * max w1 w2 by ring] at e
    exact e
  have hR0 : relu (0 : ℝ) = 0 := relu_of_nonneg le_rfl
  -- Step 1: the slope of `G_m` along the lines is not zero
  have hℓ : ℓm ≠ 0 := by
    intro h0
    have hw : κ * max (γ / κ) (γ / κ) = γ := by
      rw [max_self]
      exact mul_div_cancel' γ hκ
    have e1 := LI (1 / 2) (γ / κ) (γ / κ) (by norm_num)
    have e2 := LI 1 (γ / κ) (γ / κ) (by norm_num)
    have e3 := LI (3 / 2) (γ / κ) (γ / κ) (by norm_num)
    rw [hw, h0] at e1 e2 e3
    simp only [mul_zero, sub_zero] at e1 e2 e3
    rw [show γ * (1 / 2) - γ = -(γ / 2) by ring] at e1
    rw [show γ * 1 - γ = 0 by ring] at e2
    rw [show γ * (3 / 2) - γ = γ / 2 by ring] at e3
    have habs := relu_add_relu_neg' (γ / 2)
    have hpos : 0 < |γ / 2| := abs_pos.2 (by intro h; apply hγ; linarith)
    have key : relu (γ / 2) + relu (-(γ / 2)) = 0 := by
      linear_combination 2 * e2 - e1 - e3 + 2 * hR0
    linarith
  -- Step 2: beyond the kink of `C` the gate `G_m` has the sign of `-ℓ_m`
  have hγa : 0 < |γ| := abs_pos.2 hγ
  have hsign : ∀ w1 w2 a1 : ℝ, 0 < a1 → 0 < γ * (γ * a1 - κ * max w1 w2) →
      ℓm * (Gm (pt4 p q r 0 0 w1 w2) - a1 * ℓm) < 0 := by
    intro w1 w2 a1 ha1 hC
    by_contra hcon
    push_neg at hcon
    obtain ⟨g0, hg0⟩ : ∃ g0, g0 = Gm (pt4 p q r 0 0 w1 w2) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = max w1 w2 := ⟨_, rfl⟩
    rw [← hg0] at hcon
    rw [← hB] at hC
    have hsq : 0 < ℓm * ℓm := mul_self_pos.2 hℓ
    obtain ⟨am, ham⟩ : ∃ am, am = g0 / ℓm := ⟨_, rfl⟩
    have hz : g0 - am * ℓm = 0 := by rw [ham, div_mul_cancel g0 hℓ, sub_self]
    have hge : a1 ≤ am := by
      have e : (am - a1) * (ℓm * ℓm) = ℓm * (g0 - a1 * ℓm) := by
        rw [ham]
        field_simp
        ring
      by_contra hlt
      push_neg at hlt
      have : (am - a1) * (ℓm * ℓm) < 0 := mul_neg_of_neg_of_pos (by linarith) hsq
      linarith
    obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = γ * am - κ * B := ⟨_, rfl⟩
    have hCpos : 0 < γ * Cm := by
      have e : γ * Cm = γ * (γ * a1 - κ * B) + (γ * γ) * (am - a1) := by rw [hCm]; ring
      have : 0 ≤ (γ * γ) * (am - a1) := mul_nonneg (mul_self_nonneg γ) (by linarith)
      linarith
    have hC0 : Cm ≠ 0 := by
      intro h
      rw [h, mul_zero] at hCpos
      exact lt_irrefl _ hCpos
    have hCa : 0 < |Cm| := abs_pos.2 hC0
    obtain ⟨h, hh⟩ : ∃ h, h = min (am / 2) (|Cm| / (2 * |γ|)) := ⟨_, rfl⟩
    have hhp : 0 < h := by
      rw [hh]
      exact lt_min (by linarith) (div_pos hCa (by linarith))
    have hh1 : h ≤ am / 2 := by rw [hh]; exact min_le_left _ _
    have hh2 : h ≤ |Cm| / (2 * |γ|) := by rw [hh]; exact min_le_right _ _
    have hsmall : |γ * h| < |Cm| := by
      rw [abs_mul, abs_of_pos hhp]
      have h3 : |γ| * h ≤ |γ| * (|Cm| / (2 * |γ|)) := mul_le_mul_of_nonneg_left hh2 hγa.le
      have e : |γ| * (|Cm| / (2 * |γ|)) = |Cm| / 2 := by
        field_simp
        ring
      linarith
    have e1 := LI (am - h) w1 w2 (by linarith)
    have e2 := LI am w1 w2 (by linarith)
    have e3 := LI (am + h) w1 w2 (by linarith)
    rw [← hg0, ← hB] at e1 e2 e3
    rw [show g0 - (am - h) * ℓm = h * ℓm by linear_combination hz,
      show γ * (am - h) - κ * B = Cm - γ * h by rw [hCm]; ring] at e1
    rw [hz, show γ * am - κ * B = Cm by rw [hCm]] at e2
    rw [show g0 - (am + h) * ℓm = -(h * ℓm) by linear_combination hz,
      show γ * (am + h) - κ * B = Cm + γ * h by rw [hCm]; ring] at e3
    have hR := relu2_zero Cm (γ * h) hsmall
    have hM := relu_add_relu_neg' (h * ℓm)
    have key : dm * |h * ℓm| = 0 := by
      linear_combination 2 * e2 - e1 - e3 - hR - dm * hM + 2 * dm * hR0
    have h4 : 0 < |h * ℓm| := abs_pos.2 (mul_ne_zero hhp.ne' hℓ)
    have h5 : dm * |h * ℓm| < 0 := mul_neg_of_neg_of_pos hdm h4
    linarith
  -- Step 3: six test points far out on the lines
  have hκa : 0 < |κ| := abs_pos.2 hκ
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℝ, a0 = (2 * |κ| + 1) / |γ| := ⟨_, rfl⟩
  have ha0p : 0 < a0 := by
    rw [ha0]
    exact div_pos (by linarith) hγa
  have hga : |γ| * a0 = 2 * |κ| + 1 := by
    rw [ha0]
    exact mul_div_cancel' _ hγa.ne'
  have hpos : ∀ B : ℝ, |B| ≤ 3 / 2 → 0 < γ * (γ * a0 - κ * B) := by
    intro B hB
    have hgg : γ * γ = |γ| * |γ| := (abs_mul_abs_self γ).symm
    have h1 : γ * κ * B ≤ |γ| * |κ| * |B| := by
      rw [← abs_mul, ← abs_mul]
      exact le_abs_self _
    have h2 : |γ| * |κ| * |B| ≤ |γ| * |κ| * (3 / 2) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 : 0 < |γ| * (|κ| / 2 + 1) := mul_pos hγa (by linarith)
    have e : γ * (γ * a0 - κ * B) = |γ| * (|γ| * a0) - γ * κ * B := by
      linear_combination a0 * hgg
    rw [e, hga]
    linarith
  have T : ∀ w1 w2 B M : ℝ, max w1 w2 = B → max 0 B = M → |B| ≤ 3 / 2 →
      M = dn * (Gn (pt4 p q r 0 0 w1 w2) - a0 * ℓn) +
        dm * ((if ℓm < 0 then (1 : ℝ) else 0) * (Gm (pt4 p q r 0 0 w1 w2) - a0 * ℓm)) +
        (if 0 < γ then (1 : ℝ) else 0) * (γ * a0 - κ * B) := by
    intro w1 w2 B M hB hM hB3
    have e := LI a0 w1 w2 ha0p.le
    have hs := hsign w1 w2 a0 ha0p (by rw [hB]; exact hpos B hB3)
    rw [relu_tau hs, hB, hM, relu_tau' (hpos B hB3)] at e
    exact e
  have t1p := T (1 + 1 / 2) 1 (3 / 2) (3 / 2)
    (by rw [max_eq_left (by norm_num)]; norm_num) (max_eq_right (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num)
  have t1m := T (1 - 1 / 2) 1 1 1 (max_eq_right (by norm_num)) (max_eq_right (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num)
  have t1 := T 1 1 1 1 (max_self 1) (max_eq_right (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num)
  have t2p := T (-1 + 1 / 2) (-1) (-1 / 2) 0
    (by rw [max_eq_left (by norm_num)]; norm_num) (max_eq_left (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num)
  have t2m := T (-1 - 1 / 2) (-1) (-1) 0 (max_eq_right (by norm_num))
    (max_eq_left (by norm_num)) (by rw [abs_le]; constructor <;> norm_num)
  have t2 := T (-1) (-1) (-1) 0 (max_self (-1)) (max_eq_left (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num)
  have pn1 := hρn (pt4 p q r 0 0 1 1) (by rw [ptr, pts]) (1 / 2) (by norm_num)
    (by rw [ptq, ptr]; norm_num)
  have pn2 := hρn (pt4 p q r 0 0 (-1) (-1)) (by rw [ptr, pts]) (1 / 2) (by norm_num)
    (by rw [ptq, ptr]; norm_num)
  have pm1 := hρm (pt4 p q r 0 0 1 1) (by rw [ptr, pts]) (1 / 2) (by norm_num)
    (by rw [ptq, ptr]; norm_num)
  have pm2 := hρm (pt4 p q r 0 0 (-1) (-1)) (by rw [ptr, pts]) (1 / 2) (by norm_num)
    (by rw [ptq, ptr]; norm_num)
  rw [shr1, shr2] at pn1 pn2 pm1 pm2
  have key : (1 / 2 : ℝ) = 0 := by
    linear_combination t1p + t1m - 2 * t1 - t2p - t2m + 2 * t2 + dn * (pn1 - pn2) +
      dm * (if ℓm < 0 then (1 : ℝ) else 0) * (pm1 - pm2)
  norm_num at key

/-! ## The star case -/

/-- **The star term is impossible.** In the main-case setting with frame rows of any nonzero
coefficients, `z ≤ 4` and `d_c Gp_c = Expn κ γ` (`κ ≠ 0`) vanishing at the vertices of the
free cross walls, `γ_p = d_c Gp_c(-e_p) = 0`. -/
theorem star_false (nt : ZNet 4 h₁ 3) {n m c : Fin 3} {p q r s : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hdm : nt.d m < 0) (hdc : 0 < nt.d c)
    (hid : ∀ x : Point 4, Maximum 4 x =
      nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x))
    {j0 k0 : Fin h₁} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : ca ≠ 0) (hcb : cb ≠ 0)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4)
    {κ : ℝ} (hκ : κ ≠ 0)
    (hcf : ∀ x : Point 4, nt.d c * nt.Gp c x =
      Expn p q r s κ (fun y => nt.d c * nt.Gp c (-unitVec y)) x)
    (hcv : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp c (-unitVec c') = 0 ∧ nt.Gp c (-unitVec d') = 0)
    (hγ : nt.Gp c (-unitVec p) ≠ 0) : False := by
  classical
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  have hsum : ∀ A : Point 4, ∑ i, A i = A p + A q + A r + A s :=
    fun A => sum_four hpq hpr hps hqr hqs hrs hcov A
  -- frame entries
  have j0p : nt.A j0 p = ca := by rw [hj0]; simp [hpq]
  have j0q : nt.A j0 q = -ca := by rw [hj0]; simp [hpq.symm]
  have j0r : nt.A j0 r = 0 := by rw [hj0]; simp [hpr.symm, hqr.symm]
  have k0p : nt.A k0 p = 0 := by rw [hk0]; simp [hpr, hps]
  have k0q : nt.A k0 q = 0 := by rw [hk0]; simp [hqr, hqs]
  have k0r : nt.A k0 r = cb := by rw [hk0]; simp [hrs]
  have k0s : nt.A k0 s = -cb := by rw [hk0]; simp [hrs.symm]
  have j0s : nt.A j0 s = 0 := by rw [hj0]; simp [hps.symm, hqs.symm]
  have sj0 : nt.s j0 = 0 := by
    unfold ZNet.s
    rw [hsum, j0p, j0q, j0r, j0s]
    ring
  have sk0 : nt.s k0 = 0 := by
    unfold ZNet.s
    rw [hsum, k0p, k0q, k0r, k0s]
    ring
  -- the two roots of the star
  have hnf1 : ¬ FreePair nt q s p r := fun hf =>
    hγ (hcv p r q s ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ hf).1
  have hnf2 : ¬ FreePair nt q r p s := fun hf =>
    hγ (hcv p s q r ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩ hf).1
  unfold FreePair at hnf1 hnf2
  push_neg at hnf1 hnf2
  obtain ⟨j1, sj1, j1p, j1r, j1qs⟩ := hnf1
  obtain ⟨j2, sj2, j2p, j2s, j2qr⟩ := hnf2
  have e1 : nt.A j1 s = -nt.A j1 q := by
    have h1 := hsum (nt.A j1)
    have h2 : ∑ i, nt.A j1 i = 0 := sj1
    rw [h2, j1p, j1r] at h1
    linarith
  have j1q : nt.A j1 q ≠ 0 := fun h => j1qs (by rw [e1, h, neg_zero])
  have e2 : nt.A j2 r = -nt.A j2 q := by
    have h1 := hsum (nt.A j2)
    have h2 : ∑ i, nt.A j2 i = 0 := sj2
    rw [h2, j2p, j2s] at h1
    linarith
  have j2q : nt.A j2 q ≠ 0 := fun h => j2qr (by rw [e2, h, neg_zero])
  -- distinctness
  have d01 : j0 ≠ j1 := fun h => hca (by rw [← j0p, h, j1p])
  have d02 : j0 ≠ j2 := fun h => hca (by rw [← j0p, h, j2p])
  have d11 : k0 ≠ j1 := fun h => j1q (by rw [← h, k0q])
  have d12 : k0 ≠ j2 := fun h => j2q (by rw [← h, k0q])
  have d22 : j1 ≠ j2 := fun h => by
    have h' : nt.A j2 r = 0 := by rw [← h, j1r]
    rw [e2] at h'
    exact j2q (neg_eq_zero.1 h')
  -- these are all zero-sum rows
  have hall : ∀ j, nt.s j = 0 → j = j0 ∨ j = k0 ∨ j = j1 ∨ j = j2 := by
    have hsub : ({j0, k0, j1, j2} : Finset (Fin h₁)) ⊆
        Finset.univ.filter fun j => nt.s j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with h | h | h | h <;> rw [h]
      · exact sj0
      · exact sk0
      · exact sj1
      · exact sj2
    have hcard : ({j0, k0, j1, j2} : Finset (Fin h₁)).card = 4 := by
      have h1 : j1 ∉ ({j2} : Finset (Fin h₁)) := by simp [d22]
      have h2 : k0 ∉ ({j1, j2} : Finset (Fin h₁)) := by simp [d11, d12]
      have h3 : j0 ∉ ({k0, j1, j2} : Finset (Fin h₁)) := by simp [hjk, d01, d02]
      rw [Finset.card_insert_of_not_mem h3, Finset.card_insert_of_not_mem h2,
        Finset.card_insert_of_not_mem h1, Finset.card_singleton]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hz)
    intro j hj
    have hmem : j ∈ ({j0, k0, j1, j2} : Finset (Fin h₁)) := by
      rw [heq]
      simp [hj]
    simpa using hmem
  -- the other cross walls are free, so the other `γ` vanish
  have fp1 : FreePair nt p s q r := by
    intro j hs hq hr
    rcases hall j hs with h | h | h | h <;> rw [h] at hq hr
    · rw [j0q] at hq
      exact absurd (neg_eq_zero.1 hq) hca
    · rw [k0r] at hr
      exact absurd hr hcb
    · exact absurd hq j1q
    · exact absurd hq j2q
  have fp2 : FreePair nt p r q s := by
    intro j hs hq hs'
    rcases hall j hs with h | h | h | h <;> rw [h] at hq hs'
    · rw [j0q] at hq
      exact absurd (neg_eq_zero.1 hq) hca
    · rw [k0s] at hs'
      exact absurd (neg_eq_zero.1 hs') hcb
    · exact absurd hq j1q
    · exact absurd hq j2q
  have vq := hcv q r p s ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ fp1
  have vs := hcv q s p r ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩ fp2
  have hC : ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      (nt.d c * nt.Gp c (-unitVec p)) * relu (x q - x p) := by
    intro x
    rw [hcf x]
    unfold Expn
    simp only [vq.1, vq.2, vs.2, mul_zero, zero_mul, add_zero]
  -- the row conditions of the far-field lemmas
  have row1 : ∀ j, nt.s j = 0 → nt.A j p = 0 ∨
      (nt.A j q = -nt.A j p ∧ ∀ i, i ≠ p → i ≠ q → nt.A j i = 0) := by
    intro j hs
    rcases hall j hs with h | h | h | h <;> rw [h]
    · right
      refine ⟨by rw [j0q, j0p], fun i hip hiq => ?_⟩
      rw [hj0]
      simp [hip, hiq]
    · exact Or.inl k0p
    · exact Or.inl j1p
    · exact Or.inl j2p
  have row2 : ∀ j, nt.s j = 0 → nt.A j r = 0 ∨
      (nt.A j s = -nt.A j r ∧ ∀ i, i ≠ r → i ≠ s → nt.A j i = 0) ∨
      (nt.A j q = -nt.A j r ∧ ∀ i, i ≠ r → i ≠ q → nt.A j i = 0) := by
    intro j hs
    rcases hall j hs with h | h | h | h <;> rw [h]
    · exact Or.inl j0r
    · right
      left
      refine ⟨by rw [k0s, k0r], fun i hir his => ?_⟩
      rw [hk0]
      simp [hir, his]
    · exact Or.inl j1r
    · right
      right
      refine ⟨by rw [e2, neg_neg], fun i hir hiq => ?_⟩
      rcases hcov i with h' | h' | h' | h'
      · rw [h']; exact j2p
      · exact absurd h' hiq
      · exact absurd h' hir
      · rw [h']; exact j2s
  refine core_star hpq hpr hps hqr hqs hrs (nt.Gp n) (nt.Gp m) (nt.d n) (nt.d m) κ
    (nt.d c * nt.Gp c (-unitVec p)) hdm hκ (mul_ne_zero hdc.ne' hγ) ?_
    (gp_affine_p nt n hpq row1) (gp_affine_p nt m hpq row1)
    (gp_crease_r nt n hqr hqs hrs row2) (gp_crease_r nt m hqr hqs hrs row2)
  intro x
  rw [← WipZ5.max4_pqrs p q r s hpq hpr hps hqr hqs hrs x, hid x, ← hC x, relu_mul_pos hdc]

/-! ## Relabelling -/

lemma expn_swap_pq (p q r s : Fin 4) (κ : ℝ) (γ : Fin 4 → ℝ) (x : Point 4) :
    Expn q p r s κ γ x = Expn p q r s κ γ x := by
  unfold Expn
  rw [max_comm (x q) (x p)]
  ring

lemma expn_swap_pairs (p q r s : Fin 4) (κ : ℝ) (γ : Fin 4 → ℝ) (x : Point 4) :
    Expn r s p q (-κ) γ x = Expn p q r s κ γ x := by
  unfold Expn
  ring

lemma ct_swap_pq {p q r s c' d' a' b' : Fin 4} (h : CrossTuple q p r s c' d' a' b') :
    CrossTuple p q r s c' d' a' b' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.symm, h2⟩

lemma ct_swap_pairs {p q r s c' d' a' b' : Fin 4} (h : CrossTuple r s p q c' d' a' b') :
    CrossTuple p q r s d' c' b' a' := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, h1⟩

lemma fp_swap {nt : ZNet 4 h₁ 3} {a b c' d' : Fin 4} (h : FreePair nt a b c' d') :
    FreePair nt b a d' c' :=
  fun j hs h1 h2 => (h j hs h2 h1).symm

/-! ## The step theorem -/

/-- **Main case `|κ| = 1`: no star term.** In the main case of `twoGate_classify_full` with
`|κ| = 1`, the frame expansion `d_c Gp_c = Expn κ γ` has `γ = 0`:
`d_c Gp_c = κ (max(x_p,x_q) - max(x_r,x_s))`. -/
theorem mainA_gamma (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m)
    (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) (hnp : WipNormal73z2.NoProp nt)
    {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card ≤ 4)
    (hid : ∀ x : Point 4, Maximum 4 x =
      nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x))
    (hneg : ∃ x : Point 4, nt.Gp m x < 0) (hpos : ∃ x : Point 4, 0 < nt.Gp m x)
    {κ : ℝ} (hκ : |κ| = 1)
    (hfree : ∃ c' d' a' b', CrossTuple p q r s c' d' a' b' ∧ FreePair nt a' b' c' d')
    (hcf : ∀ x : Point 4, nt.d c * nt.Gp c x =
      Expn p q r s κ (fun y => nt.d c * nt.Gp c (-unitVec y)) x)
    (hcv : ∀ c' d' a' b' : Fin 4, CrossTuple p q r s c' d' a' b' → FreePair nt a' b' c' d' →
      nt.Gp c (-unitVec c') = 0 ∧ nt.Gp c (-unitVec d') = 0) :
    ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) := by
  have hdm : nt.d m < 0 := hR.2.2.2.2.2.2.1
  have hdc : 0 < nt.d c := hR.2.2.2.2.2.2.2
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hκ
    exact zero_ne_one hκ
  -- `γ_p = 0`
  have gp : nt.Gp c (-unitVec p) = 0 := by
    by_contra hne
    exact star_false nt hpq hpr hps hqr hqs hrs hdm hdc hid hjk hca.ne' hcb.ne' hj0 hk0 hz hκ0
      hcf hcv hne
  -- `γ_q = 0`: swap `p` and `q`
  have gq : nt.Gp c (-unitVec q) = 0 := by
    by_contra hne
    exact star_false nt (p := q) (q := p) (r := r) (s := s) hpq.symm hqr hqs hpr hps hrs hdm hdc
      hid (ca := -ca) hjk (neg_ne_zero.2 hca.ne') hcb.ne' (fun i => by rw [hj0]; ring) hk0 hz hκ0
      (fun x => by rw [hcf x, expn_swap_pq])
      (fun c' d' a' b' hct hf => hcv c' d' a' b' (ct_swap_pq hct) hf) hne
  -- `γ_r = 0`: swap the pairs
  have gr : nt.Gp c (-unitVec r) = 0 := by
    by_contra hne
    exact star_false nt (p := r) (q := s) (r := p) (s := q) hrs hpr.symm hqr.symm hps.symm
      hqs.symm hpq hdm hdc hid (j0 := k0) (k0 := j0) (ca := cb) (cb := ca) hjk.symm hcb.ne'
      hca.ne' hk0 hj0 hz (neg_ne_zero.2 hκ0)
      (fun x => by rw [hcf x, expn_swap_pairs])
      (fun c' d' a' b' hct hf => (hcv d' c' b' a' (ct_swap_pairs hct) (fp_swap hf)).symm) hne
  -- `γ_s = 0`: swap the pairs and `r, s`
  have gs : nt.Gp c (-unitVec s) = 0 := by
    by_contra hne
    exact star_false nt (p := s) (q := r) (r := p) (s := q) hrs.symm hps.symm hqs.symm hpr.symm
      hqr.symm hpq hdm hdc hid (j0 := k0) (k0 := j0) (ca := -cb) (cb := ca) hjk.symm
      (neg_ne_zero.2 hcb.ne') hca.ne' (fun i => by rw [hk0]; ring) hj0 hz (neg_ne_zero.2 hκ0)
      (fun x => by rw [hcf x, expn_swap_pq r s p q, expn_swap_pairs p q r s])
      (fun c' d' a' b' hct hf =>
        (hcv d' c' b' a' (ct_swap_pairs (ct_swap_pq hct)) (fp_swap hf)).symm) hne
  intro x
  rw [hcf x]
  unfold Expn
  simp only [gp, gq, gr, gs, mul_zero, zero_mul, add_zero]

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.mainA_gamma
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.star_false
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.core_star
