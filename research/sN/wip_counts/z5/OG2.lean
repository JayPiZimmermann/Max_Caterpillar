import research.sN.wip_counts.z5.OG1

/-! # z5 / OG2: the gate equals the comparison function off the sandwich chambers

With the odd-part vector `e_p + e_q - e_r - e_s` (`matching_ov`), the gate `H` of a one-gate
identity equals `Φ = max(x_p,x_q) - max(x_r,x_s)` wherever the top coordinate lies in one pair
and the bottom coordinate in the other (`gate_eq_U`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators MaxCaterpillar MaxCaterpillar.Frontier

variable {h : ℕ}

lemma max4_pqrs (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (x : Point 4) :
    Maximum 4 x = max (max (x p) (x q)) (max (x r) (x s)) := by
  refine le_antisymm ((Maximum_le_iff _ _).2 fun k => ?_)
    (max_le (max_le (le_Maximum x p) (le_Maximum x q)) (max_le (le_Maximum x r) (le_Maximum x s)))
  rcases cover4 p q r s hpq hpr hps hqr hqs hrs k with rfl | rfl | rfl | rfl
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

lemma max_neg_neg' (a b : ℝ) : max (-a) (-b) = -min a b := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_left (neg_le_neg hab)]
  · rw [min_eq_right hab, max_eq_right (neg_le_neg hab)]

lemma min_neg_neg' (a b : ℝ) : min (-a) (-b) = -max a b := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_right (neg_le_neg hab)]
  · rw [max_eq_left hab, min_eq_left (neg_le_neg hab)]

lemma max_add_min' (a b : ℝ) : max a b + min a b = a + b := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left hab]; ring
  · rw [max_eq_left hab, min_eq_right hab]

/-- **The gate on the chambers with top in `{p,q}` and bottom in `{r,s}`.** -/
theorem gate_eq_Uplus {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hp : ov A W p = 1) (hq : ov A W q = 1) (hr : ov A W r = -1) (hs' : ov A W s = -1)
    (x : Point 4) (h1 : max (x r) (x s) < max (x p) (x q))
    (h2 : min (x r) (x s) < min (x p) (x q)) :
    hs A W x = max (x p) (x q) - max (x r) (x s) := by
  have e := odd_identity hid x
  have hM : ∀ y : Point 4, lin (mv A V c0) y = y r + y s := by
    intro y
    unfold lin
    rw [sum4' p q r s hpq hpr hps hqr hqs hrs, mv_unit hid, mv_unit hid, mv_unit hid,
      mv_unit hid, hp, hq, hr, hs', relu_of_nonneg zero_le_one,
      relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    ring
  have hL : lin (ov A W) x = x p + x q - x r - x s := by
    unfold lin
    rw [sum4' p q r s hpq hpr hps hqr hqs hrs, hp, hq, hr, hs']
    ring
  rw [max4_pqrs p q r s hpq hpr hps hqr hqs hrs, max4_pqrs p q r s hpq hpr hps hqr hqs hrs,
    hM, hL] at e
  simp only [Pi.neg_apply] at e
  rw [max_neg_neg' (x p), max_neg_neg' (x r), max_eq_left h1.le,
    max_eq_right (neg_le_neg h2.le)] at e
  have s1 := max_add_min' (x p) (x q)
  have s2 := max_add_min' (x r) (x s)
  set H := hs A W x with hH
  set ℓ := x p + x q - x r - x s with hℓ
  have hΦ : relu H - relu (H - ℓ) = max (x p) (x q) - max (x r) (x s) := by linarith
  have hℓpos : max (x p) (x q) - max (x r) (x s) < ℓ := by rw [hℓ]; linarith
  rcases le_or_lt H 0 with hH0 | hH0
  · rw [relu_of_nonpos hH0, relu_of_nonpos (by linarith)] at hΦ
    linarith
  · rcases le_or_lt ℓ H with hHl | hHl
    · rw [relu_of_nonneg hH0.le, relu_of_nonneg (by linarith)] at hΦ
      linarith
    · rw [relu_of_nonneg hH0.le, relu_of_nonpos (by linarith)] at hΦ
      linarith

/-- **The gate on the chambers with top in `{r,s}` and bottom in `{p,q}`.** -/
theorem gate_eq_Uminus {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hp : ov A W p = 1) (hq : ov A W q = 1) (hr : ov A W r = -1) (hs' : ov A W s = -1)
    (x : Point 4) (h1 : max (x p) (x q) < max (x r) (x s))
    (h2 : min (x p) (x q) < min (x r) (x s)) :
    hs A W x = max (x p) (x q) - max (x r) (x s) := by
  have e := gate_eq_Uplus hid p q r s hpq hpr hps hqr hqs hrs hp hq hr hs' (-x)
    (by simp only [Pi.neg_apply]; rw [max_neg_neg', max_neg_neg']; linarith)
    (by simp only [Pi.neg_apply]; rw [min_neg_neg', min_neg_neg']; linarith)
  have hL : lin (ov A W) x = x p + x q - x r - x s := by
    unfold lin
    rw [sum4' p q r s hpq hpr hps hqr hqs hrs, hp, hq, hr, hs']
    ring
  rw [hs_neg, hL] at e
  simp only [Pi.neg_apply] at e
  rw [max_neg_neg', max_neg_neg'] at e
  have s1 := max_add_min' (x p) (x q)
  have s2 := max_add_min' (x r) (x s)
  linarith

end MaxCaterpillar.Fiber.WipZ5
