import research.sN.wip_counts.sep66.Tools
import MaxCaterpillar.Fiber.Mixed65.Extraction

/-! # Level matching and the `c`-tail of a residual identity at a fixed invariant point

Fix the two invariant coordinates `(q,b)`. Every gate is `relu (W i * c + G i)` for `c ≥ 0`.
If `max m c = B₀ + lW * c + ∑ i, out i * relu (W i * c + G i)` for all `c ≥ 0`, then

* `residual_level_matching` : for every `s > 0` the weights `out i * |W i|` of the gates with
  level `-G i / W i = s` add up to `1` if `m = s` and to `0` otherwise (gates with `W i = 0`
  have level `0` by the convention `x / 0 = 0` and weight `0`);
* `residual_zero_slope_sum` : the gates with `W i = 0` satisfy
  `∑_{W i = 0} out i * relu (G i) = -B₀ - ∑_{W i > 0} out i * G i`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier

lemma relu_ramp_pos (c h : ℝ) (hc : 0 < c) :
    relu (c - h) - relu (-h) = relu (c - relu h) := by
  rcases le_total h 0 with hh | hh
  · rw [relu_of_nonpos hh, relu_of_nonneg (by linarith : (0:ℝ) ≤ c - h),
      relu_of_nonneg (by linarith : (0:ℝ) ≤ -h)]
    simp only [sub_zero]
    rw [relu_of_nonneg hc.le]
    ring
  · rw [relu_of_nonneg hh, relu_of_nonpos (by linarith : -h ≤ 0), sub_zero]

lemma relu_ramp_neg (c h : ℝ) (hc : 0 < c) :
    relu (h - c) - relu h = relu (c - relu h) - c := by
  rcases le_total h 0 with hh | hh
  · rw [relu_of_nonpos hh, relu_of_nonpos (by linarith : h - c ≤ 0)]
    simp only [sub_zero]
    rw [relu_of_nonneg hc.le]
    ring
  · rw [relu_of_nonneg hh]
    rcases le_total c h with hch | hch
    · rw [relu_of_nonneg (by linarith : (0:ℝ) ≤ h - c), relu_of_nonpos (by linarith : c - h ≤ 0)]
      ring
    · rw [relu_of_nonpos (by linarith : h - c ≤ 0), relu_of_nonneg (by linarith : (0:ℝ) ≤ c - h)]
      ring

/-- One gate, split into a ramp at its level and a linear correction. -/
lemma gate_increment (o W G c : ℝ) (hc : 0 < c) :
    o * (relu (W * c + G) - relu G) =
      (o * |W|) * relu (c - relu (-G / W)) - (if W < 0 then (o * |W|) * c else 0) := by
  rcases lt_trichotomy W 0 with hW | hW | hW
  · rw [if_pos hW, abs_of_neg hW]
    have hw : 0 < -W := neg_pos.mpr hW
    have hW0 : W ≠ 0 := ne_of_lt hW
    have e1 : W * c + G = (-W) * (-G / W - c) := by field_simp; ring
    have e2 : G = (-W) * (-G / W) := by field_simp; ring
    rw [e1, relu_mul_pos hw]
    conv_lhs => rw [show relu G = relu ((-W) * (-G / W)) by rw [← e2]]
    rw [relu_mul_pos hw]
    have := relu_ramp_neg c (-G / W) hc
    calc o * ((-W) * relu (-G / W - c) - (-W) * relu (-G / W))
        = (o * -W) * (relu (-G / W - c) - relu (-G / W)) := by ring
      _ = (o * -W) * (relu (c - relu (-G / W)) - c) := by rw [this]
      _ = _ := by ring
  · subst hW
    simp
  · rw [if_neg (not_lt.mpr hW.le), abs_of_pos hW, sub_zero]
    have hW0 : W ≠ 0 := ne_of_gt hW
    have e1 : W * c + G = W * (c - (-G / W)) := by field_simp; ring
    have e2 : G = W * (-(-G / W)) := by field_simp; ring
    rw [e1, relu_mul_pos hW]
    conv_lhs => rw [show relu G = relu (W * (-(-G / W))) by rw [← e2]]
    rw [relu_mul_pos hW]
    have := relu_ramp_pos c (-G / W) hc
    calc o * (W * relu (c - -G / W) - W * relu (-(-G / W)))
        = (o * W) * (relu (c - -G / W) - relu (-(-G / W))) := by ring
      _ = (o * W) * relu (c - relu (-G / W)) := by rw [this]

lemma max_ramp (m c : ℝ) (hc : 0 < c) : max m c - max m 0 = relu (c - relu m) := by
  rcases le_total m 0 with hm | hm
  · rw [relu_of_nonpos hm, sub_zero, relu_of_nonneg hc.le, max_eq_right (by linarith),
      max_eq_right hm]
    ring
  · rw [relu_of_nonneg hm, max_eq_left hm]
    rcases le_total m c with hmc | hmc
    · rw [max_eq_right hmc, relu_of_nonneg (by linarith : (0:ℝ) ≤ c - m)]
    · rw [max_eq_left hmc, relu_of_nonpos (by linarith : c - m ≤ 0)]
      ring

/-- **Level matching** at one invariant point. -/
theorem residual_level_matching {ι : Type*} [Fintype ι] (out W G : ι → ℝ) (m B₀ lW : ℝ)
    (h : ∀ c : ℝ, 0 ≤ c → max m c = B₀ + lW * c + ∑ i, out i * relu (W i * c + G i))
    (s : ℝ) (hs : 0 < s) :
    (∑ i in Finset.univ.filter (fun i => -G i / W i = s), out i * |W i|) =
      if m = s then 1 else 0 := by
  have hramp : ∀ c : ℝ, 0 < c →
      (∑ i, (out i * |W i|) * relu (c - relu (-G i / W i))) +
        (lW - ∑ i, (if W i < 0 then out i * |W i| else 0)) * c + 0 = relu (c - relu m) := by
    intro c hc
    have h1 := h c hc.le
    have h0 := h 0 le_rfl
    simp only [mul_zero, zero_add, add_zero] at h0
    rw [← max_ramp m c hc, h1, h0]
    have hinc : ∀ i, out i * relu (W i * c + G i) = out i * relu (G i) +
        ((out i * |W i|) * relu (c - relu (-G i / W i)) -
          (if W i < 0 then (out i * |W i|) * c else 0)) := by
      intro i
      have := gate_increment (out i) (W i) (G i) c hc
      linarith
    simp only [hinc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hif : (∑ i, (if W i < 0 then (out i * |W i|) * c else 0)) =
        (∑ i, (if W i < 0 then out i * |W i| else 0)) * c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    rw [hif]
    ring
  have hlm := ramp_level_matching (fun i => out i * |W i|) (fun i => relu (-G i / W i))
    (relu m) _ 0 hramp s hs
  have hf : Finset.univ.filter (fun i => relu (-G i / W i) = s) =
      Finset.univ.filter (fun i => -G i / W i = s) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro hr
      rcases le_total (-G i / W i) 0 with hn | hn
      · rw [relu_of_nonpos hn] at hr
        linarith
      · rwa [relu_of_nonneg hn] at hr
    · intro he
      rw [he, relu_of_nonneg hs.le]
  rw [hf] at hlm
  rw [hlm]
  congr 1
  apply propext
  constructor
  · intro hr
    rcases le_total m 0 with hn | hn
    · rw [relu_of_nonpos hn] at hr
      linarith
    · rwa [relu_of_nonneg hn] at hr
  · intro he
    rw [he, relu_of_nonneg hs.le]

/-- **The `c`-tail**: the gates without `relu c` sum to a function in the span of the
remaining data. -/
theorem residual_zero_slope_sum {ι : Type*} [Fintype ι] (out W G : ι → ℝ) (m B₀ lW : ℝ)
    (h : ∀ c : ℝ, 0 ≤ c → max m c = B₀ + lW * c + ∑ i, out i * relu (W i * c + G i)) :
    (∑ i in Finset.univ.filter (fun i => W i = 0), out i * relu (G i)) =
      -B₀ - ∑ i in Finset.univ.filter (fun i => 0 < W i), out i * G i := by
  obtain ⟨P, hP0, hP⟩ := Mixed65.eventually_sum_relu_affine out W G
  let c₁ := max P (|m| + 1)
  have hc₁ : P ≤ c₁ := le_max_left _ _
  have hm₁ : m ≤ c₁ := by
    have := le_abs_self m
    have := le_max_right P (|m| + 1)
    linarith
  have h1 := h c₁ (hP0.trans hc₁)
  have h2 := h (c₁ + 1) (by linarith)
  rw [max_eq_right hm₁, hP c₁ hc₁] at h1
  rw [max_eq_right (by linarith), hP (c₁ + 1) (by linarith)] at h2
  rw [Mixed65.sum_affineTail_eq_positive_zero] at h1 h2
  linear_combination c₁ * h2 - (c₁ + 1) * h1

end MaxCaterpillar.Fiber.WipSep66
