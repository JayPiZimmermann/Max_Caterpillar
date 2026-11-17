import MaxCaterpillar.Fiber.PositiveKink
import Mathlib.Data.Set.Intervals.Infinite

/-! # Two analytic tools for level matching

* `ramp_level_matching` : if finitely many ramps `c ↦ relu (c - a i)` plus an affine function
  agree with one ramp `relu (c - a₀)` on the open half-line `c > 0`, then at every positive
  level `s` the weights of the ramps with corner `s` add up to `1` or `0`, according to whether
  `a₀ = s`.
* `pair_class_sum` : if finitely many linear functions `l ↦ l * x i + y i` satisfy level
  matching against `l ↦ l * r + r'` for all `l > 0`, then the weights of every class of equal
  coefficient pairs with a positive entry add up to `1` (the target pair) or `0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators Filter Topology MaxCaterpillar.Frontier

/-- Second difference of a ramp at a point `s`, with step `ε` small compared with the distance
from `s` to the corner `b` (if the corner is not `s`). -/
lemma ramp_second_diff (s ε b : ℝ) (hε : 0 < ε) (hb : b ≠ s → |ε * 1| ≤ |s - b|) :
    relu (s + ε - b) + relu (s - ε - b) - 2 * relu (s - b) = if b = s then ε else 0 := by
  split_ifs with hbs
  · subst hbs
    rw [show b + ε - b = ε by ring, show b - ε - b = -ε by ring, sub_self,
      relu_of_nonneg hε.le, relu_of_nonpos (by linarith), relu_of_nonneg le_rfl]
    ring
  · have hu : |ε| ≤ |s - b| := by simpa only [mul_one] using hb hbs
    have h := relu_midpoint_eq_zero (s - b) ε hu
    rw [show s + ε - b = (s - b) + ε by ring, show s - ε - b = (s - b) - ε by ring]
    exact h

/-- Level matching for finitely many ramps on the open half-line. -/
theorem ramp_level_matching {ι : Type*} [Fintype ι]
    (e a : ι → ℝ) (a₀ w γ : ℝ)
    (h : ∀ c : ℝ, 0 < c → (∑ i, e i * relu (c - a i)) + w * c + γ = relu (c - a₀))
    (s : ℝ) (hs : 0 < s) :
    (∑ i in Finset.univ.filter (fun i => a i = s), e i) = if a₀ = s then 1 else 0 := by
  classical
  have hsmall : ∀ i, ∀ᶠ ε in 𝓝[>] (0:ℝ), a i ≠ s → |ε * 1| ≤ |s - a i| := by
    intro i
    by_cases hi : a i = s
    · exact Filter.eventually_of_forall (fun _ hh => (hh hi).elim)
    · filter_upwards [eventually_small 1 (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hi)))]
        with ε hε
      intro _
      exact hε.le
  have hsmall0 : ∀ᶠ ε in 𝓝[>] (0:ℝ), a₀ ≠ s → |ε * 1| ≤ |s - a₀| := by
    by_cases hi : a₀ = s
    · exact Filter.eventually_of_forall (fun _ hh => (hh hi).elim)
    · filter_upwards [eventually_small 1 (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hi)))]
        with ε hε
      intro _
      exact hε.le
  have hall := ((Filter.eventually_all.mpr hsmall).and hsmall0).and
    (Ioo_mem_nhdsWithin_Ioi (show (0:ℝ) ∈ Set.Ico 0 s from ⟨le_rfl, hs⟩))
  obtain ⟨ε, ⟨hεi, hε0⟩, hεpos, hεs⟩ := hall.exists
  have hp := h (s + ε) (by linarith)
  have hm := h (s - ε) (by linarith)
  have h0 := h s hs
  have hsum : (∑ i, e i * (if a i = s then ε else 0)) =
      (∑ i, e i * relu (s + ε - a i)) + (∑ i, e i * relu (s - ε - a i)) -
        2 * ∑ i, e i * relu (s - a i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ramp_second_diff s ε (a i) hεpos (hεi i)]
    ring
  have hzero : (if a₀ = s then ε else 0) =
      relu (s + ε - a₀) + relu (s - ε - a₀) - 2 * relu (s - a₀) :=
    (ramp_second_diff s ε a₀ hεpos hε0).symm
  have key : (∑ i, e i * (if a i = s then ε else 0)) = if a₀ = s then ε else 0 := by
    rw [hsum, hzero]
    linear_combination hp + hm - 2 * h0
  have hfilt : (∑ i, e i * (if a i = s then ε else 0)) =
      ε * ∑ i in Finset.univ.filter (fun i => a i = s), e i := by
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hfilt] at key
  split_ifs at key ⊢ with ha
  · have := mul_left_cancel₀ hεpos.ne' (key.trans (mul_one ε).symm)
    exact this
  · have := mul_left_cancel₀ hεpos.ne' (key.trans (mul_zero ε).symm)
    exact this

/-- The class sums of coefficient pairs, from level matching along one open sector. -/
theorem pair_class_sum {ι : Type*} [Fintype ι] (x y e : ι → ℝ) (r r' : ℝ)
    (h : ∀ l : ℝ, 0 < l → ∀ a : ℝ, 0 < a →
      (∑ i in Finset.univ.filter (fun i => l * x i + y i = a), e i) =
        if l * r + r' = a then 1 else 0)
    (u v : ℝ) (huv : 0 < u ∨ 0 < v) :
    (∑ i in Finset.univ.filter (fun i => x i = u ∧ y i = v), e i) =
      if u = r ∧ v = r' then 1 else 0 := by
  classical
  -- the set of admissible parameters is infinite
  have hG : {l : ℝ | 0 < l ∧ 0 < l * u + v}.Infinite := by
    rcases huv with hu | hv
    · apply Set.Infinite.mono _ (Set.Ioi_infinite ((|v| + 1) / u))
      intro l hl
      have hl' : (|v| + 1) / u < l := hl
      have hpos : 0 < (|v| + 1) / u := div_pos (by positivity) hu
      have hlu : |v| + 1 < l * u := by
        rwa [div_lt_iff hu] at hl'
      refine ⟨lt_trans hpos hl', ?_⟩
      have := neg_abs_le_self v
      linarith
    · apply Set.Infinite.mono _ (Set.Ioo_infinite (show (0:ℝ) < v / (|u| + 1) from
        div_pos hv (by positivity)))
      intro l hl
      obtain ⟨hl0, hl1⟩ := hl
      refine ⟨hl0, ?_⟩
      have hden : 0 < |u| + 1 := by positivity
      have hlu : l * (|u| + 1) < v := by rwa [lt_div_iff hden] at hl1
      have h1 : -(l * |u|) ≤ l * u := by
        have := neg_abs_le_self u
        nlinarith [hl0.le]
      nlinarith
  -- the finitely many forbidden parameters
  let bad : Finset ℝ := (Finset.univ.image (fun i => (v - y i) / (x i - u))) ∪
    {(v - r') / (r - u)}
  obtain ⟨l, ⟨hl0, hlpos⟩, hlbad⟩ := hG.exists_not_mem_finset bad
  have hclass : ∀ i, (l * x i + y i = l * u + v) ↔ (x i = u ∧ y i = v) := by
    intro i
    constructor
    · intro he
      by_cases hx : x i = u
      · refine ⟨hx, ?_⟩
        rw [hx] at he
        linarith
      · exfalso
        apply hlbad
        apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨i, Finset.mem_univ _, ?_⟩
        have hne : x i - u ≠ 0 := sub_ne_zero.mpr hx
        field_simp
        linarith
    · rintro ⟨hx, hy⟩
      rw [hx, hy]
  have htarget : (l * r + r' = l * u + v) ↔ (u = r ∧ v = r') := by
    constructor
    · intro he
      by_cases hx : r = u
      · refine ⟨hx.symm, ?_⟩
        rw [hx] at he
        linarith
      · exfalso
        apply hlbad
        apply Finset.mem_union_right
        apply Finset.mem_singleton.mpr
        have hne : r - u ≠ 0 := sub_ne_zero.mpr hx
        field_simp
        linarith
    · rintro ⟨hx, hy⟩
      rw [hx, hy]
  have hh := h l hl0 (l * u + v) hlpos
  have hf : Finset.univ.filter (fun i => l * x i + y i = l * u + v) =
      Finset.univ.filter (fun i => x i = u ∧ y i = v) := by
    apply Finset.filter_congr
    intro i _
    exact hclass i
  rw [hf] at hh
  rw [hh]
  by_cases ht : u = r ∧ v = r'
  · rw [if_pos (htarget.mpr ht), if_pos ht]
  · rw [if_neg (fun hh => ht (htarget.mp hh)), if_neg ht]

end MaxCaterpillar.Fiber.WipSep66
