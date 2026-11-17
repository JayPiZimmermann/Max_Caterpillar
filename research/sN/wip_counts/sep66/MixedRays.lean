import research.sN.wip_counts.sep66.Level
import MaxCaterpillar.Fiber.Mixed65.CarrierForcing

/-! # Mixed residual systems: level matching on three sectors

For an arbitrary mixed residual identity (`Mixed65.ResidualSystem.Represents`), every gate
with `W i ≠ 0` gets four normalized ray values

  `mx₁ = -gate(1,0,0)/W`, `mx₂ = -gate(1,t,0)/W`, `mx₃ = -gate(0,t,0)/W`, `mx₆ = -gate(0,-t,0)/W`

and weight `mwt = out * |W|`. They satisfy `mx₁ + mx₃ = mx₂ + mx₆`, and the class conditions
on the sectors `S1`, `S2`, `S6` hold with target `(1, 1+t, t, -t)`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Mixed65

variable {ι : Type*} [Fintype ι]

lemma relu_zero' : relu (0:ℝ) = 0 := max_self 0

/-- The residual identity at a fixed invariant point, as a function of `c ≥ 0`. -/
lemma mixed_slice (d : ResidualSystem ι) (t : ℝ) (h : d.Represents t) (q b : ℝ) :
    ∀ c : ℝ, 0 ≤ c → max (max (q + b) b) c =
      d.base t q b 0 + d.lW * c + ∑ i, d.out i * relu (d.W i * c + d.gate t i q b 0) := by
  intro c hc
  have hh := h q b c
  rw [relu_of_nonneg hc] at hh
  rw [hh]
  have hbase : d.base t q b c = d.base t q b 0 + d.lW * c := by
    simp only [ResidualSystem.base, form, relu_of_nonneg hc, relu_zero']
    ring
  have hgate : ∀ i, d.gate t i q b c = d.W i * c + d.gate t i q b 0 := by
    intro i
    simp only [ResidualSystem.gate, form, relu_of_nonneg hc, relu_zero']
    ring
  rw [hbase]
  simp only [hgate]

/-- Level matching for a mixed residual identity at every invariant point. -/
theorem mixed_level (d : ResidualSystem ι) (t : ℝ) (h : d.Represents t) (q b s : ℝ)
    (hs : 0 < s) :
    (∑ i in Finset.univ.filter (fun i => -d.gate t i q b 0 / d.W i = s), d.out i * |d.W i|) =
      if max (q + b) b = s then 1 else 0 :=
  residual_level_matching d.out d.W (fun i => d.gate t i q b 0) _ _ _
    (mixed_slice d t h q b) s hs

/-- The gates with `W i = 0` of a mixed residual identity sum to a feature-linear function. -/
theorem mixed_zero_slope (d : ResidualSystem ι) (t : ℝ) (h : d.Represents t) (q b : ℝ) :
    (∑ i in Finset.univ.filter (fun i => d.W i = 0), d.out i * relu (d.gate t i q b 0)) =
      -d.base t q b 0 -
        ∑ i in Finset.univ.filter (fun i => 0 < d.W i), d.out i * d.gate t i q b 0 :=
  residual_zero_slope_sum d.out d.W (fun i => d.gate t i q b 0) _ _ _ (mixed_slice d t h q b)

/-! ## Ray values -/

noncomputable def mx₁ (d : ResidualSystem ι) (t : ℝ) (i : ι) : ℝ := -d.gate t i 1 0 0 / d.W i
noncomputable def mx₂ (d : ResidualSystem ι) (t : ℝ) (i : ι) : ℝ := -d.gate t i 1 t 0 / d.W i
noncomputable def mx₃ (d : ResidualSystem ι) (t : ℝ) (i : ι) : ℝ := -d.gate t i 0 t 0 / d.W i
noncomputable def mx₆ (d : ResidualSystem ι) (t : ℝ) (i : ι) : ℝ :=
  -d.gate t i 0 (-t) 0 / d.W i
noncomputable def mwt (d : ResidualSystem ι) (i : ι) : ℝ := d.out i * |d.W i|

lemma gate_e₁ (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    d.gate t i 1 0 0 = d.U i + t * d.T i := by
  simp only [ResidualSystem.gate, form, relu_zero', mul_one, sub_zero,
    relu_of_nonneg ht.le, relu_of_nonneg (zero_le_one' ℝ)]
  ring

lemma gate_e₂ (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    d.gate t i 1 t 0 = d.U i + t * d.V i := by
  simp only [ResidualSystem.gate, form, relu_zero', mul_one, sub_self,
    relu_of_nonneg ht.le, relu_of_nonneg (zero_le_one' ℝ)]
  ring

lemma gate_e₃ (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    d.gate t i 0 t 0 = t * d.V i := by
  simp only [ResidualSystem.gate, form, relu_zero', mul_zero, zero_sub,
    relu_of_nonneg ht.le, relu_of_nonpos (neg_nonpos.mpr ht.le)]
  ring

lemma gate_e₆ (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    d.gate t i 0 (-t) 0 = t * d.T i := by
  simp only [ResidualSystem.gate, form, relu_zero', mul_zero, zero_sub, neg_neg,
    relu_of_nonneg ht.le, relu_of_nonpos (neg_nonpos.mpr ht.le)]
  ring

lemma mixed_rel (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) :
    mx₁ d t i + mx₃ d t i = mx₂ d t i + mx₆ d t i := by
  simp only [mx₁, mx₂, mx₃, mx₆, gate_e₁ d t ht, gate_e₂ d t ht, gate_e₃ d t ht,
    gate_e₆ d t ht]
  ring

/-! ## Linearity on the three sectors -/

lemma gate_S1 (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) (l : ℝ) (hl : 0 < l) :
    d.gate t i (l + 1) t 0 = l * d.gate t i 1 0 0 + d.gate t i 1 t 0 := by
  rw [gate_e₁ d t ht, gate_e₂ d t ht]
  simp only [ResidualSystem.gate, form, relu_zero',
    relu_of_nonneg (by linarith : (0:ℝ) ≤ l + 1), relu_of_nonneg ht.le,
    relu_of_nonneg (by nlinarith : (0:ℝ) ≤ t * (l + 1) - t)]
  ring

lemma gate_S2 (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) (l : ℝ) (hl : 0 < l) :
    d.gate t i l (l * t + t) 0 = l * d.gate t i 1 t 0 + d.gate t i 0 t 0 := by
  rw [gate_e₂ d t ht, gate_e₃ d t ht]
  simp only [ResidualSystem.gate, form, relu_zero', relu_of_nonneg hl.le,
    relu_of_nonneg (by nlinarith : (0:ℝ) ≤ l * t + t),
    relu_of_nonpos (by nlinarith : t * l - (l * t + t) ≤ 0)]
  ring

lemma gate_S6 (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (i : ι) (l : ℝ) (hl : 0 < l) :
    d.gate t i 1 (-(l * t)) 0 = l * d.gate t i 0 (-t) 0 + d.gate t i 1 0 0 := by
  rw [gate_e₁ d t ht, gate_e₆ d t ht]
  simp only [ResidualSystem.gate, form, relu_zero', relu_of_nonneg (zero_le_one' ℝ),
    relu_of_nonpos (by nlinarith : -(l * t) ≤ 0),
    relu_of_nonneg (by nlinarith : (0:ℝ) ≤ t * 1 - -(l * t))]
  ring

/-! ## The three class conditions -/

theorem mixed_class1 (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (h : d.Represents t)
    (u v : ℝ) (huv : 0 < u ∨ 0 < v) :
    (∑ i in Finset.univ.filter (fun i => mx₁ d t i = u ∧ mx₂ d t i = v), mwt d i) =
      if u = 1 ∧ v = 1 + t then 1 else 0 := by
  apply pair_class_sum (mx₁ d t) (mx₂ d t) (mwt d) 1 (1 + t) _ u v huv
  intro l hl a ha
  have hlm := mixed_level d t h (l + 1) t a ha
  have hf : Finset.univ.filter (fun i => -d.gate t i (l + 1) t 0 / d.W i = a) =
      Finset.univ.filter (fun i => l * mx₁ d t i + mx₂ d t i = a) := by
    apply Finset.filter_congr
    intro i _
    rw [gate_S1 d t ht i l hl, mx₁, mx₂]
    constructor <;> intro hh <;> rw [← hh] <;> ring
  rw [hf] at hlm
  rw [show max (l + 1 + t) t = l * 1 + (1 + t) by
    rw [max_eq_left (by linarith)]; ring] at hlm
  exact hlm

theorem mixed_class2 (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (h : d.Represents t)
    (u v : ℝ) (huv : 0 < u ∨ 0 < v) :
    (∑ i in Finset.univ.filter (fun i => mx₂ d t i = u ∧ mx₃ d t i = v), mwt d i) =
      if u = 1 + t ∧ v = t then 1 else 0 := by
  apply pair_class_sum (mx₂ d t) (mx₃ d t) (mwt d) (1 + t) t _ u v huv
  intro l hl a ha
  have hlm := mixed_level d t h l (l * t + t) a ha
  have hf : Finset.univ.filter (fun i => -d.gate t i l (l * t + t) 0 / d.W i = a) =
      Finset.univ.filter (fun i => l * mx₂ d t i + mx₃ d t i = a) := by
    apply Finset.filter_congr
    intro i _
    rw [gate_S2 d t ht i l hl, mx₂, mx₃]
    constructor <;> intro hh <;> rw [← hh] <;> ring
  rw [hf] at hlm
  rw [show max (l + (l * t + t)) (l * t + t) = l * (1 + t) + t by
    rw [max_eq_left (by linarith)]; ring] at hlm
  exact hlm

theorem mixed_class6 (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (h : d.Represents t)
    (u v : ℝ) (huv : 0 < u ∨ 0 < v) :
    (∑ i in Finset.univ.filter (fun i => mx₆ d t i = u ∧ mx₁ d t i = v), mwt d i) =
      if u = -t ∧ v = 1 then 1 else 0 := by
  apply pair_class_sum (mx₆ d t) (mx₁ d t) (mwt d) (-t) 1 _ u v huv
  intro l hl a ha
  have hlm := mixed_level d t h 1 (-(l * t)) a ha
  have hf : Finset.univ.filter (fun i => -d.gate t i 1 (-(l * t)) 0 / d.W i = a) =
      Finset.univ.filter (fun i => l * mx₆ d t i + mx₁ d t i = a) := by
    apply Finset.filter_congr
    intro i _
    rw [gate_S6 d t ht i l hl, mx₆, mx₁]
    constructor <;> intro hh <;> rw [← hh] <;> ring
  rw [hf] at hlm
  rw [show max (1 + -(l * t)) (-(l * t)) = l * -t + 1 by
    rw [max_eq_left (by linarith)]; ring] at hlm
  exact hlm

end MaxCaterpillar.Fiber.WipSep66
