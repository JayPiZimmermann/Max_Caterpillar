import research.sN.wip_counts.sep66.MixedRays
import MaxCaterpillar.Fiber.Mixed65.Blowup

/-! # Coefficient divergence for mixed residual identities with any number of gates

`any_gate_coefficient_bound`: every exact mixed residual identity at parameter `t > 0`, with an
arbitrary finite set of gates, has effective coefficient sum at least `1/t`. This generalizes the
library's `ResidualSystem.three_gate_coefficient_bound` (exactly three gates).

Proof. Consider the gates with ray values `mx₁ - mx₆ = 1` (normalized `U/W = -1`); for them also
`mx₂ - mx₃ = 1`. Their classes on the sector `S6` are indexed by `mx₆`, and on the sector `S2` by
`mx₃`, and no other gate shares these classes. By level matching (`mixed_class6`,
`mixed_class2`) every `S6` class with `mx₆ > -1` has weight `0`, and every `S2` class with
`mx₃ > -1` has weight `[mx₃ = t]`. Summing the weights of these gates in both ways, the gates with
`mx₆ ≤ -1` or `mx₃ ≤ -1` carry total absolute weight at least `1`; each of them has
`|T/W| ≥ 1/t` or `|V/W| ≥ 1/t`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Mixed65

variable {ι : Type*} [Fintype ι]

/-- The gates with normalized `U/W = -1`, read through ray values. -/
noncomputable def unitGates (d : ResidualSystem ι) (t : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => mx₁ d t i - mx₆ d t i = 1)

theorem mem_unitGates (d : ResidualSystem ι) (t : ℝ) (i : ι) :
    i ∈ unitGates d t ↔ mx₁ d t i - mx₆ d t i = 1 := by
  simp only [unitGates, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A ray value at most `-1` forces a large coefficient relative to the `c` coefficient. -/
theorem abs_mwt_le_of_ray (d : ResidualSystem ι) (i : ι) (t X : ℝ) (ht : 0 < t)
    (hX : -(t * X) / d.W i ≤ -1) : |mwt d i| ≤ t * |d.out i * X| := by
  have hm : |mwt d i| = |d.out i| * |d.W i| := by
    rw [mwt, abs_mul, abs_abs]
  rw [hm, abs_mul]
  by_cases hW : d.W i = 0
  · rw [hW, abs_zero, mul_zero]
    positivity
  · have hWpos : 0 < |d.W i| := abs_pos.mpr hW
    have h1 : 1 ≤ (t * X) / d.W i := by
      have e : -(t * X) / d.W i = -((t * X) / d.W i) := neg_div _ _
      rw [e] at hX
      linarith
    have h2 : 1 ≤ |t * X| / |d.W i| := by
      rw [← abs_div]
      exact h1.trans (le_abs_self _)
    have h3 : |d.W i| ≤ t * |X| := by
      have := (one_le_div hWpos).mp h2
      rwa [abs_mul, abs_of_pos ht] at this
    calc |d.out i| * |d.W i| ≤ |d.out i| * (t * |X|) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = t * (|d.out i| * |X|) := by ring

/-- `S6` classes of unit gates above `-1` carry no weight. -/
theorem unitGates_S6_sum (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (h : d.Represents t) :
    (∑ i in (unitGates d t).filter (fun i => -1 < mx₆ d t i), mwt d i) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := ((unitGates d t).filter (fun i => -1 < mx₆ d t i)).image (mx₆ d t))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have hi' : -1 < mx₆ d t i := (Finset.mem_filter.mp hi).2
  have hf : ((unitGates d t).filter (fun i => -1 < mx₆ d t i)).filter
      (fun j => mx₆ d t j = mx₆ d t i) =
      Finset.univ.filter (fun j => mx₆ d t j = mx₆ d t i ∧ mx₁ d t j = mx₆ d t i + 1) := by
    ext j
    simp only [Finset.mem_filter, mem_unitGates, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h3, by linarith⟩
    · rintro ⟨h3, h1⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [hf, mixed_class6 d t ht h _ _ (Or.inr (by linarith)), if_neg]
  rintro ⟨h6, h1⟩
  linarith

/-- `S2` classes of unit gates above `-1` carry total weight one (the carrier class). -/
theorem unitGates_S2_sum (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t) (h : d.Represents t) :
    (∑ i in (unitGates d t).filter (fun i => -1 < mx₃ d t i), mwt d i) = 1 := by
  have hrel : ∀ j, j ∈ unitGates d t ↔ mx₂ d t j - mx₃ d t j = 1 := by
    intro j
    rw [mem_unitGates]
    have := mixed_rel d t ht j
    constructor <;> intro hh <;> linarith
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := ((unitGates d t).filter (fun i => -1 < mx₃ d t i)).image (mx₃ d t))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ a ∈ ((unitGates d t).filter (fun i => -1 < mx₃ d t i)).image (mx₃ d t),
      (∑ j in ((unitGates d t).filter (fun i => -1 < mx₃ d t i)).filter
        (fun j => mx₃ d t j = a), mwt d j) = if a = t then 1 else 0 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hi' : -1 < mx₃ d t i := (Finset.mem_filter.mp hi).2
    have hf : ((unitGates d t).filter (fun i => -1 < mx₃ d t i)).filter
        (fun j => mx₃ d t j = mx₃ d t i) =
        Finset.univ.filter (fun j => mx₂ d t j = mx₃ d t i + 1 ∧ mx₃ d t j = mx₃ d t i) := by
      ext j
      simp only [Finset.mem_filter, hrel, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨by linarith, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [hf, mixed_class2 d t ht h _ _ (Or.inl (by linarith))]
    by_cases hit : mx₃ d t i = t
    · rw [if_pos ⟨by rw [hit]; ring, hit⟩, if_pos hit]
    · rw [if_neg (fun hh => hit hh.2), if_neg hit]
  rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq']
  -- the carrier class is nonempty
  have hcar := mixed_class2 d t ht h (1 + t) t (Or.inl (by linarith))
  rw [if_pos ⟨rfl, rfl⟩] at hcar
  have hne : (∑ i in Finset.univ.filter (fun i => mx₂ d t i = 1 + t ∧ mx₃ d t i = t),
      mwt d i) ≠ 0 := by
    rw [hcar]
    exact one_ne_zero
  obtain ⟨j, hj, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hj' := (Finset.mem_filter.mp hj).2
  have hjS : j ∈ unitGates d t := by
    rw [hrel, hj'.1, hj'.2]
    ring
  rw [if_pos]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjS, by rw [hj'.2]; linarith⟩, hj'.2⟩

/-- **Coefficient divergence for every exact mixed residual identity, any number of gates.** -/
theorem any_gate_coefficient_bound (d : ResidualSystem ι) (t : ℝ) (ht : 0 < t)
    (h : d.Represents t) : 1 ≤ t * d.coefficientSize := by
  have hsplit6 := Finset.sum_filter_add_sum_filter_not (unitGates d t)
    (fun i => -1 < mx₆ d t i) (mwt d)
  have hsplit3 := Finset.sum_filter_add_sum_filter_not (unitGates d t)
    (fun i => -1 < mx₃ d t i) (mwt d)
  rw [unitGates_S6_sum d t ht h] at hsplit6
  rw [unitGates_S2_sum d t ht h] at hsplit3
  have hA : (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i), |mwt d i|) ≤
      t * ∑ i, |d.out i * d.T i| := by
    rw [Finset.mul_sum]
    calc (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i), |mwt d i|)
        ≤ ∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i),
            t * |d.out i * d.T i| := by
          apply Finset.sum_le_sum
          intro i hi
          have hle : mx₆ d t i ≤ -1 := le_of_not_lt (Finset.mem_filter.mp hi).2
          rw [mx₆, gate_e₆ d t ht] at hle
          exact abs_mwt_le_of_ray d i t (d.T i) ht hle
      _ ≤ ∑ i, t * |d.out i * d.T i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg ht.le (abs_nonneg _))
  have hB : (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i), |mwt d i|) ≤
      t * ∑ i, |d.out i * d.V i| := by
    rw [Finset.mul_sum]
    calc (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i), |mwt d i|)
        ≤ ∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i),
            t * |d.out i * d.V i| := by
          apply Finset.sum_le_sum
          intro i hi
          have hle : mx₃ d t i ≤ -1 := le_of_not_lt (Finset.mem_filter.mp hi).2
          rw [mx₃, gate_e₃ d t ht] at hle
          exact abs_mwt_le_of_ray d i t (d.V i) ht hle
      _ ≤ ∑ i, t * |d.out i * d.V i| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg ht.le (abs_nonneg _))
  have hAabs := Finset.abs_sum_le_sum_abs (mwt d)
    ((unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i))
  have hBabs := Finset.abs_sum_le_sum_abs (mwt d)
    ((unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i))
  have hsize : (∑ i, |d.out i * d.T i|) + (∑ i, |d.out i * d.V i|) ≤ d.coefficientSize := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith [abs_nonneg (d.out i * d.U i), abs_nonneg (d.out i * d.W i)]
  have h5 : t * (∑ i, |d.out i * d.T i|) + t * (∑ i, |d.out i * d.V i|) ≤
      t * d.coefficientSize := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsize ht.le
  have h1 : (1 : ℝ) ≤
      |∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i), mwt d i| +
        |∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i), mwt d i| := by
    have hdiff : (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i), mwt d i) -
        (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i), mwt d i) = 1 := by
      linarith
    calc (1 : ℝ) = (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i), mwt d i) -
          (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i), mwt d i) := hdiff.symm
      _ ≤ |(∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₆ d t i), mwt d i) -
          (∑ i in (unitGates d t).filter (fun i => ¬ -1 < mx₃ d t i), mwt d i)| :=
          le_abs_self _
      _ ≤ _ := abs_sub _ _
  linarith

#print axioms any_gate_coefficient_bound

end MaxCaterpillar.Fiber.WipSep66
