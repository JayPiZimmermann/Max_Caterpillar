import MaxCaterpillar.Exponential.Basic

open BigOperators
namespace MaxCaterpillar.Exponential
noncomputable section

variable {N : ℕ} {S : Finset (Fin N)} {r : ℕ} {x : Point N} {t z : ℝ}

private theorem relu_sub_anti {a y z : ℝ} (h : y ≤ z) :
    relu (a - z) ≤ relu (a - y) := by
  unfold relu
  exact max_le_max_left 0 (sub_le_sub_left h a)

private theorem cost_anti {y z : ℝ} (h : y ≤ z) :
    cost S r x z ≤ cost S r x y := by
  unfold cost
  have hs := Finset.sum_le_sum (s := S) fun i _ => relu_sub_anti (a := x i) h
  have hr : (0 : ℝ) ≤ r := by positivity
  nlinarith

private theorem cost_strict_anti {y z : ℝ} (hr : 0 < r) (h : y < z) :
    cost S r x z < cost S r x y := by
  unfold cost
  have hs := Finset.sum_le_sum (s := S) fun i _ => relu_sub_anti (a := x i) h.le
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  nlinarith

private theorem exists_cost_eq (hs : S.Nonempty ∨ 0 < r) :
    ∃ z, cost S r x z = budget r t := by
  let B : ℝ := (∑ i in S, |x i|) + |budget r t| + 1
  have hB : 0 < B := by
    dsimp [B]
    have hsum : 0 ≤ ∑ i in S, |x i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg (x i)
    linarith [abs_nonneg (budget r t)]
  have hxiB : ∀ i ∈ S, x i ≤ B := by
    intro i hi
    have hsingle : |x i| ≤ ∑ j in S, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) hi
    have := le_abs_self (x i)
    dsimp [B]
    linarith [abs_nonneg (budget r t)]
  have hnegBxi : ∀ i ∈ S, -B ≤ x i := by
    intro i hi
    have hsingle : |x i| ≤ ∑ j in S, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) hi
    calc
      -B ≤ -|x i| := by
        dsimp [B]
        linarith [abs_nonneg (budget r t)]
      _ ≤ x i := neg_abs_le_self _
  have hright : cost S r x B ≤ budget r t := by
    have hz : (∑ i in S, relu (x i - B)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [show relu (x i - B) = 0 by unfold relu; rw [max_eq_left (by linarith [hxiB i hi])]]
    rw [cost, hz, zero_sub]
    by_cases hr0 : r = 0
    · subst r
      simp only [Nat.cast_zero, zero_mul, neg_zero]
      unfold budget relu
      exact le_max_left _ _
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
      have hbudget : -B ≤ budget r t := by
        have hbabs : |budget r t| ≤ B := by
          dsimp [B]
          have hsum : 0 ≤ ∑ i in S, |x i| :=
            Finset.sum_nonneg fun i _ => abs_nonneg (x i)
          linarith
        exact (neg_le_neg hbabs).trans (neg_abs_le_self _)
      nlinarith
  have hleft : budget r t ≤ cost S r x (-B) := by
    have hre : ∀ i ∈ S, relu (x i - -B) = x i + B := by
      intro i hi
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr (hnegBxi i hi))]
      ring
    rw [cost]
    have hsumrewrite : (∑ i in S, relu (x i - -B)) = ∑ i in S, (x i + B) :=
      Finset.sum_congr rfl hre
    rw [hsumrewrite]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hrewrite :
        (∑ i in S, x i) + (S.card : ℝ) * B - (r : ℝ) * -B =
          (∑ i in S, x i) + ((S.card : ℝ) + r) * B := by ring
    rw [hrewrite]
    have habs := Finset.abs_sum_le_sum_abs x S
    have hsum : -(∑ i in S, |x i|) ≤ ∑ i in S, x i := by
      have := neg_abs_le_self (∑ i in S, x i)
      linarith
    have hcard : (1 : ℝ) ≤ S.card + r := by
      rcases hs with hS | hr
      · exact_mod_cast Nat.succ_le_iff.mpr (Nat.add_pos_left hS.card_pos r)
      · exact_mod_cast Nat.succ_le_iff.mpr (Nat.add_pos_right S.card hr)
    have hbud := le_abs_self (budget r t)
    have hmul : B ≤ ((S.card : ℝ) + r) * B := by
      simpa using mul_le_mul_of_nonneg_right hcard hB.le
    have hbase : budget r t ≤ (∑ i in S, x i) + B := by
      dsimp [B]
      linarith
    exact hbase.trans (add_le_add_left hmul _)
  have hcontinuous : Continuous (fun z : ℝ => cost S r x z) := by
    unfold cost relu
    exact (continuous_finset_sum S fun i _ =>
      continuous_const.max (continuous_const.sub continuous_id)).sub
        (continuous_const.mul continuous_id)
  have hbetween : budget r t ∈ Set.Icc (cost S r x B) (cost S r x (-B)) :=
    ⟨hright, hleft⟩
  obtain ⟨z, hz⟩ := intermediate_value_univ B (-B) hcontinuous hbetween
  exact ⟨z, hz⟩

theorem level_spec (hs : S.Nonempty ∨ 0 < r) :
    cost S r x (level S r x t) = budget r t := by
  exact Classical.epsilon_spec (exists_cost_eq (S := S) (r := r) (x := x) (t := t) hs)

theorem level_eq (hr : 0 < r) (hz : cost S r x z = t) :
    level S r x t = z := by
  have hs := level_spec (S := S) (r := r) (x := x) (t := t) (Or.inr hr)
  rw [budget, if_neg (Nat.ne_of_gt hr)] at hs
  rcases lt_trichotomy (level S r x t) z with h | h | h
  · have := cost_strict_anti (S := S) (x := x) hr h
    linarith
  · exact h
  · have := cost_strict_anti (S := S) (x := x) hr h
    linarith

theorem cost_mono {y : ℝ} (h : y ≤ z) : cost S r x z ≤ cost S r x y :=
  cost_anti h

private theorem relu_eq_of_cost_eq_zero_rate {y z : ℝ} {i : Fin N}
    (hi : i ∈ S) (h : cost S 0 x y = cost S 0 x z) :
    relu (x i - y) = relu (x i - z) := by
  rcases le_total y z with hyz | hzy
  · have hi' := relu_sub_anti (a := x i) hyz
    rw [cost, Nat.cast_zero, zero_mul, sub_zero, cost, Nat.cast_zero, zero_mul,
      sub_zero] at h
    have hsy := Finset.sum_erase_add S (fun j => relu (x j - y)) hi
    have hsz := Finset.sum_erase_add S (fun j => relu (x j - z)) hi
    have hrest' := Finset.sum_le_sum (s := S.erase i) fun j _ =>
      relu_sub_anti (a := x j) hyz
    linarith
  · have hi' := relu_sub_anti (a := x i) hzy
    rw [cost, Nat.cast_zero, zero_mul, sub_zero, cost, Nat.cast_zero, zero_mul,
      sub_zero] at h
    have hsy := Finset.sum_erase_add S (fun j => relu (x j - y)) hi
    have hsz := Finset.sum_erase_add S (fun j => relu (x j - z)) hi
    have hrest' := Finset.sum_le_sum (s := S.erase i) fun j _ =>
      relu_sub_anti (a := x j) hzy
    linarith

theorem excess_eq {i : Fin N} (hi : i ∈ S) (hz : cost S r x z = t) :
    relu (x i - level S r x t) = relu (x i - z) := by
  by_cases hr : r = 0
  · subst r
    have ht : 0 ≤ t := by
      rw [← hz, cost, Nat.cast_zero, zero_mul, sub_zero]
      exact Finset.sum_nonneg fun i _ => le_max_left _ _
    have hs := level_spec (S := S) (r := 0) (x := x) (t := t)
      (Or.inl ⟨i, hi⟩)
    rw [budget, if_pos rfl, show relu t = t by unfold relu; rw [max_eq_right ht]] at hs
    exact relu_eq_of_cost_eq_zero_rate hi (hs.trans hz.symm)
  · rw [level_eq (S := S) (x := x) (Nat.pos_of_ne_zero hr) hz]

theorem excess_zero {i : Fin N} (hi : i ∈ S) (ht : t ≤ cost S r x (x i)) :
    relu (x i - level S r x t) = 0 := by
  have hs := level_spec (S := S) (r := r) (x := x) (t := t)
    (Or.inl ⟨i, hi⟩)
  by_contra hn
  have hlevel : level S r x t < x i := by
    have hp : 0 < relu (x i - level S r x t) :=
      lt_of_le_of_ne (le_max_left _ _) (Ne.symm hn)
    by_contra h
    rw [show relu (x i - level S r x t) = 0 by
      unfold relu; rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]] at hp
    exact (lt_irrefl 0 hp)
  have hstrict : cost S r x (x i) < cost S r x (level S r x t) := by
    unfold cost
    have hi0 : relu (x i - x i) = 0 := by unfold relu; simp
    have hil : relu (x i - level S r x t) = x i - level S r x t := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hlevel.le)]
    have hsi := Finset.sum_erase_add S (fun j => relu (x j - x i)) hi
    have hsl := Finset.sum_erase_add S
      (fun j => relu (x j - level S r x t)) hi
    have hrest' := Finset.sum_le_sum (s := S.erase i) fun j _ =>
      relu_sub_anti (a := x j) hlevel.le
    simp only [hi0] at hsi
    simp only [hil] at hsl
    have hr0 : (0 : ℝ) ≤ r := by positivity
    nlinarith
  by_cases hr : r = 0
  · subst r
    rw [budget, if_pos rfl] at hs
    have hcost : 0 ≤ cost S 0 x (x i) := by
      unfold cost
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact Finset.sum_nonneg fun j _ => le_max_left _ _
    by_cases htt : t ≤ 0
    · rw [show relu t = 0 by unfold relu; rw [max_eq_left htt]] at hs
      linarith
    · rw [show relu t = t by unfold relu; rw [max_eq_right (le_of_not_ge htt)]] at hs
      linarith
  · rw [budget, if_neg hr] at hs
    linarith

end
end MaxCaterpillar.Exponential
