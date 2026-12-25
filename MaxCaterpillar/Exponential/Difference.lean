import MaxCaterpillar.Exponential.Water

namespace MaxCaterpillar.Exponential
noncomputable section
/-!
# Comparing two excesses

Suppose the first coordinate is at least the second. If the water level
is above the second coordinate, deleting it leaves all excesses unchanged.
Below it, replacing the first coordinate by the second changes the amount
needed by their difference. This gives a pair of smaller problems with
shifts expressible by the first hidden layer.

The second identity compares an ordinary coordinate with a fixed position.
It either removes the coordinate or decreases the rate by one.
-/

open BigOperators

variable {N : ℕ}

private theorem relu_mono {a b : ℝ} (h : a ≤ b) : relu a ≤ relu b := by
  unfold relu
  exact max_le_max_left _ h

private theorem cost_erase {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (r : ℕ) (x : Point N) (z : ℝ) :
    cost (S.erase i) r x z = cost S r x z - relu (x i - z) := by
  unfold cost
  rw [← Finset.sum_erase_add S (fun k => relu (x k - z)) hi]
  ring

private theorem cost_rate_succ (S : Finset (Fin N)) (r : ℕ)
    (x : Point N) (z : ℝ) :
    cost S r x z = cost S (r + 1) x z + z := by
  unfold cost
  push_cast
  ring

private theorem cost_strict_of_pos {S : Finset (Fin N)} {x : Point N}
    {y z : ℝ} (hyz : y < z) (hz : 0 < cost S 0 x z) :
    cost S 0 x z < cost S 0 x y := by
  unfold cost at hz ⊢
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hz ⊢
  have hk : ∃ k ∈ S, 0 < relu (x k - z) :=
    Finset.exists_lt_of_sum_lt (by simpa using hz)
  apply Finset.sum_lt_sum
  · intro k _hkS
    exact relu_mono (by linarith)
  · obtain ⟨k, hkS, hk⟩ := hk
    refine ⟨k, hkS, ?_⟩
    have hkz : z < x k := by
      unfold relu at hk
      by_contra h
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))] at hk
      linarith
    rw [show relu (x k - z) = x k - z by
      unfold relu; rw [max_eq_right (sub_nonneg.mpr hkz.le)]]
    rw [show relu (x k - y) = x k - y by
      unfold relu; rw [max_eq_right (sub_nonneg.mpr (hyz.trans hkz).le)]]
    linarith

private theorem cost_zero_unique {S : Finset (Fin N)} {x : Point N}
    {t y z : ℝ} (ht : 0 < t)
    (hy : cost S 0 x y = t) (hz : cost S 0 x z = t) : y = z := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := cost_strict_of_pos h (hz.symm ▸ ht)
    linarith
  · have hs := cost_strict_of_pos h (hy.symm ▸ ht)
    linarith

private theorem level_eq_zero {S : Finset (Fin N)} {x : Point N}
    {t z : ℝ} (hS : S.Nonempty) (ht : 0 < t)
    (hz : cost S 0 x z = t) : level S 0 x t = z := by
  apply cost_zero_unique ht
  · have hs := level_spec (S := S) (r := 0) (x := x) (t := t) (Or.inl hS)
    simpa [budget, relu, max_eq_right ht.le] using hs
  · exact hz

private theorem difference_pos_of_le {S : Finset (Fin N)} {i j : Fin N}
    {r : ℕ} {x : Point N} {t : ℝ} (hr : 0 < r)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hji : x j ≤ x i) :
    relu (x i - level S r x t) - relu (x j - level S r x t) =
      relu (x i - level (S.erase j) r x (t - relu (x j - x i))) -
        relu (x j - level (S.erase i) r x (t - relu (x i - x j))) := by
  have hij : relu (x j - x i) = 0 := by
    unfold relu
    rw [max_eq_left (sub_nonpos.mpr hji)]
  have hji' : relu (x i - x j) = x i - x j := by
    unfold relu
    rw [max_eq_right (sub_nonneg.mpr hji)]
  let w := level S r x t
  have hw : cost S r x w = t := by
    have hs := level_spec (S := S) (r := r) (x := x) (t := t) (Or.inr hr)
    simpa [w, budget, Nat.ne_of_gt hr] using hs
  by_cases hjw : x j ≤ w
  · have hrej : relu (x j - w) = 0 := by
      unfold relu
      rw [max_eq_left (sub_nonpos.mpr hjw)]
    have hdj : cost (S.erase j) r x w = t := by
      rw [cost_erase hj, hw, hrej]
      ring
    have hlj : level (S.erase j) r x t = w := level_eq hr hdj
    have hm := cost_mono (S := S) (r := r) (x := x) hjw
    have hbound : t - (x i - x j) ≤ cost (S.erase i) r x (x j) := by
      rw [cost_erase hi, hji']
      linarith
    have hz := excess_zero (S := S.erase i) (r := r) (x := x)
      (t := t - (x i - x j)) (Finset.mem_erase.mpr ⟨hne.symm, hj⟩) hbound
    change relu (x i - w) - relu (x j - w) = _
    rw [hrej, hij, hji']
    simp only [sub_zero]
    rw [hlj, hz]
    ring
  · have hwj : w < x j := lt_of_not_ge hjw
    have hrei : relu (x i - w) = x i - w := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr (hwj.trans_le hji).le)]
    have hrej : relu (x j - w) = x j - w := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hwj.le)]
    let z := level (S.erase j) r x t
    have hz : cost (S.erase j) r x z = t := by
      have hs := level_spec (S := S.erase j) (r := r) (x := x) (t := t)
        (Or.inr hr)
      simpa [z, budget, Nat.ne_of_gt hr] using hs
    have hzw : z < w := by
      by_contra hn
      have hm := cost_mono (S := S.erase j) (r := r) (x := x)
        (le_of_not_gt hn)
      rw [hz, cost_erase hj, hw, hrej] at hm
      linarith
    have hzj : z < x j := hzw.trans hwj
    have hzi : z < x i := hzj.trans_le hji
    have hrezi : relu (x i - z) = x i - z := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hzi.le)]
    have hrezj : relu (x j - z) = x j - z := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hzj.le)]
    have hdi : cost (S.erase i) r x z = t - (x i - x j) := by
      rw [cost_erase hi]
      rw [cost_erase hj] at hz
      rw [hrezj] at hz
      rw [hrezi]
      linarith
    have hli : level (S.erase i) r x (t - (x i - x j)) = z :=
      level_eq hr hdi
    change relu (x i - w) - relu (x j - w) = _
    rw [hrei, hrej, hij, hji']
    simp only [sub_zero]
    change x i - w - (x j - w) =
      relu (x i - z) - relu (x j - level (S.erase i) r x (t - (x i - x j)))
    rw [hli]
    change x i - w - (x j - w) = relu (x i - z) - relu (x j - z)
    rw [hrezi, hrezj]
    ring

private theorem difference_zero_of_le {S : Finset (Fin N)} {i j : Fin N}
    {x : Point N} {t : ℝ} (ht : 0 < t)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (hji : x j ≤ x i) :
    relu (x i - level S 0 x t) - relu (x j - level S 0 x t) =
      relu (x i - level (S.erase j) 0 x (t - relu (x j - x i))) -
        relu (x j - level (S.erase i) 0 x (t - relu (x i - x j))) := by
  have hij : relu (x j - x i) = 0 := by
    unfold relu
    rw [max_eq_left (sub_nonpos.mpr hji)]
  have hji' : relu (x i - x j) = x i - x j := by
    unfold relu
    rw [max_eq_right (sub_nonneg.mpr hji)]
  let w := level S 0 x t
  have hw : cost S 0 x w = t := by
    have hs := level_spec (S := S) (r := 0) (x := x) (t := t) (Or.inl ⟨i, hi⟩)
    simpa [w, budget, relu, max_eq_right ht.le] using hs
  by_cases hjw : x j ≤ w
  · have hrej : relu (x j - w) = 0 := by
      unfold relu
      rw [max_eq_left (sub_nonpos.mpr hjw)]
    have hdj : cost (S.erase j) 0 x w = t := by
      rw [cost_erase hj, hw, hrej]
      ring
    have hlj : level (S.erase j) 0 x t = w :=
      level_eq_zero ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩ ht hdj
    have hm := cost_mono (S := S) (r := 0) (x := x) hjw
    have hbound : t - (x i - x j) ≤ cost (S.erase i) 0 x (x j) := by
      rw [cost_erase hi, hji']
      linarith
    have hz := excess_zero (S := S.erase i) (r := 0) (x := x)
      (t := t - (x i - x j)) (Finset.mem_erase.mpr ⟨hne.symm, hj⟩) hbound
    change relu (x i - w) - relu (x j - w) = _
    rw [hrej, hij, hji']
    simp only [sub_zero]
    rw [hlj, hz]
    ring
  · have hwj : w < x j := lt_of_not_ge hjw
    have hrei : relu (x i - w) = x i - w := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr (hwj.trans_le hji).le)]
    have hrej : relu (x j - w) = x j - w := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hwj.le)]
    let z := level (S.erase j) 0 x t
    have hz : cost (S.erase j) 0 x z = t := by
      have hs := level_spec (S := S.erase j) (r := 0) (x := x) (t := t)
        (Or.inl ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩⟩)
      simpa [z, budget, relu, max_eq_right ht.le] using hs
    have hzw : z < w := by
      by_contra hn
      have hm := cost_mono (S := S.erase j) (r := 0) (x := x)
        (le_of_not_gt hn)
      rw [hz, cost_erase hj, hw, hrej] at hm
      linarith
    have hzj : z < x j := hzw.trans hwj
    have hzi : z < x i := hzj.trans_le hji
    have hrezi : relu (x i - z) = x i - z := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hzi.le)]
    have hrezj : relu (x j - z) = x j - z := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hzj.le)]
    have hdi : cost (S.erase i) 0 x z = t - (x i - x j) := by
      rw [cost_erase hi]
      rw [cost_erase hj] at hz
      rw [hrezj] at hz
      rw [hrezi]
      linarith
    have htarget : 0 < t - (x i - x j) := by
      have hterm : relu (x j - z) ≤ ∑ k in S.erase i, relu (x k - z) :=
        Finset.single_le_sum (s := S.erase i) (f := fun k => relu (x k - z))
          (fun k _ => le_max_left _ _) (Finset.mem_erase.mpr ⟨hne.symm, hj⟩)
      unfold cost at hdi
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hdi
      rw [hrezj] at hterm
      linarith
    have hli : level (S.erase i) 0 x (t - (x i - x j)) = z :=
      level_eq_zero ⟨j, Finset.mem_erase.mpr ⟨hne.symm, hj⟩⟩ htarget hdi
    change relu (x i - w) - relu (x j - w) = _
    rw [hrei, hrej, hij, hji']
    simp only [sub_zero]
    change x i - w - (x j - w) =
      relu (x i - z) - relu (x j - level (S.erase i) 0 x (t - (x i - x j)))
    rw [hli]
    change x i - w - (x j - w) = relu (x i - z) - relu (x j - z)
    rw [hrezi, hrezj]
    ring

/-- Deleting either of two positions and charging the comparison to the
budget gives the difference of their water-filling excesses. -/
theorem excess_sub_excess {S : Finset (Fin N)} {i j : Fin N}
    (r : ℕ) (t : Fn N) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    excess S r i t - excess S r j t =
      excess (S.erase j) r i (t - edge j i) -
        excess (S.erase i) r j (t - edge i j) := by
  funext x
  simp only [excess, Pi.sub_apply, edge]
  cases r with
  | zero =>
      by_cases ht : t x ≤ 0
      · have cost_nonneg (U : Finset (Fin N)) (k : Fin N) :
            0 ≤ cost U 0 x (x k) := by
          unfold cost
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          exact Finset.sum_nonneg fun q _ => le_max_left _ _
        have hti : t x ≤ cost S 0 x (x i) := ht.trans (cost_nonneg S i)
        have htj : t x ≤ cost S 0 x (x j) := ht.trans (cost_nonneg S j)
        have htji : t x - relu (x j - x i) ≤
            cost (S.erase j) 0 x (x i) := by
          have : t x - relu (x j - x i) ≤ 0 := by
            exact sub_nonpos.mpr (ht.trans (le_max_left 0 (x j - x i)))
          exact this.trans (cost_nonneg (S.erase j) i)
        have htij : t x - relu (x i - x j) ≤
            cost (S.erase i) 0 x (x j) := by
          have : t x - relu (x i - x j) ≤ 0 := by
            exact sub_nonpos.mpr (ht.trans (le_max_left 0 (x i - x j)))
          exact this.trans (cost_nonneg (S.erase i) j)
        have hzi := excess_zero (S := S) (r := 0) (x := x) (t := t x) hi hti
        have hzj := excess_zero (S := S) (r := 0) (x := x) (t := t x) hj htj
        have hzji := excess_zero (S := S.erase j) (r := 0) (x := x)
          (t := t x - relu (x j - x i))
          (Finset.mem_erase.mpr ⟨hne, hi⟩) htji
        have hzij := excess_zero (S := S.erase i) (r := 0) (x := x)
          (t := t x - relu (x i - x j))
          (Finset.mem_erase.mpr ⟨hne.symm, hj⟩) htij
        rw [hzi, hzj, hzji, hzij]
      · have htpos : 0 < t x := lt_of_not_ge ht
        by_cases hji : x j ≤ x i
        · exact difference_zero_of_le htpos hi hj hne hji
        · have hs := difference_zero_of_le htpos hj hi hne.symm (le_of_not_ge hji)
          linarith
  | succ r =>
      by_cases hji : x j ≤ x i
      · exact difference_pos_of_le (by omega) hi hj hne hji
      · have hs := difference_pos_of_le (r := r + 1) (x := x) (t := t x) (by omega)
          hj hi hne.symm (le_of_not_ge hji)
        linarith

/-- Removing one fixed position trades its water level against the excess at
the adjacent rate. -/
theorem excess_sub_fixed {S : Finset (Fin N)} {i : Fin N}
    (r : ℕ) (t : Fn N) (hi : i ∈ S) :
    excess S (r + 1) i t - fixed S (r + 1) t =
      excess S r i (t + X i) - fixed (S.erase i) (r + 1) t := by
  funext x
  simp only [excess, fixed, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, X,
    sub_neg_eq_add]
  let w := level S (r + 1) x (t x)
  have hw : cost S (r + 1) x w = t x := by
    have hs := level_spec (S := S) (r := r + 1) (x := x) (t := t x)
      (Or.inr (by omega))
    simpa [w, budget] using hs
  by_cases hxi : x i ≤ w
  · have hrei : relu (x i - w) = 0 := by
      unfold relu
      rw [max_eq_left (sub_nonpos.mpr hxi)]
    have hd : cost (S.erase i) (r + 1) x w = t x := by
      rw [cost_erase hi, hw, hrei]
      ring
    have hld : level (S.erase i) (r + 1) x (t x) = w :=
      level_eq (by omega) hd
    have hm := cost_mono (S := S) (r := r + 1) (x := x) hxi
    have hbudget : t x + x i ≤ cost S r x (x i) := by
      rw [cost_rate_succ]
      linarith
    have hz := excess_zero (S := S) (r := r) (x := x)
      (t := t x + x i) hi hbudget
    change relu (x i - w) + w =
      relu (x i - level S r x (t x + x i)) +
        level (S.erase i) (r + 1) x (t x)
    rw [hrei, hld, hz]
  · have hwxi : w < x i := lt_of_not_ge hxi
    have hrei : relu (x i - w) = x i - w := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hwxi.le)]
    let z := level S r x (t x + x i)
    have hz : cost S r x z = t x + x i := by
      cases r with
      | zero =>
          have htarget : 0 < t x + x i := by
            have hterm : relu (x i - w) ≤ ∑ k in S, relu (x k - w) :=
              Finset.single_le_sum (s := S) (f := fun k => relu (x k - w))
                (fun k _ => le_max_left _ _) hi
            have hw' := hw
            simp [cost] at hw'
            rw [hrei] at hterm
            linarith
          have hs := level_spec (S := S) (r := 0) (x := x) (t := t x + x i)
            (Or.inl ⟨i, hi⟩)
          simpa [z, budget, relu, max_eq_right htarget.le] using hs
      | succ r =>
          have hs := level_spec (S := S) (r := r + 1) (x := x)
            (t := t x + x i) (Or.inr (by omega))
          simpa [z, budget] using hs
    have hzw : z < w := by
      by_contra hn
      have hm := cost_mono (S := S) (r := r) (x := x) (le_of_not_gt hn)
      rw [hz, cost_rate_succ, hw] at hm
      linarith
    have hzxi : z < x i := hzw.trans hwxi
    have hrezi : relu (x i - z) = x i - z := by
      unfold relu
      rw [max_eq_right (sub_nonneg.mpr hzxi.le)]
    have hd : cost (S.erase i) (r + 1) x z = t x := by
      rw [cost_erase hi]
      have hrate := cost_rate_succ S r x z
      linarith
    have hld : level (S.erase i) (r + 1) x (t x) = z :=
      level_eq (by omega) hd
    change relu (x i - w) + w =
      relu (x i - z) + level (S.erase i) (r + 1) x (t x)
    rw [hrei, hrezi, hld]
    ring

end
end MaxCaterpillar.Exponential
