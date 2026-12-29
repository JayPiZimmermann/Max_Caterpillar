import Proof.Law

open Finset Real Filter Asymptotics
namespace MaxWidth
open Frontier.RandomRestriction.NormalizedNetwork
variable {n a b : ℕ} {net : Network n a b}

theorem supportCount_univ_le_width (net : Network n a b) :
    supportCount net univ ≤ a := by
  classical
  unfold supportCount
  apply le_trans (b := (univ.image fun i => rowSupport (net.W₁ i)).card)
  · apply Finset.card_le_of_subset
    intro R h
    obtain ⟨i, _, hi⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  · simpa using (card_image_le (s := univ) (f := fun i => rowSupport (net.W₁ i)))

theorem SupportLaw.width (h : SupportLaw net) (hn : 4 ≤ n) :
    (n:ℝ)^3 / (10000^2) < (a:ℝ) * (log b / log n)^2 := by
  have H := h univ (by simpa using hn)
  simp only [card_univ, Fintype.card_fin] at H
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (show (supportCount net univ : ℝ) ≤ a by exact_mod_cast supportCount_univ_le_width net)
    (sq_nonneg _))
  rw [div_lt_iff (by norm_num : (0:ℝ) < 10000^2)]
  convert H using 1
  ring

private theorem natLog_nonneg_cases (b : ℕ) : 0 ≤ log (b:ℝ) := by
  by_cases hb : b = 0
  · simp [hb]
  exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)

theorem SupportLaw.inversePrice (h : SupportLaw net) (hn : 4 ≤ n)
    {D : ℕ} (hb : b ≤ n^D) :
    n^3 < 10000^2 * D^2 * a := by
  have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hr : log b / log n ≤ (D:ℝ) := by
    rw [div_le_iff hl, ← log_pow]
    by_cases hz : b = 0
    · rw [hz, Nat.cast_zero, log_zero, log_pow]
      positivity
    exact log_le_log (by positivity) (by exact_mod_cast hb)
  have H := (h.width hn).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left (div_nonneg (natLog_nonneg_cases b) hl.le) hr 2) (Nat.cast_nonneg a))
  rw [div_lt_iff (by norm_num : (0:ℝ) < 10000^2)] at H
  have : (n:ℝ)^3 < 10000^2 * (D:ℝ)^2 * a := by convert H using 1; ring
  exact_mod_cast this

theorem supportLaw_eventually_pow_lt (a : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : ℕ) (net : Network n (a n) b), SupportLaw net → n^D < b := by
  let C : ℝ := 10000^2 * (D:ℝ)^2
  filter_upwards [eventually_ge_atTop 4, ha.bound (show 0 < 1 / (C+1) by positivity)]
    with n hn H b net h
  by_contra! hb
  have hp : (n:ℝ)^3 < C * a n := by dsimp [C]; exact_mod_cast h.inversePrice hn hb
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a n : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div, one_mul, le_div_iff (by positivity)] at H
  linarith [Nat.cast_nonneg (α := ℝ) (a n)]

theorem supportLaw_pow_isLittleO (a b : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    (hf : ∀ᶠ n in atTop, ∃ net : Network n (a n) (b n), SupportLaw net) (D : ℕ) :
    (fun n : ℕ => (n : ℝ)^D) =o[atTop] (fun n => (b n : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1/c)
  filter_upwards [eventually_ge_atTop N, supportLaw_eventually_pow_lt a ha (D+1), hf]
    with n hn H h
  obtain ⟨net, law⟩ := h
  have hp : (n:ℝ)^(D+1) ≤ b n := by exact_mod_cast (H _ net law).le
  have hc' : 1 ≤ (n:ℝ)*c := (div_le_iff hc).mp (hN.le.trans (by exact_mod_cast hn))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^D),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (n:ℝ)^D * (n*c) := le_mul_of_one_le_right (by positivity) hc'
    _ = c * (n:ℝ)^(D+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le

theorem SupportLaw.quadratic (h : SupportLaw net) (hn : 4 ≤ n) (ha : a ≤ n^2) :
    Real.sqrt (n:ℝ) * log n / 10000 < log b := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hl := log_pos hn'
  have hp : 0 < (n:ℝ) := by linarith
  by_contra! hb
  have hr : log b / log n ≤ Real.sqrt (n:ℝ) / 10000 := by
    rw [div_le_iff hl, div_mul_eq_mul_div]
    exact hb
  have H := (h.width hn).trans_le (mul_le_mul
    (show (a:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast ha)
    (pow_le_pow_left (div_nonneg (natLog_nonneg_cases b) hl.le) hr 2)
    (sq_nonneg _) (sq_nonneg _))
  rw [div_pow, Real.sq_sqrt hp.le] at H
  rw [← mul_div_assoc, ← pow_succ'] at H
  rw [div_lt_div_iff (by norm_num : (0:ℝ) < 10000^2) (by norm_num : (0:ℝ) < 10000^2)] at H
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (by norm_num : (10000^2:ℝ) ≤ 10000^2) (pow_pos hp 3).le)) H

end MaxWidth
