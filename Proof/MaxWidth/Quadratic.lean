import Proof.MaxWidth.Blocks
import Proof.MaxWidth.Light
import Proof.MaxWidth.Dense
import Proof.MaxWidth.Signs

/-! # The quadratic logarithmic gain -/

section
namespace Exchange.Counting.Blocks
namespace Endgame

lemma step (k a b c d : ℕ) (ha : 0 < a) (hs : a*(k+1) ≤ b*k)
    (hc : c*b^16 ≤ a^16*d) : c*(k+1)^16 ≤ d*k^16 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ha 16)
  calc
    _ = c * (a*(k+1))^16 := by rw [mul_pow,mul_left_comm]
    _ ≤ c * (b*k)^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = (c*b^16)*k^16 := by rw [mul_pow,mul_assoc]
    _ ≤ (a^16*d)*k^16 := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [mul_assoc]

lemma window {n t : ℕ} (ht : 32 ≤ t) (hn : 2^20*t^16 ≤ n) :
    ∃ k : ℕ, t ≤ k ∧ sizes k n ∧ n < 2^20*(k+1)^16 := by
  let P := fun t : ℕ => 2^20*t^16 ≤ n
  have bound : ∀ t, P t → t ≤ n := by
    intro t ht
    exact (Nat.le_self_pow (by decide : 16 ≠ 0) t).trans
      ((Nat.le_mul_of_pos_left (by decide : 0 < 2^20)).trans ht)
  let k := Nat.findGreatest P n
  have hk : t ≤ k := Nat.le_findGreatest (P := P) (bound t hn) hn
  have hnext : ¬ P (k+1) := fun h =>
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) (bound _ h) h
  refine ⟨k,hk,⟨Nat.findGreatest_spec (P := P) (bound t hn) hn,?_⟩,lt_of_not_ge hnext⟩
  have h32 : 32 ≤ k := ht.trans hk
  exact (le_of_not_ge hnext).trans (step k 32 33 _ _ (by decide) (by linarith only [h32]) (by decide))

lemma simplify_loss {k b : ℕ} (hk : 2^80 ≤ k)
    (h : k^(k^8) ≤ 2 * 2^(9*k^8+5) * b) : k^(k^8) ≤ (2^10)^(k^8) * b := by
  have hr : 6 ≤ k^8 := (le_trans (by decide : 6 ≤ 2^80) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  apply h.trans
  apply Nat.mul_le_mul_right
  rw [← pow_succ 2 (9*k^8+5),← pow_mul 2 10]
  exact Nat.pow_le_pow_right (by decide) (by linarith only [hr])

lemma square {k b r : ℕ} (hk : 2^80 ≤ k) (hr : 0 < r)
    (h : k^r ≤ (2^10)^r * b) : k^r < b^2 := by
  have ht : (2^10)^2 < k := lt_of_lt_of_le (by decide : (2^10)^2 < 2^80) hk
  have hp : 0 < k := lt_trans (by decide : 0 < (2^10)^2) ht
  have hb : 0 < b := Nat.pos_of_ne_zero (by
    intro he
    rw [he,mul_zero] at h
    exact (not_le_of_gt (pow_pos hp r)) h)
  have hh : k^r * k^r < k^r * b^2 := by
    calc
      _ = (k^r)^2 := (pow_two _).symm
      _ ≤ ((2^10)^r*b)^2 := Nat.pow_le_pow_left h _
      _ = ((2^10)^2)^r*b^2 := by rw [mul_pow,← pow_mul (2^10) r,← pow_mul (2^10) 2,mul_comm r]
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left ht hr.ne') (pow_pos hb _)
  exact lt_of_not_ge fun he => (not_le_of_gt hh) (Nat.mul_le_mul_left _ he)

end Endgame
end Exchange.Counting.Blocks
end

section
namespace Exchange.Counting.Blocks.Endgame
open Real

private lemma loss (x : ℝ) (hx : 2^80 ≤ x) : 128 * log x < x := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2^80) hx
  have h := log_le_sub_one_of_pos (show 0 < x / 2^8 by positivity)
  rw [log_div hp.ne' (by norm_num),log_pow] at h
  push_cast at h
  norm_num at h hx
  linarith only [h,hx,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma rounding (x : ℝ) (hx : 0 ≤ x) (t : ℕ) :
    (x-t)*(x+1)^t ≤ x^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : (x-((t:ℝ)+1))*(x+1) ≤ x*(x-t) := by
      linarith only [show (0:ℝ) ≤ t by positivity]
    rw [Nat.cast_succ,pow_succ (x+1),pow_succ x (t+1)]
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (x+1)^t),
      mul_le_mul_of_nonneg_left ih hx]

private lemma analytic (x y z : ℝ) (hx : 2^80 ≤ x) (hy : 0 < y)
    (hs : sqrt y ≤ 1024*(x+1)^8)
    (hl : log y ≤ 21*log 2 + 16*log x)
    (hb : x^8*(log x - 10*log 2) ≤ z) :
    sqrt y * (log y - 181 * log 2 - 1) / 16384 < z := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2^80) hx
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have he := log_le_log (by norm_num : (0:ℝ) < 2^80) hx
  rw [log_pow] at he
  push_cast at he
  have ha : 0 ≤ x-8 := by linarith only [hx]
  have hlp : 0 ≤ log x - 10*log 2 := by linarith only [he,h2]
  have hr := rounding x hp.le 8
  push_cast at hr
  rw [pow_succ x 8] at hr
  have h1 : x*(log y - 181*log 2 - 1) < 16*(x-8)*(log x - 10*log 2) := by
    linarith only [loss x hx,h2,mul_le_mul_of_nonneg_left hl hp.le]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [mul_lt_mul_of_pos_left h1 (sqrt_pos.mpr hy),
    mul_le_mul_of_nonneg_right hs (mul_nonneg ha hlp),
    mul_le_mul_of_nonneg_right hr hlp,mul_le_mul_of_nonneg_left hb hp.le]

set_option maxHeartbeats 600000 in
lemma sharp_log {n k b : ℕ} (hk : 2^80 ≤ k) (hn : sizes k n)
    (hn' : n < 2^20*(k+1)^16)
    (h : k^(k^8) ≤ 2 * 2^(9*k^8+5) * b) :
    sqrt n * (log n - 181 * log 2 - 1) / 16384 < log b := by
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2^80) hk
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn.1
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have bp : 0 < b := Nat.pos_of_ne_zero (by
    intro he
    rw [he,mul_zero] at h
    exact (not_le_of_gt (pow_pos kp _)) h)
  apply analytic k n (log b) (by exact_mod_cast hk) nr
  · refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hu : (n:ℝ) ≤ 2^20*((k:ℝ)+1)^16 := by exact_mod_cast hn'.le
    rw [mul_pow,← pow_mul]
    norm_num at hu ⊢
    exact hu
  · have hl := log_le_log nr
      (show (n:ℝ) ≤ 2^21*(k:ℝ)^16 by exact_mod_cast hn.2)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
    push_cast at hl
    exact hl
  · have h1 := simplify_loss hk h
    have hh := log_le_log (by positivity : 0 < (k:ℝ)^(k^8))
      (show (k:ℝ)^(k^8) ≤ (2^10)^(k^8)*(b:ℝ) by exact_mod_cast h1)
    rw [log_mul (by positivity) (by exact_mod_cast bp.ne' : (b:ℝ) ≠ 0),log_pow,log_pow,log_pow] at hh
    push_cast at hh
    linarith only [hh]

end Exchange.Counting.Blocks.Endgame
end

section
namespace Exchange.Counting.Blocks.Endgame

theorem finish_sharp {n b : ℕ} (hn : 2^1300 ≤ n)
    (h : ∀ k : ℕ, 2^80 ≤ k → sizes k n → k^(k^8) ≤ 2 * 2^(9*k^8+5) * b) :
    Real.sqrt n * (Real.log n - 181 * Real.log 2 - 1) / 16384 < Real.log b := by
  have h0 : 2^20*(2^80)^16 ≤ n := by
    rw [← pow_mul,← pow_add]
    exact hn
  obtain ⟨k,hk,hs,hn'⟩ := window (by decide : 32 ≤ 2^80) h0
  exact sharp_log hk hs hn' (h k hk hs)

lemma uniform_log {n b : ℕ} (hn : 2^1300 ≤ n)
    (h : Real.sqrt n * (Real.log n - 181 * Real.log 2 - 1) / 16384 < Real.log b) :
    Real.sqrt n * Real.log n / 19200 < Real.log b := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv,← one_div] at ht
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^1300)
    (show (2:ℝ)^1300 ≤ n by exact_mod_cast hn)
  rw [Real.log_pow] at hl
  push_cast at hl
  have he : Real.log n / 19200 ≤ (Real.log n - 181 * Real.log 2 - 1) / 16384 := by
    linarith only [ht,hl]
  rw [mul_div_assoc] at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)) h

end Exchange.Counting.Blocks.Endgame
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Endgame
open Quant

variable {n M Q r b k : ℕ}

private lemma unit_avg {X : Type} [Fintype X] [Nonempty X]
    (f : X → ℝ) (h : ∀ x, f x ≤ 1) : avg f ≤ 1 :=
  (avg_mono h).trans_eq (avg_const 1)

lemma factor (E : Graph n) :
    mean (cost E r : Dye n M → Pick n Q → ℝ) =
    avg (fun x : Dye n M => (1/2:ℝ)^hits E x) *
    avg (fun y : Pick n Q => ind (matched E y (2*r))) := by
  unfold mean cost
  simp only [avg_mul]
  unfold avg
  rw [← sum_mul, div_mul_eq_mul_div]

lemma gate [NeZero M] [NeZero Q] (E : Graph n) (c : ℝ)
    (h : avg (fun y : Pick n Q => ind (matched E y (2*r))) ≤ c ∨
      avg (fun x : Dye n M => (1/2:ℝ)^hits E x) ≤ c) :
    mean (cost E r : Dye n M → Pick n Q → ℝ) ≤ c := by
  rw [factor]
  rcases h with h | h
  · apply le_trans _ h
    apply mul_le_of_le_one_left
    · exact div_nonneg (sum_nonneg fun _ _ => ind_pos _) (by positivity)
    · apply unit_avg
      intro x
      exact pow_le_one _ (by norm_num) (by norm_num)
  · apply le_trans _ h
    apply mul_le_of_le_one_right
    · unfold avg
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)
    · apply unit_avg
      intro y
      unfold ind
      split <;> norm_num

lemma combine {L : ℕ} (P : Dye n M → Pick n Q → Prop) (E : Fin b → Graph n)
    (hc : 1/2 ≤ mean (fun x y => ind (P x y)))
    (hs : ∀ x y, P x y → 1 ≤ (2:ℝ)^L * ∑ i, cost (E i) r x y)
    (hg : ∀ i, mean (cost (E i) r : Dye n M → Pick n Q → ℝ) ≤ (1/(k:ℝ))^r)
    (hk : 0 < k) : k^r ≤ 2 * 2^L * b := by
  have hh : (1:ℝ)/2 ≤ 2^L * ((b:ℝ) * (1/k)^r) := by
    calc
      _ ≤ _ := hc
      _ ≤ mean (fun (x : Dye n M) (y : Pick n Q) =>
          (2:ℝ)^L * ∑ i, cost (E i) r x y) := by
        apply avg_mono
        intro x
        apply avg_mono
        intro y
        by_cases hp : P x y
        · simpa only [ind, if_pos hp] using hs x y hp
        simp only [ind,if_neg hp]
        apply mul_nonneg (by positivity)
        exact sum_nonneg fun _ _ => by unfold cost; exact mul_nonneg (by positivity) (ind_pos _)
      _ = 2^L * ∑ i, mean (cost (E i) r : Dye n M → Pick n Q → ℝ) := by
        simp only [mean,avg_mul,avg_swap]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using sum_le_sum (s := univ) (fun i _ => hg i)
  rw [div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,mul_one] at hh
  have ht := (div_le_div_iff (by norm_num : (0:ℝ) < 2)
    (by positivity : 0 < (k:ℝ)^r)).mp hh
  have he : (k:ℝ)^r ≤ 2 * 2^L * b := by linarith only [ht]
  exact_mod_cast he

end Exchange.Counting.Blocks.Endgame
end
end

section
open MaxWidth
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
namespace Exchange.Counting.Blocks.Endgame
open Quant

theorem bridge {n a b k : ℕ} [NeZero n] (net : Network n a b)
    (hk : 2^80 ≤ k)
    (hg : 1/2 ≤ mean (fun (x : Dye n (k^14)) (y : Pick n (2^16*k^8)) =>
      ind (good (fun i => rowSupport (net.W₁ i)) (k^8) x y)))
    (hl : ∀ E : Graph n, light E k →
      avg (fun y : Pick n (2^16*k^8) => ind (matched E y (2*k^8))) ≤ (1/(k:ℝ))^(k^8))
    (hd : ∀ E : Graph n, ¬ light E k →
      avg (fun x : Dye n (k^14) => (1/2:ℝ)^(hits E x)) ≤ (1/(k:ℝ))^(k^8))
    (hs : ∃ E : Fin b → Graph n, ∀ {M Q r : ℕ} (x : Dye n M) (y : Pick n Q),
      5 ≤ r → good (fun i => rowSupport (net.W₁ i)) r x y →
        1 ≤ (2:ℝ)^(9*r+5) * ∑ i, cost (E i) r x y) :
    k^(k^8) ≤ 2 * 2^(9*k^8+5) * b := by
  obtain ⟨E,hE⟩ := hs
  have hp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2^80) hk
  have hr : 5 ≤ k^8 := (le_trans (by decide : 5 ≤ 2^80) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  letI : NeZero (k^14) := ⟨by positivity⟩
  letI : NeZero (2^16*k^8) := ⟨by positivity⟩
  refine combine (good (fun i => rowSupport (net.W₁ i)) (k^8)) E hg
    (fun x y => hE x y hr) (fun i => gate (E i) _ ?_) hp
  by_cases h : light (E i) k
  · exact Or.inl (hl _ h)
  · exact Or.inr (hd _ h)

end Exchange.Counting.Blocks.Endgame
end

section
open Exchange.Counting.Blocks
open Exchange.Counting.Blocks.Endgame
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork

namespace MaxWidth
variable {n a b : ℕ} [NeZero n]

/-- Finite tradeoff without taking logarithms or rounding the second width. -/
theorem quadratic_block_bound (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ 31*n^2)
    {k : ℕ} (hk : 2^80 ≤ k)
    (hlo : 2^20*k^16 ≤ n) (hhi : n ≤ 2^21*k^16) :
    k^(k^8) ≤ 2 * 2^(9*k^8+5) * b :=
  bridge net hk (le_trans (by norm_num : (1:ℝ)/2 ≤ (63-(31:ℝ))/64)
    (mean_good_scaled (le_refl 31) hk ⟨hlo,hhi⟩ ha (fun i => rowSupport (net.W₁ i))))
    (light_bound hk) (dense_bound hk) (net_cost_sharp net he)

theorem quadratic_block_square (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ 31*n^2)
    {k : ℕ} (hk : 2^80 ≤ k)
    (hlo : 2^20*k^16 ≤ n) (hhi : n ≤ 2^21*k^16) :
    k^(k^8) < b^2 := by
  have hp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2^80) hk
  exact square hk (pow_pos hp _)
    (simplify_loss hk (quadratic_block_bound net he ha hk hlo hhi))

/-- The limiting coefficient from the block parameters, with explicit lower order loss. -/
theorem quadratic_log_gain_refined (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ 31*n^2)
    (hn : 2^1300 ≤ n) :
    Real.sqrt n * (Real.log n - 181 * Real.log 2 - 1) / 16384 < Real.log b :=
  finish_sharp hn (fun _ hk hs => quadratic_block_bound net he ha hk hs.1 hs.2)

/-- The natural logarithm of the second hidden width at quadratic first hidden width. -/
theorem quadratic_log_gain_strong (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ 31*n^2)
    (hn : 2^1300 ≤ n) :
    Real.sqrt n * Real.log n / 19200 < Real.log b :=
  uniform_log hn (quadratic_log_gain_refined net he ha hn)

theorem quadratic_log_gain (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2)
    (hn : 2^1300 ≤ n) :
    Real.sqrt n * Real.log n / 131072 < Real.log b := by
  have ha31 := ha.trans (Nat.le_mul_of_pos_left (by decide : 0 < 31))
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2^1300) hn
  have hp := mul_nonneg (Real.sqrt_nonneg (n:ℝ))
    (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1))
  linarith only [hp,quadratic_log_gain_strong net he ha31 hn]

end MaxWidth
end
