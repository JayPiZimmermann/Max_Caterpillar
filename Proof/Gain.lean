import Proof.Top
import Proof.Mix

/-! A mixed count for singleton and pair witnesses, following the crossing obstruction. -/
open BigOperators Finset MaxWidth
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Gain
open Quant Endgame
variable {n a b k s : ℕ}

lemma small (hk : 0 < k) (h : (2*s)^16 ≤ k) :
    4*s^63*(2*(s*k^8)*(37*k^8) + s*k^8*(256*k^6)^2) ≤ 2*(2*k^8)*(37*k^8)^2 := by
  have hh : 2^64*s^64 ≤ k^4 := by
    have H := Nat.pow_le_pow_of_le_left h 4
    rwa [← pow_mul,mul_pow] at H
  have hl : k^16 ≤ k^20 := Nat.pow_le_pow_of_le_right hk (by decide)
  calc
    _ = s^64*(296*k^16 + 262144*k^20) := by ring
    _ ≤ s^64*(2^64*k^20) := Nat.mul_le_mul_left _ (by linarith only [hl,Nat.zero_le (k^20)])
    _ = (2^64*s^64)*k^20 := by ring
    _ ≤ k^4*k^20 := Nat.mul_le_mul_right _ hh
    _ ≤ _ := by
      have eq : 2*(2*k^8)*(37*k^8)^2 = k^4*k^20 * 5476 := by ring
      rw [eq]
      exact Nat.le_mul_of_pos_right (by decide)

lemma heavy (hk : 0 < k) (hs : 2^50 ≤ s) (h : (2*s)^16 ≤ k)
    (E : Graph n) (bad : ¬ thinGraph E (s*k^8) ((256*k^6)^2)) :
    avg (fun x : Dye n ((256*k^6)^2) => (1/2:ℝ)^(hits E x)) ≤ (1/(s:ℝ))^(252*k^8) := by
  have sk : s ≤ k := le_trans (by linarith : s ≤ 2*s)
    ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans h)
  have he : s*k^8 ≤ (256*k^6)^2 := by
    rw [mul_pow,← pow_mul]
    apply (Nat.mul_le_mul_right _ sk).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_of_le_right hk (by decide : 8+1 ≤ 6*2)).trans
      (Nat.le_mul_of_pos_left (by decide))
  refine (dense (m := 504*k^8) (by positivity) (by positivity) he E bad).trans ?_
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show 504*k^8 = 2*(252*k^8) by ring,pow_mul _ 2 (252*k^8)]
  apply pow_le_pow_left (by positivity)
  have sk' : (0:ℝ) < k := by exact_mod_cast hk
  push_cast
  rw [show (s:ℝ)*k^8 / (65536*(2*(252*k^8))) = s/33030144 by field_simp; ring]
  have h1 : (2:ℝ)^50 ≤ s := by exact_mod_cast hs
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ) ≤ s by positivity)]

theorem finite {w : ℕ} (hw : 0 < w) (e : k = 256*w^7) [NeZero n] (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (ha : a ≤ n^2) (hk : 2^80 ≤ k) (lo : 445*k^16 ≤ n) (hi : n ≤ 446*k^16)
    (hs : 2^50 ≤ s) (h : (2*s)^16 ≤ k) :
    s^(252*k^8) ≤ 128*2^(9*k^8+5)*b := by
  obtain ⟨E,hE⟩ := network net he
  have kp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hr : 5 ≤ k^8 := (le_trans (by norm_num : 5 ≤ 2^80) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  haveI : NeZero ((256*k^6)^2) := ⟨by positivity⟩
  haveI : NeZero (37*k^8) := ⟨by positivity⟩
  refine SharpLog.collect (SharpLog.okSample (fun i => rowSupport (net.W₁ i)) (k^8)) E
    (Gain.good hw e hk lo hi ha _) (fun x y => hE x y hr) (fun i => gate (E i) _ ?_) sp
  by_cases e : thinGraph (E i) (s*k^8) ((256*k^6)^2)
  · left
    apply (Gain.light (E i) e (by positivity) (small kp h)).trans
    rw [Nat.cast_pow,one_div_pow,← pow_mul,show 63*(2*(2*k^8)) = 252*k^8 by ring,one_div_pow]
  · exact Or.inr (heavy kp hs h (E i) e)

end Exchange.Counting.Blocks.Gain

open Real
namespace MaxWidth
open Exchange.Counting.Blocks
variable {n a b : ℕ}

private lemma chooseScale {k : ℕ} (hn : 2^13100 ≤ n) (hi : n ≤ 446*k^16) :
    ∃ s : ℕ, 2^50 ≤ s ∧ (2*s)^16 ≤ k ∧ k ≤ (4*s)^16 := by
  let P := fun s : ℕ => (2*s)^16 ≤ k
  have bound : ∀ s, P s → s ≤ k := by
    intro s h
    exact (by omega : s ≤ 2*s).trans ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans h)
  have ex : P (2^50) := by
    apply le_of_not_gt
    intro ht
    have H := (hn.trans hi).trans (Nat.mul_le_mul_left 446 (Nat.pow_le_pow_of_le_left ht.le 16))
    exact (by decide : ¬ 2^13100 ≤ 446*((2*2^50)^16)^16) H
  let s := Nat.findGreatest P k
  have hs : 2^50 ≤ s := Nat.le_findGreatest (P := P) (bound _ ex) ex
  have bad : ¬ P (s+1) := fun h =>
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self s) (bound _ h) h
  have hs1 : 1 ≤ s := (by decide : 1 ≤ 2^50).trans hs
  have ss : 2*(s+1) ≤ 4*s := by linarith only [hs1]
  exact ⟨s,hs,Nat.findGreatest_spec (P := P) (bound _ ex) ex,
    (le_of_not_ge bad).trans (Nat.pow_le_pow_of_le_left ss _)⟩

theorem quadratic_log_mixed [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2) (hn : 2^13100 ≤ n) :
    sqrt n * (log n - 532*log 2)*525/11264 < log b := by
  obtain ⟨k,w,hw,e,hk,lo,hi⟩ := Gain.window hn
  obtain ⟨s,hs,hlo,hhi⟩ := chooseScale hn hi
  have h := Gain.finite hw e net he ha hk lo hi hs hlo
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have bp : 0 < b := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at h; exact (pow_pos sp _).not_le h)
  have hr : 12 ≤ k^8 := (le_trans (by norm_num : 12 ≤ 2^80) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  have hb : s^(252*k^8) ≤ 2^(10*k^8)*b := by
    apply h.trans
    apply Nat.mul_le_mul_right
    rw [show 128 = 2^7 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith only [hr])
  have L := log_le_log (by positivity : 0 < (s:ℝ)^(252*k^8))
    (show (s:ℝ)^(252*k^8) ≤ 2^(10*k^8)*(b:ℝ) by exact_mod_cast hb)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at L
  push_cast at L
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have K := log_le_log (by positivity : 0 < (2:ℝ)^50)
    (show (2:ℝ)^50 ≤ s by exact_mod_cast hs)
  rw [log_pow] at K
  push_cast at K
  have ne : n ≤ 2^9*((2^2*s)^16)^16 := by
    rw [show (2:ℕ)^2 = 4 by decide]
    exact hi.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_of_le_left hhi _))
  have N := log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ 2^9*((2^2*(s:ℝ))^16)^16 by exact_mod_cast ne)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by positivity) (by positivity),log_pow] at N
  push_cast at N
  have S : sqrt n ≤ 528/25*(k:ℝ)^8 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul]
    exact (show (n:ℝ) ≤ 446*(k:ℝ)^16 by exact_mod_cast hi).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  linarith only [L,mul_le_mul_of_nonneg_left N (sqrt_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right S (show 0 ≤ 256*log s - 11*log 2 by linarith only [K,h2]),
    mul_pos (show (0:ℝ) < (k:ℝ)^8 by positivity) h2]

theorem quadratic_log_23 [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2) (hn : 2^13100 ≤ n) :
    sqrt n * log n / 23 < log b := by
  apply lt_of_le_of_lt _ (quadratic_log_mixed net he ha hn)
  have L := log_le_log (by positivity : 0 < (2:ℝ)^13100)
    (show (2:ℝ)^13100 ≤ n by exact_mod_cast hn)
  rw [log_pow] at L
  push_cast at L
  linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (n:ℝ)),
    mul_nonneg (sqrt_nonneg (n:ℝ)) (log_pos (by norm_num : (1:ℝ) < 2)).le]

end MaxWidth
#print axioms MaxWidth.quadratic_log_mixed
#print axioms MaxWidth.quadratic_log_23
