import Proof.MaxWidth
section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
variable {n a b M Q r : ℕ}

/-- For each good sampling outcome, the fixed gate graphs pay for all sign vectors. -/
theorem Gain.network
    {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) :
    let R := fun i => rowSupport (net.W₁ i)
    ∃ E : Fin b → Graph n, ∀ {M Q r : ℕ} (x : Dye n M) (y : Pick n Q),
      5 ≤ r → SharpLog.okSample R r x y →
      1 ≤ (2:ℝ)^(9*r+5) * ∑ i, cost (E i) (2*r) x y := by
  obtain ⟨N,hN,hz,rows⟩ := diagonal net he
  refine ⟨Edge N,?_⟩
  intro M Q r x y hr h
  obtain ⟨e,D,ht,hD,hs,small,hc⟩ := prune net N _ (Lists.all net) hz rows x y hr h
  let T := univ.image e
  obtain ⟨w,hw,hg⟩ := geometry N T x D hs hz
  choose z hz' using hg
  refine chargeSigns (Edge N) x y D hD (fun k => univ.filter fun s => N.inner k (z s) = 0)
    ?_ (sign_count N T x D hs hc hz w hw z hz')
  intro s
  haveI : NeZero (8*r+5) := ⟨by linarith⟩
  obtain ⟨k,hk,g,hg'⟩ := crossLive N hN hz e (z s)
    (hz' s).1 (hz' s).2.1 small (4*r+1) (by omega) (by ring)
  have pick (i) : chosen y (e i) := ht _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨f⟩ : Nonempty (Fin (2*(2*r)) ↪ Fin (4*r+1)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let d := Function.Embedding.prodMap f (Function.Embedding.refl Bool)
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,d.trans (g.trans e),
    fun i => ⟨pick _,pick _,hg' (f i)⟩⟩
end Exchange.Counting.Blocks
end
end


open Finset BigOperators
open scoped Classical
namespace Exchange.Counting.Blocks.Gain
open SharpLog Quant
lemma square {n k w : ℕ} (hw : 0 < w) (e : k = 256*w^7) (R : Finset (Fin n)) :
    mean (fun (x : Dye n ((256*k^6)^2)) (y : Pick n (37*k^8)) => ind (dirty R x y)) ≤
      3/((256*(k:ℝ)^6)^2)^2 := by
  haveI : NeZero (37*w^8) := ⟨by positivity⟩
  haveI : NeZero (256*w^6) := ⟨by positivity⟩
  have h := dirty_bound (k := 256*w^6) (show 32 ≤ 37*w^8 from
    (by decide : 32 ≤ 37).trans (Nat.le_mul_of_pos_right (by positivity))) R
  rw [← Nat.cast_pow (256*w^6) 14] at h
  have hm : (256*w^6)^14 = (256*k^6)^2 := by rw [e]; ring
  have hq : 37*w^8*(256*w^6)^8 = 37*k^8 := by rw [e]; ring
  rw [hm,hq] at h
  push_cast at h
  exact h

lemma good {n a k w : ℕ} (hw : 0 < w) (e : k = 256*w^7) (hk : 2^80 ≤ k) (lo : 445*k^16 ≤ n) (hi : n ≤ 446*k^16)
    (ha : a ≤ n^2) (R : Fin a → Finset (Fin n)) :
    1/128 ≤ mean (fun (x : Dye n ((256*k^6)^2)) (y : Pick n (37*k^8)) => ind (okSample R (k^8) x y)) := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  haveI : NeZero k := ⟨hp.ne'⟩
  haveI : NeZero (37*k^8) := ⟨by positivity⟩
  have hr : 100000000 ≤ k^8 := (le_trans (by norm_num : 100000000 ≤ 2^80) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  have ht := total R (few hr (by rw [← pow_mul]; exact lo) (by rw [← pow_mul]; exact hi))
    (fun i => square hw e (R i))
  have hb : (a:ℝ) ≤ (446*(k:ℝ)^16)^2 := by exact_mod_cast ha.trans (Nat.pow_le_pow_left hi 2)
  have hc : (a:ℝ)*(1/(37*(k:ℝ)^8))^3 ≤ 393*(k:ℝ)^8/100 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [show (446*(k:ℝ)^16)^2*(1/(37*(k:ℝ)^8))^3 = (446^2/37^3:ℝ)*k^8 by field_simp; ring]
    rw [mul_comm (393:ℝ),mul_div_assoc,mul_comm ((k:ℝ)^8)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hd : (a:ℝ)*(3/((256*(k:ℝ)^6)^2)^2) ≤ (k:ℝ)^8/1000 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    have hp' : (0:ℝ) < k := by exact_mod_cast hp
    rw [show (446*(k:ℝ)^16)^2*(3/((256*(k:ℝ)^6)^2)^2) =
      (596748/4294967296:ℝ)*k^8 by field_simp; ring]
    linarith only [pow_pos hp' 8]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*((k:ℝ)^8))
  push_cast at ht
  linarith only [ht,hc,hd,show (100000000:ℝ) ≤ (k:ℝ)^8 by exact_mod_cast hr]

end Exchange.Counting.Blocks.Gain
namespace Exchange.Counting.Blocks.Gain

/-- This choice reuses the dirty support estimate with a smaller colour space. -/
lemma window {n : ℕ} (hn : 2^13100 ≤ n) :
    ∃ k w : ℕ, 0 < w ∧ k = 256*w^7 ∧ 2^80 ≤ k ∧ 445*k^16 ≤ n ∧ n ≤ 446*k^16 := by
  let P := fun t : ℕ => 445*(256*t^7)^16 ≤ n
  have bound : ∀ t, P t → t ≤ n := by
    intro t ht
    exact (Nat.le_self_pow (by decide : 7 ≠ 0) t).trans
      ((Nat.le_mul_of_pos_left (by decide : 0 < 256)).trans
      ((Nat.le_self_pow (by decide : 16 ≠ 0) (256*t^7)).trans
      ((Nat.le_mul_of_pos_left (by decide : 0 < 445)).trans ht)))
  have hs : P (2^100) := le_trans (by decide : 445*(256*(2^100)^7)^16 ≤ 2^13100) hn
  let w := Nat.findGreatest P n
  have hw : 2^100 ≤ w := Nat.le_findGreatest (P := P) (bound _ hs) hs
  have hw' : 1000000 ≤ w := (by decide : 1000000 ≤ 2^100).trans hw
  have big : 2^80 ≤ 256*w^7 := (by decide : 2^80 ≤ 256*(2^100)^7).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_of_le_left hw _))
  have hnext : ¬ P (w+1) := fun h =>
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self w) (bound _ h) h
  refine ⟨_,w,lt_of_lt_of_le (by decide) hw,rfl,big,Nat.findGreatest_spec (P := P) (bound _ hs) hs,?_⟩
  apply (le_of_not_ge hnext).trans
  have step : 1000000*(w+1) ≤ 1000001*w := by linarith only [hw']
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_left_comm 445,mul_left_comm 446]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000^112)
  calc
    _ = 445 * (1000000*(w+1))^112 := by rw [mul_pow,mul_left_comm]
    _ ≤ 445 * (1000001*w)^112 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step _)
    _ = (445*1000001^112)*w^112 := by rw [mul_pow,mul_assoc]
    _ ≤ (1000000^112*446)*w^112 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [mul_assoc]

end Exchange.Counting.Blocks.Gain
