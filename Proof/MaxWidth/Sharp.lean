import Proof.MaxWidth.Quadratic

/-! # A sharper logarithmic gain at quadratic width -/

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.SharpLog
open Quant
variable {n Q : ℕ} [NeZero Q]

lemma variance (f : Fin Q → ℝ) (hf : avg f = 0) :
    avg (fun y : Pick n Q => (∑ i, f (y i))^2) = n * avg (fun j => f j ^ 2) := by
  have off (i j : Fin n) (h : i ≠ j) :
      avg (fun y : Pick n Q => f (y i) * f (y j)) = 0 := by
    let e : Bool ↪ Fin n := ⟨fun b => if b then i else j, by
      intro a b; cases a <;> cases b <;> simp [h,h.symm]⟩
    have H := (avg_sub e (fun x : Bool → Fin Q => ∏ b, f (x b))).trans
      (avg_iid (fun _ : Bool => f))
    simpa [e,Fintype.prod_bool,hf,mul_comm] using H
  have diag (i : Fin n) :
      avg (fun y : Pick n Q => f (y i) * f (y i)) = avg (fun j => f j ^ 2) := by
    let e : Unit ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    have H := (avg_sub e (fun x : Unit → Fin Q => ∏ b, f (x b)^2)).trans
      (avg_iid (fun _ : Unit => fun j => f j ^ 2))
    simpa [e,sq] using H
  simp only [sq,sum_mul,mul_sum,avg_swap]
  conv => rhs; rw [← Fintype.card_fin n, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simpa only [sq] using diag i
  · exact fun j _ h => off j i h
  · simp

lemma countVar :
    avg (fun y : Pick n Q => (((univ.filter (chosen y)).card:ℝ) - n*(1/(Q:ℝ)))^2)
      ≤ n*(1/(Q:ℝ)) := by
  let g := fun j : Fin Q => if j = 0 then (1:ℝ) else 0
  let p := 1/(Q:ℝ)
  have eg : avg g = p := by simp [avg,g,p]
  let f := fun j => g j - p
  have sub (a b : Fin Q → ℝ) : avg (fun j => a j - b j) = avg a - avg b := by
    simp [avg,sum_sub_distrib,sub_div]
  have hf : avg f = 0 := by rw [show avg f = _ from sub g (fun _ => p),eg,avg_const,sub_self]
  have h2 : avg (fun j => f j ^ 2) ≤ p := by
    have H : (fun j => f j ^ 2) = fun j => g j - (2*p*g j - p^2) := by
      funext j; dsimp only [f,g]; split <;> ring
    rw [H,sub g (fun j => 2*p*g j - p^2),sub (fun j => 2*p*g j) (fun _ => p^2),
      avg_mul,avg_const,eg]
    nlinarith [sq_nonneg p]
  have H (y : Pick n Q) : ∑ i, f (y i) = ((univ.filter (chosen y)).card:ℝ) - n*p := by
    simp [f,g,Fin.ext_iff,chosen,sum_sub_distrib,← sum_filter]
    congr 1; ext i; simp [chosen]
  have V := variance (n := n) f hf
  simp only [H] at V
  exact V.le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

lemma few {r : ℕ} (hr : 100000000 ≤ r) (lo : 445*r^2 ≤ n) (hi : n ≤ 446*r^2) :
    avg (fun y : Pick n (37*r) => ind (¬12*r ≤ (univ.filter (chosen y)).card)) ≤ 1/512 := by
  haveI : NeZero (37*r) := ⟨by positivity⟩
  let μ := (n:ℝ)*(1/↑(37*r:ℕ))
  have hl : 445*(r:ℝ)/37 ≤ μ := by
    dsimp [μ]; field_simp
    rw [le_div_iff (by positivity)]
    nlinarith [show 445*(r:ℝ)^2 ≤ n by exact_mod_cast lo]
  have hu : μ ≤ 13*(r:ℝ) := by
    dsimp [μ]; field_simp
    rw [div_le_iff (by positivity)]
    nlinarith [show (n:ℝ) ≤ 446*(r:ℝ)^2 by exact_mod_cast hi]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((r:ℝ)/37)^2)
  rw [← avg_mul]
  refine le_trans (avg_mono ?_) ((countVar (n := n) (Q := 37*r)).trans (hu.trans ?_))
  · intro y
    unfold ind
    split
    · rename_i h
      have hh : ((univ.filter (chosen y)).card:ℝ) ≤ 12*r := by exact_mod_cast le_of_not_ge h
      rw [mul_one,← neg_sq (↑(univ.filter (chosen y)).card - μ)]
      exact pow_le_pow_left (by positivity) (by linarith) _
    · rw [mul_zero]; exact sq_nonneg _
  · nlinarith [show (100000000:ℝ) ≤ r by exact_mod_cast hr]
end Exchange.Counting.Blocks.SharpLog
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.SharpLog
open Quant GoodBudget
variable {n a Q M r : ℕ}
lemma charge (R : Fin a → Finset (Fin n)) (x : Dye n M) (y : Pick n Q) :
    4*(r:ℝ) - 5 ≤ 4*r * ind (okSample R r x y) +
      4*r * ind (¬12*r ≤ (univ.filter (chosen y)).card) +
      (∑ i, ind (triple (R i) y)) + 4 * ∑ i, ind (dirty (R i) x y) := by
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold okSample
  split_ifs with h t t
  all_goals push_cast
  all_goals first | linarith | skip
  all_goals
    simp only [not_and_or,not_not] at *
    rcases h with h | h | h
    · contradiction
    · have hh : 4*(r:ℝ) ≤ ↑(univ.filter fun i => triple (R i) y).card + 5 :=
        by exact_mod_cast le_of_not_ge h
      linarith
    · have hh : (r:ℝ) ≤ ↑(univ.filter fun i => dirty (R i) x y).card :=
        by exact_mod_cast le_of_not_ge h
      linarith

lemma total [NeZero Q] [NeZero M] (R : Fin a → Finset (Fin n))
    (htail : avg (fun y : Pick n Q => ind (¬12*r ≤ (univ.filter (chosen y)).card)) ≤ 1/512) {d : ℝ}
    (hd : ∀ i, mean (fun (x : Dye n M) (y : Pick n Q) => ind (dirty (R i) x y)) ≤ d) :
    4*(r:ℝ) - 5 ≤ 4*r * mean (fun (x : Dye n M) (y : Pick n Q) => ind (okSample R r x y)) +
      4*r * (1/512:ℝ) + a * (1/(Q:ℝ))^3 + 4*(a*d) := by
  let X := Dye n M × Pick n Q
  have ht := avg_mono (f := fun _ : X => 4*(r:ℝ)-5)
    (g := fun z => 4*r * ind (okSample R r z.1 z.2) +
      4*r * ind (¬12*r ≤ (univ.filter (chosen z.2)).card) +
      (∑ i, ind (triple (R i) z.2)) + 4 * ∑ i, ind (dirty (R i) z.1 z.2))
    (fun z => charge R z.1 z.2)
  rw [avg_const,mean_add,mean_add,mean_add,avg_mul,avg_mul,avg_mul,avg_swap,avg_swap] at ht
  refine ht.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · exact le_of_eq (congrArg (fun u : ℝ => 4*r*u) (avg_pair (fun (x : Dye n M) (y : Pick n Q) => ind (okSample R r x y))))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [avg_pair (fun (_ : Dye n M) (y : Pick n Q) =>
      ind (¬12*r ≤ (univ.filter (chosen y)).card)),avg_const]
    exact htail
  · have hb := sum_le_sum (s := univ) (fun i _ => captured (Q := Q) (R i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    rw [avg_pair (fun (_ : Dye n M) (y : Pick n Q) => ind (triple (R i) y)),avg_const]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hb := sum_le_sum (s := univ) (fun i _ => hd i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    exact le_of_eq (avg_pair (fun (x : Dye n M) (y : Pick n Q) => ind (dirty (R i) x y)))

lemma success {k : ℕ} (hk : 1530000 ≤ k) (lo : 445*k^16 ≤ n) (hi : n ≤ 446*k^16)
    (ha : a ≤ n^2) (R : Fin a → Finset (Fin n)) :
    1/128 ≤ mean (fun (x : Dye n (k^14)) (y : Pick n (37*k^8)) => ind (okSample R (k^8) x y)) := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  haveI : NeZero k := ⟨hp.ne'⟩
  haveI : NeZero (37*k^8) := ⟨by positivity⟩
  have hr : 100000000 ≤ k^8 := le_trans (by decide : 100000000 ≤ 1530000^8) (Nat.pow_le_pow_left hk _)
  have ht := total R (few hr (by rw [← pow_mul]; exact lo) (by rw [← pow_mul]; exact hi))
    (fun i => dirty37 (R i))
  have hb : (a:ℝ) ≤ (446*(k:ℝ)^16)^2 := by exact_mod_cast ha.trans (Nat.pow_le_pow_left hi 2)
  have hc : (a:ℝ)*(1/(37*(k:ℝ)^8))^3 ≤ 393*(k:ℝ)^8/100 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [show (446*(k:ℝ)^16)^2*(1/(37*(k:ℝ)^8))^3 = (446^2/37^3:ℝ)*k^8 by field_simp; ring]
    rw [mul_comm (393:ℝ),mul_div_assoc,mul_comm ((k:ℝ)^8)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hd : (a:ℝ)*(3/((k:ℝ)^14)^2) ≤ (k:ℝ)^8/1000 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [show (446*(k:ℝ)^16)^2*(3/((k:ℝ)^14)^2) = 596748*(k:ℝ)^4 by field_simp; ring]
    have hl : (596748000:ℝ) ≤ (k:ℝ)^4 := by
      exact_mod_cast le_trans (by decide : 596748000 ≤ 1530000^4) (Nat.pow_le_pow_left hk _)
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*((k:ℝ)^8))
  push_cast at ht
  linarith only [ht,hc,hd,show (100000000:ℝ) ≤ (k:ℝ)^8 by exact_mod_cast hr]
end Exchange.Counting.Blocks.SharpLog
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.SharpLog
open Quant LightCount
variable {n Q t k u : ℕ}
lemma restrictTo {r m : ℕ} (s : Finset (Fin m)) (h : r ≤ s.card) :
    ∃ e : Fin r ↪ Fin m, ∀ i, e i ∈ s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥s by simpa [Fintype.card_coe])
  exact ⟨⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩,
    fun i => (e i).property⟩

lemma splitMatching (E : Graph n) (Z : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (cover : ∀ i j, i ≠ j → E i j → i ∈ Z ∨ j ∈ Z ∨ (i,j) ∈ F)
    (y : Pick n Q) (h : matched E y (14*t)) :
    (∃ u : Fin (2*t) → ↥Z, valid (vertex Z) y u) ∨
    (∃ u : Fin (12*t) → ↥F, valid (ends F) y u) := by
  obtain ⟨g,hg⟩ := h
  have pick : ∀ i b, chosen y (g (i,b)) := by
    intro i b
    cases b
    · exact (hg i).1
    · exact (hg i).2.1
  let S := univ.filter fun i => ∃ b, g (i,b) ∈ Z
  by_cases hs : 2*t ≤ S.card
  · left
    obtain ⟨e,he⟩ := restrictTo S hs
    choose b hb using (show ∀ i, ∃ b, g (e i,b) ∈ Z from
      fun i => (mem_filter.mp (he i)).2)
    refine ⟨fun i => ⟨_,hb i⟩, ?_, fun p => pick (e p.1) (b p.1)⟩
    intro p q eq
    exact Prod.ext (e.injective (congrArg Prod.fst (g.injective eq))) (Subsingleton.elim _ _)
  · right
    have hc : 12*t ≤ Sᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      omega
    obtain ⟨e,he⟩ := restrictTo Sᶜ hc
    have hf : ∀ i, (g (e i,false), g (e i,true)) ∈ F := by
      intro i
      have out : ∀ b, g (e i,b) ∉ Z := fun b hb =>
        mem_compl.mp (he i) (mem_filter.mpr ⟨mem_univ _,b,hb⟩)
      exact ((cover _ _ (g.injective.ne (by simp)) (hg (e i)).2.2).resolve_left
        (out false)).resolve_left (out true)
    let u : Fin (12*t) → ↥F := fun i => ⟨_,hf i⟩
    have eq : slots (ends F) u = fun p => g (e p.1,p.2) := by
      funext p
      rcases p with ⟨i,_|_⟩ <;> rfl
    refine ⟨u,?_⟩
    unfold valid
    rw [eq]
    refine ⟨?_,fun p => pick _ _⟩
    intro p q hq
    have hp := g.injective hq
    exact Prod.ext (e.injective (congrArg Prod.fst hp)) (by simpa using congrArg Prod.snd hp)

lemma lightCost (hu : 0 < u) (hk : k = 2*u) (ht : k^8 = 7*t)
    (E : Graph n) (h : light E k) :
    avg (fun y : Pick n (37*k^8) => ind (matched E y (2*k^8))) ≤ (1/(u:ℝ))^(12*t) := by
  obtain ⟨Z,F,hZ,hF,cover⟩ := h
  have hp : 0 < k := by omega
  have tp : 0 < t := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at ht
    exact (pow_pos hp 8).ne' ht)
  let Q := 37*k^8
  haveI : NeZero Q := ⟨by dsimp only [Q]; positivity⟩
  have hz : 8*u^6*Fintype.card ↥Z ≤ (2*t)*Q^Fintype.card Unit := by
    rw [Fintype.card_coe,Fintype.card_unit,pow_one]
    apply (Nat.mul_le_mul_left _ hZ).trans
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7)
    dsimp only [Q]
    rw [← mul_assoc 7 (2*t),mul_left_comm 7 2,← ht,hk]
    ring_nf
    gcongr; norm_num
  have hf : 8*u*Fintype.card ↥F ≤ (12*t)*Q^Fintype.card Bool := by
    rw [Fintype.card_coe,Fintype.card_bool]
    apply (Nat.mul_le_mul_left _ hF).trans
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7)
    dsimp only [Q]
    rw [← mul_assoc 7 (12*t),mul_left_comm 7 12,← ht,hk]
    ring_nf
    gcongr; norm_num
  let V := fun y : Pick n Q => ∃ v : Fin (2*t) → ↥Z, valid (vertex Z) y v
  let W := fun y : Pick n Q => ∃ v : Fin (12*t) → ↥F, valid (ends F) y v
  rw [show 2*k^8 = 14*t by omega]
  refine le_trans (avg_mono (g := fun y => ind (V y) + ind (W y)) ?_) ?_
  · intro y
    by_cases hm : matched E y (14*t)
    · rw [show ind _ = 1 from if_pos hm]
      rcases splitMatching E Z F cover y hm with hv|hw
      · exact le_trans (le_of_eq (show ind (V y) = 1 from if_pos hv).symm) (le_add_of_nonneg_right (ind_pos _))
      · exact le_trans (le_of_eq (show ind (W y) = 1 from if_pos hw).symm) (le_add_of_nonneg_left (ind_pos _))
    · rw [show ind _ = 0 from if_neg hm]
      exact add_nonneg (ind_pos _) (ind_pos _)
  · have hadd := add_le_add (bound (vertex Z) (pow_pos hu 6) hz) (bound (ends F) hu hf)
    simp only [avg,sum_add_distrib,add_div,V,W,Nat.cast_pow] at hadd ⊢
    refine hadd.trans ?_
    have smallPow (m : ℕ) (hm : 0 < m) : 1/(2:ℝ)^m ≤ 1/2 := by
      rw [← one_div_pow]
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        (show 1 ≤ m from hm)
    rw [← one_div_mul_one_div,← one_div_mul_one_div (a := (2:ℝ)) (b := (u:ℝ)),mul_pow,mul_pow,
      ← one_div_pow,← pow_mul,show 6*(2*t) = 12*t by ring,one_div_pow,← add_mul,one_div_pow]
    exact mul_le_of_le_one_left (by positivity) (by linarith [smallPow (2*t) (by positivity), smallPow (12*t) (by positivity)])

private theorem weightedPositive (hk1 : 1 ≤ k) (F : Finset (Fin n × Fin n))
    (hf : ∀ e ∈ F, e.1 ≠ e.2) (hc : F.card = k^23)
    (hd : ∀ v, (incident F v).card ≤ k^13) (z : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1) :
    (k:ℝ)^9 / 32768 * (∑ x : Dye n (k^14), wt (subEdges F) z x) ≤
      ∑ x : Dye n (k^14), (hits (subEdges F) x : ℝ) * wt (subEdges F) z x := by
  have hM : 0 < k^14 := pow_pos (show 0 < k from hk1) _
  have h := weighted_hits_general hM F hf
    (by rw [hc, ← pow_mul]; exact Nat.pow_le_pow_right hk1 (by decide))
    (fun v => (hd v).trans (Nat.pow_le_pow_right hk1 (by decide))) z hz hz'
  rw [hc, Nat.cast_pow, Nat.cast_pow] at h
  apply le_of_mul_le_mul_left _ (show 0 < 32768 * (k:ℝ)^14 by positivity)
  unfold Insertion.total at h
  linarith only [h]

-- Compare the gain to its endpoint value, retaining linear growth by Bernoulli.
private lemma linearGain (x : ℝ) (hx : 1530000 ≤ x) :
    x/2 ≤ (1 + 7*x/(786432*4096))^4096 := by
  let c : ℝ := 1 + 7*1530000/(786432*4096)
  let d := (x-1530000)/500000000
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hc : 765000 ≤ c^4096 := by
    rw [show 4096 = 512*8 by decide, pow_mul]
    exact le_trans (by norm_num : (765000:ℝ) ≤ (546/100:ℝ)^8)
      (pow_le_pow_left (by norm_num) (by dsimp only [c]; norm_num) _)
  have h := one_add_mul_le_pow (show -2 ≤ d by linarith only [hd]) 4096
  push_cast at h
  calc
    _ ≤ 765000 * (1 + 4096*d) := by dsimp only [d]; linarith only [hx]
    _ ≤ c^4096 * (1+d)^4096 := mul_le_mul hc h (by positivity) (by dsimp only [c]; positivity)
    _ = (c*(1+d))^4096 := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left (by dsimp only [c]; positivity) (by norm_num [c,d]; linarith only [hx]) _

lemma denseCost (hk : 1530000 ≤ k) (hu : k = 2*u) (ht : k^8 = 7*t)
    (E : Graph n) (h : ¬light E k) :
    avg (fun x : Dye n (k^14) => (1/2:ℝ)^hits E x) ≤ (1/(u:ℝ))^(12*t) := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have up : 0 < u := by omega
  have tp : 0 < t := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at ht
    exact (pow_pos hp 8).ne' ht)
  obtain ⟨F,hf,hc,hd⟩ := dense_subgraph hp E h
  have H := mass_gain (4096*(12*t)) (by positivity) (subEdges F)
    (weightedPositive hp F (fun e he => (hf e he).1) hc hd)
  refine (avg_of_mass hp E F (fun e he => (hf e he).2) (by positivity) H).trans ?_
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_mul _ 4096 (12*t)]
  apply pow_le_pow_left (by positivity)
  have he : (k:ℝ)^8 = 7*t := by exact_mod_cast ht
  have hu' : (k:ℝ) = 2*u := by exact_mod_cast hu
  push_cast
  rw [pow_succ (k:ℝ) 8,he]
  rw [show (k:ℝ)*(7*t) / (65536*(4096*(12*t))) = 7*(k:ℝ)/(786432*4096) by field_simp; ring]
  exact le_trans (by linarith only [hu']) (linearGain k (by exact_mod_cast hk))
end Exchange.Counting.Blocks.SharpLog
end
end

section
open BigOperators Finset MaxWidth
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
namespace Exchange.Counting.Blocks.SharpLog
open Quant Endgame
variable {n M Q r b k a : ℕ}
lemma collect {w L : ℕ} (P : Dye n M → Pick n Q → Prop) (E : Fin b → Graph n)
    (hc : 1/128 ≤ mean (fun x y => ind (P x y)))
    (hs : ∀ x y, P x y → 1 ≤ (2:ℝ)^L * ∑ i, cost (E i) r x y)
    (hg : ∀ i, mean (cost (E i) r : Dye n M → Pick n Q → ℝ) ≤ (1/(k:ℝ))^w)
    (hk : 0 < k) : k^w ≤ 128 * 2^L * b := by
  have hh : (1:ℝ)/128 ≤ 2^L * ((b:ℝ) * (1/k)^w) := by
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
  have ht := (div_le_div_iff (by norm_num : (0:ℝ) < 128)
    (by positivity : 0 < (k:ℝ)^w)).mp hh
  have he : (k:ℝ)^w ≤ 128 * 2^L * b := by linarith only [ht]
  exact_mod_cast he

theorem finiteBound [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2)
    {t u : ℕ} (hk : 1530000 ≤ k) (hu : k = 2*u) (ht : k^8 = 7*t)
    (lo : 445*k^16 ≤ n) (hi : n ≤ 446*k^16) :
    u^(12*t) ≤ 128 * 2^(9*k^8+5) * b := by
  obtain ⟨E,hE⟩ := SharpLog.net_cost_sharp net he
  have up : 0 < u := by omega
  have hr : 5 ≤ k^8 := (le_trans (by norm_num : 5 ≤ 1530000) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  haveI : NeZero (k^14) := ⟨by positivity⟩
  haveI : NeZero (37*k^8) := ⟨by positivity⟩
  refine collect (okSample (fun i => rowSupport (net.W₁ i)) (k^8)) E
    (success hk lo hi ha _) (fun x y => hE x y hr) (fun i => gate (E i) _ ?_) up
  by_cases h : light (E i) k
  · exact Or.inl (lightCost up hu ht _ h)
  · exact Or.inr (denseCost hk hu ht _ h)
end Exchange.Counting.Blocks.SharpLog
end

section
open Real MaxWidth
namespace Exchange.Counting.Blocks.SharpLog
variable {n b k t u : ℕ}

lemma window (hn : 2^338 ≤ n) :
    ∃ k u t : ℕ, 1530000 ≤ k ∧ k = 2*u ∧ k^8 = 7*t ∧ 445*k^16 ≤ n ∧ n ≤ 446*k^16 := by
  let P := fun w : ℕ => 445*(14*w)^16 ≤ n
  have bound : ∀ w, P w → w ≤ n := by
    intro w hw
    exact (Nat.le_mul_of_pos_left (by decide : 0 < 14)).trans
      ((Nat.le_self_pow (by decide : 16 ≠ 0) (14*w)).trans
      ((Nat.le_mul_of_pos_left (by decide : 0 < 445)).trans hw))
  have hs : P (109286) := by
    apply le_trans _ hn
    decide
  let w := Nat.findGreatest P n
  have hw : 109286 ≤ w := Nat.le_findGreatest (P := P) (bound _ hs) hs
  have hnext : ¬ P (w+1) := fun h =>
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self w) (bound _ h) h
  refine ⟨14*w,7*w,2*w*(14*w)^7,by linarith,by ring,by ring,
    Nat.findGreatest_spec (P := P) (bound _ hs) hs,?_⟩
  apply (le_of_not_ge hnext).trans
  have h := Endgame.step w 10000 10001 445 446 (by decide) (by linarith) (by decide)
  rw [mul_pow,mul_pow,mul_left_comm 445,mul_left_comm 446]
  exact Nat.mul_le_mul_left _ h

lemma logBound (hk : 1530000 ≤ k) (hu : k = 2*u) (ht : k^8 = 7*t)
    (lo : 445*k^16 ≤ n) (hi : n ≤ 446*k^16)
    (h : u^(12*t) ≤ 128 * 2^(9*k^8+5) * b) :
    sqrt n * (log n - 121 * log 2) * 25 / 4928 < log b := by
  have up : 0 < u := by omega
  have np : 0 < n := lt_of_lt_of_le (by positivity) lo
  have bp : 0 < b := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at h; exact (pow_pos up _).not_le h)
  have hr : 12 ≤ k^8 := (le_trans (by norm_num : 12 ≤ 1530000) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  have hb : u^(12*t) ≤ 2^(10*k^8)*b := by
    apply h.trans
    apply Nat.mul_le_mul_right
    rw [show 128 = 2^7 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith)
  have L := log_le_log (by positivity : 0 < (u:ℝ)^(12*t))
    (show (u:ℝ)^(12*t) ≤ 2^(10*k^8)*(b:ℝ) by exact_mod_cast hb)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at L
  push_cast at L
  have H : log k = log 2 + log u := by
    rw [hu,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) (by positivity)]
  have T : (k:ℝ)^8 = 7*t := by exact_mod_cast ht
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have K := log_le_log (by positivity : 0 < (2:ℝ)^20)
    (show (2:ℝ)^20 ≤ k by exact_mod_cast (le_trans (by decide : 2^20 ≤ 1530000) hk))
  rw [log_pow] at K
  push_cast at K
  have N := log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ 2^9*(k:ℝ)^16 by
      exact_mod_cast hi.trans (Nat.mul_le_mul_right _ (by decide : 446 ≤ 2^9)))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at N
  push_cast at N
  have S : sqrt n ≤ 528/25*(k:ℝ)^8 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul]
    exact (show (n:ℝ) ≤ 446*(k:ℝ)^16 by exact_mod_cast hi).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have A : 12*(k:ℝ)^8*(log k - 7*log 2) < 7*log b := by
    rw [H,T]
    rw [T] at L
    have tp : 0 < (t:ℝ) := by
      have : 0 < (k:ℝ)^8 := by positivity
      linarith
    linarith only [L,mul_pos tp h2]
  linarith only [A,mul_le_mul_of_nonneg_left N (sqrt_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right S (show 0 ≤ log k - 7*log 2 by linarith only [K,h2])]
end Exchange.Counting.Blocks.SharpLog

namespace MaxWidth
open Exchange.Counting.Blocks.SharpLog
variable {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2)

theorem quadratic_log_sharp_uniform (hn : 2^338 ≤ n) :
    sqrt n * (log n - 121 * log 2) * 25 / 4928 < log b := by
  obtain ⟨k,u,t,hk,hu,ht,lo,hi⟩ := window hn
  exact logBound hk hu ht lo hi (finiteBound net he ha hk hu ht lo hi)

theorem quadratic_log_sharp (hn : 2^1300 ≤ n) :
    sqrt n * (log n - 121 * log 2) * 25 / 4928 < log b :=
  quadratic_log_sharp_uniform net he ha
    ((Nat.pow_le_pow_right (by decide) (by decide : 338 ≤ 1300)).trans hn)

theorem quadratic_log_200 (hn : 2^8403 ≤ n) :
    sqrt n * log n / 200 < log b := by
  apply lt_of_le_of_lt _ (quadratic_log_sharp net he ha
    ((Nat.pow_le_pow_right (by decide) (by decide : 1300 ≤ 8403)).trans hn))
  have L := log_le_log (by positivity : 0 < (2:ℝ)^8403)
    (show (2:ℝ)^8403 ≤ n by exact_mod_cast hn)
  rw [log_pow] at L
  push_cast at L
  linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (n:ℝ)),
    mul_nonneg (sqrt_nonneg (n:ℝ)) (log_pos (by norm_num : (1:ℝ) < 2)).le]

theorem quadratic_log_198 (hn : 2^27225 ≤ n) :
    sqrt n * log n / 198 < log b := by
  apply lt_of_le_of_lt _ (quadratic_log_sharp net he ha
    ((Nat.pow_le_pow_right (by decide) (by decide : 1300 ≤ 27225)).trans hn))
  have L := log_le_log (by positivity : 0 < (2:ℝ)^27225)
    (show (2:ℝ)^27225 ≤ n by exact_mod_cast hn)
  rw [log_pow] at L
  push_cast at L
  linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (n:ℝ))]
end MaxWidth
end
