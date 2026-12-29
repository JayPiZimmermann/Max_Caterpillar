import Proof.MaxWidth.Sampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Colour classes, independent picks and good outcomes -/

section
open MaxWidth
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant

variable {n M Q : ℕ}

abbrev Dye (n M : ℕ) := Fin n → Fin (64*M)
abbrev Pick (n Q : ℕ) := Fin n → Fin Q

def lower (x : Dye n M) (j : Fin M) (i : Fin n) : Prop := (x i).val = j.val
def chosen (y : Pick n Q) (i : Fin n) : Prop := (y i).val = 0

def triple (R : Finset (Fin n)) (y : Pick n Q) : Prop :=
  3 ≤ R.card ∧ ∀ i ∈ R, chosen y i

def dirty (R : Finset (Fin n)) (x : Dye n M) (y : Pick n Q) : Prop :=
  (∀ i ∈ R, chosen y i ∨ ∃ j, lower x j i) ∧
  ∃ (j : Fin M) (a b : Fin n), a ∈ R ∧ b ∈ R ∧ a ≠ b ∧ lower x j a ∧ lower x j b ∧
    ((∃ c ∈ R, c ≠ a ∧ c ≠ b ∧ lower x j c) ∨
     (∃ c ∈ R, ∃ d ∈ R, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
       ((chosen y c ∧ chosen y d) ∨ ∃ l, lower x l c ∧ lower x l d)))

def good {a : ℕ} (R : Fin a → Finset (Fin n)) (r : ℕ) (x : Dye n M) (y : Pick n Q) :=
  12*r ≤ (univ.filter (chosen y)).card ∧
  (univ.filter fun i => triple (R i) y).card ≤ r ∧
  (univ.filter fun i => dirty (R i) x y).card ≤ r

abbrev Graph (n : ℕ) := Fin n → Fin n → Prop

def hits (E : Graph n) (x : Dye n M) :=
  (univ.filter fun j => ∃ a b, a ≠ b ∧ E a b ∧ lower x j a ∧ lower x j b).card

def matched (E : Graph n) (y : Pick n Q) (t : ℕ) : Prop :=
  ∃ g : Fin t × Bool ↪ Fin n, ∀ i, chosen y (g (i,false)) ∧ chosen y (g (i,true)) ∧
    E (g (i,false)) (g (i,true))

def cost (E : Graph n) (r : ℕ) (x : Dye n M) (y : Pick n Q) : ℝ :=
  (1/2:ℝ)^(hits E x) * ind (matched E y (2*r))

def mean {n M Q : ℕ} (f : Dye n M → Pick n Q → ℝ) :=
  avg (fun x => avg (f x))

def sizes (k n : ℕ) := 2^20*k^16 ≤ n ∧ n ≤ 2^21*k^16

def light (E : Graph n) (k : ℕ) : Prop :=
  ∃ (Z : Finset (Fin n)) (F : Finset (Fin n × Fin n)), Z.card ≤ 2*k^10 ∧ F.card ≤ k^23 ∧
    ∀ i j, i ≠ j → E i j → i ∈ Z ∨ j ∈ Z ∨ (i,j) ∈ F

end Exchange.Counting.Blocks
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
namespace GoodBudget
variable {n a Q M r : ℕ}

lemma decay_bound {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) :
    (1 + m*p) * (1-p)^m ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (a := p) (by linarith) m)
    (pow_nonneg (sub_nonneg.mpr h1) m)).trans ?_
  rw [← mul_pow]
  exact pow_le_one _ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)

lemma tail_num (hQ : 0 < Q) (hr : 2048 ≤ r) (hn : 4*Q*(4*r) ≤ n) :
    (1 - 1/(16*(Q:ℝ)))^n ≤ (15/16:ℝ)^(12*r) * (1/128) := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  let p := 1/(16*(Q:ℝ))
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have h1 : p ≤ 1 := by dsimp only [p]; rw [div_le_iff (by positivity)]; linarith
  have hb := decay_bound hp h1 (4*Q)
  rw [show (↑(4*Q:ℕ):ℝ)*p = 1/4 by dsimp only [p]; push_cast; field_simp; ring] at hb
  have hc := decay_bound (show (0:ℝ) ≤ 1/64 by norm_num) (by norm_num) (4*r)
  have ht : (1-1/64:ℝ)^(4*r) ≤ 1/128 := by
    have hh : (2048:ℝ) ≤ r := by exact_mod_cast hr
    push_cast at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg
      (show (0:ℝ) ≤ 1-1/64 by norm_num) (4*r))]
  calc
    _ ≤ (1-p)^(4*Q*(4*r)) := pow_le_pow_of_le_one (by linarith : 0 ≤ 1-p)
      (by linarith) hn
    _ ≤ ((15/16:ℝ)^3*(1-1/64))^(4*r) := by
      rw [pow_mul]
      exact pow_le_pow_left (pow_nonneg (by linarith) _) (by linarith) _
    _ ≤ _ := by
      rw [mul_pow,← pow_mul,show 3*(4*r) = 12*r by ring]
      exact mul_le_mul_of_nonneg_left ht (by positivity)

lemma tail [NeZero Q] (hr : 2048 ≤ r) (hn : 4*Q*(4*r) ≤ n) :
    avg (fun y : Pick n Q => ind (¬12*r ≤ (univ.filter (chosen y)).card)) ≤ 1/128 := by
  let f := fun j : Fin Q => if j.val = 0 then (15/16:ℝ) else 1
  have hf : avg f = 1-1/(16*(Q:ℝ)) := by
    have h : f = fun j => 1 - if j = 0 then (1/16:ℝ) else 0 := by
      funext j
      simp only [f,Fin.ext_iff,Fin.val_zero]
      by_cases hj : j.val = 0 <;> norm_num [hj]
    rw [h,avg,sum_sub_distrib]
    simp [card_univ]
    have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
    field_simp
    ring_nf
    simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (15/16:ℝ)^(12*r))
  rw [← avg_mul]
  refine le_trans (avg_mono (g := fun y => ∏ i : Fin n, f (y i)) ?_) ?_
  · intro y
    have he : ∀ i, f (y i) = if chosen y i then (15/16:ℝ) else 1 := by
      intro i; by_cases hi : chosen y i <;> simp [f,chosen] at hi ⊢ <;> simp [hi]
    simp only [he]
    rw [← prod_filter,prod_const]
    unfold ind
    split
    · rename_i h
      rw [mul_one]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge h)
    · rw [mul_zero]; positivity
  · rw [avg_iid (fun _ : Fin n => f)]
    simpa [hf,card_univ] using tail_num (Nat.pos_of_ne_zero (NeZero.ne Q)) hr hn

lemma captured [NeZero Q] (R : Finset (Fin n)) :
    avg (fun y : Pick n Q => ind (triple R y)) ≤ (1/(Q:ℝ))^3 := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  by_cases h : 3 ≤ R.card
  · let f := fun (i : Fin n) (j : Fin Q) => if i ∈ R then
      (if j = 0 then (1:ℝ) else 0) else 1
    refine le_trans (avg_mono (g := fun y => ∏ i, f i (y i)) ?_) ?_
    · intro y
      by_cases ht : triple R y
      · rw [show ind (triple R y) = 1 from if_pos ht]
        apply le_of_eq
        symm
        apply prod_eq_one
        intro i _
        by_cases hi : i ∈ R
        · have hz : y i = 0 := Fin.ext (ht.2 i hi)
          simp [f,hi,hz]
        · simp [f,hi]
      · rw [show ind (triple R y) = 0 from if_neg ht]
        apply prod_nonneg
        intro i _
        simp only [f]
        split_ifs <;> norm_num
    · rw [avg_iid f]
      have he : ∀ i, avg (f i) = if i ∈ R then 1/(Q:ℝ) else 1 := by
        intro i
        by_cases hi : i ∈ R
        · simp [f,hi,avg]
        · simp [f,hi,avg_const]
      simp only [he,← prod_filter,prod_const,filter_mem_eq_inter,univ_inter]
      apply pow_le_pow_of_le_one (by positivity) _ h
      rw [div_le_iff (by positivity),one_mul]
      exact_mod_cast hQ
  · simp [ind,triple,h,avg_const]

lemma charge (R : Fin a → Finset (Fin n)) (x : Dye n M) (y : Pick n Q) :
    (r:ℝ) ≤ r * ind (good R r x y) +
      r * ind (¬12*r ≤ (univ.filter (chosen y)).card) +
      (∑ i, ind (triple (R i) y)) + ∑ i, ind (dirty (R i) x y) := by
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold good
  split_ifs with h t t
  all_goals push_cast
  all_goals first | linarith | skip
  all_goals
    simp only [not_and_or,not_not] at *
    rcases h with h | h | h
    · contradiction
    · have hh : (r:ℝ) ≤ ↑(univ.filter fun i => triple (R i) y).card :=
        by exact_mod_cast le_of_not_ge h
      linarith
    · have hh : (r:ℝ) ≤ ↑(univ.filter fun i => dirty (R i) x y).card :=
        by exact_mod_cast le_of_not_ge h
      linarith

lemma total [NeZero Q] [NeZero M] (R : Fin a → Finset (Fin n))
    (hr : 2048 ≤ r) (hn : 4*Q*(4*r) ≤ n) {d : ℝ}
    (hd : ∀ i, mean (fun (x : Dye n M) (y : Pick n Q) => ind (dirty (R i) x y)) ≤ d) :
    (r:ℝ) ≤ r * mean (fun (x : Dye n M) (y : Pick n Q) => ind (good R r x y)) +
      r * (1/128:ℝ) + a * (1/(Q:ℝ))^3 + a*d := by
  let X := Dye n M × Pick n Q
  have ht := avg_mono (f := fun _ : X => (r:ℝ))
    (g := fun z => r * ind (good R r z.1 z.2) +
      r * ind (¬12*r ≤ (univ.filter (chosen z.2)).card) +
      (∑ i, ind (triple (R i) z.2)) + ∑ i, ind (dirty (R i) z.1 z.2))
    (fun z => charge R z.1 z.2)
  rw [avg_const,mean_add,mean_add,mean_add,avg_mul,avg_mul,avg_swap,avg_swap] at ht
  refine ht.trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · exact le_of_eq (congrArg (fun u : ℝ => r*u) (avg_pair (fun (x : Dye n M) (y : Pick n Q) => ind (good R r x y))))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [avg_pair (fun (_ : Dye n M) (y : Pick n Q) =>
      ind (¬12*r ≤ (univ.filter (chosen y)).card)),avg_const]
    exact tail hr hn
  · have hb := sum_le_sum (s := univ) (fun i _ => captured (Q := Q) (R i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    rw [avg_pair (fun (_ : Dye n M) (y : Pick n Q) => ind (triple (R i) y)),avg_const]
  · have hb := sum_le_sum (s := univ) (fun i _ => hd i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    refine le_trans (sum_le_sum fun i _ => ?_) hb
    exact le_of_eq (avg_pair (fun (x : Dye n M) (y : Pick n Q) => ind (dirty (R i) x y)))

lemma costs {k c : ℕ} (hc : c ≤ 31) (hk : 2^80 ≤ k) (hn : sizes k n) (ha : a ≤ c*n^2) :
    (a:ℝ) * (1/(2^16*(k:ℝ)^8))^3 ≤ c*(k:ℝ)^8/64 ∧
    (a:ℝ) * (1024/((k:ℝ)^14)^2) ≤ (k:ℝ)^8/128 := by
  have hb : (a:ℝ) ≤ c*(2^21*(k:ℝ)^16)^2 := by
    exact_mod_cast ha.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_of_le_left hn.2 2))
  constructor
  · refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  · refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    have hc' : (c:ℝ) ≤ 32 := by exact_mod_cast hc.trans (by norm_num : 31 ≤ 32)
    have hl : (2:ℝ)^64 ≤ (k:ℝ)^4 := by
      exact_mod_cast (le_trans (by norm_num : (2:ℕ)^64 ≤ (2^80)^4)
        (Nat.pow_le_pow_of_le_left hk 4))
    calc
      _ ≤ 32*(2^21*(k:ℝ)^16)^2 * (1024/((k:ℝ)^14)^2) := by gcongr
      _ = 2^64 * (k:ℝ)^4 / 128 := by field_simp; ring
      _ ≤ (k:ℝ)^4 * (k:ℝ)^4 / 128 :=
        div_le_div_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl (by positivity)) (by norm_num)
      _ = _ := by ring

theorem of_dirty {k c : ℕ} (hc : c ≤ 31) (hk : 2^80 ≤ k) (hn : sizes k n) (ha : a ≤ c*n^2)
    (R : Fin a → Finset (Fin n))
    (hd : ∀ i, mean (fun (x : Dye n (k^14)) (y : Pick n (2^16*k^8)) =>
      ind (dirty (R i) x y)) ≤ 1024/((k:ℝ)^14)^2) :
    (63-(c:ℝ))/64 ≤ mean (fun (x : Dye n (k^14)) (y : Pick n (2^16*k^8)) =>
      ind (good R (k^8) x y)) := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  letI : NeZero k := ⟨hp.ne'⟩
  have hr : 2048 ≤ k^8 := le_trans (by norm_num : 2048 ≤ (2^80:ℕ)^8)
    (Nat.pow_le_pow_of_le_left hk 8)
  have hs : 4*(2^16*k^8)*(4*k^8) ≤ n := by
    rw [show 4*(2^16*k^8)*(4*k^8) = 2^20*k^16 by ring]
    exact hn.1
  have ht := total R hr hs hd
  push_cast at ht
  obtain ⟨htop,hd'⟩ := costs hc hk hn ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)^8)
  linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 8]
end GoodBudget
end Exchange.Counting.Blocks
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
namespace Row
variable {A I : Type} [Fintype A] [Fintype I]

def prob (P : A → Prop) := avg fun z => ind (P z)

lemma mono {P T : A → Prop} (h : ∀ z, P z → T z) : prob P ≤ prob T := by
  apply avg_mono
  intro z
  by_cases hp : P z
  · simp [ind,hp,h z hp]
  · simpa [ind,hp] using ind_pos (T z)

lemma union {P : A → Prop} (T : I → A → Prop) {b : ℝ}
    (h : ∀ z, P z → ∃ i, T i z) (hb : ∀ i, prob (T i) ≤ b) :
    prob P ≤ Fintype.card I * b := by
  calc
    _ ≤ avg (fun z => ∑ i, ind (T i z)) := by
      apply avg_mono
      intro z
      by_cases hp : P z
      · obtain ⟨i,hi⟩ := h z hp
        exact (show ind (P z) ≤ ind (T i z) by simp [ind,hp,hi]).trans
          (single_le_sum (f := fun i => ind (T i z)) (fun _ _ => ind_pos _) (mem_univ i))
      · simp only [ind,hp,if_false]
        exact sum_nonneg fun i _ => ind_pos (T i z)
    _ = ∑ i, prob (T i) := avg_swap (fun z i => ind (T i z))
    _ ≤ ∑ _i : I, b := sum_le_sum fun i _ => hb i
    _ = _ := by simp [card_univ]

lemma either {P U V : A → Prop} {b c : ℝ}
    (h : ∀ z, P z → U z ∨ V z) (hu : prob U ≤ b) (hv : prob V ≤ c) :
    prob P ≤ b+c := by
  refine le_trans (b := prob U + prob V) ?_ (add_le_add hu hv)
  unfold prob avg
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_le_of_nonneg _ (by positivity)
  apply sum_le_sum
  intro z _
  by_cases hp : P z
  · rcases h z hp with hu'|hv'
    · simpa [ind,hp,hu'] using ind_pos (V z)
    · simpa [ind,hp,hv'] using ind_pos (U z)
  · simpa [ind,hp] using add_nonneg (ind_pos (U z)) (ind_pos (V z))

variable {n : ℕ} [Nonempty A]
def marginal (P : (Fin n → A) → Prop) (i : Fin n) :=
  prob fun t => ∃ z, P z ∧ z i = t

lemma marginal_le {P : (Fin n → A) → Prop} {i : Fin n} {T : A → Prop}
    (h : ∀ z, P z → T (z i)) : marginal P i ≤ prob T := by
  apply mono
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

lemma independent (P : (Fin n → A) → Prop) (R : Finset (Fin n)) :
    prob P ≤ ∏ i in R, marginal P i := by
  let f := fun (i : Fin n) (t : A) => ind (i ∈ R → ∃ z, P z ∧ z i = t)
  calc
    _ ≤ avg (fun z : Fin n → A => ∏ i, f i (z i)) := by
      apply avg_mono
      intro z
      by_cases hz : P z
      · have he : ∀ i, f i (z i) = 1 := fun i =>
          if_pos (fun _ => ⟨z,hz,rfl⟩)
        simp only [he,prod_const_one]; simp [ind,hz]
      · rw [show ind (P z) = 0 from if_neg hz]
        exact prod_nonneg fun _ _ => ind_pos _
    _ = ∏ i, avg (f i) := avg_iid f
    _ = ∏ i in R, avg (f i) := by
      symm
      apply prod_subset (subset_univ _)
      intro i _ hi
      simp [f,hi,ind,avg_const]
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      simp [f,hi,marginal,prob]

def budget (P : (Fin n → A) → Prop) (S : Finset (Fin n)) :=
  (∏ i in S, marginal P i) * 16^S.card

lemma take_one {P : (Fin n → A) → Prop} {S : Finset (Fin n)} {i : Fin n}
    {b c : ℝ} (hi : i ∈ S) (h : marginal P i ≤ 1/16*b)
    (ht : budget P (S.erase i) ≤ c) (hb : 0 ≤ b) : budget P S ≤ b*c := by
  have he : budget P S = (16*marginal P i)*budget P (S.erase i) := by
    unfold budget
    rw [← prod_erase_mul S _ hi, ← card_erase_add_one hi, pow_succ]
    ring
  rw [he]
  apply mul_le_mul (by linarith) ht _ hb
  unfold budget
  apply mul_nonneg _ (by positivity)
  apply prod_nonneg
  intro j _
  unfold marginal prob avg
  exact div_nonneg (sum_nonneg fun _ _ => ind_pos _) (by positivity)

lemma rest {P : (Fin n → A) → Prop} {S : Finset (Fin n)}
    (h : ∀ i ∈ S, marginal P i ≤ 1/16) : budget P S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [budget]
  | @insert i S hi ih =>
    have ht := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa using take_one (P := P) (S := insert i S) (b := 1) (c := 1)
      (mem_insert_self i S) (by simpa using h i (mem_insert_self i S))
      (by simpa [hi] using ht) (by norm_num)

end Row
end Exchange.Counting.Blocks
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
open Row
namespace Flex
variable {q k : ℕ} [NeZero q] [NeZero k]
abbrev C (k : ℕ) := Fin (64*k^14)
abbrev Y (q k : ℕ) := Fin (q*k^8)
abbrev Z (q k : ℕ) := C k × Y q k
def col (j : Fin (k^14)) (t : Z q k) := t.1.val = j.val
def top (t : Z q k) := t.2.val = 0
def ok (t : Z q k) := top t ∨ ∃ j, col j t

lemma col_cost (j : Fin (k^14)) : prob (@col q k j) ≤ 1/32 * (1/(k:ℝ)^14) := by
  let a : C k := ⟨j.val,lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left (by decide))⟩
  have he : prob (@col q k j) = 1/(64*(k:ℝ)^14) := by
    unfold prob
    rw [avg_pair (fun x y => ind (@col q k j (x,y)))]
    have hh : ∀ x : C k, x.val = j.val ↔ x = a := fun x => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [col,hh,avg_const]
    unfold avg
    rw [sum_eq_single a]
    · simp [ind,C]
    · intro b _ hb; simp [ind,hb]
    · simp
  rw [he]
  rw [show (1:ℝ)/(64*k^14) = 1/64 * (1/(k:ℝ)^14) by ring]
  gcongr; norm_num

lemma top_cost (hq : 32 ≤ q) : prob (@top q k) ≤ 1/32 * (1/(k:ℝ)^7) := by
  have he : prob (@top q k) = 1/((q:ℝ)*(k:ℝ)^8) := by
    unfold prob
    rw [avg_pair (fun x y => ind (@top q k (x,y)))]
    simp only [top,avg_const]
    have hh : ∀ y : Y q k, y.val = 0 ↔ y = 0 := fun y => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [hh,avg,ind,sum_ite_eq',mem_univ,if_true,Y,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  rw [he]
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hp : 0 < (k:ℝ) := by linarith
  rw [div_mul_div_comm,one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (by exact_mod_cast hq) (by nlinarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hp.le 7)]) (by positivity) (by positivity)

lemma ok_cost (hq : 32 ≤ q) : prob (@ok q k) ≤ 1/16 := by
  have hc := union (P := fun t => ∃ j, @col q k j t) col (fun _ h => h) col_cost
  rw [Fintype.card_fin,Nat.cast_pow] at hc
  refine (either (P := @ok q k) (fun _ h => h) (top_cost hq) hc).trans ?_
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hu : 1/(k:ℝ)^7 ≤ 1 := (div_le_iff (by positivity)).2 (by
    simpa using one_le_pow_of_one_le hk 7)
  have he : (k:ℝ)^14 * (1/32 * (1/(k:ℝ)^14)) = 1/32 := by field_simp; ring
  rw [he]
  linarith

variable {n : ℕ} {R : Finset (Fin n)}
abbrev Sample (n q k : ℕ) := Fin n → Z q k

lemma force {P : Sample n q k → Prop} {S : Finset (Fin n)} {i : Fin n}
    {T : Z q k → Prop} {b c : ℝ} (hi : i ∈ S)
    (ht : prob T ≤ 1/32*b) (hz : ∀ z, P z → T (z i))
    (hr : budget P (S.erase i) ≤ c) (hb : 0 ≤ b := by positivity) :
    budget P S ≤ b*c :=
  take_one hi ((marginal_le hz).trans (ht.trans
    (mul_le_mul_of_nonneg_right (by norm_num) hb))) hr hb

lemma tail_cost (hq : 32 ≤ q) {P : Sample n q k → Prop} {S : Finset (Fin n)}
    (hs : S ⊆ R) (h : ∀ z, P z → ∀ i ∈ R, ok (z i)) :
    budget P S ≤ 1 :=
  rest fun i hi => (marginal_le (fun z hz => h z hz i (hs hi))).trans (ok_cost hq)

def pairAt (R : Finset (Fin n)) (a b : Fin n) (j : Fin (k^14)) (z : Sample n q k) :=
  (∀ i ∈ R, ok (z i)) ∧ a ≠ b ∧ col j (z a) ∧ col j (z b)

lemma pair_cost {P : Sample n q k → Prop} {a b : Fin n} {j : Fin (k^14)}
    {u : ℝ} (ha : a ∈ R) (hb : b ∈ R) (h : ∀ z, P z → pairAt R a b j z)
    (hr : ∀ z, P z → budget P ((R.erase a).erase b) ≤ u)
    (hu : 0 ≤ u := by positivity) :
    prob P ≤ (1/(k:ℝ)^14 * (1/(k:ℝ)^14 * u)) / 16^R.card := by
  by_cases hp : ∃ z, P z
  · obtain ⟨z,hz⟩ := hp
    refine (independent P R).trans ((le_div_iff (by positivity)).2 ?_)
    change budget P R ≤ _
    exact force ha (col_cost j) (fun w hw => (h w hw).2.2.1)
      (force (mem_erase.mpr ⟨(h z hz).2.1.symm,hb⟩) (col_cost j)
        (fun w hw => (h w hw).2.2.2) (hr z hz))
  · push_neg at hp
    have he : prob P = 0 := by simp [prob,avg,ind,hp]
    rw [he]
    positivity

def event (R : Finset (Fin n)) (a b c d : Fin n) (j : Fin (k^14)) (z : Sample n q k) :=
  pairAt R a b j z ∧ c ≠ a ∧ c ≠ b ∧
  (col j (z c) ∨ (d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
    ((top (z c) ∧ top (z d)) ∨ ∃ l, col l (z c) ∧ col l (z d))))

lemma event_cost (hq : 32 ≤ q) {a b c d : Fin n} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hd : d ∈ R) (j : Fin (k^14)) :
    prob (event (q := q) R a b c d j) ≤ 3 / ((k:ℝ)^14)^3 / 16^R.card := by
  let B := fun z => pairAt (q := q) R a b j z ∧ c ≠ a ∧ c ≠ b
  let D := fun z => B z ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c
  let U := fun z => B z ∧ col j (z c)
  let V := fun z => D z ∧ top (z c) ∧ top (z d)
  let W := fun l z => D z ∧ col l (z c) ∧ col l (z d)
  let S := (R.erase a).erase b
  have mc : ∀ z, B z → c ∈ S := fun _ h =>
    mem_erase.mpr ⟨h.2.2,mem_erase.mpr ⟨h.2.1,hc⟩⟩
  have md : ∀ z, D z → d ∈ S.erase c := fun _ h =>
    mem_erase.mpr ⟨h.2.2.2,mem_erase.mpr ⟨h.2.2.1,mem_erase.mpr ⟨h.2.1,hd⟩⟩⟩
  have hs : S.erase c ⊆ R := (erase_subset _ _).trans
    ((erase_subset _ _).trans (erase_subset _ _))
  have ht := (erase_subset d (S.erase c)).trans hs
  have hu := pair_cost (P := U) (j := j) ha hb (fun _ h => h.1.1)
    (fun z hz => force (mc z hz.1) (col_cost j) (fun _ h => h.2)
      (tail_cost hq hs (fun _ h => h.1.1.1)))
  have hv := pair_cost (P := V) (j := j) ha hb (fun _ h => h.1.1.1)
    (fun z hz => force (mc z hz.1.1) (top_cost hq) (fun _ h => h.2.1)
      (force (md z hz.1) (top_cost hq) (fun _ h => h.2.2)
        (tail_cost hq ht (fun _ h => h.1.1.1.1))))
  have hw := union (P := fun z => ∃ l, W l z) W (fun _ h => h) (fun l =>
    pair_cost (P := W l) (j := j) ha hb (fun _ h => h.1.1.1)
      (fun z hz => force (mc z hz.1.1) (col_cost l) (fun _ h => h.2.1)
        (force (md z hz.1) (col_cost l) (fun _ h => h.2.2)
          (tail_cost hq ht (fun _ h => h.1.1.1.1)))))
  have hvw := either (P := fun z => V z ∨ ∃ l, W l z) (fun _ h => h) hv hw
  refine (either (P := event R a b c d j) ?_ hu hvw).trans ?_
  · rintro z ⟨h,ca,cb,hc'|⟨da,db,dc,hp|⟨l,hl⟩⟩⟩
    · exact Or.inl ⟨⟨h,ca,cb⟩,hc'⟩
    · exact Or.inr (Or.inl ⟨⟨⟨h,ca,cb⟩,da,db,dc⟩,hp⟩)
    · exact Or.inr (Or.inr ⟨l,⟨⟨h,ca,cb⟩,da,db,dc⟩,hl⟩)
  · rw [Fintype.card_fin,Nat.cast_pow]
    have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    apply le_of_eq
    field_simp
    ring

lemma tuple_bound (h : ℕ) : (h:ℝ)^4 ≤ 16^h := by
  have ht : (h:ℝ) + 1 ≤ 2^h := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) h]
  calc
    _ ≤ ((2:ℝ)^h)^4 := pow_le_pow_left (by positivity) (by linarith) _
    _ = _ := by rw [← pow_mul,mul_comm,pow_mul]; norm_num

def bad (R : Finset (Fin n)) (z : Sample n q k) :=
  dirty R (fun i => (z i).1) (fun i => (z i).2)

lemma bad_cost (hq : 32 ≤ q) (R : Finset (Fin n)) :
    prob (@bad q k n R) ≤ 3 / ((k:ℝ)^14)^2 := by
  let T := fun p : ↥R × ↥R × ↥R × ↥R × Fin (k^14) =>
    event (q := q) R p.1.val p.2.1.val p.2.2.1.val p.2.2.2.1.val p.2.2.2.2
  refine (union (P := @bad q k n R) T ?_ (fun p =>
    event_cost hq p.1.property p.2.1.property p.2.2.1.property p.2.2.2.1.property _)).trans ?_
  · rintro z ⟨hok,j,a,b,ha,hb,ab,ja,jb,h⟩
    have hab : pairAt R a b j z := ⟨hok,ab,ja,jb⟩
    rcases h with ⟨c,hc,ca,cb,jc⟩|⟨c,hc,d,hd,cd,ca,cb,da,db,hp⟩
    · exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨c,hc⟩,j),hab,ca,cb,Or.inl jc⟩
    · exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,j),hab,ca,cb,Or.inr ⟨da,db,cd.symm,hp⟩⟩
  · simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    calc
      _ = (R.card:ℝ)^4 * (3 / ((k:ℝ)^14)^2 / 16^R.card) := by field_simp; ring
      _ ≤ 16^R.card * (3 / ((k:ℝ)^14)^2 / 16^R.card) :=
        mul_le_mul_of_nonneg_right (tuple_bound _) (by positivity)
      _ = _ := by field_simp; ring

end Flex

theorem dirty_bound {n q k : ℕ} [NeZero q] (hq : 32 ≤ q) [NeZero k] (R : Finset (Fin n)) :
    mean (fun (x : Dye n (k^14)) (y : Pick n (q*k^8)) => ind (dirty R x y)) ≤
      3 / ((k:ℝ)^14)^2 := by
  let f := fun (x : Dye n (k^14)) (y : Pick n (q*k^8)) => ind (dirty R x y)
  unfold mean
  rw [← avg_pair f, ← avg_equiv (Equiv.arrowProdEquivProdArrow (Flex.C k) (Flex.Y q k) (Fin n))]
  exact Flex.bad_cost hq R

theorem dirty37 {n k : ℕ} [NeZero k] (R : Finset (Fin n)) :
    mean (fun (x : Dye n (k^14)) (y : Pick n (37*k^8)) => ind (dirty R x y)) ≤
      3 / ((k:ℝ)^14)^2 :=
  dirty_bound (by decide : 32 ≤ 37) R

theorem mean_dirty {n k : ℕ} (hk : 2^80 ≤ k) (R : Finset (Fin n)) :
    mean (fun (x : Dye n (k^14)) (y : Pick n (2^16*k^8)) => ind (dirty R x y)) ≤
      1024 / ((k:ℝ)^14)^2 := by
  haveI : NeZero k := ⟨(lt_of_lt_of_le (by positivity : 0 < 2^80) hk).ne'⟩
  exact (dirty_bound (by decide : 32 ≤ 2^16) R).trans (div_le_div_of_le_of_nonneg (by norm_num) (by positivity))

end Exchange.Counting.Blocks
end
end

section
namespace Exchange.Counting.Blocks
open Quant

/-- The probability budget also allows a constant multiple of quadratic width. -/
theorem mean_good_scaled {n a k c : ℕ} (hc : c ≤ 31) (hk : 2^80 ≤ k)
    (hn : sizes k n) (ha : a ≤ c*n^2) (R : Fin a → Finset (Fin n)) :
    (63-(c:ℝ))/64 ≤ mean (fun (x : Dye n (k^14)) (y : Pick n (2^16*k^8)) =>
      ind (good R (k^8) x y)) :=
  GoodBudget.of_dirty hc hk hn ha R (fun i => mean_dirty hk (R i))

end Exchange.Counting.Blocks
end
