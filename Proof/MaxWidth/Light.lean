import Proof.MaxWidth.Blocks

/-! # Light graphs seldom supply enough matched pairs -/

open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
namespace LightCount

variable {n Q r k : ℕ} {A I : Type}

def slots (v : A → I → Fin n) (u : Fin r → A) (p : Fin r × I) := v (u p.1) p.2

def valid (v : A → I → Fin n) (y : Pick n Q) (u : Fin r → A) :=
  Function.Injective (slots v u) ∧ ∀ p, chosen y (slots v u p)

lemma reorder [Fintype A] [Nonempty I] (v : A → I → Fin n) (y : Pick n Q) :
    (r.factorial : ℝ) * ind (∃ u : Fin r → A, valid v y u) ≤
      ∑ u : Fin r → A, ind (valid v y u) := by
  by_cases h : ∃ u : Fin r → A, valid v y u
  · rw [show ind _ = 1 from if_pos h, mul_one]
    obtain ⟨u,hi,hc⟩ := h
    let f := fun σ : Equiv.Perm (Fin r) => u ∘ σ
    have hf : Function.Injective f := by
      intro σ τ e
      apply Equiv.ext
      intro i
      let j : I := Classical.arbitrary I
      exact congrArg Prod.fst (hi (a₁ := (σ i,j)) (a₂ := (τ i,j))
        (congrArg (fun a => v a j) (congrFun e i)))
    calc
      _ = ∑ _σ : Equiv.Perm (Fin r), (1:ℝ) := by simp [card_univ,Fintype.card_perm]
      _ = ∑ u' in univ.image f, ind (valid v y u') := by
        rw [sum_image (fun _ _ _ _ e => hf e)]
        apply sum_congr rfl
        intro σ _
        exact (if_pos (show valid v y (f σ) from
          ⟨hi.comp (Equiv.prodCongr σ (Equiv.refl I)).injective,
            fun p => hc (σ p.1,p.2)⟩)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ind_pos _)
  · rw [show ind _ = 0 from if_neg h, mul_zero]
    exact sum_nonneg fun _ _ => ind_pos _

lemma fixed [Fintype I] [NeZero Q] (v : A → I → Fin n) (u : Fin r → A) :
    avg (fun y : Pick n Q => ind (valid v y u)) ≤
      1 / ((Q:ℝ)^Fintype.card I)^r := by
  by_cases hi : Function.Injective (slots v u)
  · let z : Fin r × I → Fin Q := fun _ => 0
    let w := fun x : Fin r × I → Fin Q => if x = z then (1:ℝ) else 0
    refine le_trans (avg_mono (g := fun y : Pick n Q => w (y ∘ slots v u)) ?_) ?_
    · intro y
      unfold ind
      split
      · next h => exact le_of_eq (if_pos (show y ∘ slots v u = z from
          funext fun p => Fin.ext (h.2 p))).symm
      · dsimp only [w]; split <;> norm_num
    · refine le_of_eq ((avg_sub (⟨slots v u,hi⟩ : Fin r × I ↪ Fin n) w).trans ?_)
      simp [avg,w,Fintype.card_fun,Fintype.card_prod,pow_mul, Nat.mul_comm r]
  · have h : ∀ y : Pick n Q, ind (valid v y u) = 0 := fun _ => if_neg (fun hv => hi hv.1)
    simp only [h,avg_const]
    positivity

lemma factorial_bound (r : ℕ) : r^r ≤ r.factorial * 4^r := by
  calc
    _ ≤ (2*r+1-r)^r := Nat.pow_le_pow_of_le_left (by omega) _
    _ ≤ (2*r).descFactorial r := Nat.pow_sub_le_descFactorial _ _
    _ = r.factorial * (2*r).choose r := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [show 4^r = 2^(2*r) by rw [pow_mul]; rfl,← Nat.sum_range_choose]
      exact single_le_sum (f := Nat.choose (2*r)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))

lemma bound [Fintype A] [Fintype I] [Nonempty I] [NeZero Q]
    (v : A → I → Fin n) (hk : 0 < k)
    (hs : 8*k*Fintype.card A ≤ r*Q^Fintype.card I) :
    avg (fun y : Pick n Q => ind (∃ u : Fin r → A, valid v y u)) ≤
      (1 / (2*(k:ℝ)))^r := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hf := Nat.factorial_pos r
  have h := avg_mono (fun y : Pick n Q => reorder (r := r) v y)
  rw [avg_mul, avg_swap (fun y (u : Fin r → A) => ind (valid v y u))] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r.factorial by exact_mod_cast hf)
  refine h.trans ((sum_le_sum (fun u _ => fixed v u)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc,mul_one,mul_one,
    div_le_div_iff (by positivity) (by positivity)]
  have hn : Fintype.card A ^ r * (2*k)^r ≤ r.factorial * (Q^Fintype.card I)^r := by
    apply le_of_mul_le_mul_right _ (show 0 < 4^r by positivity)
    calc
      _ = (8*k*Fintype.card A)^r := by rw [← mul_pow, ← mul_pow]; ring
      _ ≤ (r*Q^Fintype.card I)^r := Nat.pow_le_pow_of_le_left hs _
      _ = r^r * (Q^Fintype.card I)^r := mul_pow _ _ _
      _ ≤ _ := by
        rw [mul_right_comm r.factorial]
        exact Nat.mul_le_mul_right _ (factorial_bound r)
  exact_mod_cast hn

def vertex (Z : Finset (Fin n)) (a : ↥Z) (_ : Unit) := a.val
def ends (F : Finset (Fin n × Fin n)) (a : ↥F) (b : Bool) :=
  if b then a.val.2 else a.val.1

lemma restrictTo (s : Finset (Fin (2*r))) (h : r ≤ s.card) :
    ∃ e : Fin r ↪ Fin (2*r), ∀ i, e i ∈ s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥s by simpa [Fintype.card_coe])
  exact ⟨⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩,
    fun i => (e i).property⟩

lemma splitMatching (E : Graph n) (Z : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (cover : ∀ i j, i ≠ j → E i j → i ∈ Z ∨ j ∈ Z ∨ (i,j) ∈ F)
    (y : Pick n Q) (h : matched E y (2*r)) :
    (∃ u : Fin r → ↥Z, valid (vertex Z) y u) ∨
    (∃ u : Fin r → ↥F, valid (ends F) y u) := by
  obtain ⟨g,hg⟩ := h
  have pick : ∀ i b, chosen y (g (i,b)) := by
    intro i b
    cases b
    · exact (hg i).1
    · exact (hg i).2.1
  let S := univ.filter fun i => ∃ b, g (i,b) ∈ Z
  by_cases hs : r ≤ S.card
  · left
    obtain ⟨e,he⟩ := restrictTo S hs
    choose b hb using (show ∀ i, ∃ b, g (e i,b) ∈ Z from
      fun i => (mem_filter.mp (he i)).2)
    refine ⟨fun i => ⟨_,hb i⟩, ?_, fun p => pick (e p.1) (b p.1)⟩
    intro p q eq
    exact Prod.ext (e.injective (congrArg Prod.fst (g.injective eq))) (Subsingleton.elim _ _)
  · right
    have hc : r ≤ Sᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      omega
    obtain ⟨e,he⟩ := restrictTo Sᶜ hc
    have hf : ∀ i, (g (e i,false), g (e i,true)) ∈ F := by
      intro i
      have out : ∀ b, g (e i,b) ∉ Z := fun b hb =>
        mem_compl.mp (he i) (mem_filter.mpr ⟨mem_univ _,b,hb⟩)
      exact ((cover _ _ (g.injective.ne (by simp)) (hg (e i)).2.2).resolve_left
        (out false)).resolve_left (out true)
    let u : Fin r → ↥F := fun i => ⟨_,hf i⟩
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

end LightCount
open LightCount

theorem light_two_terms {n k : ℕ} (hk : 0 < k) (E : Graph n) (h : light E k) :
    avg (fun y : Pick n (2^16*k^8) => ind (matched E y (2*k^8))) ≤
      2 * (1/(2*(k:ℝ)))^(k^8) := by
  obtain ⟨Z,F,hZ,hF,cover⟩ := h
  let Q := 2^16*k^8
  haveI : NeZero Q := ⟨by dsimp only [Q]; positivity⟩
  have hz : 8*k*Fintype.card ↥Z ≤ k^8*Q^Fintype.card Unit := by
    rw [Fintype.card_coe,Fintype.card_unit,pow_one]
    calc
      _ ≤ 8*k*(2*k^10) := Nat.mul_le_mul_left _ hZ
      _ = 16*k^11 := by ring
      _ ≤ 2^16*k^16 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hk (by decide))
      _ = _ := by dsimp only [Q]; ring
  have hf : 8*k*Fintype.card ↥F ≤ k^8*Q^Fintype.card Bool := by
    rw [Fintype.card_coe,Fintype.card_bool]
    calc
      _ ≤ 8*k*k^23 := Nat.mul_le_mul_left _ hF
      _ = 8*k^24 := by ring
      _ ≤ (2^16)^2*k^24 := Nat.mul_le_mul_right _ (by norm_num)
      _ = _ := by dsimp only [Q]; ring
  let V := fun y : Pick n Q => ∃ u : Fin (k^8) → ↥Z, valid (vertex Z) y u
  let W := fun y : Pick n Q => ∃ u : Fin (k^8) → ↥F, valid (ends F) y u
  rw [two_mul ((1/(2*(k:ℝ)))^(k^8))]
  refine le_trans (avg_mono (g := fun y => ind (V y) + ind (W y)) ?_) ?_
  · intro y
    by_cases hm : matched E y (2*k^8)
    · rw [show ind _ = 1 from if_pos hm]
      rcases splitMatching E Z F cover y hm with hv|hw
      · exact le_trans (le_of_eq (show ind (V y) = 1 from if_pos hv).symm) (le_add_of_nonneg_right (ind_pos _))
      · exact le_trans (le_of_eq (show ind (W y) = 1 from if_pos hw).symm) (le_add_of_nonneg_left (ind_pos _))
    · rw [show ind _ = 0 from if_neg hm]
      exact add_nonneg (ind_pos _) (ind_pos _)
  · have hadd := add_le_add (bound (vertex Z) hk hz) (bound (ends F) hk hf)
    simpa only [avg,sum_add_distrib,add_div,V,W] using hadd

theorem light_bound {n k : ℕ} (hk : 2^80 ≤ k) (E : Graph n) (h : light E k) :
    avg (fun y : Pick n (2^16*k^8) => ind (matched E y (2*k^8))) ≤ (1/(k:ℝ))^(k^8) := by
  have hp : 0 < k := lt_of_lt_of_le (by positivity) hk
  refine (light_two_terms hp E h).trans ?_
  have ht : (2:ℝ) ≤ 2^(k^8) := by
    simpa using pow_le_pow_right (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ k^8 from Nat.succ_le_of_lt (by positivity))
  calc
    _ ≤ (2:ℝ)^(k^8) * (1/(2*(k:ℝ)))^(k^8) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp

end Exchange.Counting.Blocks
