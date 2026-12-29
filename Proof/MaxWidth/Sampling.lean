import Definitions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Proof.MaxWidth.Obstruction
import Proof.MaxWidth.Fan

/-! # Finite averages and thinning -/

section
/-! Independent sampling, with replacement. An edge in a lower slot
halves the fraction of surviving sign assignments. -/
open BigOperators
open scoped Classical
noncomputable section
namespace Exchange.Counting
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def avg (f : A → ℝ) := (∑ x, f x) / Fintype.card A

lemma avg_equiv (e : A ≃ B) (f : B → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

lemma avg_pair (f : A → B → ℝ) :
    avg (fun x : A × B => f x.1 x.2) = avg (fun a => avg (f a)) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, mul_comm (Fintype.card B : ℝ)]

lemma avg_const [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [avg, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp; ring

lemma avg_iid [DecidableEq I] [DecidableEq A] (f : I → A → ℝ) :
    avg (fun x : I → A => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_univ_sum]
  simp

lemma avg_sub [DecidableEq A] [DecidableEq I] [Nonempty B] (i : I ↪ A) (f : (I → B) → ℝ) :
    avg (fun x : A → B => f (x ∘ i)) = avg f := by
  let C := {a : A // a ∉ Set.range i}
  let e : I ⊕ C ≃ A := (Equiv.sumCongr (Equiv.ofInjective i i.injective)
    (Equiv.refl C)).trans (Equiv.sumCompl (· ∈ Set.range i))
  let u := (e.symm.arrowCongr (Equiv.refl B)).trans
    (Equiv.sumArrowEquivProdArrow I C B)
  change avg (fun x => (fun z : (I → B) × (C → B) => f z.1) (u x)) = _
  rw [avg_equiv u (fun z => f z.1), avg_pair (fun x (_ : C → B) => f x)]
  simp only [avg_const]

lemma avg_mul (f : A → ℝ) (c : ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_swap (f : A → I → ℝ) :
    avg (fun a => ∑ i, f a i) = ∑ i, avg (fun a => f a i) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma avg_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_le_of_nonneg (Finset.sum_le_sum fun i _ => h i) (by positivity)

def hit (E : A → A → Prop) (x : Bool → A) : ℝ := if E (x false) (x true) then 1 else 0
def miss (E : A → A → Prop) (x : Bool → A) := 1 - hit E x / 2

variable {m r L : ℕ}

abbrev Slots (m : ℕ) (J : Type) := Fin m ⊕ J × Bool

def score (E : A → A → Prop) (g : Fin r × Bool ↪ Fin m) (x : Slots m I → A) :=
  (∏ i, hit E fun b => x (Sum.inl (g (i,b)))) *
   ∏ j, miss E fun b => x (Sum.inr (j,b))

def bit (E : A → A → Prop) (x : Bool → A) (d s : Bool) : ℝ :=
  if E (x false) (x true) → s = d then 1 else 0

lemma bit_mean (E : A → A → Prop) (x : Bool → A) (d : Bool) :
    avg (bit E x d) = miss E x := by
  by_cases h : E (x false) (x true) <;> cases d <;>
    norm_num [avg, Fintype.sum_bool, bit, miss, hit, h]

def weight (E : A → A → Prop) (x : Slots m I → A)
    (d s : I → Bool) (g : Fin r × Bool ↪ Fin m) :=
  (∏ i, hit E fun b => x (Sum.inl (g (i,b)))) *
    ∏ j, bit E (fun b => x (Sum.inr (j,b))) (d j) (s j)

lemma weight_mean [DecidableEq I] (E : A → A → Prop) (x : Slots m I → A)
    (d : I → Bool) (g : Fin r × Bool ↪ Fin m) :
    avg (fun s => weight E x d s g) = score E g x := by
  unfold weight score
  rw [avg_mul, avg_iid (fun j => bit E (fun b => x (Sum.inr (j,b))) (d j))]
  simp only [bit_mean]

def Covers {b : ℕ} (r : ℕ) (E : Fin b → A → A → Prop) (x : Slots m I → A) :=
  ∃ d : Fin b → I → Bool, ∀ s : I → Bool, ∃ k,
    (∀ j, E k (x (Sum.inr (j,false))) (x (Sum.inr (j,true))) → s j = d k j) ∧
    ∃ g : Fin r × Bool ↪ Fin m, ∀ i, E k (x (Sum.inl (g (i,false)))) (x (Sum.inl (g (i,true))))

variable {b : ℕ}
def mass (r : ℕ) (E : Fin b → A → A → Prop) (x : Slots m I → A) :=
  ∑ k, ∑ g : Fin r × Bool ↪ Fin m, score (E k) g x

lemma mass_nonneg (E : Fin b → A → A → Prop) (x : Slots m I → A) :
    0 ≤ mass r E x := by
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun g _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => ?_) (Finset.prod_nonneg fun j _ => ?_)
  · unfold hit; split <;> norm_num
  · unfold miss hit; split <;> norm_num

def top (m : ℕ) (I : Type) : Fin m ↪ Slots m I := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩

end Exchange.Counting
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
open Finset
namespace Exchange.Counting.Quant
variable {n a b m r : ℕ} {I : Type} [Fintype I]

def caught (w : I → Fin n) (R : Finset (Fin n)) :=
  3 ≤ R.card ∧ (↑R : Set (Fin n)) ⊆ Set.range w

theorem thin (w : Fin m → Fin n) (hw : Function.Injective w)
    (R : Fin a → Finset (Fin n)) {q : ℕ}
    (h : q + (univ.filter fun i => caught w (R i)).card ≤ m) :
    ∃ e : Fin q ↪ Fin m, ∀ i, R i ⊆ univ.image (w ∘ e) → (R i).card ≤ 2 := by
  let A := univ.filter fun i => caught w (R i)
  have he : ∀ i : ↥A, ∃ j, w j ∈ R i.val := by
    intro i
    have hc := (mem_filter.mp i.property).2
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hc.1)
    obtain ⟨j,rfl⟩ := hc.2 hv
    exact ⟨j,hv⟩
  choose p hp using he
  let B := (univ.image p)ᶜ
  have hb : q ≤ B.card := by
    rw [show B = _ from rfl, card_compl, Fintype.card_fin]
    have hl := card_image_le (s := univ) (f := p)
    rw [card_univ,Fintype.card_coe] at hl
    change q + A.card ≤ m at h
    exact Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_left hl q) h)
  obtain ⟨C,hC,hq⟩ := exists_smaller_set B q hb
  let e := C.equivFin.symm
  subst q
  refine ⟨⟨fun j => (e j).val,fun _ _ h' => e.injective (Subtype.ext h')⟩,?_⟩
  intro i hi
  by_contra! hlt
  have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ _,hlt,by
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_image.mp (hi hv)
    exact ⟨_,hj⟩⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp (hi (hp ⟨i,hiA⟩))
  exact (mem_compl.mp (hC (e j).property)) (mem_image.mpr
    ⟨⟨i,hiA⟩,mem_univ _,(hw hj).symm⟩)

theorem liftCover {q : ℕ} (e : Fin q ↪ Fin m) (x : Slots m I → Fin n)
    (E : Fin b → Fin n → Fin n → Prop)
    (h : Covers r E (x ∘ Sum.map e (id : I × Bool → I × Bool))) :
    Covers r E x := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun s => ?_⟩
  obtain ⟨k,hk,g,hg⟩ := hd s
  exact ⟨k,hk,g.trans e,hg⟩

end Exchange.Counting.Quant

open BigOperators
open Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Quant
variable {S : Type} [Fintype S] [DecidableEq S] {n a m : ℕ}

def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

lemma mean_add (f g : S → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

end Exchange.Counting.Quant
end
end
