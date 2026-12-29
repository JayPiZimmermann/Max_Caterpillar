import Proof.MaxWidth.Quadratic
import Proof.MaxWidth.Injections
import Proof.MaxWidth.Tradeoff
import Proof.MaxWidth.Linear

/-! # Induced restrictions and the uniform estimate -/

section
open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Induced
open Quant Endgame
variable {n d a b M Q r : ℕ}

def rows (f : Fin d ↪ Fin n) (R : Fin a → Finset (Fin n)) :=
  univ.filter fun i => caught f (R i)

theorem restrict_rows [NeZero n] (R : Fin a → Finset (Fin n))
    (hs : 32*d ≤ n) (ha : d*a ≤ n^3) :
    ∃ f : Fin d ↪ Fin n, (rows f R).card ≤ 8*d^2 := by
  let X := Slots d (Fin 0) ↪ Fin n
  letI : Nonempty X := Function.Embedding.nonempty_of_card_le
    (by simp [Slots]; omega)
  let F := fun x : X => (top d (Fin 0)).trans x
  let C := fun x : X => ((rows (F x) R).card : ℝ)
  obtain ⟨x,_,hx⟩ := exists_min_image univ C univ_nonempty
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : C x ≤ 8*(d:ℝ)^2 := by
    calc
      C x = avg (fun _ : X => C x) := (avg_const _).symm
      _ ≤ avg C := avg_mono (fun y => hx y (mem_univ _))
      _ = avg (fun y : X => ∑ i, ind (caught (F y) (R i))) := by
        simp only [C, rows, ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _i : Fin a, (2*(d:ℝ)/n)^3 := by
        rw [avg_swap]
        exact sum_le_sum fun i _ => Perm.mean_top (m := d) (I := Fin 0)
          (by simpa using hs) (R i)
      _ ≤ _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
          ← mul_div_assoc]
        apply (div_le_iff (pow_pos hn _)).mpr
        have h : (d:ℝ)*a ≤ (n:ℝ)^3 := by exact_mod_cast ha
        linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*(d:ℝ)^2)]
  exact ⟨F x, by dsimp only [C] at hc; exact_mod_cast hc⟩

variable (f : Fin d ↪ Fin n) (x : Dye d M) (y : Pick d Q)

def dyeUp (hm : 0 < M) : Dye n M :=
  Function.extend f x (fun _ => ⟨M, by omega⟩)

def pickUp (hq : 1 < Q) : Pick n Q :=
  Function.extend f y (fun _ => ⟨1,hq⟩)

@[simp] lemma low_up (hm : 0 < M) (j : Fin M) (i : Fin d) :
    lower (dyeUp f x hm) j (f i) ↔ lower x j i := by
  simp [lower,dyeUp,f.injective.extend_apply]

@[simp] lemma pick_up (hq : 1 < Q) (i : Fin d) :
    chosen (pickUp f y hq) (f i) ↔ chosen y i := by
  simp [chosen,pickUp,f.injective.extend_apply]

lemma picked_range (hq : 1 < Q) {i} (h : chosen (pickUp f y hq) i) :
    i ∈ Set.range f := by
  by_contra hn
  unfold chosen pickUp at h
  rw [Function.extend_apply' _ _ _ hn] at h
  exact one_ne_zero h

lemma low_range (hm : 0 < M) {i j} (h : lower (dyeUp f x hm) j i) :
    i ∈ Set.range f := by
  by_contra hn
  unfold lower dyeUp at h
  rw [Function.extend_apply' _ _ _ hn] at h
  exact j.isLt.ne h.symm

def pull (S : Finset (Fin n)) := univ.filter fun i => f i ∈ S

@[simp] lemma mem_pull {S : Finset (Fin n)} {i} : i ∈ pull f S ↔ f i ∈ S := by
  simp [pull]

lemma triple_down (hq : 1 < Q) {S : Finset (Fin n)} (h : triple S (pickUp f y hq)) :
    caught f S ∧ triple (pull f S) y := by
  have hr : (↑S : Set (Fin n)) ⊆ Set.range f := fun i hi =>
    picked_range f y hq (h.2 i hi)
  refine ⟨⟨h.1,hr⟩,h.1.trans ?_,fun i hi => (pick_up f y hq i).mp
    (h.2 _ ((mem_pull f).mp hi))⟩
  apply le_trans _ (card_image_le (s := pull f S) (f := f))
  apply card_le_of_subset
  intro i hi
  obtain ⟨j,rfl⟩ := hr hi
  exact mem_image.mpr ⟨j,(mem_pull f).mpr hi,rfl⟩

lemma dirty_down (hm : 0 < M) (hq : 1 < Q) {S : Finset (Fin n)}
    (h : dirty S (dyeUp f x hm) (pickUp f y hq)) :
    caught f S ∧ dirty (pull f S) x y := by
  have hr : (↑S : Set (Fin n)) ⊆ Set.range f := by
    intro i hi
    rcases h.1 i hi with hp | ⟨j,hj⟩
    · exact picked_range f y hq hp
    · exact low_range f x hm hj
  obtain ⟨hall,j,u,v,hu,hv,huv,lu,lv,hc⟩ := h
  constructor
  · refine ⟨two_lt_card.mpr ?_,hr⟩
    rcases hc with ⟨w,hw,hwu,hwv,_⟩ | ⟨w,hw,_,_,_,hwu,hwv,_⟩ <;>
      exact ⟨u,hu,v,hv,w,hw,huv,hwu.symm,hwv.symm⟩
  obtain ⟨u',rfl⟩ := hr hu
  obtain ⟨v',rfl⟩ := hr hv
  refine ⟨fun i hi => ?_,j,u',v',(mem_pull f).mpr hu,(mem_pull f).mpr hv,
    fun e => huv (congrArg f e),(low_up f x hm j _).mp lu,(low_up f x hm j _).mp lv,?_⟩
  · simpa using hall _ ((mem_pull f).mp hi)
  rcases hc with ⟨w,hw,hwu,hwv,lw⟩ | ⟨w,hw,z,hz,hwz,hwu,hwv,hzu,hzv,lw⟩
  · obtain ⟨t,rfl⟩ := hr hw
    exact Or.inl ⟨t,(mem_pull f).mpr hw,fun e => hwu (congrArg f e),
      fun e => hwv (congrArg f e),(low_up f x hm j _).mp lw⟩
  · obtain ⟨t,rfl⟩ := hr hw
    obtain ⟨s,rfl⟩ := hr hz
    exact Or.inr ⟨t,(mem_pull f).mpr hw,s,(mem_pull f).mpr hz,
      fun e => hwz (congrArg f e),fun e => hwu (congrArg f e),
      fun e => hwv (congrArg f e),fun e => hzu (congrArg f e),
      fun e => hzv (congrArg f e),by simpa using lw⟩

variable (R : Fin a → Finset (Fin n))

def small : Fin (rows f R).card → Finset (Fin d) :=
  fun i => pull f (R ((rows f R).equivFin.symm i).val)

lemma count_down (P : Finset (Fin n) → Prop) (T : Finset (Fin d) → Prop)
    (h : ∀ S, P S → caught f S ∧ T (pull f S)) :
    (univ.filter fun i => P (R i)).card ≤ (univ.filter fun i => T (small f R i)).card := by
  let A := rows f R
  let g := fun i : Fin A.card => (A.equivFin.symm i).val
  apply le_trans _ (card_image_le (f := g) (s := univ.filter fun i => T (small f R i)))
  apply card_le_of_subset
  intro i hi
  obtain ⟨hc,ht⟩ := h _ (mem_filter.mp hi).2
  let u : ↥A := ⟨i,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  refine mem_image.mpr ⟨A.equivFin u,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · change T (pull f (R (A.equivFin.symm (A.equivFin u)).val))
    rw [Equiv.symm_apply_apply]
    exact ht
  · simp [g,u]

lemma good_up (hm : 0 < M) (hq : 1 < Q) (h : good (small f R) r x y) :
    good R r (dyeUp f x hm) (pickUp f y hq) := by
  refine ⟨h.1.trans ?_, (count_down f R _ (fun S => triple S y)
    (fun _ => triple_down f y hq)).trans h.2.1,
    (count_down f R _ (fun S => dirty S x y)
      (fun _ => dirty_down f x y hm hq)).trans h.2.2⟩
  rw [← card_image_of_injective _ f.injective]
  apply card_le_of_subset
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(pick_up f y hq j).mpr (mem_filter.mp hj).2⟩

def graph (E : Graph n) : Graph d := fun i j => E (f i) (f j)

lemma cost_down (hm : 0 < M) (hq : 1 < Q) (E : Graph n) :
    cost E r (dyeUp f x hm) (pickUp f y hq) ≤ cost (graph f E) r x y := by
  unfold cost
  apply mul_le_mul _ _ (ind_pos _) (by positivity)
  · apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    apply card_le_of_subset
    intro j hj
    obtain ⟨_,i,l,hil,he,hi,hl⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,f i,f l,f.injective.ne hil,he,
      (low_up f x hm j i).mpr hi,(low_up f x hm j l).mpr hl⟩
  · by_cases h : matched E (pickUp f y hq) (2*r)
    · rw [show ind (matched E (pickUp f y hq) (2*r)) = 1 by simp [ind,h]]
      obtain ⟨g,hg⟩ := h
      have hh : ∀ t, ∃ i, f i = g t := by
        rintro ⟨i,_|_⟩
        · exact picked_range f y hq (hg i).1
        · exact picked_range f y hq (hg i).2.1
      choose p hp using hh
      have hin : Function.Injective p := fun i j hij =>
        g.injective ((hp i).symm.trans ((congrArg f hij).trans (hp j)))
      have ht : matched (graph f E) y (2*r) := by
        refine ⟨⟨p,hin⟩,fun i => ?_⟩
        change chosen y (p (i,false)) ∧ chosen y (p (i,true)) ∧
          E (f (p (i,false))) (f (p (i,true)))
        rw [← pick_up f y hq,← pick_up f y hq (p (i,true)),hp,hp]
        exact hg i
      simp [ind,ht]
    · simpa only [ind,if_neg h] using ind_pos (matched (graph f E) y (2*r))

theorem block_bound [NeZero n] (net : Network n a b)
    (he : ∀ z, net.eval z = Maximum n z)
    (hs : 32*d ≤ n) (ha : d*a ≤ n^3)
    {k : ℕ} (hk : 2^80 ≤ k) (hw : sizes k d) :
    k^(k^8) ≤ 2 * 2^(9*k^8+5) * b := by
  let S := fun i => rowSupport (net.W₁ i)
  obtain ⟨e,he'⟩ := restrict_rows S hs ha
  obtain ⟨E,hE⟩ := net_cost_sharp net he
  have hp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2^80) hk
  have hr : 5 ≤ k^8 := (le_trans (by decide : 5 ≤ 2^80) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  have hm : 0 < k^14 := pow_pos hp _
  have hq : 1 < 2^16*k^8 := (show 1 < k^8 by omega).trans_le (Nat.le_mul_of_pos_left (by decide : 0 < 2^16))
  letI : NeZero (k^14) := ⟨hm.ne'⟩
  letI : NeZero (2^16*k^8) := ⟨(lt_trans Nat.zero_lt_one hq).ne'⟩
  have hg := le_trans (by norm_num : (1:ℝ)/2 ≤ (63-(8:ℝ))/64)
    (mean_good_scaled (by decide : 8 ≤ 31) hk hw he' (small e S))
  refine Endgame.combine (r := k^8) (L := 9*k^8+5) (good (small e S) (k^8)) (fun i => graph e (E i))
    hg ?_ (fun i => gate (graph e (E i)) _ ?_) hp
  · intro x y h
    apply (hE _ _ hr (good_up e x y S hm hq h)).trans
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      cost_down e x y hm hq (E i)) (by positivity)
  · by_cases h : light (graph e (E i)) k
    · exact Or.inl (light_bound hk _ h)
    · exact Or.inr (dense_bound hk _ h)

end Exchange.Counting.Blocks.Induced

open Exchange.Counting.Blocks Exchange.Counting.Blocks.Endgame
namespace MaxWidth
variable {n a b : ℕ} [NeZero n]

theorem induced_log_gain (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {d : ℕ} (hd : 2^1300 ≤ d) (hs : 32*d ≤ n) (ha : d*a ≤ n^3) :
    Real.sqrt d * Real.log d / 19200 < Real.log b :=
  uniform_log hd (finish_sharp hd (fun _ hk hw => Induced.block_bound net he hs ha hk hw))

end MaxWidth
end
end

section
namespace MaxWidth.Uniform
open Real
variable {n a b : ℕ} [NeZero n]

theorem linearLog (hn : (4:ℝ) ≤ n) (hb : n ≤ 2*b) :
    log n ≤ 2 * log b := by
  have h : (n:ℝ) ≤ 2*b := by exact_mod_cast hb
  have h' : (n:ℝ) ≤ (b:ℝ)^2 := by nlinarith
  have l := log_le_log (by linarith : (0:ℝ) < n) h'
  rw [log_pow] at l
  norm_num at l
  exact l

end MaxWidth.Uniform
end
