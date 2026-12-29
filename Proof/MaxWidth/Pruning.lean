import Proof.MaxWidth.Chambers
noncomputable section
/-! Weight a permutation by successive reciprocal differences. Cut at a gap or insert one letter. -/

namespace ShortVC
open BigOperators Finset
variable {α : Type} [DecidableEq α]

def words (S : Finset α) : Finset (List α) := S.toList.permutations.toFinset

@[simp] theorem mem_words {w : List α} {S : Finset α} :
    w ∈ words S ↔ w.Nodup ∧ w.toFinset = S := by
  rw [words, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr S.nodup_toList, by ext x; simp [h.mem_iff]⟩
  · rintro ⟨h,rfl⟩
    exact (List.perm_ext_iff_of_nodup h (nodup_toList _)).mpr (by simp)

def coeff (z : α → ℝ) : List α → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: w => (z a - z b)⁻¹ * coeff z (b :: w)

def P (z : α → ℝ) (S : Finset α) (f : List α → ℝ) : ℝ :=
  ∑ w in words S, coeff z w * f w

def before (u v : α) : List α → List α
  | [] => []
  | a :: w => if a = v then u :: a :: w else a :: before u v w

def after (u v : α) : List α → List α
  | [] => []
  | a :: w => if a = v then a :: u :: w else a :: after u v w

theorem words_singleton (l : α) : words {l} = {[l]} := by
  ext w
  rw [words, List.mem_toFinset, List.mem_permutations, toList_singleton]
  simp

@[simp] theorem P_singleton (z : α → ℝ) (l : α) (f : List α → ℝ) :
    P z {l} f = f [l] := by simp [P, words_singleton, coeff]

def push (x : α) : List α × List α ↪ List α × List α :=
  ⟨fun p => (x :: p.1,p.2), by rintro ⟨a,b⟩ ⟨c,d⟩; simp⟩

def splits : List α → Finset (List α × List α)
  | [] => {([],[])}
  | x :: w => insert ([],x :: w) ((splits w).map (push x))

@[simp] theorem mem_splits {a b w : List α} : (a,b) ∈ splits w ↔ a ++ b = w := by
  induction w generalizing a with
  | nil => simp [splits]
  | cons x w ih =>
    cases a with
    | nil => simp [splits,push]
    | cons y a =>
      rw [splits, mem_insert, mem_map]
      simp [push, ih, eq_comm]
      exact and_comm

theorem sum_splits (x : α) (w : List α) (F : List α → List α → ℝ) :
    (∑ p in splits (x::w), F p.1 p.2) =
    F [] (x::w) + ∑ p in splits w, F (x :: p.1) p.2 := by
  rw [splits, sum_insert (by simp [push]), sum_map]
  rfl

theorem before_append (u v : α) (p q : List α) (h : v ∉ p) :
    before u v (p ++ v :: q) = p ++ u :: v :: q := by
  induction p with
  | nil => simp [before]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    simp [before, Ne.symm h.1, ih h.2]

theorem after_append (u v : α) (p q : List α) (h : v ∉ p) :
    after u v (p ++ v :: q) = p ++ v :: u :: q := by
  induction p with
  | nil => simp [after]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    simp [after, Ne.symm h.1, ih h.2]

lemma word_parts {S A : Finset α} {a b : List α} :
    A ⊆ S ∧ a ∈ words A ∧ b ∈ words (S \ A) ↔
    a ++ b ∈ words S ∧ a.toFinset = A := by
  simp only [mem_words, List.nodup_append, List.toFinset_append]
  constructor
  · rintro ⟨hs,⟨ha,rfl⟩,hb,he⟩
    refine ⟨⟨⟨ha,hb, List.disjoint_left.mpr ?_⟩, by rw [he, union_sdiff_of_subset hs]⟩,rfl⟩
    intro x hx hy
    exact (mem_sdiff.mp (he ▸ List.mem_toFinset.mpr hy : x ∈ S \ a.toFinset)).2
      (List.mem_toFinset.mpr hx)
  · rintro ⟨⟨⟨ha,hb,hd⟩,rfl⟩,rfl⟩
    refine ⟨subset_union_left _ _, ⟨ha,rfl⟩, hb, (union_sdiff_cancel_left ?_).symm⟩
    simpa [Finset.disjoint_left,List.disjoint_left] using hd

def parts (S : Finset α) :=
  S.powerset.sigma fun A => (words A) ×ˢ (words (S \ A))

theorem mem_parts {S A : Finset α} {a b : List α} :
    ⟨A,a,b⟩ ∈ parts S ↔ a ++ b ∈ words S ∧ a.toFinset = A := by
  rw [parts, mem_sigma, mem_powerset, mem_product, word_parts]

def total (S : Finset α) (F : List α → List α → ℝ) :=
  ∑ p in parts S, F p.2.1 p.2.2

theorem total_split (S : Finset α) (F : List α → List α → ℝ) :
    total S F = ∑ w in words S, ∑ p in splits w, F p.1 p.2 := by
  rw [total, ← sum_sigma (words S) splits (fun p => F p.2.1 p.2.2)]
  apply sum_bij (fun p _ => ⟨p.2.1 ++ p.2.2,p.2⟩)
  · rintro ⟨A,a,b⟩ h
    exact mem_sigma.mpr ⟨(mem_parts.mp h).1,mem_splits.mpr rfl⟩
  · intros; rfl
  · rintro ⟨A,a,b⟩ ⟨B,c,d⟩ h k e
    have ep : (a,b) = (c,d) := congrArg (fun p : Σ _ : List α, List α × List α => p.2) e
    cases ep
    rw [← (mem_parts.mp h).2, ← (mem_parts.mp k).2]
  · rintro ⟨w,a,b⟩ h
    obtain ⟨hw,hp⟩ := mem_sigma.mp h
    have e : a ++ b = w := mem_splits.mp hp
    subst w
    exact ⟨⟨a.toFinset,a,b⟩,mem_parts.mpr ⟨hw,rfl⟩,rfl⟩

theorem total_swap (S : Finset α) (F : List α → List α → ℝ) :
    total S F = total S (fun a b => F b a) := by
  have swap : ∀ a b : List α, a ++ b ∈ words S → b ++ a ∈ words S := by
    simp only [mem_words,List.nodup_append,List.toFinset_append]
    rintro a b ⟨⟨ha,hb,hd⟩,he⟩
    exact ⟨⟨hb,ha,hd.symm⟩, (union_comm _ _).trans he⟩
  unfold total
  apply sum_bij (fun p _ => ⟨p.2.2.toFinset,p.2.2,p.2.1⟩)
  · rintro ⟨A,a,b⟩ h
    exact mem_parts.mpr ⟨swap a b (mem_parts.mp h).1,rfl⟩
  · intros; rfl
  · rintro ⟨A,a,b⟩ ⟨B,c,d⟩ h k e
    have ep : (b,a) = (d,c) := congrArg (fun p : Σ _ : Finset α, List α × List α => p.2) e
    cases ep
    rw [← (mem_parts.mp h).2, ← (mem_parts.mp k).2]
  · rintro ⟨A,a,b⟩ h
    obtain ⟨hw,rfl⟩ := mem_parts.mp h
    exact ⟨⟨b.toFinset,b,a⟩,mem_parts.mpr ⟨swap a b hw,rfl⟩,rfl⟩

def leftZ (z : α → ℝ) (r : ℝ) : List α → ℝ
  | [] => r
  | a::w => leftZ z (z a) w

def rightZ (z : α → ℝ) : List α → ℝ
  | [] => 0
  | a::_ => z a

theorem telescope (z : α → ℝ) (l : α) (w : List α) (hn : w.Nodup)
    (r : ℝ) :
    (∑ p in splits w, if l ∈ p.2 then leftZ z r p.1 - rightZ z p.2 else 0) =
    if l ∈ w then r - z l else 0 := by
  induction w generalizing r with
  | nil => simp [splits]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.nodup_cons.mp hn
    rw [sum_splits a w (fun p q => if l ∈ q then leftZ z r p - rightZ z q else 0)]
    simp only [leftZ]
    rw [ih hw,rightZ]
    by_cases h : l = a
    · subst a; simp [ha]
    · by_cases k : l ∈ w <;> simp [h,k]

lemma join_coeff (z : α → ℝ) (hz : Function.Injective z) (a b : List α)
    (hn : (a ++ b).Nodup) (ha : a ≠ []) (hb : b ≠ []) (r : ℝ) :
    coeff z a * coeff z b = (leftZ z r a - rightZ z b) * coeff z (a ++ b) := by
  induction a generalizing r with
  | nil => contradiction
  | cons x a ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp hn
    cases a with
    | nil =>
      cases b with
      | nil => contradiction
      | cons y b =>
        have hxy : z x - z y ≠ 0 := sub_ne_zero.mpr (hz.ne (by simpa using
          (show x ≠ y from fun e => hx (by simp [e]))))
        simp only [List.cons_append,List.nil_append,coeff,leftZ,rightZ,one_mul]
        rw [← mul_assoc,mul_inv_cancel hxy,one_mul]
    | cons y a =>
      have h := ih hw (by simp) (z x)
      rw [coeff, mul_assoc,h,leftZ]
      simp only [List.cons_append,leftZ]
      conv_rhs => rhs; rw [coeff]
      ring

def oriented (z : α → ℝ) (l v : α) (f : List α → ℝ) (a b : List α) :=
  if l ∈ a ∧ v ∈ b then coeff z a * coeff z b * f (a ++ b) else 0

lemma cut_word (z : α → ℝ) (hz : Function.Injective z) (l v : α)
    (f : List α → ℝ) (w : List α) (hn : w.Nodup) (hl : l ∈ w) (hv : v ∈ w) :
    (z l - z v) * (coeff z w * f w) =
    ∑ p in splits w, (oriented z l v f p.1 p.2 - oriented z v l f p.1 p.2) := by
  have H := congrArg₂ (· - ·) (telescope z v w hn 0) (telescope z l w hn 0)
  dsimp only at H
  rw [if_pos hv,if_pos hl, ← sum_sub_distrib] at H
  rw [show z l - z v = (0 - z v) - (0 - z l) by ring, ← H, sum_mul]
  apply sum_congr rfl
  rintro ⟨a,b⟩ h
  have e := mem_splits.mp h
  subst w
  have hd := (List.nodup_append.mp hn).2.2
  have eq : ∀ i ∈ a ++ b, i ∈ a ↔ i ∉ b := by
    intro i hi
    exact ⟨fun hi => List.disjoint_left.mp hd hi, fun k => (List.mem_append.mp hi).resolve_right k⟩
  simp only [oriented,eq l hl,eq v hv]
  by_cases ha : a = []
  · subst a
    simp at hl hv
    simp [hl,hv]
  by_cases hb : b = []
  · subst b; simp
  rw [join_coeff z hz a b hn ha hb 0]
  by_cases h₁ : l ∈ b <;> by_cases h₂ : v ∈ b <;> simp [h₁,h₂] <;> ring

theorem Cut (z : α → ℝ) (hz : Function.Injective z) (S : Finset α)
    (l v : α) (hl : l ∈ S) (hv : v ∈ S) (_hne : l ≠ v) (f : List α → ℝ) :
    (z l - z v) * P z S f =
    ∑ A in S.powerset.filter (fun A => l ∈ A ∧ v ∉ A),
      P z A (fun a => P z (S \ A) (fun b => f (a ++ b) - f (b ++ a))) := by
  have h : (z l - z v) * P z S f =
      total S (oriented z l v f) - total S (oriented z v l f) := by
    rw [total_split,total_split,P,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro w hw
    obtain ⟨hn,rfl⟩ := mem_words.mp hw
    rw [← sum_sub_distrib]
    exact cut_word z hz l v f w hn (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hv)
  rw [h,total_swap S (oriented z v l f),total,total,← sum_sub_distrib,parts,
    sum_sigma,sum_filter]
  apply sum_congr rfl
  intro A _
  rw [sum_product,P]
  by_cases k : l ∈ A ∧ v ∉ A
  · rw [if_pos k]
    apply sum_congr rfl
    intro a ha
    rw [P,mul_sum]
    apply sum_congr rfl
    intro b hb
    have la : l ∈ a := List.mem_toFinset.mp (by rw [(mem_words.mp ha).2]; exact k.1)
    have vb : v ∈ b := List.mem_toFinset.mp (by rw [(mem_words.mp hb).2]; exact mem_sdiff.mpr ⟨hv,k.2⟩)
    simp [oriented,la,vb]; ring
  · rw [if_neg k]
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    have h' : ¬ (l ∈ a ∧ v ∈ b) := by
      simpa [← List.mem_toFinset (l := a), ← List.mem_toFinset (l := b),
        (mem_words.mp ha).2,(mem_words.mp hb).2,hv] using k
    simp [oriented,h',show ¬ (v ∈ b ∧ l ∈ a) by tauto]

lemma place_iff (S : Finset α) (u : α) (hu : u ∈ S) (a b : List α) :
    a ++ u :: b ∈ words S ↔ a ++ b ∈ words (S.erase u) := by
  have hp : (a ++ u :: b).Perm (u :: (a ++ b)) := List.perm_middle
  have he : (a ++ u :: b).toFinset = (u :: (a ++ b)).toFinset := by
    ext x; exact List.mem_toFinset.trans (hp.mem_iff.trans List.mem_toFinset.symm)
  rw [mem_words,he,hp.nodup_iff,List.nodup_cons,List.toFinset_cons,mem_words]
  constructor
  · rintro ⟨⟨h,hn⟩,rfl⟩
    exact ⟨hn,(erase_insert (by simpa using h)).symm⟩
  · rintro ⟨hn,h⟩
    exact ⟨⟨by rw [← List.mem_toFinset,h]; simp,hn⟩, by rw [h,insert_erase hu]⟩

lemma place_unique (u : α) (a b c d : List α) (ha : u ∉ a) (hc : u ∉ c)
    (e : a ++ u :: b = c ++ u :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simpa using e
    | cons x c => simp at e; exact (hc (by simp [e.1])).elim
  | cons x a ih =>
    cases c with
    | nil => simp at e; exact (ha (by simp [e.1])).elim
    | cons y c =>
      simp only [List.mem_cons,not_or] at ha hc
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih c ha.2 hc.2 e.2
      simp [e.1]

lemma sum_place (S : Finset α) (u : α) (hu : u ∈ S) (f : List α → ℝ) :
    (∑ w in words S, f w) =
    ∑ w in words (S.erase u), ∑ p in splits w, f (p.1 ++ u :: p.2) := by
  symm
  rw [← sum_sigma (words (S.erase u)) splits (fun p => f (p.2.1 ++ u :: p.2.2))]
  apply sum_bij (fun p _ => p.2.1 ++ u :: p.2.2)
  · rintro ⟨w,a,b⟩ h
    obtain ⟨hw,hp⟩ := mem_sigma.mp h
    exact (place_iff S u hu a b).mpr (by rw [mem_splits.mp hp]; exact hw)
  · intros; rfl
  · have aux : ∀ w a b, (⟨w,a,b⟩ : Σ _ : List α, List α × List α) ∈
        (words (S.erase u)).sigma splits → a ++ b = w ∧ u ∉ a := by
      intro w a b h
      obtain ⟨hw,hp⟩ := mem_sigma.mp h
      have e : a ++ b = w := mem_splits.mp hp
      refine ⟨e,fun ha => ?_⟩
      have k : u ∈ w.toFinset := by rw [← e]; simp [ha]
      rw [(mem_words.mp hw).2] at k
      exact not_mem_erase _ _ k
    rintro ⟨w,a,b⟩ ⟨t,c,d⟩ h k e
    obtain ⟨rfl,ha⟩ := aux w a b h
    obtain ⟨rfl,hc⟩ := aux t c d k
    obtain ⟨rfl,rfl⟩ := place_unique u a b c d ha hc e
    rfl
  · intro w hw
    have hu' : u ∈ w := List.mem_toFinset.mp (by rw [(mem_words.mp hw).2]; exact hu)
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu'
    exact ⟨⟨a ++ b,a,b⟩,mem_sigma.mpr ⟨(place_iff S u hu a b).mp hw,
      mem_splits.mpr rfl⟩,rfl⟩

lemma place_coeff (z : α → ℝ) (hz : Function.Injective z) (u : α)
    (a b : List α) (hn : (a ++ b).Nodup) (hu : u ∉ a ++ b) (hw : a ++ b ≠ []) :
    let d := fun v => (z u - z v)⁻¹
    coeff z (a ++ u :: b) = coeff z (a ++ b) * (rightZ d b - leftZ d 0 a) := by
  dsimp only
  induction a with
  | nil =>
    cases b with
    | nil => exact (hw rfl).elim
    | cons y b =>
      rw [List.nil_append,List.nil_append,coeff,rightZ,leftZ,sub_zero,mul_comm]
  | cons x a ih =>
    simp only [List.cons_append,List.mem_cons,not_or] at hu
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    cases a with
    | nil =>
      cases b with
      | nil =>
        simp only [List.cons_append,List.nil_append,coeff,rightZ,leftZ]
        rw [← neg_sub (z u) (z x), inv_neg]; ring
      | cons y b =>
        have xy : z x - z y ≠ 0 := sub_ne_zero.mpr (hz.ne (fun e => hx (by simp [e])))
        have ux : z u - z x ≠ 0 := sub_ne_zero.mpr (hz.ne hu.1)
        have uy : z u - z y ≠ 0 := sub_ne_zero.mpr (hz.ne (fun e => hu.2 (by simp [e])))
        simp only [List.cons_append,List.nil_append,rightZ,leftZ]
        rw [coeff,coeff,coeff,← neg_sub (z u) (z x),inv_neg]
        field_simp
        ring
    | cons y a =>
      have h := ih ht hu.2 (by simp)
      simp only [List.cons_append] at h ⊢
      rw [coeff,h]
      conv_rhs => lhs; rw [coeff]
      simp only [leftZ,mul_assoc]

lemma sum_neighbours (d : α → ℝ) (u : α) (f : List α → ℝ)
    (w : List α) (hn : w.Nodup) (r : ℝ) :
    (∑ p in splits w, (rightZ d p.2 - leftZ d r p.1) * f (p.1 ++ u :: p.2)) =
    (∑ v in w.toFinset, d v * (f (before u v w) - f (after u v w))) -
    r * f (u :: w) := by
  induction w generalizing f r with
  | nil => simp [splits,leftZ,rightZ]
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.nodup_cons.mp hn
    rw [sum_splits x w (fun a b => (rightZ d b - leftZ d r a) * f (a ++ u :: b))]
    simp only [leftZ,List.cons_append,List.nil_append]
    rw [ih (fun t => f (x :: t)) hw (d x),List.toFinset_cons,
      sum_insert (by simpa using hx)]
    have he : (∑ v in w.toFinset, d v * (f (before u v (x :: w)) - f (after u v (x :: w)))) =
        ∑ v in w.toFinset, d v * (f (x :: before u v w) - f (x :: after u v w)) := by
      apply sum_congr rfl
      intro v hv
      have h : x ≠ v := by rintro rfl; exact hx (List.mem_toFinset.mp hv)
      simp [before,after,h]
    rw [he,rightZ,before,after,if_pos rfl,if_pos rfl]
    ring

theorem insertWord (z : α → ℝ) (hz : Function.Injective z) (S : Finset α)
    (u : α) (hu : u ∈ S) (h : 1 < S.card) (f : List α → ℝ) :
    P z S f = ∑ v in S.erase u, (z u - z v)⁻¹ * P z (S.erase u)
      (fun w => f (before u v w) - f (after u v w)) := by
  unfold P
  rw [sum_place S u hu (fun w => coeff z w * f w)]
  simp only [mul_sum]
  rw [sum_comm (s := S.erase u)]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hn,he⟩ := mem_words.mp hw
  have hne : w ≠ [] := by
    intro e
    have hc := card_erase_of_mem hu
    rw [← he,e,List.toFinset_nil,card_empty] at hc
    omega
  have hnu : u ∉ w := by rw [← List.mem_toFinset,he]; simp
  let d := fun v => (z u - z v)⁻¹
  calc
    _ = coeff z w * ∑ p in splits w,
        (rightZ d p.2 - leftZ d 0 p.1) * f (p.1 ++ u :: p.2) := by
      rw [mul_sum]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hp
      have e := mem_splits.mp hp
      subst w
      rw [place_coeff z hz u a b hn hnu hne]
      exact mul_assoc _ _ _
    _ = _ := by
      rw [sum_neighbours d u f w hn 0, zero_mul, sub_zero,he,mul_sum]
      apply sum_congr rfl
      intro v _
      exact mul_left_comm _ _ _

lemma star_delta (l u v : α) (hu : u ≠ l) (w : List α) :
    (if (before u v w).head? = some l then (1:ℝ) else 0) -
    (if (after u v w).head? = some l then (1:ℝ) else 0) =
    if v = l then -(if w.head? = some l then (1:ℝ) else 0) else 0 := by
  cases w with
  | nil => simp [before,after]
  | cons a w =>
    by_cases h : a = v
    · subst a; by_cases e : v = l <;> simp [before,after,e,hu]
    · by_cases e : v = l
      · subst v; simp [before,after,h]
      · simp [before,after,h,e]

theorem star (z : α → ℝ) (hz : Function.Injective z) (S : Finset α)
    (l : α) (hl : l ∈ S) :
    P z S (fun w => if w.head? = some l then 1 else 0) =
      ∏ v in S.erase l, (z l - z v)⁻¹ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (S.erase l).Nonempty
    · obtain ⟨u,hu⟩ := h
      obtain ⟨hul,hus⟩ := mem_erase.mp hu
      have hls : l ∈ S.erase u := mem_erase.mpr ⟨hul.symm,hl⟩
      have hc : 1 < S.card := by
        have hpos := card_pos.mpr (show (S.erase l).Nonempty from ⟨u,hu⟩)
        rw [card_erase_of_mem hl] at hpos
        exact lt_of_not_ge (fun hle => (Nat.ne_of_gt hpos) (Nat.sub_eq_zero_of_le hle))
      rw [insertWord z hz S u hus hc]
      simp only [star_delta l u _ hul]
      rw [sum_eq_single_of_mem l hls]
      · have neg : P z (S.erase u) (fun w => -(if w.head? = some l then (1:ℝ) else 0)) =
            -P z (S.erase u) (fun w => if w.head? = some l then 1 else 0) := by
          simp [P,sum_neg_distrib]
        simp only [ite_true,eq_self_iff_true]
        rw [neg, ih _ (erase_ssubset hus) hls,erase_right_comm,
          ← prod_erase_mul (S.erase l) (fun v => (z l - z v)⁻¹) hu,
          ← neg_sub (z l) (z u),inv_neg,neg_mul_neg,mul_comm]
      · intro v _ hv
        simp [hv,P]
    · have e := not_nonempty_iff_eq_empty.mp h
      have he := insert_erase hl
      rw [e,insert_empty] at he
      rw [e,← he,P_singleton]
      simp

end ShortVC

namespace ShortVC
open Finset BigOperators
variable {α : Type} [DecidableEq α] {X C B : Finset α} {u v : α} {f : List α → (α → ℝ) → ℝ}

def Sensitive (X C B : Finset α) (f : List α → (α → ℝ) → ℝ) : Prop :=
  ∀ (p q : List α) (a b : α), p ++ a :: b :: q ∈ words B →
    ((a ∈ C ∨ b ∈ C) → ¬ (a ∈ X ↔ b ∈ X) → False) →
    ∀ z, Function.Injective z → f (p ++ a :: b :: q) z = f (p ++ b :: a :: q) z

namespace Pruning
-- Once covered recipients have acquired descendants, only swaps starting
-- with an uncovered vertex need to be controlled.
def Weak (X C B : Finset α) (f : List α → (α → ℝ) → ℝ) : Prop :=
  ∀ (p q : List α) (a b : α), p ++ a :: b :: q ∈ words B →
    a ∉ C → (b ∈ C → ¬ (a ∈ X ↔ b ∈ X) → False) →
    ∀ z, Function.Injective z → f (p ++ a :: b :: q) z = f (p ++ b :: a :: q) z

theorem weaken (h : Sensitive X C B f) : Weak X C B f :=
  fun p q a b hw ha hb => h p q a b hw (fun hc => hb (hc.resolve_left ha))

def expand (u v : α) (d : Bool) : List α → List α
  | [] => []
  | a :: w => if a = v then
      if d then u :: a :: expand u v d w else a :: u :: expand u v d w
    else a :: expand u v d w

theorem expand_append (u v : α) (d : Bool) (p q : List α) :
    expand u v d (p ++ q) = expand u v d p ++ expand u v d q := by
  induction p with
  | nil => rfl
  | cons a p ih => cases d <;> by_cases h : a = v <;> simp [expand,h,ih]

theorem expand_id (u v : α) (d : Bool) (p : List α) (h : v ∉ p) :
    expand u v d p = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [not_or] at h
    simp [expand, Ne.symm h.1, ih h.2]

theorem locate {w : List α} (hw : w ∈ words B) (hv : v ∈ B) :
    ∃ p q, w = p ++ v :: q ∧ v ∉ p ∧ v ∉ q := by
  obtain ⟨hn,rfl⟩ := mem_words.mp hw
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hv)
  exact ⟨p,q,rfl,fun h => List.disjoint_left.mp (List.nodup_append.mp hn).2.2 h
    (List.mem_cons_self _ _), hn.of_append_right.not_mem⟩

theorem expanded {w : List α} (hw : w ∈ words (B.erase u)) (hu : u ∈ B)
    (hv : v ∈ B.erase u) (d : Bool) : expand u v d w ∈ words B := by
  obtain ⟨p,q,rfl,hp,hq⟩ := locate hw hv
  obtain ⟨hn,he⟩ := mem_words.mp hw
  have hn' : (u :: (p ++ v :: q)).Nodup := List.nodup_cons.mpr
    ⟨by rw [← List.mem_toFinset, he]; simp,hn⟩
  have perm : (expand u v d (p ++ v :: q)).Perm (u :: (p ++ v :: q)) := by
    rw [expand_append, expand_id _ _ _ _ hp, expand, if_pos rfl, expand_id _ _ _ _ hq]
    cases d
    · exact ((List.Perm.swap u v q).append_left p).trans List.perm_middle
    · exact List.perm_middle
  refine mem_words.mpr ⟨perm.nodup_iff.mpr hn', ?_⟩
  have e : (u :: (p ++ v :: q)).toFinset = B := by
    rw [List.toFinset_cons,he,insert_erase hu]
  ext x
  rw [List.mem_toFinset,perm.mem_iff,← List.mem_toFinset,e]

def delta (u v : α) (f : List α → (α → ℝ) → ℝ) (w : List α) (z : α → ℝ) :=
  f (expand u v true w) z - f (expand u v false w) z

theorem killed (h : Weak X C B f) (hu : u ∈ B) (hc : u ∉ C) (hv : v ∈ B.erase u)
    (hn : v ∈ C → ¬ (u ∈ X ↔ v ∈ X) → False)
    {w : List α} (hw : w ∈ words (B.erase u)) (z) (hz : Function.Injective z) :
    delta u v f w z = 0 := by
  obtain ⟨p,q,rfl,hp,hq⟩ := locate hw hv
  have he := expanded hw hu hv true
  simp only [delta,expand_append,expand_id _ _ _ _ hp,expand,if_pos rfl,
    expand_id _ _ _ _ hq,if_neg (by decide : false ≠ true)] at he ⊢
  exact sub_eq_zero.mpr (h p q u v he hc hn z hz)

theorem swap_mem {p q : List α} {a b : α} (hw : p ++ a :: b :: q ∈ words B) :
    p ++ b :: a :: q ∈ words B := by
  have hp := (List.Perm.swap a b q).append_left p
  obtain ⟨hn,rfl⟩ := mem_words.mp hw
  exact mem_words.mpr ⟨hp.nodup_iff.mpr hn, by ext; simp only [List.mem_toFinset,hp.mem_iff]⟩

theorem retain (h : Weak X C B f) (hu : u ∈ B) (hc : u ∉ C)
    (hv : v ∈ B.erase u) (hvc : v ∈ C) : Weak X C (B.erase u) (delta u v f) := by
  intro p q a b hw ha hb z hz
  have hav : a ≠ v := fun e => ha (e.symm ▸ hvc)
  suffices hh : ∀ d, f (expand u v d (p ++ a :: b :: q)) z =
      f (expand u v d (p ++ b :: a :: q)) z by
    exact congrArg₂ (· - ·) (hh true) (hh false)
  intro d
  have he := expanded hw hu hv d
  by_cases e : b = v
  · subst b
    have move {s t : α} (hs : s ∈ C → ¬ (a ∈ X ↔ s ∈ X) → False)
        (ht : t ∈ C → ¬ (a ∈ X ↔ t ∈ X) → False)
        (r w : List α) (hr : r ++ a :: s :: t :: w ∈ words B) :
        f (r ++ a :: s :: t :: w) z = f (r ++ s :: t :: a :: w) z := by
      rw [h _ _ _ _ hr ha hs z hz]
      have h' := swap_mem hr
      have hh := h (r ++ [s]) w a t (by simpa using h') ha ht z hz
      simpa using hh
    cases d <;> simp [expand_append,expand,hav,-mem_words] at he ⊢
    · exact move hb (fun h => (hc h).elim) _ _ he
    · exact move (fun h => (hc h).elim) hb _ _ he
  · simp only [expand_append,expand,if_neg hav,if_neg e] at he ⊢
    exact h _ _ a b he ha hb z hz

theorem delta_eq (u v : α) (f : List α → (α → ℝ) → ℝ) {w : List α}
    (hw : w ∈ words B) (hv : v ∈ B) (z) :
    delta u v f w z = f (before u v w) z - f (after u v w) z := by
  obtain ⟨p,q,rfl,hp,hq⟩ := locate hw hv
  rw [before_append _ _ _ _ hp,after_append _ _ _ _ hp]
  simp [delta,expand_append,expand_id _ _ _ _ hp,expand,expand_id _ _ _ _ hq]
end Pruning
end ShortVC

/-! Raw counts factors internal to X. Cost also charges for outside labels and permits leaf terms. -/

namespace TwoPoint
open Finset BigOperators
variable {α : Type} [DecidableEq α]

inductive Raw (X B : Finset α) : ℕ → (((α → ℝ) → ℝ)) → Prop
| base (c : ℝ) : Raw X B 0 (fun _ => c)
| edge {i j : α} {k : ℕ} (hi : i ∉ X → i ∈ B) (hj : j ∉ X → j ∈ B)
    (hk : i ∈ X → j ∈ X → 1 ≤ k) : Raw X B k (fun z => (z i - z j)⁻¹)
| mul {k m : ℕ} {f g : ((α → ℝ) → ℝ)} (hf : Raw X B k f) (hg : Raw X B m g) :
    Raw X B (k+m) (fun z => f z * g z)
| mono {k m : ℕ} {f : ((α → ℝ) → ℝ)} (hf : Raw X B k f) (h : k ≤ m) : Raw X B m f
| congr {k : ℕ} {f g : ((α → ℝ) → ℝ)} (hf : Raw X B k f)
    (h : ∀ z, Function.Injective z → f z = g z) : Raw X B k g

inductive Cost (X : Finset α) : Finset α → ℕ → (((α → ℝ) → ℝ)) → Prop
| raw {B : Finset α} {k : ℕ} {f : ((α → ℝ) → ℝ)} (hf : Raw X B k f) : Cost X B (B.card+k) f
| null (B : Finset α) (k : ℕ) : Cost X B k (fun _ => 0)
| leaf {i j : α} (hi : i ∈ X) (hj : j ∉ X) : Cost X {j} 0 (fun z => (z i - z j)⁻¹)
| mul {B D : Finset α} {k m : ℕ} {f g : ((α → ℝ) → ℝ)} (hf : Cost X B k f) (hg : Cost X D m g)
    (hd : Disjoint B D) : Cost X (B ∪ D) (k+m) (fun z => f z * g z)
| mono {B : Finset α} {k m : ℕ} {f : ((α → ℝ) → ℝ)} (hf : Cost X B k f) (h : k ≤ m) : Cost X B m f
| congr {B : Finset α} {k : ℕ} {f g : ((α → ℝ) → ℝ)} (hf : Cost X B k f)
    (h : ∀ z, Function.Injective z → f z = g z) : Cost X B k g
| add {B : Finset α} {k : ℕ} {f g : ((α → ℝ) → ℝ)} (hf : Cost X B k f) (hg : Cost X B k g) :
    Cost X B k (fun z => f z + g z)
| smul {B : Finset α} {k : ℕ} {f : ((α → ℝ) → ℝ)} (hf : Cost X B k f) (c : ℝ) :
    Cost X B k (fun z => c * f z)

variable {X B : Finset α} {k : ℕ} {f g : ((α → ℝ) → ℝ)} {i j : α}
theorem Raw.const (X B : Finset α) (c : ℝ) : Raw X B 0 (fun _ => c) := .base c
theorem Cost.zero (X B : Finset α) (k : ℕ) : Cost X B k (fun _ => 0) := .null B k
theorem Raw.toCost (hf : Raw X B k f) : Cost X B (B.card+k) f := .raw hf
theorem Cost.const (X : Finset α) (c : ℝ) : Cost X ∅ 0 (fun _ => c) :=
  (Raw.const X ∅ c).toCost
theorem Cost.sub (hf : Cost X B k f) (hg : Cost X B k g) :
    Cost X B k (fun z => f z - g z) :=
  (hf.add (hg.smul (-1))).congr (by intros; ring)
theorem Cost.leaf' (hi : i ∈ X) (hj : j ∉ X) :
    Cost X {j} 0 (fun z => (z j - z i)⁻¹) :=
  ((Cost.leaf hi hj).smul (-1)).congr (by intro z _; rw [← neg_sub (z i) (z j), inv_neg, neg_one_mul])
theorem Cost.sum {β : Type*} {F : β → (((α → ℝ) → ℝ))} (s : Finset β)
    (h : ∀ i ∈ s, Cost X B k (F i)) : Cost X B k (fun z => ∑ i in s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cost.zero X B k
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
end TwoPoint

namespace ShortVC.Pruning
open Finset BigOperators TwoPoint
variable {α : Type} [DecidableEq α] {X C B D E : Finset α} {u v : α} {f : List α → (α → ℝ) → ℝ}

theorem raw_word (w : List α) (hn : w.Nodup) (he : ∀ i ∈ w, i ∉ X → i ∈ E) :
    Raw X E ((w.toFinset ∩ X).card - 1) (fun z => coeff z w) := by
  induction w with
  | nil => simpa [coeff] using Raw.const X E 1
  | cons a w ih =>
    cases w with
    | nil =>
      apply Raw.mono (Raw.const X E 1)
      exact Nat.zero_le _
    | cons b w =>
      have hr := ih hn.of_cons (fun i hi => he i (List.mem_cons_of_mem _ hi))
      let T := (b :: w).toFinset ∩ X
      have hsub : T ⊆ (a :: b :: w).toFinset ∩ X := by
        intro i hi
        exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _
          (List.mem_toFinset.mp (mem_inter.mp hi).1)), (mem_inter.mp hi).2⟩
      have hcard := card_le_of_subset hsub
      have step : a ∈ X → b ∈ X →
          1 ≤ ((a :: b :: w).toFinset ∩ X).card - 1 - (T.card - 1) := by
        intro ha hb
        have hpos : 0 < T.card := card_pos.mpr
          ⟨b,mem_inter.mpr ⟨by simp,hb⟩⟩
        have hlt : T.card < ((a :: b :: w).toFinset ∩ X).card := by
          apply card_lt_card
          refine ⟨hsub,fun h => hn.not_mem ?_⟩
          exact List.mem_toFinset.mp (mem_inter.mp (h (mem_inter.mpr ⟨by simp,ha⟩))).1
        rw [Nat.sub_sub, Nat.add_sub_of_le hpos]
        exact Nat.sub_pos_of_lt hlt
      have he' := Raw.edge (he a (by simp)) (he b (by simp)) step
      apply (he'.mul hr).mono
      change _ + (T.card - 1) ≤ _
      omega

def Insertion (α : Type) [DecidableEq α] : Prop :=
  ∀ (z : α → ℝ), Function.Injective z → ∀ (S : Finset α) (u : α), u ∈ S →
    1 < S.card → ∀ f : List α → ℝ,
      P z S f = ∑ v in S.erase u, (z u - z v)⁻¹ * P z (S.erase u)
        (fun w => f (before u v w) - f (after u v w))

theorem insert_delta (ins : Insertion α) (hu : u ∈ B) (h : 1 < B.card)
    (f : List α → (α → ℝ) → ℝ) (z) (hz : Function.Injective z) :
    P z B (fun w => f w z) = ∑ v in B.erase u, (z u - z v)⁻¹ *
      P z (B.erase u) (fun w => delta u v f w z) := by
  rw [ins z hz B u hu h]
  refine sum_congr rfl fun v hv => congrArg (fun x => (z u - z v)⁻¹ * x) ?_
  unfold P
  exact sum_congr rfl fun w hw => congrArg (fun x => coeff z w * x) (delta_eq u v f hw hv z).symm

theorem vanish (ins : Insertion α) (hf : Weak X C B f)
    (h : 1 < B.card) (hu : u ∈ B) (hc : u ∉ C)
    (hn : ∀ v ∈ B, v ∈ C → ¬ (u ∈ X ↔ v ∈ X) → False)
    (z) (hz : Function.Injective z) : P z B (fun w => f w z) = 0 := by
  rw [insert_delta ins hu h f z hz]
  apply sum_eq_zero
  intro v hv
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro w hw
  exact mul_eq_zero_of_right _ (killed hf hu hc hv (hn v (mem_of_mem_erase hv)) hw z hz)

theorem pure (ins : Insertion α) (hf : Sensitive X C B f) (h : 1 < B.card)
    (hp : ∀ a ∈ B, ∀ b ∈ B, a ∈ X ↔ b ∈ X)
    (z) (hz : Function.Injective z) : P z B (fun w => f w z) = 0 := by
  have hw : Weak X ∅ B f := by
    intro p q a b hab _ _
    apply hf p q a b hab
    intro _ hn
    obtain ⟨_,rfl⟩ := mem_words.mp hab
    exact hn (hp a (by simp) b (by simp))
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card by omega)
  exact vanish ins hw h hu (not_mem_empty _) (fun v _ hv => (not_mem_empty _ hv).elim) z hz

theorem internal (ins : Insertion α) {k m : ℕ} {R : (α → ℝ) → ℝ}
    (hf : Weak X C B f) (hn : (B ∩ C).Nonempty)
    (he : (B ∩ C) \ X ⊆ E) (hd : Disjoint (E ∪ (B \ X)) D)
    (hr : Raw X E m R) (hg : ∀ w ∈ words B, Cost X D k (f w)) :
    Cost X ((E ∪ (B \ X)) ∪ D) (E.card + (m + (((B ∩ C) ∩ X).card - 1)) + k)
      (fun z => R z * P z B (fun w => f w z)) := by
  induction B using Finset.strongInductionOn generalizing f R with
  | _ B ih =>
    by_cases hs : B ⊆ C
    · have eq : B ∩ C = B := inter_eq_left.mpr hs
      rw [eq] at he ⊢
      rw [union_eq_left.mpr he] at hd ⊢
      unfold P
      simp only [Finset.mul_sum]
      apply Cost.sum
      intro w hw
      obtain ⟨hw1,hw2⟩ := mem_words.mp hw
      have hw3 := raw_word (X := X) (E := E) w hw1 (by
        intro i hi hx
        apply he
        rw [← hw2]
        exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,hx⟩)
      rw [hw2] at hw3
      exact ((hr.mul hw3).toCost.mul (hg w hw) hd).congr (by intros; rw [mul_assoc])
    obtain ⟨u,hu,hc⟩ := not_subset.mp hs
    have eq : B.erase u ∩ C = B ∩ C := by
      ext i
      by_cases h : i = u
      · simp [h,hc]
      · simp [h]
    have h : 1 < B.card := by
      have ht : 0 < (B.erase u).card := card_pos.mpr (by
        rw [← eq] at hn
        exact hn.mono (inter_subset_left _ _))
      rw [card_erase_of_mem hu] at ht
      exact Nat.lt_of_sub_pos ht
    let A := E ∪ (B \ X)
    let T := E ∪ (B.erase u \ X)
    have hsub : T ⊆ A := union_subset_union (Subset.refl _) (sdiff_subset_sdiff (erase_subset _ _) (Subset.refl _))
    let n := E.card + (m + (((B ∩ C) ∩ X).card - 1)) + k
    have step : ∀ v ∈ B.erase u, Cost X (A ∪ D) n
        (fun z => R z * ((z u - z v)⁻¹ * P z (B.erase u) (fun w => delta u v f w z))) := by
      intro v hv
      by_cases ok : v ∈ C ∧ ¬ (u ∈ X ↔ v ∈ X)
      · have recur : ∀ {G : (α → ℝ) → ℝ}, Raw X E m G →
            Cost X (T ∪ D) n (fun z => G z * P z (B.erase u) (fun w => delta u v f w z)) := by
          intro G hG
          have r := ih (B.erase u) (erase_ssubset hu) (retain hf hu hc hv ok.1)
            (eq.symm ▸ hn) (by rw [eq]; exact he) (Disjoint.mono_left hsub hd) hG
            (fun w hw => (hg _ (expanded hw hu hv true)).sub (hg _ (expanded hw hu hv false)))
          rw [eq] at r
          exact r
        by_cases leaf : u ∉ X ∧ u ∉ E
        · have vx : v ∈ X := by
            by_contra e
            exact ok.2 (iff_of_false leaf.1 e)
          have huT : u ∉ T := by simp [T,leaf.2]
          have huA : u ∈ A := mem_union_right _ (mem_sdiff.mpr ⟨hu,leaf.1⟩)
          have hdis : Disjoint ({u} : Finset α) (T ∪ D) := by
            exact disjoint_singleton_left.mpr
              (fun h => (mem_union.mp h).elim huT (disjoint_left.mp hd huA))
          have hset : {u} ∪ (T ∪ D) = A ∪ D := by
            ext i
            by_cases hi : i = u
            · subst i; simp [A,hu,leaf.1]
            · simp [T,A,hi]
          have r := (Cost.leaf' vx leaf.1).mul (recur hr) hdis
          rw [hset,zero_add] at r
          exact r.congr (by intros; rw [mul_left_comm])
        · have huE : u ∉ X → u ∈ E := fun hx => by
            by_contra e
            exact leaf ⟨hx,e⟩
          have hvE : v ∉ X → v ∈ E := fun hx =>
            he (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_of_mem_erase hv,ok.1⟩,hx⟩)
          have edge : Raw X E 0 (fun z : α → ℝ => (z u - z v)⁻¹) :=
            Raw.edge huE hvE (fun a b => (ok.2 (iff_of_true a b)).elim)
          have hset : T = A := by
            ext i
            by_cases hi : i = u
            · subst i
              by_cases hx : u ∈ X
              · simp [T,A,hx]
              · simp [T,A,huE hx]
            · simp [T,A,hi]
          have r := recur (hr.mul edge)
          rw [hset] at r
          exact r.congr (by intros; rw [mul_assoc])
      · apply (Cost.zero X (A ∪ D) n).congr
        intro z hz
        have h0 : P z (B.erase u) (fun w => delta u v f w z) = 0 := by
          apply sum_eq_zero
          intro w hw
          exact mul_eq_zero_of_right _ (killed hf hu hc hv (fun a b => ok ⟨a,b⟩) hw z hz)
        rw [h0,mul_zero,mul_zero]
    apply (Cost.sum _ step).congr
    intro z hz
    rw [insert_delta ins hu h f z hz,Finset.mul_sum]
end ShortVC.Pruning

namespace ShortVC.Pruning
open Finset BigOperators TwoPoint
variable {α : Type} [DecidableEq α] {X C B D : Finset α} {l v : α} {f : List α → (α → ℝ) → ℝ}

theorem external (ins : Insertion α) (hf : Sensitive X C B f)
    (hl : l ∈ X) (hv : v ∈ B) (hmax : v ∈ X → B ⊆ X)
    {k : ℕ} (hd : Disjoint (B \ X) D) (hg : ∀ w ∈ words B, Cost X D k (f w)) :
    Cost X ((B \ X) ∪ D) ((B ∩ C).card + (if v ∈ X then 1 else 0) + k)
      (fun z => (z l - z v)⁻¹ * P z B (fun w => f w z)) := by
  by_cases h : 1 < B.card
  · have zero : (∀ z, Function.Injective z → P z B (fun w => f w z) = 0) →
        Cost X ((B \ X) ∪ D) ((B ∩ C).card + (if v ∈ X then 1 else 0) + k)
          (fun z => (z l - z v)⁻¹ * P z B (fun w => f w z)) := by
      intro hz
      apply (Cost.zero _ _ _).congr
      intro z hi
      rw [hz z hi,mul_zero]
    by_cases vx : v ∈ X
    · exact zero (pure ins hf h (fun a ha b hb => iff_of_true (hmax vx ha) (hmax vx hb)))
    by_cases surv : v ∈ C ∨ ((B ∩ C) ∩ X).Nonempty
    · have hn : (B ∩ C).Nonempty := surv.elim
        (fun hc => ⟨v,mem_inter.mpr ⟨hv,hc⟩⟩) (fun ht => ht.mono (inter_subset_left _ _))
      let E := insert v ((B ∩ C) \ X)
      have hsub : E ⊆ B \ X := insert_subset (mem_sdiff.mpr ⟨hv,vx⟩)
        (sdiff_subset_sdiff (inter_subset_left _ _) (Subset.refl _))
      have he : Raw X E 0 (fun z : α → ℝ => (z l - z v)⁻¹) :=
        Raw.edge (fun h => (h hl).elim) (fun _ => mem_insert_self _ _) (fun _ h => (vx h).elim)
      have r := internal ins (weaken hf) hn (subset_insert _ _)
        (by rw [union_eq_right.mpr hsub]; exact hd) he hg
      rw [union_eq_right.mpr hsub,zero_add] at r
      apply r.mono
      rw [if_neg vx,add_zero]
      apply Nat.add_le_add_right
      rw [← card_sdiff_add_card_inter (B ∩ C) X]
      rcases surv with hc | hx
      · have ev : v ∈ (B ∩ C) \ X := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv,hc⟩,vx⟩
        rw [insert_eq_of_mem ev]
        exact Nat.add_le_add_left (Nat.sub_le _ _) _
      · have hh := card_pos.mpr hx
        have hle : E.card ≤ ((B ∩ C) \ X).card + 1 := card_insert_le _ _
        exact (Nat.add_le_add_right hle _).trans (by
          rw [add_assoc, Nat.add_sub_of_le hh])
    · apply zero
      apply vanish ins (weaken hf) h hv (fun hc => surv (.inl hc))
      intro w hw hc hn
      apply hn
      exact iff_of_false vx (fun hx => surv (.inr ⟨w,mem_inter.mpr ⟨mem_inter.mpr ⟨hw,hc⟩,hx⟩⟩))
  · have heq : B = {v} := by
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) _ |>.symm
      simpa using le_of_not_gt h
    subst B
    simp only [P_singleton]
    have hw := hg [v] (by simp [words_singleton])
    by_cases vx : v ∈ X
    · have hz : ({v} : Finset α) \ X = ∅ := by ext; simp; aesop
      rw [hz] at hd ⊢
      have edge : Raw X ∅ 1 (fun z : α → ℝ => (z l - z v)⁻¹) :=
        Raw.edge (fun h => (h hl).elim) (fun h => (h vx).elim) (fun _ _ => le_rfl)
      apply (edge.toCost.mul hw hd).mono
      simp [vx]
    · have hz : ({v} : Finset α) \ X = {v} := by ext; simp; aesop
      rw [hz] at hd ⊢
      apply ((Cost.leaf hl vx).mul hw hd).mono
      simp [vx]
end ShortVC.Pruning

/-! Use adjacent exchanges away from the cover to discard insensitive blocks. -/

namespace ShortVC
open TwoPoint
variable {α : Type} [DecidableEq α] {X C B : Finset α} {l v : α} {f : List α → (α → ℝ) → ℝ}

/-- The internal word sum of a pure nonsingleton block vanishes. -/
theorem pure_zero (hf : Sensitive X C B f) (h : 1 < B.card)
    (hp : ∀ a ∈ B, ∀ b ∈ B, a ∈ X ↔ b ∈ X)
    (z) (hz : Function.Injective z) : P z B (fun w => f w z) = 0 :=
  Pruning.pure insertWord hf h hp z hz

/-- Prune one block with its external denominator and an arbitrary
continuation on a disjoint set of Y labels. -/
theorem prune (hf : Sensitive X C B f) (hl : l ∈ X) (hv : v ∈ B) (hmax : v ∈ X → B ⊆ X)
    {D : Finset α} {k : ℕ} (hd : Disjoint (B \ X) D) (hg : ∀ w ∈ words B, Cost X D k (f w)) :
    Cost X ((B \ X) ∪ D) ((B ∩ C).card + (if v ∈ X then 1 else 0) + k)
      (fun z => (z l - z v)⁻¹ * P z B (fun w => f w z)) :=
  Pruning.external insertWord hf hl hv hmax hd hg
end ShortVC

namespace ShortVC.Outer
open Finset BigOperators TwoPoint
variable {α : Type} [DecidableEq α] [Fintype α]
variable {X C S : Finset α} {l : α} {D : Blocks α} {f : List α → ℝ}

def budget (X : Finset α) : Blocks α → ℕ
  | [] => 0
  | (_,v)::D => (if v ∈ X then 1 else 0) + budget X D

def Valid (X : Finset α) (S : Finset α) : Blocks α → Prop
  | [] => S = univ
  | (B,v)::D => Disjoint B S ∧ v ∈ B ∧ (v ∈ X → B ⊆ X) ∧
      (v ∉ X → budget X D = 0) ∧ Valid X (B ∪ S) D

theorem reach_valid (h : Reach X l S D) :
    Valid X S D ∧ (¬ S ⊆ X → budget X D = 0) := by
  induction h with
  | start => exact ⟨rfl,fun _ => rfl⟩
  | @step S A D v _ sub _ hv va hx ih =>
    rw [Valid,sdiff_union_of_subset sub]
    refine ⟨⟨disjoint_sdiff_self_left,mem_sdiff.mpr ⟨hv,va⟩,
      fun e => (sdiff_subset _ _).trans (hx e),fun e => ih.2 (fun u => e (u hv)),ih.1⟩,?_⟩
    intro hn
    have ns : ¬ S ⊆ X := fun u => hn (sub.trans u)
    simp [budget,mt hx ns,ih.2 ns]

theorem P_eq {z : α → ℝ} {B : Finset α} {g h : List α → ℝ}
    (e : ∀ w ∈ words B, g w = h w) : P z B g = P z B h := by
  apply sum_congr rfl
  intro w hw
  rw [e w hw]

theorem invariant_run (hf : Invariant X C l f) (D : Blocks α) (z : α → ℝ) :
    Invariant X C l (run P l f D z) := by
  induction D with
  | nil => exact hf
  | cons d D ih =>
    obtain ⟨B,v⟩ := d
    intro p q a b ha hb h
    simp only [run]
    congr 1
    apply P_eq
    intro w _
    have e := ih p (q ++ w) a b ha hb h
    have e' := ih (w ++ p) q a b ha hb h
    simp only [List.append_assoc,List.cons_append] at e e' ⊢
    rw [e,e']

def bracket (l : α) (f : List α → ℝ) (D : Blocks α) (w b : List α) (z : α → ℝ) :=
  run P l f D z (w ++ b) - run P l f D z (b ++ w)

theorem sensitive_run (hf : Invariant X C l f) (D : Blocks α) (w : List α)
    {B : Finset α} (hl : l ∉ B) : Sensitive X C B (bracket l f D w) := by
  intro p q a b hw h z _
  have e := (mem_words.mp hw).2
  have ha : a ≠ l := by
    rintro rfl
    apply hl
    rw [← e]
    simp
  have hb : b ≠ l := by
    rintro rfl
    apply hl
    rw [← e]
    simp
  have u := invariant_run hf D z (w ++ p) q a b ha hb h
  have v := invariant_run hf D z p (q ++ w) a b ha hb h
  simp only [bracket,List.append_assoc,List.cons_append] at u v ⊢
  rw [u,v]

theorem partition (B S C : Finset α) (h : Disjoint B S) :
    (B ∩ C) ∪ (C \ (B ∪ S)) = C \ S := by
  ext i
  have hn : i ∈ B → i ∉ S := fun u => disjoint_left.mp h u
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

theorem cost_run (hf : Invariant X C l f) (hl : l ∈ X)
    (hs : l ∈ S) (h : Valid X S D) (w : List α) :
    Cost X (Xᶜ \ S) ((C \ S).card + budget X D) (fun z => run P l f D z w) := by
  induction D generalizing S w with
  | nil =>
    change S = univ at h
    subst S
    have e (T : Finset α) : T \ univ = ∅ := by ext; simp
    simpa [budget,run,e] using Cost.const X (f w)
  | cons d D ih =>
    obtain ⟨B,v⟩ := d
    rw [Valid] at h
    obtain ⟨hd,hv,hm,_,hr⟩ := h
    have hh := ih (mem_union_right B hs) hr
    have dis : Disjoint (B \ X) (Xᶜ \ (B ∪ S)) := by
      exact disjoint_left.mpr fun i a b => (mem_sdiff.mp b).2 (mem_union_left _ (mem_sdiff.mp a).1)
    have hcost := prune (sensitive_run hf D w (disjoint_left.mp hd.symm hs)) hl hv hm dis
      (fun b _ => (hh (w ++ b)).sub (hh (b ++ w)))
    have eq : B \ X = B ∩ Xᶜ := by ext; simp
    have dc : Disjoint (B ∩ C) (C \ (B ∪ S)) := by
      exact disjoint_left.mpr fun i a b => (mem_sdiff.mp b).2 (mem_union_left _ (mem_inter.mp a).1)
    have count : (C \ S).card = (B ∩ C).card + (C \ (B ∪ S)).card := by
      rw [← partition B S C hd,card_union_eq dc]
    rw [eq,partition B S Xᶜ hd] at hcost
    rw [count,budget,show (B ∩ C).card + (C \ (B ∪ S)).card +
      ((if v ∈ X then 1 else 0) + budget X D) =
      (B ∩ C).card + (if v ∈ X then 1 else 0) + ((C \ (B ∪ S)).card + budget X D) by ac_rfl]
    exact hcost

theorem pure_run (hf : Invariant X C l f) (D : Blocks α) (w : List α)
    {B : Finset α} (hl : l ∉ B) (hb : 1 < B.card) (hx : B ⊆ X) (v : α)
    {z : α → ℝ} (hz : Function.Injective z) :
    run P l f ((B,v)::D) z w = 0 := by
  have he := pure_zero (sensitive_run hf D w hl) hb
    (fun _ ha _ hc => iff_of_true (hx ha) (hx hc)) z hz
  rw [run]
  exact mul_eq_zero_of_right _ he

theorem rules : Rules (α := α) P := by
  refine ⟨P_singleton,?_,Cut⟩
  intro z S c g
  unfold P
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem closed (X : Finset α) (k : ℕ) : Closed (Cost X Xᶜ k) where
  congr h e := h.congr e
  sum T _ h := Cost.sum T h

theorem run_sub (f g : List α → ℝ) (D : Blocks α) (z : α → ℝ) (w : List α) :
    run P l (fun a => f a - g a) D z w = run P l f D z w - run P l g D z w := by
  induction D generalizing w with
  | nil => rfl
  | cons d D ih =>
    obtain ⟨B,v⟩ := d
    simp only [run,ih,P,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring

theorem run_sum {ι : Type} (T : Finset ι) (g : ι → List α → ℝ)
    (D : Blocks α) (z : α → ℝ) (w : List α) :
    run P l (fun a => ∑ i in T, g i a) D z w = ∑ i in T, run P l (g i) D z w := by
  induction D generalizing w with
  | nil => rfl
  | cons d D ih =>
    obtain ⟨B,v⟩ := d
    simp only [run,ih,P,← Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
end ShortVC.Outer

namespace ShortVC.Outer
open Finset BigOperators
variable {α : Type} [DecidableEq α] [Fintype α]
variable {X S : Finset α} {l a b : α} {D : Blocks α} {f : List α → ℝ}

def diff (l a b : α) (p q : List α) (g : List α → ℝ) :=
  g (p ++ [l,a,b] ++ q) - g (p ++ [b,l,a] ++ q) -
  (g (p ++ [a,l,b] ++ q) - g (p ++ [b,a,l] ++ q))

def Cancels (X : Finset α) (l : α) (g : List α → ℝ) :=
  ∀ a b, a ∈ X → b ∈ X → l ≠ a → l ≠ b → a ≠ b →
    ∀ p q, (∀ i, i ∈ p ∨ i ∈ q ↔ i ∉ ({b,a,l} : Finset α)) → diff l a b p q g = 0

private theorem logic {U V B S : Prop} (e : U ∨ V ↔ ¬ (B ∨ S)) (h : B → ¬ S) :
    (U ∨ B ∨ V ↔ ¬ S) ∧ ((U ∨ B) ∨ V ↔ ¬ S) := by tauto

theorem transport (h : Valid X S D) (z : α → ℝ) (p q : List α)
    (hc : ∀ u v : List α, (∀ i, i ∈ u ∨ i ∈ v ↔ i ∉ S) →
      diff l a b (u ++ p) (q ++ v) f = 0) :
    diff l a b p q (run P l f D z) = 0 := by
  induction D generalizing S p q with
  | nil =>
    change S = univ at h
    subst S
    simpa [run] using hc [] [] (by simp)
  | cons d D ih =>
    obtain ⟨B,r⟩ := d
    rw [Valid] at h
    obtain ⟨hd,_,_,_,hr⟩ := h
    simp only [diff,run,P,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro w hw
    have mem (i : α) : i ∈ w ↔ i ∈ B := by rw [← (mem_words.mp hw).2]; simp
    have right := ih hr p (q ++ w) (by
      intro u v e
      rw [List.append_assoc]
      apply hc
      intro i
      have es := e i
      have hn : i ∈ B → i ∉ S := fun u => disjoint_left.mp hd u
      simp only [List.mem_append,mem,mem_union] at es ⊢
      exact (logic es hn).1)
    have left := ih hr (w ++ p) q (by
      intro u v e
      rw [← List.append_assoc]
      apply hc
      intro i
      have es := e i
      have hn : i ∈ B → i ∉ S := fun u => disjoint_left.mp hd u
      simp only [List.mem_append,mem,mem_union] at es ⊢
      exact (logic es hn).2)
    simp only [diff,List.append_assoc,List.cons_append,List.nil_append] at left right ⊢
    linear_combination (z l - z r)⁻¹ * coeff z w * right - (z l - z r)⁻¹ * coeff z w * left

theorem two (h : Valid X ({b,a,l} : Finset α) D) (hc : Cancels X l f)
    (ha : a ∈ X) (hb : b ∈ X) (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b) (z : α → ℝ) :
    run P l f (({a},a)::({b},b)::D) z [l] = 0 := by
  have he := transport (l := l) (a := a) (b := b) (f := f) h z [] [] (by
    intro u v e
    simpa using hc a b ha hb la lb ab u v e)
  simp only [run,P_singleton,List.cons_append,List.nil_append,diff,List.append_nil] at he ⊢
  linear_combination (z l - z a)⁻¹ * (z l - z b)⁻¹ * he

theorem small_eq {B : Finset α} (ha : a ∈ B) (h : ¬ 1 < B.card) : B = {a} := by
  ext i
  rw [mem_singleton]
  exact ⟨fun hi => card_le_one_iff.mp (le_of_not_gt h) hi ha,fun e => e.symm ▸ ha⟩

theorem over (h : Valid X {l} D) (hc : Cancels X l f) (hf : Invariant X univ l f)
    (hu : 1 < budget X D) {z : α → ℝ} (hz : Function.Injective z) :
    run P l f D z [l] = 0 := by
  cases D with
  | nil => simp [budget] at hu
  | cons d D =>
    obtain ⟨A,a⟩ := d
    rw [Valid] at h
    obtain ⟨da,ha,ma,ua,h⟩ := h
    have ax : a ∈ X := by
      by_contra e
      simp [budget,e,ua e] at hu
    have la : l ∉ A := disjoint_left.mp da.symm (mem_singleton_self _)
    by_cases ca : 1 < A.card
    · exact pure_run hf D [l] la ca (ma ax) a hz
    have eq := small_eq ha ca
    subst A
    have na : l ≠ a := by simpa using la
    cases D with
    | nil => simp [budget,ax] at hu
    | cons d D =>
      obtain ⟨B,b⟩ := d
      rw [Valid] at h
      obtain ⟨db,hb,mb,ub,h⟩ := h
      have bx : b ∈ X := by
        by_contra e
        simp [budget,ax,e,ub e] at hu
      have lb : l ∉ B := disjoint_left.mp db.symm (by simp)
      have ab : a ∉ B := disjoint_left.mp db.symm (by simp)
      by_cases cb : 1 < B.card
      · have zero := fun w => pure_run hf D w lb cb (mb bx) b hz
        rw [run,P_singleton,zero,zero,sub_self,mul_zero]
      have eb := small_eq hb cb
      subst B
      rw [show ({b} ∪ ({a} ∪ {l}) : Finset α) = {b,a,l} by ext; simp] at h
      exact two h hc ax bx na (by simpa using lb) (by simpa using ab) z
end ShortVC.Outer
