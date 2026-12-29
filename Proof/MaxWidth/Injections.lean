import Proof.MaxWidth.Family
import Proof.MaxWidth.Sampling
import Mathlib.Data.Fintype.CardEmbedding

import Mathlib.Combinatorics.Hall.Finite

/-! # Crossing edges at a top tie -/

section
open MaxWidth MaxWidth.LowerBounds.VertexCover
open MaxWidth.LowerBounds.VertexCover Finset
namespace Exchange

theorem crossing {m r : ℕ} (X : Finset (Fin m)) (hx : X.card = r+2)
    (B : BraidForm m)
    (h : ¬ ∃ C : Finset (Fin m), C.card ≤ r-1 ∧ ∀ u v,
      B.graph.Adj u v → ¬ (u ∈ X ↔ v ∈ X) → u ∈ C ∨ v ∈ C) :
    ∃ g : Fin r × Bool ↪ Fin m, ∀ i, g (i,false) ∈ X ∧ g (i,true) ∉ X ∧
      B.graph.Adj (g (i,false)) (g (i,true)) := by
  classical
  obtain ⟨D,hd,cd⟩ := exists_smaller_set X 2 (by omega)
  let T (x : Fin m) := if x ∈ X then D ∪ univ.filter (fun y => y ∉ X ∧ B.graph.Adj x y)
                      else univ
  have hall (S : Finset (Fin m)) : S.card ≤ (S.biUnion T).card := by
    by_cases sub : S ⊆ X
    · rcases S.eq_empty_or_nonempty with e|⟨a,ha⟩
      · simp [e]
      let U := S.biUnion T
      have du : D ⊆ U := by
        intro y hy
        exact mem_biUnion.mpr ⟨a,ha,by simp [T,sub ha,hy]⟩
      by_contra! bad
      apply h
      let C := (X \ S) ∪ (U \ D)
      refine ⟨C,?_,?_⟩
      · apply (card_union_le _ _).trans
        have su := card_sdiff_add_card_eq_card sub
        have ud := card_sdiff_add_card_eq_card du
        change U.card < S.card at bad
        have hlt : (X \ S).card + (U \ D).card < r := by linarith
        exact Nat.le_pred_of_lt hlt
      have cover (x y) (e : B.graph.Adj x y) (p : x ∈ X) (q : y ∉ X) :
          x ∈ C ∨ y ∈ C := by
        by_cases xs : x ∈ S
        · right
          apply mem_union_right
          exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,xs,by simp [T,p,q,e]⟩,fun d => q (hd d)⟩
        exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨p,xs⟩))
      intro x y e ne
      by_cases p : x ∈ X
      · exact cover x y e p (fun q => ne (iff_of_true p q))
      exact (cover y x e.symm (by_contra fun q => ne (iff_of_false p q)) p).symm
    obtain ⟨x,xs,xn⟩ := not_subset.mp sub
    apply card_le_of_subset
    intro y _
    exact mem_biUnion.mpr ⟨x,xs,by simp [T,xn]⟩
  obtain ⟨f,hf,ft⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  let A := X.filter fun x => f x ∈ D
  have ca : A.card ≤ 2 := by
    rw [← card_image_of_injective A hf,← cd]
    apply card_le_of_subset
    rintro y hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx').2
  obtain ⟨R,hr,cr⟩ := exists_smaller_set (X \ A) r (by
    rw [card_sdiff (show A ⊆ X from filter_subset _ _),hx]; omega)
  let u := (Fintype.equivFinOfCardEq (show Fintype.card R = r by simp [cr])).symm
  let a (i : Fin r) : Fin m := u i
  have ia : Function.Injective a := fun _ _ e => u.injective (Subtype.ext e)
  have ax (i) : a i ∈ X := (mem_sdiff.mp (hr (u i).property)).1
  have edge (i) : f (a i) ∉ X ∧ B.graph.Adj (a i) (f (a i)) := by
    have nd : f (a i) ∉ D := fun d =>
      (mem_sdiff.mp (hr (u i).property)).2 (mem_filter.mpr ⟨ax i,d⟩)
    simpa [T,ax i,nd] using ft (a i)
  have dis (i j) : a i ≠ f (a j) := fun e => (edge j).1 (e ▸ ax i)
  let g (p : Fin r × Bool) := if p.2 then f (a p.1) else a p.1
  have ig : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;> simp [g,dis,Ne.symm (dis j i),hf.eq_iff,ia.eq_iff]
  exact ⟨⟨g,ig⟩,fun i => ⟨ax i,edge i⟩⟩
end Exchange
open MaxWidth MaxWidth.LowerBounds.VertexCover
namespace Exchange

theorem crossObstruction {m r : ℕ} [NeZero m] (hr : 0 < r) (hm : 2*r+3 = m)
    (X : Finset (Fin m)) (hx : X.card = r+2)
    (k : ℕ) (B : BraidForm m) (F : Fin k → BraidForm m) (o : Fin k → ℝ)
    (rep : IsBraidUnitRepresentation m k (Maximum m) B F o) :
    ∃ i, ∃ g : Fin r × Bool ↪ Fin m, ∀ j, g (j,false) ∈ X ∧ g (j,true) ∉ X ∧
      (F i).graph.Adj (g (j,false)) (g (j,true)) := by
  have hy : (Xᶜ : Finset (Fin m)).card = r+1 := by
    rw [Finset.card_compl,Fintype.card_fin,hx,← hm]
    omega
  by_contra hn
  apply ShortVC.Outer.crossExclude (t := r-1) rep X _ (by omega) (by omega)
  intro i
  exact by_contra fun h => hn ⟨i,crossing X hx (F i) h⟩

end Exchange

namespace Exchange
open BigOperators MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
variable {n m a b : ℕ}
lemma crossLive [NeZero n] [NeZero m] (N : Fan n a b)
    (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ l, N.A i l = 0)
    (e : Fin m ↪ Fin n) (y : Point n) (ht : Tie (Finset.univ.image e) y)
    (hy : GenericAt N (Finset.univ.image e) y)
    (hc : ∀ i, rowSupport (N.A i) ⊆ Finset.univ.image e → (rowSupport (N.A i)).card ≤ 2)
    (r : ℕ) (hp : 0 < r) (hm : 2*r+3 = m) :
    ∃ k, N.inner k y = 0 ∧ ∃ g : Fin r × Bool ↪ Fin m,
      ∀ i, Edge N k (e (g (i,false))) (e (g (i,true))) := by
  classical
  apply surviveWith N he hz e y ht hy hc r
  intro S F w rep
  obtain ⟨X,_,hx⟩ := Finset.exists_smaller_set (Finset.univ : Finset (Fin m))
    (r+2) (by simp; omega)
  obtain ⟨k,g,hg⟩ := crossObstruction hp hm X hx b S F w rep
  exact ⟨k,⟨_,_,(hg ⟨0,hp⟩).2.2⟩,g,fun i => (hg i).2.2⟩
end Exchange
end

/-! # Injective sampling and the factorial gain -/

section
open BigOperators
open Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Upgrade
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m b r : ℕ}
lemma factor_lower [DecidableEq I] {E : Fin b → A → A → Prop} {x : Slots m I → A}
    (h : Covers r E x) : (r.factorial : ℝ) ≤ mass r E x := by
  obtain ⟨d,hd⟩ := h
  let W := fun s k (g : Fin r × Bool ↪ Fin m) => weight (E k) x (d k) s g
  have hw : ∀ s k g, 0 ≤ W s k g := by
    intro s k g
    refine mul_nonneg (Finset.prod_nonneg fun i _ => ?_) (Finset.prod_nonneg fun j _ => ?_)
    · unfold hit; split <;> norm_num
    · unfold bit; split <;> norm_num
  have hs : ∀ s, (r.factorial : ℝ) ≤ ∑ k, ∑ g, W s k g := by
    intro s
    obtain ⟨k,hk,g,hg⟩ := hd s
    let p := fun σ : Equiv.Perm (Fin r) =>
      (Equiv.prodCongr σ (Equiv.refl Bool)).toEmbedding.trans g
    have inj : Function.Injective p := by
      intro σ τ e
      apply Equiv.ext; intro i
      have eq := congrArg (fun f : Fin r × Bool ↪ Fin m => f (i,false)) e
      exact congrArg Prod.fst (g.injective eq)
    calc
      _ = ∑ _σ : Equiv.Perm (Fin r), (1:ℝ) := by simp [card_univ,Fintype.card_perm]
      _ = ∑ j in univ.image p, W s k j := by
        rw [sum_image (fun _ _ _ _ h => inj h)]
        apply sum_congr rfl
        intro σ _
        have htop : ∀ i, hit (E k) (fun u => x (Sum.inl (p σ (i,u)))) = 1 :=
          fun i => if_pos (hg (σ i))
        have hlow : ∀ j, bit (E k) (fun u => x (Sum.inr (j,u))) (d k j) (s j) = 1 :=
          fun j => if_pos (hk j)
        simp only [W, weight, htop, hlow, Finset.prod_const_one, one_mul]
      _ ≤ ∑ g', W s k g' := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hw s k j)
      _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ g, W s k g)
        (fun k _ => Finset.sum_nonneg fun g _ => hw s k g) (Finset.mem_univ _)
  have hc := avg_mono (f := fun _ => (r.factorial : ℝ)) (g := fun s => ∑ k, ∑ g, W s k g) hs
  rw [avg_const, avg_swap (fun s k => ∑ g, W s k g)] at hc
  simp only [avg_swap (fun s g => W s _ g), W, weight_mean] at hc
  exact hc

end Exchange.Counting.Upgrade
end
end

section
open MaxWidth Finset
namespace Exchange.Counting.Perm

def bad {n m : ℕ} {I : Type} [Fintype I] (x : Slots m I ↪ Fin n) (R : Finset (Fin n)) : Prop :=
  4 ≤ R.card ∧ (↑R : Set (Fin n)) ⊆ Set.range x ∧
  ∃ j : I, (∀ u, x (.inr (j,u)) ∈ R) ∧
    ((∃ k : I, k ≠ j ∧ ∀ u, x (.inr (k,u)) ∈ R) ∨
     (∃ i l : Fin m, i ≠ l ∧ x (.inl i) ∈ R ∧ x (.inl l) ∈ R))

end Exchange.Counting.Perm
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover
open BigOperators Finset
open scoped Classical
namespace Exchange.Counting.Perm
open Quant
variable {n a b m : ℕ} {J : Type} [Fintype J]
variable {T : Finset (Fin n)} {L : J → Bool → Fin n}

private def LocalSmall (T : Finset (Fin n)) (L : J → Bool → Fin n) (w : Point n) :=
  (∀ v, Block T L v → lin w v = 0) → ∀ j, w (L j false) ≠ 0 → Small T L w

private lemma localSmall_of_good {q : ℕ} (x : Slots m J ↪ Fin n)
    (e : Fin q ↪ Fin m) (h : Exchange.Slots (univ.image (x ∘ top m J ∘ e)) L)
    (hl : ∀ j u, L j u = x (.inr (j,u))) {w : Point n}
    (good : ¬ bad x (rowSupport w)) :
    LocalSmall (univ.image (x ∘ top m J ∘ e)) L w := by
  intro hg j hw hs
  have bal (k : J) : w (L k false) + w (L k true) = 0 := by
    have H := hg (unitVec (L k false) + unitVec (L k true)) (by
      constructor
      · intro i hi
        have ne (b : Bool) : i ≠ L k b := fun eq => h.out k b (eq ▸ hi)
        simp [unitVec,ne]
      · intro l
        by_cases eq : l = k
        · subst l; simp [unitVec,h.ne k,(h.ne k).symm]
        · have ne (b c : Bool) : L l b ≠ L k c := fun eq' => eq (h.inj _ _ _ _ eq').1
          simp [unitVec,ne])
    rwa [lin_add_right,lin_unitVec,lin_unitVec] at H
  have full (k : J) (u : Bool) (hu : L k u ∈ rowSupport w) :
      ∀ v, x (.inr (k,v)) ∈ rowSupport w := by
    intro v
    rw [← hl,mem_rowSupport]
    rw [mem_rowSupport] at hu
    have := bal k
    intro hz
    apply hu
    cases u <;> cases v <;> linarith
  by_contra! h4
  have sub : (↑(rowSupport w) : Set (Fin n)) ⊆ Set.range x := by
    intro i hi
    rcases mem_union.mp (hs hi) with ht|hb
    · obtain ⟨l,_,rfl⟩ := mem_image.mp ht
      exact ⟨.inl (e l),rfl⟩
    · obtain ⟨⟨k,u⟩,_,rfl⟩ := mem_image.mp hb
      exact ⟨.inr (k,u),(hl k u).symm⟩
  have no := fun alt => good ⟨h4,sub,j,full j false ((mem_rowSupport _ _).mpr hw),alt⟩
  let S := (rowSupport w \ {L j false,L j true})
  have isTop (i : Fin n) (hi : i ∈ S) : ∃ l : Fin m, x (.inl l) = i := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    obtain ⟨l,rfl⟩ := sub hm
    rcases l with l|⟨k,u⟩
    · exact ⟨l,rfl⟩
    by_cases eq : k = j
    · subst k
      exact False.elim (hn (by rw [← hl]; cases u <;> simp))
    exact False.elim (no (.inl ⟨k,eq,full k u (by rwa [hl])⟩))
  have small : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hli
    obtain ⟨p,rfl⟩ := isTop i hi
    obtain ⟨s,rfl⟩ := isTop l hli
    by_cases eq : p = s
    · rw [eq]
    exact False.elim (no (.inr ⟨p,s,eq,(mem_sdiff.mp hi).1,(mem_sdiff.mp hli).1⟩))
  have H : (rowSupport w).card ≤ S.card + ({L j false,L j true} : Finset (Fin n)).card :=
    card_le_card_sdiff_add_card
  rw [card_doubleton (h.ne j)] at H
  omega

private lemma localJump (h : Exchange.Slots T L) {w : Point n} (hc : LocalSmall T L w)
    (hz : ∑ i, w i = 0) {x y z : Point n}
    (hg : lin w x = 0 → ∀ v, Block T L v → lin w v = 0)
    (hy : (lin w x < 0 → lin w y < 0) ∧ (0 < lin w x → 0 < lin w y))
    (hz' : (lin w x < 0 → lin w z < 0) ∧ (0 < lin w x → 0 < lin w z))
    (j : J) (oy : y (L j true) < y (L j false)) (oz : z (L j false) < z (L j true))
    (c : ℝ) :
    (if 0 < lin w y then c * w (L j false) else 0) -
    (if 0 < lin w z then c * w (L j false) else 0) =
    2 * (c / 2 * Exchange.weight w (L j false) (L j true)) := by
  by_cases hw : w (L j false) = 0
  · simp [Exchange.weight,hw]
  by_cases hx : lin w x = 0
  · exact jump h (hc (hg hx) j hw) hz hg hy hz' j oy oz c
  by_cases hp : rowSupport w = {L j false,L j true}
  · apply jump h _ hz hg hy hz' j oy oz c
    intro _
    rw [hp,card_doubleton (h.ne j)]
    decide
  rcases lt_or_gt_of_ne hx with hn|hn
  · simp [Exchange.weight,hp,not_lt.mpr (hy.1 hn).le,not_lt.mpr (hz'.1 hn).le]
  · simp [Exchange.weight,hp,hy.2 hn,hz'.2 hn]

private lemma localIncompatible (N : Fan n a b) (h : Exchange.Slots T L)
    (hc : ∀ i, LocalSmall T L (N.A i)) (hz : ∀ i, ∑ l, N.A i l = 0)
    {x y z : Point n}
    (hg : ∀ i, lin (N.A i) x = 0 → ∀ v, Block T L v → lin (N.A i) v = 0)
    (hy : Same N.A x y) (hz' : Same N.A x z)
    (gy : GenericAt N T y) (gz : GenericAt N T z)
    (j : J) (oy : y (L j true) < y (L j false)) (oz : z (L j false) < z (L j true))
    (k : Fin b) (ky : N.inner k y = 0) (kz : N.inner k z = 0) :
    ¬ Edge N k (L j false) (L j true) := by
  have H (v : Point n) (gv : GenericAt N T v) (kv : N.inner k v = 0) :
      piece N k (mask N v) (L j false) = 0 := by
    rw [← pieceLin] at kv
    exact (rowSupport_subset_iff _ _).mp (gv (.inr (k,mask N v)) kv) _ (h.out j false)
  have he := H y gy ky
  have he' := H z gz kz
  rw [pieceAt] at he he'
  intro hn
  apply hn
  apply (mul_eq_zero.mp (show 2 * (∑ i, N.W k i / 2 *
      Exchange.weight (N.A i) (L j false) (L j true)) = 0 from ?_)).resolve_left (by norm_num)
  rw [Finset.mul_sum]
  simp_rw [← fun i => localJump h (hc i) (hz i) (hg i) (hy i) (hz' i) j oy oz (N.W k i)]
  rw [Finset.sum_sub_distrib]
  linarith

private lemma localEdges [NeZero n] [NeZero m] (N : Fan n a b)
    (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ l, N.A i l = 0)
    (e : Fin m ↪ Fin n) (L : J → Bool → Fin n)
    (h : Exchange.Slots (Finset.univ.image e) L)
    (hc : ∀ i, LocalSmall (Finset.univ.image e) L (N.A i))
    (ht : ∀ i, rowSupport (N.A i) ⊆ Finset.univ.image e → (rowSupport (N.A i)).card ≤ 2)
    (r : ℕ) (hr : 0 < r) (hm : 2*r+3 = m) :
    ∃ pred : Fin b → J → Bool, ∀ s : J → Bool, ∃ k,
      (∀ j, Edge N k (L j false) (L j true) → s j = pred k j) ∧
      ∃ g : Fin r × Bool ↪ Fin m, ∀ i, Edge N k (e (g (i,false))) (e (g (i,true))) := by
  classical
  obtain ⟨x,hx,hb,hg⟩ := blockBase N.A h
  let ok (k : Fin b) (j : J) := ∃ z, Same N.A x z ∧ GenericAt N (Finset.univ.image e) z ∧
    N.inner k z = 0 ∧ z (L j false) < z (L j true)
  refine ⟨fun k j => if ok k j then true else false,?_⟩
  intro s
  obtain ⟨y,hy,ho,hs,gy⟩ := genericSigns N.A (family N) h hx hb s
  obtain ⟨k,hk,hm⟩ := crossLive N he hz e y hy gy ht r hr hm
  refine ⟨k,?_,hm⟩
  intro j hj
  have H := ho j
  cases hsj : s j
  · rw [hsj] at H
    symm
    apply if_neg
    rintro ⟨z,hs',gz,hz',ho'⟩
    exact localIncompatible N h hc hz hg hs hs' gy gz j H ho' k hk hz' hj
  · rw [hsj] at H
    exact (if_pos (show ok k j from ⟨y,hs,gy,hk,H⟩)).symm

theorem net_cover {n a b m r : ℕ} [NeZero n] {I : Type} [Fintype I]
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    {h : ℕ} (R : Fin h → Finset (Fin n)) (hR : Lists net R) (hr : 0 < r) :
    ∃ E : Fin b → Fin n → Fin n → Prop, ∀ x : Slots m I ↪ Fin n,
      (∀ i, ¬ bad x (R i)) →
      2*r+3 + (univ.filter fun i => caught (x ∘ top m I) (R i)).card ≤ m →
      Covers r E x := by
  obtain ⟨N,hN,hz,rows⟩ := diagonal net he
  refine ⟨Edge N,?_⟩
  intro x good hc
  let q := 2*r+3
  letI : NeZero q := ⟨by dsimp [q]; omega⟩
  obtain ⟨e,ht⟩ := thin (x ∘ top m I) (x.injective.comp (top m I).injective) R
    (q := q) hc
  let t := (e.trans (top m I)).trans x
  let lower := fun j u => x (.inr (j,u))
  have hs : Exchange.Slots (univ.image t) lower := by
    constructor
    · intro j u hu
      obtain ⟨i,_,hi⟩ := mem_image.mp hu
      have eq : Sum.inl (e i) = Sum.inr (j,u) := x.injective hi
      cases eq
    · intro j u k v eq
      exact Prod.mk.inj (Sum.inr.inj (x.injective eq))
  have hc' : ∀ i, LocalSmall (univ.image t) lower (N.A i) := by
    intro i
    apply localSmall_of_good x e hs (fun _ _ => rfl)
    rcases hR.fan hz rows i with hi|⟨j,e⟩
    · exact fun hb => by have := hb.1; omega
    · rw [e]; exact good j
  apply liftCover e x
  exact localEdges N hN hz t lower hs hc'
    (hR.small hz rows _ ht) r hr rfl

end Exchange.Counting.Perm
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Perm
open Quant

variable {n : ℕ} {S A W : Type} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype W]

private lemma relabel (v y : A ↪ Fin n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, e (v i) = y i := by
  let e := (Equiv.ofInjective v v.injective).symm.trans (Equiv.ofInjective y y.injective)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ (show v i ∈ Set.range v from ⟨i,rfl⟩)]
  simp [e, Equiv.ofInjective_symm_apply]

private lemma sum_ind_row {X : Type} [Fintype X] (P : X → Prop) :
    (∑ x, ind (P x)) = ((univ.filter P).card : ℝ) := by
  simp only [ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma placements [NeZero n] (v : A ↪ Fin n) (p : W → A → S)
    (hs : 6 * Fintype.card S ≤ n) (P : (S ↪ Fin n) → Prop)
    (hp : ∀ x, P x → ∃ w, ∀ i, x (p w i) = v i) :
    avg (fun x => ind (P x)) ≤ Fintype.card W * (6/(5*(n:ℝ)))^Fintype.card A := by
  by_cases ex : ∃ x, P x
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨w,hw⟩ := hp x hx
    have hsize := Fintype.card_le_of_injective (p w) (by
      intro i j hij
      apply v.injective
      rw [← hw, ← hw, hij])
    let f := fun (y : A ↪ Fin n) (z : S ↪ Fin n) =>
      ind (∃ u, ∀ i, z (p u i) = y i)
    have same (y : A ↪ Fin n) : avg (f y) = avg (f v) := by
      obtain ⟨e,he⟩ := relabel v y
      rw [← avg_equiv (Equiv.embeddingCongr (Equiv.refl S) e) (f y)]
      congr 1
      funext z
      change ind (∃ u, ∀ i, e (z (p u i)) = y i) = _
      simp only [f, ← he, EmbeddingLike.apply_eq_iff_eq]
    have count (z : S ↪ Fin n) :
        (∑ y, f y z) ≤ (Fintype.card W : ℝ) := by
      let Q := fun y : A ↪ Fin n => ∃ u, ∀ i, z (p u i) = y i
      letI : DecidablePred Q := fun _ => Classical.propDecidable _
      let B := univ.filter Q
      have hc : B.card ≤ Fintype.card W := by
        have h : B.image (fun y : A ↪ Fin n => ⇑y) ⊆ univ.image (fun u => z ∘ p u) := by
          intro g hg
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
          obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
          exact mem_image.mpr ⟨u,mem_univ _,funext hu⟩
        have hh := (card_le_of_subset h).trans card_image_le
        rwa [card_image_of_injective _ (show Function.Injective (fun y : A ↪ Fin n => ⇑y) from fun _ _ h => FunLike.ext _ _ (congrFun h)), card_univ] at hh
      change (∑ y, ind (Q y)) ≤ _
      rw [sum_ind_row Q]
      exact_mod_cast hc
    letI : Nonempty (A ↪ Fin n) := ⟨v⟩
    letI : Nonempty (S ↪ Fin n) := ⟨x⟩
    calc
      _ ≤ avg (f v) := avg_mono fun z => by
        by_cases hz : P z
        · simp [f, ind, hz, hp z hz]
        · simpa [ind, hz] using (show 0 ≤ f v z from ind_pos _)
      _ = avg (fun y => avg (f y)) := by simp only [same, avg_const]
      _ = avg (fun z => avg (fun y => f y z)) := by
        simp only [avg, ← sum_div, div_div]
        rw [sum_comm, mul_comm]
      _ ≤ avg (fun _ : S ↪ Fin n => (Fintype.card W : ℝ) / Fintype.card (A ↪ Fin n)) :=
        avg_mono fun z => div_le_div_of_le_of_nonneg (count z) (by positivity)
      _ ≤ _ := by
        have hn := NeZero.pos n
        have hd : 0 < n.descFactorial (Fintype.card A) := by
          simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using (Fintype.card_pos (α := A ↪ Fin n))
        rw [avg_const, Fintype.card_embedding_eq, Fintype.card_fin, div_pow,
          ← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h : 5*n ≤ 6 * (n + 1 - Fintype.card A) := by omega
        exact_mod_cast (show (5*n) ^ Fintype.card A ≤ 6 ^ Fintype.card A * n.descFactorial (Fintype.card A) by
          calc
            _ ≤ (6 * (n + 1 - Fintype.card A)) ^ Fintype.card A := Nat.pow_le_pow_of_le_left h _
            _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))
  · push_neg at ex
    simp [avg, ind, ex]
    positivity

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

private lemma slots_card : Fintype.card (Slots m I) = m + 2 * Fintype.card I := by
  simp [Slots, mul_comm]

theorem mean_top_six {n m : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (hs : 6 * (m + 2 * Fintype.card I) ≤ n) (R : Finset (Fin n)) :
    avg (fun x : Slots m I ↪ Fin n => ind (caught (x ∘ top m I) R)) ≤
      (2*(m:ℝ)/n)^3 := by
  by_cases hr : 3 ≤ R.card
  · obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card ↥R by simpa using hr)
    let v := u.trans (Function.Embedding.subtype (· ∈ R))
    refine (placements v (fun p : Fin 3 → Fin m => top m I ∘ p)
      (by rw [slots_card]; omega) _ ?_).trans ?_
    · intro x hx
      exact Classical.axiomOfChoice (show ∀ i, ∃ t, x (top m I t) = v i from
        fun i => hx.2 (u i).property)
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [← mul_pow]
      apply pow_le_pow_left (by positivity)
      rw [show (m:ℝ)*(6/(5*n)) = (6/5)*m/n by ring]
      gcongr; norm_num
  · simp [avg, ind, caught, hr]
    positivity

private abbrev Four := Bool ⊕ Bool
private abbrev Pattern (m : ℕ) (I : Type) := I × ((Fin m × Fin m) ⊕ I)

private def positions (p : Pattern m I) : Four → Slots m I :=
  Sum.elim (fun b => .inr (p.1,b)) (fun b =>
    Sum.elim (fun q : Fin m × Fin m => .inl (if b then q.2 else q.1))
      (fun k => .inr (k,b)) p.2)

private lemma pattern_exists (x : Slots m I ↪ Fin n) (R : Finset (Fin n)) (h : bad x R) :
    ∃ p : Pattern m I, Function.Injective (positions p) ∧ ∀ i, x (positions p i) ∈ R := by
  obtain ⟨_,_,j,hj,hk|ht⟩ := h
  · obtain ⟨k,hne,hk⟩ := hk
    refine ⟨(j,.inr k), ?_, ?_⟩
    · rintro (a|a) (b|b) <;> simp [positions, hne, Ne.symm hne]
    · rintro (a|a)
      · exact hj a
      · exact hk a
  · obtain ⟨i,l,hne,hi,hl⟩ := ht
    refine ⟨(j,.inl (i,l)), ?_, ?_⟩
    · rintro (a|a) (b|b) <;> cases a <;> cases b <;> simp [positions, hne, Ne.symm hne]
    · rintro (a|a)
      · exact hj a
      · cases a
        · exact hi
        · exact hl

private def splitFour (u : Four ↪ A) : Four ⊕ Fin (Fintype.card A - 4) ≃ A :=
  let c : Fintype.card {a // a ∉ Set.range u} = Fintype.card A - 4 := by
    rw [Fintype.card_subtype_compl]
    have h : Fintype.card (Set.range u) = 4 := by
      rw [Fintype.card_range]
      simp [Four]
    rw [h]
  (Equiv.sumCongr (Equiv.ofInjective u u.injective)
    (Fintype.equivFinOfCardEq c).symm).trans (Equiv.sumCompl (· ∈ Set.range u))

private abbrev Code (m : ℕ) (I A : Type) [Fintype A] :=
  Pattern m I × (Four ↪ A) × (Fin (Fintype.card A - 4) → Slots m I)

private def decode (w : Code m I A) : A → Slots m I :=
  Sum.elim (positions w.1) w.2.2 ∘ (splitFour w.2.1).symm

private lemma encode (x : Slots m I ↪ Fin n) (R : Finset (Fin n)) (h : bad x R) :
    ∃ w : Code m I ↥R, ∀ i, x (decode w i) = i.val := by
  obtain ⟨p,hp,hm⟩ := pattern_exists x R h
  let u : Four ↪ ↥R := ⟨fun i => ⟨x (positions p i),hm i⟩, fun _ _ he =>
    hp (x.injective (congrArg Subtype.val he))⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice
    (show ∀ i : ↥R, ∃ t, x t = i.val from fun i => h.2.1 i.property)
  refine ⟨(p,u,fun i => g (splitFour u (.inr i))), ?_⟩
  intro i
  obtain ⟨j,rfl⟩ := (splitFour u).surjective i
  simp only [decode, Function.comp_apply, Equiv.symm_apply_apply]
  cases j with
  | inl a => rfl
  | inr b => exact hg _

private lemma growth (h : ℕ) (hh : 4 ≤ h) :
    h.descFactorial 4 ≤ 24 * 5^(h-4) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [show h+1-4 = h-4+1 by omega, pow_succ, mul_left_comm 24]
    refine le_trans ?_ (Nat.mul_le_mul_left 5 ih)
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ h 3]
    rw [← mul_assoc 5]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma cost [NeZero n] (h s : ℕ) (hh : 4 ≤ h) (hs : 6*s ≤ n) (d : ℝ)
    (hd : 0 ≤ d) :
    d * (h.descFactorial 4:ℝ) * (s:ℝ)^(h-4) * (6/(5*(n:ℝ)))^h ≤ 50 * d / (n:ℝ)^4 := by
  have hn := NeZero.pos n
  have hs' : (6:ℝ)*s ≤ n := by exact_mod_cast hs
  have hc : (6*(s:ℝ)/n)^(h-4) ≤ 1 :=
    pow_le_one _ (by positivity) ((div_le_one (by positivity)).2 hs')
  calc
    _ ≤ d * (24 * 5^(h-4)) * (s:ℝ)^(h-4) * (6/(5*(n:ℝ)))^h := by
      gcongr
      exact_mod_cast growth h hh
    _ = (31104/625) * d / (n:ℝ)^4 * (6*(s:ℝ)/n)^(h-4) := by
      rw [show (6/(5*(n:ℝ)))^h = (6/(5*(n:ℝ)))^4 * (6/(5*(n:ℝ)))^(h-4) by
        rw [← pow_add, Nat.add_sub_of_le hh]]
      rw [show 6*(s:ℝ)/n = 5 * s * (6/(5*(n:ℝ))) by ring, mul_pow, mul_pow]
      ring
    _ ≤ _ := (mul_le_of_le_one_right (by positivity) hc).trans (by gcongr; norm_num)

theorem mean_bad {n m : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (hs : 6 * (m + 2 * Fintype.card I) ≤ n) (R : Finset (Fin n)) :
    avg (fun x : Slots m I ↪ Fin n => ind (bad x R)) ≤
      50 * ((Fintype.card I : ℝ)*m^2 + (Fintype.card I : ℝ)^2) / (n:ℝ)^4 := by
  by_cases hr : 4 ≤ R.card
  · refine (placements (Function.Embedding.subtype (· ∈ R))
      (decode (m := m) (I := I)) (by rw [slots_card]; omega) _ (fun x => encode x R)).trans ?_
    have hf : Fintype.card Four = 4 := by simp [Four]
    have hp : (Fintype.card (Pattern m I) : ℝ) =
        (Fintype.card I : ℝ)*m^2 + (Fintype.card I : ℝ)^2 := by
      simp only [Pattern, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_add]
      ring
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_embedding_eq, hf, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, slots_card]
    rw [← hp]
    rw [← mul_assoc ((Fintype.card I : ℝ) * _)]
    simp only [Pattern, Fintype.card_prod, Nat.cast_mul]
    apply cost R.card _ hr hs; positivity
  · simp [avg, ind, bad, hr]
    positivity

theorem mean_top {n m : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (hs : 32 * (m + 2 * Fintype.card I) ≤ n) (R : Finset (Fin n)) :
    avg (fun x : Slots m I ↪ Fin n => ind (caught (x ∘ top m I) R)) ≤
      (2*(m:ℝ)/n)^3 :=
  mean_top_six (by omega) R

end Exchange.Counting.Perm
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Perm
namespace Column
variable {n m r L : ℕ}

-- Track both the total score and whether the first hit has occurred.
private lemma budget {J : Type} (h : J → ℝ) (hb : ∀ j, h j = 0 ∨ h j = 1)
    (s : Finset J) :
    let P := ∏ j in s, (1 - h j / 2)
    let u := ∑ j in s, h j
    2 * P * u ≤ 1 ∧ ((P = 1 ∧ u = 0) ∨ P ≤ 1/2) := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert a s ha ih =>
    simp only [prod_insert ha, sum_insert ha]
    rcases hb a with e | e
    · simpa [e] using ih
    · rw [e]
      rcases ih with ⟨hl, ⟨hp,hu⟩ | hp⟩
      · norm_num [hp,hu]
      · exact ⟨by linarith, Or.inr (by linarith)⟩

abbrev Row (L : ℕ) := Option (Fin L)
abbrev S (m L r : ℕ) := Slots m (Fin L × Fin r)
abbrev G (m r : ℕ) := Fin r × Bool ↪ Fin m

def entry (g : G m r) : Fin r × Row L × Bool → S m L r
  | (i, none, u) => .inl (g (i,u))
  | (i, some j, u) => .inr ((j,i),u)

lemma inj (g : G m r) : Function.Injective (entry (L := L) g) := by
  rintro ⟨i,_|j,u⟩ ⟨k,_|l,v⟩ <;> simp [entry,g.injective.eq_iff]; tauto

def flipRows (d : Fin r → Row L) : Equiv.Perm (Fin r × Row L × Bool) :=
  let f := fun p : Fin r × Row L × Bool => (p.1, Equiv.swap none (d p.1) p.2.1, p.2.2)
  have hf : Function.Involutive f := by
    rintro ⟨i,j,u⟩
    simp [f]
  ⟨f, f, hf, hf⟩

def shuffle (g : G m r) (d : Fin r → Row L) : Equiv.Perm (S m L r) :=
  (flipRows d).extendDomain (Equiv.ofInjective (entry g) (inj g))

lemma shuffle_entry (g : G m r) (d : Fin r → Row L) (i : Fin r) (j : Row L) (u : Bool) :
    shuffle g d (entry g (i,j,u)) = entry g (i,Equiv.swap none (d i) j,u) :=
  (flipRows d).extendDomain_apply_image (Equiv.ofInjective (entry g) (inj g)) (i,j,u)

def value (E : Fin n → Fin n → Prop) (y : Row L → Bool → Fin n) (a : Row L) :=
  hit E (y a) * ∏ j : Fin L, miss E (y (Equiv.swap none a (some j)))

lemma mean_value (E : Fin n → Fin n → Prop) (y : Row L → Bool → Fin n) :
    avg (value E y) ≤ 1 / ((L:ℝ)+1) := by
  have eq : ∀ a, value E y a = 2 * (∏ j, miss E (y j)) * hit E (y a) := by
    intro a
    rw [← Equiv.prod_comp (Equiv.swap none a) (fun j => miss E (y j)), Fintype.prod_option,
      Equiv.swap_apply_left]
    unfold value miss hit
    split <;> ring
  unfold avg
  simp only [eq, ← mul_sum, Row, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_le (by positivity)
  exact (budget (fun j => hit E (y j)) (fun j => by simp only [hit]; split <;> simp) univ).1

lemma fixed (E : Fin n → Fin n → Prop) (g : G m r) (x : S m L r ↪ Fin n) :
    avg (fun d : Fin r → Row L => score E g (x ∘ shuffle g d)) ≤ (1 / ((L:ℝ)+1))^r := by
  let y := fun (i : Fin r) (j : Row L) (u : Bool) => x (entry g (i,j,u))
  have eq : ∀ d : Fin r → Row L, score E g (x ∘ shuffle g d) =
      ∏ i, value E (y i) (d i) := by
    intro d
    unfold score value
    rw [Fintype.prod_prod_type_right, prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply prod_congr rfl
      intro i _
      have ht := fun u => shuffle_entry g d i none u
      simp only [Equiv.swap_apply_left, show ∀ u, entry g (i,(none : Row L),u) =
        Sum.inl (g (i,u)) from fun _ => rfl] at ht
      simp only [Function.comp_apply, ht, y]
    · apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      exact congrArg (miss E) (funext fun u => congrArg x (shuffle_entry g d i (some j) u))
  simp only [eq]
  rw [avg_iid (fun i => value E (y i))]
  have hc : (1 / ((L:ℝ)+1))^r = ∏ _i : Fin r, 1 / ((L:ℝ)+1) := by simp
  rw [hc]
  apply prod_le_prod _ (fun i _ => mean_value E (y i))
  intro i _
  unfold avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro a _
  unfold value
  apply mul_nonneg
  · unfold hit; split <;> norm_num
  · apply prod_nonneg
    intro j _
    unfold miss hit
    split <;> norm_num

lemma average (E : Fin n → Fin n → Prop) (g : G m r) :
    avg (fun x : S m L r ↪ Fin n => score E g x) ≤ (1 / ((L:ℝ)+1))^r := by
  let X := S m L r ↪ Fin n
  let D := Fin r → Row L
  let F := fun (d : D) (x : X) => score E g (x ∘ shuffle g d)
  have he : ∀ d, avg (F d) = avg (fun x : X => score E g x) := fun d =>
    avg_equiv (Equiv.embeddingCongr (shuffle g d).symm (Equiv.refl (Fin n)))
      (fun x : X => score E g x)
  cases isEmpty_or_nonempty X with
  | inl h =>
    change avg (fun x : X => score E g x) ≤ _
    simp [avg]
    positivity
  | inr h =>
    calc
      _ = avg (fun d => avg (F d)) := by simp only [he, avg_const]
      _ = avg (fun x => avg (fun d => F d x)) := by
        simp only [avg, ← sum_div, div_div]
        rw [sum_comm, mul_comm]
      _ ≤ avg (fun _ : X => (1 / ((L:ℝ)+1))^r) := avg_mono (fixed E g)
      _ = _ := avg_const _

end Column

theorem mean_mass_succ {n m r b L : ℕ} (E : Fin b → Fin n → Fin n → Prop) :
    avg (fun x : Slots m (Fin L × Fin r) ↪ Fin n => mass r E x) ≤
      b*(m:ℝ)^(2*r)*(1/((L:ℝ)+1))^r := by
  let X := Slots m (Fin L × Fin r) ↪ Fin n
  let G := Fin r × Bool ↪ Fin m
  have hc : Fintype.card G ≤ m^(2*r) := by
    have H := Fintype.card_le_of_injective (fun f : G => (f : Fin r × Bool → Fin m))
      Function.Embedding.coe_injective
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_prod, Nat.mul_comm r 2] using H
  calc
    _ = ∑ k, ∑ g : G, avg (fun x : X => score (E k) g x) := by
      unfold mass
      rw [avg_swap (fun (x : X) k => ∑ g : G, score (E k) g x)]
      exact Finset.sum_congr rfl fun k _ => avg_swap (fun (x : X) (g : G) => score (E k) g x)
    _ ≤ ∑ _k : Fin b, ∑ _g : G, (1/((L:ℝ)+1))^r :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun g _ => Column.average (L := L) (E k) g
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)) (by positivity)

theorem mean_mass {n m r b L : ℕ} [NeZero n] (hL : 0 < L)
    (E : Fin b → Fin n → Fin n → Prop) :
    avg (fun x : Slots m (Fin L × Fin r) ↪ Fin n => mass r E x) ≤
      b*(m:ℝ)^(2*r)*(1/(L:ℝ))^r := by
  refine (mean_mass_succ (m := m) (r := r) (L := L) E).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by linarith)) _

end Exchange.Counting.Perm
end
end
