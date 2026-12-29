import Proof.MaxWidth.Injections

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Perm.Strong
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

private lemma raw [NeZero n] (v : A ↪ Fin n) (p : W → A → S)
    (_hs : 2 * Fintype.card S ≤ n) (P : (S ↪ Fin n) → Prop)
    (hp : ∀ x, P x → ∃ w, ∀ i, x (p w i) = v i) :
    avg (fun x => ind (P x)) ≤ (Fintype.card W : ℝ) / n.descFactorial (Fintype.card A) := by
  by_cases ex : ∃ x, P x
  · obtain ⟨x,_hx⟩ := ex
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
      _ = _ := by rw [avg_const,Fintype.card_embedding_eq,Fintype.card_fin]
  · push_neg at ex
    simp [avg, ind, ex]
    positivity

private lemma placements [NeZero n] (v : A ↪ Fin n) (p : W → A → S)
    (hs : 2 * Fintype.card S ≤ n) (P : (S ↪ Fin n) → Prop)
    (hp : ∀ x, P x → ∃ w, ∀ i, x (p w i) = v i) :
    avg (fun x => ind (P x)) ≤ Fintype.card W * (2/(n:ℝ))^Fintype.card A := by
  by_cases ex : ∃ x, P x
  case neg =>
    push_neg at ex
    simp [avg, ind, ex]
    positivity
  refine (raw v p hs P hp).trans ?_
  have hn := NeZero.pos n
  letI : Nonempty (A ↪ Fin n) := ⟨v⟩
  have hd : 0 < n.descFactorial (Fintype.card A) := by
    simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using (Fintype.card_pos (α := A ↪ Fin n))
  rw [div_pow, ← mul_div_assoc, div_le_div_iff (by positivity) (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨w,hw⟩ := hp x hx
    have hsize := Fintype.card_le_of_injective (p w) (by
      intro i j hij
      apply v.injective
      rw [← hw, ← hw, hij])
    have h : n ≤ 2 * (n + 1 - Fintype.card A) := by omega
    exact_mod_cast (show n ^ Fintype.card A ≤ 2 ^ Fintype.card A * n.descFactorial (Fintype.card A) by
      calc
        _ ≤ (2 * (n + 1 - Fintype.card A)) ^ Fintype.card A := Nat.pow_le_pow_of_le_left h _
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

private lemma slots_card : Fintype.card (Slots m I) = m + 2 * Fintype.card I := by
  simp [Slots, mul_comm]

theorem mean_top {n m : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (hs : 32 * (m + 2 * Fintype.card I) ≤ n) (R : Finset (Fin n)) :
    avg (fun x : Slots m I ↪ Fin n => ind (caught (x ∘ top m I) R)) ≤
      (m.descFactorial 3:ℝ) / n.descFactorial 3 := by
  by_cases hr : 3 ≤ R.card
  · obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card ↥R by simpa using hr)
    let v := u.trans (Function.Embedding.subtype (· ∈ R))
    refine (raw v (fun p : Fin 3 ↪ Fin m => top m I ∘ p)
      (by rw [slots_card]; omega) _ ?_).trans ?_
    · intro x hx
      obtain ⟨p,hp⟩ := Classical.axiomOfChoice (show ∀ i, ∃ t, x (top m I t) = v i from
        fun i => hx.2 (u i).property)
      have inj : Function.Injective p := by
        intro i j eq
        apply v.injective
        rw [← hp, ← hp, eq]
      exact ⟨⟨p,inj⟩,hp⟩
    · simp only [Fintype.card_embedding_eq, Fintype.card_fin, le_refl]
  · simp [avg, ind, caught, hr]
    positivity

abbrev Four := Bool ⊕ Bool
abbrev Pattern (m : ℕ) (I : Type) := (Fin m × Fin m) × ((Fin m × Fin m) ⊕ I)

def positions (p : Pattern m I) : Four → Slots m I :=
  Sum.elim (fun b => .inl (if b then p.1.2 else p.1.1)) (fun b =>
    Sum.elim (fun q : Fin m × Fin m => .inl (if b then q.2 else q.1))
      (fun k => .inr (k,b)) p.2)

def reject (x : Slots m I ↪ Fin n) (R : Finset (Fin n)) :=
  4 ≤ R.card ∧ (↑R : Set (Fin n)) ⊆ Set.range x ∧
  ∃ p : Pattern m I, Function.Injective (positions p) ∧ ∀ i, x (positions p i) ∈ R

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

private lemma encode (x : Slots m I ↪ Fin n) (R : Finset (Fin n)) (h : reject x R) :
    ∃ w : Code m I ↥R, ∀ i, x (decode w i) = i.val := by
  obtain ⟨p,hp,hm⟩ := h.2.2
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
    (h:ℝ)^4 ≤ 256 * 16^(h-4) := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hh' : (4:ℝ) ≤ h := by exact_mod_cast hh
    rw [Nat.cast_succ, show h+1-4 = h-4+1 by omega, pow_succ (16:ℝ) (h-4)]
    calc
      _ ≤ (2*(h:ℝ))^4 := by gcongr; linarith
      _ = 16 * (h:ℝ)^4 := by ring
      _ ≤ _ := by linarith

private lemma cost [NeZero n] (h s : ℕ) (hh : 4 ≤ h) (hs : 32*s ≤ n) (d : ℝ)
    (hd : 0 ≤ d) :
    d * (h:ℝ)^4 * (s:ℝ)^(h-4) * (2/(n:ℝ))^h ≤ 4096 * d / (n:ℝ)^4 := by
  have hn := NeZero.pos n
  have hs' : (32:ℝ)*s ≤ n := by exact_mod_cast hs
  have hc : (32*(s:ℝ)/n)^(h-4) ≤ 1 :=
    pow_le_one _ (by positivity) ((div_le_one (by positivity)).2 hs')
  calc
    _ ≤ d * (256 * 16^(h-4)) * (s:ℝ)^(h-4) * (2/(n:ℝ))^h := by
      gcongr
      exact growth h hh
    _ = 4096 * d / (n:ℝ)^4 * (32*(s:ℝ)/n)^(h-4) := by
      rw [show (2/(n:ℝ))^h = (2/(n:ℝ))^4 * (2/(n:ℝ))^(h-4) by
        rw [← pow_add, Nat.add_sub_of_le hh]]
      rw [show 32*(s:ℝ)/n = 16 * s * (2/(n:ℝ)) by ring, mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hc

theorem mean_bad {n m : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    (hs : 32 * (m + 2 * Fintype.card I) ≤ n) (R : Finset (Fin n)) :
    avg (fun x : Slots m I ↪ Fin n => ind (reject x R)) ≤
      4096 * ((Fintype.card I : ℝ)*m^2 + (m:ℝ)^4) / (n:ℝ)^4 := by
  by_cases hr : 4 ≤ R.card
  · refine (placements (Function.Embedding.subtype (· ∈ R))
      (decode (m := m) (I := I)) (by rw [slots_card]; omega) _ (fun x => encode x R)).trans ?_
    have hf : Fintype.card Four = 4 := by simp [Four]
    have hp : (Fintype.card (Pattern m I) : ℝ) =
        (Fintype.card I : ℝ)*m^2 + (m:ℝ)^4 := by
      simp only [Pattern, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_add]
      ring
    simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_embedding_eq, hf, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow, slots_card]
    rw [← hp]
    refine le_trans ?_ (cost R.card _ hr hs _ (by positivity))
    rw [← mul_assoc (((m:ℝ)*m) * _)]
    simp only [Pattern, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    gcongr
    exact_mod_cast Nat.descFactorial_le_pow R.card 4
  · simp [avg, ind, reject, hr]
    positivity

end Exchange.Counting.Perm.Strong
end
end

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Perm.Strong
open Column
variable {n a b m r L : ℕ} {I : Type} [Fintype I]

def clear (R : Fin a → Finset (Fin n)) (U : Set (Fin n))
    (P : Set (Bool → Fin n)) (u v : Fin n) :=
  ∀ i, 4 ≤ (R i).card → (↑(R i) : Set (Fin n)) ⊆ U →
    u ∈ R i → v ∈ R i → ∀ y ∈ P, y false ≠ u → (∀ c, y c ∈ R i) → False

def lowerPairs (x : Slots m I → Fin n) :=
  Set.range (fun j : I => fun c : Bool => x (.inr (j,c)))

def clean (R : Fin a → Finset (Fin n)) (x : Slots m I → Fin n) :=
  clear R (Set.range x) (lowerPairs x)

lemma mixed (x : Slots m I ↪ Fin n) (R : Finset (Fin n)) (good : ¬ reject x R)
    (h4 : 4 ≤ R.card) (sub : (↑R : Set (Fin n)) ⊆ Set.range x)
    {p q : Fin m} (ne : p ≠ q) (hp : x (.inl p) ∈ R) (hq : x (.inl q) ∈ R)
    (j : I) (hj : ∀ c, x (.inr (j,c)) ∈ R) : False := by
  refine good ⟨h4,sub,((p,q),.inr j),?_,?_⟩
  · rintro (u|u) (v|v) <;> cases u <;> cases v <;> simp [positions,ne,Ne.symm ne]
  · rintro (u|u)
    · cases u
      · exact hp
      · exact hq
    · exact hj u

lemma clean_top (R : Fin a → Finset (Fin n)) (x : Slots m I ↪ Fin n)
    (good : ∀ i, ¬ reject x (R i)) {p q : Fin m} (ne : p ≠ q) :
    clean R x (x (.inl p)) (x (.inl q)) := by
  rintro i h4 sub hp hq _ ⟨j,rfl⟩ _ hj
  exact mixed x _ (good i) h4 sub ne hp hq j hj

def augmented (g : G m r) (x : S m L r → Fin n) :=
  Set.range (fun p : Fin r × Row L => fun c => x (entry g (p.1,p.2,c)))

def allowed (R : Fin a → Finset (Fin n)) (g : G m r) (x : S m L r → Fin n) :=
  clear R (Set.range x) (augmented g x)

lemma invariant (R : Fin a → Finset (Fin n)) (g : G m r)
    (x : S m L r → Fin n) (d : Fin r → Row L) :
    allowed R g (x ∘ shuffle g d) = allowed R g x := by
  unfold allowed
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  apply congrArg (clear R (Set.range x))
  apply Set.ext; intro y
  constructor <;> rintro ⟨⟨i,j⟩,rfl⟩ <;> refine ⟨(i,Equiv.swap none (d i) j),?_⟩ <;>
    funext c <;> simp [shuffle_entry]

lemma lower_eq (R : Fin a → Finset (Fin n)) (g : G m r) (x : S m L r ↪ Fin n)
    (good : ∀ i, ¬ reject x (R i)) (j : Fin L × Fin r) :
    allowed R g x (x (.inr (j,false))) (x (.inr (j,true))) ↔
    clean R x (x (.inr (j,false))) (x (.inr (j,true))) := by
  constructor
  · rintro h i h4 sub hu hv _ ⟨k,rfl⟩
    exact h i h4 sub hu hv _ ⟨(k.2,some k.1),rfl⟩
  rintro h i h4 sub hu hv _ ⟨⟨k,_|l⟩,rfl⟩ ne hy
  · exact mixed x _ (good i) h4 sub (g.injective.ne (by simp : (k,false) ≠ (k,true)))
      (hy false) (hy true) j (by rintro (_|_) <;> assumption)
  · exact h i h4 sub hu hv _ ⟨(l,k),rfl⟩ ne hy

lemma top_ok (R : Fin a → Finset (Fin n)) (g : G m r) (x : S m L r ↪ Fin n)
    (good : ∀ i, ¬ reject x (R i)) (j : Fin r) :
    allowed R g x (x (.inl (g (j,false)))) (x (.inl (g (j,true)))) := by
  rintro i h4 sub hu hv _ ⟨⟨k,_|l⟩,rfl⟩ ne hy
  · have nk : k ≠ j := by rintro rfl; exact ne rfl
    refine good i ⟨h4,sub,((g (j,false),g (j,true)),.inl (g (k,false),g (k,true))),?_,?_⟩
    · rintro (u|u) (v|v) <;> cases u <;> cases v <;>
        simp [positions,g.injective.eq_iff,nk,Ne.symm nk]
    · rintro (u|u)
      · cases u <;> assumption
      · cases u
        · exact hy false
        · exact hy true
  · exact mixed x _ (good i) h4 sub (g.injective.ne (by simp : (j,false) ≠ (j,true)))
      hu hv (l,k) hy

end Exchange.Counting.Perm.Strong
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover
open BigOperators Finset
open scoped Classical
namespace Exchange.Counting.Perm.Strong
open Quant
variable {n a b m : ℕ} {J : Type} [Fintype J]
variable {T : Finset (Fin n)} {L : J → Bool → Fin n}

private def LocalSmall (T : Finset (Fin n)) (L : J → Bool → Fin n) (w : Point n) (j : J) :=
  (∀ v, Block T L v → lin w v = 0) → w (L j false) ≠ 0 → Small T L w

private lemma localSmall_of_good {q : ℕ} (x : Slots m J ↪ Fin n)
    (e : Fin q ↪ Fin m) (h : Exchange.Slots (univ.image (x ∘ top m J ∘ e)) L)
    (hl : ∀ j u, L j u = x (.inr (j,u))) {w : Point n}
    (R : Fin a → Finset (Fin n)) (i : Fin a) (eq : rowSupport w = R i)
    (good : ¬ reject x (R i)) (j : J) (ok : clean R x (L j false) (L j true)) :
    LocalSmall (univ.image (x ∘ top m J ∘ e)) L w j := by
  intro hg hw hs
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
  have hj := full j false ((mem_rowSupport _ _).mpr hw)
  have no (k : J) (ne : k ≠ j) (hk : ∀ u, x (.inr (k,u)) ∈ rowSupport w) : False := by
    rw [hl,hl] at ok
    specialize ok i
    rw [← eq] at ok
    exact ok h4 sub (hj false) (hj true) _ ⟨k,rfl⟩
      (fun he => ne (Prod.mk.inj (Sum.inr.inj (x.injective he))).1) hk
  let S := (rowSupport w \ {L j false,L j true})
  have isTop (i : Fin n) (hi : i ∈ S) : ∃ l : Fin m, x (.inl l) = i := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    obtain ⟨l,rfl⟩ := sub hm
    rcases l with l|⟨k,u⟩
    · exact ⟨l,rfl⟩
    by_cases eq : k = j
    · subst k
      exact False.elim (hn (by rw [← hl]; cases u <;> simp))
    exact False.elim (no k eq (full k u (by rwa [hl])))
  have small : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hli
    obtain ⟨p,rfl⟩ := isTop i hi
    obtain ⟨s,rfl⟩ := isTop l hli
    by_cases eq : p = s
    · rw [eq]
    exact False.elim (mixed x _ (by rwa [‹rowSupport w = R _›]) h4 sub eq
      (mem_sdiff.mp hi).1 (mem_sdiff.mp hli).1 j hj)
  have H : (rowSupport w).card ≤ S.card + ({L j false,L j true} : Finset (Fin n)).card :=
    card_le_card_sdiff_add_card
  rw [card_doubleton (h.ne j)] at H
  omega

private lemma localJump (h : Exchange.Slots T L) {w : Point n} {j : J} (hc : LocalSmall T L w j)
    (hz : ∑ i, w i = 0) {x y z : Point n}
    (hg : lin w x = 0 → ∀ v, Block T L v → lin w v = 0)
    (hy : (lin w x < 0 → lin w y < 0) ∧ (0 < lin w x → 0 < lin w y))
    (hz' : (lin w x < 0 → lin w z < 0) ∧ (0 < lin w x → 0 < lin w z))
    (oy : y (L j true) < y (L j false)) (oz : z (L j false) < z (L j true))
    (c : ℝ) :
    (if 0 < lin w y then c * w (L j false) else 0) -
    (if 0 < lin w z then c * w (L j false) else 0) =
    2 * (c / 2 * Exchange.weight w (L j false) (L j true)) := by
  by_cases hw : w (L j false) = 0
  · simp [Exchange.weight,hw]
  by_cases hx : lin w x = 0
  · exact jump h (hc (hg hx) hw) hz hg hy hz' j oy oz c
  by_cases hp : rowSupport w = {L j false,L j true}
  · apply jump h _ hz hg hy hz' j oy oz c
    intro _
    rw [hp,card_doubleton (h.ne j)]
    decide
  rcases lt_or_gt_of_ne hx with hn|hn
  · simp [Exchange.weight,hp,not_lt.mpr (hy.1 hn).le,not_lt.mpr (hz'.1 hn).le]
  · simp [Exchange.weight,hp,hy.2 hn,hz'.2 hn]

private lemma localIncompatible (N : Fan n a b) (h : Exchange.Slots T L)
    {j : J} (hc : ∀ i, LocalSmall T L (N.A i) j) (hz : ∀ i, ∑ l, N.A i l = 0)
    {x y z : Point n}
    (hg : ∀ i, lin (N.A i) x = 0 → ∀ v, Block T L v → lin (N.A i) v = 0)
    (hy : Same N.A x y) (hz' : Same N.A x z)
    (gy : GenericAt N T y) (gz : GenericAt N T z)
    (oy : y (L j true) < y (L j false)) (oz : z (L j false) < z (L j true))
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
  simp_rw [← fun i => localJump h (hc i) (hz i) (hg i) (hy i) (hz' i) oy oz (N.W k i)]
  rw [Finset.sum_sub_distrib]
  linarith



private lemma localEdges [NeZero n] [NeZero m] (N : Fan n a b)
    (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ l, N.A i l = 0)
    (e : Fin m ↪ Fin n) (L : J → Bool → Fin n)
    (h : Exchange.Slots (Finset.univ.image e) L)
    (P : Fin n → Fin n → Prop)
    (hc : ∀ j, P (L j false) (L j true) → ∀ i, LocalSmall (Finset.univ.image e) L (N.A i) j)
    (pt : ∀ u v, u ≠ v → P (e u) (e v))
    (ht : ∀ i, rowSupport (N.A i) ⊆ Finset.univ.image e → (rowSupport (N.A i)).card ≤ 2)
    (r : ℕ) (hp : 0 < r) (hm : 2*r+3 = m) :
    ∃ pred : Fin b → J → Bool, ∀ s : J → Bool, ∃ k,
      (∀ j, Edge N k (L j false) (L j true) ∧ P (L j false) (L j true) → s j = pred k j) ∧
      ∃ g : Fin r × Bool ↪ Fin m, ∀ i, Edge N k (e (g (i,false))) (e (g (i,true))) ∧ P (e (g (i,false))) (e (g (i,true))) := by
  classical
  obtain ⟨x,hx,hb,hg⟩ := blockBase N.A h
  let ok (k : Fin b) (j : J) := ∃ z, Same N.A x z ∧ GenericAt N (Finset.univ.image e) z ∧
    N.inner k z = 0 ∧ z (L j false) < z (L j true)
  refine ⟨fun k j => if ok k j then true else false,?_⟩
  intro s
  obtain ⟨y,hy,ho,hs,gy⟩ := genericSigns N.A (family N) h hx hb s
  obtain ⟨k,hk,g,hmatch⟩ := crossLive N he hz e y hy gy ht r hp hm
  refine ⟨k,?_,g,fun i => ⟨hmatch i,pt _ _ (g.injective.ne (by simp))⟩⟩
  intro j hj
  have H := ho j
  cases hsj : s j
  · rw [hsj] at H
    symm
    apply if_neg
    rintro ⟨z,hs',gz,hz',ho'⟩
    exact localIncompatible N h (hc j hj.2) hz hg hs hs' gy gz H ho' k hk hz' hj.1
  · rw [hsj] at H
    exact (if_pos (show ok k j from ⟨y,hs,gy,hk,H⟩)).symm

theorem selected_cover {n a b m r : ℕ} [NeZero n] {I : Type} [Fintype I]
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (hr : 0 < r) :
    let R := fun i => rowSupport (net.W₁ i)
    ∃ E : Fin b → Fin n → Fin n → Prop, ∀ x : Slots m I ↪ Fin n,
      (∀ i, ¬ reject x (R i)) →
      (∃ e : Fin (2*r+3) ↪ Fin m, ∀ i, R i ⊆ univ.image (x ∘ top m I ∘ e) → (R i).card ≤ 2) →
      Covers r (fun k u v => E k u v ∧ clean R x u v) x := by
  intro R
  obtain ⟨N,hN,hz,rows⟩ := diagonal net he
  refine ⟨Edge N,?_⟩
  intro x good hc
  let q := 2*r+3
  letI : NeZero q := ⟨by dsimp [q]; omega⟩
  obtain ⟨e,ht⟩ := hc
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
  have hc' : ∀ j, clean R x (lower j false) (lower j true) → ∀ i,
      LocalSmall (univ.image t) lower (N.A i) j := by
    intro j ok i
    rcases rows i with hi|hi <;> rw [hi]
    · exact localSmall_of_good x e hs (fun _ _ => rfl) R i rfl (good i) j ok
    · intro _ h
      exact False.elim (h rfl)
  apply liftCover e x
  exact localEdges N hN hz t lower hs (clean R x) hc'
    (fun u v h => clean_top R x good (e.injective.ne h))
    (rowBound rows _ 2 ht) r hr rfl

theorem net_cover {n a b m r : ℕ} [NeZero n] {I : Type} [Fintype I]
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (hr : 0 < r) (hm : m = 3*r+3) :
    let R := fun i => rowSupport (net.W₁ i)
    ∃ E : Fin b → Fin n → Fin n → Prop, ∀ x : Slots m I ↪ Fin n,
      (∀ i, ¬ reject x (R i)) →
      (univ.filter fun i => caught (x ∘ top m I) (R i)).card ≤ r →
      Covers r (fun k u v => E k u v ∧ clean R x u v) x := by
  intro R
  obtain ⟨E,hE⟩ := selected_cover (m := m) (I := I) net he hr
  refine ⟨E,?_⟩
  intro x good hc
  apply hE x good
  let q := 2*r+3
  exact thin (x ∘ top m I) (x.injective.comp (top m I).injective) R
    (q := q) ((Nat.add_le_add_left hc q).trans (by dsimp [q]; omega))

end Exchange.Counting.Perm.Strong
end
