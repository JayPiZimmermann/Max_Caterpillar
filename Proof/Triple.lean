import Proof.Law

open BigOperators Finset Exchange Exchange.Counting.Perm.Strong.Density
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n a b : ℕ} [NeZero n]

private lemma oddImpossible (w : Point 3)
    (h : ∀ x, Maximum 3 x - Maximum 3 (-x) = lin w x) : False := by
  have hw (i : Fin 3) : w i = 1 := by
    obtain ⟨j,hj⟩ := exists_ne i
    have p := Maximum_eq_of (unitVec i) 1 i (by simp [unitVec])
      (fun k => by simp [unitVec]; split <;> norm_num)
    have q := Maximum_eq_of (-unitVec i) 0 j (by simp [unitVec,hj])
      (fun k => by simp [unitVec]; split <;> norm_num)
    simpa [p,q,lin_unitVec] using (h (unitVec i)).symm
  have p := Maximum_eq_of (fun _ : Fin 3 => (1:ℝ)) 1 0 rfl (fun _ => le_rfl)
  have q := Maximum_eq_of (-(fun _ : Fin 3 => (1:ℝ))) (-1) 0 rfl (fun _ => le_rfl)
  have H := h (fun _ => 1)
  rw [p,q] at H
  norm_num [lin,hw] at H

private lemma oddSlope (c d t : ℝ) :
    (if c = 0 then D d t else if 0 < c then t else 0) -
    (if c = 0 then D d (-t) else if 0 < c then -t else 0) =
    (if c = 0 then (if d = 0 then 1 else if 0 < d then 2 else 0)
     else if 0 < c then 2 else 0) * t := by
  have hr : relu t - relu (-t) = t := by
    unfold relu
    rcases le_total 0 t with ht|ht
    · rw [max_eq_right ht,max_eq_left (neg_nonpos.mpr ht),sub_zero]
    · rw [max_eq_left ht,max_eq_right (neg_nonneg.mpr ht)]; ring
  unfold D
  split_ifs <;> linarith

private lemma shallowImpossible (P : Fan n a b) (he : ∀ x, P.eval x = Maximum n x)
    (e : Fin 3 ↪ Fin n) (y : Point n) (hy : Tie (univ.image e) y)
    (hz : ∀ i, lin (P.A i) y = 0 → P.A i = 0) : False := by
  let V i := if 0 < lin (P.A i) y then pull e (P.A i) else 0
  have hv i x : D (lin (P.A i) y) (lin (P.A i) (lift e x)) = lin (V i) x := by
    by_cases h : lin (P.A i) y = 0
    · simp [V,hz i h,lin_zero_left,D,relu]
    by_cases g : 0 < lin (P.A i) y <;> simp [V,h,g,D,pull_eval,lin_zero_left]
  let W k := pull e (P.U k) + ∑ i, P.W k i • V i
  have hw k x : delta P y (lift e x) k = lin (W k) x := by
    simp only [W,lin_add_left,lin_sum_left,lin_smul_left,pull_eval,delta,hv]
  let c k : ℝ := if P.base k = 0 then
    (if P.inner k y = 0 then 1 else if 0 < P.inner k y then 2 else 0)
    else if 0 < P.base k then 2 else 0
  apply oddImpossible ((2:ℝ) • unitVec 0 + ∑ k, P.d k • (c k • W k))
  intro x
  have hn (w : Point 3) : lin w (-x) = -lin w x := by simp [lin,sum_neg_distrib]
  have h0 : lin (unitVec 0) x = x 0 := by simp [lin,unitVec]
  rw [tied P he e y hy x,tied P he e y hy (-x),add_sub_add_comm,← sum_sub_distrib]
  simp only [lin_add_left,lin_sum_left,lin_smul_left,h0,Pi.neg_apply,hw,hn,← mul_sub,oddSlope]
  rw [sub_neg_eq_add,← two_mul]

private lemma tripleCover (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (T : Finset (Fin n)) (ht : T.card = 3) :
    ∃ R ∈ supports net, R ⊆ T ∧ 2 ≤ R.card := by
  obtain ⟨P,hp,hs,ha⟩ := diagonal net he
  let f := (Finset.equivFinOfCardEq ht).symm
  let e : Fin 3 ↪ Fin n := ⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩
  have et : univ.image e = T := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (f j).property
    · intro hi
      exact mem_image.mpr ⟨f.symm ⟨i,hi⟩,mem_univ _,by simp [e]⟩
  have start : ∃ x, Tie T x := by
    refine ⟨fun i => if i ∈ T then 0 else -1,?_,?_⟩ <;> intro i hi <;> simp [hi]
  obtain ⟨y,hy,hg⟩ := generic P.A (Tie T) (fun v => ∀ i ∈ T, v i = 0)
    start (fun _ hx _ hv => tieStep hx hv)
  by_contra h
  apply shallowImpossible P hp e y (et.symm ▸ hy)
  intro i hi
  have sub : rowSupport (P.A i) ⊆ T := by
    apply (rowSupport_subset_iff _ _).mpr
    intro l hl
    rw [← lin_unitVec (P.A i) l]
    apply hg i hi
    intro k hk
    have ne : k ≠ l := fun eq => hl (eq ▸ hk)
    simp [unitVec,ne]
  rcases ha i with eq|eq
  · have z := hs i
    by_cases small : (rowSupport (P.A i)).card ≤ 1
    · funext j
      by_contra hn
      have hj := (mem_rowSupport (P.A i) j).mpr hn
      rw [sum_eq_single j (fun k _ hkj => by
        by_contra hk
        exact hkj (card_le_one.mp small k ((mem_rowSupport _ _).mpr hk) j hj))
        (by simp)] at z
      exact hn z
    exact (h ⟨_,mem_filter.mpr ⟨mem_univ _,by omega, i,eq ▸ z,by rw [eq]⟩,
      sub,by omega⟩).elim
  · exact eq

theorem mantelFloor (net : Network n a b) (U : Finset (Fin n))
    (cover : ∀ T : Finset (Fin n), T.card = 3 →
      ∃ R ∈ supports net, R ⊆ T ∧ 2 ≤ R.card) :
    U.card^2 ≤ 4 * supportCount net U + 2 * U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases small : U.card ≤ 1
    · rw [sq]; exact (Nat.mul_le_mul_right _ (small.trans (by decide : 1 ≤ 2))).trans (Nat.le_add_left _ _)
    -- Prefer a missing pair. If none is missing, any pair works.
    obtain ⟨P, sub, size, pick⟩ : ∃ P ⊆ U, P.card = 2 ∧
        (P ∈ supports net → ∀ Q ⊆ U, Q.card = 2 → Q ∈ supports net) := by
      by_cases all : ∀ Q ⊆ U, Q.card = 2 → Q ∈ supports net
      · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
        exact ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr hy),
          by simp [ne], fun _ => all⟩
      push_neg at all
      obtain ⟨P,hP,hc,hm⟩ := all
      exact ⟨P,hP,hc,fun h => (hm h).elim⟩
    let V := U \ P
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by rw [size]; decide)
    have witness : ∀ x ∈ V, ∃ R ∈ supports net,
        R ⊆ insert x P ∧ 2 ≤ R.card ∧ x ∈ R := by
      intro x hx
      obtain ⟨xu,xp⟩ := mem_sdiff.mp hx
      by_cases h : P ∈ supports net
      · have ne : x ≠ p := fun e => xp (e ▸ hp)
        have sz : ({x,p} : Finset _).card = 2 := by simp [ne]
        exact ⟨{x,p}, pick h _ (insert_subset xu (singleton_subset_iff.mpr (sub hp))) sz,
          insert_subset (by simp) (singleton_subset_iff.mpr (by simp [hp])), sz.ge, by simp⟩
      obtain ⟨R,hr,rs,rc⟩ := cover (insert x P) (by rw [card_insert_of_not_mem xp, size])
      refine ⟨R,hr,rs,rc,?_⟩
      by_contra hn
      have rp : R ⊆ P := fun y hy =>
        (mem_insert.mp (rs hy)).resolve_left (fun e => hn (e ▸ hy))
      exact h (eq_of_subset_of_card_le rp (size.trans_le rc) ▸ hr)
    choose! f hf hs hc hx using witness
    let S := fun W : Finset (Fin n) => (supports net).filter (· ⊆ W)
    have extra : V.card ≤ (S U \ S V).card := by
      apply card_le_card_of_inj_on f
      · intro x h
        obtain ⟨xu,_⟩ := mem_sdiff.mp h
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf x h,
          (hs x h).trans (insert_subset xu sub)⟩, ?_⟩
        intro old
        have one : f x ⊆ {x} := fun y hy => mem_singleton.mpr
          ((mem_insert.mp (hs x h hy)).resolve_right
            (mem_sdiff.mp ((mem_filter.mp old).2 hy)).2)
        have := card_le_of_subset one
        rw [card_singleton] at this
        exact absurd ((hc x h).trans this) (by decide)
      · intro x h y k e
        exact (mem_insert.mp (hs y k (e ▸ hx x h))).resolve_right (mem_sdiff.mp h).2
    have inc : S V ⊆ S U := by
      intro R h
      obtain ⟨hr,rs⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hr,fun _ hy => (mem_sdiff.mp (rs hy)).1⟩
    have count : V.card + supportCount net V ≤ supportCount net U :=
      (Nat.add_le_add_right extra _).trans_eq (card_sdiff_add_card_eq_card inc)
    have cm : V.card + 2 = U.card := size ▸ card_sdiff_add_card_eq_card sub
    have bound := ih V (sdiff_ssubset sub ⟨p,hp⟩)
    rw [← cm]
    linarith only [bound, count]


theorem supportFloor (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (U : Finset (Fin n)) : U.card^2 ≤ 4 * supportCount net U + 2 * U.card :=
  mantelFloor net U (tripleCover net he)

end MaxWidth
