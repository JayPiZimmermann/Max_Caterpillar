import MaxCaterpillar.Exponential.Lower.Selection

/-! Split one coordinate away from the lower tie. Its two possible
directions give a new column of the second preactivation gradient. -/
open MaxWidth Exchange MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset Filter Topology
open scoped Classical
noncomputable section
namespace MaxWidth.Fixed
variable {n a b : ℕ} {N : Fan n a b} {T U : Finset (Fin n)} {x : Point n}

def flat (N : Fan n a b) (T U : Finset (Fin n)) (x : Point n) : Prop :=
  Tie T x ∧ ∀ i, lin (N.A i) x = 0 ↔ rowSupport (N.A i) ⊆ T ∨ rowSupport (N.A i) ⊆ U

def grad (N : Fan n a b) (T : Finset (Fin n)) (k : Fin b) (x : Point n) : Point n :=
  fun i => if i ∈ T then 0 else piece N k (mask N x) i

lemma start (N : Fan n a b) (T : Finset (Fin n)) (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2) :
    ∃ x, flat N T (univ \ T) x := by
  let x : Point n := fun i => if i ∈ T then 0 else -1
  refine ⟨x, ⟨fun i hi => by simp [x,hi], fun i hi => by simp [x,hi]⟩, ?_⟩
  intro i
  have sm := hs i
  have z := hz i
  by_cases h : (rowSupport (N.A i)).card ≤ 1
  · have zero : N.A i = 0 := by
      funext j
      by_contra hn
      have hj := (mem_rowSupport _ j).mpr hn
      rw [sum_eq_single j (fun l _ hl => by
        by_contra e
        exact hl (card_le_one.mp h _ ((mem_rowSupport _ _).mpr e) _ hj)) (by simp)] at z
      exact hn z
    simp [zero,lin_zero_left,rowSupport]
  obtain ⟨v,w,ne,e⟩ := card_eq_two.mp (show (rowSupport (N.A i)).card = 2 by omega)
  have vn := (mem_rowSupport (N.A i) v).mp (by simp [e])
  rw [pairLin ne e z,e,mul_eq_zero]
  by_cases hv : v ∈ T <;> by_cases hw : w ∈ T <;>
    simp [x,insert_subset_iff,hv,hw,vn]

def jumpAt (N : Fan n a b) (U : Finset (Fin n)) (v : Fin n) (k : Fin b)
    (s : Bool) : Point n :=
  fun w => ∑ i, if rowSupport (N.A i) ⊆ U ∧ 0 < (if s then N.A i v else -N.A i v)
                then N.W k i * N.A i w else 0

def col (N : Fan n a b) (U : Finset (Fin n)) (v : Fin n) (k : Fin b) :=
  jumpAt N U v k true - jumpAt N U v k false

lemma off (N : Fan n a b) (U : Finset (Fin n)) (v : Fin n) (k : Fin b) (s : Bool)
    (w : Fin n) (hw : w ∉ U) : jumpAt N U v k s w = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : rowSupport (N.A i) ⊆ U
  · simp [(rowSupport_subset_iff _ _).mp h _ hw]
  · simp [h]

lemma col_hidden (N : Fan n a b) (U : Finset (Fin n)) (v : Fin n) (k : Fin b) :
    col N U v k ∈ hidden U := by
  intro i hi
  simp only [col,Pi.sub_apply,off N U v k _ i hi,sub_zero]

lemma col_edge (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2)
    {k : Fin b} {v w : Fin n} (hv : v ∈ U) (hw : w ∈ U) (hne : v ≠ w)
    (he : Edge N k v w) : col N U v k w ≠ 0 := by
  suffices col N U v k w = -2 * ∑ i, (N.W k i / 2) * Exchange.weight (N.A i) v w by
    rw [this]; exact mul_ne_zero (by norm_num) he
  simp only [col,jumpAt,Pi.sub_apply,← sum_sub_distrib,mul_sum,ite_true,show ¬false = true by decide,ite_false]
  apply sum_congr rfl
  intro i _
  by_cases h : rowSupport (N.A i) = {v,w}
  · have z := hz i
    rw [← sum_subset (subset_univ (rowSupport (N.A i))) (f := N.A i)
        (fun j _ hj => by simpa using hj), h, sum_pair hne] at z
    have e : N.A i w = -N.A i v := by linarith
    have sub : rowSupport (N.A i) ⊆ U := by simp [h,insert_subset_iff,hv,hw]
    have hn := (mem_rowSupport (N.A i) v).mp (by simp [h])
    rw [Exchange.weight,if_pos h,e]
    rcases lt_or_gt_of_ne hn with l|l
    · simp [sub,l,not_lt.mpr l.le,abs_of_neg l]; ring
    · simp [sub,l,not_lt.mpr l.le,abs_of_pos l]; ring
  · rw [Exchange.weight,if_neg h]
    by_cases hw' : N.A i w = 0
    · simp [hw']
    have hv' : N.A i v = 0 := by
      by_contra t
      apply h
      symm
      exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_rowSupport _ _).mpr t,
        singleton_subset_iff.mpr ((mem_rowSupport _ _).mpr hw')⟩)
        (by simpa [hne] using hs i)
    simp [hv']

lemma peel (hx : flat N T U x) (dis : ∀ i ∈ U, i ∉ T) (v : Fin n) (hv : v ∈ U) (s : Bool) :
    ∃ y, flat N T (U.erase v) y ∧
      ∀ k, grad N T k y = grad N T k x + jumpAt N U v k s := by
  let e : Point n := (if s then (1:ℝ) else -1) • unitVec v
  have he (i) : lin (N.A i) e = if s then N.A i v else -N.A i v := by
    dsimp [e]; rw [lin_smul_right,lin_unitVec]; split <;> ring
  have ht (w) (h : w ∈ T) : e w = 0 := by
    have hne : w ≠ v := by rintro rfl; exact dis _ hv h
    simp [e,unitVec,hne]
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,tp,ty,same⟩ := (pos.and ((tieStep hx.1 ht).and (keep N.A x e))).exists
  let y := x + t • e
  have et (i) (h : rowSupport (N.A i) ⊆ T) : N.A i v = 0 :=
    (rowSupport_subset_iff _ _).mp h _ (dis v hv)
  have eq (i) : lin (N.A i) y = lin (N.A i) x + t * (if s then N.A i v else -N.A i v) := by
    dsimp only [y]; rw [lin_add_right,lin_smul_right,he]
  refine ⟨y,⟨ty,?_⟩,?_⟩
  · intro i
    have sub : rowSupport (N.A i) ⊆ U.erase v ↔ rowSupport (N.A i) ⊆ U ∧ N.A i v = 0 := by
      constructor
      · intro h
        refine ⟨fun _ h' => mem_of_mem_erase (h h'),?_⟩
        by_contra hv'
        exact not_mem_erase v U (h ((mem_rowSupport _ _).mpr hv'))
      · rintro ⟨h,h'⟩ w hw
        exact mem_erase.mpr ⟨by rintro rfl; exact (mem_rowSupport _ _).mp hw h',h hw⟩
    rw [sub]
    rcases lt_trichotomy (lin (N.A i) x) 0 with l|l|l
    · exact iff_of_false (ne_of_lt ((same i).1 l)) (fun h => l.ne ((hx.2 i).mpr (h.imp_right And.left)))
    · rw [eq,l,zero_add,mul_eq_zero]
      rcases (hx.2 i).mp l with h|h
      · simp [h,et i h]
      · by_cases j : rowSupport (N.A i) ⊆ T
        · simp [j,et i j]
        · cases s <;> simp [h,j,tp.ne']
    · exact iff_of_false (ne_of_gt ((same i).2 l)) (fun h => l.ne' ((hx.2 i).mpr (h.imp_right And.left)))
  intro k
  funext w
  by_cases hw : w ∈ T
  · have nw : w ∉ U := fun h => dis w h hw
    simp [grad,hw,off N U v k _ w nw]
  simp only [grad,Pi.add_apply,if_neg hw,pieceAt,jumpAt,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : rowSupport (N.A i) ⊆ U
  · have z := (hx.2 i).mpr (.inr h)
    have m (a : ℝ) : 0 < t*a ↔ 0 < a :=
      ⟨fun l => pos_of_mul_pos_right l tp.le,fun l => mul_pos tp l⟩
    simp only [eq,z,m,h,zero_add,true_and,lt_self_iff_false,if_false]
  rcases lt_trichotomy (lin (N.A i) x) 0 with l|l|l
  · have hy : lin (N.A i) y < 0 := (same i).1 l
    simp [h,not_lt.mpr l.le,not_lt.mpr hy.le]
  · simp [eq,l,h,et _ (((hx.2 i).mp l).resolve_right h)]
  · have hy : 0 < lin (N.A i) y := (same i).2 l
    simp [h,l,hy]

end MaxWidth.Fixed

namespace MaxWidth.Fixed
open MaxWidth Exchange MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset Filter Topology
open scoped Classical
noncomputable section
variable {n a b r : ℕ} [NeZero n] {N : Fan n a b} {T : Finset (Fin n)} {x : Point n}

lemma edge_swap (hz : ∀ i, ∑ j, N.A i j = 0) {k : Fin b} {v w : Fin n}
    (hne : v ≠ w) (h : Edge N k v w) : Edge N k w v := by
  have eq (i) : Exchange.weight (N.A i) w v = Exchange.weight (N.A i) v w := by
    unfold Exchange.weight
    rw [pair_comm w v]
    split
    · next H =>
      have z := hz i
      rw [← sum_subset (subset_univ (rowSupport (N.A i))) (f := N.A i)
        (fun j _ hj => by simpa using hj), H, sum_pair hne] at z
      rw [show N.A i w = -N.A i v by linarith,abs_neg]
    · rfl
  unfold Edge
  simp_rw [eq]
  exact h

def eligible (N : Fan n a b) (T : Finset (Fin n)) (r : ℕ) :=
  univ.filter fun k => r ≤ size N k T

lemma cover (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ j, N.A i j = 0)
    (hs : ∀ i, (rowSupport (N.A i)).card ≤ 2)
    (hr : 0 < r) (ht : T.card = 2*r+3) (hx : flat N T ∅ x) :
    ∃ k ∈ eligible N T r, grad N T k x = 0 := by
  let P := fun y => Tie T y ∧ Same N.A x y
  have H (y) (hy : P y) (v : Point n) (hv : ∀ i ∈ T, v i = 0) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), P (y + t • v) := by
    filter_upwards [tieStep hy.1 hv,keep N.A y v] with t h g
    exact ⟨h,fun i => ⟨(g i).1 ∘ (hy.2 i).1,(g i).2 ∘ (hy.2 i).2⟩⟩
  obtain ⟨y,hy,hg⟩ := generic (family N) P _ ⟨x,hx.1,fun i => ⟨id,id⟩⟩ H
  have gen : GenericAt N T y := by
    intro i hi
    apply (rowSupport_subset_iff _ _).mpr
    intro l hl
    rw [← lin_unitVec (family N i) l]
    apply hg i hi
    intro j hj
    have ne : j ≠ l := fun e => hl (e ▸ hj)
    simp [unitVec,ne]
  haveI : NeZero T.card := ⟨by omega⟩
  let e : Fin T.card ↪ Fin n := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have et : univ.image e = T := by
    apply eq_of_subset_of_card_le
    · intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact (T.equivFin.symm j).property
    · simp [card_image_of_injective _ e.injective]
  obtain ⟨k,hk,g,gg⟩ := crossLive N he hz e y (by rw [et];exact hy.1)
    (by rw [et];exact gen) (fun i _ => hs i) r hr ht.symm
  have mem (i) : e i ∈ T := (T.equivFin.symm i).property
  have sm : r ≤ size N k T := le_size N k
    ⟨r,g.trans e,univ,by simp,fun i _ => ⟨mem _,mem _,gg i⟩⟩
  refine ⟨k,mem_filter.mpr ⟨mem_univ _,sm⟩,?_⟩
  have sy := gen (Sum.inr (k,mask N y)) ((pieceLin N k y).trans hk)
  change rowSupport (piece N k (mask N y)) ⊆ T at sy
  funext v
  by_cases hv : v ∈ T
  · simp [grad,hv]
  simp only [grad,if_neg hv,Pi.zero_apply]
  rw [← (rowSupport_subset_iff _ _).mp sy v hv,pieceAt,pieceAt]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (lin (N.A i) x) 0 with l|l|l
  · simp [not_lt.mpr l.le,not_lt.mpr ((hy.2 i).1 l).le]
  · have hh : rowSupport (N.A i) ⊆ T := ((hx.2 i).mp l).elim id (fun e => e.trans (empty_subset _))
    simp [(rowSupport_subset_iff _ _).mp hh v hv]
  · simp [l,(hy.2 i).2 l]
end
end MaxWidth.Fixed
