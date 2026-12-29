import Proof.MaxWidth.Family
import Proof.MaxWidth.Blocks
import Proof.MaxWidth.Fan

/-! # Choosing the top tie and counting compatible orders -/

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
variable {n a b M Q r : ℕ}

def SameLower (x : Dye n M) (D : Finset (Fin M)) (u v : Fin n) : Prop :=
  ∃ j, j ∉ D ∧ lower x j u ∧ lower x j v

def Separated (T : Finset (Fin n)) (x : Dye n M) (D : Finset (Fin M)) : Prop :=
  ∀ u ∈ T, ∀ j, lower x j u → j ∈ D

def Clustered (T : Finset (Fin n)) (x : Dye n M) (D : Finset (Fin M))
    (R : Finset (Fin n)) : Prop :=
  ∀ u ∈ R, u ∉ T → ∃ v ∈ R, u ≠ v ∧ SameLower x D u v

def TopPaired (T R : Finset (Fin n)) : Prop :=
  ∀ u ∈ R, u ∈ T → ∃ v ∈ R, u ≠ v ∧ v ∈ T

def Clean (N : Fan n a b) (T : Finset (Fin n)) (x : Dye n M)
    (D : Finset (Fin M)) : Prop :=
  ∀ i, Clustered T x D (rowSupport (N.A i)) → TopPaired T (rowSupport (N.A i)) → (rowSupport (N.A i)).card ≤ 2

def Ordered (x : Dye n M) (D : Finset (Fin M)) (s : Fin n → Bool) (z : Point n) : Prop :=
  ∀ u v, u < v → SameLower x D u v → if s v then z u < z v else z v < z u

def keptHits (E : Graph n) (x : Dye n M) (D : Finset (Fin M)) :=
  ((univ.filter fun j => ∃ a b, a ≠ b ∧ E a b ∧ lower x j a ∧ lower x j b) \ D).card

end Exchange.Counting.Blocks
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
variable {n a b M Q r : ℕ}

namespace SharpLog
def okSample (R : Fin a → Finset (Fin n)) (r : ℕ) (x : Dye n M) (y : Pick n Q) :=
  12*r ≤ (univ.filter (chosen y)).card ∧
  (univ.filter fun i => triple (R i) y).card + 5 ≤ 4*r ∧
  (univ.filter fun i => dirty (R i) x y).card ≤ r

end SharpLog
open SharpLog

theorem selectTop (R : Fin a → Finset (Fin n)) (x : Dye n M) (y : Pick n Q)
    (_hr : 5 ≤ r) (h : okSample R r x y) :
    ∃ e : Fin (8*r+5) ↪ Fin n, (∀ u ∈ univ.image e, chosen y u) ∧
      ∀ i, R i ⊆ univ.image e → (R i).card ≤ 2 := by
  let S := univ.filter (chosen y)
  let w : Fin S.card ↪ Fin n :=
    ⟨fun i => (S.equivFin.symm i).val,fun _ _ h' => S.equivFin.symm.injective (Subtype.ext h')⟩
  have hw (i) : chosen y (w i) := (mem_filter.mp (S.equivFin.symm i).property).2
  have hc : (univ.filter fun i => caught w (R i)).card + 5 ≤ 4*r := by
    refine le_trans (Nat.add_le_add_right (card_le_of_subset ?_) 5) h.2.1
    intro i hi
    obtain ⟨hi',hl,hs⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi',hl,?_⟩
    intro u hu
    obtain ⟨j,rfl⟩ := hs hu
    exact hw j
  have hh : 12*r ≤ S.card := h.1
  obtain ⟨e,he⟩ := thin w w.injective R (q := 8*r+5) (by linarith)
  refine ⟨e.trans w,?_,he⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact hw (e i)

private lemma lower_unique {x : Dye n M} {u : Fin n} {j l : Fin M}
    (hj : lower x j u) (hl : lower x l u) : j = l :=
  Fin.ext (Eq.trans (Eq.symm hj) hl)

private lemma dirty_of_long {T R : Finset (Fin n)} {x : Dye n M} {y : Pick n Q}
    {D : Finset (Fin M)} (ht : ∀ u ∈ T, chosen y u) (hs : Separated T x D)
    (hc : Clustered T x D R) (hp : TopPaired T R) (hl : 2 < R.card)
    {u : Fin n} (hu : u ∈ R) (hut : u ∉ T) : dirty R x y := by
  obtain ⟨v,hv,huv,j,hj,hju,hjv⟩ := hc u hu hut
  constructor
  · intro l h
    by_cases h' : l ∈ T
    · exact Or.inl (ht l h')
    obtain ⟨_,_,_,k,_,hk,_⟩ := hc l h h'
    exact Or.inr ⟨k,hk⟩
  refine ⟨j,u,v,hu,hv,huv,hju,hjv,?_⟩
  have hex : ∃ c ∈ R, c ≠ u ∧ c ≠ v := by
    by_contra! h
    have hsub : R ⊆ {u,v} := by
      intro c hcr
      by_cases he : c = u
      · simp [he]
      · simp [h c hcr he]
    exact (not_le.mpr hl) (le_trans (card_le_of_subset hsub) (by simp [huv]))
  obtain ⟨c,hcR,hcu,hcv⟩ := hex
  by_cases hjc : lower x j c
  · exact Or.inl ⟨c,hcR,hcu,hcv,hjc⟩
  right
  refine ⟨c,hcR,?_⟩
  by_cases hct : c ∈ T
  · obtain ⟨d,hd,hcd,hdt⟩ := hp c hcR hct
    exact ⟨d,hd,hcd,hcu,hcv,fun e => hj (hs u (e ▸ hdt) j hju),
      fun e => hj (hs v (e ▸ hdt) j hjv),Or.inl ⟨ht c hct,ht d hdt⟩⟩
  obtain ⟨d,hd,hcd,k,_,hkc,hkd⟩ := hc c hcR hct
  have hkj : k ≠ j := fun e => hjc (e ▸ hkc)
  exact ⟨d,hd,hcd,hcu,hcv,fun e => hkj (lower_unique hkd (e.symm ▸ hju)),
    fun e => hkj (lower_unique hkd (e.symm ▸ hjv)),Or.inr ⟨k,hkc,hkd⟩⟩

private lemma disable {ι : Type} (S : Finset ι) (P : ι → Fin M → Prop) :
    ∃ D : Finset (Fin M), D.card ≤ S.card ∧
      ∀ i ∈ S, (∃ j, P i j) → ∃ j ∈ D, P i j := by
  let A := S.filter fun i => ∃ j, P i j
  have hh : ∀ i : ↥A, ∃ j, P i.val j := fun i => (mem_filter.mp i.property).2
  choose f hf using hh
  refine ⟨univ.image f,?_,?_⟩
  · have h := card_image_le (s := univ) (f := f)
    rw [card_univ,Fintype.card_coe] at h
    exact h.trans (card_le_of_subset (filter_subset _ _))
  intro i hi he
  let l : ↥A := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  exact ⟨f l,mem_image.mpr ⟨l,mem_univ _,rfl⟩,hf l⟩

theorem prune (net : Network n a b) (N : Fan n a b)
    {h : ℕ} (R : Fin h → Finset (Fin n)) (hR : Lists net R) (hz : ∀ i, ∑ j, N.A i j = 0)
    (rows : ∀ i, N.A i = net.W₁ i ∨ N.A i = 0) (x : Dye n M) (y : Pick n Q)
    (hr : 5 ≤ r) (h : okSample R r x y) :
    ∃ (e : Fin (8*r+5) ↪ Fin n) (D : Finset (Fin M)),
      (∀ u ∈ univ.image e, chosen y u) ∧ D.card ≤ 9*r+5 ∧
      Separated (univ.image e) x D ∧
      (∀ i, rowSupport (N.A i) ⊆ univ.image e →
        (rowSupport (N.A i)).card ≤ 2) ∧ Clean N (univ.image e) x D := by
  obtain ⟨e,ht,he⟩ := selectTop R x y hr h
  let T := univ.image e
  let A := univ.filter fun i => dirty (R i) x y
  obtain ⟨B,hB,hb⟩ := disable T (fun u j => lower x j u)
  obtain ⟨C,hC,hc⟩ := disable A (fun i j => ∃ u ∈ R i, u ∉ T ∧ lower x j u)
  let D := B ∪ C
  have hs : Separated T x D := by
    intro u hu j hj
    obtain ⟨l,hl,hl'⟩ := hb u hu ⟨j,hj⟩
    exact mem_union.mpr (Or.inl ((lower_unique hl' hj) ▸ hl))
  refine ⟨e,D,ht,?_,hs,hR.small hz rows _ he,?_⟩
  · have hT : T.card ≤ 8*r+5 := by
      simpa using (card_image_le (s := univ) (f := e))
    have hA : A.card ≤ r := h.2.2
    exact le_trans (card_union_le B C) (by linarith)
  intro j
  rcases hR.fan hz rows j with hj|⟨i,e⟩
  · exact fun _ _ => hj
  · rw [e]
    intro hcl hp
    by_contra! hl
    have hex : ¬ R i ⊆ T := fun hsub => (not_le.mpr hl) (he i hsub)
    obtain ⟨u,hu,hut⟩ := not_subset.mp hex
    have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _,dirty_of_long ht hs hcl hp hl hu hut⟩
    obtain ⟨_,_,_,j,_,hj,_⟩ := hcl u hu hut
    obtain ⟨l,hlC,v,hv,hvt,hlv⟩ := hc i hi ⟨j,u,hu,hut,hj⟩
    obtain ⟨_,_,_,k,hk,hkv,_⟩ := hcl v hv hvt
    exact hk (mem_union.mpr (Or.inr ((lower_unique hlv hkv) ▸ hlC)))

end Exchange.Counting.Blocks
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
variable {n a b M Q r L : ℕ}

lemma hits_le (E : Graph n) (x : Dye n M) (D : Finset (Fin M)) :
    hits E x ≤ keptHits E x D + D.card := by
  unfold hits keptHits
  exact le_trans (card_sdiff_add_card_inter _ D).symm.le
    (Nat.add_le_add_left (card_le_of_subset (inter_subset_right _ _)) _)

lemma fibre_bound (E : Graph n) (x : Dye n M) (D : Finset (Fin M))
    (hD : D.card ≤ L) (c : ℕ) (hc : c * 2^keptHits E x D ≤ 2^n) :
    (c : ℝ) ≤ (2:ℝ)^n * (2^(L) * (1/2)^hits E x) := by
  have hh := (hits_le E x D).trans (Nat.add_le_add_left hD _)
  have hn : c * 2^hits E x ≤ 2^n * 2^(L) := by
    refine le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) hh)) ?_
    rw [pow_add,← mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  rw [div_pow,one_pow,← mul_assoc,← mul_div_assoc,mul_one,le_div_iff (by positivity)]
  exact_mod_cast hn

theorem chargeSigns (E : Fin b → Graph n) (x : Dye n M) (y : Pick n Q)
    (D : Finset (Fin M)) (hD : D.card ≤ L)
    (S : Fin b → Finset (Fin n → Bool))
    (cover : ∀ s, ∃ k, s ∈ S k ∧ matched (E k) y (2*r))
    (bound : ∀ k, (S k).card * 2^keptHits (E k) x D ≤ 2^n) :
    1 ≤ (2:ℝ)^(L) * ∑ k, cost (E k) r x y := by
  let K := univ.filter fun k => matched (E k) y (2*r)
  have sub : univ ⊆ K.biUnion S := by
    intro s _
    obtain ⟨k,hk,hm⟩ := cover s
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hm⟩,hk⟩
  have hnat : 2^n ≤ ∑ k in K, (S k).card := by
    simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using (card_le_of_subset sub).trans card_biUnion_le
  have hr : (2:ℝ)^n ≤ ∑ k in K, ((S k).card : ℝ) := by exact_mod_cast hnat
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  rw [mul_one]
  refine hr.trans ?_
  have eq : ∑ k, cost (E k) r x y = ∑ k in K, (1/2:ℝ)^hits (E k) x := by
    dsimp only [K,cost,ind]
    rw [sum_filter]
    simp
  rw [eq,mul_sum,mul_sum]
  exact sum_le_sum fun k _ => fibre_bound _ _ _ hD _ (bound k)

end Exchange.Counting.Blocks
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover
open BigOperators Filter Topology Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
variable {n a b M : ℕ} {T : Finset (Fin n)} {x : Dye n M} {D : Finset (Fin M)}

namespace Geometry

def flat (T : Finset (Fin n)) (x : Dye n M) (D : Finset (Fin M)) (w : Point n) :=
  (∀ i ∈ T, w i = 0) ∧ ∀ u v, SameLower x D u v → w u = w v

lemma outside (hs : Separated T x D) {u v} (h : SameLower x D u v) :
    u ∉ T ∧ v ∉ T := by
  obtain ⟨j,hj,hu,hv⟩ := h
  exact ⟨fun ht => hj (hs u ht j hu), fun ht => hj (hs v ht j hv)⟩

lemma clustered (hs : Separated T x D) (A : Point n)
    (h : ∀ v, flat T x D v → lin A v = 0) : Clustered T x D (rowSupport A) := by
  intro u hu ht
  by_contra hn
  let C := fun v => u = v ∨ SameLower x D u v
  let d : Point n := fun v => if C v then 1 else 0
  have hd : flat T x D d := by
    constructor
    · intro v hv
      apply if_neg
      rintro (rfl|he)
      · exact ht hv
      · exact (outside hs he).2 hv
    · rintro p q ⟨j,hj,hp,hq⟩
      have transfer (i k : Fin n) (hi : lower x j i) (hk : lower x j k) : C i → C k := by
        rintro (rfl|⟨l,hl,ha,hb⟩)
        · exact Or.inr ⟨j,hj,hi,hk⟩
        · exact Or.inr ⟨l,hl,ha,Eq.trans (Eq.trans hk (Eq.symm hi)) hb⟩
      have iffC : C p ↔ C q := ⟨transfer p q hp hq,transfer q p hq hp⟩
      simp only [d,iffC]
  have he := h d hd
  unfold lin at he
  rw [sum_eq_single u] at he
  · have du : d u = 1 := if_pos (Or.inl rfl)
    rw [du,mul_one] at he
    exact (mem_rowSupport A u).mp hu he
  · intro v _ hv
    by_cases h0 : A v = 0
    · rw [h0,zero_mul]
    have hm : ¬ C v := fun hc =>
      hn ⟨v,(mem_rowSupport A v).mpr h0,Ne.symm hv,hc.resolve_left (Ne.symm hv)⟩
    simp [d,hm]
  · simp

lemma paired (hs : Separated T x D) (A : Point n) (hz : ∑ l, A l = 0)
    (h : ∀ v, flat T x D v → lin A v = 0) : TopPaired T (rowSupport A) := by
  let d : Point n := fun i => if i ∈ T then 0 else 1
  have hd : flat T x D d := by
    refine ⟨fun i hi => if_pos hi,?_⟩
    intro u v huv
    simp [d,(outside hs huv).1,(outside hs huv).2]
  have he : ∑ i, (A i - A i * d i) = 0 := by
    rw [sum_sub_distrib,hz,← show lin A d = ∑ i, A i * d i from rfl,h d hd,sub_zero]
  intro u hu ht
  by_contra hn
  rw [sum_eq_single u] at he
  · exact (mem_rowSupport A u).mp hu (by simpa [d,ht] using he)
  · intro v _ hv
    by_cases hm : v ∈ T
    · have h0 : A v = 0 := by
        by_contra hh
        exact hn ⟨v,(mem_rowSupport A v).mpr hh,hv.symm,hm⟩
      simp [h0]
    · simp [d,hm]
  · simp

lemma base (hs : Separated T x D) (A : Fin a → Point n)
    (hz : ∀ i, ∑ l, A i l = 0) :
    ∃ w, Tie T w ∧ flat T x D w ∧
      ∀ i, lin (A i) w = 0 → Clustered T x D (rowSupport (A i)) ∧
        TopPaired T (rowSupport (A i)) := by
  have start : ∃ w, Tie T w ∧ flat T x D w := by
    refine ⟨fun i => if i ∈ T then 0 else -1,⟨?_,?_⟩,?_,?_⟩
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
    · intro u v huv
      simp [(outside hs huv).1,(outside hs huv).2]
  have step : ∀ w, Tie T w ∧ flat T x D w → ∀ v, flat T x D v →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Tie T (w+t • v) ∧ flat T x D (w+t • v) := by
    intro w hw v hv
    filter_upwards [tieStep hw.1 hv.1] with t ht
    exact ⟨ht, ht.1, fun p q h => by simp [hw.2.2 p q h,hv.2 p q h]⟩
  obtain ⟨w,hw,hg⟩ := generic A _ _ start step
  exact ⟨w,hw.1,hw.2,fun i hi => ⟨clustered hs _ (hg i hi),paired hs _ (hz i) (hg i hi)⟩⟩

lemma move (hs : Separated T x D) (A : Fin a → Point n)
    {w : Point n} (hw : Tie T w) (hf : flat T x D w) (s : Fin n → Bool) :
    ∃ z, Tie T z ∧ Same A w z ∧ Ordered x D s z := by
  let d : Point n := fun i => if i ∈ T then 0 else
    if s i then (i.val : ℝ) + 1 else -((i.val : ℝ) + 1)
  have hd : ∀ i ∈ T, d i = 0 := fun i hi => if_pos hi
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hy,hk⟩ := (pos.and ((tieStep hw hd).and (keep A w d))).exists
  refine ⟨_,hy,hk,?_⟩
  intro u v huv h
  have lt : (u.val : ℝ) < (v.val : ℝ) := Nat.cast_lt.mpr huv
  have nn : (0 : ℝ) ≤ u.val := Nat.cast_nonneg _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hf.2 u v h,
    add_lt_add_iff_left,mul_lt_mul_left ht]
  cases eu : s u <;> cases ev : s v <;>
    simp [d,(outside hs h).1,(outside hs h).2,eu,ev,huv] <;> linarith

lemma preserve {s : Fin n → Bool} {z : Point n} (ho : Ordered x D s z) (v : Point n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Ordered x D s (z+t • v) := by
  have H := eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => stable (z i - z j) (v i - v j)))
  filter_upwards [H] with t ht
  intro i j hij h
  have h0 := ho i j hij h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split_ifs at h0 ⊢
  · linarith [(ht i j).1 (sub_neg.mpr h0)]
  · linarith [(ht i j).2 (sub_pos.mpr h0)]

end Geometry

theorem geometry (N : Fan n a b) (T : Finset (Fin n)) (x : Dye n M)
    (D : Finset (Fin M)) (hs : Separated T x D) (hz : ∀ i, ∑ l, N.A i l = 0) :
    ∃ w : Point n, (∀ i, lin (N.A i) w = 0 → Clustered T x D (rowSupport (N.A i)) ∧
        TopPaired T (rowSupport (N.A i))) ∧
      ∀ s : Fin n → Bool, ∃ z : Point n, Tie T z ∧ GenericAt N T z ∧ Same N.A w z ∧
        Ordered x D s z := by
  obtain ⟨w,hw,hf,hg⟩ := Geometry.base hs N.A hz
  refine ⟨w,hg,?_⟩
  intro s
  let P := fun z => Tie T z ∧ Same N.A w z ∧ Ordered x D s z
  have step : ∀ z, P z → ∀ v : Point n, (∀ i ∈ T, v i = 0) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), P (z+t • v) := by
    intro z h v hv
    filter_upwards [tieStep h.1 hv,keep N.A z v,Geometry.preserve h.2.2 v] with t ht hk ho
    exact ⟨ht,fun i => ⟨(hk i).1 ∘ (h.2.1 i).1,(hk i).2 ∘ (h.2.1 i).2⟩,ho⟩
  obtain ⟨z,hz',hg'⟩ := generic (family N) P _ (Geometry.move hs N.A hw hf s) step
  refine ⟨z,hz'.1,?_,hz'.2⟩
  intro i hi
  apply (rowSupport_subset_iff _ _).mpr
  intro l hl
  rw [← lin_unitVec (family N i) l]
  apply hg' i hi
  intro k hk
  have ne : k ≠ l := fun e => hl (e ▸ hk)
  simp [unitVec,ne]

end Exchange.Counting.Blocks
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
variable {n a b M : ℕ}

namespace Sign

lemma reverseEdge {N : Fan n a b} (hz : ∀ i, ∑ l, N.A i l = 0)
    {k : Fin b} {u v : Fin n} (hne : u ≠ v) (he : Edge N k u v) : Edge N k v u := by
  have H (w : Point n) (h : ∑ l, w l = 0) : Exchange.weight w v u = Exchange.weight w u v := by
    rw [Exchange.weight,Exchange.weight,pair_comm v u]
    split_ifs with hp
    · rw [← sum_subset (subset_univ (rowSupport w)) (f := w)
        (fun i _ hi => by simpa using hi), hp, sum_pair hne] at h
      rw [show w v = -w u by linarith, abs_neg]
    · rfl
  unfold Edge
  simp_rw [fun i => H _ (hz i)]
  exact he

lemma sameOrder {A y z : Point n} {u l : Fin n} (hne : u ≠ l)
    (hp : rowSupport A = {u,l}) (hz : ∑ i, A i = 0)
    (ho : (y u < y l ∧ z u < z l) ∨ (y l < y u ∧ z l < z u)) :
    (0 < lin A y ↔ 0 < lin A z) := by
  rw [pairLin hne hp hz y,pairLin hne hp hz z, mul_pos_iff,mul_pos_iff]
  rcases ho with ⟨p,q⟩|⟨p,q⟩
  · simp [p,q,not_lt.mpr p.le,not_lt.mpr q.le]
  · simp [p,q,not_lt.mpr p.le,not_lt.mpr q.le]

lemma rowJump {x : Dye n M} {D : Finset (Fin M)} {T : Finset (Fin n)}
    {A w y z : Point n} {u v : Fin n} {j : Fin M} {s t : Fin n → Bool}
    (hu : u ∉ T) (huj : lower x j u) (hv : u < v)
    (hc : Clustered T x D (rowSupport A) ∧ TopPaired T (rowSupport A) → (rowSupport A).card ≤ 2)
    (hz : ∑ i, A i = 0)
    (hw : lin A w = 0 → Clustered T x D (rowSupport A) ∧ TopPaired T (rowSupport A))
    (hy : (lin A w < 0 → lin A y < 0) ∧ (0 < lin A w → 0 < lin A y))
    (ht : (lin A w < 0 → lin A z < 0) ∧ (0 < lin A w → 0 < lin A z))
    (sy : Ordered x D s y) (tz : Ordered x D t z)
    (ha : ∀ l, lower x j l → l ≠ v → s l = t l)
    (oy : y v < y u) (oz : z u < z v) (c : ℝ) :
    (if 0 < lin A y then c * A u else 0) -
    (if 0 < lin A z then c * A u else 0) =
    2 * (c / 2 * Exchange.weight A u v) := by
  by_cases h0 : A u = 0
  · simp [Exchange.weight,h0]
  by_cases hp : rowSupport A = {u,v}
  · rw [pairLin hv.ne hp hz y,pairLin hv.ne hp hz z,Exchange.weight,if_pos hp]
    rcases lt_or_gt_of_ne h0 with hn|hn
    · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hn (sub_pos.mpr oy)).le),
        if_pos (mul_pos_of_neg_of_neg hn (sub_neg.mpr oz)),abs_of_neg hn]
      ring
    · rw [if_pos (mul_pos hn (sub_pos.mpr oy)),
        if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hn (sub_neg.mpr oz)).le),abs_of_pos hn]
      ring
  have hh : 0 < lin A y ↔ 0 < lin A z := by
    rcases lt_trichotomy (lin A w) 0 with hn|hn|hn
    · simp [not_lt.mpr (hy.1 hn).le,not_lt.mpr (ht.1 hn).le]
    · have hcl := hw hn
      have hmu : u ∈ rowSupport A := by simpa using h0
      obtain ⟨l,hl,hne,i,hi,hiu,hil⟩ := hcl.1 u hmu hu
      have hpair : rowSupport A = {u,l} := by
        symm
        apply eq_of_subset_of_card_le
        · intro d hd
          simp only [mem_insert,mem_singleton] at hd
          rcases hd with rfl|rfl <;> assumption
        · simpa [hne] using hc hcl
      have hij : i = j := Fin.ext (hiu.symm.trans huj)
      subst i
      apply sameOrder hne hpair hz
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have hlv : l ≠ v := by rintro rfl; exact hp hpair
        have p := sy u l hlt ⟨j,hi,huj,hil⟩
        have q := tz u l hlt ⟨j,hi,huj,hil⟩
        rw [ha l hil hlv] at p
        cases e : t l <;> simp [e] at p q <;> simp [p,q]
      · have p := sy l u hlt ⟨j,hi,hil,huj⟩
        have q := tz l u hlt ⟨j,hi,hil,huj⟩
        rw [ha u huj hv.ne] at p
        cases e : t u <;> simp [e] at p q <;> simp [p,q]
    · simp [hy.2 hn,ht.2 hn]
  simp [Exchange.weight,hp,hh]

lemma forced {N : Fan n a b} {T : Finset (Fin n)} {x : Dye n M}
    {D : Finset (Fin M)} (hs : Separated T x D) (hc : Clean N T x D)
    (hz : ∀ i, ∑ l, N.A i l = 0)
    {w : Point n} (hw : ∀ i, lin (N.A i) w = 0 →
      Clustered T x D (rowSupport (N.A i)) ∧ TopPaired T (rowSupport (N.A i)))
    {z : (Fin n → Bool) → Point n}
    (h : ∀ s, Tie T (z s) ∧ GenericAt N T (z s) ∧ Same N.A w (z s) ∧ Ordered x D s (z s))
    {k : Fin b} {j : Fin M} (hj : j ∉ D) {u v : Fin n} (hv : u < v)
    (he : Edge N k u v) (hu : lower x j u) (hl : lower x j v)
    {s t : Fin n → Bool} (ks : N.inner k (z s) = 0) (kt : N.inner k (z t) = 0)
    (ha : ∀ l, lower x j l → l ≠ v → s l = t l) : s v = t v := by
  have out : u ∉ T := fun e => hj (hs u e j hu)
  have H (p : Fin n → Bool) (kp : N.inner k (z p) = 0) :
      piece N k (mask N (z p)) u = 0 := by
    rw [← pieceLin] at kp
    exact (rowSupport_subset_iff _ _).mp ((h p).2.1 (.inr (k,mask N (z p))) kp) _ out
  have bad (p q : Fin n → Bool) (kp : N.inner k (z p) = 0) (kq : N.inner k (z q) = 0)
      (hpq : ∀ l, lower x j l → l ≠ v → p l = q l) (ep : p v = false) (eq : q v = true) :
      False := by
    have hp := H p kp
    have hq := H q kq
    rw [pieceAt] at hp hq
    have op := (h p).2.2.2 u v hv ⟨j,hj,hu,hl⟩
    have oq := (h q).2.2.2 u v hv ⟨j,hj,hu,hl⟩
    simp [ep] at op
    simp [eq] at oq
    apply he
    apply (mul_eq_zero.mp (show 2 * (∑ i, N.W k i / 2 * Exchange.weight (N.A i) u v) = 0 from ?_)).resolve_left (by norm_num)
    rw [Finset.mul_sum]
    have J (i : Fin a) := rowJump out hu hv
      (fun hh => hc i hh.1 hh.2) (hz i) (hw i)
      ((h p).2.2.1 i) ((h q).2.2.1 i) (h p).2.2.2 (h q).2.2.2 hpq op oq (N.W k i)
    simp_rw [← J]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel (hp.trans hq.symm))
  cases es : s v <;> cases et : t v
  · rfl
  · exact (bad s t ks kt ha es et).elim
  · exact (bad t s kt ks (fun l a b => (ha l a b).symm) et es).elim
  · rfl

lemma restrictCount (S : Finset (Fin n → Bool)) (V : Finset (Fin n))
    (h : ∀ s ∈ S, ∀ t ∈ S, (∀ l ∉ V, s l = t l) → s = t) :
    S.card * 2^V.card ≤ 2^n := by
  let f : ↥S → (↥(Vᶜ) → Bool) := fun s l => s.val l.val
  have hf : Function.Injective f := by
    intro s t e
    apply Subtype.ext
    apply h s.val s.property t.val t.property
    intro l hl
    exact congrFun e ⟨l,mem_compl.mpr hl⟩
  have H := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] at H
  refine (Nat.mul_le_mul_right _ H).trans ?_
  rw [← pow_add,card_compl,Fintype.card_fin,Nat.sub_add_cancel]
  simpa using card_le_univ V

end Sign

theorem sign_count (N : Fan n a b) (T : Finset (Fin n)) (x : Dye n M)
    (D : Finset (Fin M)) (hs : Separated T x D) (hc : Clean N T x D)
    (hz : ∀ i, ∑ l, N.A i l = 0)
    (w : Point n) (hw : ∀ i, lin (N.A i) w = 0 →
      Clustered T x D (rowSupport (N.A i)) ∧ TopPaired T (rowSupport (N.A i)))
    (z : (Fin n → Bool) → Point n)
    (h : ∀ s, Tie T (z s) ∧ GenericAt N T (z s) ∧ Same N.A w (z s) ∧ Ordered x D s (z s))
    (k : Fin b) :
    (univ.filter fun s => N.inner k (z s) = 0).card * 2^(keptHits (Edge N k) x D) ≤ 2^n := by
  let J := (univ.filter fun j => ∃ a b, a ≠ b ∧ Edge N k a b ∧ lower x j a ∧ lower x j b) \ D
  have witness (j : ↥J) : ∃ v u, u < v ∧ Edge N k u v ∧ lower x j.val u ∧ lower x j.val v := by
    obtain ⟨u,v,hn,he,hu,hv⟩ := (mem_filter.mp (mem_sdiff.mp j.property).1).2
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact ⟨v,u,hl,he,hu,hv⟩
    · exact ⟨u,v,hl,Sign.reverseEdge hz hn he,hv,hu⟩
  choose v u hv using witness
  have col (j : ↥J) : lower x j.val (v j) := (hv j).2.2.2
  have uniq (i j : ↥J) (e : lower x j.val (v i)) : i = j :=
    Subtype.ext (Fin.ext ((col i).symm.trans e))
  have inj : Function.Injective v := by
    intro i j e
    apply uniq
    rw [e]
    exact col j
  let V := univ.image v
  have cardV : V.card = keptHits (Edge N k) x D := by
    rw [show V = univ.image v from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    rfl
  rw [← cardV]
  apply Sign.restrictCount
  intro s hS t hT eq
  funext l
  by_cases hl : l ∈ V
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    obtain ⟨hlt,he,hu,hlow⟩ := hv j
    apply Sign.forced hs hc hz hw h (mem_sdiff.mp j.property).2 hlt he hu hlow
      (mem_filter.mp hS).2 (mem_filter.mp hT).2
    intro d hd hne
    apply eq
    intro hdV
    obtain ⟨i,_,rfl⟩ := mem_image.mp hdV
    exact hne (congrArg v (uniq i j hd))
  · exact eq l hl

end Exchange.Counting.Blocks
end
end

section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks
open Quant
variable {n a b M Q r : ℕ}

/-- For each good sampling outcome, the fixed gate graphs pay for all sign vectors. -/
theorem net_cost_budget (L : ℕ → ℕ) (hL : ∀ r, 5 ≤ r → 9*r+5 ≤ L r)
    {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {h : ℕ} (R : Fin h → Finset (Fin n)) (hR : Lists net R) :
    ∃ E : Fin b → Graph n, ∀ {M Q r : ℕ} (x : Dye n M) (y : Pick n Q),
      5 ≤ r → SharpLog.okSample R r x y →
      1 ≤ (2:ℝ)^(L r) * ∑ i, cost (E i) r x y := by
  obtain ⟨N,hN,hz,rows⟩ := diagonal net he
  refine ⟨Edge N,?_⟩
  intro M Q r x y hr h
  obtain ⟨e,D,ht,hD,hs,small,hc⟩ := prune net N R hR hz rows x y hr h
  let T := univ.image e
  obtain ⟨w,hw,hg⟩ := geometry N T x D hs hz
  choose z hz' using hg
  refine chargeSigns (Edge N) x y D (hD.trans (hL r hr)) (fun k => univ.filter fun s => N.inner k (z s) = 0)
    ?_ (sign_count N T x D hs hc hz w hw z hz')
  intro s
  haveI : NeZero (8*r+5) := ⟨by linarith⟩
  obtain ⟨k,hk,g,hg'⟩ := survive N hN hz e (z s)
    (hz' s).1 (hz' s).2.1 small (2*r) (obstruction (by ring))
  have pick (i) : chosen y (e i) := ht _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,g.trans e,fun i => ⟨pick _,pick _,hg' i⟩⟩

theorem SharpLog.net_cost_sharp {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) :
    let R := fun i => rowSupport (net.W₁ i)
    ∃ E : Fin b → Graph n, ∀ {M Q r : ℕ} (x : Dye n M) (y : Pick n Q),
      5 ≤ r → SharpLog.okSample R r x y →
      1 ≤ (2:ℝ)^(9*r+5) * ∑ i, cost (E i) r x y :=
  net_cost_budget (fun r => 9*r+5) (fun _ _ => le_rfl) net he _ (Lists.all net)

theorem net_cost_sharp {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) :
    let R := fun i => rowSupport (net.W₁ i)
    ∃ E : Fin b → Graph n, ∀ {M Q r : ℕ} (x : Dye n M) (y : Pick n Q),
      5 ≤ r → good R r x y →
      1 ≤ (2:ℝ)^(9*r+5) * ∑ i, cost (E i) r x y :=
  by
    obtain ⟨E,hE⟩ := SharpLog.net_cost_sharp net he
    refine ⟨E,?_⟩
    intro M Q r x y hr h
    exact hE x y hr ⟨h.1,by linarith [h.2.1],h.2.2⟩

end Exchange.Counting.Blocks
end
end
