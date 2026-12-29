import Proof.MaxWidth

/-! Distinct supports of zero-sum rows of the original first weight matrix.
The diagonal fan may drop some of these rows. Only the implication from
nonempty fan supports to original supports is needed for either charge. -/

-- Localize the private fan argument of MaxWidth.Crossing.
section
open MaxWidth MaxWidth.Frontier MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover
open BigOperators Finset
open scoped Classical
namespace Exchange.Counting.Perm.Strong.Density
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

noncomputable section

/-- Occurrence is independent of bias and multiplicity. -/
def rows (net : Network n a b) (R : Finset (Fin n)) : Prop :=
  ∃ i, (∑ j, net.W₁ i j) = 0 ∧ rowSupport (net.W₁ i) = R

def triples (net : Network n a b) :=
  univ.filter fun R : Finset (Fin n) => R.card = 3 ∧ rows net R

def large (net : Network n a b) :=
  univ.filter fun R : Finset (Fin n) => 4 ≤ R.card ∧ rows net R

lemma survives {net : Network n a b} {N : Fan n a b}
    (hz : ∀ i, ∑ j, N.A i j = 0) (orig : ∀ i, N.A i = net.W₁ i ∨ N.A i = 0)
    (i : Fin a) (hp : 0 < (rowSupport (N.A i)).card) : rows net (rowSupport (N.A i)) := by
  rcases orig i with h|h
  · exact ⟨i, h ▸ hz i, congrArg rowSupport h.symm⟩
  · simp [h,rowSupport] at hp

def listOf {α : Type} (H : Finset α) (j : Fin H.card) : α := (H.equivFin.symm j).val

lemma listed {α : Type} {H : Finset α} {x : α} (hx : x ∈ H) : ∃ j, listOf H j = x :=
  ⟨H.equivFin ⟨x,hx⟩,by simp [listOf]⟩

end

lemma noFour (x : Slots m J ↪ Fin n) (R : Finset (Fin n)) (good : ¬ reject x R)
    (sub : R ⊆ univ.image (x ∘ top m J)) : R.card ≤ 3 := by
  by_contra! h
  obtain ⟨f⟩ : Nonempty (Four ↪ ↥R) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Four] using h)
  have ex : ∀ i, ∃ j : Fin m, x (.inl j) = (f i).val := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp (sub (f i).property)
    exact ⟨j,hj⟩
  choose p hp using ex
  have inj : Function.Injective p := fun i j e => f.injective (Subtype.ext
    ((hp i).symm.trans ((congrArg (fun l => x (.inl l)) e).trans (hp j))))
  refine good ⟨h,?_,((p (.inl false),p (.inl true)),.inl (p (.inr false),p (.inr true))),?_,?_⟩
  · intro v hv
    obtain ⟨j,_,hj⟩ := mem_image.mp (sub hv)
    exact ⟨.inl j,hj⟩
  · rintro (u|u) (v|v) <;> cases u <;> cases v <;> simp [positions,inj.eq_iff]
  · have H (i) : x (.inl (p i)) ∈ R := by rw [hp]; exact (f i).property
    rintro (u|u) <;> cases u
    · exact H (.inl false)
    · exact H (.inl true)
    · exact H (.inr false)
    · exact H (.inr true)

theorem density_cover {n a b m r : ℕ} [NeZero n] {I : Type} [Fintype I]
    (net : Network n a b) (N : Fan n a b) (he : ∀ x, N.eval x = Maximum n x)
    (hz : ∀ i, ∑ j, N.A i j = 0) (orig : ∀ i, N.A i = net.W₁ i ∨ N.A i = 0)
    (hr : 0 < r) (hit : Hit n) :
    let R := fun i => rowSupport (N.A i)
    ∃ E : Fin b → Fin n → Fin n → Prop, ∀ x : Slots m I ↪ Fin n,
      (∀ i, ¬ reject x (R i)) →
      3*((2*r+2).choose 2)*(univ.filter fun i => caught (x ∘ top m I) (listOf (triples net) i)).card <
        m.choose 2 * (m+1-(2*r+3)) →
      Covers r (fun k u v => E k u v ∧ clean R x u v) x := by
  intro R
  refine ⟨Edge N,?_⟩
  intro x good hc
  let q := 2*r+3
  letI : NeZero q := ⟨by dsimp [q]; omega⟩
  obtain ⟨e,ht⟩ := selectTop hit (x ∘ top m I) (x.injective.comp (top m I).injective) (listOf (triples net))
    (k := q) (by dsimp [q]; omega) hc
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
    exact localSmall_of_good x e hs (fun _ _ => rfl) R i rfl (good i) j ok
  apply liftCover e x
  exact localEdges N he hz t lower hs (clean R x) hc'
    (fun u v h => clean_top R x good (e.injective.ne h))
    (by
      intro i hi
      change R i ⊆ univ.image (x ∘ top m I ∘ e) at hi
      by_contra! h
      have sub : R i ⊆ univ.image (x ∘ top m I) := by
        intro v hv
        obtain ⟨j,_,hj⟩ := mem_image.mp (hi hv)
        exact mem_image.mpr ⟨e j,mem_univ _,hj⟩
      have size := noFour x _ (good i) sub
      have mem : R i ∈ triples net := mem_filter.mpr
        ⟨mem_univ _,le_antisymm size h,survives hz orig i (by change 0 < (R i).card; omega)⟩
      obtain ⟨j,hj⟩ := listed mem
      change 2 < (R i).card at h
      rw [← hj] at hi h
      exact h.not_le (ht j hi)) r hr rfl

end Exchange.Counting.Perm.Strong.Density
end

open BigOperators Finset MaxWidth MaxWidth.Frontier
open MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
namespace Exchange.Counting.Perm.Strong.Density
open Quant

private lemma sumRows {X : Type} [Fintype X] {a : ℕ} (f : X → Fin a → ℝ)
    (c : ℝ) (h : ∀ i, avg (fun x => f x i) ≤ c) :
    avg (fun x => ∑ i, f x i) ≤ a*c := by
  unfold avg
  rw [sum_comm, Finset.sum_div]
  simpa [avg] using sum_le_sum (s := univ) (fun i _ => h i)

set_option maxHeartbeats 1000000 in
theorem densityFinite
    {n a b r L m d : ℕ} (hit : Hit n) (hd : 0 < d)
    (bound : 3*((2*r+2).choose 2)*d ≤ m.choose 2 * (m+1-(2*r+3))) [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hr : 0 < r)
    (hs : 32*(m+2*(L*r)) ≤ n) :
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ (large net).card*(4096*(M*(m:ℝ)^2+(m:ℝ)^4)/(n:ℝ)^4) + (triples net).card*((↑(m.descFactorial 3):ℝ)/n.descFactorial 3)/(d:ℝ) +
      b*(m:ℝ)^(2*r)*(1/((L:ℝ)+1))^r/r.factorial := by
  intro M
  let I := Fin L × Fin r
  let X := Slots m I
  let w := top m I
  obtain ⟨N,hN,hz,orig⟩ := diagonal net he
  let R := fun i => rowSupport (N.A i)
  let U := listOf (large net)
  let V := listOf (triples net)
  have hc : Fintype.card I = L*r := by simp [I]
  have hi : 32*(m+2*Fintype.card I) ≤ n := by rwa [hc]
  haveI : Nonempty (X ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    simp only [X,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,hc]
    linarith only [hs])
  let A := fun x : X ↪ Fin n => ∑ i, ind (reject x (U i))
  let T := fun x : X ↪ Fin n => ∑ i, ind (caught (x ∘ w) (V i))
  obtain ⟨E,hE⟩ := density_cover (m := m) (I := I) net N hN hz orig hr hit
  have hp : (0:ℝ) < (d:ℝ) := by positivity
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have point : ∀ x : X ↪ Fin n, 1 ≤ A x + T x/(d:ℝ) + total r R E x/r.factorial := by
    intro x
    have ap : 0 ≤ A x := sum_nonneg fun _ _ => ind_pos _
    have tp : 0 ≤ T x/(d:ℝ) := div_nonneg (sum_nonneg fun _ _ => ind_pos _) hp.le
    have mp := div_nonneg (positive (r := r) R E x) hf.le
    by_cases h : ∀ i, ¬ reject x (U i)
    · have good : ∀ i, ¬ reject x (R i) := by
        intro i bad
        have mem : R i ∈ large net := mem_filter.mpr
          ⟨mem_univ _,bad.1,survives hz orig i (lt_of_lt_of_le (by decide : 0 < 4) bad.1)⟩
        obtain ⟨j,hj⟩ := listed mem
        exact h j (by change reject x (listOf (large net) j); rwa [hj])
      by_cases ht : (univ.filter fun i => caught (x ∘ w) (V i)).card < d
      · have : 1 ≤ total r R E x/r.factorial := (le_div_iff hf).2 (by
          rw [one_mul]; exact lower R E x good (hE x good ((Nat.mul_lt_mul_of_pos_left ht (by
            have hz := Nat.choose_pos (show 2 ≤ 2*r+2 by omega)
            exact Nat.mul_pos (by decide) hz)).trans_le bound)))
        linarith
      have : 1 ≤ T x/(d:ℝ) := by
        rw [le_div_iff hp,one_mul]
        simp only [T,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (Nat.le_of_not_gt ht : d ≤ _)
      linarith
    push_neg at h
    obtain ⟨i,hi⟩ := h
    have : 1 ≤ A x := calc
      _ = ind (reject x (U i)) := (if_pos hi).symm
      _ ≤ _ := single_le_sum (f := fun j => ind (reject x (U j)))
        (fun _ _ => ind_pos _) (mem_univ i)
    linarith
  have h := avg_mono (f := fun _ => 1)
    (g := fun x => A x + T x/(d:ℝ) + total r R E x/r.factorial) point
  rw [avg_const,mean_add,mean_add] at h
  have divavg (f : (X ↪ Fin n) → ℝ) (c : ℝ) :
      avg (fun x => f x/c) = avg f/c := by
    rw [avg,← Finset.sum_div,div_right_comm]; rfl
  rw [divavg T,divavg (fun x => total r R E x)] at h
  have hA := sumRows (fun x : X ↪ Fin n => fun i => ind (reject x (U i))) _
    (fun i => mean_bad hi (U i))
  rw [hc] at hA
  exact h.trans (add_le_add (add_le_add hA (div_le_div_of_le hp.le
    (sumRows (fun x : X ↪ Fin n => fun i => ind (caught (x ∘ w) (V i))) _
      (fun i => mean_top hi (V i))))) (div_le_div_of_le hf.le (mean_total R E)))
end Exchange.Counting.Perm.Strong.Density
namespace MaxWidth
open Exchange.Counting.Perm.Strong Exchange.Counting.Perm.Strong.Density

private lemma gateSmall {b m r L Q C n : ℕ} (hc : 0 < C) (hq : 0 < Q)
    (hl : n ≤ Q*(L+1)) (hb : 4*C*(m^(2*r)*Q^r)*b ≤ n^r) :
    b*(m:ℝ)^(2*r)*(1/((L:ℝ)+1))^r/r.factorial ≤ 1/(4*(C:ℝ)) := by
  have hf : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  apply le_trans (div_le_self (by positivity) hf)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff (by positivity) (by positivity), one_mul]
  have h : b*m^(2*r)*(4*C)*Q^r ≤ (L+1)^r*Q^r := calc
    _ = 4*C*(m^(2*r)*Q^r)*b := by ring
    _ ≤ n^r := hb
    _ ≤ (Q*(L+1))^r := Nat.pow_le_pow_of_le_left hl _
    _ = _ := by rw [mul_comm Q, mul_pow]
  rw [mul_comm _ (Q^r), mul_comm ((L+1)^r)] at h
  exact_mod_cast Nat.le_of_mul_le_mul_left h (pow_pos hq r)

/-- Sufficient dimension for the explicit polynomial-width bound. -/
def densityThresholdAux (k D q : ℕ) :=
  let r := D+1
  let m := sampleSize r q
  let C := q*price r+2
  let B := 4096*(r*m^2+m^4)
  let Q := 32*(m+2*r)+4*C*(k*B)+1
  Q+4*C*(6+m^(2*r)*Q^r)

set_option maxHeartbeats 1500000 in
theorem densityAux {k D q n a b : ℕ} [NeZero n] (hqpos : 0 < q) (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : (large net).card ≤ k*n^3)
    (hb : b ≤ n^D) (hn : densityThresholdAux k D q ≤ n) :
    q*n^3 ≤ (q*price (D+1)+2)*(triples net).card := by
  let r := D+1
  let m := sampleSize r q
  let C := q*price r+2
  let B := 4096*(r*m^2+m^4)
  let Q := 32*(m+2*r)+4*C*(k*B)+1
  let K := m^(2*r)*Q^r
  change Q+4*C*(6+K) ≤ n at hn
  change q*n^3 ≤ C*(triples net).card
  have hc : 0 < C := Nat.succ_pos _
  have hq : 0 < Q := Nat.succ_pos _
  have hQ : Q ≤ n := (Nat.le_add_right _ _).trans hn
  have both : 4*C*6+4*C*K ≤ n := by
    rw [← Nat.mul_add]
    exact (Nat.le_add_left _ _).trans hn
  have h6 : 4*C*6 ≤ n := (Nat.le_add_right _ _).trans both
  have hp := NeZero.pos n
  let L := n/Q
  have hl : n ≤ Q*(L+1) := by
    rw [mul_comm]
    exact le_of_not_gt (fun h => (Nat.not_succ_le_self L) ((Nat.le_div_iff_mul_le hq).2 h.le))
  have hb' : 4*C*K*b ≤ n^r := by
    calc
      _ ≤ n*n^D := Nat.mul_le_mul ((Nat.le_add_left _ _).trans both) hb
      _ = _ := by rw [show r = D+1 from rfl, pow_succ, mul_comm]
  by_contra! hfail
  have H := densityFinite (L := L) (hit_fin n) (cutoff_pos (show 0 < r from Nat.succ_pos _) hqpos) (cutoff_bound r q) net he (Nat.succ_pos _)
    (fit (Nat.le.step (Nat.le_add_right _ _)) hq hQ)
  have row := rows_cost (m := m) (r := r) hp hq hQ (Nat.div_mul_le_self n Q) (le_refl (n^3))
  have gate := gateSmall (m := m) (r := r) hc hq hl hb'
  have small {X Y : ℕ} (hy : 0 < Y) (h : 4*C*X ≤ Y) :
      (X:ℝ)/Y ≤ 1/(4*(C:ℝ)) := by
    rw [div_le_div_iff (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  have row' := small (X := k*B) hq (Nat.le.step (Nat.le_add_left _ _))
  have castB (u v : ℕ) : (↑(4096*(u*v^2+v^4) : ℕ):ℝ) =
      4096*((u:ℝ)*v^2+(v:ℝ)^4) := by push_cast <;> rfl
  rw [Nat.cast_mul, show (B:ℝ) = _ from castB r m] at row'
  have rejection :
      (large net).card*(4096*((↑(L*r : ℕ):ℝ)*m^2+(m:ℝ)^4)/(n:ℝ)^4) ≤ 1/(4*(C:ℝ)) := by
    apply le_trans _ row'
    rw [mul_div_assoc (k:ℝ)]
    have hk : ((large net).card : ℝ) ≤ (k:ℝ)*↑(n^3 : ℕ) := by exact_mod_cast ha
    apply le_trans (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left row (by positivity)
  have eq := price_formula (r := r) (Nat.succ_pos _) hqpos (triples net).card (n.descFactorial 3)
  have contra : (C:ℝ)*(((triples net).card:ℝ)/q) < (n:ℝ)^3 := by
    rw [← mul_div_assoc, div_lt_iff (by positivity), mul_comm _ (q:ℝ)]
    exact_mod_cast hfail
  apply impossible (by exact_mod_cast hc) (by positivity) contra (descend hc h6)
  exact H.trans (add_le_add (add_le_add rejection eq.le) gate)

def densityThreshold (K D q : ℕ) := densityThresholdAux K D (2*q)

/-- No first width restriction. Count only distinct zero-sum supports of size ≥4. -/
theorem tripleDensityLarge {K D q n a b : ℕ} [NeZero n] (hq : 0 < q)
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (ha : (large net).card ≤ K*n^3) (hb : b ≤ n^D) (hn : densityThreshold K D q ≤ n) :
    q*n^3 ≤ (q*(12*D^2+42*D+36)+1)*(triples net).card := by
  have H := densityAux (D := D) (Nat.mul_pos (by decide : 0 < 2) hq) net he ha hb hn
  unfold price at H
  rw [show 2*(D+1)+2 = 2*D+4 by ring,priceExpansion] at H
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  linarith only [H]

open Filter Asymptotics

/-- Uniform in both widths for a subcubic envelope on the number of triples. -/
theorem superpolynomial_of_triples (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (K D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) → (large net).card ≤ K*n^3 →
      (triples net).card ≤ T n → n^D < b := by
  let C := 12*D^2+42*D+36+1
  filter_upwards [eventually_ge_atTop (densityThreshold K D 1),
    ht.bound (show 0 < 1 / (2*(C:ℝ)) by positivity)] with n hn h inst a b net he ha hs
  by_contra! hb
  have H := tripleDensityLarge (by decide : 0 < 1) net he ha hb hn
  simp only [one_mul] at H
  have lower : (n:ℝ)^3 ≤ C * (T n : ℝ) := by
    exact_mod_cast H.trans (Nat.mul_le_mul_left C hs)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (T n : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div, one_mul, le_div_iff (by positivity)] at h
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  linarith [pow_pos hp 3]

end MaxWidth
