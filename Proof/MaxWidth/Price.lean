import Proof.MaxWidth.Polynomial
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring

/-! # Hitting triples and the improved leading coefficient -/

section
open Finset BigOperators
open scoped Classical
namespace DeCaen
variable {α : Type} [DecidableEq α] (V : Finset α) (F : Finset (Finset α))

private def bad (S : Finset α) : Prop := ∃ e ∈ F, e ⊆ S
private noncomputable def layer (k : ℕ) :=
  (V.powersetCard k).filter (fun S => ¬ bad F S)
private noncomputable def block (S : Finset α) :=
  V.filter (fun v => bad F (insert v S))

private theorem swap (L U : Finset (Finset α)) (f : Finset α → ℤ) :
    (∑ T in U, ∑ S in L.filter (fun S => S ⊆ T), f S) =
    ∑ S in L, ((U.filter (fun T => S ⊆ T)).card : ℤ) * f S := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

private theorem below {k : ℕ} {T : Finset α} (ht : T ⊆ V) (hb : ¬bad F T) :
    (layer V F k).filter (fun S => S ⊆ T) = T.powersetCard k := by
  ext S
  simp only [layer, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.1.2⟩, fun h =>
    ⟨⟨⟨Subset.trans h.1 ht,h.2⟩,fun ⟨e,he,hsub⟩ => hb ⟨e,he,Subset.trans hsub h.1⟩⟩,h.1⟩⟩

private theorem insertInj (S : Finset α) {A : Finset α} (ha : ∀ v ∈ A, v ∉ S) :
    (A.image (fun v => insert v S)).card = A.card := by
  apply card_image_iff.mpr
  intro x hx y _ h
  change insert x S = insert y S at h
  have hh : x ∈ insert y S := h ▸ mem_insert_self x S
  exact (mem_insert.mp hh).resolve_right (ha x hx)

private theorem outside {S : Finset α} (hs : ¬bad F S) :
    block V F S ⊆ V \ S := by
  intro v hv
  obtain ⟨hv,h⟩ := mem_filter.mp hv
  exact mem_sdiff.mpr ⟨hv,fun hvs => hs (by rwa [insert_eq_of_mem hvs] at h)⟩

private theorem above {k : ℕ} {S : Finset α} (hs : S ∈ layer V F k) :
    (((layer V F (k+1)).filter (fun T => S ⊆ T)).card : ℤ) =
    (V.card : ℤ) - k - (block V F S).card := by
  obtain ⟨hs,hb⟩ := mem_filter.mp hs
  obtain ⟨hv,hk⟩ := mem_powersetCard.mp hs
  let A := (V \ S) \ block V F S
  have E : (layer V F (k+1)).filter (fun T => S ⊆ T) =
      A.image (fun v => insert v S) := by
    ext T
    constructor
    · intro h
      obtain ⟨ht,hst⟩ := mem_filter.mp h
      obtain ⟨ht,hbt⟩ := mem_filter.mp ht
      obtain ⟨htv,hkt⟩ := mem_powersetCard.mp ht
      have hn : ¬ T ⊆ S := fun h => by
        have := card_le_of_subset h
        rw [hkt,hk] at this
        exact Nat.not_succ_le_self k this
      obtain ⟨v,hvt,hvs⟩ := not_subset.mp hn
      have he : insert v S = T := eq_of_subset_of_card_le (insert_subset hvt hst)
        (by rw [card_insert_of_not_mem hvs,hkt,hk])
      exact mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨htv hvt,hvs⟩,
        fun h => hbt (he ▸ (mem_filter.mp h).2)⟩,he⟩
    · intro h
      obtain ⟨v,ha,rfl⟩ := mem_image.mp h
      obtain ⟨h,hnb⟩ := mem_sdiff.mp ha
      obtain ⟨hvv,hvs⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hvv hv,by rw [card_insert_of_not_mem hvs,hk]⟩,
        fun h => hnb (mem_filter.mpr ⟨hvv,h⟩)⟩,subset_insert _ _⟩
  rw [E,insertInj S (fun v h => (mem_sdiff.mp (mem_sdiff.mp h).1).2)]
  rw [card_sdiff (outside V F hb),Nat.cast_sub (card_le_of_subset (outside V F hb)),
    card_sdiff hv,Nat.cast_sub (card_le_of_subset hv),hk]

private theorem retain (hf : ∀ e ∈ F, e.card = 3) {k : ℕ} {T : Finset α}
    (ht : T.card = k+1) (hb : ¬bad F T) {v : α} (hv : v ∈ block V F T) :
    k-1 ≤ ((T.powersetCard k).filter (fun S => v ∈ block V F S)).card := by
  obtain ⟨hvv,e,he,hes⟩ := mem_filter.mp hv
  have hve : v ∈ e := by
    by_contra hn
    exact hb ⟨e,he,fun x hx => (mem_insert.mp (hes hx)).resolve_left
      (fun heq => hn (heq ▸ hx))⟩
  have hsub : e.erase v ⊆ T := fun x hx =>
    (mem_insert.mp (hes (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
  let A := T \ e.erase v
  have ha : A.card = k-1 := by
    rw [card_sdiff hsub,ht,card_erase_of_mem hve,hf e he]
    rfl
  have hi : (A.image (fun x => T.erase x)).card = A.card := by
    apply card_image_iff.mpr
    intro x hx y _ h
    change T.erase x = T.erase y at h
    by_contra hne
    have hh := mem_erase.mpr ⟨hne,(mem_sdiff.mp hx).1⟩
    rw [← h] at hh
    exact (mem_erase.mp hh).1 rfl
  rw [← ha,← hi]
  apply card_le_of_subset
  intro S hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hxt,hxe⟩ := mem_sdiff.mp hx
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset _ _,by
    rw [card_erase_of_mem hxt,ht,Nat.add_sub_cancel]⟩,mem_filter.mpr ⟨hvv,e,he,?_⟩⟩
  intro y hy
  by_cases hyv : y = v
  · exact mem_insert.mpr (.inl hyv)
  have hy' := mem_erase.mpr ⟨hyv,hy⟩
  exact mem_insert.mpr (.inr (mem_erase.mpr ⟨fun h => hxe (h ▸ hy'),hsub hy'⟩))

private theorem deletion (hf : ∀ e ∈ F, e.card = 3) {k : ℕ} {T : Finset α}
    (ht : T.card = k+1) (hb : ¬bad F T) :
    ((k-1 : ℕ) : ℤ) * (block V F T).card ≤
    ∑ S in T.powersetCard k, ((block V F S).card : ℤ) := by
  calc
    _ = ∑ _v in block V F T, ((k-1 : ℕ) : ℤ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ v in block V F T, ∑ S in T.powersetCard k,
        if v ∈ block V F S then (1 : ℤ) else 0 := by
      apply sum_le_sum
      intro v hv
      rw [sum_boole]
      exact Nat.cast_le.mpr (retain V F hf ht hb hv)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro S _
      rw [sum_boole]
      exact Nat.cast_le.mpr (card_le_of_subset (fun v h => (mem_filter.mp h).2))

private theorem factor {k : ℕ} (hk : 2 ≤ k) :
    (↑(k+1 : ℕ) : ℤ) * k.choose 2 = (↑(k-1 : ℕ) : ℤ) * (k+1).choose 2 := by
  have h := Nat.choose_mul (Nat.le_succ k) hk
  have a : (k+1).choose k = k+1 := by
    simp
  have b : (k+1-2).choose (k-2) = k-1 := by
    have e : k+1-2 = k-1 := rfl
    rw [e]
    exact (Nat.choose_symm (k := 1) (n := k-1) (Nat.le_sub_of_add_le hk)).trans
      (Nat.choose_one_right _)
  rw [a,b,mul_comm ((k+1).choose 2)] at h
  exact_mod_cast h

private noncomputable def score (s k : ℕ) (S : Finset α) : ℤ :=
  (s.choose 2 : ℤ) * (block V F S).card - (↑V.card - (s : ℤ)) * k.choose 2

private theorem weighted (hf : ∀ e ∈ F, e.card = 3) {s k : ℕ} (hk : 2 ≤ k)
    (ih : 0 ≤ ∑ T in layer V F (k+1), score V F s (k+1) T) :
    0 ≤ ∑ S in layer V F k, ((V.card : ℤ) - k - (block V F S).card) *
      score V F s k S := by
  have hh : 0 ≤ ((k-1 : ℕ) : ℤ) := Nat.cast_nonneg _
  apply le_trans (mul_nonneg hh ih)
  rw [mul_sum]
  refine le_trans (b := ∑ T in layer V F (k+1),
    ∑ S in (layer V F k).filter (fun S => S ⊆ T), score V F s k S) ?_ ?_
  · apply sum_le_sum
    intro T ht
    obtain ⟨ht,hb⟩ := mem_filter.mp ht
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp ht
    rw [below V F hv hb]
    have a : (k+1).choose k = k+1 := by
      simp
    simp only [score,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard,hc,a]
    have d := mul_le_mul_of_nonneg_left (deletion V F hf hc hb)
      (Nat.cast_nonneg (s.choose 2) : (0 : ℤ) ≤ _)
    linarith only [d, congrArg (fun z : ℤ => ((V.card : ℤ) - s) * z) (factor hk)]
  · rw [swap]
    apply le_of_eq
    apply sum_congr rfl
    intro S hs
    rw [above V F hs]

private theorem descend (hf : ∀ e ∈ F, e.card = 3) {s k : ℕ} (hk : 2 ≤ k)
    (hks : k < s) (hsv : s ≤ V.card)
    (ih : 0 ≤ ∑ T in layer V F (k+1), score V F s (k+1) T) :
    0 ≤ ∑ S in layer V F k, score V F s k S := by
  let H : ℤ := s.choose 2
  let M := (V.card : ℤ) - s
  let C := H * (↑V.card - (k : ℤ)) - M * k.choose 2
  have hp : 0 < H := Nat.cast_pos.mpr (Nat.choose_pos (hk.trans hks.le))
  have hm : 0 ≤ M := sub_nonneg.mpr (Nat.cast_le.mpr hsv)
  have hc : 0 < C := by
    have hl : (k.choose 2 : ℤ) ≤ H := Nat.cast_le.mpr (Nat.choose_le_choose 2 hks.le)
    have ht : (k : ℤ) < s := Nat.cast_lt.mpr hks
    have he := mul_lt_mul_of_pos_left ht hp
    have hw := mul_le_mul_of_nonneg_left hl hm
    dsimp only [C,M] at *
    linarith only [he,hw]
  apply nonneg_of_mul_nonneg_right _ hc
  rw [mul_sum]
  have hw := mul_nonneg hp.le (weighted V F hf hk ih)
  rw [mul_sum] at hw
  apply le_trans hw
  apply sum_le_sum
  intro S _
  have h := sq_nonneg (score V F s k S)
  dsimp only [C,M,H,score] at h ⊢
  linarith only [h]

private theorem total (hf : ∀ e ∈ F, e.card = 3) {s : ℕ} (hsv : s ≤ V.card)
    (hit : ∀ T ∈ V.powersetCard (s+1), bad F T)
    (k : ℕ) (hk : 2 ≤ k) (hks : k ≤ s) :
    0 ≤ ∑ S in layer V F k, score V F s k S := by
  by_cases h : k = s
  · subst k
    apply sum_nonneg
    intro S hs
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp hs
    have he : block V F S = V \ S := by
      apply Subset.antisymm (outside V F hb)
      intro v h
      obtain ⟨hvv,hvs⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨hvv,hit _ (mem_powersetCard.mpr
        ⟨insert_subset hvv hv,by rw [card_insert_of_not_mem hvs,hc]⟩)⟩
    rw [score,he,card_sdiff hv,hc,Nat.cast_sub hsv,mul_comm,sub_self]
  · have hl := lt_of_le_of_ne hks h
    exact descend V F hf hk hl hsv (total hf hsv hit (k+1) (Nat.le.step hk) hl)
termination_by total k _ _ => s-k
decreasing_by exact Nat.sub_succ_lt_self _ _ hl

private theorem pairs (hf : ∀ e ∈ F, e.card = 3) :
    layer V F 2 = V.powersetCard 2 := by
  apply filter_true_of_mem
  intro S hs
  rintro ⟨e,he,h⟩
  have hh := card_le_of_subset h
  rw [hf e he,(mem_powersetCard.mp hs).2] at hh
  exact Nat.not_succ_le_self 2 hh

private theorem cost (hf : ∀ e ∈ F, e.card = 3) :
    (∑ S in V.powersetCard 2, ((block V F S).card : ℤ)) ≤ 3 * F.card := by
  calc
    _ ≤ ∑ S in V.powersetCard 2, ((F.filter (fun T => S ⊆ T)).card : ℤ) * 1 := by
      apply sum_le_sum
      intro S hs
      rw [mul_one]
      apply Nat.cast_le.mpr
      have hb : ¬bad F S := (mem_filter.mp (show S ∈ layer V F 2 by
        rwa [pairs V F hf])).2
      rw [← insertInj S (A := block V F S) (fun v h => (mem_sdiff.mp (outside V F hb h)).2)]
      apply card_le_of_subset
      intro T ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      obtain ⟨_,e,he,h⟩ := mem_filter.mp hv
      have hv' := (mem_sdiff.mp (outside V F hb hv)).2
      have heq : e = insert v S := eq_of_subset_of_card_le h (by
        rw [hf e he,card_insert_of_not_mem hv',(mem_powersetCard.mp hs).2])
      exact mem_filter.mpr ⟨heq ▸ he,subset_insert _ _⟩
    _ ≤ _ := by
      rw [← swap (V.powersetCard 2) F (fun _ => 1)]
      have he : (3 : ℤ) * F.card = ∑ _T in F, (3 : ℤ) := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
      rw [he]
      apply sum_le_sum
      intro T ht
      rw [sum_const,nsmul_eq_mul,mul_one]
      have h : (V.powersetCard 2).filter (fun S => S ⊆ T) ⊆ T.powersetCard 2 := by
        intro S hs
        obtain ⟨hs,hs'⟩ := mem_filter.mp hs
        exact mem_powersetCard.mpr ⟨hs',(mem_powersetCard.mp hs).2⟩
      have hh := card_le_of_subset h
      rw [card_powersetCard,hf T ht] at hh
      exact_mod_cast (show _ ≤ 3 from hh)

/-- Finite de Caen bound for triples hitting all q-subsets of V. -/
theorem hitting {q : ℕ} (hq : 3 ≤ q)
    (hf : ∀ e ∈ F, e.card = 3)
    (hit : ∀ S ∈ V.powersetCard q, ∃ e ∈ F, e ⊆ S) :
    V.card.choose 2 * (V.card + 1 - q) ≤ 3 * ((q-1).choose 2) * F.card := by
  cases q with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hq)
  | succ s =>
    rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_one]
    by_cases hsv : s ≤ V.card
    · have h := total V F hf hsv hit 2 (Nat.le_refl _) (Nat.le_of_succ_le_succ hq)
      rw [pairs V F hf] at h
      simp only [score,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard,
        Nat.choose_self,Nat.cast_one,mul_one] at h
      have hh := mul_le_mul_of_nonneg_left (cost V F hf)
        (Nat.cast_nonneg (s.choose 2) : (0 : ℤ) ≤ _)
      apply (Nat.cast_le (α := ℤ)).mp
      rw [Nat.cast_mul,Nat.cast_sub hsv,Nat.cast_mul,Nat.cast_mul]
      norm_num
      linarith only [h,hh]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsv),mul_zero]
      exact Nat.zero_le _

end DeCaen
end

section
open Finset
open scoped Classical
namespace Exchange.Counting.Perm.Strong
open Quant

def Hit (n : ℕ) := ∀ (V : Finset (Fin n)) (F : Finset (Finset (Fin n))) {q : ℕ}, 3 ≤ q →
  (∀ e ∈ F, e.card = 3) →
  (∀ S ∈ V.powersetCard q, ∃ e ∈ F, e ⊆ S) →
  V.card.choose 2 * (V.card + 1 - q) ≤ 3 * ((q-1).choose 2) * F.card

theorem selectTop {n m a k : ℕ} (hit : Hit n) (w : Fin m → Fin n)
    (hw : Function.Injective w) (R : Fin a → Finset (Fin n)) (hk : 3 ≤ k)
    (h : 3*((k-1).choose 2)*(univ.filter fun i => caught w (R i)).card <
      m.choose 2 * (m+1-k)) :
    ∃ e : Fin k ↪ Fin m, ∀ i, R i ⊆ univ.image (w ∘ e) → (R i).card ≤ 2 := by
  let A := univ.filter fun i => caught w (R i)
  have ex : ∀ i : ↥A, ∃ t : Finset (Fin n), t ⊆ R i.val ∧ t.card = 3 :=
    fun i => exists_smaller_set _ _ (mem_filter.mp i.property).2.1
  choose t sub size using ex
  let F := univ.image t
  let V := univ.image w
  have hn : ¬ ∀ S ∈ V.powersetCard k, ∃ e ∈ F, e ⊆ S := by
    intro H
    have hh := hit V F hk (by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact size i) H
    rw [show V.card = m by simp [V,card_image_of_injective _ hw]] at hh
    have hf : F.card ≤ A.card := by
      exact card_image_le.trans (by simp)
    exact h.not_le (hh.trans (Nat.mul_le_mul_left _ hf))
  push_neg at hn
  obtain ⟨S,hS,avoid⟩ := hn
  obtain ⟨sv,sk⟩ := mem_powersetCard.mp hS
  have pre : ∀ x : ↥S, ∃ j, w j = x.val := by
    intro x
    obtain ⟨j,_,hj⟩ := mem_image.mp (sv x.property)
    exact ⟨j,hj⟩
  choose p hp using pre
  subst k
  let f := S.equivFin.symm
  have inj : Function.Injective p := fun x y eq => Subtype.ext
    ((hp x).symm.trans ((congrArg w eq).trans (hp y)))
  refine ⟨⟨p ∘ f,inj.comp f.injective⟩,?_⟩
  intro i hi
  by_contra! hlt
  have rs : R i ⊆ S := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hi hv)
    change w (p (f j)) ∈ S
    rw [hp]
    exact (f j).property
  have ia : i ∈ A := mem_filter.mpr ⟨mem_univ _,hlt,by
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_image.mp (sv (rs hv))
    exact ⟨j,hj⟩⟩
  exact avoid _ (mem_image.mpr ⟨⟨i,ia⟩,mem_univ _,rfl⟩) ((sub ⟨i,ia⟩).trans rs)

open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
theorem price_cover {n a b m r : ℕ} [NeZero n] {I : Type} [Fintype I]
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (hr : 0 < r) (hit : Hit n) :
    let R := fun i => rowSupport (net.W₁ i)
    ∃ E : Fin b → Fin n → Fin n → Prop, ∀ x : Slots m I ↪ Fin n,
      (∀ i, ¬ reject x (R i)) →
      3*((2*r+2).choose 2)*(univ.filter fun i => caught (x ∘ top m I) (R i)).card <
        m.choose 2 * (m+1-(2*r+3)) →
      Covers r (fun k u v => E k u v ∧ clean R x u v) x := by
  intro R
  obtain ⟨E,hE⟩ := selected_cover (m := m) (I := I) net he hr
  refine ⟨E,?_⟩
  intro x good hc
  apply hE x good
  let q := 2*r+3
  exact selectTop hit (x ∘ top m I) (x.injective.comp (top m I).injective) R
    (k := q) (by dsimp [q]; omega) hc

end Exchange.Counting.Perm.Strong
end

section
namespace Exchange.Counting.Perm.Strong

def price (r : ℕ) := 6*((2*r+2).choose 2)
def sampleSize (r u : ℕ) := 2*r+2+2*r*u*price r
def cutoff (r u : ℕ) := 2*((sampleSize r u).choose 2)*(2*r*u)

lemma cutoff_pos {r u : ℕ} (hr : 0 < r) (hu : 0 < u) : 0 < cutoff r u := by
  have h := Nat.choose_pos (show 2 ≤ sampleSize r u by unfold sampleSize; generalize 2*r*u*price r = z; omega)
  unfold cutoff
  positivity

lemma cutoff_bound (r u : ℕ) :
    3*((2*r+2).choose 2)*cutoff r u ≤
      (sampleSize r u).choose 2 * (sampleSize r u+1-(2*r+3)) := by
  rw [show sampleSize r u+1-(2*r+3) = 2*r*u*price r by unfold sampleSize; generalize 2*r*u*price r = z; omega]
  unfold cutoff price
  exact le_of_eq (by ring)

lemma cutoff_eq (r u : ℕ) :
    u*(sampleSize r u).descFactorial 3 = (u*price r+1)*cutoff r u := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
    show Nat.factorial 2 = 2 by decide,
    show sampleSize r u-2 = 2*r+2*r*u*price r by unfold sampleSize; generalize 2*r*u*price r = z; omega]
  unfold cutoff
  ring

lemma price_formula {r u : ℕ} (hr : 0 < r) (hu : 0 < u) (a t : ℝ) :
    a*((↑((sampleSize r u).descFactorial 3):ℝ)/t)/(cutoff r u:ℝ) =
    (a/u)*((↑(u*price r+2 : ℕ):ℝ)-1)/t := by
  have hd := cutoff_pos hr hu
  have he : (u:ℝ)*((sampleSize r u).descFactorial 3:ℝ) =
      (u* (price r:ℝ)+1)*(cutoff r u:ℝ) := by exact_mod_cast cutoff_eq r u
  push_cast
  by_cases ht : t = 0
  · simp [ht]
  field_simp
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul, Nat.cast_one, mul_one] at he
  linear_combination a * t * he
end Exchange.Counting.Perm.Strong
end

section
open BigOperators Finset MaxWidth MaxWidth.Frontier
open MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
namespace Exchange.Counting.Perm.Strong
open Quant

private lemma rows {X : Type} [Fintype X] {a : ℕ} (f : X → Fin a → ℝ)
    (c : ℝ) (h : ∀ i, avg (fun x => f x i) ≤ c) :
    avg (fun x => ∑ i, f x i) ≤ a*c := by
  unfold avg
  rw [sum_comm, Finset.sum_div]
  simpa [avg] using sum_le_sum (s := univ) (fun i _ => h i)

set_option maxHeartbeats 1000000 in
theorem priceFinite
    {n a b r L m d : ℕ} (hit : Hit n) (hd : 0 < d)
    (bound : 3*((2*r+2).choose 2)*d ≤ m.choose 2 * (m+1-(2*r+3))) [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hr : 0 < r)
    (hs : 32*(m+2*(L*r)) ≤ n) :
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ a*(4096*(M*(m:ℝ)^2+(m:ℝ)^4)/(n:ℝ)^4) + a*((↑(m.descFactorial 3):ℝ)/n.descFactorial 3)/(d:ℝ) +
      b*(m:ℝ)^(2*r)*(1/((L:ℝ)+1))^r/r.factorial := by
  intro M
  let I := Fin L × Fin r
  let X := Slots m I
  let w := top m I
  let R := fun i => rowSupport (net.W₁ i)
  have hc : Fintype.card I = L*r := by simp [I]
  have hi : 32*(m+2*Fintype.card I) ≤ n := by rwa [hc]
  haveI : Nonempty (X ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    simp only [X,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,hc]
    linarith only [hs])
  let A := fun x : X ↪ Fin n => ∑ i, ind (reject x (R i))
  let T := fun x : X ↪ Fin n => ∑ i, ind (caught (x ∘ w) (R i))
  obtain ⟨E,hE⟩ := price_cover (m := m) (I := I) net he hr hit
  have hp : (0:ℝ) < (d:ℝ) := by positivity
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have point : ∀ x : X ↪ Fin n, 1 ≤ A x + T x/(d:ℝ) + total r R E x/r.factorial := by
    intro x
    have ap : 0 ≤ A x := sum_nonneg fun _ _ => ind_pos _
    have tp : 0 ≤ T x/(d:ℝ) := div_nonneg (sum_nonneg fun _ _ => ind_pos _) hp.le
    have mp := div_nonneg (positive (r := r) R E x) hf.le
    by_cases h : ∀ i, ¬ reject x (R i)
    · by_cases ht : (univ.filter fun i => caught (x ∘ w) (R i)).card < d
      · have : 1 ≤ total r R E x/r.factorial := (le_div_iff hf).2 (by
          rw [one_mul]; exact lower R E x h (hE x h ((Nat.mul_lt_mul_of_pos_left ht (by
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
      _ = ind (reject x (R i)) := (if_pos hi).symm
      _ ≤ _ := single_le_sum (f := fun j => ind (reject x (R j)))
        (fun _ _ => ind_pos _) (mem_univ i)
    linarith
  have h := avg_mono (f := fun _ => 1)
    (g := fun x => A x + T x/(d:ℝ) + total r R E x/r.factorial) point
  rw [avg_const,mean_add,mean_add] at h
  have divavg (f : (X ↪ Fin n) → ℝ) (c : ℝ) :
      avg (fun x => f x/c) = avg f/c := by
    rw [avg,← Finset.sum_div,div_right_comm]; rfl
  rw [divavg T,divavg (fun x => total r R E x)] at h
  have hA := rows (fun x : X ↪ Fin n => fun i => ind (reject x (R i))) _
    (fun i => mean_bad hi (R i))
  rw [hc] at hA
  exact h.trans (add_le_add (add_le_add hA (div_le_div_of_le hp.le
    (rows (fun x : X ↪ Fin n => fun i => ind (caught (x ∘ w) (R i))) _
      (fun i => mean_top hi (R i))))) (div_le_div_of_le hf.le (mean_total R E)))
end Exchange.Counting.Perm.Strong
end

section
namespace MaxWidth
open Exchange.Counting.Perm.Strong

/-- Sufficient dimension for the explicit polynomial-width bound. -/
def priceThresholdAux (D q : ℕ) :=
  let r := D+1
  let m := sampleSize r q
  let C := q*price r+2
  let B := 4096*(r*m^2+m^4)
  let Q := 32*(m+2*r)+4*C*B+1
  Q+4*C*(6+m^(2*r)*Q^r)

set_option maxHeartbeats 1500000 in
theorem priceAux {D q n a b : ℕ} [NeZero n] (hit : Hit n) (hqpos : 0 < q) (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hb : b ≤ n^D) (hn : priceThresholdAux D q ≤ n) :
    q*n^3 ≤ (q*price (D+1)+2)*a := by
  let r := D+1
  let m := sampleSize r q
  let C := q*price r+2
  let B := 4096*(r*m^2+m^4)
  let Q := 32*(m+2*r)+4*C*B+1
  let K := m^(2*r)*Q^r
  change Q+4*C*(6+K) ≤ n at hn
  change q*n^3 ≤ C*a
  have hc : 0 < C := Nat.succ_pos _
  have hq : 0 < Q := Nat.succ_pos _
  have hQ : Q ≤ n := (Nat.le_add_right _ _).trans hn
  have both : 4*C*6+4*C*K ≤ n := by
    rw [← Nat.mul_add]
    exact (Nat.le_add_left _ _).trans hn
  have h6 : 4*C*6 ≤ n := (Nat.le_add_right _ _).trans both
  have hk : 4*C*K ≤ n := (Nat.le_add_left _ _).trans both
  have hp := NeZero.pos n
  let L := n/Q
  have hl : n ≤ Q*(L+1) := by
    rw [mul_comm]
    exact le_of_not_gt (fun h => (Nat.not_succ_le_self L) ((Nat.le_div_iff_mul_le hq).2 h.le))
  by_contra! ha
  have hprice : 0 < price r := Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  have hqc : q ≤ C := (Nat.le_mul_of_pos_right hprice).trans (Nat.le_add_right _ _)
  have ha' : a ≤ n^3 := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right a hqc).trans ha.le) hqpos
  have H := priceFinite (L := L) hit (cutoff_pos (show 0 < r from Nat.succ_pos _) hqpos) (cutoff_bound r q) net he (Nat.succ_pos _)
    (fit (Nat.le.step (Nat.le_add_right _ _)) hq hQ)
  have row := rows_cost (m := m) (r := r) hp hq hQ (Nat.div_mul_le_self n Q) ha'
  have gate := gates (m := m) hp hb hl
  have small {X Y : ℕ} (hy : 0 < Y) (h : 4*C*X ≤ Y) :
      (X:ℝ)/Y ≤ 1/(4*(C:ℝ)) := by
    rw [div_le_div_iff (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  have row' := small (X := B) hq (Nat.le.step (Nat.le_add_left _ _))
  have gate' := small (X := K) hp hk
  have castB (u v : ℕ) : (↑(4096*(u*v^2+v^4) : ℕ):ℝ) =
      4096*((u:ℝ)*v^2+(v:ℝ)^4) := by push_cast <;> rfl
  have castK (u v w : ℕ) : (↑(v^(2*u)*w^u : ℕ):ℝ) =
      (v:ℝ)^(2*u)*w^u := by push_cast <;> rfl
  rw [show (B:ℝ) = _ from castB r m] at row'
  rw [show (K:ℝ) = _ from castK r m Q] at gate'
  have eq := price_formula (r := r) (Nat.succ_pos _) hqpos a (n.descFactorial 3)
  have contra : (C:ℝ)*((a:ℝ)/q) < (n:ℝ)^3 := by
    rw [← mul_div_assoc, div_lt_iff (by positivity), mul_comm _ (q:ℝ)]
    exact_mod_cast ha
  apply impossible (by exact_mod_cast hc) (by positivity) contra (descend hc h6)
  exact H.trans (add_le_add (add_le_add (row.trans row') eq.le) (gate.trans gate'))

end MaxWidth
end

section
namespace Exchange.Counting.Perm.Strong

theorem hit_fin (n : ℕ) : Hit n :=
  fun V F _ hk hf h => DeCaen.hitting V F hk hf h

/-- Finite inequality with any admissible integer caught-row cutoff. -/
theorem finiteDeCaen {n a b r L m d : ℕ} [NeZero n] (net : MaxWidth.Network n a b)
    (he : ∀ x, net.eval x = MaxWidth.Maximum n x) (hr : 0 < r)
    (hs : 32*(m+2*(L*r)) ≤ n) (hd : 0 < d)
    (bound : 3*((2*r+2).choose 2)*d ≤ m.choose 2 * (m+1-(2*r+3))) :
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ a*(4096*(M*(m:ℝ)^2+(m:ℝ)^4)/(n:ℝ)^4) +
      a*((↑(m.descFactorial 3):ℝ)/n.descFactorial 3)/(d:ℝ) +
      b*(m:ℝ)^(2*r)*(1/((L:ℝ)+1))^r/r.factorial :=
  priceFinite (hit_fin n) hd bound net he hr hs

end Exchange.Counting.Perm.Strong
namespace MaxWidth
open Exchange.Counting.Perm.Strong

lemma priceExpansion (D : ℕ) : 6*((2*D+4).choose 2) = 12*D^2+42*D+36 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (2*D+4) 2
  rw [show Nat.factorial 2 = 2 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, show 2*D+4-1 = 2*D+3 by omega] at h
  linarith only [h]

def priceThreshold (D q : ℕ) := priceThresholdAux D (2*q)

theorem priceRational {D q n a b : ℕ} [NeZero n] (hq : 0 < q) (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hb : b ≤ n^D) (hn : priceThreshold D q ≤ n) :
    q*n^3 ≤ (q*(6*((2*D+4).choose 2))+1)*a := by
  have H := priceAux (D := D) (hit_fin n) (Nat.mul_pos (by decide : 0 < 2) hq) net he hb hn
  unfold price at H
  rw [show 2*(D+1)+2 = 2*D+4 by ring] at H
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  linarith only [H]

theorem pricePolynomial {D n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hb : b ≤ n^D) (hn : priceThreshold D 1 ≤ n) :
    n^3 ≤ (6*((2*D+4).choose 2)+1)*a := by
  simpa only [one_mul] using priceRational (q := 1) (by decide) net he hb hn
end MaxWidth
end
