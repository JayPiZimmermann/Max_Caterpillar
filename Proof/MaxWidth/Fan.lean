import Proof.MaxWidth.Forms

/-! # The diagonal derivative and a matching at a top tie -/

section
open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover BigOperators Filter Topology
namespace Exchange
noncomputable section
variable {N n a b m : ℕ} {J : Type} [Fintype J]
def lin (c x : Point N) : ℝ := ∑ i, c i * x i
def unitVec (i : Fin N) : Point N := fun k => if k = i then 1 else 0

lemma lin_add_right (c x y : Point N) : lin c (x + y) = lin c x + lin c y := by
  simp only [lin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma lin_smul_right (c x : Point N) (a : ℝ) : lin c (a • x) = a * lin c x := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma lin_add_left (c c' x : Point N) : lin (c + c') x = lin c x + lin c' x := by
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma lin_smul_left (c x : Point N) (a : ℝ) : lin (a • c) x = a * lin c x := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma lin_zero_left (x : Point N) : lin 0 x = 0 := by
  simp only [lin, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

lemma lin_sum_left {ι : Type*} (s : Finset ι) (c : ι → Point N) (x : Point N) :
    lin (∑ j in s, c j) x = ∑ j in s, lin (c j) x := by
  simp only [lin, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma lin_unitVec (c : Point N) (i : Fin N) : lin c (unitVec i) = c i := by
  simp [lin, unitVec]

lemma rowSupport_subset_iff (w : Point n) (T : Finset (Fin n)) :
    rowSupport w ⊆ T ↔ ∀ i ∉ T, w i = 0 := by
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h ((mem_rowSupport w i).mpr hn))
  · intro h i hi
    by_contra hn
    exact (mem_rowSupport w i).mp hi (h i hn)

/-- Inner directional slopes at the common diagonal point. -/
structure Fan (n a b : ℕ) where
  A : Fin a → Point n
  U : Fin b → Point n
  W : Fin b → Fin a → ℝ
  base : Fin b → ℝ
  d : Fin b → ℝ

def Fan.inner (net : Fan n a b) (k : Fin b) (x : Point n) :=
  lin (net.U k) x + ∑ j, net.W k j * relu (lin (net.A j) x)
lemma generic {ι : Type} [Fintype ι] (A : ι → Point n) (P D : Point n → Prop)
    (start : ∃ x, P x)
    (step : ∀ x, P x → ∀ v, D v → ∀ᶠ t in 𝓝[>] (0 : ℝ), P (x + t • v)) :
    ∃ x, P x ∧ ∀ i, lin (A i) x = 0 → ∀ v, D v → lin (A i) v = 0 := by
  classical
  suffices ∀ S : Finset ι, ∃ x, P x ∧ ∀ i ∈ S, lin (A i) x = 0 →
      ∀ v, D v → lin (A i) v = 0 by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert i S _ ih =>
    obtain ⟨x,hx,hg⟩ := ih
    by_cases h : lin (A i) x = 0 → ∀ v, D v → lin (A i) v = 0
    · exact ⟨x,hx,fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl|hs
        · exact h
        · exact hg j hs⟩
    push_neg at h
    obtain ⟨hi,v,hv,hn⟩ := h
    have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, lin (A j) (x+t • v) = 0 → lin (A j) x = 0 := by
      apply eventually_all.mpr
      intro j
      filter_upwards [stable (lin (A j) x) (lin (A j) v)] with t ht
      rw [lin_add_right,lin_smul_right]
      intro he
      rcases lt_trichotomy (lin (A j) x) 0 with h'|h'|h'
      · exact False.elim ((ne_of_lt (ht.1 h')) he)
      · exact h'
      · exact False.elim ((ne_of_gt (ht.2 h')) he)
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,htp,htg⟩ := (pos.and ((step x hx v hv).and H)).exists
    refine ⟨_,htp,fun j hj he => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hs
    · rw [lin_add_right,lin_smul_right,hi,zero_add] at he
      exact False.elim ((mul_ne_zero ht.ne' hn) he)
    · exact hg j hs (htg j he)

def Tie (T : Finset (Fin n)) (x : Point n) : Prop :=
  (∀ i ∈ T, x i = 0) ∧ ∀ i ∉ T, x i < 0

lemma tieStep {T : Finset (Fin n)} {x v : Point n} (hx : Tie T x)
    (hv : ∀ i ∈ T, v i = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Tie T (x+t • v) := by
  have H := eventually_all.mpr (fun i => stable (x i) (v i))
  filter_upwards [H] with t ht
  exact ⟨fun i hi => by simp [hx.1 i hi,hv i hi],fun i hi => (ht i).1 (hx.2 i hi)⟩

structure Slots (T : Finset (Fin n)) (L : J → Bool → Fin n) : Prop where
  out : ∀ j b, L j b ∉ T
  inj : ∀ j b k c, L j b = L k c → j = k ∧ b = c

variable {T : Finset (Fin n)} {L : J → Bool → Fin n}

lemma Slots.ne (h : Slots T L) (j : J) : L j false ≠ L j true :=
  fun he => Bool.false_ne_true (h.inj _ _ _ _ he).2

def Block (T : Finset (Fin n)) (L : J → Bool → Fin n) (x : Point n) : Prop :=
  (∀ i ∈ T, x i = 0) ∧ ∀ j, x (L j false) = x (L j true)

lemma blockBase (A : Fin a → Point n) (h : Slots T L) :
    ∃ x, Tie T x ∧ Block T L x ∧ ∀ i, lin (A i) x = 0 →
      ∀ v, Block T L v → lin (A i) v = 0 := by
  have H := generic A (fun x => Tie T x ∧ Block T L x) (Block T L)
  simp only [← and_assoc]
  apply H
  · refine ⟨fun i => if i ∈ T then 0 else -1,⟨?_,?_⟩,?_,?_⟩
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
    · intro j; simp [h.out]
  · intro x hx v hv
    filter_upwards [tieStep hx.1 hv.1] with t ht
    exact ⟨ht,ht.1,fun j => by simp [hx.2.2 j,hv.2 j]⟩

lemma pairLin {w : Point n} {u v : Fin n} (hne : u ≠ v)
    (hs : rowSupport w = {u,v}) (hz : ∑ i, w i = 0) (x : Point n) :
    lin w x = w u * (x u - x v) := by
  have H (f : Fin n → ℝ) (hf : ∀ i, w i = 0 → f i = 0) :
      ∑ i, f i = f u + f v := by
    rw [← Finset.sum_subset (Finset.subset_univ (rowSupport w)) (f := f)
      (fun i _ hi => hf i (by simpa using hi)), hs, Finset.sum_pair hne]
  rw [H w (fun _ h => h)] at hz
  unfold lin
  rw [H _ (fun i hi => by simp [hi]),show w v = -w u by linarith]
  ring

lemma pairAtBlock (h : Slots T L) {w : Point n}
    (hc : rowSupport w ⊆ T ∪ Finset.univ.image (Function.uncurry L) →
      (rowSupport w).card ≤ 3)
    (hz : ∑ i, w i = 0)
    (hg : ∀ v, Block T L v → lin w v = 0) (j : J) (hw : w (L j false) ≠ 0) :
    rowSupport w = {L j false,L j true} := by
  classical
  have hsub : rowSupport w ⊆ T ∪ Finset.univ.image (Function.uncurry L) := by
    intro i hi
    by_contra hn
    have H (k : J) (b : Bool) : L k b ≠ i := fun e => hn (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(k,b),Finset.mem_univ _,e⟩))
    have hg' := hg (unitVec i) ⟨fun l hl => by
      have ne : l ≠ i := fun e => hn (Finset.mem_union_left _ (e ▸ hl))
      simp [unitVec,ne], fun k => by simp [unitVec,H]⟩
    rw [lin_unitVec] at hg'
    exact (mem_rowSupport w i).mp hi hg'
  have he := hg (unitVec (L j false) + unitVec (L j true)) (by
    constructor
    · intro i hi
      have H (b : Bool) : i ≠ L j b := fun e => h.out j b (e ▸ hi)
      simp [unitVec,H]
    · intro k
      by_cases hk : k = j
      · subst k; simp [unitVec,h.ne j,(h.ne j).symm]
      · have H (b c : Bool) : L k b ≠ L j c := fun e => hk (h.inj _ _ _ _ e).1
        simp [unitVec,H])
  rw [lin_add_right,lin_unitVec,lin_unitVec] at he
  have hu := (mem_rowSupport w _).mpr hw
  have hv := (mem_rowSupport w (L j true)).mpr (by intro ht; apply hw; linarith)
  have hv' := Finset.mem_erase.mpr ⟨(h.ne j).symm,hv⟩
  let S := ((rowSupport w).erase (L j false)).erase (L j true)
  have hs : S.card ≤ 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]
    have := hc hsub
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_right this 1) 1
  have sum : ∑ i in S, w i = 0 := by
    have H : ∑ i in rowSupport w, w i = 0 := by
      rw [← hz]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
    rw [← Finset.add_sum_erase _ w hu, ← Finset.add_sum_erase _ w hv'] at H
    dsimp only [S]
    linarith
  apply Finset.Subset.antisymm
  · intro i hi
    by_contra hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have hi' : i ∈ S := Finset.mem_erase.mpr ⟨hn.2,Finset.mem_erase.mpr ⟨hn.1,hi⟩⟩
    rw [Finset.sum_eq_single i (fun k hk hki => False.elim
      (hki (Finset.card_le_one.mp hs k hk i hi'))) (fun h => False.elim (h hi'))] at sum
    exact (mem_rowSupport w i).mp hi sum
  · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩

def Ordered (L : J → Bool → Fin n) (s : J → Bool) (x : Point n) : Prop :=
  ∀ j, x (L j (!(s j))) < x (L j (s j))

def Same (A : Fin a → Point n) (x y : Point n) : Prop :=
  ∀ i, (lin (A i) x < 0 → lin (A i) y < 0) ∧ (0 < lin (A i) x → 0 < lin (A i) y)

lemma keep (A : Fin a → Point n) (x v : Point n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Same A x (x+t • v) := by
  unfold Same
  apply eventually_all.mpr
  intro i
  simp only [lin_add_right,lin_smul_right]
  exact stable _ _

lemma perturb (A : Fin a → Point n) (h : Slots T L) {x : Point n} (hx : Tie T x)
    (hb : Block T L x) (s : J → Bool) :
    ∃ y, Tie T y ∧ Ordered L s y ∧ Same A x y := by
  classical
  let v : Point n := fun i => if ∃ j, L j (s j) = i then 1 else 0
  have hv : ∀ i ∈ T, v i = 0 := by
    intro i hi
    exact if_neg (by rintro ⟨j,rfl⟩; exact h.out j _ hi)
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hy,hs⟩ := (pos.and ((tieStep hx hv).and (keep A x v))).exists
  refine ⟨_,hy,?_,hs⟩
  intro j
  have h1 : v (L j (s j)) = 1 := if_pos ⟨j,rfl⟩
  have h0 : v (L j (!(s j))) = 0 := by
    apply if_neg
    rintro ⟨k,hk⟩
    obtain ⟨rfl,he⟩ := h.inj _ _ _ _ hk
    cases e : s k <;> simp [e] at he
  have eq : x (L j (!(s j))) = x (L j (s j)) := by
    cases s j
    · exact (hb.2 j).symm
    · exact hb.2 j
  simp [eq,h1,h0,ht]

lemma genericSigns {ι : Type} [Fintype ι] (A : Fin a → Point n)
    (B : ι → Point n) (h : Slots T L) {x : Point n} (hx : Tie T x)
    (hb : Block T L x) (s : J → Bool) :
    ∃ y, Tie T y ∧ Ordered L s y ∧ Same A x y ∧
      ∀ i, lin (B i) y = 0 → rowSupport (B i) ⊆ T := by
  let P := fun y => Tie T y ∧ Ordered L s y ∧ Same A x y
  have step : ∀ y, P y → ∀ v : Point n, (∀ i ∈ T, v i = 0) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), P (y+t • v) := by
    intro y hy v hv
    have H := eventually_all.mpr (fun j => stable (y (L j (!(s j))) - y (L j (s j)))
      (v (L j (!(s j))) - v (L j (s j))))
    filter_upwards [tieStep hy.1 hv,keep A y v,H] with t ht hs ho
    refine ⟨ht,?_,fun i => ⟨(hs i).1 ∘ (hy.2.2 i).1,(hs i).2 ∘ (hy.2.2 i).2⟩⟩
    intro j
    have hh := (ho j).1 (sub_neg.mpr (hy.2.1 j))
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith
  obtain ⟨y,hy,hg⟩ := generic B P _ (perturb A h hx hb s) step
  refine ⟨y,hy.1,hy.2.1,hy.2.2,fun i hi => (rowSupport_subset_iff _ _).mpr ?_⟩
  intro l hl
  rw [← lin_unitVec (B i) l]
  apply hg i hi
  intro k hk
  have ne : k ≠ l := fun e => hl (e ▸ hk)
  simp [unitVec,ne]

def weight (w : Point n) (u v : Fin n) : ℝ :=
  if rowSupport w = {u,v} then |w u| else 0

def Edge (N : Fan n a b) (k : Fin b) (u v : Fin n) : Prop :=
  (∑ i, (N.W k i / 2) * weight (N.A i) u v) ≠ 0

def piece (N : Fan n a b) (k : Fin b) (p : Fin a → Bool) : Point n :=
  N.U k + ∑ i, if p i then N.W k i • N.A i else 0

def mask (N : Fan n a b) (x : Point n) (i : Fin a) : Bool :=
  decide (0 < lin (N.A i) x)

def family (N : Fan n a b) :
    Fin a ⊕ Fin b × (Fin a → Bool) → Point n :=
  Sum.elim N.A (Function.uncurry (piece N))

lemma pieceLin (N : Fan n a b) (k : Fin b) (x : Point n) :
    lin (piece N k (mask N x)) x = N.inner k x := by
  rw [piece,lin_add_left,lin_sum_left,Fan.inner]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < lin (N.A i) x
  · simp [mask,hp,lin_smul_left,relu_of_nonneg hp.le]
  · simp [mask,hp,lin_zero_left,relu_of_nonpos (not_lt.mp hp)]

lemma pieceAt (N : Fan n a b) (k : Fin b) (x : Point n) (u : Fin n) :
    piece N k (mask N x) u = N.U k u +
      ∑ i, if 0 < lin (N.A i) x then N.W k i * N.A i u else 0 := by
  simp only [piece,Pi.add_apply,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : 0 < lin (N.A i) x <;> simp [mask,hp]

def Small (T : Finset (Fin n)) (L : J → Bool → Fin n) (w : Point n) :=
  rowSupport w ⊆ T ∪ Finset.univ.image (Function.uncurry L) → (rowSupport w).card ≤ 3

lemma jump (h : Slots T L) {w : Point n} (hc : Small T L w)
    (hz : ∑ i, w i = 0) {x y z : Point n}
    (hg : lin w x = 0 → ∀ v, Block T L v → lin w v = 0)
    (hy : (lin w x < 0 → lin w y < 0) ∧ (0 < lin w x → 0 < lin w y))
    (hz' : (lin w x < 0 → lin w z < 0) ∧ (0 < lin w x → 0 < lin w z))
    (j : J) (oy : y (L j true) < y (L j false)) (oz : z (L j false) < z (L j true))
    (c : ℝ) :
    (if 0 < lin w y then c * w (L j false) else 0) -
    (if 0 < lin w z then c * w (L j false) else 0) =
    2 * (c / 2 * weight w (L j false) (L j true)) := by
  by_cases hw : w (L j false) = 0
  · simp [weight,hw]
  by_cases hp : rowSupport w = {L j false,L j true}
  · rw [pairLin (h.ne j) hp hz y,pairLin (h.ne j) hp hz z,weight,if_pos hp]
    rcases lt_or_gt_of_ne hw with hn|hn
    · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hn (sub_pos.mpr oy)).le),
        if_pos (mul_pos_of_neg_of_neg hn (sub_neg.mpr oz)),abs_of_neg hn]
      ring
    · rw [if_pos (mul_pos hn (sub_pos.mpr oy)),
        if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hn (sub_neg.mpr oz)).le),abs_of_pos hn]
      ring
  · have hn : lin w x ≠ 0 := fun e => hp (pairAtBlock h hc hz (hg e) j hw)
    rcases lt_or_gt_of_ne hn with hn|hn
    · simp [weight,hp,not_lt.mpr (hy.1 hn).le,not_lt.mpr (hz'.1 hn).le]
    · simp [weight,hp,hy.2 hn,hz'.2 hn]

def GenericAt (N : Fan n a b) (T : Finset (Fin n)) (y : Point n) :=
  ∀ i, lin (family N i) y = 0 → rowSupport (family N i) ⊆ T

lemma matching (B : BraidForm m) (r : ℕ) (h : ¬ B.HasVertexCoverAtMost (2*r)) :
    ∃ g : Fin r × Bool ↪ Fin m, ∀ i, B.graph.Adj (g (i,false)) (g (i,true)) := by
  classical
  induction r with
  | zero =>
    exact ⟨⟨fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1⟩,fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨g,hg⟩ := ih (by
      rintro ⟨C,hC,hcov⟩
      exact h ⟨C,by omega,hcov⟩)
    let C := Finset.univ.image g
    have hc : C.card ≤ 2 * (r+1) := by
      have hh : C.card = r*2 := by
        dsimp only [C]
        rw [Finset.card_image_of_injective _ g.injective,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      rw [hh,Nat.mul_comm r]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hn : ¬ ∀ i j, B.graph.Adj i j → i ∈ C ∨ j ∈ C :=
      fun hcov => h ⟨C,hc,hcov⟩
    push_neg at hn
    obtain ⟨u,v,huv,hu,hv⟩ := hn
    let p : Bool → Fin m := fun b => if b then v else u
    have hp : Function.Injective p := by
      intro i j
      cases i <;> cases j <;> simp [p,huv.ne,huv.ne.symm]
    have dis (b : Bool) (x : Fin r × Bool) : p b ≠ g x := by
      intro he
      have mem : p b ∈ C := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he.symm⟩
      cases b
      · exact hu mem
      · exact hv mem
    let f : Fin (r+1) × Bool → Fin m := fun x =>
      Fin.cases (p x.2) (fun i => g (i,x.2)) x.1
    have hf : Function.Injective f := by
      rintro ⟨i,b⟩ ⟨j,c⟩
      induction i using Fin.cases <;> induction j using Fin.cases
      · intro he; rw [show b = c from hp he]
      · exact fun he => False.elim (dis b _ he)
      · exact fun he => False.elim (dis c _ he.symm)
      · simp [f,g.injective.eq_iff]
    refine ⟨⟨f,hf⟩,?_⟩
    intro i
    induction i using Fin.cases
    · exact huv
    · exact hg _

end
end Exchange
end

section
open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover BigOperators Filter Topology
namespace Exchange
noncomputable section
variable {N n a b m : ℕ} {J : Type} [Fintype J]
variable [NeZero N]

lemma le_Maximum (x : Point N) (i : Fin N) : x i ≤ Maximum N x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma Maximum_le_iff (x : Point N) (c : ℝ) : Maximum N x ≤ c ↔ ∀ i, x i ≤ c := by
  simp [Maximum, Finset.sup'_le_iff]

lemma exists_eq_Maximum (x : Point N) : ∃ i, Maximum N x = x i := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin N)) x
  exact ⟨i, h⟩

lemma Maximum_eq_of (x : Point N) (m : ℝ) (i : Fin N) (hi : x i = m)
    (h : ∀ k, x k ≤ m) : Maximum N x = m :=
  le_antisymm ((Maximum_le_iff x m).2 h) (hi ▸ le_Maximum x i)


lemma expand {ι : Type} [Fintype ι] (w x v : ι → ℝ) (t : ℝ) :
    (∑ i, w i * (x i + t * v i)) = (∑ i, w i * x i) + t * ∑ i, w i * v i := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def Fan.eval (P : Fan n a b) (x : Point n) :=
  ∑ k, P.d k * D (P.base k) (P.inner k x)

/-- A single diagonal point handles all biases at once. -/
theorem diagonal [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) :
    ∃ P : Fan n a b, (∀ x, P.eval x = Maximum n x) ∧
      (∀ i, ∑ j, P.A i j = 0) ∧ ∀ i, P.A i = net.W₁ i ∨ P.A i = 0 := by
  let s i := ∑ j, net.W₁ i j
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨c,hc,H⟩ := (pos.and (eventually_all.mpr fun i => stable (net.b₁ i) (s i))).exists
  let p i := net.b₁ i + c * s i
  let q k := (∑ i, net.W₂ k i * relu (p i)) + net.b₂ k
  let P : Fan n a b :=
    ⟨fun i => if p i = 0 then net.W₁ i else 0,
     fun k => ∑ i, if 0 < p i then net.W₂ k i • net.W₁ i else 0,
     net.W₂,q,net.w₃⟩
  refine ⟨P,?_,?_,fun i => by dsimp [P]; split_ifs <;> simp⟩
  · intro x
    let v i := lin (net.W₁ i) x
    have inner k : P.inner k x = ∑ i, net.W₂ k i * D (p i) (v i) := by
      unfold Fan.inner
      dsimp only [P]
      rw [lin_sum_left,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : p i = 0
      · simp [D,h,v,lin_zero_left]
      · by_cases g : 0 < p i <;>
          simp [D,h,g,v,lin_zero_left,lin_smul_left,relu_of_nonneg le_rfl]
    obtain ⟨t,ht,h₁,h₂⟩ := (pos.and ((eventually_all.mpr fun i => slope (p i) (v i)).and
      (eventually_all.mpr fun k => slope (q k) (P.inner k x)))).exists
    let z : Point n := fun _ => c
    have first i : lin (net.W₁ i) (z + t • x) + net.b₁ i = p i + t * v i := by
      rw [lin_add_right,lin_smul_right]
      simp only [z,p,s,v,lin,← Finset.sum_mul]
      ring
    have second k : (∑ i, net.W₂ k i * relu (lin (net.W₁ i) (z + t • x) + net.b₁ i)) +
        net.b₂ k = q k + t * P.inner k x := by
      simp_rw [first,h₁]
      rw [expand,inner]
      dsimp only [q]
      ring
    have base i : lin (net.W₁ i) z + net.b₁ i = p i := by
      simp only [z,p,s,lin,← Finset.sum_mul]
      ring
    have eq : net.eval (z + t • x) = net.eval z + t * P.eval x := by
      unfold Network.eval
      unfold lin at second base
      simp_rw [second,h₂,base]
      rw [expand]
      dsimp [Fan.eval,P,q]
      ring
    obtain ⟨i,hi⟩ := exists_eq_Maximum x
    have mz : Maximum n z = c := Maximum_eq_of _ _ i rfl (fun _ => le_rfl)
    have mx : Maximum n (z+t • x) = c+t*Maximum n x :=
      Maximum_eq_of _ _ i (by rw [hi]; rfl)
        (fun j => add_le_add_left (mul_le_mul_of_nonneg_left (le_Maximum x j) ht.le) c)
    rw [he,he,mz,mx] at eq
    exact mul_left_cancel₀ ht.ne' (add_left_cancel eq.symm)
  · intro i
    dsimp only [P]
    by_cases h : p i = 0
    · rw [if_pos h]
      change s i = 0
      rcases lt_trichotomy (net.b₁ i) 0 with l|l|l
      · exact False.elim ((H i).1 l |>.ne <| h)
      · dsimp only [p] at h
        rw [l,zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hc.ne'
      · exact False.elim ((H i).2 l |>.ne' <| h)
    · simp [h]

def delta (P : Fan n a b) (y v : Point n) (k : Fin b) :=
  lin (P.U k) v + ∑ i, P.W k i * D (lin (P.A i) y) (lin (P.A i) v)

lemma tangent (P : Fan n a b) (y v : Point n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P.eval (y+t • v) = P.eval y +
      t * ∑ k, P.d k * (if P.base k = 0 then D (P.inner k y) (delta P y v k)
        else if 0 < P.base k then delta P y v k else 0) := by
  filter_upwards [eventually_all.mpr fun i => slope (lin (P.A i) y) (lin (P.A i) v),
    eventually_all.mpr fun k => slope (P.inner k y) (delta P y v k)] with t h g
  have H k : P.inner k (y+t • v) = P.inner k y + t * delta P y v k := by
    unfold Fan.inner delta
    simp_rw [lin_add_right,lin_smul_right,h]
    rw [expand]
    ring
  unfold Fan.eval
  rw [← expand]
  apply Finset.sum_congr rfl
  intro k _
  rw [H]
  by_cases z : P.base k = 0
  · simp only [D,z,if_true,g]
  · by_cases l : 0 < P.base k <;> simp [D,z,l]

variable [NeZero m]
def lift (e : Fin m ↪ Fin n) (x : Point m) : Point n :=
  fun i => ∑ j, if e j = i then x j - x 0 else 0

lemma lift_apply (e : Fin m ↪ Fin n) (x : Point m) (i : Fin m) :
    lift e x (e i) = x i - x 0 := by simp [lift,e.injective.eq_iff]

lemma tied [NeZero n] (P : Fan n a b) (he : ∀ x, P.eval x = Maximum n x)
    (e : Fin m ↪ Fin n) (y : Point n) (hy : Tie (Finset.univ.image e) y) (x : Point m) :
    Maximum m x = x 0 +
      ∑ k, P.d k * (if P.base k = 0 then D (P.inner k y) (delta P y (lift e x) k)
        else if 0 < P.base k then delta P y (lift e x) k else 0) := by
  let v := lift e x
  let z := Maximum m x - x 0
  have Y i := hy.1 (e i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have Z : Maximum n y = 0 := by
    apply Maximum_eq_of _ _ (e 0) (Y 0)
    intro i
    by_cases h : i ∈ Finset.univ.image e
    · exact (hy.1 i h).le
    · exact (hy.2 i h).le
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h,g⟩ := (pos.and ((tangent P y v).and
    (eventually_all.mpr fun i => stable (y i) (v i - z)))).exists
  obtain ⟨j,hj⟩ := exists_eq_Maximum x
  have M : Maximum n (y+t • v) = t * z := by
    apply Maximum_eq_of _ _ (e j)
    · simp [Y,v,lift_apply,z,hj]
    intro i
    change y i + t * v i ≤ _
    by_cases hi : i ∈ Finset.univ.image e
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hi
      rw [Y,zero_add]
      exact mul_le_mul_of_nonneg_left (by rw [show v = lift e x from rfl,lift_apply]
                                          exact sub_le_sub_right (le_Maximum x l) _) ht.le
    · linarith [(g i).1 (hy.2 i hi)]
  rw [he,he,Z,M,zero_add] at h
  exact sub_eq_iff_eq_add'.mp (mul_left_cancel₀ ht.ne' h)
end
end Exchange
end

section
/-! Resolve each tied row supported on two coordinates into a linear term and an absolute difference. -/

open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover BigOperators Filter Topology
namespace Exchange
noncomputable section
variable {N n a b m : ℕ} {J : Type} [Fintype J]

def linear (w : Point m) : BraidForm m := ⟨w,fun _ _ => 0,fun _ _ => rfl,fun _ => rfl⟩
@[simp] lemma linear_eval (w x : Point m) : (linear w).eval x = lin w x := by
  simp [linear,BraidForm.eval,lin]

def combine {ι : Type} [Fintype ι] (w : Point m) (d : ι → ℝ)
    (F : ι → BraidForm m) : BraidForm m where
  linear := w + ∑ i, d i • (F i).linear
  coeff u v := ∑ i, d i * (F i).coeff u v
  coeff_symm u v := Finset.sum_congr rfl fun i _ => by rw [(F i).coeff_symm]
  coeff_diag u := by simp [BraidForm.coeff_diag]

lemma combine_eval {ι : Type} [Fintype ι] (w : Point m) (d : ι → ℝ)
    (F : ι → BraidForm m) (x : Point m) :
    (combine w d F).eval x = lin w x + ∑ i, d i * (F i).eval x := by
  change lin (w + ∑ i, d i • (F i).linear) x + _ = _
  rw [lin_add_left,lin_sum_left]
  simp only [combine,BraidForm.eval,lin_smul_left,lin,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc,add_assoc]
  congr 2
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [NeZero m]
def pull (e : Fin m ↪ Fin n) (w : Point n) : Point m :=
  (fun j => w (e j)) + (-(∑ j, w (e j))) • unitVec 0

lemma pull_eval (e : Fin m ↪ Fin n) (w : Point n) (x : Point m) :
    lin (pull e w) x = lin w (lift e x) := by
  rw [pull,lin_add_left,lin_smul_left]
  simp only [lin,lift,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j =>
    w i * (if e j = i then x j - x 0 else 0))]
  simp [unitVec,mul_ite,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,sub_eq_add_neg,mul_add,Finset.sum_add_distrib,Finset.sum_neg_distrib]

def atom (i j : Fin m) (h : i ≠ j) (c : ℝ) : BraidForm m where
  linear := (c/2) • (unitVec i - unitVec j)
  coeff u v := (if u = i then if v = j then |c|/2 else 0 else 0) +
    (if u = j then if v = i then |c|/2 else 0 else 0)
  coeff_symm u v := by dsimp only; split_ifs <;> simp_all
  coeff_diag u := by dsimp only; split_ifs <;> simp_all

lemma atom_eval (i j : Fin m) (h : i ≠ j) (c : ℝ) (x : Point m) :
    (atom i j h c).eval x = relu (c * (x i - x j)) := by
  simp [atom,BraidForm.eval,unitVec,add_mul,sub_mul,ite_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_sub,mul_ite,Finset.mul_sum,abs_sub_comm (x j) (x i)]
  rcases le_total 0 (c * (x i - x j)) with l|l
  · have H := abs_of_nonneg l
    rw [abs_mul] at H
    rw [← mul_sub c (x i) (x j),relu_of_nonneg l]
    linarith
  · have H := abs_of_nonpos l
    rw [abs_mul] at H
    rw [← mul_sub c (x i) (x j),relu_of_nonpos l]
    linarith

lemma row_form (e : Fin m ↪ Fin n) (y w : Point n) (hz : ∑ l, w l = 0)
    (hy : Tie (Finset.univ.image e) y)
    (hg : lin w y = 0 → rowSupport w ⊆ Finset.univ.image e)
    (hc : rowSupport w ⊆ Finset.univ.image e → (rowSupport w).card ≤ 2) :
    ∃ B : BraidForm m, (∀ x, B.eval x = D (lin w y) (lin w (lift e x))) ∧
      ∀ u v, u ≠ v → B.coeff u v = weight w (e u) (e v) / 2 := by
  by_cases h : lin w y = 0
  · have hs := hg h
    by_cases small : (rowSupport w).card ≤ 1
    · have hw : w = 0 := by
        funext i
        by_contra hn
        have hi := (mem_rowSupport w i).mpr hn
        rw [Finset.sum_eq_single i (fun j _ hji => by
          by_contra hj
          exact hji (Finset.card_le_one.mp small j ((mem_rowSupport w j).mpr hj) i hi))
          (by simp)] at hz
        exact hn hz
      subst w
      exact ⟨linear 0,by simp [D,lin_zero_left,relu],by simp [weight,linear]⟩
    obtain ⟨l,r,hlr,hr⟩ := Finset.card_eq_two.mp
      (show (rowSupport w).card = 2 from le_antisymm (hc hs) (Nat.lt_of_not_ge small))
    rw [hr] at hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs (Finset.mem_insert_self l {r}))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hs (by simp : r ∈ ({e i,r} : Finset _)))
    have ne : i ≠ j := fun he => hlr (congrArg e he)
    refine ⟨atom i j ne (w (e i)),?_,?_⟩
    · intro x
      rw [atom_eval,D,if_pos h,pairLin hlr hr hz,lift_apply,lift_apply,sub_sub_sub_cancel_right]
    intro u v huv
    by_cases hp : rowSupport w = {e u,e v}
    · have hu : e u ∈ rowSupport w := by simp [hp]
      have hv : e v ∈ rowSupport w := by simp [hp]
      simp only [hr,Finset.mem_insert,Finset.mem_singleton,e.injective.eq_iff] at hu hv
      have neg : w (e j) = -w (e i) := by
        have H := pairLin hlr hr hz (unitVec (e j))
        simpa [lin_unitVec,unitVec,hlr,ne] using H
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        simp_all only [ne_eq,not_true_eq_false,atom,weight,if_true,if_false,abs_neg,add_zero,zero_add]
    · have h₁ : u = i → v ≠ j := by rintro rfl rfl; exact hp hr
      have h₂ : u = j → v ≠ i := by rintro rfl rfl; exact hp (hr.trans (Finset.pair_comm _ _))
      rw [weight,if_neg hp]
      dsimp [atom]
      split_ifs <;> simp_all
  · refine ⟨linear (if 0 < lin w y then pull e w else 0),?_,?_⟩
    · intro x
      by_cases l : 0 < lin w y <;> simp [D,h,l,pull_eval,lin_zero_left]
    intro u v huv
    have hn : rowSupport w ≠ {e u,e v} := by
      intro hp
      apply h
      rw [pairLin (e.injective.ne huv) hp hz]
      have H i := hy.1 (e i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      simp [H]
    simp [weight,hn,linear]
end
end Exchange
end

section
open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open MaxWidth.LowerBounds.VertexCover BigOperators Filter Topology
namespace Exchange
noncomputable section
variable {N n a b m : ℕ} {J : Type} [Fintype J]
lemma surviveWith [NeZero n] [NeZero m] (N : Fan n a b)
    (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ l, N.A i l = 0)
    (e : Fin m ↪ Fin n) (y : Point n) (ht : Tie (Finset.univ.image e) y)
    (hy : GenericAt N (Finset.univ.image e) y)
    (hc : ∀ i, rowSupport (N.A i) ⊆ Finset.univ.image e → (rowSupport (N.A i)).card ≤ 2)
    (r : ℕ) (find : ∀ (S : BraidForm m) (F : Fin b → BraidForm m) (w : Fin b → ℝ),
      IsBraidUnitRepresentation m b (Maximum m) S F w →
      ∃ k, (∃ i j, (F k).graph.Adj i j) ∧ ∃ g : Fin r × Bool ↪ Fin m,
        ∀ i, (F k).graph.Adj (g (i,false)) (g (i,true))) :
    ∃ k, N.inner k y = 0 ∧ ∃ g : Fin r × Bool ↪ Fin m,
      ∀ i, Edge N k (e (g (i,false))) (e (g (i,true))) := by
  classical
  choose B hB cB using fun i => row_form e y (N.A i) (hz i) ht (hy (.inl i)) (hc i)
  let G k := combine (pull e (N.U k)) (N.W k) B
  have E k x : (G k).eval x = delta N y (lift e x) k := by
    simp only [G,combine_eval,pull_eval,hB,delta]
  let live k := N.base k = 0 ∧ N.inner k y = 0
  let F k := if live k then G k else linear 0
  let d k := if (if N.base k = 0 then 0 < N.inner k y else 0 < N.base k)
    then N.d k else 0
  let S := combine (unitVec 0) d G
  have rep : IsBraidUnitRepresentation m b (Maximum m) S F N.d := by
    constructor
    · intro k
      have zero : (F k).eval (fun _ => 1) = 0 := by
        have l : lift e (fun _ => 1) = 0 := by ext; simp [lift]
        by_cases h : live k
        · rw [show F k = G k from if_pos h,E,l]
          have Z (w : Point n) : lin w 0 = 0 := by simp [lin]
          have R (u : ℝ) : D u 0 = 0 := by simp [D,relu]
          simp [delta,Z,R]
        · simp [F,h,lin_zero_left]
      simpa [BraidForm.eval,BraidForm.IsZeroSum] using zero
    intro x
    have lin0 : lin (unitVec 0) x = x 0 := by simp [lin,unitVec]
    rw [tied N he e y ht,show S = combine (unitVec 0) d G from rfl,combine_eval,lin0,
      add_assoc,← Finset.sum_add_distrib]
    apply congrArg (x 0 + ·)
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : N.base k = 0
    · by_cases g : N.inner k y = 0
      · simp [F,d,live,h,g,BraidForm.unit,E,D]
      · by_cases p : 0 < N.inner k y <;>
          simp [F,d,live,h,g,p,BraidForm.unit,E,D,lin_zero_left,relu]
    · by_cases p : 0 < N.base k <;>
        simp [F,d,live,h,p,BraidForm.unit,E,lin_zero_left,relu]
  obtain ⟨k,⟨u,v,h⟩,g,hg⟩ := find S F N.d rep
  have hlive : live k := by
    by_contra hn
    change (F k).coeff u v ≠ 0 at h
    simp [F,hn,linear] at h
  refine ⟨k,hlive.2,g,fun i => ?_⟩
  have H := hg i
  have ne := H.ne
  change (F k).coeff _ _ ≠ 0 at H
  rw [show F k = G k from if_pos hlive] at H
  apply mt _ H
  intro h
  refine Eq.trans ?_ h
  dsimp only [G,combine]
  apply Finset.sum_congr rfl
  intro j _
  rw [cB j _ _ ne]
  ring

lemma survive [NeZero n] [NeZero m] (N : Fan n a b)
    (he : ∀ x, N.eval x = Maximum n x) (hz : ∀ i, ∑ l, N.A i l = 0)
    (e : Fin m ↪ Fin n) (y : Point n) (ht : Tie (Finset.univ.image e) y)
    (hy : GenericAt N (Finset.univ.image e) y)
    (hc : ∀ i, rowSupport (N.A i) ⊆ Finset.univ.image e → (rowSupport (N.A i)).card ≤ 2)
    (r : ℕ) (vc : VertexCoverObstruction m (2*r)) :
    ∃ k, N.inner k y = 0 ∧ ∃ g : Fin r × Bool ↪ Fin m,
      ∀ i, Edge N k (e (g (i,false))) (e (g (i,true))) := by
  apply surviveWith N he hz e y ht hy hc r
  intro S F w rep
  obtain ⟨k,hk⟩ := vc b S F w rep
  refine ⟨k,?_,matching _ r hk⟩
  by_contra hn
  exact hk ⟨∅,by simp,fun u v h => False.elim (hn ⟨u,v,h⟩)⟩

lemma rowBound {net : Network n a b} {N : Fan n a b}
    (rows : ∀ i, N.A i = net.W₁ i ∨ N.A i = 0) (T : Finset (Fin n)) (c : ℕ)
    (H : ∀ i, rowSupport (net.W₁ i) ⊆ T → (rowSupport (net.W₁ i)).card ≤ c)
    (i : Fin a) : rowSupport (N.A i) ⊆ T → (rowSupport (N.A i)).card ≤ c := by
  rcases rows i with l|l
  · rw [l]; exact H i
  · simp [l,rowSupport]

end
end Exchange
end
