import Proof.Supports

/-! Any polynomial-sized set of labels must itself have many zero-sum triples,
unless it already has many distinct larger supports. No global width cap. -/
open Exchange Exchange.Counting.Perm.Strong.Density
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n m a b : ℕ} [NeZero n] [NeZero m]

namespace Local
def pull (P : Fin n → Point m) (w : Point n) : Point m := fun j => ∑ i, w i * P i j

def Convex (f : Fin m ↪ Fin n) (P : Fin n → Point m) : Prop :=
  (∀ j, P (f j) = unitVec j) ∧ (∀ i, ∑ j, P i j = 1) ∧
  ∀ i ∉ univ.map f, ∀ j, 0 < P i j

/-- Perturb one outside coordinate at a time, keeping all earlier nonzeros. -/
lemma choose (f : Fin m ↪ Fin n) (hm : 4 ≤ m) (A : Fin a → Point n) :
    ∃ P, Convex f P ∧ ∀ l, rowSupport (pull P (A l)) ≠ univ →
      rowSupport (A l) ⊆ univ.map f := by
  let U := univ.map f
  have keep (j) : f j ∈ U := mem_map.mpr ⟨j,mem_univ _,rfl⟩
  have aux (S : Finset (Fin a × Fin m)) : ∃ P, Convex f P ∧
      ∀ p ∈ S, pull P (A p.1) p.2 = 0 → rowSupport (A p.1) ⊆ U := by
    induction S using Finset.induction_on with
    | empty =>
      let P := fun i j => if i ∈ U then (if i = f j then (1:ℝ) else 0) else (m:ℝ)⁻¹
      have fix (j) : P (f j) = unitVec j := by
        ext k
        simp [P,keep,f.injective.eq_iff,unitVec,eq_comm]
      refine ⟨P,⟨fix,?_,fun i hi j => by
        simp only [P,if_neg (show i ∉ U from hi)]; positivity⟩,by simp⟩
      intro i
      by_cases h : i ∈ U
      · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
        simp [fix,unitVec]
      · have : (m:ℝ) ≠ 0 := by positivity
        simp only [P,if_neg h]
        simp [this]
    | @insert p S _ ih =>
      obtain ⟨P,hP,h⟩ := ih
      by_cases ok : pull P (A p.1) p.2 = 0 → rowSupport (A p.1) ⊆ U
      · exact ⟨P,hP,fun z hz => by
          rcases mem_insert.mp hz with rfl|hs
          · exact ok
          · exact h z hs⟩
      push_neg at ok
      obtain ⟨hz,hn⟩ := ok
      obtain ⟨i,hi,hu⟩ := Finset.not_subset.mp hn
      haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨k,hk⟩ := exists_ne p.2
      let v := unitVec p.2 - unitVec k
      let Q := fun (t : ℝ) r j => P r j + t * (if r = i then v j else 0)
      have eq (t : ℝ) (w : Point n) j : pull (Q t) w j = pull P w j + t * (w i * v j) := by
        simp only [pull,Q,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
        ring
      have old := eventually_all.mpr fun z : Fin a × Fin m =>
        stable (pull P (A z.1) z.2) (A z.1 i * v z.2)
      have pos := eventually_all.mpr fun j => stable (P i j) (v j)
      obtain ⟨t,ht,htp,hto⟩ := (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
        self_mem_nhdsWithin).and (pos.and old) |>.exists
      refine ⟨Q t,⟨?_,?_,?_⟩,?_⟩
      · intro j
        have ne : f j ≠ i := fun e => hu (e ▸ keep j)
        simp [Q,ne,hP.1]
      · intro r
        simp [Q,sum_add_distrib,← mul_sum,sum_ite_irrel,v,unitVec,sum_sub_distrib,hP.2.1]
      · intro r hr j
        by_cases e : r = i
        · subst r
          simpa [Q] using (htp j).2 (hP.2.2 i hu j)
        · simpa [Q,e] using hP.2.2 r hr j
      · intro z hZ h0
        rw [eq] at h0
        rcases mem_insert.mp hZ with rfl|hs
        · exact False.elim ((mul_ne_zero ht.ne' (mul_ne_zero ((mem_rowSupport _ _).mp hi)
            (show v z.2 ≠ 0 by simp [v,unitVec,hk.symm]))) (by rwa [hz,zero_add] at h0))
        · apply h z hs
          rcases lt_trichotomy (pull P (A z.1) z.2) 0 with l|l|l
          · exact False.elim (((hto z).1 l).ne h0)
          · exact l
          · exact False.elim (((hto z).2 l).ne' h0)
  obtain ⟨P,hP,h⟩ := aux univ
  refine ⟨P,hP,fun l hl => ?_⟩
  by_contra hn
  exact hl (eq_univ_of_forall (fun j => (mem_rowSupport _ _).mpr
    (fun e => hn (h (l,j) (mem_univ _) e))))

def restrictTo (net : Network n a b) (P : Fin n → Point m) : Network m a b :=
  { net with W₁ := pull P ∘ net.W₁ }

lemma exactOn (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    {f : Fin m ↪ Fin n} {P : Fin n → Point m} (hp : Convex f P) (x : Point m) :
    (restrictTo net P).eval x = Maximum m x := by
  let y := fun i => lin (P i) x
  have keep (j) : y (f j) = x j := by simp [y,hp.1,lin,unitVec]
  have dot (w : Point n) : (∑ j, pull P w j * x j) = ∑ i, w i * y i := by
    simp only [pull,y,lin,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have same : (restrictTo net P).eval x = net.eval y := by
    simp only [Network.eval,restrictTo,Function.comp_apply,dot]
  rw [same,he]
  refine le_antisymm ((Maximum_le_iff _ _).mpr ?_) ((Maximum_le_iff _ _).mpr ?_)
  · intro i
    by_cases h : i ∈ univ.map f
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      rw [keep]; exact le_Maximum x j
    calc
      y i ≤ ∑ j, P i j * Maximum m x :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_Maximum x j) (hp.2.2 i h j).le
      _ = Maximum m x := by rw [← sum_mul,hp.2.1,one_mul]
  · intro j
    rw [← keep j]
    exact le_Maximum y _

lemma inside {f : Fin m ↪ Fin n} {P : Fin n → Point m} (hp : Convex f P)
    {w : Point n} (hw : rowSupport w ⊆ univ.map f) :
    (rowSupport (pull P w)).map f = rowSupport w ∧
    ∑ j, pull P w j = ∑ i, w i := by
  have zero := (rowSupport_subset_iff _ _).mp hw
  have eq (j) : pull P w j = w (f j) := by
    unfold pull
    rw [← sum_subset (subset_univ (univ.map f)) (fun i _ h => by rw [zero i h,zero_mul]),
      sum_map]
    simp [hp.1,unitVec]
  constructor
  · ext i
    rw [Finset.mem_map,mem_rowSupport]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rwa [mem_rowSupport,eq] at hj
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (hw ((mem_rowSupport _ _).mpr hi))
      exact ⟨j,by rwa [mem_rowSupport,eq],rfl⟩
  · simp only [eq]
    rw [← sum_map univ f w]
    exact sum_subset (subset_univ _) fun i _ h => zero i h

end Local

/-- Count a support only when it lies entirely among the selected labels. -/
def withinLabels (f : Fin m ↪ Fin n) (S : Finset (Finset (Fin n))) :=
  (S.filter fun R => R ⊆ univ.map f).card

/-- All rows using even one omitted input can be charged to a single support. -/
theorem restrict_supports (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (f : Fin m ↪ Fin n) (hm : 4 ≤ m) :
    ∃ net' : Network m a b, (∀ x, net'.eval x = Maximum m x) ∧
      (triples net').card ≤ withinLabels f (triples net) ∧
      (large net').card ≤ withinLabels f (large net) + 1 := by
  obtain ⟨P,hp,h⟩ := Local.choose f hm net.W₁
  let net' := Local.restrictTo net P
  let F : Finset (Fin m) ↪ Finset (Fin n) := ⟨Finset.map f,map_injective f⟩
  have rel (R) (hr : rows net' R) (hne : R ≠ univ) :
      rows net (F R) ∧ F R ⊆ univ.map f := by
    obtain ⟨i,hi,rfl⟩ := hr
    have H := h i hne
    obtain ⟨e,s⟩ := Local.inside hp H
    change F (rowSupport (net'.W₁ i)) = rowSupport (net.W₁ i) at e
    rw [e]
    exact ⟨⟨i,s.symm.trans hi,rfl⟩,H⟩
  have size (R) : (F R).card = R.card := card_map f
  refine ⟨net',Local.exactOn net he hp,?_,?_⟩
  · rw [← card_map F]
    apply card_le_of_subset
    intro S hS
    obtain ⟨R,hR,rfl⟩ := Finset.mem_map.mp hS
    obtain ⟨c,hr⟩ := (mem_filter.mp hR).2
    have ne : R ≠ univ := by
      rintro rfl
      rw [card_univ,Fintype.card_fin] at c
      omega
    obtain ⟨a,b⟩ := rel _ hr ne
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(size R).trans c,a⟩,b⟩
  · rw [← card_map F]
    apply le_trans _ (card_insert_le (F univ) _)
    apply card_le_of_subset
    intro S hS
    obtain ⟨R,hR,rfl⟩ := Finset.mem_map.mp hS
    by_cases ne : R = univ
    · rw [ne]; exact mem_insert_self _ _
    obtain ⟨c,hr⟩ := (mem_filter.mp hR).2
    obtain ⟨a,b⟩ := rel _ hr ne
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,c.trans_eq (size R).symm,a⟩,b⟩)

theorem localTripleDensity {K D q : ℕ} (hq : 0 < q)
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (f : Fin m ↪ Fin n) (hm : 4 ≤ m) (hh : withinLabels f (large net) ≤ K*m^3)
    (hb : b ≤ m^D) (hn : densityThreshold (K+1) D q ≤ m) :
    q*m^3 ≤ (q*(12*D^2+42*D+36)+1)*withinLabels f (triples net) := by
  obtain ⟨net',he',ht',hh'⟩ := restrict_supports net he f hm
  have hh'' : (large net').card ≤ (K+1)*m^3 := by
    rw [add_mul,one_mul]
    exact hh'.trans (Nat.add_le_add hh (pow_pos (NeZero.pos m) 3))
  exact (tripleDensityLarge hq net' he' hh'' hb hn).trans (Nat.mul_le_mul_left _ ht')

/-- The selected m coordinates can be as few as n^(1/p) for any fixed p.
The ambient widths and support counts outside these coordinates are arbitrary. -/
theorem superpolynomial_on_subset (T : ℕ → ℕ)
    (ht : (fun m => (T m : ℝ)) =o[atTop] (fun m => (m : ℝ)^3)) (K p d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (n : ℕ) [NeZero n] (a b : ℕ)
      (net : Network n a b) (f : Fin m ↪ Fin n), n ≤ m^p →
      (∀ x, net.eval x = Maximum n x) → withinLabels f (large net) ≤ K*m^3 →
      withinLabels f (triples net) ≤ T m → n^d < b := by
  filter_upwards [eventually_ge_atTop 4,superpolynomial_of_triples T ht (K+1) (p*d)]
    with m hm h _ n _ a b net f hp he hh hs
  obtain ⟨net',he',ht',hh'⟩ := restrict_supports net he f hm
  apply lt_of_le_of_lt (Nat.pow_le_pow_of_le_left hp d)
  rw [← pow_mul]
  apply h a b net' he' _ (ht'.trans hs)
  rw [add_mul,one_mul]
  exact hh'.trans (Nat.add_le_add hh (pow_pos (NeZero.pos m) 3))

end MaxWidth
#print axioms MaxWidth.restrict_supports
#print axioms MaxWidth.localTripleDensity
#print axioms MaxWidth.superpolynomial_on_subset
