import Proof.MaxWidth.Pruning
noncomputable section
namespace TwoPoint
open Finset BigOperators
variable {α : Type} [DecidableEq α] {X B D : Finset α}
def LocalOn (X B : Finset α) (f : (α → ℝ) → ℝ) : Prop :=
  ∀ z w, Function.Injective z → Function.Injective w →
    (∀ i, i ∈ X ∨ i ∈ B → z i = w i) → f z = f w

variable {k : ℕ} {f : (α → ℝ) → ℝ}
theorem Raw.localOn (hf : Raw X B k f) : LocalOn X B f := by
  induction hf with
  | base => intro z w _ _ _; rfl
  | edge hi hj _ =>
    intro z w _ _ h
    dsimp only; rw [h _ (or_iff_not_imp_left.mpr hi), h _ (or_iff_not_imp_left.mpr hj)]
  | mul _ _ ih ig => intro z w hz hw h;  dsimp only; rw [ih z w hz hw h, ig z w hz hw h]
  | mono _ _ ih => exact ih
  | congr _ h ih => intro z w hz hw e; rw [← h z hz, ← h w hw, ih z w hz hw e]

theorem Cost.localOn (hf : Cost X B k f) : LocalOn X B f := by
  induction hf with
  | raw h => exact h.localOn
  | null => intro z w _ _ _; rfl
  | leaf hi _ =>
    intro z w _ _ h
    dsimp only; rw [h _ (.inl hi), h _ (.inr (mem_singleton_self _))]
  | mul _ _ _ ih ig =>
    intro z w hz hw h
    dsimp only; rw [ih z w hz hw (fun i a => h i (a.imp_right fun b => mem_union_left _ b)),
        ig z w hz hw (fun i a => h i (a.imp_right fun b => mem_union_right _ b))]
  | mono _ _ ih => exact ih
  | congr _ h ih => intro z w hz hw e; rw [← h z hz, ← h w hw, ih z w hz hw e]
  | add _ _ ih ig => intro z w hz hw h;  dsimp only; rw [ih z w hz hw h, ig z w hz hw h]
  | smul _ _ ih => intro z w hz hw h;  dsimp only; rw [ih z w hz hw h]

structure Data (α : Type) where
  c : α → ℝ
  a : α → ℝ
  b : α → ℝ
  cinj : Function.Injective c
  an : ∀ i, a i ≠ 0
  bn : ∀ i, b i ≠ 0
  ainj : Function.Injective a
  binj : Function.Injective b
  sep : ∀ i j, a i ≠ b j

namespace Data
variable (d : Data α)
def point (X S : Finset α) (t : ℝ) (i : α) : ℝ :=
  if i ∈ X then t * d.c i else if i ∈ S then d.a i else d.b i
def wt (B S : Finset α) : ℝ :=
  ∏ i in B, if i ∈ S then d.a i else -d.b i
def test (X B : Finset α) (f : (α → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∑ S in B.powerset, d.wt B S * f (d.point X S t)

private theorem split (hd : Disjoint B D) {S T : Finset α} (hs : S ⊆ B) (ht : T ⊆ D) :
    (S ∪ T) ∩ B = S := by
  ext i
  simp only [mem_inter, mem_union]
  exact ⟨fun h => h.1.resolve_right (fun k => disjoint_left.mp hd h.2 (ht k)),
    fun h => ⟨.inl h, hs h⟩⟩

theorem test_mul {g : (α → ℝ) → ℝ} (hf : LocalOn X B f) (hg : LocalOn X D g)
    (hd : Disjoint B D) {t : ℝ} (hinj : ∀ S, Function.Injective (d.point X S t)) :
    d.test X B f t * d.test X D g t = d.test X (B ∪ D) (fun z => f z * g z) t := by
  unfold test
  rw [sum_mul_sum]
  refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    exact mem_powerset.mpr (union_subset_union hp.1 hp.2)
  · rintro ⟨S,T⟩ hp
    simp only [mem_product, mem_powerset] at hp
    have e : ∀ i ∈ B, (i ∈ S ∪ T ↔ i ∈ S) := fun i hi => by
      simpa [hi] using (show i ∈ (S ∪ T) ∩ B ↔ i ∈ S by rw [split hd hp.1 hp.2])
    have u : ∀ i ∈ D, (i ∈ S ∪ T ↔ i ∈ T) := fun i hi => by
      simpa [hi, union_comm T S] using (show i ∈ (T ∪ S) ∩ D ↔ i ∈ T by rw [split hd.symm hp.2 hp.1])
    have hw : d.wt (B ∪ D) (S ∪ T) = d.wt B S * d.wt D T := by
      unfold wt
      rw [prod_union hd]
      exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp only [e i hi])
        (prod_congr rfl fun i hi => by simp only [u i hi])
    dsimp only
    rw [hw, hf _ _ (hinj S) (hinj (S ∪ T)) (by
      intro i h; rcases h with h|h <;> [simp [point,h]; simp only [point,e i h]]),
      hg _ _ (hinj T) (hinj (S ∪ T)) (by
      intro i h; rcases h with h|h <;> [simp [point,h]; simp only [point,u i h]])]
    ring
  · rintro ⟨S,T⟩ ⟨U,V⟩ hp hq he
    simp only [mem_product, mem_powerset] at hp hq
    change S ∪ T = U ∪ V at he
    apply Prod.ext
    · exact (split hd hp.1 hp.2).symm.trans (he ▸ split hd hq.1 hq.2 : (S ∪ T) ∩ B = U)
    · rw [union_comm S T, union_comm U V] at he
      exact (split hd.symm hp.2 hp.1).symm.trans (he ▸ split hd.symm hq.2 hq.1 : (T ∪ S) ∩ D = V)
  · intro S hs
    refine ⟨(S ∩ B,S ∩ D), mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right _ _),
      mem_powerset.mpr (inter_subset_right _ _)⟩, ?_⟩
    ext i
    simp only [mem_union, mem_inter]
    exact ⟨fun h => (mem_union.mp (mem_powerset.mp hs h)).imp (And.intro h) (And.intro h),
      fun h => h.elim And.left And.left⟩
end Data
end TwoPoint

namespace TwoPoint
open Finset BigOperators Filter Topology
variable {α : Type} [DecidableEq α] {X B : Finset α}
abbrev punct : Filter ℝ := 𝓝[≠] (0 : ℝ)
theorem tn : ∀ᶠ t in punct, t ≠ 0 := self_mem_nhdsWithin
theorem tz : Tendsto (fun t : ℝ => t) punct (𝓝 0) := nhdsWithin_le_nhds

def HasLim (f : ℝ → ℝ) : Prop := ∃ a, Tendsto f punct (𝓝 a)
namespace HasLim
variable {f g : ℝ → ℝ}
theorem const (a : ℝ) : HasLim (fun _ => a) := ⟨_, tendsto_const_nhds⟩
theorem mul (hf : HasLim f) (hg : HasLim g) : HasLim (fun t => f t * g t) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,u⟩ := hg
  exact ⟨_,h.mul u⟩
theorem add (hf : HasLim f) (hg : HasLim g) : HasLim (fun t => f t + g t) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,u⟩ := hg
  exact ⟨_,h.add u⟩
theorem congr (hf : HasLim f) (h : f =ᶠ[punct] g) : HasLim g := by
  obtain ⟨_,u⟩ := hf
  exact ⟨_,u.congr' h⟩
theorem more {k m : ℕ} (h : k ≤ m) (hf : HasLim (fun t => t^k * f t)) :
    HasLim (fun t => t^m * f t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (hf.mul (show HasLim (fun t => t^n) from ⟨_,tz.pow n⟩)).congr
    (eventually_of_forall fun t => by dsimp; rw [pow_add]; ring)
end HasLim

namespace Data
variable (d : Data α)
theorem point_lim (X S : Finset α) (i : α) :
    Tendsto (fun t => d.point X S t i) punct (𝓝 (d.point X S 0 i)) := by
  by_cases h : i ∈ X
  · simp only [point, if_pos h]
    exact tz.mul tendsto_const_nhds
  · simp only [point, if_neg h]
    exact tendsto_const_nhds

theorem distinct (S : Finset α) {i j : α} (h : i ≠ j) (u : ¬(i ∈ X ∧ j ∈ X)) :
    d.point X S 0 i ≠ d.point X S 0 j := by
  unfold point
  split_ifs <;> (try simp only [zero_mul]) <;>
    first | exact (d.an _).symm | exact (d.bn _).symm | exact d.an _ | exact d.bn _
          | exact d.ainj.ne h | exact d.binj.ne h | exact d.sep _ _ | exact (d.sep _ _).symm
          | exact False.elim (u ⟨by assumption, by assumption⟩)

variable [Fintype α]
theorem injective (X : Finset α) :
    ∀ᶠ t in punct, ∀ S, Function.Injective (d.point X S t) := by
  simp only [Function.Injective, Filter.eventually_all]
  intro S i j
  by_cases h : i = j
  · exact eventually_of_forall fun _ _ => h
  by_cases u : i ∈ X ∧ j ∈ X
  · filter_upwards [tn] with t ht
    simp only [point, if_pos u.1, if_pos u.2]
    exact fun e => d.cinj (mul_left_cancel₀ ht e)
  filter_upwards [((d.point_lim X S i).sub (d.point_lim X S j)).eventually_ne
    (sub_ne_zero.mpr (d.distinct S h u))] with t ht
  exact fun e => False.elim (ht (sub_eq_zero.mpr e))

theorem raw_lim {k : ℕ} {f : (α → ℝ) → ℝ} (hf : Raw X B k f) (S : Finset α) :
    HasLim (fun t => t^k * f (d.point X S t)) := by
  induction hf with
  | base c => simpa using HasLim.const c
  | @edge i j k _ _ hk =>
    by_cases h : i = j
    · subst j; simpa using HasLim.const 0
    by_cases u : i ∈ X ∧ j ∈ X
    · apply HasLim.more (hk u.1 u.2)
      apply (HasLim.const (d.c i - d.c j)⁻¹).congr
      filter_upwards [tn] with t ht
      simp only [point, if_pos u.1, if_pos u.2, ← mul_sub, pow_one, mul_inv_rev]
      rw [mul_left_comm, mul_inv_cancel ht, mul_one]
    · apply HasLim.more (Nat.zero_le k)
      simp only [pow_zero, one_mul]
      exact ⟨_, ((d.point_lim X S i).sub (d.point_lim X S j)).inv₀
        (sub_ne_zero.mpr (d.distinct S h u))⟩
  | mul _ _ ih ig =>
    exact (ih.mul ig).congr (eventually_of_forall fun t => by dsimp; rw [pow_add]; ring)
  | mono _ h ih => exact HasLim.more h ih
  | congr _ h ih =>
    apply ih.congr
    filter_upwards [d.injective X] with t ht
    exact congrArg (_ * ·) (h _ (ht S))
end Data
end TwoPoint

/-! Evaluate at two choices for each outside coordinate and take the alternating sum. -/

namespace TwoPoint.Data
open Finset BigOperators Filter Topology
variable {α : Type} [DecidableEq α] {X B : Finset α} (d : Data α)

def delta (j : α) : ℝ := (d.a j - d.b j) / (d.a j * d.b j)

theorem leaf_limit {i j : α} (hi : i ∈ X) (hj : j ∉ X) :
    Tendsto (fun t => t⁻¹ * d.test X {j} (fun z => (z i - z j)⁻¹) t)
      punct (𝓝 (d.c i * d.delta j)) := by
  have ha := (tz.mul (tendsto_const_nhds (a := d.c i))).sub (tendsto_const_nhds (a := d.a j))
  have hb := (tz.mul (tendsto_const_nhds (a := d.c i))).sub (tendsto_const_nhds (a := d.b j))
  simp only [zero_mul, zero_sub] at ha hb
  have h := (tendsto_const_nhds (a := d.c i * (d.a j - d.b j))).div (ha.mul hb)
    (mul_ne_zero (neg_ne_zero.mpr (d.an j)) (neg_ne_zero.mpr (d.bn j)))
  rw [neg_mul_neg, mul_div_assoc] at h
  apply h.congr'
  filter_upwards [tn, ha.eventually_ne (neg_ne_zero.mpr (d.an j)),
    hb.eventually_ne (neg_ne_zero.mpr (d.bn j))] with t ht ua ub
  have ps : ({j} : Finset α).powerset = {∅,{j}} := by
    simpa using powerset_insert (∅ : Finset α) j
  rw [test, ps, sum_insert (by simp [Ne.symm (singleton_ne_empty j)])]
  simp [wt, point, hi, hj]
  field_simp [ht, ua, ub]
  ring

variable [Fintype α]
theorem cost_limit {k : ℕ} {f : (α → ℝ) → ℝ} (hf : Cost X B k f) :
    HasLim (fun t => t^k * ((t^B.card)⁻¹ * d.test X B f t)) := by
  induction hf with
  | @raw B k f hf =>
    choose a ha using d.raw_lim hf
    have h : HasLim (fun t => ∑ S in B.powerset, d.wt B S * (t^k * f (d.point X S t))) :=
      ⟨∑ S in B.powerset, d.wt B S * a S,
        tendsto_finset_sum _ (fun S _ => tendsto_const_nhds.mul (ha S))⟩
    apply h.congr
    filter_upwards [tn] with t ht
    simp only [test, mul_sum, pow_add]
    apply sum_congr rfl
    intro S _
    have hne := pow_ne_zero B.card ht
    field_simp
    ring
  | null => simpa [test] using HasLim.const 0
  | leaf hi hj =>
    simp only [pow_zero, one_mul, card_singleton, pow_one]
    exact ⟨_, d.leaf_limit hi hj⟩
  | mul hf hg hd ih ig =>
    apply (ih.mul ig).congr
    filter_upwards [d.injective X] with t ht
    rw [← d.test_mul hf.localOn hg.localOn hd ht, card_union_eq hd,
      pow_add, pow_add, mul_inv_rev]
    ring
  | mono _ h ih => exact HasLim.more h ih
  | congr _ h ih =>
    apply ih.congr
    filter_upwards [d.injective X] with t ht
    dsimp only [test]
    refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun S _ => ?_))
    rw [h _ (ht S)]
  | add _ _ ih ig =>
    apply (ih.add ig).congr
    filter_upwards with t
    simp only [test, mul_add, sum_add_distrib]
  | smul _ c ih =>
    apply ((HasLim.const c).mul ih).congr
    filter_upwards with t
    simp only [test, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem negligible {k : ℕ} {f : (α → ℝ) → ℝ} (hf : Cost X B k f) (hk : k < B.card) :
    Tendsto (d.test X B f) punct (𝓝 0) := by
  obtain ⟨a,h⟩ := d.cost_limit hf
  have u := (tz.pow (B.card-k)).mul h
  rw [zero_pow (Nat.sub_pos_of_lt hk), zero_mul] at u
  apply u.congr'
  filter_upwards [tn] with t ht
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le, ← mul_assoc,
    mul_inv_cancel (pow_ne_zero _ ht), one_mul]
end TwoPoint.Data

namespace TwoPoint
open Finset BigOperators Polynomial
theorem stars_coeff {α : Type} [DecidableEq α] (s : Finset α) (c : α → ℝ)
    (hi : Function.Injective c) (n : ℕ) (hc : s.card = n+1) :
    (∑ l in s, c l ^ n * ∏ x in s.erase l, (c l - c x)⁻¹) = 1 := by
  have hd : (X^n : Polynomial ℝ).degree < s.card := by
    rw [degree_X_pow, hc, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have h := congrArg (fun p : Polynomial ℝ => p.coeff n)
    (Lagrange.eq_interpolate (hi.injOn s) hd)
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow, if_pos rfl] at h
  refine Eq.trans (sum_congr rfl fun l hl => ?_) h.symm
  have hn := Lagrange.natDegree_basis (hi.injOn s) hl
  rw [hc, Nat.add_sub_cancel] at hn
  congr 1
  rw [← hn, ← leadingCoeff, Lagrange.basis, leadingCoeff_prod]
  simp [Lagrange.basisDivisor, leadingCoeff_mul]
end TwoPoint

namespace TwoPoint.Data
open Finset BigOperators Filter Topology
variable {α : Type} [DecidableEq α] [Fintype α] {X Y : Finset α} (d : Data α)

theorem leaves_limit {l : α} (hl : l ∈ X) (hy : ∀ j ∈ Y, j ∉ X) :
    Tendsto (fun t => (t^Y.card)⁻¹ * d.test X Y (fun z => ∏ j in Y, (z l - z j)⁻¹) t)
      punct (𝓝 (d.c l ^ Y.card * ∏ j in Y, d.delta j)) := by
  induction Y using Finset.induction_on with
  | empty => simp [test, wt]
  | @insert j Y hj ih =>
    have u := (d.leaf_limit hl (hy j (mem_insert_self _ _))).mul
      (ih fun i hi => hy i (mem_insert_of_mem hi))
    rw [card_insert_of_not_mem hj, prod_insert hj, pow_succ]
    rw [show d.c l * d.c l ^ Y.card * (d.delta j * ∏ x in Y, d.delta x) =
        d.c l * d.delta j * (d.c l ^ Y.card * ∏ x in Y, d.delta x) by ring]
    apply u.congr'
    filter_upwards [d.injective X] with t ht
    simp only [prod_insert hj, pow_succ, mul_inv_rev]
    have hloc : LocalOn X Y (fun z => ∏ i in Y, (z l - z i)⁻¹) := by
      intro z w _ _ e
      exact prod_congr rfl fun i hi => by rw [e l (.inl hl), e i (.inr hi)]
    have hm := d.test_mul (Cost.leaf hl (hy j (mem_insert_self _ _))).localOn
      hloc (disjoint_singleton_left.mpr hj) ht
    rw [show {j} ∪ Y = insert j Y by ext; simp] at hm
    rw [← hm]
    ring

theorem star_limit {l : α} (hl : l ∈ X) (hc : X.card = (Xᶜ : Finset α).card + 1) :
    Tendsto (d.test X Xᶜ (fun z => ∏ i in univ.erase l, (z l - z i)⁻¹)) punct
      (𝓝 ((d.c l ^ (Xᶜ : Finset α).card * ∏ x in X.erase l, (d.c l - d.c x)⁻¹) *
        ∏ j in Xᶜ, d.delta j)) := by
  let p := ∏ x in X.erase l, (d.c l - d.c x)⁻¹
  have h := (tendsto_const_nhds (a := p)).mul
    (d.leaves_limit hl (Y := Xᶜ) fun _ hj => mem_compl.mp hj)
  rw [← mul_assoc, mul_comm p] at h
  apply h.congr'
  filter_upwards with t
  have he : (univ.erase l : Finset α) = X.erase l ∪ Xᶜ := by
    ext i
    simp only [mem_erase, mem_univ, mem_union, mem_compl, and_true]
    by_cases hi : i ∈ X
    · simp [hi]
    · simp [hi, show i ≠ l by intro e; exact hi (e.symm ▸ hl)]
  have hd : Disjoint (X.erase l) Xᶜ :=
    disjoint_left.mpr fun _ h1 h2 => mem_compl.mp h2 (mem_erase.mp h1).2
  simp only [test, mul_sum, he, prod_union hd]
  apply sum_congr rfl
  intro S _
  have hx : (∏ x in X.erase l, (d.point X S t l - d.point X S t x)⁻¹) =
      p * (t^(Xᶜ : Finset α).card)⁻¹ := by
    have e : (X.erase l).card = (Xᶜ : Finset α).card := by
      rw [card_erase_of_mem hl, hc, Nat.add_sub_cancel]
    calc
      _ = ∏ x in X.erase l, ((d.c l - d.c x)⁻¹ * t⁻¹) := by
        apply prod_congr rfl
        intro x hx
        simp only [point, if_pos hl, if_pos (mem_erase.mp hx).2, ← mul_sub, mul_inv_rev]
      _ = _ := by rw [prod_mul_distrib, prod_const, e, inv_pow]
  rw [hx]
  ring

theorem stars_limit (hc : X.card = (Xᶜ : Finset α).card + 1) :
    Tendsto (d.test X Xᶜ (fun z => ∑ l in X, ∏ i in univ.erase l, (z l - z i)⁻¹))
      punct (𝓝 (∏ j in Xᶜ, d.delta j)) := by
  have h := tendsto_finset_sum X (fun l hl => d.star_limit hl hc)
  rw [← sum_mul, stars_coeff X d.c d.cinj _ hc, one_mul] at h
  apply h.congr'
  filter_upwards with t
  simp only [test, mul_sum]
  rw [sum_comm]
end TwoPoint.Data

namespace TwoPoint
open Finset BigOperators Filter Topology
variable {α : Type} [DecidableEq α] [Fintype α]

theorem data_exists (α : Type) [Fintype α] : Nonempty (Data α) := by
  let e := Fintype.equivFin (α × Bool)
  let v : α × Bool → ℝ := fun i => ((e i).val : ℝ) + 1
  have hv : Function.Injective v := by
    intro i j h
    apply e.injective
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) (add_right_cancel h)
  have hn : ∀ i, v i ≠ 0 := by intro i; dsimp only [v]; positivity
  have hi : ∀ b, Function.Injective (fun i : α => v (i,b)) :=
    fun b _ _ h => congrArg Prod.fst (hv h)
  exact ⟨⟨fun i => v (i,false), fun i => v (i,false), fun i => v (i,true),
    hi _, fun _ => hn _, fun _ => hn _, hi _, hi _,
    fun _ _ h => Bool.false_ne_true (congrArg Prod.snd (hv h))⟩⟩

theorem Data.delta_ne (d : Data α) (j : α) : d.delta j ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (d.sep j j)) (mul_ne_zero (d.an j) (d.bn j))

theorem not_cost_stars (X : Finset α) (hc : X.card = (Xᶜ : Finset α).card + 1)
    {k : ℕ} (hk : k < (Xᶜ : Finset α).card) :
    ¬ Cost X Xᶜ k (fun z => ∑ l in X, ∏ i in univ.erase l, (z l - z i)⁻¹) := by
  intro h
  obtain ⟨d⟩ := data_exists α
  exact (prod_ne_zero_iff.mpr (fun j _ => d.delta_ne j))
    (tendsto_nhds_unique (d.stars_limit hc) (d.negligible h hk))
end TwoPoint

namespace ShortVC.Outer
open Finset BigOperators TwoPoint
variable {α : Type} [DecidableEq α] [Fintype α]
variable {X C : Finset α} {l : α} {D : Blocks α} {f : List α → ℝ} {t : ℕ}

def first (l : α) (w : List α) : ℝ := if w.head? = some l then 1 else 0

theorem first_inv (X : Finset α) (l : α) : Invariant X ∅ l (first l) := by
  intro p q a b ha hb _
  cases p <;> simp [first,ha,hb]

theorem low (hl : l ∈ X) (h : Valid X {l} D) (hu : budget X D ≤ 1)
    (hf : Invariant X C l f) (ht : C.card ≤ t) :
    Cost X Xᶜ (t+1) (fun z => run P l f D z [l]) := by
  have he := cost_run hf hl (mem_singleton_self l) h [l]
  have e : Xᶜ \ {l} = Xᶜ := by
    ext i
    by_cases hi : i = l <;> simp [hi,hl]
  rw [e] at he
  exact he.mono (Nat.add_le_add (le_trans (card_le_of_subset (sdiff_subset _ _)) ht) hu)

theorem estimate {ι : Type} [Fintype ι] (g : ι → List α → ℝ) (hl : l ∈ X)
    (hg : ∀ i, ∃ C : Finset α, C.card ≤ t ∧ Invariant X C l (g i))
    (hc : Cancels X l (fun w => first l w - ∑ i, g i w)) :
    Cost X Xᶜ (t+1) (fun z => P z univ (fun w => first l w - ∑ i, g i w)) := by
  apply reduce rules (closed _ _) hl
  intro D hd
  have h := (reach_valid hd).1
  by_cases hu : budget X D ≤ 1
  · have hf := low hl h hu (first_inv X l) (show (∅ : Finset α).card ≤ t by simp)
    have hs : ∀ i, Cost X Xᶜ (t+1) (fun z => run P l (g i) D z [l]) := by
      intro i
      obtain ⟨C,ht,hg⟩ := hg i
      exact low hl h hu hg ht
    apply (hf.sub (Cost.sum (F := fun i z => run P l (g i) D z [l]) univ (fun i _ => hs i))).congr
    intro z _
    rw [run_sub,run_sum]
  have hi : Invariant X univ l (fun w => first l w - ∑ i, g i w) := by
    intro p q a b ha hb hn
    have same := hn (Or.inl (mem_univ a))
    dsimp only
    rw [first_inv X l p q a b ha hb (fun _ => same)]
    congr 1
    apply sum_congr rfl
    intro i _
    obtain ⟨C,_,u⟩ := hg i
    exact u p q a b ha hb (fun _ => same)
  exact (Cost.zero _ _ _).congr (fun _ hz => (over h hc hi (lt_of_not_ge hu) hz).symm)

theorem impossible (X : Finset α) (hx : X.card = (Xᶜ : Finset α).card + 1)
    (ht : t+1 < (Xᶜ : Finset α).card) (F : α → List α → ℝ)
    (hzero : ∀ w ∈ words univ, ∑ l in X, F l w = 0)
    (hc : ∀ l ∈ X, Cost X Xᶜ (t+1) (fun z => P z univ (fun w => first l w - F l w))) : False := by
  apply not_cost_stars X hx ht
  apply (Cost.sum (F := fun l z => P z univ (fun w => first l w - F l w)) X hc).congr
  intro z hz
  have eq (l : α) : P z univ (fun w => first l w - F l w) =
      (∏ i in univ.erase l, (z l - z i)⁻¹) - P z univ (F l) := by
    rw [← star z hz univ l (mem_univ l)]
    simp only [P,first,mul_sub,sum_sub_distrib]
  simp only [eq,sum_sub_distrib]
  suffices (∑ l in X, P z univ (F l)) = 0 by rw [this,sub_zero]
  unfold P
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro w hw
  rw [← Finset.mul_sum,hzero w hw,mul_zero]
end ShortVC.Outer

namespace ShortVC.Outer
open BigOperators Filter MaxWidth MaxWidth.LowerBounds.VertexCover
open scoped Topology Classical
variable {n m t : ℕ} [NeZero n] {B : BraidForm n} {F : Fin m → BraidForm n} {o : Fin m → ℝ}

theorem balance (H : Rep B F o) (X : Finset (Fin n)) (w : List (Fin n))
    (hw : w ∈ words Finset.univ) : ∑ l in X, statistic F o X l w = 0 := by
  have full : ∀ i, i ∈ w := by
    intro i
    rw [← List.mem_toFinset,(mem_words.mp hw).2]
    exact Finset.mem_univ _
  obtain ⟨L,hL⟩ := fixed H _ (complete w full) _ (top_pos w full) (flag X) _ (strict w)
  have he (d) : R F o (orderSigns w) (flag X) (height w) d = d (top w) - L d := by linarith [hL.self_of_nhds d]
  have hf : ∑ l in X, delta l = flag X := by
    ext i
    simp [Finset.sum_apply,delta,flag]
  simp only [decompose H X _ w full,he,Finset.sum_sub_distrib,← map_sum,← Finset.sum_apply,hf]
  rw [← he]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : lin (orderSigns w) (F i) (flag X) = 0 <;> simp [selected,h,slope]

theorem top_eq (l : Fin n) (w : List (Fin n)) (hw : w ≠ []) :
    delta l (top w) = first l w := by
  cases w with
  | nil => contradiction
  | cons a w => simp [delta,top,List.headD,first]

def mask (F : Fin m → BraidForm n) (C : OrderData n) (x v : Point n) (i : Fin m) :=
  lin C (F i) v ≠ 0 ∧ onSide (lin C (F i)) x v

theorem atTie (H : Rep B F o) (X : Finset (Fin n)) (l : Fin n)
    (w : List (Fin n)) (hw : ∀ i, i ∈ w) (x : Point n)
    (h : ∀ i j, pos (orderSigns w) i j → flag X i ≠ flag X j → x j < x i)
    (u : ∀ i j, pos (orderSigns w) i j → x j ≤ x i) :
    first l w - statistic F o X l w =
    rest B F o (orderSigns w) (mask F (orderSigns w) x (flag X)) (delta l) := by
  let C := orderSigns w
  let v := flag X
  let G := fun i => lin C (F i)
  let A := fun i j => pos C i j ∧ v i ≠ v j
  have e : x ∈ cone A := fun i j a => h i j a.1 a.2
  have c : Continuous (fun r : ℝ => x + r • v) := continuous_const.add (continuous_id.smul continuous_const)
  have a : ∀ᶠ r : ℝ in 𝓝 0, x + r • v ∈ cone A :=
    (c.continuousAt (x := (0:ℝ))).eventually ((cone_open A).eventually_mem (by simpa using e))
  obtain ⟨z,hz,hs⟩ := approach C _ (strict w) G x v (by
    filter_upwards [a.filter_mono nhdsWithin_le_nhds] with r hr
    intro i j p
    by_cases b : v i = v j
    · simp only [Pi.add_apply,Pi.smul_apply,b]; exact add_le_add (u i j p) (le_refl _)
    exact (hr i j ⟨p,b⟩).le)
  have hn : w ≠ [] := by rintro rfl; simpa using hw l
  rw [← top_eq l w hn,decompose H X l w hw,same H C (complete w hw) _ (top_pos w hw) _ _ _ z (strict w) hz]
  apply localRule H C (complete w hw) _ (top_pos w hw) v z hz
  intro i
  exact ⟨fun b => (hs i b).1,and_congr_right fun b => (hs i b).2.symm⟩

theorem restAffine (B : BraidForm n) (F : Fin m → BraidForm n) (o : Fin m → ℝ)
    (M : Fin m → Prop) (l : Fin n) (C : Bool → Bool → OrderData n)
    (h : ∀ i j, (C false false).sign i j =
      (C true false).sign i j + (C false true).sign i j - (C true true).sign i j) :
    rest B F o (C false false) M (delta l) = rest B F o (C true false) M (delta l) +
    rest B F o (C false true) M (delta l) - rest B F o (C true true) M (delta l) := by
  have a (D : BraidForm n) (x : Point n) : lin (C false false) D x =
      lin (C true false) D x + lin (C false true) D x - lin (C true true) D x := by
    simp only [lin_apply,h,mul_sub,mul_add,sub_mul,add_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  simp only [rest,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    a,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring
end ShortVC.Outer

/-! Cancel four orders at a triple tie, then apply the cost obstruction to the full representation. -/

namespace ShortVC.Outer
open BigOperators MaxWidth MaxWidth.LowerBounds.VertexCover
open scoped Classical
variable {n m t : ℕ} [NeZero n] {B : BraidForm n} {F : Fin m → BraidForm n} {o : Fin m → ℝ}

theorem cancel (H : Rep B F o) (X : Finset (Fin n)) (l : Fin n) (hl : l ∈ X) :
    Cancels X l (fun w => first l w - statistic F o X l w) := by
  intro a b ha hb _la lb ab p q h
  have hp (i : Fin n) (hi : i ∈ ({b,a,l} : Finset (Fin n))) : i ∉ p :=
    fun e => (h i).mp (.inl e) hi
  let L := fun e d => p ++ block l a b e d ++ q
  let C := fun e d => orderSigns (L e d)
  let f := collapse l a b
  let x := height (p ++ [l] ++ q) ∘ f
  have full (u v : Bool) (i : Fin n) : i ∈ L u v := by
    have e := h i
    cases u <;> cases v <;> simp [L,block] at e ⊢ <;> tauto
  have hv (i) : flag X (f i) = flag X i := by
    dsimp only [f,collapse]
    split
    · rename_i e
      rcases e with rfl|rfl|rfl <;> simp [flag,hl,ha,hb]
    rfl
  have cmpEq := collapse_cmp l a b p q (hp l (by simp)) (hp a (by simp)) (hp b (by simp))
  have lt (u v i j) (e : pos (C u v) i j) (ne : f i ≠ f j) : x j < x i := by
    apply strict (p ++ [l] ++ q)
    change ShortVC.Outer.cmp _ _ _ = 1
    rw [← cmpEq i j ne u v]
    exact e
  have eq (u v) (D : BraidForm n) (y : Point n) (hy : ∀ i j, f i = f j → y i = y j) :
      lin (C u v) D y = lin (C true true) D y := by
    apply dotEq
    intro i j e _
    exact hy i j (by_contra fun ne => e ((cmpEq i j ne u v).trans (cmpEq i j ne true true).symm))
  let M := mask F (C true true) x (flag X)
  have he (u v) : first l (L u v) - statistic F o X l (L u v) =
      rest B F o (C u v) M (delta l) := by
    have a1 (i j) (e : f i = f j) : flag X i = flag X j := by rw [← hv i,← hv j,e]
    have a2 (i j) (e : f i = f j) : x i = x j := congrArg (height _) e
    have em : mask F (C u v) x (flag X) = M := by
      funext i
      simp only [M,mask,onSide,eq u v _ _ a1,eq u v _ _ a2]
    rw [← em]
    apply atTie H X l _ (full u v)
    · exact fun i j e ne => lt u v i j e (mt (a1 i j) ne)
    intro i j e
    by_cases ne : f i = f j
    · exact (a2 i j ne).symm.le
    exact (lt u v i j e ne).le
  have r := restAffine B F o M l C (affine l a b lb ab p q)
  simp only [← he] at r
  simp only [L,block] at r
  unfold diff
  dsimp only
  linarith only [r]

theorem crossExclude (H : IsBraidUnitRepresentation n m (Maximum n) B F o)
    (X : Finset (Fin n)) (hc : ∀ i, ∃ C : Finset (Fin n), C.card ≤ t ∧ ∀ u v,
      (F i).graph.Adj u v → ¬ (u ∈ X ↔ v ∈ X) → u ∈ C ∨ v ∈ C)
    (hx : X.card = (Xᶜ : Finset (Fin n)).card + 1)
    (ht : t+1 < (Xᶜ : Finset (Fin n)).card) : False := by
  apply impossible X hx ht (statistic F o X) (balance H X)
  intro l hl
  apply estimate (contribution F o X l) hl _ (cancel H X l hl)
  intro i
  obtain ⟨C,hcard,h⟩ := hc i
  refine ⟨C,hcard,?_⟩
  intro p q a b ha hb z
  exact congrArg (fun r => o i * r) (crossInvariant X C l (F i) h p q a b ha hb z)
end ShortVC.Outer

/-! Choose t + 3 labels against t + 2 outside labels. The counting argument needs exactly this arity. -/

namespace Exchange
open MaxWidth MaxWidth.LowerBounds.VertexCover

theorem obstruction {m t : ℕ} [NeZero m] (h : 2*t+5 = m) :
    ∀ (k : ℕ) (S : BraidForm m) (F : Fin k → BraidForm m) (w : Fin k → ℝ),
      IsBraidUnitRepresentation m k (Maximum m) S F w →
        ∃ i, ¬(F i).HasVertexCoverAtMost t := by
  intro k shallow forms output hrep
  by_contra hn
  have hc : ∀ i, (forms i).HasVertexCoverAtMost t :=
    fun i => by_contra fun e => hn ⟨i,e⟩
  obtain ⟨X,_,hx⟩ := Finset.exists_smaller_set (Finset.univ : Finset (Fin m))
    (t+3) (by simp; linarith)
  have hy : (Xᶜ : Finset (Fin m)).card = t+2 := by
    rw [Finset.card_compl,Fintype.card_fin,hx,← h]
    exact Nat.sub_eq_of_eq_add (by ring)
  apply ShortVC.Outer.crossExclude (t := t) hrep X _ (by rw [hx,hy]) (by rw [hy]; exact Nat.lt_succ_self _)
  intro i
  obtain ⟨C,size,cover⟩ := hc i
  exact ⟨C,size,fun u v edge _ => cover u v edge⟩

end Exchange
