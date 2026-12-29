import Proof.Local

/-! A support of size r is seen by a random m-set with probability ≤ (m/n)^r.
Combining this with local density counts large supports at different rates. -/
open Exchange.Counting.Perm.Strong.Density
open BigOperators Finset Filter Asymptotics
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n m a b : ℕ}

namespace Local
variable {α : Type} [DecidableEq α]

def cost (m : ℕ) (F : Finset (Finset α)) (V : Finset α) :=
  ∑ R in F, if R ⊆ V then ((m:ℝ)/V.card)^R.card else 0

lemma eraseOne {k : ℝ} (hk : 1 < k) (r : ℕ) (m : ℕ) :
    (k-r) * ((m:ℝ)/(k-1))^r ≤ k * ((m:ℝ)/k)^r := by
  have hp : 0 < k := by linarith
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/k by
    rw [le_div_iff hp]; linarith) r
  calc
    _ = k * (1 + r * (-1/k)) * ((m:ℝ)/(k-1))^r := by
      congr 1; field_simp; ring
    _ ≤ k * (1 + -1/k)^r * ((m:ℝ)/(k-1))^r := by
      have : 0 < k-1 := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp.le) (by positivity)
    _ = _ := by
      have : k-1 ≠ 0 := by linarith
      rw [mul_assoc,← mul_pow,show (1 + -1/k) * ((m:ℝ)/(k-1)) = m/k by field_simp; ring]

lemma eraseCost (F : Finset (Finset α)) (V : Finset α) (hV : 1 < V.card) (m : ℕ) :
    ∑ i in V, cost m F (V.erase i) ≤ V.card * cost m F V := by
  unfold cost
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro R _
  have hk : (1:ℝ) < V.card := by exact_mod_cast hV
  by_cases h : R ⊆ V
  · rw [if_pos h]
    calc
      _ = ∑ _i in V \ R, ((m:ℝ)/(V.card-1:ℝ))^R.card := by
        have eq : V \ R = V.filter (fun i => i ∉ R) := by ext; simp
        rw [eq,sum_filter]
        apply sum_congr rfl
        intro i hi
        simp only [subset_erase,h,true_and,card_erase_of_mem hi,Nat.cast_sub hV.le,Nat.cast_one]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_sdiff h,Nat.cast_sub (card_le_of_subset h)]
        exact eraseOne hk _ _
  · simp [subset_erase,h]

lemma baseCost (F : Finset (Finset α)) {V : Finset α} (e : V.card = m) (hm : 0 < m) :
    cost m F V = ((F.filter (· ⊆ V)).card:ℝ) := by
  have : (m:ℝ) ≠ 0 := by positivity
  simp only [cost,e,div_self this,one_pow,sum_boole]

/-- Lift an inequality from all m-sets by averaging a single deletion at each step. -/
lemma liftCost (T H F : Finset (Finset α)) (c u v : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : 0 < m)
    (base : ∀ V : Finset α, V.card = m → 1 ≤ c * ((T.filter (· ⊆ V)).card:ℝ) +
      u * ((H.filter (· ⊆ V)).card:ℝ) + v * ((F.filter (· ⊆ V)).card:ℝ))
    (V : Finset α) (hV : m ≤ V.card) :
    1 ≤ c * cost m T V + u * cost m H V + v * cost m F V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases eq_or_lt_of_le hV with h|h
    · rw [baseCost T h.symm hm,baseCost H h.symm hm,baseCost F h.symm hm]
      exact base _ h.symm
    have h1 : 1 < V.card := by omega
    have e : (∑ _i in V, (1:ℝ)) ≤ ∑ i in V, (c * cost m T (V.erase i) +
        u * cost m H (V.erase i) + v * cost m F (V.erase i)) :=
      sum_le_sum fun i hi => ih _ (erase_ssubset hi) (by rw [card_erase_of_mem hi]; omega)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at e
    have hp : (0:ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
    apply le_of_mul_le_mul_left _ hp
    apply e.trans
    rw [mul_add,mul_add,mul_left_comm _ c,mul_left_comm _ u,mul_left_comm _ v]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (eraseCost T V h1 m) hc)
      (mul_le_mul_of_nonneg_left (eraseCost H V h1 m) hu))
      (mul_le_mul_of_nonneg_left (eraseCost F V h1 m) hv)
end Local

/-- H pays for large supports individually. One member of F can instead account
for every large support containing it. Supports larger than m are irrelevant. -/
def accounts (net : Network n a b) (m : ℕ) (H F : Finset (Finset (Fin n))) : Prop :=
  ∀ R ∈ large net, R.card ≤ m → R ∈ H ∨ ∃ B ∈ F, B ⊆ R

def exposure (n m : ℕ) (F : Finset (Finset (Fin n))) :=
  ∑ R in F, ((m:ℝ)/n)^R.card

variable [NeZero n]

set_option maxHeartbeats 1000000 in
theorem supportProfile {D q : ℕ} (hq : 0 < q)
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (hm : 4 ≤ m) (hmn : m ≤ n) (hb : b ≤ m^D) (hn : densityThreshold 2 D q ≤ m)
    (H F : Finset (Finset (Fin n))) (h : accounts net m H F) :
    1 ≤ ((12*D^2+42*D+36:ℕ) + 1/(q:ℝ)) * (triples net).card / (n:ℝ)^3 +
        exposure n m H / (m:ℝ)^3 + exposure n m F := by
  let C := 12*D^2+42*D+36
  have pm : 0 < m := by omega
  haveI : NeZero m := ⟨pm.ne'⟩
  let c := ((C:ℝ)+1/q) / (m:ℝ)^3
  let u := 1/(m:ℝ)^3
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have base (V : Finset (Fin n)) (e : V.card = m) :
      1 ≤ c * (((triples net).filter (· ⊆ V)).card:ℝ) +
        u * ((H.filter (· ⊆ V)).card:ℝ) + 1 * ((F.filter (· ⊆ V)).card:ℝ) := by
    have ct : 0 ≤ c * (((triples net).filter (· ⊆ V)).card:ℝ) := by positivity
    have ch : 0 ≤ u * ((H.filter (· ⊆ V)).card:ℝ) := by positivity
    have cf : 0 ≤ ((F.filter (· ⊆ V)).card:ℝ) := by positivity
    by_cases hF : (F.filter (· ⊆ V)).Nonempty
    · have h1 : (1:ℝ) ≤ (F.filter (· ⊆ V)).card := by exact_mod_cast card_pos.mpr hF
      linarith
    have sub : (large net).filter (· ⊆ V) ⊆ H.filter (· ⊆ V) := by
      intro R hR
      obtain ⟨hr,hs⟩ := mem_filter.mp hR
      refine mem_filter.mpr ⟨?_,hs⟩
      rcases h R hr ((card_le_of_subset hs).trans_eq e) with hr'|⟨B,hB,hbr⟩
      · exact hr'
      exact False.elim (hF ⟨B,mem_filter.mpr ⟨hB,Subset.trans hbr hs⟩⟩)
    by_cases hH : (H.filter (· ⊆ V)).card ≤ m^3
    · let g := (Finset.equivFinOfCardEq e).symm
      let f := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
      have ef : univ.map f = V := by
        ext i
        rw [Finset.mem_map]
        constructor
        · rintro ⟨j,_,rfl⟩; exact (g j).property
        · intro hi
          exact ⟨g.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (g.apply_symm_apply ⟨i,hi⟩)⟩
      have hh : withinLabels f (large net) ≤ 1*m^3 := by
        rw [withinLabels,ef,one_mul]; exact (card_le_of_subset sub).trans hH
      have p := localTripleDensity hq net he f hm hh hb hn
      rw [withinLabels,ef] at p
      have H' : (q:ℝ)*m^3 ≤ (q*C+1:ℝ)*((triples net).filter (· ⊆ V)).card := by
        exact_mod_cast p
      have ht : 1 ≤ c * (((triples net).filter (· ⊆ V)).card:ℝ) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div,le_div_iff (by positivity),one_mul]
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by exact_mod_cast hq)
        rw [← mul_assoc,mul_add,mul_one_div,div_self (by positivity)]
        exact H'
      linarith
    · have hh : 1 ≤ u * ((H.filter (· ⊆ V)).card:ℝ) := by
        dsimp only [u]
        rw [one_div,inv_mul_eq_div,le_div_iff (by positivity),one_mul]
        exact_mod_cast (le_of_not_ge hH)
      linarith
  have bnd := Local.liftCost _ _ _ _ _ _ hc hu zero_le_one pm base univ (by simpa)
  have ex (S : Finset (Finset (Fin n))) : Local.cost m S univ = exposure n m S := by
    simp [Local.cost,exposure]
  rw [ex,ex,ex,one_mul] at bnd
  have et : exposure n m (triples net) = (triples net).card * ((m:ℝ)/n)^3 := by
    unfold exposure
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro R hr
    rw [(mem_filter.mp hr).2.1]
  rw [et] at bnd
  apply bnd.trans_eq
  dsimp only [c,u]
  change _ = ((C:ℝ)+1/q) * _ / _ + _ + _
  have cancel (x t : ℝ) :
      x/(m:ℝ)^3 * (t * ((m:ℝ)/n)^3) = x*t/(n:ℝ)^3 := by
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_mul_eq_mul_div,
      div_mul_cancel _ (show (m:ℝ)^3 ≠ 0 by positivity)]
  rw [cancel,div_mul_eq_mul_div (1:ℝ),one_mul]

/-- A subcubic triple envelope suffices if the other terms cost at most 1/2
at any polynomial scale. The scale and both families may depend on the net. -/
theorem superpolynomial_of_profile (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (p d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) → (triples net).card ≤ T n →
      ∀ m : ℕ, m ≤ n → n ≤ m^p → ∀ H F, accounts net m H F →
      exposure n m H / (m:ℝ)^3 + exposure n m F ≤ 1/2 → n^d < b := by
  let D := p*d
  let k := max 4 (densityThreshold 2 D 1)
  let c : ℝ := ((12*D^2 + 42*D + 36:ℕ):ℝ) + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  filter_upwards [eventually_ge_atTop (k^p+1),ht.bound (show 0 < 1 / (4*c) by positivity)]
    with n hk h _ a b net he hs m hmn hnp H F hf hlo
  have hmk : k ≤ m := by
    by_contra! h
    exact (not_le_of_gt (show k^p < n from hk)) (hnp.trans (Nat.pow_le_pow_of_le_left h.le _))
  have pos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  by_contra! hb
  have small : b ≤ m^D := by
    dsimp only [D]
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_of_le_left hnp _)
  have bd := supportProfile (by decide : 0 < 1) net he ((le_max_left _ _).trans hmk)
    hmn small ((le_max_right _ _).trans hmk) H F hf
  rw [Nat.cast_one,div_one,add_assoc] at bd
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (T n:ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div,one_mul,le_div_iff (by positivity)] at h
  have low : c * (triples net).card / (n:ℝ)^3 ≤ 1/4 := by
    rw [div_le_div_iff (by positivity) (by norm_num : (0:ℝ) < 4),one_mul]
    have hh : ((triples net).card:ℝ) ≤ T n := by exact_mod_cast hs
    linarith only [h,mul_le_mul_of_nonneg_left hh hc.le]
  change 1 ≤ c * _ / _ + _ at bd
  linarith only [bd,hlo,low]

end MaxWidth
#print axioms MaxWidth.supportProfile
#print axioms MaxWidth.superpolynomial_of_profile
