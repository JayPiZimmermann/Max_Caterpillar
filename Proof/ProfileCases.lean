import Proof.Average
import Proof.Sizes

open Exchange.Counting.Perm.Strong.Density
open BigOperators Finset Filter Asymptotics
open scoped Classical
namespace MaxWidth

/- Uniform in the exponent and both families, with threshold depending on D. -/
set_option maxHeartbeats 600000 in
theorem supportProfileFromLaw :
    ∀ D : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ {n a b : ℕ} (net : Network n a b), SupportLaw net → m ≤ n → b ≤ m^D →
    ∀ H F, accounts net m H F →
    1 ≤ (↑((2*10000^2)*(D+1)^2 : ℕ) : ℝ) * (triples net).card / (n:ℝ)^3 +
        exposure n m H / (m:ℝ)^3 + exposure n m F := by
  intro D
  let C := 2*10000^2
  filter_upwards [tripleFromLaw 1 D,eventually_gt_atTop 0] with m hd pm n a b net law hmn hb H F h
  let c := (↑(C*(D+1)^2 : ℕ) : ℝ) / (m:ℝ)^3
  let u := 1/(m:ℝ)^3
  have hc : 0 ≤ c := by dsimp only [c,C]; positivity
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
    · have p := hd net V law e hb (by rw [one_mul]; exact (card_le_of_subset sub).trans hH)
      have ht : 1 ≤ c * (((triples net).filter (· ⊆ V)).card:ℝ) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div,le_div_iff (by positivity),one_mul]
        exact_mod_cast p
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
  have cancel (x t : ℝ) :
      x/(m:ℝ)^3 * (t * ((m:ℝ)/n)^3) = x*t/(n:ℝ)^3 := by
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_mul_eq_mul_div,
      div_mul_cancel _ (show (m:ℝ)^3 ≠ 0 by positivity)]
  rw [cancel,div_mul_eq_mul_div (1:ℝ),one_mul]

/-- A subcubic triple envelope suffices if the other terms cost at most 1/2
at any polynomial scale. The scale and both families may depend on the net. -/
theorem superpolynomial_of_profile_fromLaw (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (p d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      SupportLaw net → (triples net).card ≤ T n →
      ∀ m : ℕ, m ≤ n → n ≤ m^p → ∀ H F, accounts net m H F →
      exposure n m H / (m:ℝ)^3 + exposure n m F ≤ 1/2 → n^d < b := by
  let D := p*d
  let C := 2*10000^2
  obtain ⟨k,hkprof⟩ := eventually_atTop.1 (supportProfileFromLaw D)
  let c : ℝ := ↑(C*(D+1)^2 : ℕ)
  have hc : 0 < c := by dsimp only [c]; positivity
  filter_upwards [eventually_ge_atTop (k^p+1),ht.bound (show 0 < 1 / (4*c) by positivity)]
    with n hk h _ a b net law hs m hmn hnp H F hf hlo
  have hmk : k ≤ m := by
    by_contra! h
    exact (not_le_of_gt (show k^p < n from hk)) (hnp.trans (Nat.pow_le_pow_of_le_left h.le _))
  have pos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  by_contra! hb
  have small : b ≤ m^D := by
    dsimp only [D]
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_of_le_left hnp _)
  have bd := hkprof m hmk net law hmn small H F hf
  rw [add_assoc] at bd
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (T n:ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div,one_mul,le_div_iff (by positivity)] at h
  have low : c * (triples net).card / (n:ℝ)^3 ≤ 1/4 := by
    rw [div_le_div_iff (by positivity) (by norm_num : (0:ℝ) < 4),one_mul]
    have hh : ((triples net).card:ℝ) ≤ T n := by exact_mod_cast hs
    linarith only [h,mul_le_mul_of_nonneg_left hh hc.le]
  change 1 ≤ c * _ / _ + _ at bd
  linarith only [bd,hlo,low]

variable {p : ℕ}

/-- N_r ≤ n^(r−(r−3)/p) for all r ≥ 4, with fixed p. -/
theorem superpolynomial_by_size_fromLaw (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (hp : 0 < p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      SupportLaw net → (triples net).card ≤ T n →
      (∀ k : ℕ, 4 ≤ k → ((large net).filter fun R => R.card = k).card^p*n^(k-3) ≤ (n^k)^p) →
      n^d < b := by
  filter_upwards [superpolynomial_of_profile_fromLaw T ht (p+1) d,
    eventually_ge_atTop ((6^p)^(p+1)+1)] with n h hn _ a b net law hs hc
  obtain ⟨m,hm,hmn,hnp,hm'⟩ := Local.scale hp (show (6^p)^(p+1) < n from hn)
  apply h a b net law hs m hmn hnp (large net) ∅ (fun _ hr _ => Or.inl hr)
  have e : exposure n m ∅ = 0 := by simp [exposure]
  rw [e,add_zero]
  exact Local.costs hm hp hm' _ (fun R hr => (mem_filter.mp hr).2.1) hc

/-- Under a polynomial count n^A, check sizes only up to the degree A. -/
theorem superpolynomial_finite_sizes_fromLaw (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    {A : ℕ} (hp : 0 < p) (hA : A ≤ p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      SupportLaw net → (triples net).card ≤ T n → (large net).card ≤ n^A →
      (∀ k : ℕ, 4 ≤ k → k ≤ A →
        ((large net).filter fun R => R.card = k).card^p*n^(k-3) ≤ (n^k)^p) →
      n^d < b := by
  filter_upwards [superpolynomial_by_size_fromLaw T ht hp d] with n h _ a b net law hs ha hc
  apply h a b net law hs
  intro k hk
  by_cases e : k ≤ A
  · exact hc k hk e
  have far : A*p + (k-3) ≤ k*p := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show A+1 ≤ k by omega)
    have step := Nat.mul_le_mul_left i (show 1 ≤ p from hp)
    rw [hi]
    rw [mul_one] at step
    rw [hi] at hk
    have H := Nat.sub_add_cancel (show 3 ≤ A+1+i by omega)
    linarith only [H,hA,step]
  have lim : ((large net).filter fun R => R.card = k).card ≤ n^A :=
    (card_filter_le _ _).trans ha
  apply (Nat.mul_le_mul_right (n^(k-3)) (Nat.pow_le_pow_of_le_left lim p)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_of_le_right (NeZero.pos n) far

end MaxWidth

#check MaxWidth.supportProfileFromLaw
#print axioms MaxWidth.supportProfileFromLaw

#check MaxWidth.superpolynomial_of_profile_fromLaw
#print axioms MaxWidth.superpolynomial_of_profile_fromLaw

#check MaxWidth.superpolynomial_by_size_fromLaw
#print axioms MaxWidth.superpolynomial_by_size_fromLaw

#check MaxWidth.superpolynomial_finite_sizes_fromLaw
#print axioms MaxWidth.superpolynomial_finite_sizes_fromLaw
