import Proof.Profile

/-! A power saving at each support size suffices. -/
open Exchange.Counting.Perm.Strong.Density
open BigOperators Finset Filter Asymptotics
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n m a b p : ℕ}

namespace Local
lemma scale (hp : 0 < p) (hn : (6^p)^(p+1) < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ n ≤ m^(p+1) ∧ (3*m)^p ≤ n := by
  have hex : ∃ t : ℕ, n ≤ t^(p+1) := ⟨n,Nat.le_self_pow (Nat.succ_ne_zero _) _⟩
  let m := Nat.find hex
  have hm : n ≤ m^(p+1) := Nat.find_spec hex
  have h : 6^p < m := lt_of_not_ge fun e => hn.not_le (hm.trans (Nat.pow_le_pow_of_le_left e _))
  have g : 0 < 6^p := by positivity
  have low : (m-1)^(p+1) < n := lt_of_not_ge (Nat.find_min hex (show m-1 < m by omega))
  have small : (3*m)^p ≤ n := calc
    _ ≤ (6*(m-1))^p := Nat.pow_le_pow_of_le_left (by omega) _
    _ = 6^p*(m-1)^p := mul_pow _ _ _
    _ ≤ (m-1)*(m-1)^p := Nat.mul_le_mul_right _ (by omega)
    _ = (m-1)^(p+1) := by rw [pow_succ,mul_comm]
    _ ≤ n := low.le
  exact ⟨m,by omega,(show m ≤ 3*m by omega).trans
    ((Nat.le_self_pow hp.ne' _).trans small),hm,small⟩

lemma singleCost [NeZero n] {t r : ℕ} (hm : 0 < m) (hp : 0 < p) (h : (3*m)^p ≤ n)
    (ht : t^p*n^(r+1) ≤ (n^(r+4))^p) :
    (t:ℝ) * ((m:ℝ)/n)^(r+4) / (m:ℝ)^3 ≤ (1/3:ℝ)^(r+1) := by
  have s : t*(3*m)^(r+1) ≤ n^(r+4) := by
    by_contra! h'
    have v := pow_lt_pow_left h' (Nat.zero_le _) hp.ne'
    rw [mul_pow,← pow_mul (3*m),mul_comm (r+1),pow_mul (3*m)] at v
    exact v.not_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_of_le_left h _)).trans ht)
  have st : (t:ℝ) * (3*(m:ℝ))^(r+1) ≤ (n:ℝ)^(r+4) := by exact_mod_cast s
  have hn := NeZero.pos n
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,div_div,
    div_le_div_iff (by positivity) (by positivity),one_mul]
  calc
    _ = (t:ℝ) * (3*(m:ℝ))^(r+1) * (m:ℝ)^3 := by
      rw [mul_pow,show r+4 = (r+1)+3 by omega,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right st (by positivity)

lemma costs [NeZero n] (hm : 0 < m) (hp : 0 < p) (h : (3*m)^p ≤ n)
    (S : Finset (Finset (Fin n))) (hs : ∀ R ∈ S, 4 ≤ R.card)
    (hc : ∀ k : ℕ, 4 ≤ k → (S.filter fun R => R.card = k).card^p*n^(k-3) ≤ (n^k)^p) :
    exposure n m S / (m:ℝ)^3 ≤ 1/2 := by
  have ht (R) (_ : R ∈ S) : (R : Finset (Fin n)).card-4 ∈ range (n+1) := by
    have hu : R.card ≤ n := by simpa using card_le_univ R
    rw [mem_range]; omega
  unfold exposure
  rw [← sum_fiberwise_of_maps_to ht,sum_div]
  apply le_trans (b := ∑ r in range (n+1), (1/3:ℝ)^(r+1))
  · apply sum_le_sum
    intro r _
    have eq : S.filter (fun R => R.card - 4 = r) = S.filter (fun R => R.card = r+4) := by
      ext R
      simp only [mem_filter]
      exact and_congr_right (fun hr => Nat.sub_eq_iff_eq_add (hs R hr))
    rw [eq]
    have w := hc (r+4) (by omega)
    rw [show r+4-3 = r+1 by omega] at w
    apply le_trans _ (singleCost hm hp h w)
    apply le_of_eq
    rw [← nsmul_eq_mul,← sum_const]
    congr 1
    apply sum_congr rfl
    intro R hr
    rw [(mem_filter.mp hr).2]
  · simp only [pow_succ,← mul_sum]
    have H := geom_sum_mul_neg (1/3:ℝ) (n+1)
    rw [pow_succ] at H
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/3) n]
end Local

/-- N_r ≤ n^(r−(r−3)/p) for all r ≥ 4, with fixed p. -/
theorem superpolynomial_by_size (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (hp : 0 < p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) → (triples net).card ≤ T n →
      (∀ k : ℕ, 4 ≤ k → ((large net).filter fun R => R.card = k).card^p*n^(k-3) ≤ (n^k)^p) →
      n^d < b := by
  filter_upwards [superpolynomial_of_profile T ht (p+1) d,
    eventually_ge_atTop ((6^p)^(p+1)+1)] with n h hn _ a b net he hs hc
  obtain ⟨m,hm,hmn,hnp,hm'⟩ := Local.scale hp (show (6^p)^(p+1) < n from hn)
  apply h a b net he hs m hmn hnp (large net) ∅ (fun _ hr _ => Or.inl hr)
  have e : exposure n m ∅ = 0 := by simp [exposure]
  rw [e,add_zero]
  exact Local.costs hm hp hm' _ (fun R hr => (mem_filter.mp hr).2.1) hc

/-- Under a polynomial count n^A, check sizes only up to the degree A. -/
theorem superpolynomial_finite_sizes (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    {A : ℕ} (hp : 0 < p) (hA : A ≤ p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) → (triples net).card ≤ T n → (large net).card ≤ n^A →
      (∀ k : ℕ, 4 ≤ k → k ≤ A →
        ((large net).filter fun R => R.card = k).card^p*n^(k-3) ≤ (n^k)^p) →
      n^d < b := by
  filter_upwards [superpolynomial_by_size T ht hp d] with n h _ a b net he hs ha hc
  apply h a b net he hs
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
#print axioms MaxWidth.superpolynomial_by_size
#print axioms MaxWidth.superpolynomial_finite_sizes
