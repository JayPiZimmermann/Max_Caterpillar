import Proof.ProfileCases

open Exchange.Counting.Perm.Strong.Density
open Finset Filter Asymptotics
namespace MaxWidth

theorem superpolynomial_witness_fromLaw (T : ℕ → ℕ)
    (ht : (fun n => (T n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      SupportLaw net → (triples net).card ≤ T n →
      ∀ F : Finset (Finset (Fin n)), (∀ B ∈ F, B.card = 4) →
      F.card^p * n ≤ (n^4)^p → (∀ R ∈ large net, ∃ B ∈ F, B ⊆ R) → n^d < b := by
  filter_upwards [superpolynomial_of_profile_fromLaw T ht (4*p+1) d,
    eventually_gt_atTop ((6^(4*p))^(4*p+1))]
    with n profile hn inst a b net law ht' F h4 hF cover
  obtain ⟨m, _, hmn, hnp, hs⟩ := Local.scale (show 0 < 4*p by positivity) hn
  refine profile a b net law ht' m hmn hnp ∅ F (fun R hR _ => Or.inr (cover R hR)) ?_
  have bound : F.card * (3*m)^4 ≤ n^4 := by
    by_contra! h
    have v := pow_lt_pow_left h (Nat.zero_le _) hp.ne'
    rw [mul_pow, ← pow_mul (3*m)] at v
    exact v.not_le ((Nat.mul_le_mul_left _ hs).trans hF)
  have cost : (F.card : ℝ) * (3*(m:ℝ))^4 ≤ (n:ℝ)^4 := by exact_mod_cast bound
  have pos := NeZero.pos n
  unfold exposure
  rw [sum_empty, zero_div, zero_add, sum_congr rfl (fun B hB => congrArg
    (fun k : ℕ => ((m:ℝ)/n)^k) (h4 B hB)), sum_const, nsmul_eq_mul]
  dsimp only
  rw [div_pow, ← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
  nlinarith [show 0 ≤ (F.card : ℝ) * (m:ℝ)^4 by positivity]

end MaxWidth
