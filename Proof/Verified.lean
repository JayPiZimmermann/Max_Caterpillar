import Proof.MaxWidth
open Filter Asymptotics BigOperators
namespace MaxWidth

/-- The ratio of any fixed power of the input dimension to the second
hidden width tends to zero. The weights may change arbitrarily with n. -/
theorem every_power_isLittleO (a b : ℕ → ℕ)
    (small : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    (exactMax : ∀ᶠ n in atTop, ∀ [NeZero n],
      ∃ net : Network n (a n) (b n), ∀ x, net.eval x = Maximum n x)
    (D : ℕ) :
    (fun n : ℕ => (n : ℝ)^D) =o[atTop] (fun n => (b n : ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  filter_upwards [exactMax, superpolynomial_second_width a small (D+1),
    eventually_ge_atTop N, eventually_ge_atTop 1] with n he h hn hp
  letI : NeZero n := ⟨Nat.ne_of_gt hp⟩
  obtain ⟨net,heq⟩ := he
  have bound : (n:ℝ)^(D+1) ≤ b n := by exact_mod_cast (h (b n) net heq).le
  have big : 1 ≤ c * (n:ℝ) := by
    rw [mul_comm,← div_le_iff hc]
    exact hN.le.trans (by exact_mod_cast hn)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^D),
      Real.norm_of_nonneg (by positivity : 0 ≤ (b n:ℝ))]
  calc
    _ ≤ (c*n)*(n:ℝ)^D := le_mul_of_one_le_left (by positivity) big
    _ = c*(n:ℝ)^(D+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound hc.le

/-- Direct check from the three matrices or vectors of output weights
and the three biases. The maximum is specified by a winning coordinate. -/
theorem raw_bounds {n a b : ℕ} [NeZero n]
    (A : Fin a → Fin n → ℝ) (u : Fin a → ℝ)
    (B : Fin b → Fin a → ℝ) (v w : Fin b → ℝ) (d : ℝ)
    (h : ∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
       (∑ k, w k * max 0 ((∑ j, B k j * max 0 ((∑ t, A j t * x t) + u j)) + v k)) + d = x i)
    (hn : 4 ≤ n) :
    Real.sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) * Real.log n / 38896 < Real.log b ∧
    (∀ D : ℕ, b ≤ n^D → priceThreshold D 1 ≤ n → n^3 ≤ (12*D^2+42*D+37)*a) ∧
    (a ≤ n^2 → 2^1300 ≤ n →
      Real.sqrt n*(Real.log n - 121*Real.log 2)*25/4928 < Real.log b) := by
  let net : Network n a b := ⟨A,u,B,v,w,d⟩
  have he : ∀ x, net.eval x = Maximum n x := by
    intro x
    obtain ⟨i,hi,hw⟩ := h x
    exact hw.trans (le_antisymm (Finset.le_sup' x (Finset.mem_univ i))
      (Finset.sup'_le _ _ (fun j _ => hi j)))
  refine ⟨uniform_log_bound_sharp net he hn,?_,quadratic_log_sharp net he⟩
  intro D hb hD
  have l := pricePolynomial net he hb hD
  rw [priceExpansion,add_assoc _ 36 1] at l
  exact l

end MaxWidth
#check MaxWidth.every_power_isLittleO
#check MaxWidth.raw_bounds
#print axioms MaxWidth.every_power_isLittleO
#print axioms MaxWidth.raw_bounds
