import Proof.MaxWidth

open MaxWidth BigOperators Filter Asymptotics
#print Network.eval
#print Maximum

example (x : ℝ) : relu x = max 0 x := rfl
-- Check the expanded evaluator, maximum, real division and exact coefficient.
example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x : Fin n → ℝ,
      (∑ k, net.w₃ k * relu
        ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k))
        + net.b₃ = Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩ x)
    (hn : 4 ≤ n) :
    Real.sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) * Real.log n / 38896 <
      Real.log b :=
  uniform_log_bound_sharp net he hn

-- Check definitional equality with the original affine/ReLU expression.
example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x : Fin n → ℝ,
      (∑ k, net.w₃ k * relu
        ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k))
        + net.b₃ = Finset.univ.sup'
          ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩ x)
    (ha : a ≤ 31*n^2) (hn : 2^1300 ≤ n) :
    Real.sqrt n * (Real.log n - 181 * Real.log 2 - 1) / 16384 < Real.log b :=
  quadratic_log_gain_refined net he ha hn

example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (exactMax : ∀ x, net.eval x = Maximum n x)
    {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t) (hn : 245760*r^2*t^2 ≤ n) (hb : b ≤ t^r) :
    n^3 ≤ 4096*r^2*a := injection_tradeoff net exactMax hr ht hn hb

example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (exactMax : ∀ x, net.eval x = Maximum n x)
    {ε C K : ℝ} (hc : 0 ≤ C) (hk : 260 ≤ K) (h : 65536*C ≤ K^2)
    (he : ε ≤ 1) (hn : 5*K ≤ (n:ℝ)^(ε/2)) (ha : (a:ℝ) ≤ C*(n:ℝ)^(3-ε)) :
    (n:ℝ)^(ε/2)*max (Real.log 2) (((1-ε)/2)*Real.log n)/((6/5)*K) ≤ Real.log b :=
  power_second_width net exactMax hc hk h he hn ha

example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (exactMax : ∀ x, net.eval x = Maximum n x)
    (hn : 1300 ≤ Real.sqrt n) (ha : a ≤ n^2) :
    Real.sqrt n * Real.log 2 / 312 ≤ Real.log b :=
  sqrt_second_width net exactMax hn ha

example (a : ℕ → ℕ) (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    (D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b :=
  superpolynomial_second_width a ha D

example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ 31*n^2) (hn : 2^1300 ≤ n) :
    Real.sqrt n * Real.log n / 19200 < Real.log b :=
  quadratic_log_gain_strong net he ha hn

example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hn : 4 ≤ n)
    (D : ℕ) (hb : b ≤ n^D) (hd : (38896*D)^2 ≤ n) :
    n^3 < (38896*D)^2*a := uniform_first_width_sharp net he hn D hb hd

example {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2) (hn : 2^1300 ≤ n) :
    Real.sqrt n * (Real.log n - 121 * Real.log 2) * 25 / 4928 < Real.log b :=
  quadratic_log_sharp net he ha hn

#check MaxWidth.superpolynomial_second_width
#print axioms MaxWidth.superpolynomial_second_width
#check MaxWidth.injection_budget
#print axioms MaxWidth.injection_budget
#check MaxWidth.injection_tradeoff
#print axioms MaxWidth.injection_tradeoff
#check MaxWidth.injection_tradeoff_dense
#print axioms MaxWidth.injection_tradeoff_dense
#check MaxWidth.power_second_width
#print axioms MaxWidth.power_second_width
#check MaxWidth.sqrt_second_width
#print axioms MaxWidth.sqrt_second_width
#check MaxWidth.polynomial_first_width
#print axioms MaxWidth.polynomial_first_width
#check MaxWidth.injection_superpolynomial
#print axioms MaxWidth.injection_superpolynomial
#check MaxWidth.rounded_second_width
#print axioms MaxWidth.rounded_second_width
#check MaxWidth.sqrt_second_width_floor
#print axioms MaxWidth.sqrt_second_width_floor
#check MaxWidth.sqrt_exponential
#print axioms MaxWidth.sqrt_exponential
#check MaxWidth.quadratic_block_bound
#print axioms MaxWidth.quadratic_block_bound
#check MaxWidth.quadratic_block_square
#print axioms MaxWidth.quadratic_block_square
#check MaxWidth.quadratic_log_gain_refined
#print axioms MaxWidth.quadratic_log_gain_refined
#check MaxWidth.quadratic_log_gain_strong
#print axioms MaxWidth.quadratic_log_gain_strong
#check MaxWidth.quadratic_log_gain
#print axioms MaxWidth.quadratic_log_gain
#check MaxWidth.linear_second_width
#print axioms MaxWidth.linear_second_width
#check MaxWidth.induced_log_gain
#print axioms MaxWidth.induced_log_gain
#check MaxWidth.uniform_log_bound_sharp
#print axioms MaxWidth.uniform_log_bound_sharp
#check MaxWidth.uniform_first_width_sharp
#print axioms MaxWidth.uniform_first_width_sharp
#check MaxWidth.uniform_superpolynomial_second_width_sharp
#print axioms MaxWidth.uniform_superpolynomial_second_width_sharp
#check MaxWidth.quadratic_log_sharp
#print axioms MaxWidth.quadratic_log_sharp
#check MaxWidth.quadratic_log_200
#print axioms MaxWidth.quadratic_log_200
#check MaxWidth.quadratic_log_198
#print axioms MaxWidth.quadratic_log_198

open MaxWidth Filter Asymptotics
open Exchange.Counting.Perm.Strong

-- Expand the threshold independently of the definitions in Result.
example (D q n a b : ℕ) [NeZero n] (hq : 0 < q)
    (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x) (hb : b ≤ n^D) :
    let r := D+1
    let m := 3*r+3
    let C := q*(27*r*(r+1)+6)+1
    let Q := 32*(m+2*r)+4*C*(4096*(r*m^2+m^4))+1
    Q+4*C*(6+m^(2*r)*Q^r) ≤ n → q*n^3 ≤ C*a :=
  fun hn => strongRational hq net he hb hn

example (D : ℕ) : ∃ N : ℕ, ∀ n : ℕ, [NeZero n] → N ≤ n →
    ∀ a b : ℕ, ∀ net : Network n a b, (∀ x, net.eval x = Maximum n x) →
      b ≤ n^D → n^3 ≤ (27*(D+1)*(D+2)+7)*a :=
  ⟨strongThreshold D,fun _ _ hn _ _ net he hb => strongPolynomial net he hb hn⟩

example (a : ℕ → ℕ) (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    (D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b :=
  strongSubcubic a ha D

#check strongRational
#print axioms strongRational
#check strongPolynomial
#check strongSubcubic
#check integrate
#print axioms Exchange.crossObstruction
#print axioms Exchange.crossLive
#print axioms mean_top
#print axioms mean_bad
#print axioms invariant
#print axioms net_cover
#print axioms mean_total
#print axioms integrate
#print axioms strongPolynomial
#print axioms strongSubcubic

-- Independent semantic check with raw weights, biases and coordinate maxima.
open BigOperators
example {D n a b : ℕ} [NeZero n] (hn : strongThreshold D ≤ n) (hb : b ≤ n^D)
    (U : Fin a → Fin n → ℝ) (u : Fin a → ℝ) (V : Fin b → Fin a → ℝ)
    (v : Fin b → ℝ) (w : Fin b → ℝ) (c : ℝ)
    (he : ∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
      (∑ k, w k * max 0 ((∑ j, V k j * max 0 ((∑ l, U j l * x l) + u j)) + v k)) + c = x i) :
    n^3 ≤ (27*(D+1)*(D+2)+7)*a := by
  apply strongPolynomial (Network.mk U u V v w c) _ hb hn
  intro x
  obtain ⟨i,hi,eq⟩ := he x
  exact eq.trans (le_antisymm (Finset.le_sup' x (Finset.mem_univ i))
    (Finset.sup'_le _ _ (fun j _ => hi j)))
#print axioms Exchange.Counting.Perm.Refined.eightList
#print axioms Exchange.Counting.Blocks.Induced.sharp
#check MaxWidth.priceRational
#print axioms MaxWidth.priceRational
#check MaxWidth.pricePolynomial
#print axioms MaxWidth.pricePolynomial
#check DeCaen.hitting
#print axioms DeCaen.hitting
#check Exchange.Counting.Perm.Strong.finiteDeCaen
#print axioms Exchange.Counting.Perm.Strong.finiteDeCaen

namespace Raw
theorem bounds {D q n a b : ℕ} [NeZero n] (hq : 0 < q)
    (hn : 4 ≤ n) (hb : b ≤ n^D)
    (U : Fin a → Fin n → ℝ) (u : Fin a → ℝ) (V : Fin b → Fin a → ℝ)
    (v : Fin b → ℝ) (w : Fin b → ℝ) (c : ℝ)
    (he : ∀ x : Fin n → ℝ, ∃ i, (∀ j, x j ≤ x i) ∧
      (∑ k, w k * max 0 ((∑ j, V k j * max 0 ((∑ l, U j l * x l) + u j)) + v k)) + c = x i) :
    Real.sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) * Real.log n / 38896 < Real.log b ∧
    (let r := D+1
     let u := 2*q
     let P := 6*((2*r+2).choose 2)
     let m := 2*r+2+2*r*u*P
     let C := u*P+2
     let Q := 32*(m+2*r)+4*C*(4096*(r*m^2+m^4))+1
     Q+4*C*(6+m^(2*r)*Q^r) ≤ n → q*n^3 ≤ (q*(6*((2*D+4).choose 2))+1)*a) := by
  let net := Network.mk U u V v w c
  have H : ∀ x, net.eval x = Maximum n x := by
    intro x
    obtain ⟨i,hi,eq⟩ := he x
    exact eq.trans (le_antisymm (Finset.le_sup' x (Finset.mem_univ i))
      (Finset.sup'_le _ _ (fun j _ => hi j)))
  exact ⟨uniform_log_bound_sharp net H hn,priceRational hq net H hb⟩
end Raw
#print axioms Raw.bounds
