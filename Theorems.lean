import Definitions
import Proof.OneBound
import Proof.Cases
import Proof.Witness
import Proof.Gain
import Proof.RawAudit

/-! # Exact MAX with two hidden ReLU layers

All statements use the elementary definitions in Definitions.lean and Mathlib.
The widths of the first and second hidden layers are a and b, respectively.
The weights and biases are arbitrary reals. Each equality holds on all inputs.
-/
open BigOperators Finset Real Filter Asymptotics
open scoped Classical
namespace MaxWidth.Bounds

section
variable {n a b : ℕ} [NeZero n] (net : Network n a b)

/-- Every set of m ≥ 4 coordinates forces many distinct nonempty supports
of zero-sum rows. Repeated rows, including rows with different values on
the same support, contribute only once. -/
theorem supports_on_subset (he : ∀ x, net.eval x = Maximum n x)
    (U : Finset (Fin n)) (hm : 4 ≤ U.card) :
    let S := univ.filter fun R : Finset (Fin n) => 0 < R.card ∧
      ∃ j, (∑ i, net.W₁ j i) = 0 ∧ (univ.filter fun i => net.W₁ j i ≠ 0) = R
    (U.card:ℝ)^3 < 10000^2 * (S.filter (· ⊆ U)).card * (log b / log U.card)^2 := by
  intro S
  have E : supports net = S := by
    ext R
    simp only [supports,S,mem_filter,mem_univ,true_and]
    rfl
  rw [← E]
  exact supportLaw net he U hm

/-- A second bound that is independent of the second hidden width. -/
theorem support_floor (he : ∀ x, net.eval x = Maximum n x)
    (U : Finset (Fin n)) :
    let S := univ.filter fun R : Finset (Fin n) => 0 < R.card ∧
      ∃ j, (∑ i, net.W₁ j i) = 0 ∧ (univ.filter fun i => net.W₁ j i ≠ 0) = R
    U.card^2 ≤ 4 * (S.filter (· ⊆ U)).card + 2 * U.card := by
  intro S
  have E : supports net = S := by
    ext R
    simp only [supports,S,mem_filter,mem_univ,true_and]
    rfl
  rw [← E]
  exact supportFloor net he U

theorem width (he : ∀ x, net.eval x = Maximum n x) (hn : 4 ≤ n) :
    (n:ℝ)^3 / 10000^2 < a * (log b / log n)^2 :=
  (supportLaw net he).width hn

theorem polynomial (he : ∀ x, net.eval x = Maximum n x) (hn : 4 ≤ n)
    (D : ℕ) (hb : b ≤ n^D) : n^3 < 10000^2 * D^2 * a :=
  (supportLaw net he).inversePrice hn hb

theorem linear (he : ∀ x, net.eval x = Maximum n x) : n ≤ 2*b :=
  linear_second_width net he

theorem uniform (he : ∀ x, net.eval x = Maximum n x) (hn : 4 ≤ n) :
    sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) * log n / 6000 < log b :=
  logBoundList net he _ (Exchange.Lists.all net) hn (by norm_num) (Or.inr le_rfl)

theorem quadratic (he : ∀ x, net.eval x = Maximum n x) (hn : 4 ≤ n) (ha : a ≤ n^2) :
    sqrt n * log n / 4995 < log b := by
  have h := logBoundList net he _ (Exchange.Lists.all net) hn le_rfl (Or.inl ha)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rwa [max_eq_right (by exact_mod_cast ha : (a:ℝ) ≤ (n:ℝ)^2),
    show (n:ℝ)^3/(n:ℝ)^2 = n by field_simp; ring] at h

theorem quadratic_large (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2)
    (hn : 2^338 ≤ n) : sqrt n * (log n - 121*log 2)*25/4928 < log b :=
  quadratic_log_sharp_uniform net he ha hn

theorem quadratic_mixed (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2)
    (hn : 2^13100 ≤ n) : sqrt n * (log n - 532*log 2)*525/11264 < log b :=
  quadratic_log_mixed net he ha hn

theorem quadratic_log_5_112
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2) (hn : 2^13100 ≤ n) :
    sqrt n * log n * 5 / 112 < log b := by
  apply lt_of_le_of_lt _ (quadratic_log_mixed net he ha hn)
  have L := log_le_log (by positivity : 0 < (2:ℝ)^13100)
    (show (2:ℝ)^13100 ≤ n by exact_mod_cast hn)
  rw [log_pow] at L
  push_cast at L
  linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (n:ℝ)),
    mul_nonneg (sqrt_nonneg (n:ℝ)) (log_pos (by norm_num : (1:ℝ) < 2)).le]

theorem quadratic_log_22
    (he : ∀ x, net.eval x = Maximum n x) (ha : a ≤ n^2) (hn : 2^21485 ≤ n) :
    sqrt n * log n / 22 < log b := by
  have hn' : 2^13100 ≤ n := le_trans (by decide) hn
  apply lt_of_le_of_lt _ (quadratic_log_mixed net he ha hn')
  have L := log_le_log (by positivity : 0 < (2:ℝ)^21485)
    (show (2:ℝ)^21485 ≤ n by exact_mod_cast hn)
  rw [log_pow] at L
  push_cast at L
  linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (n:ℝ)),
    mul_nonneg (sqrt_nonneg (n:ℝ)) (log_pos (by norm_num : (1:ℝ) < 2)).le]

theorem power (he : ∀ x, net.eval x = Maximum n x)
    {C K ε : ℝ} (hC : 0 ≤ C) (hK : 260 ≤ K) (hk : 65536*C ≤ K^2)
    (hε : ε ≤ 1) (hn : 5*K ≤ (n:ℝ)^(ε/2)) (ha : (a:ℝ) ≤ C*(n:ℝ)^(3-ε)) :
    (n:ℝ)^(ε/2) * max (log 2) (((1-ε)/2)*log n) / ((6/5)*K) ≤ log b :=
  power_second_width net he hC hK hk hε hn ha

theorem finite (he : ∀ x, net.eval x = Maximum n x)
    {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t)
    (hn : 245760*r^2*t^2 ≤ n) (hb : b ≤ t^r) :
    n^3 ≤ 4096*r^2*a := injection_tradeoff net he hr ht hn hb

end

/-- For every fixed degree, the bound is uniform over all network parameters. -/
theorem subcubic (a : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (D : ℕ) :
    ∀ᶠ n in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b := by
  filter_upwards [supportLaw_eventually_pow_lt a ha D] with n h _ b net he
  exact h b net (supportLaw net he)

theorem every_power (a b : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    (hf : ∀ᶠ n in atTop, ∀ [NeZero n], ∃ net : Network n (a n) (b n),
      ∀ x, net.eval x = Maximum n x) (D : ℕ) :
    (fun n : ℕ => (n : ℝ)^D) =o[atTop] (fun n => (b n : ℝ)) := by
  apply supportLaw_pow_isLittleO a b ha _ D
  filter_upwards [hf,eventually_gt_atTop 0] with n h hn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨net,he⟩ := h
  exact ⟨net,supportLaw net he⟩

/-- The sharper asymptotic price at any fixed degree and precision 1/q. -/
theorem polynomial_eventually (D q : ℕ) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) → b ≤ n^D →
      q*n^3 ≤ (q*(12*D^2+42*D+36)+1)*a := by
  filter_upwards [eventually_ge_atTop (priceThreshold D q)] with n hn _ a b net he hb
  simpa only [priceExpansion] using priceRational hq net he hb hn

/-- The common inequality, averaged over smaller subsets. Neither width
nor the supports outside U are bounded in advance. -/
theorem local_density (K D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {n a b : ℕ} [NeZero n] (net : Network n a b)
      (U : Finset (Fin n)), (∀ x, net.eval x = Maximum n x) → U.card = m → b ≤ m^D →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      (H.filter (· ⊆ U)).card ≤ K*m^3 →
      m^3 ≤ (2*10000^2)*(D+1)^2*(T.filter (· ⊆ U)).card := by
  filter_upwards [tripleFromLaw K D] with m h n a b _ net U he e hb
  intro occurs _T _H
  have p := h net U (supportLaw net he) e hb
  rw [(RawSupports.raw net).1,(RawSupports.raw net).2] at p
  exact p

/-- A sharper price when the degree is fixed. The same small-set conclusion
holds for any integer precision q. -/
theorem local_price (K D q : ℕ) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] {n a b : ℕ} [NeZero n] (net : Network n a b)
      (f : Fin m ↪ Fin n), (∀ x, net.eval x = Maximum n x) → b ≤ m^D →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      (H.filter (· ⊆ univ.map f)).card ≤ K*m^3 →
      q*m^3 ≤ (q*(12*D^2+42*D+36)+1)*(T.filter (· ⊆ univ.map f)).card := by
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (densityThreshold (K+1) D q)]
    with m hm h _ n a b _ net f he hb
  intro occurs _T H hh
  have p := localTripleDensity (K := K) (D := D) hq net he f hm
  rw [← show Exchange.Counting.Perm.Strong.Density.large net = H from (RawSupports.raw net).1] at hh
  have l := p hh hb h
  rw [withinLabels,(RawSupports.raw net).2] at l
  exact l

/-- A polynomial-sized set of coordinates with subcubic triple count suffices. -/
theorem subset (t : ℕ → ℕ)
    (ht : (fun m => (t m : ℝ)) =o[atTop] (fun m => (m : ℝ)^3)) (K p d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {n a b : ℕ} [NeZero n] (net : Network n a b)
      (U : Finset (Fin n)), (∀ x, net.eval x = Maximum n x) → U.card = m → n ≤ m^p →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      (H.filter (· ⊆ U)).card ≤ K*m^3 → (T.filter (· ⊆ U)).card ≤ t m → n^d < b := by
  let C := (2*10000^2)*(p*d+1)^2
  filter_upwards [local_density K (p*d),eventually_gt_atTop 0,
    ht.bound (show 0 < 1 / ((C:ℝ)+1) by positivity)] with m h hm small n a b _ net U he e hp
  intro occurs T H hh hs
  by_contra! hb
  have bound : b ≤ m^(p*d) := by rw [pow_mul]; exact hb.trans (Nat.pow_le_pow_of_le_left hp _)
  have lower : (m:ℝ)^3 ≤ (C:ℝ) * (t m:ℝ) := by
    exact_mod_cast (h net U he e bound hh).trans (Nat.mul_le_mul_left C hs)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (t m:ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)^3),
      div_mul_eq_mul_div,one_mul,le_div_iff (by positivity)] at small
  have pos : 0 < (m:ℝ)^3 := by positivity
  nlinarith only [lower,small,pos,Nat.cast_nonneg (α := ℝ) (t m),Nat.cast_nonneg (α := ℝ) C]

theorem triples (t : ℕ → ℕ)
    (ht : (fun n => (t n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (K d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      H.card ≤ K*n^3 → T.card ≤ t n → n^d < b := by
  filter_upwards [subset t ht K 1 d] with n h _ a b net he
  simpa [Finset.subset_univ]
    using h net univ he (by simp) (by simp)

/-- Each support of size at least four and at most m either belongs to G
or contains a member of F. Members of F may account for many supports. -/
theorem weighted (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {n a b : ℕ} [NeZero n] (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) → m ≤ n → b ≤ m^D →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      ∀ G F : Finset (Finset (Fin n)),
        (∀ R ∈ H, R.card ≤ m → R ∈ G ∨ ∃ B ∈ F, B ⊆ R) →
        1 ≤ (↑((2*10000^2)*(D+1)^2 : ℕ) : ℝ)*T.card/(n:ℝ)^3 +
          (∑ R in G, ((m:ℝ)/n)^R.card)/(m:ℝ)^3 + ∑ R in F, ((m:ℝ)/n)^R.card := by
  filter_upwards [supportProfileFromLaw D] with m h n a b _ net he hm hb
  have p := h net (supportLaw net he) hm hb
  unfold accounts exposure at p
  rw [(RawSupports.raw net).1,(RawSupports.raw net).2] at p
  exact p

theorem sparse_profile (t : ℕ → ℕ)
    (ht : (fun n => (t n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (p d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      T.card ≤ t n → ∀ m : ℕ, m ≤ n → n ≤ m^p → ∀ G F : Finset (Finset (Fin n)),
        (∀ R ∈ H, R.card ≤ m → R ∈ G ∨ ∃ B ∈ F, B ⊆ R) →
        (∑ R in G, ((m:ℝ)/n)^R.card)/(m:ℝ)^3 + (∑ R in F, ((m:ℝ)/n)^R.card) ≤ 1/2 →
        n^d < b := by
  filter_upwards [superpolynomial_of_profile_fromLaw t ht p d] with n h _ a b net he
  have l := h a b net (supportLaw net he)
  unfold accounts exposure at l
  rw [(RawSupports.raw net).1,(RawSupports.raw net).2] at l
  exact l

/-- Only the number of supports of each size is constrained. -/
theorem by_size (t : ℕ → ℕ)
    (ht : (fun n => (t n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      T.card ≤ t n → (∀ k : ℕ, 4 ≤ k →
        (H.filter fun R => R.card = k).card^p * n^(k-3) ≤ (n^k)^p) → n^d < b := by
  filter_upwards [superpolynomial_by_size_fromLaw t ht hp d] with n h _ a b net he
  have l := h a b net (supportLaw net he)
  rw [(RawSupports.raw net).1,(RawSupports.raw net).2] at l
  exact l

/-- If at most n^A larger supports occur, only sizes 4 through A need checking. -/
theorem finite_sizes (t : ℕ → ℕ)
    (ht : (fun n => (t n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    {p A : ℕ} (hp : 0 < p) (hA : A ≤ p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      T.card ≤ t n → H.card ≤ n^A → (∀ k : ℕ, 4 ≤ k → k ≤ A →
        (H.filter fun R => R.card = k).card^p * n^(k-3) ≤ (n^k)^p) → n^d < b := by
  filter_upwards [superpolynomial_finite_sizes_fromLaw t ht hp hA d] with n h _ a b net he
  have l := h a b net (supportLaw net he)
  rw [(RawSupports.raw net).1,(RawSupports.raw net).2] at l
  exact l

/-- Arbitrarily many larger supports can share the same four coordinates. -/
theorem shared_witnesses (t : ℕ → ℕ)
    (ht : (fun n => (t n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3))
    {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a b : ℕ) (net : Network n a b),
      (∀ x, net.eval x = Maximum n x) →
      let occurs := fun R : Finset (Fin n) => ∃ j, (∑ i, net.W₁ j i) = 0 ∧
        (univ.filter fun i => net.W₁ j i ≠ 0) = R
      let T := univ.filter (fun R : Finset (Fin n) => R.card = 3 ∧ occurs R)
      let H := univ.filter (fun R : Finset (Fin n) => 4 ≤ R.card ∧ occurs R)
      T.card ≤ t n → ∀ F : Finset (Finset (Fin n)), (∀ B ∈ F, B.card = 4) →
      F.card^p * n ≤ (n^4)^p → (∀ R ∈ H, ∃ B ∈ F, B ⊆ R) → n^d < b := by
  filter_upwards [superpolynomial_witness_fromLaw t ht hp d] with n h _ a b net he
  have l := h a b net (supportLaw net he)
  rw [(RawSupports.raw net).1,(RawSupports.raw net).2] at l
  exact l

end MaxWidth.Bounds
