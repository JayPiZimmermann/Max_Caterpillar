import Proof.Law

open Finset Filter Real Exchange.Counting.Perm.Strong.Density
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
noncomputable section
namespace MaxWidth
variable {n a b k m : ℕ}

private def pairsOf (n : ℕ) := powersetCard 2 (univ : Finset (Fin n))

private lemma splitCount (net : Network n a b) (V : Finset (Fin n)) :
    supportCount net V ≤ ((pairsOf n).filter (· ⊆ V)).card +
      ((triples net).filter (· ⊆ V)).card + ((large net).filter (· ⊆ V)).card := by
  refine le_trans ?_ (le_trans (card_union_le _ _) (add_le_add (card_union_le _ _) le_rfl))
  apply card_le_of_subset
  intro R h
  simp only [supports, pairsOf, triples, large, mem_filter, mem_union, mem_powersetCard,
    mem_univ, true_and, subset_univ] at h ⊢
  obtain ⟨⟨hp,hr⟩,hs⟩ := h
  have hn : R.card ≠ 1 := by
    intro he
    obtain ⟨x,rfl⟩ := card_eq_one.mp he
    obtain ⟨i,hz,hi⟩ := hr
    have e (j : Fin n) : net.W₁ i j ≠ 0 ↔ j = x := by
      rw [← mem_rowSupport,hi,mem_singleton]
    rw [sum_eq_single x (fun j _ hj => by simpa using mt (e j).mp hj)
      (by simp)] at hz
    exact (e x).mpr rfl hz
  by_cases h : R.card = 2
  · exact Or.inl (Or.inl ⟨h,hs⟩)
  by_cases ht : R.card = 3
  · exact Or.inl (Or.inr ⟨⟨ht,hr⟩,hs⟩)
  · have h2 : 2 ≤ R.card := Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hp) (Ne.symm hn))
    have h3 : 3 ≤ R.card := Nat.succ_le_of_lt (lt_of_le_of_ne h2 (Ne.symm h))
    exact Or.inr ⟨⟨Nat.succ_le_of_lt (lt_of_le_of_ne h3 (Ne.symm ht)),hr⟩,hs⟩

private lemma costBound (F : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (e : U.card = m) (hk : k ≤ m) (hm : 0 < m) (r : ℕ) (h : ∀ R ∈ F, r ≤ R.card) :
    Local.cost k F U ≤ ((F.filter (· ⊆ U)).card : ℝ) * ((k:ℝ)/m)^r := by
  unfold Local.cost
  rw [← sum_filter,e,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro R hR
  apply pow_le_pow_of_le_one (by positivity) _ (h R (mem_filter.mp hR).1)
  exact (div_le_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hk)

private lemma pairBound (U : Finset (Fin n)) :
    ((pairsOf n).filter (· ⊆ U)).card ≤ U.card^2 := by
  have eq : (pairsOf n).filter (· ⊆ U) = powersetCard 2 U := by
    ext; simp [pairsOf,mem_powersetCard,and_comm]
  rw [eq,card_powersetCard,Nat.choose_two_right,sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

private lemma logBound {D : ℕ} (hk : 4 ≤ k) (hb : b ≤ k^(D+1)) :
    (log b / log k)^2 ≤ (((D:ℝ)+1))^2 := by
  by_cases h : b = 0
  · simp [h]; positivity
  have hp : 0 < log k := log_pos (by exact_mod_cast (show 1 < k by omega))
  rw [sq_le_sq, abs_of_nonneg (div_nonneg (log_nonneg (by exact_mod_cast
    (show 1 ≤ b by omega))) hp.le), abs_of_nonneg (by positivity : 0 ≤ ((D:ℝ)+1))]
  rw [div_le_iff hp]
  have hl := log_le_log (by positivity : (0:ℝ) < b)
    (show (b:ℝ) ≤ (k:ℝ)^(D+1) by exact_mod_cast hb)
  rw [log_pow] at hl
  push_cast at hl
  linarith
private def factor : ℕ := 10000^2

set_option maxHeartbeats 800000 in
private lemma averaged {D : ℕ} (net : Network n a b) (law : SupportLaw net)
    (U : Finset (Fin n)) (e : U.card = m) (hk : 4 ≤ k) (hm : k ≤ m)
    (hb : b ≤ k^(D+1)) (A : ℕ) (ha : A = factor*(D+1)^2) :
    (1:ℝ) ≤ A/(k:ℝ)^3 * ((m:ℝ)^2 * ((k:ℝ)/m)^2) +
      A/(k:ℝ)^3 * (((triples net).filter (· ⊆ U)).card * ((k:ℝ)/m)^3) +
      A/(k:ℝ)^3 * (((large net).filter (· ⊆ U)).card * ((k:ℝ)/m)^4) := by
  have pk : 0 < k := by omega
  have pm : 0 < m := pk.trans_le hm
  let c := (A:ℝ)/k^3
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have base (V : Finset (Fin n)) (hv : V.card = k) :
      1 ≤ c * (((pairsOf n).filter (· ⊆ V)).card:ℝ) +
        c * (((triples net).filter (· ⊆ V)).card:ℝ) +
        c * (((large net).filter (· ⊆ V)).card:ℝ) := by
    rw [← mul_add,← mul_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (splitCount net V) |>.trans (by push_cast; exact le_rfl)) hc)
    dsimp only [c]
    rw [div_mul_eq_mul_div,le_div_iff (by positivity),one_mul]
    have h := law V (hv.symm ▸ hk)
    rw [hv] at h
    refine h.le.trans ((mul_le_mul_of_nonneg_left (logBound hk hb) (by positivity)).trans ?_)
    rw [ha,factor]
    push_cast
    exact le_of_eq (by ring)
  refine (Local.liftCost _ _ _ c c c hc hc hc pk base U (e.symm ▸ hm)).trans ?_
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hc)
    (mul_le_mul_of_nonneg_left ?_ hc)) (mul_le_mul_of_nonneg_left ?_ hc)
  · refine (costBound _ U e hm pm 2 (fun R h => (mem_powersetCard.mp h).2.ge)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← e]
    exact_mod_cast pairBound U
  · exact costBound _ U e hm pm 3 fun R h => (mem_filter.mp h).2.1.ge
  · exact costBound _ U e hm pm 4 fun R h => (mem_filter.mp h).2.1

set_option maxHeartbeats 800000 in
private lemma absorb {A K T H : ℝ} {x y : ℝ}
    (ha : 0 ≤ A) (hK : 0 ≤ K) (hx : 0 < x) (hy : 0 < y)
    (hs : 4*A*(K+1)*x ≤ y) (ht : 4*A*(K+1) ≤ x) (hh : H ≤ K*y^3)
    (h : 1 ≤ A/x^3 * (y^2 * (x/y)^2) + A/x^3 * (T * (x/y)^3) +
      A/x^3 * (H * (x/y)^4)) : y^3 ≤ 2*A*T := by
  have sm : A/x ≤ 1/4 := by
    rw [div_le_iff hx]
    linarith only [ht,mul_nonneg ha hK]
  have big : A/x^3 * (H * (x/y)^4) ≤ 1/4 := by
    calc
      _ ≤ A/x^3 * (K*y^3 * (x/y)^4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
      _ = A*K*x/y := by field_simp; ring
      _ ≤ _ := by
        rw [div_le_iff hy]
        linarith only [hs,mul_nonneg ha hx.le]
  rw [show A/x^3 * (y^2 * (x/y)^2) = A/x by field_simp; ring,
    show A/x^3 * (T * (x/y)^3) = A*T/y^3 by field_simp; ring] at h
  have t : 1/2 ≤ A*T/y^3 := by linarith
  rw [le_div_iff (by positivity)] at t
  linarith
set_option maxHeartbeats 800000 in
theorem tripleFromLaw (K D : ℕ) : ∀ᶠ m : ℕ in atTop,
    ∀ {n a b : ℕ} (net : Network n a b) (U : Finset (Fin n)), SupportLaw net →
    U.card = m → b ≤ m^D → ((large net).filter (· ⊆ U)).card ≤ K*m^3 →
    m^3 ≤ (2*10000^2)*(D+1)^2*((triples net).filter (· ⊆ U)).card := by
  let A := factor*(D+1)^2
  let M := 4*A*(K+1)
  have pm : 0 < M := by dsimp [M,A,factor]; positivity
  filter_upwards [eventually_ge_atTop ((M+4+(2*M)^D)*M)] with m h
  intro n a b net U law e hb hh
  let k := m / M
  have hl : M+4+(2*M)^D ≤ k := (Nat.le_div_iff_mul_le pm).mpr h
  have hk : 4 ≤ k := ((Nat.le_add_left _ M).trans (Nat.le_add_right _ _)).trans hl
  have ht : 4*A*(K+1) ≤ k := ((Nat.le_add_right _ 4).trans (Nat.le_add_right _ _)).trans hl
  have hs : M*k ≤ m := Nat.mul_div_le m M
  have hm : k ≤ m := Nat.div_le_self _ _
  have bound : m ≤ (2*M)*k := by
    have H := Nat.mod_add_div m M
    have H' := Nat.mod_lt m pm
    have H'' : M ≤ M*k := Nat.le_mul_of_pos_right (lt_of_lt_of_le (by decide : 0 < 4) hk)
    rw [mul_assoc]
    linarith only [H,H',H'']
  have hb' : b ≤ k^(D+1) := calc
    _ ≤ ((2*M)*k)^D := hb.trans (Nat.pow_le_pow_of_le_left bound D)
    _ ≤ k*k^D := by rw [mul_pow]; exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hl)
    _ = _ := by rw [pow_succ' k D, mul_comm]
  have av := averaged net law U e hk hm hb' A rfl
  have pk : 0 < k := lt_of_lt_of_le (by decide : 0 < 4) hk
  have pm' := pk.trans_le hm
  have h' := absorb (A := (A:ℝ)) (K := (K:ℝ)) (x := (k:ℝ)) (y := (m:ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast pk) (by exact_mod_cast pm')
    (by dsimp only [M] at hs; exact_mod_cast hs) (by exact_mod_cast ht)
    (H := (((large net).filter (· ⊆ U)).card:ℝ)) (by exact_mod_cast hh) av
  rw [mul_assoc 2 (10000^2)]
  dsimp only [A,factor] at h'
  exact_mod_cast h'

end MaxWidth
