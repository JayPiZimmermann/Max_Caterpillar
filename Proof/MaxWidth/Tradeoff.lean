import Proof.MaxWidth.Injections
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

/-! # Finite tradeoffs and the subcubic threshold -/

section
open BigOperators Finset MaxWidth MaxWidth.Frontier
open MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
namespace Exchange.Counting.Perm
open Quant

private lemma rows {X : Type} [Fintype X] {a : ℕ} (f : X → Fin a → ℝ)
    (c : ℝ) (h : ∀ i, avg (fun x => f x i) ≤ c) :
    avg (fun x => ∑ i, f x i) ≤ a*c := by
  unfold avg
  rw [sum_comm, Finset.sum_div]
  simpa [avg] using sum_le_sum (s := univ) (fun i _ => h i)

set_option maxHeartbeats 1000000 in
theorem integrate {n a a₀ b m r L : ℕ} [NeZero n] (net : Network n a₀ b)
    (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Lists net R)
    (hr : 0 < r) (hL : 0 < L) (hs : 6*(m+2*(L*r)) ≤ n)
    {p : ℝ} (hp : 0 < p) (quota : ∀ z : ℕ, (z:ℝ) ≤ p → 2*r+3+z ≤ m) :
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ a*(50*(M*(m:ℝ)^2+M^2)/(n:ℝ)^4) + a*(2*(m:ℝ)/n)^3/p +
      b*(m:ℝ)^(2*r)*(1/(L:ℝ))^r/r.factorial := by
  intro M
  let I := Fin L × Fin r
  let X := Slots m I
  let w := top m I
  have hc : Fintype.card I = L*r := by simp [I]
  have hi : 6*(m+2*Fintype.card I) ≤ n := by rwa [hc]
  haveI : Nonempty (X ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    simp only [X,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,hc]
    linarith only [hs])
  let A := fun x : X ↪ Fin n => ∑ i, ind (bad x (R i))
  let T := fun x : X ↪ Fin n => ∑ i, ind (caught (x ∘ w) (R i))
  obtain ⟨E,hE⟩ := net_cover (I := I) net he R hR hr (r := r) (m := m)
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have point : ∀ x : X ↪ Fin n, 1 ≤ A x + T x/p + mass r E x/r.factorial := by
    intro x
    have ap : 0 ≤ A x := sum_nonneg fun _ _ => ind_pos _
    have tp : 0 ≤ T x/p := div_nonneg (sum_nonneg fun _ _ => ind_pos _) hp.le
    have mp := div_nonneg (mass_nonneg (r := r) E x) hf.le
    by_cases h : ∀ i, ¬ bad x (R i)
    · by_cases ht : (univ.filter fun i => caught (x ∘ w) (R i)).card ≤ p
      · have : 1 ≤ mass r E x/r.factorial := (le_div_iff hf).2 (by
          rw [one_mul]; exact Upgrade.factor_lower (hE x h (quota _ ht)))
        linarith
      have : 1 ≤ T x/p := by
        rw [le_div_iff hp,one_mul]
        simp only [T,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact le_of_not_ge ht
      linarith
    push_neg at h
    obtain ⟨i,hi⟩ := h
    have : 1 ≤ A x := calc
      _ = ind (bad x (R i)) := (if_pos hi).symm
      _ ≤ _ := single_le_sum (f := fun j => ind (bad x (R j)))
        (fun _ _ => ind_pos _) (mem_univ i)
    linarith
  have h := avg_mono (f := fun _ => 1)
    (g := fun x => A x + T x/p + mass r E x/r.factorial) point
  rw [avg_const,mean_add,mean_add] at h
  have divavg (f : (X ↪ Fin n) → ℝ) (c : ℝ) :
      avg (fun x => f x/c) = avg f/c := by
    rw [avg,← Finset.sum_div,div_right_comm]; rfl
  rw [divavg T,divavg (fun x => mass r E x)] at h
  have hA := rows (fun x : X ↪ Fin n => fun i => ind (bad x (R i))) _
    (fun i => mean_bad hi (R i))
  rw [hc] at hA
  exact h.trans (add_le_add (add_le_add hA (div_le_div_of_le hp.le
    (rows (fun x : X ↪ Fin n => fun i => ind (caught (x ∘ w) (R i))) _
      (fun i => mean_top_six hi (R i))))) (div_le_div_of_le hf.le (mean_mass hL E)))
end Exchange.Counting.Perm
end

section
namespace Exchange.Counting.Perm

lemma factorial_bound (r : ℕ) : r^r ≤ r.factorial * 3^r := by
  have h : (r:ℝ)^r / r.factorial ≤ (3:ℝ)^r := by
    refine (Real.pow_div_factorial_le_exp (r:ℝ) (by positivity : 0 ≤ (r:ℝ)) r).trans ?_
    rw [← mul_one (r:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  rw [div_le_iff (by positivity),mul_comm] at h
  exact_mod_cast h

private lemma ratio (r : ℕ) (hr : 5 ≤ r) : 4*3^r ≤ 4^r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_of_le_left (by decide) _)

set_option maxHeartbeats 800000 in
theorem convert_budget {n a b r t : ℕ} [NeZero n] (hr : 5 ≤ r) (ht : 1 ≤ t)
    {q c d e : ℕ} (hq : 16640 ≤ q) (hd : 24*4096*81920 ≤ d*c*q)
    (he : 32768 ≤ e*c) (hde : d+e ≤ 17)
    (hn : q*r^2*t^2 ≤ n) (hb : b ≤ t^r)
    (budget : ∀ L : ℕ, 0 < L → 32*(8*r+2*(L*r)) ≤ n →
      let m : ℝ := ↑(8*r : ℕ)
      let M : ℝ := ↑(L*r : ℕ)
      1 ≤ a*(4096*(M*m^2+M^2)/(n:ℝ)^4) + a*(2*m/n)^3/(3*r) +
        b*m^(2*r)*(1/(L:ℝ))^r/r.factorial) :
    n^3 ≤ c*r^2*a := by
  by_contra! ha
  let L := 256*r*t
  have lp : 0 < L := by dsimp [L]; positivity
  have np := Nat.pos_of_ne_zero (NeZero.ne n)
  have tp : t ≤ t^2 := Nat.le_self_pow (by decide : 2 ≠ 0) t
  have hs : 32*(8*r+2*(L*r)) ≤ n := by
    have hu : r ≤ r^2*t := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans
      (by simpa using Nat.mul_le_mul_left (r^2) ht)
    dsimp [L]
    linarith only [hu, Nat.mul_le_mul_left (r^2) tp, hn,
      Nat.mul_le_mul_right (t^2) (Nat.mul_le_mul_right (r^2) hq)]
  have hw : 24*(a*(4096*((L*r)*(8*r)^2+(L*r)^2))) ≤ d*n^4 := by
    calc
      _ = 24*4096*(16384*r^4*t+65536*r^4*t^2)*a := by dsimp [L]; ring
      _ ≤ 24*4096*(16384*r^4*t^2+65536*r^4*t^2)*a := by gcongr
      _ = 24*4096*81920*(r^4*t^2*a) := by ring
      _ ≤ d*c*q*(r^4*t^2*a) := Nat.mul_le_mul_right _ hd
      _ = d*(c*r^2*a)*(q*r^2*t^2) := by ring
      _ ≤ d*n^3*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha.le) hn
      _ = _ := by ring
  have ht' : 24*(a*(2*(8*r))^3) ≤ e*(n^3*(3*r)) := by
    calc
      _ = 32768*(r^2*a*(3*r)) := by ring
      _ ≤ e*c*(r^2*a*(3*r)) := Nat.mul_le_mul_right _ he
      _ = e*(c*r^2*a*(3*r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha.le)
  have hb' : 4*(b*(8*r)^(2*r)) ≤ L^r*r.factorial := by
    calc
      _ ≤ 4*(t^r*(8*r)^(2*r)) := by gcongr
      _ = 4*(r^r*(64*r*t)^r) := by
        rw [pow_mul,← mul_pow,← mul_pow]
        congr 2
        ring
      _ ≤ 4*((r.factorial * 3^r)*(64*r*t)^r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (factorial_bound r))
      _ = (4*3^r)*(64*r*t)^r*r.factorial := by ring
      _ ≤ 4^r*(64*r*t)^r*r.factorial := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ratio r hr))
      _ = _ := by rw [← mul_pow,show 4*(64*r*t) = L by dsimp [L]; ring]
  have h := budget L lp hs
  have fp := Nat.factorial_pos r
  let m : ℝ := ↑(8*r : ℕ)
  let M : ℝ := ↑(L*r : ℕ)
  have e₁ : 24*((a:ℝ)*(4096*(M*m^2+M^2))/(n:ℝ)^4) ≤ d := by
    rw [← mul_div_assoc,div_le_iff (by positivity)]
    dsimp [M,m]; exact_mod_cast hw
  have e₂ : 24*((a:ℝ)*(2*m)^3/((n:ℝ)^3*(3*r))) ≤ e := by
    rw [← mul_div_assoc,div_le_iff (by positivity)]
    dsimp [m]; exact_mod_cast ht'
  have e₃ : 4*((b:ℝ)*m^(2*r)/((L:ℝ)^r*r.factorial)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff (by positivity),one_mul]
    dsimp [m]; exact_mod_cast hb'
  dsimp only at h
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    mul_one,div_div,div_div] at h
  dsimp [m,M] at e₁ e₂ e₃
  have hsum : (d:ℝ)+e ≤ 17 := by exact_mod_cast hde
  linarith only [h,e₁,e₂,e₃,hsum]
end Exchange.Counting.Perm
end

section
namespace Exchange.Counting.Perm

-- Adapt the floor estimate from finiteupgrade/PowerClean to a variable integer base.
set_option maxHeartbeats 800000 in
theorem convert_power {n a b : ℕ} [NeZero n]
    (trade : ∀ r t : ℕ, 5 ≤ r → 1 ≤ t → 16900*r^2*t^2 ≤ n →
      b ≤ t^r → n^3 ≤ 32768*r^2*a)
    {C K ε : ℝ} (hC : 0 ≤ C) (hK : 260 ≤ K) (hk : 65536*C ≤ K^2)
    (he : ε ≤ 1) (hn : 5*K ≤ (n:ℝ)^(ε/2))
    (ha : (a:ℝ) ≤ C*(n:ℝ)^(3-ε)) :
    (n:ℝ)^(ε/2) * max (Real.log 2) (((1-ε)/2)*Real.log n) / ((6/5)*K) ≤ Real.log b := by
  let x := (n:ℝ)^(ε/2)
  let r := ⌊x/K⌋₊
  have kp : 0 < K := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have no : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have xp : 0 < x := Real.rpow_pos_of_pos np _
  have hr : 5 ≤ r := Nat.le_floor ((le_div_iff kp).2 (by norm_num; exact hn))
  have hu : (r:ℝ)*K ≤ x := (le_div_iff kp).1 (Nat.floor_le (div_nonneg xp.le kp.le))
  have hl : x ≤ (6/5)*(r:ℝ)*K := by
    have h := (div_lt_iff kp).1 (Nat.lt_floor_add_one (x/K))
    change x < ((r:ℝ)+1)*K at h
    have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
    exact h.le.trans (mul_le_mul_of_nonneg_right (by linarith) kp.le)
  let y := (n:ℝ)^((1-ε)/2)
  have hy : 1 ≤ y := Real.one_le_rpow no (by linarith)
  let t := max 2 ⌈y⌉₊
  have ht : 2 ≤ t := le_max_left _ _
  have tu : (t:ℝ) ≤ 2*y := by
    dsimp [t]
    rw [Nat.cast_max,Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ y by linarith)])
  have size : 16900*r^2*t^2 ≤ n := by
    have h : (16900:ℝ)*r^2*t^2 ≤ n := by
      apply le_of_mul_le_mul_left _ (show 0 < K^2 by positivity)
      calc
        _ = 16900*((r:ℝ)*K)^2*t^2 := by ring
        _ ≤ 16900*x^2*(2*y)^2 := by gcongr
        _ = 260^2*(x*y)^2 := by ring
        _ = 260^2*(n:ℝ) := by
          dsimp [x,y]
          rw [← Real.rpow_add np,← Real.rpow_mul_natCast np.le,
            show (ε/2+(1-ε)/2)*↑(2:ℕ) = 1 by norm_num; ring,Real.rpow_one]
        _ ≤ _ := by gcongr
    exact_mod_cast h
  have small : 32768*r^2*a < n^3 := by
    have h : (32768:ℝ)*r^2*a < (n:ℝ)^3 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ K^2 by positivity)
      calc
        _ = 32768*((r:ℝ)*K)^2*a := by ring
        _ ≤ 32768*x^2*(C*(n:ℝ)^(3-ε)) := by gcongr
        _ = 32768*C*((n:ℝ)^((ε/2)*↑(2:ℕ))*(n:ℝ)^(3-ε)) := by
          rw [Real.rpow_mul_natCast np.le]; dsimp [x]; ring
        _ ≤ 32768*C*(n:ℝ)^3 := by
          rw [← Real.rpow_add np,← Real.rpow_nat_cast (n:ℝ) 3]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le no (by norm_num)) (by positivity)
        _ < K^2*(n:ℝ)^3 := mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    exact_mod_cast h
  have hb : t^r < b := lt_of_not_ge fun h =>
    (not_lt_of_ge (trade r t hr (by omega) size h)) small
  have tl : (2:ℝ) ≤ t := by exact_mod_cast ht
  have logb := Real.log_le_log (by positivity : 0 < (t:ℝ)^r)
    (by exact_mod_cast hb.le : (t:ℝ)^r ≤ b)
  rw [Real.log_pow] at logb
  have lb : max (Real.log 2) (((1-ε)/2)*Real.log n) ≤ Real.log t := by
    apply max_le (Real.log_le_log (by norm_num) tl)
    rw [← Real.log_rpow np]
    exact Real.log_le_log (by positivity) ((Nat.le_ceil y).trans
      (Nat.cast_le.mpr (le_max_right _ _)))
  apply le_trans _ logb
  rw [div_le_iff (by positivity)]
  calc
    _ ≤ (6/5)*(r:ℝ)*K*Real.log t := mul_le_mul hl lb
      (le_max_of_le_left (Real.log_nonneg (by norm_num))) (by positivity)
    _ = _ := by ring
end Exchange.Counting.Perm
end

section
namespace Exchange.Counting.Perm

lemma base_exists {n D Q : ℕ} (hq : 0 < Q) (hn : Q*((4*Q)^D)^2 ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ Q*t^2 ≤ n ∧ n^D ≤ t^(2*D+1) := by
  let t := Nat.sqrt (n/Q)
  have ht : (4*Q)^D ≤ t := Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le hq).2
    (by rw [mul_comm]; exact hn))
  have hp : 1 ≤ t := (show 0 < (4*Q)^D by positivity).trans_le ht
  refine ⟨t,hp,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hq).1 (Nat.sqrt_le' _)
  have hu : n ≤ 4*Q*t^2 := by
    calc
      _ ≤ (t+1)^2*Q := (lt_of_not_ge (fun h =>
        (Nat.lt_succ_sqrt' (n/Q)).not_le ((Nat.le_div_iff_mul_le hq).2 h))).le
      _ ≤ (2*t)^2*Q := by gcongr; omega
      _ = _ := by ring
  calc
    _ ≤ (4*Q*t^2)^D := Nat.pow_le_pow_of_le_left hu _
    _ = t^(2*D)*(4*Q)^D := by rw [mul_pow,pow_mul,mul_comm]
    _ ≤ t^(2*D)*t := Nat.mul_le_mul_left _ ht
    _ = _ := by rw [pow_add,pow_one]
end Exchange.Counting.Perm
end

section
namespace MaxWidth
open Exchange.Counting.Perm
/-- Finite inequality for every permissible number of lower pairs per column. -/
theorem injection_budgetList {n a a₀ b : ℕ} [NeZero n] (net : Network n a₀ b)
    (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Exchange.Lists net R)
    {r L : ℕ} (hr : 5 ≤ r) (hL : 0 < L)
    (hs : 32*(8*r+2*(L*r)) ≤ n) :
    let m : ℝ := ↑(8*r : ℕ)
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ a*(4096*(M*m^2+M^2)/(n:ℝ)^4) + a*(2*m/n)^3/(3*r) +
      b*m^(2*r)*(1/(L:ℝ))^r/r.factorial :=
  by
    intro m M
    have H := integrate (m := 8*r) (r := r) (p := 3*(r:ℝ)) net he R hR (by omega) hL
      (by omega) (by positivity) (fun z hz => by
        have h : z ≤ 3*r := by exact_mod_cast hz
        exact (Nat.add_le_add_left h _).trans (by omega))
    exact H.trans (add_le_add (add_le_add (by gcongr; norm_num) le_rfl) le_rfl)

theorem injection_budget {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {r L : ℕ} (hr : 5 ≤ r) (hL : 0 < L)
    (hs : 32*(8*r+2*(L*r)) ≤ n) :
    let m : ℝ := ↑(8*r : ℕ)
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ a*(4096*(M*m^2+M^2)/(n:ℝ)^4) + a*(2*m/n)^3/(3*r) +
      b*m^(2*r)*(1/(L:ℝ))^r/r.factorial :=
  injection_budgetList net he _ (Exchange.Lists.all net) hr hL hs

/-- Width tradeoff with free integer base and exponent. -/
theorem injection_tradeoff {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t)
    (hn : 245760*r^2*t^2 ≤ n) (hb : b ≤ t^r) :
    n^3 ≤ 4096*r^2*a :=
  convert_budget hr ht (d := 8) (e := 8) (by decide) (by decide) (by decide) (by decide) hn hb (fun _ => injection_budget net he hr)

theorem injection_tradeoff_denseList {n a a₀ b : ℕ} [NeZero n] (net : Network n a₀ b)
    (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Exchange.Lists net R)
    {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t)
    (hn : 16900*r^2*t^2 ≤ n) (hb : b ≤ t^r) :
    n^3 ≤ 32768*r^2*a :=
  convert_budget hr ht (d := 16) (e := 1) (by decide) (by decide) (by decide) (by decide) hn hb (fun _ => injection_budgetList net he R hR hr)

theorem injection_tradeoff_dense {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {r t : ℕ} (hr : 5 ≤ r) (ht : 1 ≤ t)
    (hn : 16900*r^2*t^2 ≤ n) (hb : b ≤ t^r) :
    n^3 ≤ 32768*r^2*a :=
  injection_tradeoff_denseList net he _ (Exchange.Lists.all net) hr ht hn hb

/-- Includes the additional logarithm for fixed ε strictly below one. -/
theorem power_second_width {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {C K ε : ℝ} (hC : 0 ≤ C) (hK : 260 ≤ K)
    (hk : 65536*C ≤ K^2) (heps : ε ≤ 1) (hn : 5*K ≤ (n:ℝ)^(ε/2))
    (ha : (a:ℝ) ≤ C*(n:ℝ)^(3-ε)) :
    (n:ℝ)^(ε/2) * max (Real.log 2) (((1-ε)/2)*Real.log n) / ((6/5)*K) ≤ Real.log b :=
  convert_power (fun _ _ => injection_tradeoff_dense net he) hC hK hk heps hn ha

theorem sqrt_second_width {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    (hn : 1300 ≤ Real.sqrt n) (ha : a ≤ n^2) :
    Real.sqrt n * Real.log 2 / 312 ≤ Real.log b := by
  rw [Real.sqrt_eq_rpow] at hn ⊢
  have h := power_second_width net he (C := 1) (K := 260) (ε := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num; exact hn) (by
      rw [show (3:ℝ)-1 = ↑(2:ℕ) by norm_num,Real.rpow_nat_cast,one_mul]
      exact_mod_cast ha)
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  norm_num [max_eq_left hl] at h
  exact h

theorem polynomial_first_width {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    (D : ℕ) (hb : b ≤ n^D)
    (hn : let Q := 245760*(max 5 (2*D+1))^2
          Q*((4*Q)^D)^2 ≤ n) :
    n^3 ≤ 4096*(max 5 (2*D+1))^2*a := by
  let r := max 5 (2*D+1)
  have hr : 5 ≤ r := le_max_left _ _
  obtain ⟨t,ht,hs,hb'⟩ := base_exists (Q := 245760*r^2) (D := D) (by positivity) hn
  exact injection_tradeoff net he hr ht hs (hb.trans (hb'.trans
    (Nat.pow_le_pow_right ht (le_max_right _ _))))
end MaxWidth

open Filter Asymptotics
namespace MaxWidth
theorem injection_superpolynomial (a : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b := by
  let r := max 5 (2*D+1)
  let C := 4096*r^2
  let Q := 245760*r^2
  filter_upwards [eventually_ge_atTop (Q*((4*Q)^D)^2),
    ha.bound (show 0 < 1 / (2*(C:ℝ)) by positivity)] with n hn h inst b net he
  by_contra! hb
  have lower : (n:ℝ)^3 ≤ C * (a n : ℝ) := by
    exact_mod_cast polynomial_first_width net he D hb hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a n : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div, one_mul, le_div_iff (by positivity)] at h
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  linarith [pow_pos hp 3]
end MaxWidth

namespace MaxWidth

/-- A finite estimate for arbitrary width profiles, with the integer rounding retained. -/
theorem rounded_second_widthList {n a a₀ b : ℕ} [NeZero n] (net : Network n a₀ b)
    (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Exchange.Lists net R)
    {u v : ℝ} (hu : 5 ≤ u) (hv : 1 ≤ v)
    (hn : (260*u*v)^2 ≤ (n:ℝ)) (ha : 32768*u^2*a < (n:ℝ)^3) :
    (max 2 ⌈v⌉₊)^⌊u⌋₊ < b := by
  let t := max 2 ⌈v⌉₊
  let r := ⌊u⌋₊
  have hr : 5 ≤ r := Nat.le_floor (by norm_num; exact hu)
  have ht : 1 ≤ t := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have ru : (r:ℝ) ≤ u := Nat.floor_le (by linarith)
  have tv : (t:ℝ) ≤ 2*v := by
    dsimp [t]
    rw [Nat.cast_max,Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ v by linarith)])
  have hsize : 16900*r^2*t^2 ≤ n := by
    have h : (16900:ℝ)*r^2*t^2 ≤ n := calc
      _ ≤ 16900*u^2*(2*v)^2 := by gcongr
      _ = (260*u*v)^2 := by ring
      _ ≤ _ := hn
    exact_mod_cast h
  by_contra! h
  have hw : (n:ℝ)^3 ≤ 32768*(r:ℝ)^2*a := by
    exact_mod_cast injection_tradeoff_denseList net he R hR hr ht hsize h
  exact ha.not_le (hw.trans (by gcongr))

theorem rounded_second_width {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    {u v : ℝ} (hu : 5 ≤ u) (hv : 1 ≤ v)
    (hn : (260*u*v)^2 ≤ (n:ℝ)) (ha : 32768*u^2*a < (n:ℝ)^3) :
    (max 2 ⌈v⌉₊)^⌊u⌋₊ < b :=
  rounded_second_widthList net he _ (Exchange.Lists.all net) hu hv hn ha

theorem sqrt_second_width_floor {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    (hn : 1300 ≤ Real.sqrt n) (ha : a ≤ n^2) :
    2^⌊Real.sqrt n/260⌋₊ < b := by
  have h := Real.sq_sqrt (Nat.cast_nonneg n)
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha' : (a:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast ha
  have bound : 32768*(Real.sqrt n/260)^2*a < (n:ℝ)^3 := by
    rw [div_pow,h]
    calc
      _ ≤ 32768*((n:ℝ)/260^2)*(n:ℝ)^2 := by gcongr
      _ = (32768/67600:ℝ)*(n:ℝ)^3 := by ring
      _ < _ := mul_lt_of_lt_one_left (pow_pos np 3) (by norm_num)
  have h' := rounded_second_width net he (u := Real.sqrt n/260) (v := 1)
    (by linarith) le_rfl (by convert h.le using 1; ring) bound
  simpa using h'

theorem sqrt_exponential {n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x)
    (hn : 1300 ≤ Real.sqrt n) (ha : a ≤ n^2) :
    (2:ℝ)^(Real.sqrt n/312) < (b:ℝ) := by
  let r := ⌊Real.sqrt n/260⌋₊
  have hr : 5 ≤ r := Nat.le_floor (by norm_num; linarith)
  have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
  have h : Real.sqrt n/260 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  calc
    _ ≤ (2:ℝ)^(r:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2:ℝ)^r := Real.rpow_nat_cast _ _
    _ < _ := by exact_mod_cast sqrt_second_width_floor net he hn ha
end MaxWidth
end
