import Proof.MaxWidth.Crossing

/-! # A cubic bound for polynomial second width -/

section
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Perm.Strong
open Column
variable {n a b m r L : ℕ}

def marked (R : Fin a → Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (g : G m r) (x : S m L r → Fin n) :=
  score (fun u v => E u v ∧ allowed R g x u v) g x

def total (r : ℕ) (R : Fin a → Finset (Fin n)) (E : Fin b → Fin n → Fin n → Prop)
    (x : S m L r → Fin n) :=
  ∑ k, ∑ g : G m r, marked R (E k) g x

lemma positive (R : Fin a → Finset (Fin n)) (E : Fin b → Fin n → Fin n → Prop)
    (x : S m L r → Fin n) : 0 ≤ total r R E x := by
  refine sum_nonneg fun k _ => sum_nonneg fun g _ => mul_nonneg
    (prod_nonneg fun i _ => ?_) (prod_nonneg fun j _ => ?_)
  · unfold hit; split <;> norm_num
  · unfold miss hit; split <;> norm_num

lemma lower (R : Fin a → Finset (Fin n)) (E : Fin b → Fin n → Fin n → Prop)
    (x : S m L r ↪ Fin n) (good : ∀ i, ¬ reject x (R i))
    (h : Covers r (fun k u v => E k u v ∧ clean R x u v) x) :
    (r.factorial : ℝ) ≤ total r R E x := by
  refine (Upgrade.factor_lower h).trans_eq ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun g _ => ?_
  unfold marked score
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun j _ => ?_)
  · have ne := g.injective.ne (by simp : (i,false) ≠ (i,true))
    simp only [hit,clean_top R x good ne,top_ok R g x good i,and_true]
  · simp only [miss,hit,lower_eq R g x good j]; split_ifs <;> rfl

lemma average (R : Fin a → Finset (Fin n)) (E : Fin n → Fin n → Prop) (g : G m r) :
    avg (fun x : S m L r ↪ Fin n => marked R E g x) ≤ (1 / ((L:ℝ)+1))^r := by
  let X := S m L r ↪ Fin n
  let D := Fin r → Row L
  let F := fun (d : D) (x : X) => marked R E g (x ∘ shuffle g d)
  have he : ∀ d, avg (F d) = avg (fun x : X => marked R E g x) := fun d =>
    avg_equiv (Equiv.embeddingCongr (shuffle g d).symm (Equiv.refl (Fin n)))
      (fun x : X => marked R E g x)
  cases isEmpty_or_nonempty X with
  | inl h =>
    change avg (fun x : X => marked R E g x) ≤ _
    simp [avg]
    positivity
  | inr h =>
    calc
      _ = avg (fun d => avg (F d)) := by simp only [he, avg_const]
      _ = avg (fun x => avg (fun d => F d x)) := by
        simp only [avg, ← sum_div, div_div]
        rw [sum_comm, mul_comm]
      _ ≤ avg (fun _ : X => (1 / ((L:ℝ)+1))^r) := avg_mono (fun x => by
          simp only [F,marked,invariant]
          exact fixed (fun u v => E u v ∧ allowed R g x u v) g x)
      _ = _ := avg_const _

theorem mean_total (R : Fin a → Finset (Fin n)) (E : Fin b → Fin n → Fin n → Prop) :
    avg (fun x : Slots m (Fin L × Fin r) ↪ Fin n => total r R E x) ≤
      b*(m:ℝ)^(2*r)*(1/((L:ℝ)+1))^r := by
  let X := Slots m (Fin L × Fin r) ↪ Fin n
  let G := Fin r × Bool ↪ Fin m
  have hc : Fintype.card G ≤ m^(2*r) := by
    have H := Fintype.card_le_of_injective (fun f : G => (f : Fin r × Bool → Fin m))
      Function.Embedding.coe_injective
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_prod, Nat.mul_comm r 2] using H
  calc
    _ = ∑ k, ∑ g : G, avg (fun x : X => marked R (E k) g x) := by
      unfold total
      rw [avg_swap (fun (x : X) k => ∑ g : G, marked R (E k) g x)]
      exact Finset.sum_congr rfl fun k _ => avg_swap (fun (x : X) (g : G) => marked R (E k) g x)
    _ ≤ ∑ _k : Fin b, ∑ _g : G, (1/((L:ℝ)+1))^r :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun g _ => average (L := L) R (E k) g
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)) (by positivity)

end Exchange.Counting.Perm.Strong
end
end

section
open BigOperators Finset MaxWidth MaxWidth.Frontier
open MaxWidth.Frontier.RandomRestriction
open MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open scoped Classical
namespace Exchange.Counting.Perm.Strong
open Quant

private lemma rows {X : Type} [Fintype X] {a : ℕ} (f : X → Fin a → ℝ)
    (c : ℝ) (h : ∀ i, avg (fun x => f x i) ≤ c) :
    avg (fun x => ∑ i, f x i) ≤ a*c := by
  unfold avg
  rw [sum_comm, Finset.sum_div]
  simpa [avg] using sum_le_sum (s := univ) (fun i _ => h i)

set_option maxHeartbeats 1000000 in
theorem integrate
    {n a b r L : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hr : 0 < r)
    (hs : 32*((3*r+3)+2*(L*r)) ≤ n) :
    let m : ℝ := ↑((3*r+3) : ℕ)
    let M : ℝ := ↑(L*r : ℕ)
    1 ≤ a*(4096*(M*m^2+m^4)/(n:ℝ)^4) + a*((↑((3*r+3).descFactorial 3):ℝ)/n.descFactorial 3)/((r:ℝ)+1) +
      b*m^(2*r)*(1/((L:ℝ)+1))^r/r.factorial := by
  intro m M
  let I := Fin L × Fin r
  let X := Slots ((3*r+3)) I
  let w := top ((3*r+3)) I
  let R := fun i => rowSupport (net.W₁ i)
  have hc : Fintype.card I = L*r := by simp [I]
  have hi : 32*((3*r+3)+2*Fintype.card I) ≤ n := by rwa [hc]
  haveI : Nonempty (X ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    simp only [X,Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,hc]
    linarith only [hs])
  let A := fun x : X ↪ Fin n => ∑ i, ind (reject x (R i))
  let T := fun x : X ↪ Fin n => ∑ i, ind (caught (x ∘ w) (R i))
  obtain ⟨E,hE⟩ := net_cover (m := 3*r+3) (I := I) net he hr rfl
  have hp : (0:ℝ) < (r:ℝ)+1 := by positivity
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have point : ∀ x : X ↪ Fin n, 1 ≤ A x + T x/((r:ℝ)+1) + total r R E x/r.factorial := by
    intro x
    have ap : 0 ≤ A x := sum_nonneg fun _ _ => ind_pos _
    have tp : 0 ≤ T x/((r:ℝ)+1) := div_nonneg (sum_nonneg fun _ _ => ind_pos _) hp.le
    have mp := div_nonneg (positive (r := r) R E x) hf.le
    by_cases h : ∀ i, ¬ reject x (R i)
    · by_cases ht : (univ.filter fun i => caught (x ∘ w) (R i)).card ≤ r
      · have : 1 ≤ total r R E x/r.factorial := (le_div_iff hf).2 (by
          rw [one_mul]; exact lower R E x h (hE x h ht))
        linarith
      have : 1 ≤ T x/((r:ℝ)+1) := by
        rw [le_div_iff hp,one_mul]
        simp only [T,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (Nat.lt_of_not_ge ht : r+1 ≤ _)
      linarith
    push_neg at h
    obtain ⟨i,hi⟩ := h
    have : 1 ≤ A x := calc
      _ = ind (reject x (R i)) := (if_pos hi).symm
      _ ≤ _ := single_le_sum (f := fun j => ind (reject x (R j)))
        (fun _ _ => ind_pos _) (mem_univ i)
    linarith
  have h := avg_mono (f := fun _ => 1)
    (g := fun x => A x + T x/((r:ℝ)+1) + total r R E x/r.factorial) point
  rw [avg_const,mean_add,mean_add] at h
  have divavg (f : (X ↪ Fin n) → ℝ) (c : ℝ) :
      avg (fun x => f x/c) = avg f/c := by
    rw [avg,← Finset.sum_div,div_right_comm]; rfl
  rw [divavg T,divavg (fun x => total r R E x)] at h
  have hA := rows (fun x : X ↪ Fin n => fun i => ind (reject x (R i))) _
    (fun i => mean_bad hi (R i))
  rw [hc] at hA
  exact h.trans (add_le_add (add_le_add hA (div_le_div_of_le hp.le
    (rows (fun x : X ↪ Fin n => fun i => ind (caught (x ∘ w) (R i))) _
      (fun i => mean_top hi (R i))))) (div_le_div_of_le hf.le (mean_total R E)))
end Exchange.Counting.Perm.Strong
end

section
namespace Exchange.Counting.Perm.Strong

lemma fit {n Q m r : ℕ} (hq : 32*(m+2*r) ≤ Q) (hp : 0 < Q) (hn : Q ≤ n) :
    32*(m+2*(n/Q*r)) ≤ n := by
  have hl := (Nat.le_div_iff_mul_le hp).2 (show 1*Q ≤ n by simpa)
  calc
    _ ≤ 32*(m*(n/Q)+2*(n/Q*r)) := by gcongr; exact Nat.le_mul_of_pos_right hl
    _ = n/Q*(32*(m+2*r)) := by ring
    _ ≤ n/Q*Q := Nat.mul_le_mul_left _ hq
    _ ≤ _ := Nat.div_mul_le_self _ _

lemma descend {n C : ℕ} (hc : 0 < C) (hn : 4*C*6 ≤ n) :
    (n:ℝ)^3 * (1-1/(4*(C:ℝ))) ≤ n.descFactorial 3 := by
  have hn' : 4*(C:ℝ)*6 ≤ n := by exact_mod_cast hn
  have hn2 : 2 ≤ n := by linarith
  have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  calc
    _ ≤ (n:ℝ)^3 - 6*n^2 := by
      have hh : (6:ℝ) ≤ n/(4*(C:ℝ)) := (le_div_iff (by positivity)).2 (by linarith)
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ)),
        show (n:ℝ)/(4*C)*n^2 = (n:ℝ)^3*(1/(4*C)) by ring]
    _ ≤ ((n:ℝ)-2)^3 := by linarith
    _ = ((↑(n+1-3 : ℕ) : ℝ))^3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ n+1)]
      push_cast
      ring
    _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial n 3

lemma gates {D b n L Q m : ℕ} (hn : 0 < n) (hb : b ≤ n^D) (h : n ≤ Q*(L+1)) :
    b*(m:ℝ)^(2*(D+1))*(1/((L:ℝ)+1))^(D+1)/(D+1).factorial ≤
      (m:ℝ)^(2*(D+1))*Q^(D+1)/n := by
  have hf : (1:ℝ) ≤ (D+1).factorial := by exact_mod_cast Nat.factorial_pos (D+1)
  apply le_trans (div_le_self (by positivity) hf)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff (by positivity) (by positivity)]
  have t : (b:ℝ)*n ≤ (Q:ℝ)^(D+1)*((L:ℝ)+1)^(D+1) := by
    rw [← mul_pow]
    exact_mod_cast (calc
      b*n ≤ n^D*n := Nat.mul_le_mul_right _ hb
      _ = n^(D+1) := by ring
      _ ≤ _ := Nat.pow_le_pow_of_le_left h (D+1))
  linarith only [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (m:ℝ)^(2*(D+1)))]

lemma rows_cost {a n L Q m r : ℕ} (hn : 0 < n) (hq : 0 < Q)
    (hQ : Q ≤ n) (hL : L*Q ≤ n) (ha : a ≤ n^3) :
    a*(4096*((↑(L*r : ℕ):ℝ)*m^2+(m:ℝ)^4)/(n:ℝ)^4) ≤
      4096*((r:ℝ)*m^2+(m:ℝ)^4)/Q := by
  rw [← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
  have he : (((L*r : ℕ):ℝ)*m^2+(m:ℝ)^4)*Q ≤ ((r:ℝ)*m^2+(m:ℝ)^4)*n := by
    push_cast
    have hu : (L:ℝ)*Q ≤ n := by exact_mod_cast hL
    have hv : (Q:ℝ) ≤ n := by exact_mod_cast hQ
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (r:ℝ)*m^2),
      mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (m:ℝ)^4)]
  have ha' : (a:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast ha
  linarith only [mul_le_mul ha' he (by positivity) (by positivity)]

lemma impossible {C n a t : ℝ} (hc : 1 ≤ C) (hn : 0 < n) (ha : C*a < n^3)
    (ht : n^3*(1-1/(4*C)) ≤ t)
    (h : 1 ≤ 1/(4*C) + a*(C-1)/t + 1/(4*C)) : False := by
  have hp : 0 < C := by linarith
  have he : 1/(4*C) ≤ 1/4 := by rw [div_le_div_iff (by positivity) (by positivity)]; linarith
  have ht' : 0 < t := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) ht
  have h1 : (1-2*(1/(4*C)))*t ≤ a*(C-1) := (le_div_iff ht').1 (by linarith)
  have h2 := (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1-2*(1/(4*C)))).trans h1
  have h3 : n^3*(C-1) < C*((1-2*(1/(4*C)))*(n^3*(1-1/(4*C)))) := by
    field_simp
    rw [lt_div_iff (by positivity)]
    linarith only [show 0 < n^3*C^2 by positivity, show 0 < n^3*C by positivity]
  linarith only [h3,mul_le_mul_of_nonneg_left h2 hp.le,
    mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr hc)]

end Exchange.Counting.Perm.Strong
end

section
namespace MaxWidth
open Exchange.Counting.Perm.Strong

/-- Sufficient dimension for the explicit polynomial-width bound. -/
def rationalThreshold (D q : ℕ) :=
  let r := D+1
  let m := 3*r+3
  let C := q*(27*r*(r+1)+6)+1
  let B := 4096*(r*m^2+m^4)
  let Q := 32*(m+2*r)+4*C*B+1
  Q+4*C*(6+m^(2*r)*Q^r)

set_option maxHeartbeats 1500000 in
theorem strongRational {D q n a b : ℕ} [NeZero n] (hqpos : 0 < q) (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hb : b ≤ n^D) (hn : rationalThreshold D q ≤ n) :
    q*n^3 ≤ (q*(27*(D+1)*(D+2)+6)+1)*a := by
  let r := D+1
  let m := 3*r+3
  let C := q*(27*r*(r+1)+6)+1
  let B := 4096*(r*m^2+m^4)
  let Q := 32*(m+2*r)+4*C*B+1
  let K := m^(2*r)*Q^r
  change Q+4*C*(6+K) ≤ n at hn
  change q*n^3 ≤ C*a
  have hc : 0 < C := Nat.succ_pos _
  have hq : 0 < Q := Nat.succ_pos _
  have hQ : Q ≤ n := (Nat.le_add_right _ _).trans hn
  have both : 4*C*6+4*C*K ≤ n := by
    rw [← Nat.mul_add]
    exact (Nat.le_add_left _ _).trans hn
  have h6 : 4*C*6 ≤ n := (Nat.le_add_right _ _).trans both
  have hk : 4*C*K ≤ n := (Nat.le_add_left _ _).trans both
  have hp := NeZero.pos n
  let L := n/Q
  have hl : n ≤ Q*(L+1) := by
    rw [mul_comm]
    exact le_of_not_gt (fun h => (Nat.not_succ_le_self L) ((Nat.le_div_iff_mul_le hq).2 h.le))
  by_contra! ha
  have hqc : q ≤ C := Nat.le.step (Nat.le_mul_of_pos_right (Nat.succ_pos _))
  have ha' : a ≤ n^3 := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right a hqc).trans ha.le) hqpos
  have H := integrate net he (r := r) (L := L) (Nat.succ_pos _)
    (fit (Nat.le.step (Nat.le_add_right _ _)) hq hQ)
  have row := rows_cost (m := m) (r := r) hp hq hQ (Nat.div_mul_le_self n Q) ha'
  have gate := gates (m := m) hp hb hl
  have small {X Y : ℕ} (hy : 0 < Y) (h : 4*C*X ≤ Y) :
      (X:ℝ)/Y ≤ 1/(4*(C:ℝ)) := by
    rw [div_le_div_iff (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  have row' := small (X := B) hq (Nat.le.step (Nat.le_add_left _ _))
  have gate' := small (X := K) hp hk
  have castB (u v : ℕ) : (↑(4096*(u*v^2+v^4) : ℕ):ℝ) =
      4096*((u:ℝ)*v^2+(v:ℝ)^4) := by push_cast <;> rfl
  have castK (u v w : ℕ) : (↑(v^(2*u)*w^u : ℕ):ℝ) =
      (v:ℝ)^(2*u)*w^u := by push_cast <;> rfl
  rw [show (B:ℝ) = _ from castB r m] at row'
  rw [show (K:ℝ) = _ from castK r m Q] at gate'
  have formula (u : ℕ) : (a:ℝ)*((↑((3*u+3).descFactorial 3):ℝ)/n.descFactorial 3)/((u:ℝ)+1) =
      ((a:ℝ)/q)*((↑(q*(27*u*(u+1)+6)+1 : ℕ):ℝ)-1)/n.descFactorial 3 := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
      show 3*u+3-2 = 3*u+1 by omega, show 3*u+3-1 = 3*u+2 by omega, Nat.sub_zero]
    push_cast
    rw [div_eq_iff (by positivity : (u:ℝ)+1 ≠ 0)]
    rw [show ∀ y : ℝ, y+1-1=y by intro y; ring, ← mul_assoc ((a:ℝ)/q) (q:ℝ), div_mul_cancel _ (by positivity : (q:ℝ) ≠ 0)]
    ring
  have eq := formula r
  have contra : (C:ℝ)*((a:ℝ)/q) < (n:ℝ)^3 := by
    rw [← mul_div_assoc, div_lt_iff (by positivity), mul_comm _ (q:ℝ)]
    exact_mod_cast ha
  apply impossible (by exact_mod_cast hc) (by positivity) contra (descend hc h6)
  exact H.trans (add_le_add (add_le_add (row.trans row') eq.le) (gate.trans gate'))

abbrev strongThreshold (D : ℕ) := rationalThreshold D 1

theorem strongPolynomial {D n a b : ℕ} [NeZero n] (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hb : b ≤ n^D) (hn : strongThreshold D ≤ n) :
    n^3 ≤ (27*(D+1)*(D+2)+7)*a := by
  simpa only [one_mul] using strongRational (q := 1) (by decide) net he hb hn

end MaxWidth
end

section
/-! Exact maximum on all real inputs with two hidden ReLU layers.
The first width may approach cubic arbitrarily slowly from below. -/
open Filter Asymptotics
namespace MaxWidth

/-- For any subcubic first hidden width and any exponent, every exact
network eventually needs more second hidden neurons than that power. -/
theorem strongSubcubic (a : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b := by
  let C := 27*(D+1)*(D+2)+7
  filter_upwards [eventually_ge_atTop (strongThreshold D), ha.bound (show 0 < 1 / (2*(C:ℝ)) by positivity)]
    with n hn h inst b net hnet
  by_contra! hb
  have lower : (n:ℝ)^3 ≤ C * (a n : ℝ) := by
    exact_mod_cast strongPolynomial net hnet hb hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a n : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div, one_mul, le_div_iff (by positivity)] at h
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  linarith [pow_pos hp 3]

end MaxWidth
end
