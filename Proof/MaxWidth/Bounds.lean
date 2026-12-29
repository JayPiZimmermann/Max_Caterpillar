import Proof.MaxWidth.Refined
import Proof.MaxWidth.Sharp
import Proof.MaxWidth.Uniform

/-! # The uniform logarithmic bound and its inverse -/

section
open MaxWidth MaxWidth.Frontier.RandomRestriction.NormalizedNetwork
open BigOperators Finset
open scoped Classical
noncomputable section
namespace Exchange.Counting.Blocks.Induced
open Quant Endgame
variable {n d a b M Q r : ℕ}


theorem restrict_exact [NeZero n] (R : Fin a → Finset (Fin n))
    (hs : 32*d ≤ n) (ha : 8*d*a ≤ n^3) :
    ∃ f : Fin d ↪ Fin n, (rows f R).card ≤ d^2 := by
  let X := Slots d (Fin 0) ↪ Fin n
  letI : Nonempty X := Function.Embedding.nonempty_of_card_le
    (by simp [Slots]; omega)
  let F := fun x : X => (top d (Fin 0)).trans x
  let C := fun x : X => ((rows (F x) R).card : ℝ)
  obtain ⟨x,_,hx⟩ := exists_min_image univ C univ_nonempty
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hc : C x ≤ (d:ℝ)^2 := by
    calc
      C x = avg (fun _ : X => C x) := (avg_const _).symm
      _ ≤ avg C := avg_mono (fun y => hx y (mem_univ _))
      _ = avg (fun y : X => ∑ i, ind (caught (F y) (R i))) := by
        simp only [C, rows, ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _i : Fin a, (2*(d:ℝ)/n)^3 := by
        rw [avg_swap]
        exact sum_le_sum fun i _ => Perm.mean_top (m := d) (I := Fin 0)
          (by simpa using hs) (R i)
      _ ≤ _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
          ← mul_div_assoc]
        apply (div_le_iff (pow_pos hn _)).mpr
        have h : 8*(d:ℝ)*a ≤ (n:ℝ)^3 := by exact_mod_cast ha
        linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (d:ℝ)^2)]
  exact ⟨F x, by dsimp only [C] at hc; exact_mod_cast hc⟩

variable (f : Fin d ↪ Fin n) (x : Dye d M) (y : Pick d Q)

variable (R : Fin a → Finset (Fin n))
open SharpLog
lemma ok_up (hm : 0 < M) (hq : 1 < Q) (h : okSample (small f R) r x y) :
    okSample R r (dyeUp f x hm) (pickUp f y hq) := by
  refine ⟨h.1.trans ?_, Nat.add_le_add_right (count_down f R _ (fun S => triple S y)
    (fun _ => triple_down f y hq)) 5 |>.trans h.2.1,
    (count_down f R _ (fun S => dirty S x y)
      (fun _ => dirty_down f x y hm hq)).trans h.2.2⟩
  rw [← card_image_of_injective _ f.injective]
  apply card_le_of_subset
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(pick_up f y hq j).mpr (mem_filter.mp hj).2⟩

theorem sharp [NeZero n] {a₀ : ℕ} (net : Network n a₀ b)
    (he : ∀ z, net.eval z = Maximum n z)
    (S : Fin a → Finset (Fin n)) (hS : Lists net S) (hd : 2^338 ≤ d)
    (emb : ∃ f : Fin d ↪ Fin n, (rows f S).card ≤ d^2) :
    Real.sqrt d * (Real.log d - 121 * Real.log 2) * 25 / 4928 < Real.log b := by
  obtain ⟨k,u,t,hk,hu,ht,lo,hi⟩ := window hd
  apply logBound hk hu ht lo hi
  obtain ⟨e,he'⟩ := emb
  obtain ⟨E,hE⟩ := net_cost_budget (fun r => 9*r+5) (fun _ _ => le_rfl) net he S hS
  have hp : 0 < k := lt_of_lt_of_le (by decide : 0 < 1530000) hk
  have up : 0 < u := by omega
  have hr : 5 ≤ k^8 := (le_trans (by decide : 5 ≤ 1530000) hk).trans
    (Nat.le_self_pow (by decide : 8 ≠ 0) k)
  have hm : 0 < k^14 := pow_pos hp _
  have hq : 1 < 37*k^8 := by omega
  letI : NeZero (k^14) := ⟨hm.ne'⟩
  letI : NeZero (37*k^8) := ⟨(lt_trans Nat.zero_lt_one hq).ne'⟩
  refine collect (r := k^8) (L := 9*k^8+5) (okSample (small e S) (k^8)) (fun i => graph e (E i))
    (success hk lo hi he' _) ?_ (fun i => gate (graph e (E i)) _ ?_) up
  · intro x y h
    apply (hE _ _ hr (ok_up e x y S hm hq h)).trans
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      cost_down e x y hm hq (E i)) (by positivity)
  · by_cases h : light (graph e (E i)) k
    · exact Or.inl (lightCost up hu ht _ h)
    · exact Or.inr (denseCost hk hu ht _ h)
end Exchange.Counting.Blocks.Induced
end
end

section
namespace MaxWidth.Uniform
open Real
variable {n a b : ℕ}

theorem largeSharp (gain : ∀ d : ℕ, 2^338 ≤ d → 32*d ≤ n → 8*d*a ≤ n^3 →
    sqrt d * (log d - 121 * log 2) * 25 / 4928 < log b)
    {m : ℝ} (np : (0:ℝ) < n) (mn : m ≤ n) (ma : m*a ≤ (n:ℝ)^3)
    (hs : sqrt n ≤ m) (hm : 2^343 ≤ m) :
    sqrt m * log n / 6000 < log b := by
  let d := ⌊m/32⌋₊
  have hd : 2^338 ≤ d := by
    apply Nat.le_floor
    push_cast
    rw [le_div_iff (by norm_num : (0:ℝ) < 32)]
    exact le_trans (by norm_num) hm
  have dl : (1296:ℝ) ≤ d := by
    exact_mod_cast (show 1296 ≤ d from le_trans (by norm_num) hd)
  have dp : (0:ℝ) < d := by linarith only [dl]
  have low : 32*(d:ℝ) ≤ m := by
    have h : (d:ℝ) ≤ m/32 := Nat.floor_le (by positivity)
    linarith only [h]
  have high : m ≤ 36*(d:ℝ) := by
    have h : m/32 < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,dl]
  have dn : 32*d ≤ n := by exact_mod_cast low.trans mn
  have da : 8*d*a ≤ n^3 := by
    have h : 8*(d:ℝ) ≤ m := by linarith only [dp,low]
    exact_mod_cast (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg a)).trans ma
  have root : sqrt m ≤ 6 * sqrt d := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt dp.le]
    norm_num
    exact high
  have logs : log n ≤ 3 * log d := by
    have h : (n:ℝ) ≤ (d:ℝ)^3 := calc
      _ = (sqrt n)^2 := (sq_sqrt np.le).symm
      _ ≤ (36*(d:ℝ))^2 := by gcongr; exact hs.trans high
      _ = 1296*(d:ℝ)^2 := by ring
      _ ≤ (d:ℝ)*(d:ℝ)^2 := by gcongr
      _ = _ := by ring
    have l := log_le_log np h
    rw [log_pow] at l
    norm_num at l
    exact l
  apply lt_of_le_of_lt _ (gain d hd dn da)
  have no : (1:ℝ) ≤ n := by linarith only [mn,low,dl]
  calc
    _ ≤ (6 * sqrt d) * (3 * log d) / 6000 := by
      have := log_nonneg no
      gcongr
    _ ≤ _ := by
      have L := log_le_log (by positivity : 0 < (2:ℝ)^338)
        (show (2:ℝ)^338 ≤ d by exact_mod_cast hd)
      rw [log_pow] at L
      push_cast at L
      linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (d:ℝ)),
        mul_nonneg (sqrt_nonneg (d:ℝ)) (log_pos (by norm_num : (1:ℝ) < 2)).le]

end MaxWidth.Uniform
end

section
namespace MaxWidth.Uniform
open Real
variable {n a b : ℕ} [NeZero n]

theorem powerLog {a₀ : ℕ} (net : Network n a₀ b) (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Exchange.Lists net R)
    {m : ℝ} (hn : (1:ℝ) ≤ n) (hm : 0 < m) (mn : m ≤ n) (ha : m*a ≤ (n:ℝ)^3)
    (hu : 2550 ≤ sqrt m) (hs : m ≤ sqrt n ∨ (m ≤ 2^343 ∧ 2^384 ≤ (n:ℝ))) :
    sqrt m * log n / 6000 < log b := by
  let u := sqrt m / 260
  let v := sqrt n / sqrt m
  have np : (0:ℝ) < n := by linarith
  have sp := sqrt_pos.mpr hm
  have h₁ : 5 ≤ u := by dsimp [u]; linarith
  have h₂ : 1 ≤ v := (one_le_div sp).mpr (sqrt_le_sqrt mn)
  have size : (260*u*v)^2 ≤ (n:ℝ) := by
    have h : 260*u*v = sqrt n := by
      dsimp [u,v]
      field_simp
      ring
    rw [h, sq_sqrt np.le]
  have budget : 32768*u^2*a < (n:ℝ)^3 := calc
    _ = (32768/67600) * ((sqrt m)^2*a) := by dsimp [u]; ring
    _ ≤ (32768/67600) * (n:ℝ)^3 := by rw [sq_sqrt hm.le]; gcongr
    _ < _ := by linarith [show (0:ℝ) < (n:ℝ)^3 by positivity]
  let t := max 2 ⌈v⌉₊
  have ht : v ≤ (t:ℝ) := (Nat.le_ceil v).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hlog := log_lt_log (by positivity : (0:ℝ) < (t:ℝ)^⌊u⌋₊)
    (by exact_mod_cast rounded_second_widthList net he R hR h₁ h₂ size budget :
      (t:ℝ)^⌊u⌋₊ < b)
  rw [log_pow] at hlog
  have tl := log_nonneg (h₂.trans ht)
  have hv : log n ≤ 20 * log t := by
    have h := log_le_log (by linarith : 0 < v) ht
    dsimp [v] at h
    rw [log_div (by positivity) sp.ne', log_sqrt np.le, log_sqrt hm.le] at h
    rcases hs with hs | hs
    · have l := log_le_log hm hs
      rw [log_sqrt np.le] at l
      linarith only [h,l,tl]
    · have l := log_le_log hm hs.1
      have N := log_le_log (by positivity : 0 < (2:ℝ)^384) hs.2
      rw [log_pow] at l N
      push_cast at N
      norm_num at l
      linarith only [h,l,N,tl]
  have hr : sqrt m ≤ 290 * (⌊u⌋₊:ℝ) := by
    have h := Nat.lt_floor_add_one u
    dsimp [u] at h ⊢
    linarith
  apply lt_of_le_of_lt _ hlog
  calc
    _ ≤ (290 * (⌊u⌋₊:ℝ)) * (20 * log t) / 6000 := by gcongr
    _ ≤ _ := by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊u⌋₊) tl]

end MaxWidth.Uniform
end

section
namespace MaxWidth
open Real Uniform
variable {n a b : ℕ} [NeZero n]

theorem logBoundList {a₀ : ℕ} (net : Network n a₀ b) (he : ∀ x, net.eval x = Maximum n x)
    (R : Fin a → Finset (Fin n)) (hR : Exchange.Lists net R)
    (hn : 4 ≤ n) {c : ℝ} (hc : 4995 ≤ c) (price : a ≤ n^2 ∨ 6000 ≤ c) :
    sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) * log n / c < log b := by
  let m := (n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)
  have nf : (4:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have no : (1:ℝ) < n := by linarith
  have lp := log_pos no
  have mp : 0 < m := by dsimp [m]; positivity
  have mn : m ≤ n := by
    apply (div_le_iff (by positivity : 0 < max (a:ℝ) ((n:ℝ)^2))).mpr
    calc
      _ = (n:ℝ)*n^2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have ma : m*a ≤ (n:ℝ)^3 := calc
    _ ≤ m * max (a:ℝ) ((n:ℝ)^2) := mul_le_mul_of_nonneg_left (le_max_left _ _) mp.le
    _ = _ := div_mul_cancel _ (by positivity)
  have cp : 0 < c := by linarith only [hc]
  by_cases hu : sqrt m < 4611
  · apply (div_lt_iff cp).mpr
    have h := mul_lt_mul_of_pos_right hu lp
    have HB := linearLog nf (linear_second_width net he)
    have bp : 0 < log b := by linarith only [lp,HB]
    have cost := mul_le_mul_of_nonneg_right hc bp.le
    by_cases large : (2:ℝ)^16 ≤ n
    · have nb : (n:ℝ) ≤ 2*b := by exact_mod_cast linear_second_width net he
      have bn : (0:ℝ) < b := by linarith only [np,nb]
      have J := log_le_log np nb
      have K := log_le_log (by positivity : 0 < (2:ℝ)^16) large
      rw [log_mul (by norm_num) bn.ne'] at J
      rw [log_pow] at K
      push_cast at K
      linarith only [h,bp,cost,J,K]
    · have z : sqrt m ≤ 256 :=
        sqrt_le_iff.mpr ⟨by norm_num,mn.trans ((le_of_not_ge large).trans (by norm_num))⟩
      linarith only [bp,cost,HB,mul_le_mul_of_nonneg_right z lp.le]
  by_cases cheap : a ≤ n^2 ∧ 2^338 ≤ n
  · have H := Exchange.Counting.Blocks.Induced.sharp net he R hR cheap.2
      ⟨Function.Embedding.refl _,by
        classical
        unfold Exchange.Counting.Blocks.Induced.rows
        exact (Finset.card_le_of_subset (Finset.filter_subset _ _)).trans (by simpa using cheap.1)⟩
    have L := log_le_log (by positivity : 0 < (2:ℝ)^338)
      (show (2:ℝ)^338 ≤ n by exact_mod_cast cheap.2)
    rw [log_pow] at L
    push_cast at L
    calc
      _ ≤ sqrt (n:ℝ) * log n / 4995 := by gcongr; exact sqrt_le_sqrt mn
      _ < _ := lt_of_le_of_lt (by
        linarith only [mul_le_mul_of_nonneg_left L (sqrt_nonneg (n:ℝ)),
          mul_nonneg (sqrt_nonneg (n:ℝ)) lp.le]) H
  by_cases hN : (n:ℝ) ≤ 2^384
  · let r := ⌊sqrt m / 87⌋₊
    have hr : 25 ≤ r := Nat.le_floor (by push_cast; linarith)
    have hfloor : (r:ℝ) ≤ sqrt m / 87 := Nat.floor_le (by positivity)
    have hround : sqrt m ≤ (1773/20) * (r:ℝ) := by
      have h : sqrt m / 87 < (r:ℝ)+1 := Nat.lt_floor_add_one _
      have h53 : 53 ≤ r := Nat.le_floor (by push_cast; linarith)
      linarith only [h,show (53:ℝ) ≤ r by exact_mod_cast h53]
    have hs : 7569*(r:ℝ)^2 ≤ m := calc
      _ = (87*(r:ℝ))^2 := by ring
      _ ≤ (sqrt m)^2 := by gcongr; linarith
      _ = _ := sq_sqrt mp.le
    have sz : 7569*r^2 ≤ n := by exact_mod_cast hs.trans mn
    have ha : 7569*r^2*a ≤ n^3 := by
      exact_mod_cast (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg a)).trans ma
    have H := Exchange.Counting.Perm.Refined.eightList net he R hR hr sz ha
    have L := log_lt_log (by positivity : 0 < (8:ℝ)^(2*r))
      (by exact_mod_cast H : (8:ℝ)^(2*r) < b)
    rw [log_pow,show (8:ℝ) = 2^3 by norm_num,log_pow] at L
    push_cast at L
    have cut : 1773/20 * log n ≤ c * (6 * log 2) := by
      have l := log_pos (by norm_num : (1:ℝ) < 2)
      rcases price with h|h
      · have lim : (n:ℝ) ≤ 2^338 := by
          exact_mod_cast (le_of_not_ge (fun hn => cheap ⟨h,hn⟩) : n ≤ 2^338)
        have N := log_le_log np lim
        rw [log_pow] at N
        push_cast at N
        linarith only [N,l,mul_le_mul_of_nonneg_right hc l.le]
      · have N := log_le_log np hN
        rw [log_pow] at N
        push_cast at N
        linarith only [N,l,mul_le_mul_of_nonneg_right h l.le]
    apply (div_lt_iff cp).mpr
    linarith only [mul_lt_mul_of_pos_left L cp,mul_le_mul_of_nonneg_right hround lp.le,
      mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α := ℝ) r)]
  have high : 6000 ≤ c := price.resolve_left (fun h => cheap ⟨h,by
    have H : (2:ℝ)^338 ≤ n := (by norm_num : (2:ℝ)^338 ≤ 2^384).trans (le_of_not_ge hN)
    exact_mod_cast H⟩)
  apply lt_of_le_of_lt (show sqrt m * log n / c ≤ sqrt m * log n / 6000 by
    gcongr)
  by_cases hs : m ≤ sqrt n ∨ m ≤ 2^343
  · exact powerLog net he R hR no.le mp mn ma (by linarith only [hu])
      (hs.imp id (fun h => ⟨h,le_of_not_ge hN⟩))
  push_neg at hs
  exact largeSharp (fun _ hd hs ha => Exchange.Counting.Blocks.Induced.sharp net he R hR hd
      (Exchange.Counting.Blocks.Induced.restrict_exact R hs ha))
    np mn ma hs.1.le hs.2.le

theorem uniform_log_bound_sharp (net : Network n a b) (he : ∀ x, net.eval x = Maximum n x)
    (hn : 4 ≤ n) :
    sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) * log n / 38896 < log b :=
  logBoundList net he _ (Exchange.Lists.all net) hn (by norm_num) (Or.inr (by norm_num))

end MaxWidth
end

section
namespace MaxWidth
variable {n a b : ℕ} [NeZero n]

/-- A polynomial second width forces a cubic first width. The threshold
depends only quadratically on the degree. -/
theorem uniform_first_width_sharp (net : Network n a b)
    (he : ∀ x, net.eval x = Maximum n x) (hn : 4 ≤ n)
    (D : ℕ) (hb : b ≤ n^D) (hd : (38896*D)^2 ≤ n) :
    n^3 < (38896*D)^2*a := by
  have no : (1:ℝ) < n := by
    exact_mod_cast (show 1 < n from lt_of_lt_of_le (by norm_num) hn)
  have np : (0:ℝ) < n := by linarith
  have bp : (0:ℝ) < b := by
    have h : (n:ℝ) ≤ 2*b := by exact_mod_cast linear_second_width net he
    linarith
  have upper := Real.log_le_log bp (by exact_mod_cast hb : (b:ℝ) ≤ (n:ℝ)^D)
  rw [Real.log_pow] at upper
  have gap := (uniform_log_bound_sharp net he hn).trans_le upper
  have root : Real.sqrt ((n:ℝ)^3 / max (a:ℝ) ((n:ℝ)^2)) < 38896 * D := by
    apply lt_of_mul_lt_mul_right _ (Real.log_pos no).le
    linarith only [gap]
  have sq := mul_self_lt_mul_self (Real.sqrt_nonneg _) root
  rw [Real.mul_self_sqrt (by positivity), ← pow_two] at sq
  have h : n^3 < (38896*D)^2 * max a (n^2) := by
    exact_mod_cast (div_lt_iff (by positivity)).mp sq
  rcases le_total (n^2) a with ha | ha
  · rwa [max_eq_left ha] at h
  · rw [max_eq_right ha] at h
    exact (h.not_le (calc
      _ ≤ n * n^2 := Nat.mul_le_mul_right _ hd
      _ = _ := by ring)).elim

open Filter Asymptotics

/-- Direct consequence of the finite uniform estimate, independent of MaxWidth. -/
theorem uniform_superpolynomial_second_width_sharp (a : ℕ → ℕ)
    (ha : (fun n => (a n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (b : ℕ) (net : Network n (a n) b),
      (∀ x, net.eval x = Maximum n x) → n^D < b := by
  let C := (38896*D)^2
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop C,
    ha.bound (show 0 < 1 / ((C:ℝ)+1) by positivity)] with n hn hc h inst b net he
  by_contra! hb
  have lower : (n:ℝ)^3 < (C:ℝ) * (a n:ℝ) := by
    exact_mod_cast uniform_first_width_sharp net he hn D hb hc
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (a n:ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3),
      div_mul_eq_mul_div, one_mul, le_div_iff (by positivity)] at h
  linarith only [lower,h,Nat.cast_nonneg (α := ℝ) (a n)]

end MaxWidth
end
