import research.sN.first_nine.ct.Util

/-!
# Six-row classification, package A: flag points and the fiber slope (`ct/Flag.lean`)

* `fiber_slope` (**S1**): at a point where no nonzero row vanishes and the maximum is attained
  at a single coordinate `a`, every direction annihilated by the rows that are positive there
  has `lin ell v = v a`.
* `flag_point` (**S2**): for a flag `(ord, P)` the point `q i = ± B ^ rank i` with `B` large
  has its unique maximum at `winner P ord`, no nonzero row vanishes at it, and every row that
  is positive at it is active in the sign computation `activeList ord P (sigOf R)`.
* `flagCell : FlagCell`.

All auxiliary declarations are in the namespace `CT.Flag`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

open BigOperators

namespace Flag

/-! ## Rank and sign of a coordinate in a flag -/

/-- The rank of the coordinate `i` in `ord`: the number of entries after it (`0` if absent). -/
def rk : List Nat → Nat → Nat
  | [], _ => 0
  | j :: t, i => if i = j then t.length else rk t i

theorem rk_cons (j : Nat) (t : List Nat) (i : Nat) :
    rk (j :: t) i = if i = j then t.length else rk t i := rfl

theorem rk_lt : ∀ (t : List Nat) (i : Nat), i ∈ t → rk t i < t.length
  | [], i, h => absurd h (List.not_mem_nil i)
  | j :: t, i, h => by
    rw [rk_cons, List.length_cons]
    by_cases hij : i = j
    · rw [if_pos hij]; exact Nat.lt_succ_self _
    · rw [if_neg hij]
      exact Nat.lt_succ_of_lt (rk_lt t i ((List.mem_cons.1 h).resolve_left hij))

/-- The sign of the coordinate `i` at the flag point. -/
def sg (P i : Nat) : ℝ := if tb P i = true then 1 else -1

theorem abs_sg (P i : Nat) : |sg P i| = 1 := by
  unfold sg; split_ifs <;> simp

theorem sg_le (P i : Nat) : sg P i ≤ 1 := by
  unfold sg; split_ifs <;> norm_num

theorem neg_le_sg (P i : Nat) : -1 ≤ sg P i := by
  unfold sg; split_ifs <;> norm_num

/-- The value of the flag point at the coordinate `i`. -/
def val (B : ℝ) (P : Nat) (ord : List Nat) (i : Nat) : ℝ := sg P i * B ^ rk ord i

/-! ## The leader of a row has the highest rank in its support -/

theorem leader_spec (S : Nat → Bool) : ∀ ord : List Nat, (∃ i ∈ ord, S i = true) →
    leader S ord ∈ ord ∧ S (leader S ord) = true ∧
      ∀ i ∈ ord, S i = true → i ≠ leader S ord → rk ord i < rk ord (leader S ord)
  | [], h => by
    obtain ⟨i, hi, _⟩ := h
    exact absurd hi (List.not_mem_nil i)
  | j :: t, h => by
    rw [leader_cons]
    by_cases hS : S j = true
    · rw [hS]
      show j ∈ j :: t ∧ S j = true ∧
        ∀ i ∈ j :: t, S i = true → i ≠ j → rk (j :: t) i < rk (j :: t) j
      refine ⟨List.mem_cons_self _ _, hS, fun i hi _ hne => ?_⟩
      rw [rk_cons, rk_cons, if_neg hne, if_pos rfl]
      exact rk_lt t i ((List.mem_cons.1 hi).resolve_left hne)
    · have hSf : S j = false := by simpa using hS
      have h' : ∃ i ∈ t, S i = true := by
        obtain ⟨i, hi, hSi⟩ := h
        rcases List.mem_cons.1 hi with e | hi
        · rw [e] at hSi; exact absurd hSi hS
        · exact ⟨i, hi, hSi⟩
      obtain ⟨hm, hSl, hlow⟩ := leader_spec S t h'
      have hne : leader S t ≠ j := by
        intro e; rw [e] at hSl; exact hS hSl
      rw [hSf]
      show leader S t ∈ j :: t ∧ S (leader S t) = true ∧
        ∀ i ∈ j :: t, S i = true → i ≠ leader S t → rk (j :: t) i < rk (j :: t) (leader S t)
      refine ⟨List.mem_cons_of_mem _ hm, hSl, fun i hi hSi hil => ?_⟩
      have hij : i ≠ j := by
        intro e; rw [e] at hSi; exact hS hSi
      rw [rk_cons, rk_cons, if_neg hij, if_neg hne]
      exact hlow i ((List.mem_cons.1 hi).resolve_left hij) hSi hil

/-! ## The winner is the unique maximal coordinate -/

theorem winner_spec (B : ℝ) (hB : 1 < B) (P : Nat) :
    ∀ ord : List Nat, ord ≠ [] → ord.Nodup →
      ∀ i ∈ ord, i ≠ winner P ord → val B P ord i < val B P ord (winner P ord)
  | [], h, _ => absurd rfl h
  | [j], _, _ => by
    intro i hi hne
    rw [winner_single] at hne
    exact absurd (List.mem_singleton.1 hi) hne
  | j :: j' :: t, _, hnd => by
    intro i hi hne
    have hB0 : (0 : ℝ) < B := by linarith
    have hnd' : (j' :: t).Nodup := (List.nodup_cons.1 hnd).2
    have hj : j ∉ j' :: t := (List.nodup_cons.1 hnd).1
    have hwm : winner P (j' :: t) ∈ j' :: t := winner_mem P (j' :: t) (List.cons_ne_nil _ _)
    have hpow : ∀ x ∈ j' :: t, B ^ rk (j' :: t) x < B ^ (j' :: t).length := fun x hx =>
      pow_lt_pow_right hB (rk_lt _ x hx)
    have hval : ∀ x ∈ j' :: t, val B P (j :: j' :: t) x = val B P (j' :: t) x := by
      intro x hx
      have hxj : x ≠ j := fun e => hj (e ▸ hx)
      unfold val; rw [rk_cons, if_neg hxj]
    have hvj : val B P (j :: j' :: t) j = sg P j * B ^ (j' :: t).length := by
      unfold val; rw [rk_cons, if_pos rfl]
    rw [winner_cons] at hne ⊢
    by_cases hP : tb P j = true
    · rw [hP] at hne ⊢
      have hne' : i ≠ j := hne
      show val B P (j :: j' :: t) i < val B P (j :: j' :: t) j
      have hi' : i ∈ j' :: t := (List.mem_cons.1 hi).resolve_left hne'
      rw [hval i hi', hvj]
      have h1 := hpow i hi'
      have hs : sg P j = 1 := if_pos hP
      have hs' := sg_le P i
      have hpos : 0 < B ^ rk (j' :: t) i := pow_pos hB0 _
      rw [hs, one_mul]
      unfold val
      nlinarith [mul_nonneg (sub_nonneg.2 hs') hpos.le]
    · have hPf : tb P j = false := by simpa using hP
      rw [hPf] at hne ⊢
      have hne' : i ≠ winner P (j' :: t) := hne
      show val B P (j :: j' :: t) i < val B P (j :: j' :: t) (winner P (j' :: t))
      rw [hval _ hwm]
      rcases List.mem_cons.1 hi with e | hi'
      · rw [e, hvj]
        have hs : sg P j = -1 := if_neg hP
        have h1 := hpow _ hwm
        have hs' := neg_le_sg P (winner P (j' :: t))
        have hpos : 0 < B ^ rk (j' :: t) (winner P (j' :: t)) := pow_pos hB0 _
        rw [hs]
        unfold val
        nlinarith [mul_nonneg (sub_nonneg.2 hs') hpos.le]
      · rw [hval i hi']
        exact winner_spec B hB P (j' :: t) (List.cons_ne_nil _ _) hnd' i hi' hne'

/-! ## The leading term dominates -/

theorem lead_bound (a : Point 5) (rkf : Fin 5 → ℕ) (s : Fin 5 → ℝ) (hs : ∀ i, |s i| = 1)
    (B : ℝ) (hB : 1 < B) (L : Fin 5)
    (hlow : ∀ i, i ≠ L → a i ≠ 0 → rkf i < rkf L) (hBL : ∑ i, |a i| < B * |a L|) :
    |lin a (fun i => s i * B ^ rkf i) - a L * s L * B ^ rkf L| < |a L| * B ^ rkf L := by
  have hB0 : 0 < B := by linarith
  have hsum : lin a (fun i => s i * B ^ rkf i) - a L * s L * B ^ rkf L =
      ∑ i, if i = L then 0 else a i * (s i * B ^ rkf i) := by
    have h1 : ∀ i, (if i = L then 0 else a i * (s i * B ^ rkf i)) =
        a i * (s i * B ^ rkf i) - (if i = L then a i * (s i * B ^ rkf i) else 0) := by
      intro i
      by_cases h : i = L <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
    unfold lin
    ring
  have hP : 0 < B ^ rkf L / B := div_pos (pow_pos hB0 _) hB0
  rw [hsum]
  calc |∑ i, if i = L then 0 else a i * (s i * B ^ rkf i)|
      ≤ ∑ i, |if i = L then 0 else a i * (s i * B ^ rkf i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |a i| * (B ^ rkf L / B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i = L
        · rw [if_pos hi, abs_zero]
          exact mul_nonneg (abs_nonneg _) hP.le
        · rw [if_neg hi]
          by_cases h0 : a i = 0
          · rw [h0, zero_mul, abs_zero, zero_mul]
          · rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos (pow_pos hB0 _)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [le_div_iff hB0, ← pow_succ']
            exact pow_le_pow_right hB.le (hlow i hi h0)
    _ = (∑ i, |a i|) * (B ^ rkf L / B) := by rw [Finset.sum_mul]
    _ < (B * |a L|) * (B ^ rkf L / B) := mul_lt_mul_of_pos_right hBL hP
    _ = |a L| * B ^ rkf L := by field_simp; ring

theorem lead_sign (a : Point 5) (rkf : Fin 5 → ℕ) (s : Fin 5 → ℝ) (hs : ∀ i, |s i| = 1)
    (B : ℝ) (hB : 1 < B) (L : Fin 5) (hL : a L ≠ 0)
    (hlow : ∀ i, i ≠ L → a i ≠ 0 → rkf i < rkf L) (hBL : ∑ i, |a i| < B * |a L|) :
    lin a (fun i => s i * B ^ rkf i) ≠ 0 ∧
      (0 < lin a (fun i => s i * B ^ rkf i) → 0 < a L * s L) := by
  have h := lead_bound a rkf s hs B hB L hlow hBL
  have hc : |a L * s L| = |a L| := by rw [abs_mul, hs, mul_one]
  have hc0 : a L * s L ≠ 0 := by
    intro e
    rw [e, abs_zero] at hc
    exact hL (abs_eq_zero.1 hc.symm)
  have hP : 0 < B ^ rkf L := pow_pos (by linarith) _
  rw [← hc] at h
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    have hx : lin a (fun i => s i * B ^ rkf i) < 0 := by linarith
    exact ⟨hx.ne, fun h0 => absurd h0 (not_lt.2 hx.le)⟩
  · rw [abs_of_pos hpos] at h1 h2
    have hx : 0 < lin a (fun i => s i * B ^ rkf i) := by linarith
    exact ⟨hx.ne', fun _ => hpos⟩

/-! ## A base that dominates every row -/

theorem exists_B (R : Fin 6 → Point 5) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ k L, R k L ≠ 0 → ∑ i, |R k i| < B * |R k L| := by
  have hnn : ∀ k' L', 0 ≤ (∑ i, |R k' i|) / |R k' L'| := fun k' L' =>
    div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (abs_nonneg _)
  have hS : 0 ≤ ∑ k, ∑ L, (∑ i, |R k i|) / |R k L| :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun L _ => hnn k L
  refine ⟨2 + ∑ k, ∑ L, (∑ i, |R k i|) / |R k L|, by linarith, ?_⟩
  intro k L hL
  have hpos : 0 < |R k L| := abs_pos.2 hL
  have h1 : (∑ i, |R k i|) / |R k L| ≤ ∑ k, ∑ L, (∑ i, |R k i|) / |R k L| :=
    calc (∑ i, |R k i|) / |R k L| ≤ ∑ L', (∑ i, |R k i|) / |R k L'| :=
          Finset.single_le_sum (f := fun L' => (∑ i, |R k i|) / |R k L'|)
            (fun L' _ => hnn k L') (Finset.mem_univ L)
      _ ≤ ∑ k, ∑ L, (∑ i, |R k i|) / |R k L| :=
          Finset.single_le_sum (f := fun k' => ∑ L', (∑ i, |R k' i|) / |R k' L'|)
            (fun k' _ => Finset.sum_nonneg fun L' _ => hnn k' L') (Finset.mem_univ k)
  calc ∑ i, |R k i| = (∑ i, |R k i|) / |R k L| * |R k L| := (div_mul_cancel _ hpos.ne').symm
    _ < (2 + ∑ k, ∑ L, (∑ i, |R k i|) / |R k L|) * |R k L| :=
        mul_lt_mul_of_pos_right (by linarith) hpos

/-! ## Reading off the active list -/

theorem getD_active (R : Fin 6 → Point 5) (ord : List Nat) (P : Nat) (k : Fin 6) :
    (activeList ord P (sigOf R)).getD (k : Nat) false =
      rowActive ord P (negMask (R k), posMask (R k)) := by
  rw [sigOf_eq]
  fin_cases k <;> rfl

end Flag

/-! ## The package theorems -/

section

open Filter Topology

/-- **S1.** Fiber slope at a point where no nonzero row vanishes and the maximum is unique. -/
theorem fiber_slope (R : Fin 6 → Point 5) (ell : Point 5) (hF : Factors R ell)
    (q : Point 5) (a : Fin 5) (hq : ∀ k, R k ≠ 0 → lin (R k) q ≠ 0)
    (ha : ∀ i, i ≠ a → q i < q a) (v : Point 5)
    (hv : ∀ k, 0 < lin (R k) q → lin (R k) v = 0) : lin ell v = v a := by
  have hfeat : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ j, relu (lin (R j) (q + ε • v)) = relu (lin (R j) q) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h0 : R j = 0
    · exact Filter.eventually_of_forall fun ε => by
        rw [h0, lin_zero_left, lin_zero_left]
    rcases lt_or_gt_of_ne (hq j h0) with hj | hj
    · filter_upwards [eventually_small (lin (R j) v) (neg_pos.2 hj)] with ε hε
      rw [lin_add_right, lin_smul_right,
        relu_of_nonpos (by linarith [(abs_lt.1 hε).2]), relu_of_nonpos hj.le]
    · exact Filter.eventually_of_forall fun ε => by
        rw [lin_add_right, lin_smul_right, hv j hj, mul_zero, add_zero]
  have hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (q + ε • v) i ≤ (q + ε • v) a := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : i = a
    · subst i
      exact Filter.eventually_of_forall fun ε => le_rfl
    · filter_upwards [eventually_small (v i - v a) (sub_pos.2 (ha i hi))] with ε hε
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(abs_lt.1 hε).2]
  have hall := hfeat.and (hmax.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε))
  obtain ⟨ε, hεfeat, hεmax, hε⟩ := hall.exists
  have hq0 : Maximum 5 q = q a :=
    Maximum_eq_of q (q a) a rfl fun i => by
      by_cases hi : i = a
      · subst i; exact le_rfl
      · exact (ha i hi).le
  have hqε : Maximum 5 (q + ε • v) = q a + ε * v a := Maximum_eq_of _ _ a rfl hεmax
  have h := hF (q + ε • v) q hεfeat
  rw [hq0, hqε, lin_add_right, lin_smul_right] at h
  have h2 : ε * (v a - lin ell v) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hε.ne'
  · linarith

end

/-- **S2.** The flag point of `(ord, P)`: unique maximum at the predicted winner, no nonzero
row vanishes, and every positive row is active in the sign computation. -/
theorem flag_point (R : Fin 6 → Point 5) (ord : List Nat) (P : Nat) (hord : ordOK ord = true) :
    ∃ (q : Point 5) (a : Fin 5), (a : Nat) = winner P ord ∧ (∀ i, i ≠ a → q i < q a) ∧
      (∀ k, R k ≠ 0 → lin (R k) q ≠ 0) ∧
      ∀ k : Fin 6, 0 < lin (R k) q →
        (activeList ord P (sigOf R)).getD (k : Nat) false = true := by
  obtain ⟨B, hB2, hBR⟩ := Flag.exists_B R
  have hB1 : (1 : ℝ) < B := by linarith
  have hlt : winner P ord < 5 := winner_lt hord P
  have hmem : ∀ i : Fin 5, (i : Nat) ∈ ord := fun i => (ordOK_mem_iff hord _).2 i.2
  have hne : ord ≠ [] := by
    intro h0
    have := ordOK_length hord
    rw [h0] at this
    exact absurd this (by decide)
  have key : ∀ k, R k ≠ 0 →
      lin (R k) (fun i : Fin 5 => Flag.sg P i * B ^ Flag.rk ord i) ≠ 0 ∧
        (0 < lin (R k) (fun i : Fin 5 => Flag.sg P i * B ^ Flag.rk ord i) →
          rowActive ord P (negMask (R k), posMask (R k)) = true) := by
    intro k hk
    obtain ⟨i0, hi0⟩ : ∃ i, R k i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hk (funext h)
    obtain ⟨hLm, hSL, hlow⟩ := Flag.leader_spec (sup (negMask (R k), posMask (R k))) ord
      ⟨(i0 : Nat), hmem i0, (sup_sig (R k) i0).2 hi0⟩
    have hL5 : leader (sup (negMask (R k), posMask (R k))) ord < 5 :=
      (ordOK_mem_iff hord _).1 hLm
    have haL : R k ⟨leader (sup (negMask (R k), posMask (R k))) ord, hL5⟩ ≠ 0 :=
      (sup_sig (R k) ⟨_, hL5⟩).1 hSL
    have hl := Flag.lead_sign (R k) (fun i => Flag.rk ord i) (fun i => Flag.sg P i)
      (fun i => Flag.abs_sg P i) B hB1 ⟨_, hL5⟩ haL
      (fun i hiL hai => hlow i (hmem i) ((sup_sig (R k) i).2 hai)
        (fun e => hiL (Fin.ext e)))
      (hBR k _ haL)
    refine ⟨hl.1, fun hpos => ?_⟩
    have hc := hl.2 hpos
    show cond (tb P (leader (sup (negMask (R k), posMask (R k))) ord))
      (tb (posMask (R k)) (leader (sup (negMask (R k), posMask (R k))) ord))
      (tb (negMask (R k)) (leader (sup (negMask (R k), posMask (R k))) ord)) = true
    by_cases hP : tb P (leader (sup (negMask (R k), posMask (R k))) ord) = true
    · rw [hP]
      have hs : Flag.sg P (leader (sup (negMask (R k), posMask (R k))) ord) = 1 := if_pos hP
      have hc' : 0 < R k ⟨leader (sup (negMask (R k), posMask (R k))) ord, hL5⟩ := by
        have hc2 : 0 < R k ⟨leader (sup (negMask (R k), posMask (R k))) ord, hL5⟩ *
            Flag.sg P (leader (sup (negMask (R k), posMask (R k))) ord) := hc
        rw [hs, mul_one] at hc2
        exact hc2
      exact (tb_posMask (R k) ⟨_, hL5⟩).2 hc'
    · have hPf : tb P (leader (sup (negMask (R k), posMask (R k))) ord) = false := by
        simpa using hP
      rw [hPf]
      have hs : Flag.sg P (leader (sup (negMask (R k), posMask (R k))) ord) = -1 := if_neg hP
      have hc' : R k ⟨leader (sup (negMask (R k), posMask (R k))) ord, hL5⟩ < 0 := by
        have hc2 : 0 < R k ⟨leader (sup (negMask (R k), posMask (R k))) ord, hL5⟩ *
            Flag.sg P (leader (sup (negMask (R k), posMask (R k))) ord) := hc
        rw [hs] at hc2
        linarith
      exact (tb_negMask (R k) ⟨_, hL5⟩).2 hc'
  refine ⟨fun i => Flag.sg P i * B ^ Flag.rk ord i, ⟨winner P ord, hlt⟩, rfl, ?_,
    fun k hk => (key k hk).1, fun k hpos => ?_⟩
  · intro i hi
    have hne' : (i : Nat) ≠ winner P ord := fun e => hi (Fin.ext e)
    exact Flag.winner_spec B hB1 P ord hne (ordOK_nodup hord) i (hmem i) hne'
  · by_cases hk : R k = 0
    · rw [hk, lin_zero_left] at hpos
      exact absurd hpos (lt_irrefl _)
    · rw [Flag.getD_active]
      exact (key k hk).2 hpos

theorem flagCell : FlagCell := by
  intro R ell hF ord P hord v hv
  obtain ⟨q, a, ha, hmax, hq, hact⟩ := flag_point R ord P hord
  have h := fiber_slope R ell hF q a hq hmax v (fun k hk => hv k (hact k hk))
  rw [h, ← ha]
  simp [pt]

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.fiber_slope
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.flag_point
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.flagCell
