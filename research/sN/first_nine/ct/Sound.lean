import research.sN.first_nine.ct.Util

/-!
# Six-row classification: soundness of the certificate checker (`ct/Sound.lean`)

Package C.  `checkerSound : FlagCell → CheckerSound`.

For fixed real zero-sum rows `R` and a linear form `ell` the invariant `Sound.Inv R ell s`
says that every fact stored in the checker state `s` is true; it holds for `State.init` and is
preserved by every `step (sigOf R)`.  All auxiliary declarations live in `CT.Sound`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

open BigOperators

namespace Sound

/-! ## Booleans -/

theorem all5_iff (f : Nat → Bool) : all5 f = true ↔ ∀ i : Fin 5, f (i : Nat) = true := by
  unfold all5
  simp only [Bool.and_eq_true]
  constructor
  · intro h i
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · intro h
    exact ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩

theorem any5_iff (f : Nat → Bool) : any5 f = true ↔ ∃ i : Fin 5, f (i : Nat) = true := by
  unfold any5
  simp only [Bool.or_eq_true]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem bsame_iff (x y : Bool) : bsame x y = true ↔ x = y := by
  cases x <;> cases y <;> decide

theorem b2n_cast_inj (x y : Bool) (h : ((b2n x : ℕ) : ℝ) = ((b2n y : ℕ) : ℝ)) : x = y := by
  have h' : b2n x = b2n y := by exact_mod_cast h
  revert h'
  cases x <;> cases y <;> decide

theorem tb_zero (i : Nat) : tb 0 i = false :=
  tb_of_lt (Nat.pos_pow_of_pos i (by decide))

/-! ## Indicator vectors, `lin`, `pt`, `maskSum` -/

/-- The indicator vector of a cut. -/
def ind (C : Nat) : Point 5 := fun i => if tb C (i : Nat) = true then (1 : ℝ) else 0

/-- `v - t • 1_C`, written pointwise. -/
def shift (v : Point 5) (t : ℝ) (C : Nat) : Point 5 := fun i => v i - t * ind C i

theorem maskSum_ind (C : Nat) (a : Point 5) : maskSum C a = lin a (ind C) :=
  maskSum_eq_lin C a

theorem lin_shift (a v : Point 5) (t : ℝ) (C : Nat) :
    lin a (shift v t C) = lin a v - t * maskSum C a := by
  rw [maskSum_ind]
  unfold lin
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show a i * (v i - t * ind C i) = a i * v i - t * (a i * ind C i)
  ring

theorem pt_ind (C : Nat) {a : Nat} (ha : a < 5) : pt (ind C) a = ((b2n (tb C a) : ℕ) : ℝ) := by
  unfold pt
  rw [dif_pos ha]
  show (if tb C a = true then (1 : ℝ) else 0) = _
  cases hc : tb C a
  · simp [b2n]
  · simp [b2n]

theorem pt_shift (v : Point 5) (t : ℝ) (C a : Nat) :
    pt (shift v t C) a = pt v a - t * pt (ind C) a := by
  unfold pt
  by_cases ha : a < 5
  · rw [dif_pos ha, dif_pos ha, dif_pos ha]; rfl
  · rw [dif_neg ha, dif_neg ha, dif_neg ha]; ring

theorem maskSum_zero (a : Point 5) : maskSum 0 a = 0 := by
  unfold maskSum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [tb_zero]; rfl

/-- A zero-sum row that does not cross the cut is orthogonal to its indicator vector. -/
theorem lin_ind_of_noCross (C : Nat) (a : Point 5) (hz : ∑ i, a i = 0)
    (h : noCross C (negMask a, posMask a) = true) : lin a (ind C) = 0 := by
  unfold noCross at h
  rw [Bool.or_eq_true, all5_iff, all5_iff] at h
  rcases h with h | h
  · rw [← hz]
    unfold lin
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : a i = 0
    · rw [ha, zero_mul]
    · have h1 := h i
      rw [(sup_sig a i).2 ha] at h1
      have hc : tb C (i : Nat) = true := by simpa using h1
      show a i * (if tb C (i : Nat) = true then (1 : ℝ) else 0) = a i
      rw [if_pos hc, mul_one]
  · unfold lin
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : a i = 0
    · rw [ha, zero_mul]
    · have h1 := h i
      rw [(sup_sig a i).2 ha] at h1
      have hc : tb C (i : Nat) = false := by simpa using h1
      show a i * (if tb C (i : Nat) = true then (1 : ℝ) else 0) = 0
      rw [hc]; simp

/-- A row that is one-signed on the cut has nonzero sum over the cut. -/
theorem maskSum_ne_of_oneSigned (C : Nat) (a : Point 5)
    (h : oneSigned C (negMask a, posMask a) = true) : maskSum C a ≠ 0 := by
  unfold oneSigned at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, all5_iff, all5_iff, any5_iff,
    any5_iff] at h
  unfold maskSum
  rcases h with ⟨hall, i0, hi0⟩ | ⟨hall, i0, hi0⟩
  · apply ne_of_gt
    have : ∑ _i : Fin 5, (0 : ℝ) < ∑ i : Fin 5, if tb C (i : Nat) = true then a i else 0 := by
      apply Finset.sum_lt_sum
      · intro i _
        cases hc : tb C (i : Nat)
        · simp
        · have h1 := hall i
          rw [hc] at h1
          have h2 : ¬ tb (negMask a) (i : Nat) = true := by simpa using h1
          rw [tb_negMask] at h2
          simpa using not_lt.1 h2
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        rw [Bool.and_eq_true] at hi0
        rw [if_pos hi0.2]
        exact (tb_posMask a i0).1 hi0.1
    simpa using this
  · apply ne_of_lt
    have : (∑ i : Fin 5, if tb C (i : Nat) = true then a i else 0) < ∑ _i : Fin 5, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        cases hc : tb C (i : Nat)
        · simp
        · have h1 := hall i
          rw [hc] at h1
          have h2 : ¬ tb (posMask a) (i : Nat) = true := by simpa using h1
          rw [tb_posMask] at h2
          simpa using not_lt.1 h2
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        rw [Bool.and_eq_true] at hi0
        rw [if_pos hi0.2]
        exact (tb_negMask a i0).1 hi0.1
    simpa using this

/-! ## Lists -/

theorem allRows_get (p : SRow → Bool) :
    ∀ (A : List Bool) (M : List SRow), allRows p A M = true →
      ∀ (k : Nat) (r : SRow), M.get? k = some r → A.getD k false = true → p r = true
  | [], _, _, k, _, _, hA => by
    rw [List.getD_nil] at hA; exact absurd hA (by decide)
  | _ :: _, [], _, k, r, hM, _ => by
    rw [List.get?_nil] at hM; exact absurd hM (by simp)
  | b :: A, r' :: M, h, k, r, hM, hA => by
    rw [allRows_cons, Bool.and_eq_true] at h
    cases k with
    | zero =>
      rw [List.getD_cons_zero] at hA
      rw [List.get?_cons_zero, Option.some.injEq] at hM
      have h1 := h.1
      rw [hA, hM] at h1
      simpa using h1
    | succ k =>
      rw [List.getD_cons_succ] at hA
      rw [List.get?_cons_succ] at hM
      exact allRows_get p A M h.2 k r hM hA

/-- `allRows` on the sign profile of six real rows. -/
theorem allRows_sig (p : SRow → Bool) (A : List Bool) (R : Fin 6 → Point 5)
    (h : allRows p A (sigOf R) = true) (k : Fin 6) (hk : A.getD (k : Nat) false = true) :
    p (negMask (R k), posMask (R k)) = true :=
  allRows_get p A (sigOf R) h k _ (sigOf_get? R k) hk

theorem getD_zipOr : ∀ (A B : List Bool) (k : Nat), k < A.length → k < B.length →
    (List.zipWith or A B).getD k false = (A.getD k false || B.getD k false)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: A, b :: B, 0, _, _ => rfl
  | a :: A, b :: B, k + 1, h1, h2 => by
    rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_zipOr A B k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem getD_set_ne (A : List Bool) {j k : Nat} (h : j ≠ k) :
    (A.set j false).getD k false = A.getD k false := by
  rw [List.getD_eq_get?, List.getD_eq_get?, List.get?_set_ne _ _ h]

theorem sig_get?_lt (R : Fin 6 → Point 5) {j : Nat} {r : SRow}
    (h : lget? (sigOf R) j = some r) : j < 6 := by
  rw [lget?_eq] at h
  by_contra hj
  rw [List.get?_eq_none.2 (by rw [sigOf_length]; exact not_lt.1 hj)] at h
  exact absurd h (by simp)

theorem mem_of_lget? {α : Type} {l : List α} {i : Nat} {x : α} (h : lget? l i = some x) :
    x ∈ l := by
  rw [lget?_eq] at h; exact List.get?_mem h

theorem mem_lapp_single {α : Type} (l : List α) (x y : α) :
    y ∈ lapp l [x] ↔ y ∈ l ∨ y = x := by
  rw [lapp_eq, List.mem_append, List.mem_singleton]

/-! ## The invariant -/

/-- `v` is orthogonal to the rows of the set `A`. -/
def Orth (R : Fin 6 → Point 5) (A : List Bool) (v : Point 5) : Prop :=
  ∀ k : Fin 6, A.getD (k : Nat) false = true → lin (R k) v = 0

/-- Every fact stored in the state is true. -/
structure Inv (R : Fin 6 → Point 5) (ell : Point 5) (s : State) : Prop where
  cells : ∀ A a, (A, a) ∈ s.cells →
    A.length = 6 ∧ a < 5 ∧ ∀ v, Orth R A v → lin ell v = pt v a
  pairs : ∀ A a b, (A, a, b) ∈ s.pairs →
    A.length = 6 ∧ a < 5 ∧ b < 5 ∧ ∀ v, Orth R A v → pt v a = pt v b
  eqs : ∀ C rhs, (C, rhs) ∈ s.eqs → maskSum C ell = ((rhs : ℕ) : ℝ)
  contra : s.contra = false

theorem inv_init (R : Fin 6 → Point 5) (ell : Point 5) : Inv R ell State.init where
  cells := fun _ _ h => absurd h (List.not_mem_nil _)
  pairs := fun _ _ _ h => absurd h (List.not_mem_nil _)
  eqs := fun _ _ h => absurd h (List.not_mem_nil _)
  contra := rfl

variable {R : Fin 6 → Point 5} {ell : Point 5} {s : State}

theorem Inv.addCell (h : Inv R ell s) {A : List Bool} {a : Nat} (hA : A.length = 6)
    (ha : a < 5) (hv : ∀ v, Orth R A v → lin ell v = pt v a) :
    Inv R ell ⟨lapp s.cells [(A, a)], s.pairs, s.eqs, s.contra⟩ where
  cells := fun A' a' hm => by
    rcases (mem_lapp_single _ _ _).1 hm with hm | hm
    · exact h.cells A' a' hm
    · rw [Prod.mk.injEq] at hm
      rw [hm.1, hm.2]; exact ⟨hA, ha, hv⟩
  pairs := h.pairs
  eqs := h.eqs
  contra := h.contra

theorem Inv.addPair (h : Inv R ell s) {A : List Bool} {a b : Nat} (hA : A.length = 6)
    (ha : a < 5) (hb : b < 5) (hv : ∀ v, Orth R A v → pt v a = pt v b) :
    Inv R ell ⟨s.cells, lapp s.pairs [(A, a, b)], s.eqs, s.contra⟩ where
  cells := h.cells
  pairs := fun A' a' b' hm => by
    rcases (mem_lapp_single _ _ _).1 hm with hm | hm
    · exact h.pairs A' a' b' hm
    · rw [Prod.mk.injEq, Prod.mk.injEq] at hm
      rw [hm.1, hm.2.1, hm.2.2]; exact ⟨hA, ha, hb, hv⟩
  eqs := h.eqs
  contra := h.contra

theorem Inv.addEq (h : Inv R ell s) {C rhs : Nat} {c : Bool}
    (he : maskSum C ell = ((rhs : ℕ) : ℝ)) (hc : c = false) :
    Inv R ell ⟨s.cells, s.pairs, lapp s.eqs [(C, rhs)], c⟩ where
  cells := h.cells
  pairs := h.pairs
  eqs := fun C' rhs' hm => by
    rcases (mem_lapp_single _ _ _).1 hm with hm | hm
    · exact h.eqs C' rhs' hm
    · rw [Prod.mk.injEq] at hm
      rw [hm.1, hm.2]; exact he
  contra := hc

/-! ## Geometric core of the steps -/

/-- The indicator vector of a cut crossed by no row of `A` is orthogonal to the rows of `A`. -/
theorem orth_ind (hz : ∀ k, ∑ i, R k i = 0) {A : List Bool} {C : Nat}
    (h : allRows (noCross C) A (sigOf R) = true) : Orth R A (ind C) := fun k hk =>
  lin_ind_of_noCross C (R k) (hz k) (allRows_sig _ A R h k hk)

/-- Peeling: a vector orthogonal to the rows of `A` except `j` can be shifted along the cut
to a vector orthogonal to all rows of `A`. -/
theorem peel (hz : ∀ k, ∑ i, R k i = 0) {A : List Bool} {C j : Nat} {r : SRow}
    (hr : lget? (sigOf R) j = some r) (hone : oneSigned C r = true)
    (hall : allRows (noCross C) (lset A j false) (sigOf R) = true)
    (v : Point 5) (hv : Orth R (lset A j false) v) :
    ∃ t : ℝ, Orth R A (shift v t C) := by
  have hj : j < 6 := sig_get?_lt R hr
  have hr' : r = (negMask (R ⟨j, hj⟩), posMask (R ⟨j, hj⟩)) := by
    have h1 := sigOf_get? R ⟨j, hj⟩
    rw [lget?_eq] at hr
    have h2 : (sigOf R).get? j = some (negMask (R ⟨j, hj⟩), posMask (R ⟨j, hj⟩)) := h1
    rw [hr] at h2
    exact Option.some.inj h2
  rw [hr'] at hone
  have hne : maskSum C (R ⟨j, hj⟩) ≠ 0 := maskSum_ne_of_oneSigned C _ hone
  rw [lset_eq] at hall hv
  refine ⟨lin (R ⟨j, hj⟩) v / maskSum C (R ⟨j, hj⟩), fun k hk => ?_⟩
  rw [lin_shift]
  by_cases hkj : (k : Nat) = j
  · have hk' : k = ⟨j, hj⟩ := Fin.ext hkj
    rw [hk', div_mul_cancel _ hne, sub_self]
  · have hk2 : (A.set j false).getD (k : Nat) false = true := by
      rw [getD_set_ne A (Ne.symm hkj)]; exact hk
    have h0 : maskSum C (R k) = 0 := by
      rw [maskSum_ind]; exact orth_ind hz hall k hk2
    rw [hv k hk2, h0, mul_zero, sub_zero]

theorem length_lset (A : List Bool) (j : Nat) : (lset A j false).length = A.length := by
  rw [lset_eq, List.length_set]

/-! ## Linear combinations of equations (`Step.derive`) -/

theorem cnt_nil (eqs : List (Nat × Nat)) (i : Nat) : cnt eqs i [] = 0 := rfl
theorem cnt_cons (eqs : List (Nat × Nat)) (i e : Nat) (L : List Nat) :
    cnt eqs i (e :: L) = b2n (tb (lgetD eqs e (0, 0)).1 i) + cnt eqs i L := rfl
theorem rsum_nil (eqs : List (Nat × Nat)) : rsum eqs [] = 0 := rfl
theorem rsum_cons (eqs : List (Nat × Nat)) (e : Nat) (L : List Nat) :
    rsum eqs (e :: L) = (lgetD eqs e (0, 0)).2 + rsum eqs L := rfl

theorem maskSum_eq_b2n (C : Nat) (a : Point 5) :
    maskSum C a = ∑ i : Fin 5, a i * ((b2n (tb C (i : Nat)) : ℕ) : ℝ) := by
  unfold maskSum
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hc : tb C (i : Nat)
  · simp [b2n]
  · simp [b2n]

theorem lgetD_holds {eqs : List (Nat × Nat)}
    (h : ∀ C rhs, (C, rhs) ∈ eqs → maskSum C ell = ((rhs : ℕ) : ℝ)) (e : Nat) :
    maskSum (lgetD eqs e (0, 0)).1 ell = (((lgetD eqs e (0, 0)).2 : ℕ) : ℝ) := by
  rw [lgetD_eq, List.getD_eq_get?]
  cases hg : eqs.get? e with
  | none =>
    show maskSum 0 ell = ((0 : ℕ) : ℝ)
    rw [maskSum_zero, Nat.cast_zero]
  | some q =>
    exact h q.1 q.2 (List.get?_mem hg)

theorem comb_eq {eqs : List (Nat × Nat)}
    (h : ∀ C rhs, (C, rhs) ∈ eqs → maskSum C ell = ((rhs : ℕ) : ℝ)) :
    ∀ L : List Nat,
      ∑ i : Fin 5, ell i * ((cnt eqs (i : Nat) L : ℕ) : ℝ) = ((rsum eqs L : ℕ) : ℝ)
  | [] => by
    simp only [cnt_nil, rsum_nil, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
  | e :: L => by
    simp only [cnt_cons, rsum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [comb_eq h L, ← maskSum_eq_b2n, lgetD_holds h e]

theorem derive_sound {eqs : List (Nat × Nat)}
    (h : ∀ C rhs, (C, rhs) ∈ eqs → maskSum C ell = ((rhs : ℕ) : ℝ))
    {C m rhs : Nat} {L L' : List Nat} (hd : deriveOK eqs C m rhs L L' = true) :
    maskSum C ell = ((rhs : ℕ) : ℝ) := by
  unfold deriveOK at hd
  rw [Bool.and_eq_true, Bool.and_eq_true, nne_iff, all5_iff, nbeq_iff] at hd
  obtain ⟨⟨hm, hi⟩, hr⟩ := hd
  have hi' : ∀ i : Fin 5,
      m * b2n (tb C (i : Nat)) + cnt eqs (i : Nat) L' = cnt eqs (i : Nat) L :=
    fun i => (nbeq_iff _ _).1 (hi i)
  have hr' : m * rhs + rsum eqs L' = rsum eqs L := hr
  have h1 := comb_eq h L
  have h2 := comb_eq h L'
  have h3 : ∑ i : Fin 5, ell i * ((cnt eqs (i : Nat) L : ℕ) : ℝ) =
      (m : ℝ) * maskSum C ell + ∑ i : Fin 5, ell i * ((cnt eqs (i : Nat) L' : ℕ) : ℝ) := by
    rw [maskSum_eq_b2n, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hi' i]
    push_cast
    ring
  have h4 : ((rsum eqs L : ℕ) : ℝ) = (m : ℝ) * (rhs : ℝ) + ((rsum eqs L' : ℕ) : ℝ) := by
    rw [← hr']; push_cast; ring
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h5 : (m : ℝ) * maskSum C ell = (m : ℝ) * (rhs : ℝ) := by linarith
  exact mul_left_cancel₀ hm' h5

/-! ## One step -/

theorem step_inv (hFC : FlagCell) (hz : ∀ k, ∑ i, R k i = 0) (hF : Factors R ell)
    (hInv : Inv R ell s) (st : Step) : Inv R ell (step (sigOf R) s st) := by
  cases st with
  | flag ord P =>
    show Inv R ell (cond (ordOK ord) _ s)
    cases hord : ordOK ord
    · exact hInv
    · refine hInv.addCell ?_ (winner_lt hord P) (hFC R ell hF ord P hord)
      unfold activeList
      rw [lmap_eq, List.length_map, sigOf_length]
  | cellEq c C =>
    simp only [step]
    split
    · exact hInv
    · rename_i A a hc
      obtain ⟨_, ha, hcell⟩ := hInv.cells A a (mem_of_lget? hc)
      cases hall : allRows (noCross C) A (sigOf R)
      · exact hInv
      · refine hInv.addEq ?_ hInv.contra
        rw [maskSum_ind, hcell _ (orth_ind hz hall), pt_ind C ha]
  | cellPeel c j e =>
    simp only [step]
    split
    · rename_i A a r C rhs hc hr he
      obtain ⟨hA, ha, hcell⟩ := hInv.cells A a (mem_of_lget? hc)
      have heq := hInv.eqs C rhs (mem_of_lget? he)
      cases hcond : (Nat.beq rhs (b2n (tb C a)) && oneSigned C r &&
          allRows (noCross C) (lset A j false) (sigOf R))
      · exact hInv
      · rw [Bool.and_eq_true, Bool.and_eq_true, nbeq_iff] at hcond
        obtain ⟨⟨hrhs, hone⟩, hall⟩ := hcond
        refine hInv.addCell ((length_lset A j).trans hA) ha fun v hv => ?_
        obtain ⟨t, ht⟩ := peel hz hr hone hall v hv
        have h1 := hcell _ ht
        rw [lin_shift, pt_shift, pt_ind C ha, heq, hrhs] at h1
        linarith
    · exact hInv
  | pair c d =>
    simp only [step]
    split
    · rename_i A a B b hc hd
      obtain ⟨hA, ha, hcellA⟩ := hInv.cells A a (mem_of_lget? hc)
      obtain ⟨hB, hb, hcellB⟩ := hInv.cells B b (mem_of_lget? hd)
      have hget : ∀ k : Fin 6, (lzipOr A B).getD (k : Nat) false =
          (A.getD (k : Nat) false || B.getD (k : Nat) false) := fun k => by
        rw [lzipOr_eq]
        exact getD_zipOr A B k (by rw [hA]; exact k.2) (by rw [hB]; exact k.2)
      refine hInv.addPair ?_ ha hb fun v hv => ?_
      · rw [lzipOr_eq, List.length_zipWith, hA, hB]; rfl
      · have hvA : Orth R A v := fun k hk => hv k (by rw [hget k, hk]; rfl)
        have hvB : Orth R B v := fun k hk => hv k (by rw [hget k, hk, Bool.or_true])
        rw [← hcellA v hvA, ← hcellB v hvB]
    · exact hInv
  | pairPeel p j C =>
    simp only [step]
    split
    · rename_i A a b r hp hr
      obtain ⟨hA, ha, hb, hpair⟩ := hInv.pairs A a b (mem_of_lget? hp)
      cases hcond : (bsame (tb C a) (tb C b) && oneSigned C r &&
          allRows (noCross C) (lset A j false) (sigOf R))
      · exact hInv
      · rw [Bool.and_eq_true, Bool.and_eq_true, bsame_iff] at hcond
        obtain ⟨⟨hsame, hone⟩, hall⟩ := hcond
        refine hInv.addPair ((length_lset A j).trans hA) ha hb fun v hv => ?_
        obtain ⟨t, ht⟩ := peel hz hr hone hall v hv
        have h1 := hpair _ ht
        rw [pt_shift, pt_shift, pt_ind C ha, pt_ind C hb, hsame] at h1
        linarith
    · exact hInv
  | pairCut p C =>
    simp only [step]
    split
    · exact hInv
    · rename_i A a b hp
      obtain ⟨_, ha, hb, hpair⟩ := hInv.pairs A a b (mem_of_lget? hp)
      cases hcond : (!bsame (tb C a) (tb C b) && allRows (noCross C) A (sigOf R))
      · exact hInv
      · exfalso
        rw [Bool.and_eq_true] at hcond
        have h1 := hpair _ (orth_ind hz hcond.2)
        rw [pt_ind C ha, pt_ind C hb] at h1
        have h2 := (bsame_iff _ _).2 (b2n_cast_inj _ _ h1)
        rw [h2] at hcond
        exact absurd hcond.1 (by decide)
  | derive C m rhs L L' =>
    show Inv R ell (cond (deriveOK s.eqs C m rhs L L') _ s)
    cases hd : deriveOK s.eqs C m rhs L L'
    · exact hInv
    · have he := derive_sound hInv.eqs hd
      refine hInv.addEq he ?_
      rw [hInv.contra, Bool.false_or]
      cases hC : Nat.beq C 0
      · rfl
      · rw [(nbeq_iff _ _).1 hC, maskSum_zero] at he
        have hrhs : rhs = 0 := by exact_mod_cast he.symm
        rw [hrhs]; rfl

theorem run_inv (hFC : FlagCell) (hz : ∀ k, ∑ i, R k i = 0) (hF : Factors R ell) :
    ∀ (steps : List Step) (s : State), Inv R ell s →
      Inv R ell (List.foldl (step (sigOf R)) s steps)
  | [], _, h => h
  | st :: steps, _, h => run_inv hFC hz hF steps _ (step_inv hFC hz hF h st)

end Sound

/-- **Soundness of the certificate checker** (package C). -/
theorem checkerSound (h : FlagCell) : CheckerSound := by
  intro R ell hz hF steps
  have hInv : Sound.Inv R ell (runSteps (sigOf R) steps State.init) := by
    unfold runSteps
    rw [lfoldl_eq]
    exact Sound.run_inv h hz hF steps _ (Sound.inv_init R ell)
  exact ⟨hInv.contra, fun q hq => hInv.eqs q.1 q.2 hq⟩

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.checkerSound
