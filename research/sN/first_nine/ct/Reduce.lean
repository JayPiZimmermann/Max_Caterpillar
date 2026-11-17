import research.sN.first_nine.ct.Util

/-!
# Six-row classification, package R: reduction to a canonical family (`ct/Reduce.lean`)

* `reduction : SupportClassification → Reduction`
* `coverCard : SupportClassification → CoverCardGeFive`

All auxiliary declarations live in the namespace `CT.Reduce`.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

open BigOperators

namespace Reduce

/-! ## Padding to six rows -/

/-- The injection of the row index type into `Fin 6`. -/
def emb {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ 6) : ι → Fin 6 :=
  fun j => ⟨(Fintype.equivFin ι j : Nat), lt_of_lt_of_le (Fintype.equivFin ι j).isLt h⟩

theorem emb_inj {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ 6) : Function.Injective (emb h) := by
  intro j j' hjj
  have h1 := congrArg Fin.val hjj
  exact (Fintype.equivFin ι).injective (Fin.ext h1)

theorem emb_val_lt {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ 6) (j : ι) :
    ((emb h j : Fin 6) : Nat) < Fintype.card ι :=
  (Fintype.equivFin ι j).isLt

/-- The six padded rows: `r j` at `e j`, zero off the range of `e`. -/
def pad {ι : Type} (e : ι → Fin 6) (r : ι → Point 5) : Fin 6 → Point 5 :=
  Function.extend e r 0

theorem pad_apply {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (j : ι) : pad e r (e j) = r j :=
  he.extend_apply r 0 j

theorem pad_zero {ι : Type} (e : ι → Fin 6) (r : ι → Point 5) (k : Fin 6)
    (hk : ¬∃ j, e j = k) : pad e r k = 0 := by
  unfold pad
  rw [Function.extend_apply' _ _ _ hk]
  rfl

theorem pad_cases {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (k : Fin 6) : (∃ j, e j = k ∧ pad e r k = r j) ∨ ((¬∃ j, e j = k) ∧ pad e r k = 0) := by
  by_cases hk : ∃ j, e j = k
  · obtain ⟨j, rfl⟩ := hk
    exact Or.inl ⟨j, rfl, pad_apply he r j⟩
  · exact Or.inr ⟨hk, pad_zero e r k hk⟩

theorem pad_sum {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (h0 : ∀ j, ∑ i, r j i = 0) (k : Fin 6) : ∑ i, pad e r k i = 0 := by
  rcases pad_cases he r k with ⟨j, _, hj⟩ | ⟨_, hz⟩
  · rw [hj]; exact h0 j
  · rw [hz]; simp

theorem pad_factors {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (ell : Point 5) (hF : Factors r ell) : Factors (pad e r) ell := by
  intro x x' hx
  refine hF x x' (fun j => ?_)
  have := hx (e j)
  rwa [pad_apply he r j] at this

/-! ## Supports of zero-sum rows are admissible -/

theorem valid_bool : ∀ b0 b1 b2 b3 b4 : Bool,
    validMaskB (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) = true ∨
    (b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false) ∨
    (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false) ∨
    (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true) := by
  intro b0 b1 b2 b3 b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem valid_supp (a : Point 5) (h : ∑ i, a i = 0) : validMaskB (suppMask a) = true := by
  classical
  rw [Fin.sum_univ_five] at h
  unfold suppMask
  rw [maskOf_eq]
  rcases valid_bool (decide (a 0 ≠ 0)) (decide (a 1 ≠ 0)) (decide (a 2 ≠ 0)) (decide (a 3 ≠ 0))
    (decide (a 4 ≠ 0)) with hv | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · exact hv
  all_goals
    exfalso
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not, ne_eq] at h0 h1 h2 h3 h4
    first
      | exact h0 (by linarith)
      | exact h1 (by linarith)
      | exact h2 (by linarith)
      | exact h3 (by linarith)
      | exact h4 (by linarith)

theorem suppMask_zero : suppMask (0 : Point 5) = 0 := by
  simp [suppMask, maskOf]

/-! ## The covering conditions on masks -/

theorem all5_of (f : Nat → Bool) (h : ∀ i : Fin 5, f (i : Nat) = true) : all5 f = true := by
  unfold all5
  rw [show f 0 = true from h ⟨0, by norm_num⟩, show f 1 = true from h ⟨1, by norm_num⟩,
    show f 2 = true from h ⟨2, by norm_num⟩, show f 3 = true from h ⟨3, by norm_num⟩,
    show f 4 = true from h ⟨4, by norm_num⟩]
  rfl

theorem any5_of (f : Nat → Bool) (i : Fin 5) (h : f (i : Nat) = true) : any5 f = true := by
  unfold any5
  rcases i with ⟨i, hi⟩
  have h' : f i = true := h
  interval_cases i <;> simp [h']

theorem sat_of (q : Nat × Nat) (a : Point 5)
    (h1 : ∀ i : Fin 5, a i ≠ 0 → tb q.1 (i : Nat) = true)
    (h2 : ∃ i : Fin 5, a i ≠ 0 ∧ tb q.2 (i : Nat) = true) : sat q (suppMask a) = true := by
  unfold sat
  rw [Bool.and_eq_true]
  constructor
  · apply all5_of
    intro i
    show (!(tb (suppMask a) (i : Nat)) || tb q.1 (i : Nat)) = true
    cases hb : tb (suppMask a) (i : Nat)
    · rfl
    · rw [h1 i ((tb_suppMask a i).1 hb)]; rfl
  · obtain ⟨i, hi, hq⟩ := h2
    apply any5_of _ i
    show (tb (suppMask a) (i : Nat) && tb q.2 (i : Nat)) = true
    rw [(tb_suppMask a i).2 hi, hq]; rfl

/-- The coordinate set of a mask. -/
def setOf (m : Nat) : Finset (Fin 5) := Finset.univ.filter fun i => tb m (i : Nat) = true

theorem mem_setOf (m : Nat) (i : Fin 5) : i ∈ setOf m ↔ tb m (i : Nat) = true := by
  simp [setOf]

theorem mem_supp (a : Point 5) (i : Fin 5) : i ∈ supp a ↔ a i ≠ 0 := by
  simp [supp]

theorem c3 {ι : Type} (r : ι → Point 5) (h3 : CoverThree r) (T : Nat)
    (hT : (setOf T).card = 3) : ∃ j, sat (T, T) (suppMask (r j)) = true := by
  obtain ⟨j, hne, hsub⟩ := h3 (setOf T) hT
  have h1 : ∀ i : Fin 5, r j i ≠ 0 → tb T (i : Nat) = true := fun i hi =>
    (mem_setOf T i).1 (hsub ((mem_supp (r j) i).2 hi))
  refine ⟨j, sat_of (T, T) (r j) h1 ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact ⟨i, hi, h1 i hi⟩

theorem c4 {ι : Type} (r : ι → Point 5) (h4 : CoverFour r) (I A : Nat)
    (hI : (setOf I).card = 4) (a : Fin 5) (haI : tb I (a : Nat) = true)
    (haA : tb A (a : Nat) = true) : ∃ j, sat (I, A) (suppMask (r j)) = true := by
  obtain ⟨j, ha, hsub⟩ := h4 (setOf I) hI a ((mem_setOf I a).2 haI)
  have h1 : ∀ i : Fin 5, r j i ≠ 0 → tb I (i : Nat) = true := fun i hi =>
    (mem_setOf I i).1 (hsub ((mem_supp (r j) i).2 hi))
  exact ⟨j, sat_of (I, A) (r j) h1 ⟨a, (mem_supp (r j) a).1 ha, haA⟩⟩

theorem cover_reqs {ι : Type} (r : ι → Point 5) (h3 : CoverThree r) (h4 : CoverFour r) :
    ∀ q ∈ reqs, ∃ j, sat q (suppMask (r j)) = true := by
  intro q hq
  simp only [reqs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c3 r h3 7 (by decide)
  · exact c3 r h3 11 (by decide)
  · exact c3 r h3 13 (by decide)
  · exact c3 r h3 14 (by decide)
  · exact c3 r h3 19 (by decide)
  · exact c3 r h3 21 (by decide)
  · exact c3 r h3 22 (by decide)
  · exact c3 r h3 25 (by decide)
  · exact c3 r h3 26 (by decide)
  · exact c3 r h3 28 (by decide)
  · exact c4 r h4 15 1 (by decide) 0 (by decide) (by decide)
  · exact c4 r h4 15 2 (by decide) 1 (by decide) (by decide)
  · exact c4 r h4 15 4 (by decide) 2 (by decide) (by decide)
  · exact c4 r h4 15 8 (by decide) 3 (by decide) (by decide)
  · exact c4 r h4 23 1 (by decide) 0 (by decide) (by decide)
  · exact c4 r h4 23 2 (by decide) 1 (by decide) (by decide)
  · exact c4 r h4 23 4 (by decide) 2 (by decide) (by decide)
  · exact c4 r h4 23 16 (by decide) 4 (by decide) (by decide)
  · exact c4 r h4 27 1 (by decide) 0 (by decide) (by decide)
  · exact c4 r h4 27 2 (by decide) 1 (by decide) (by decide)
  · exact c4 r h4 27 8 (by decide) 3 (by decide) (by decide)
  · exact c4 r h4 27 16 (by decide) 4 (by decide) (by decide)
  · exact c4 r h4 29 1 (by decide) 0 (by decide) (by decide)
  · exact c4 r h4 29 4 (by decide) 2 (by decide) (by decide)
  · exact c4 r h4 29 8 (by decide) 3 (by decide) (by decide)
  · exact c4 r h4 29 16 (by decide) 4 (by decide) (by decide)
  · exact c4 r h4 30 2 (by decide) 1 (by decide) (by decide)
  · exact c4 r h4 30 4 (by decide) 2 (by decide) (by decide)
  · exact c4 r h4 30 8 (by decide) 3 (by decide) (by decide)
  · exact c4 r h4 30 16 (by decide) 4 (by decide) (by decide)

theorem mem_suppList (R : Fin 6 → Point 5) (k : Fin 6) : suppMask (R k) ∈ suppList R := by
  unfold suppList
  rw [List.mem_ofFn]
  exact ⟨k, rfl⟩

theorem of_mem_suppList (R : Fin 6 → Point 5) (m : Nat) (hm : m ∈ suppList R) :
    ∃ k, m = suppMask (R k) := by
  unfold suppList at hm
  rw [List.mem_ofFn] at hm
  obtain ⟨k, hk⟩ := hm
  exact ⟨k, hk.symm⟩

theorem pad_cover {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (h3 : CoverThree r) (h4 : CoverFour r) : coverB (suppList (pad e r)) = true := by
  unfold coverB
  rw [lall_eq, List.all_eq_true]
  intro q hq
  rw [lany_eq, List.any_eq_true]
  obtain ⟨j, hj⟩ := cover_reqs r h3 h4 q hq
  refine ⟨suppMask (pad e r (e j)), mem_suppList _ _, ?_⟩
  rw [pad_apply he r j]
  exact hj

theorem pad_valid {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (h0 : ∀ j, ∑ i, r j i = 0) : ∀ m ∈ suppList (pad e r), validMaskB m = true := by
  intro m hm
  obtain ⟨k, rfl⟩ := of_mem_suppList _ m hm
  exact valid_supp _ (pad_sum he r h0 k)

/-! ## The coordinate permutation of a flag order -/

theorem getD_lt {σ : List Nat} (h : ordOK σ = true) (i : Fin 5) : σ.getD (i : Nat) 0 < 5 := by
  have hl := ordOK_length h
  have hi : (i : Nat) < σ.length := by rw [hl]; exact i.isLt
  rw [List.getD_eq_get _ _ hi]
  exact (ordOK_mem_iff h _).1 (List.get_mem _ _ _)

theorem getD_inj {σ : List Nat} (h : ordOK σ = true) (i i' : Fin 5)
    (heq : σ.getD (i : Nat) 0 = σ.getD (i' : Nat) 0) : i = i' := by
  have hl := ordOK_length h
  have hi : (i : Nat) < σ.length := by rw [hl]; exact i.isLt
  have hi' : (i' : Nat) < σ.length := by rw [hl]; exact i'.isLt
  rw [List.getD_eq_get _ _ hi, List.getD_eq_get _ _ hi'] at heq
  have h2 := (List.Nodup.get_inj_iff (ordOK_nodup h)).1 heq
  exact Fin.ext (Fin.mk.inj_iff.1 h2)

theorem exists_perm {σ : List Nat} (h : ordOK σ = true) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, ((π i : Fin 5) : Nat) = σ.getD (i : Nat) 0 := by
  let f : Fin 5 → Fin 5 := fun i => ⟨σ.getD (i : Nat) 0, getD_lt h i⟩
  have hf : Function.Injective f := fun i i' hii => getD_inj h i i' (congrArg Fin.val hii)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => rfl⟩

/-! ## Masks under a coordinate permutation -/

theorem bits5 : ∀ b0 b1 b2 b3 b4 : Bool,
    Nat.beq ((cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) % 2) 1
      = b0 ∧
    Nat.beq ((cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) / 2 % 2) 1
      = b1 ∧
    Nat.beq ((cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) / 2 / 2 % 2) 1
      = b2 ∧
    Nat.beq
      ((cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) / 2 / 2 / 2 % 2) 1
      = b3 ∧
    Nat.beq
      ((cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) / 2 / 2 / 2 / 2 % 2)
      1 = b4 := by
  decide

theorem permMask_bool (s0 s1 s2 s3 s4 : Nat) (b0 b1 b2 b3 b4 : Bool) :
    permMask [s0, s1, s2, s3, s4]
        (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) =
      cond b0 (2 ^ s0) 0 + cond b1 (2 ^ s1) 0 + cond b2 (2 ^ s2) 0 + cond b3 (2 ^ s3) 0 +
        cond b4 (2 ^ s4) 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := bits5 b0 b1 b2 b3 b4
  simp only [permMask_cons, permMask_nil]
  rw [h0, h1, h2, h3, h4]
  ring

theorem cond_decide (P : Prop) [Decidable P] (a b : Nat) :
    cond (decide P) a b = if P then a else b := by
  by_cases h : P <;> simp [h]

open Classical in
theorem permMask_maskOf (σ : List Nat) (hσ : σ.length = 5) (p : Fin 5 → Prop) :
    permMask σ (maskOf p) = ∑ i : Fin 5, if p i then 2 ^ σ.getD (i : Nat) 0 else 0 := by
  match σ, hσ with
  | [s0, s1, s2, s3, s4], _ =>
    rw [maskOf_eq, permMask_bool, Fin.sum_univ_five]
    simp only [cond_decide]
    rfl

open Classical in
theorem maskOf_perm (π : Equiv.Perm (Fin 5)) (p : Fin 5 → Prop) :
    maskOf (fun c => p (π.symm c)) = ∑ i : Fin 5, if p i then 2 ^ ((π i : Fin 5) : Nat) else 0 := by
  unfold maskOf
  rw [← Equiv.sum_comp π (fun c => if p (π.symm c) then 2 ^ (c : Nat) else 0)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Equiv.symm_apply_apply]

theorem suppMask_perm {σ : List Nat} (h : ordOK σ = true) (π : Equiv.Perm (Fin 5))
    (hπ : ∀ i, ((π i : Fin 5) : Nat) = σ.getD (i : Nat) 0) (a : Point 5) :
    suppMask (fun c => a (π.symm c)) = permMask σ (suppMask a) := by
  show maskOf (fun c => (fun i => a i ≠ 0) (π.symm c)) = permMask σ (maskOf fun i => a i ≠ 0)
  refine (maskOf_perm π (fun i => a i ≠ 0)).trans ?_
  refine Eq.trans ?_ (permMask_maskOf σ (ordOK_length h) (fun i => a i ≠ 0)).symm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hπ i]

theorem permMask_zero (σ : List Nat) : permMask σ 0 = 0 := by
  induction σ with
  | nil => rfl
  | cons s σ ih =>
    show cond false (2 ^ s) 0 + permMask σ 0 = 0
    rw [ih]; rfl

/-! ## Linear forms and the maximum under a coordinate permutation -/

theorem lin_perm (π : Equiv.Perm (Fin 5)) (a x : Point 5) :
    lin (fun c => a (π.symm c)) x = lin a (fun i => x (π i)) := by
  show ∑ c, a (π.symm c) * x c = ∑ i, a i * x (π i)
  rw [← Equiv.sum_comp π (fun c => a (π.symm c) * x c)]
  simp only [Equiv.symm_apply_apply]

theorem max_perm (π : Equiv.Perm (Fin 5)) (x : Point 5) :
    Maximum 5 (fun i => x (π i)) = Maximum 5 x := by
  apply le_antisymm
  · exact (Maximum_le_iff _ _).2 (fun i => le_Maximum x (π i))
  · apply (Maximum_le_iff _ _).2
    intro i
    simpa only [π.apply_symm_apply] using le_Maximum (fun j => x (π j)) (π.symm i)

theorem factors_perm (π : Equiv.Perm (Fin 5)) (τ : Equiv.Perm (Fin 6)) (R0 : Fin 6 → Point 5)
    (ell : Point 5) (hF : Factors R0 ell) :
    Factors (fun k => fun c => R0 (τ k) (π.symm c)) (fun c => ell (π.symm c)) := by
  intro x x' hx
  have key := hF (fun i => x (π i)) (fun i => x' (π i)) (fun k => by
    have := hx (τ.symm k)
    simp only [lin_perm, Equiv.apply_symm_apply] at this
    exact this)
  rw [max_perm, max_perm] at key
  rw [lin_perm, lin_perm]
  exact key

/-! ## Bowties -/

theorem unit_sub_ne {i : Fin 5 → Fin 5} (hi : Function.Injective i) (a b : Fin 5) (hab : a ≠ b) :
    unitVec (i a) - unitVec (i b) ≠ (0 : Point 5) := by
  intro h
  have h1 := congrFun h (i a)
  have h2 : i a ≠ i b := fun hh => hab (hi hh)
  simp [unitVec, h2] at h1

theorem shape_ne {i : Fin 5 → Fin 5} (hi : Function.Injective i) (k : Fin 6) :
    bowtieShape i k ≠ 0 := by
  fin_cases k
  · exact unit_sub_ne hi 1 0 (by decide)
  · exact unit_sub_ne hi 2 0 (by decide)
  · exact unit_sub_ne hi 3 0 (by decide)
  · exact unit_sub_ne hi 4 0 (by decide)
  · exact unit_sub_ne hi 1 2 (by decide)
  · exact unit_sub_ne hi 3 4 (by decide)

theorem unit_sub_perm (π : Equiv.Perm (Fin 5)) (a b x : Fin 5) :
    (unitVec a - unitVec b : Point 5) (π x) =
      (unitVec (π.symm a) - unitVec (π.symm b) : Point 5) x := by
  simp only [Pi.sub_apply, unitVec, Equiv.eq_symm_apply]

theorem shape_perm (π : Equiv.Perm (Fin 5)) (i : Fin 5 → Fin 5) (k : Fin 6) (x : Fin 5) :
    bowtieShape i k (π x) = bowtieShape (fun m => π.symm (i m)) k x := by
  fin_cases k
  · exact unit_sub_perm π (i 1) (i 0) x
  · exact unit_sub_perm π (i 2) (i 0) x
  · exact unit_sub_perm π (i 3) (i 0) x
  · exact unit_sub_perm π (i 4) (i 0) x
  · exact unit_sub_perm π (i 1) (i 2) x
  · exact unit_sub_perm π (i 3) (i 4) x

theorem bowtie_back {ι : Type} {e : ι → Fin 6} (he : Function.Injective e) (r : ι → Point 5)
    (ell : Point 5) (π : Equiv.Perm (Fin 5)) (τ : Equiv.Perm (Fin 6))
    (hB : IsBowtie (fun k => fun c => pad e r (τ k) (π.symm c)) (fun c => ell (π.symm c))) :
    IsBowtie r ell := by
  obtain ⟨i, j, c, hi, hj, hc, hell, hrow⟩ := hB
  -- every padded row is nonzero, so `e` is surjective
  have hsurj : Function.Surjective e := by
    intro k
    by_contra hk
    obtain ⟨m, hm⟩ := hj.2 (τ.symm k)
    have h1 : (fun c => pad e r (τ (j m)) (π.symm c)) = c m • bowtieShape i m := hrow m
    rw [hm, Equiv.apply_symm_apply, pad_zero e r k hk] at h1
    have h2 : c m • bowtieShape i m = 0 := by
      rw [← h1]; rfl
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact (hc m).ne' h3
    · exact shape_ne hi m h3
  let E : ι ≃ Fin 6 := Equiv.ofBijective e ⟨he, hsurj⟩
  have hE : ∀ k, e (E.symm k) = k := fun k => E.apply_symm_apply k
  refine ⟨fun m => π.symm (i m), fun k => E.symm (τ (j k)), c,
    π.symm.injective.comp hi, E.symm.bijective.comp (τ.bijective.comp hj), hc, ?_, ?_⟩
  · funext x
    have h1 := congrFun hell (π x)
    simp only [Equiv.symm_apply_apply] at h1
    rw [h1]
    simp only [unitVec, Equiv.eq_symm_apply]
  · intro k
    funext x
    have h1 := congrFun (hrow k) (π x)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : r (E.symm (τ (j k))) = pad e r (τ (j k)) := by
      rw [← pad_apply he r (E.symm (τ (j k))), hE]
    rw [h2, h1, shape_perm]
    rfl

theorem families_count_bool :
    lall (fun F => Nat.ble (lsum (fun m => cond (Nat.beq m 0) 1 0) F) 1) families = true := by
  decide

theorem lsum_count (F : List Nat) :
    lsum (fun m => cond (Nat.beq m 0) 1 0) F = List.count 0 F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    show Nat.add (cond (Nat.beq a 0) 1 0) (lsum (fun m => cond (Nat.beq m 0) 1 0) F) = _
    rw [ih, List.count_cons]
    by_cases ha : a = 0
    · subst ha
      show 1 + List.count 0 F = _
      simp [Nat.add_comm]
    · have hb : Nat.beq a 0 = false := Bool.eq_false_iff.2 (fun hh => ha ((nbeq_iff a 0).1 hh))
      rw [hb]
      show 0 + List.count 0 F = _
      simp [ha, Ne.symm ha]

theorem families_count : ∀ F ∈ families, List.count 0 F ≤ 1 := by
  intro F hF
  have h := families_count_bool
  rw [lall_eq, List.all_eq_true] at h
  have h1 := h F hF
  rw [lsum_count] at h1
  exact (nble_iff _ _).1 h1

end Reduce

open Reduce in
/-- **Reduction to a canonical family.** -/
theorem reduction (h : SupportClassification) : Reduction := by
  intro ι _ r ell hcard h0 h3 h4 hF
  have he := emb_inj hcard
  obtain ⟨σ, hσ, hfam⟩ := h (suppList (pad (emb hcard) r)) (suppList_length _)
    (pad_valid he r h0) (pad_cover he r h3 h4)
  obtain ⟨π, hπ⟩ := exists_perm hσ
  obtain ⟨τ, hτ⟩ := exists_perm_ofFn_isort
    (fun k => suppMask (fun c => pad (emb hcard) r k (π.symm c)))
  refine ⟨fun k => fun c => pad (emb hcard) r (τ k) (π.symm c), fun c => ell (π.symm c),
    ?_, ?_, ?_, ?_⟩
  · intro k
    rw [← pad_sum he r h0 (τ k)]
    exact Equiv.sum_comp π.symm (pad (emb hcard) r (τ k))
  · exact factors_perm π τ _ ell (pad_factors he r ell hF)
  · have h1 : suppList (fun k => fun c => pad (emb hcard) r (τ k) (π.symm c)) =
        isort ((suppList (pad (emb hcard) r)).map (permMask σ)) := by
      have h2 : (suppList (pad (emb hcard) r)).map (permMask σ) =
          List.ofFn (fun k => suppMask (fun c => pad (emb hcard) r k (π.symm c))) := by
        unfold suppList
        rw [List.map_ofFn]
        congr 1
        funext k
        exact (suppMask_perm hσ π hπ _).symm
      rw [h2, ← hτ]
      rfl
    rw [h1]
    exact hfam
  · exact bowtie_back he r ell π τ

open Reduce in
/-- **Support count.** -/
theorem coverCard (h : SupportClassification) : CoverCardGeFive := by
  intro ι _ r h0 h3 h4
  by_contra hlt
  have hcard : Fintype.card ι ≤ 6 := by omega
  have he := emb_inj hcard
  have hout : ∀ k : Fin 6, 4 ≤ (k : Nat) → pad (emb hcard) r k = 0 := by
    intro k hk
    apply pad_zero
    rintro ⟨j, rfl⟩
    have := emb_val_lt hcard j
    omega
  obtain ⟨σ, _, hfam⟩ := h (suppList (pad (emb hcard) r)) (suppList_length _)
    (pad_valid he r h0) (pad_cover he r h3 h4)
  have hc := families_count _ hfam
  rw [(isort_perm _).count_eq, suppList_eq, hout 4 (by decide), hout 5 (by decide),
    suppMask_zero] at hc
  simp only [List.map_cons, List.map_nil, permMask_zero] at hc
  have h2 : List.count 0 [0, 0] ≤ List.count 0
      [permMask σ (suppMask (pad (emb hcard) r 0)), permMask σ (suppMask (pad (emb hcard) r 1)),
        permMask σ (suppMask (pad (emb hcard) r 2)), permMask σ (suppMask (pad (emb hcard) r 3)),
        0, 0] :=
    List.Sublist.count_le (List.sublist_append_right
      [permMask σ (suppMask (pad (emb hcard) r 0)), permMask σ (suppMask (pad (emb hcard) r 1)),
        permMask σ (suppMask (pad (emb hcard) r 2)), permMask σ (suppMask (pad (emb hcard) r 3))]
      [0, 0]) 0
  have h3' : List.count 0 [0, 0] = 2 := by decide
  rw [h3'] at h2
  exact absurd (le_trans h2 hc) (by decide)

end MaxCaterpillar.Frontier.FirstNine.CT

#print axioms MaxCaterpillar.Frontier.FirstNine.CT.reduction
#print axioms MaxCaterpillar.Frontier.FirstNine.CT.coverCard
