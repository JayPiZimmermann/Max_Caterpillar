import research.sN.first_nine.ct.Core

/-!
# Six-row classification: shared lemmas on masks of real rows (`ct/Bits.lean`)

The bits of `maskOf p` (hence of `negMask`, `posMask`, `suppMask`) and the entries of
`sigOf R`, `suppList R`.  Shared by the work packages A, C, B and R.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

open BigOperators

theorem tb_sum5 : ∀ b0 b1 b2 b3 b4 : Bool,
    tb (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) 0 = b0 ∧
    tb (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) 1 = b1 ∧
    tb (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) 2 = b2 ∧
    tb (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) 3 = b3 ∧
    tb (cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0) 4 = b4 ∧
    cond b0 1 0 + cond b1 2 0 + cond b2 4 0 + cond b3 8 0 + cond b4 16 0 < 32 := by
  decide

theorem maskOf_eq (p : Fin 5 → Prop) [DecidablePred p] :
    maskOf p = cond (decide (p 0)) 1 0 + cond (decide (p 1)) 2 0 + cond (decide (p 2)) 4 0 +
      cond (decide (p 3)) 8 0 + cond (decide (p 4)) 16 0 := by
  simp only [maskOf, Fin.sum_univ_five]
  by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;> by_cases h3 : p 3 <;>
    by_cases h4 : p 4 <;> simp [h0, h1, h2, h3, h4] <;> rfl

theorem maskOf_lt (p : Fin 5 → Prop) : maskOf p < 32 := by
  classical
  rw [maskOf_eq]; exact (tb_sum5 _ _ _ _ _).2.2.2.2.2

/-- The bits `0, …, 4` of `maskOf p`. -/
theorem tb_maskOf (p : Fin 5 → Prop) (i : Fin 5) : tb (maskOf p) (i : Nat) = true ↔ p i := by
  classical
  have key := tb_sum5 (decide (p 0)) (decide (p 1)) (decide (p 2)) (decide (p 3)) (decide (p 4))
  rw [maskOf_eq]
  fin_cases i
  · show tb _ 0 = true ↔ p 0
    rw [key.1]; simp
  · show tb _ 1 = true ↔ p 1
    rw [key.2.1]; simp
  · show tb _ 2 = true ↔ p 2
    rw [key.2.2.1]; simp
  · show tb _ 3 = true ↔ p 3
    rw [key.2.2.2.1]; simp
  · show tb _ 4 = true ↔ p 4
    rw [key.2.2.2.2.1]; simp

theorem tb_of_lt {m i : Nat} (h : m < 2 ^ i) : tb m i = false := by
  rw [tb_eq, Nat.div_eq_of_lt h]; rfl

/-- The bits of `maskOf p` above the coordinates vanish. -/
theorem tb_maskOf_ge (p : Fin 5 → Prop) {i : Nat} (h : 5 ≤ i) : tb (maskOf p) i = false :=
  tb_of_lt (lt_of_lt_of_le (maskOf_lt p)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) h)))

theorem tb_negMask (a : Point 5) (i : Fin 5) : tb (negMask a) (i : Nat) = true ↔ a i < 0 :=
  tb_maskOf _ i
theorem tb_posMask (a : Point 5) (i : Fin 5) : tb (posMask a) (i : Nat) = true ↔ 0 < a i :=
  tb_maskOf _ i
theorem tb_suppMask (a : Point 5) (i : Fin 5) : tb (suppMask a) (i : Nat) = true ↔ a i ≠ 0 :=
  tb_maskOf _ i

theorem sup_sig (a : Point 5) (i : Fin 5) :
    sup (negMask a, posMask a) (i : Nat) = true ↔ a i ≠ 0 := by
  unfold sup
  rw [Bool.or_eq_true, tb_negMask, tb_posMask]
  constructor
  · rintro (h | h)
    · exact ne_of_lt h
    · exact ne_of_gt h
  · intro h
    exact lt_or_gt_of_ne h

theorem sup_sig_ge (a : Point 5) {i : Nat} (h : 5 ≤ i) :
    sup (negMask a, posMask a) i = false := by
  unfold sup
  show (tb (negMask a) i || tb (posMask a) i) = false
  rw [show tb (negMask a) i = false from tb_maskOf_ge _ h,
    show tb (posMask a) i = false from tb_maskOf_ge _ h]; rfl

theorem sigOf_length (R : Fin 6 → Point 5) : (sigOf R).length = 6 := by
  simp [sigOf]

theorem suppList_length (R : Fin 6 → Point 5) : (suppList R).length = 6 := by
  simp [suppList]

/-- The six rows of `sigOf R`, explicitly. -/
theorem sigOf_eq (R : Fin 6 → Point 5) :
    sigOf R = [(negMask (R 0), posMask (R 0)), (negMask (R 1), posMask (R 1)),
      (negMask (R 2), posMask (R 2)), (negMask (R 3), posMask (R 3)),
      (negMask (R 4), posMask (R 4)), (negMask (R 5), posMask (R 5))] := by
  simp only [sigOf, List.ofFn_succ, List.ofFn_zero]
  rfl

theorem suppList_eq (R : Fin 6 → Point 5) :
    suppList R = [suppMask (R 0), suppMask (R 1), suppMask (R 2), suppMask (R 3),
      suppMask (R 4), suppMask (R 5)] := by
  simp only [suppList, List.ofFn_succ, List.ofFn_zero]
  rfl

theorem sigOf_get? (R : Fin 6 → Point 5) (k : Fin 6) :
    (sigOf R).get? (k : Nat) = some (negMask (R k), posMask (R k)) := by
  rw [sigOf_eq]; fin_cases k <;> rfl

theorem suppList_get? (R : Fin 6 → Point 5) (k : Fin 6) :
    (suppList R).get? (k : Nat) = some (suppMask (R k)) := by
  rw [suppList_eq]; fin_cases k <;> rfl

/-- A support mask is the sum of the negative and the positive mask. -/
theorem suppMask_eq_add (a : Point 5) : suppMask a = negMask a + posMask a := by
  classical
  unfold suppMask negMask posMask
  rw [maskOf_eq, maskOf_eq, maskOf_eq]
  have h : ∀ (x : ℝ) (c : Nat), cond (decide (x ≠ 0)) c 0 =
      cond (decide (x < 0)) c 0 + cond (decide (0 < x)) c 0 := by
    intro x c
    rcases lt_trichotomy x 0 with hx | hx | hx
    · simp [hx, hx.ne, hx.le, not_lt.2 hx.le]
    · simp [hx]
    · simp [hx, hx.ne', not_lt.2 hx.le]
  rw [h (a 0), h (a 1), h (a 2), h (a 3), h (a 4)]
  ring

/-- The sum of a row over a cut. -/
theorem maskSum_eq_lin (C : Nat) (a : Point 5) :
    maskSum C a = lin a (fun i => if tb C (i : Nat) = true then 1 else 0) := by
  simp [maskSum, lin]

end MaxCaterpillar.Frontier.FirstNine.CT
