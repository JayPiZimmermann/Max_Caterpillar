import research.sN.wip_counts.sep66.SepConeFacts
import research.sN.wip_counts.sep66.GClass

/-! # Invariants of the five first-matrix forms, and their symmetry invariance

`InX net := StarForm net ∨ SNForm net ∨ ForkForm net`,
`InPM net := PairedForm net ∨ MixedForm net`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators MaxCaterpillar.Fiber.Count65

variable {h₂ : ℕ}

/-! ## `SP` is an equivalence -/

theorem SP.refl' (A : Mat) : SP A A :=
  ⟨fun _ => 1, fun _ => one_pos, Equiv.refl _, Equiv.refl _, fun j i => by simp⟩

theorem SP.trans' {A B C : Mat} (h1 : SP A B) (h2 : SP B C) : SP A C := by
  obtain ⟨s, hs, p, q, h⟩ := h1
  obtain ⟨s', hs', p', q', h'⟩ := h2
  refine ⟨fun j => s j * s' (p j), fun j => mul_pos (hs j) (hs' _), p.trans p',
    q.trans q', fun j i => ?_⟩
  rw [h, h']
  simp only [Equiv.trans_apply]
  ring

/-! ## Vector evaluation at numerals -/

@[simp] theorem v4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
@[simp] theorem v6_3 {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 3 = d := rfl
@[simp] theorem v6_4 {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 4 = e := rfl
@[simp] theorem v6_5 {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

/-! ## The templates as cone points -/

theorem star_eq_tplS (r : ℝ) : Star65.firstRows r = tplS 1 1 1 1 r 1 1 := by
  funext j i
  fin_cases j <;> fin_cases i <;> rfl

theorem mixed_eq_tplM (t : ℝ) : Mixed65.firstRows t = tplM 1 1 1 t 1 1 1 := by
  funext j i
  fin_cases j <;> fin_cases i <;> rfl

theorem snTemplate_eq (a b c : ℝ) (habc : a + b + c = 0) :
    StarNonroot.firstRows a b c = tplSN 1 1 1 a b c 1 1 := by
  rw [starNonroot_rows_eq']
  have h : -a - b - c = (0 : ℝ) := by linarith
  rw [h]
  funext j i
  fin_cases j <;> fin_cases i <;> rfl

theorem forkTemplate_eq (α β κ : ℝ) (hαβ : α + β = 1) :
    PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ) =
      tplF 1 1 α β α β κ 1 1 := by
  rw [fork_rows_eq]
  funext j i
  revert i
  revert j
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
    simp only [tplF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, v4_3, v6_3, v6_4, v6_5] <;> linarith

macro "eval_tpl" : tactic => `(tactic| (
  funext j i
  revert i
  revert j
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;>
    simp only [tplS, tplM, tplSN, tplF, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, v4_3, v6_3, v6_4, v6_5] <;>
    ring))

theorem scaled_tplS (s : Fin 6 → ℝ) (r : ℝ) :
    (fun j i => s j * tplS 1 1 1 1 r 1 1 j i) =
      tplS (s 0) (s 1) (s 2) (s 3) (s 3 * r) (s 4) (s 5) := by
  eval_tpl

theorem scaled_tplM (s : Fin 6 → ℝ) (t : ℝ) :
    (fun j i => s j * tplM 1 1 1 t 1 1 1 j i) =
      tplM (s 0) (s 1) (s 2) (s 3 * t) (s 3) (s 4) (s 5) := by
  eval_tpl

theorem scaled_tplSN (s : Fin 6 → ℝ) (a b c : ℝ) :
    (fun j i => s j * tplSN 1 1 1 a b c 1 1 j i) =
      tplSN (s 0) (s 1) (s 2) (s 3 * a) (s 3 * b) (s 3 * c) (s 4) (s 5) := by
  eval_tpl

theorem scaled_tplF (s : Fin 6 → ℝ) (α β κ : ℝ) :
    (fun j i => s j * tplF 1 1 α β α β κ 1 1 j i) =
      tplF (s 0) (s 1) (s 2 * α) (s 2 * β) (s 3 * α) (s 3 * β) (s 3 * κ) (s 4) (s 5) := by
  eval_tpl

theorem coneS_tpl (s0 s1 s2 s3 b s4 s5 : ℝ) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (hb : 0 ≤ b) (hb3 : b ≤ s3) (h4 : 0 ≤ s4) (h5 : 0 ≤ s5) :
    ConeS (tplS s0 s1 s2 s3 b s4 s5) := by
  refine ⟨h0, h1, h2, ?_, ?_, h4, ?_, ?_⟩
  · show 0 ≤ - -b; rw [neg_neg]; exact hb
  · show - -b ≤ s3; rw [neg_neg]; exact hb3
  · show 0 ≤ - -s5; rw [neg_neg]; exact h5
  · show tplS s0 s1 s2 s3 b s4 s5 = tplS s0 s1 s2 s3 (- -b) s4 (- -s5)
    rw [neg_neg, neg_neg]

theorem coneM_tpl (a0 a1 a2 u v a4 a5 : ℝ) (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) :
    ConeM (tplM a0 a1 a2 u v a4 a5) := by
  refine ⟨h0, h1, h2, hu, hv, h4, ?_, ?_⟩
  · show 0 ≤ - -a5; rw [neg_neg]; exact h5
  · show tplM a0 a1 a2 u v a4 a5 = tplM a0 a1 a2 u v a4 (- -a5)
    rw [neg_neg]

theorem coneSN_tpl (a0 a1 a2 a b c a4 a5 : ℝ) (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (habc : a + b + c = 0) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) :
    ConeSN (tplSN a0 a1 a2 a b c a4 a5) := by
  refine ⟨h0, h1, h2, habc, h4, ?_, ?_⟩
  · show 0 ≤ - -a5; rw [neg_neg]; exact h5
  · show tplSN a0 a1 a2 a b c a4 a5 = tplSN a0 a1 a2 a b c a4 (- -a5)
    rw [neg_neg]

theorem coneF_tpl (a0 a1 u0 u1 v0 v1 v3 a4 a5 : ℝ) (h0 : 0 ≤ a0) (h1 : 0 ≤ a1)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv30 : v0 ≤ v3)
    (hv31 : v1 ≤ v3) (hprop : v0 * u1 = v1 * u0) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) :
    ConeF (tplF a0 a1 u0 u1 v0 v1 v3 a4 a5) := by
  refine ⟨h0, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h4, ?_, ?_⟩
  · show 0 ≤ - -u0; rw [neg_neg]; exact hu0
  · show 0 ≤ - -u1; rw [neg_neg]; exact hu1
  · show 0 ≤ - -v0; rw [neg_neg]; exact hv0
  · show 0 ≤ - -v1; rw [neg_neg]; exact hv1
  · show - -v0 ≤ v3; rw [neg_neg]; exact hv30
  · show - -v1 ≤ v3; rw [neg_neg]; exact hv31
  · show -v0 * -u1 = -v1 * -u0; linarith [hprop]
  · show 0 ≤ - -a5; rw [neg_neg]; exact h5
  · show tplF a0 a1 u0 u1 v0 v1 v3 a4 a5 =
      tplF a0 a1 (- -u0) (- -u1) (- -v0) (- -v1) v3 a4 (- -a5)
    rw [neg_neg, neg_neg, neg_neg, neg_neg, neg_neg]

theorem rows_ne_of_entry (B : Mat) (h : ∀ j, ∃ i, B j i ≠ 0) : ∀ j, B j ≠ 0 :=
  fun j hz => by obtain ⟨i, hi⟩ := h j; exact hi (congrFun hz i)

/-! ## Template invariants -/

theorem starRows_not_NP2 (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : ¬ NP2 (Star65.firstRows r) := by
  rw [star_eq_tplS]
  apply coneS_not_NP2 (coneS_tpl 1 1 1 1 r 1 1 zero_le_one zero_le_one zero_le_one hr.le hr1
    zero_le_one zero_le_one)
  apply rows_ne_of_entry
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨0, by show (1 : ℝ) ≠ 0; norm_num⟩
  · exact ⟨1, by show (1 : ℝ) ≠ 0; norm_num⟩
  · exact ⟨3, by show (1 : ℝ) ≠ 0; norm_num⟩
  · exact ⟨0, by show (1 : ℝ) ≠ 0; norm_num⟩
  · exact ⟨2, by show (1 : ℝ) ≠ 0; norm_num⟩
  · exact ⟨2, by show (-1 : ℝ) ≠ 0; norm_num⟩

theorem starRows_not_R21 (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : ¬ R21 (Star65.firstRows r) := by
  rw [star_eq_tplS]
  exact coneS_not_R21 (coneS_tpl 1 1 1 1 r 1 1 zero_le_one zero_le_one zero_le_one hr.le hr1
    zero_le_one zero_le_one)

theorem filter_pos_eq (v : Fin 4 → ℝ) (S : Finset (Fin 4)) (h : ∀ i, (0 < v i ↔ i ∈ S)) :
    (Finset.univ.filter fun i => 0 < v i) = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

theorem filter_neg_eq (v : Fin 4 → ℝ) (S : Finset (Fin 4)) (h : ∀ i, (v i < 0 ↔ i ∈ S)) :
    (Finset.univ.filter fun i => v i < 0) = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

theorem mixedRows_R21 (t : ℝ) (ht : 0 < t) : R21 (Mixed65.firstRows t) := by
  refine ⟨3, ?_, ?_⟩
  · unfold posCount
    rw [filter_pos_eq _ {0, 2} (fin4_forall ?_ ?_ ?_ ?_)]
    · decide
    · exact iff_of_true (show (0 : ℝ) < t from ht) (by decide)
    · exact iff_of_false (show ¬ (0 : ℝ) < -(t + 1) by linarith) (by decide)
    · exact iff_of_true (show (0 : ℝ) < 1 from one_pos) (by decide)
    · exact iff_of_false (show ¬ (0 : ℝ) < 0 from lt_irrefl 0) (by decide)
  · unfold negCount
    rw [filter_neg_eq _ {1} (fin4_forall ?_ ?_ ?_ ?_)]
    · decide
    · exact iff_of_false (show ¬ t < 0 by linarith) (by decide)
    · exact iff_of_true (show -(t + 1) < 0 by linarith) (by decide)
    · exact iff_of_false (show ¬ (1 : ℝ) < 0 by norm_num) (by decide)
    · exact iff_of_false (show ¬ (0 : ℝ) < 0 from lt_irrefl 0) (by decide)

theorem coneM_not_NP2_int {B : Mat} (h : ConeM B) (hne : ∀ j, B j ≠ 0) (hu : 0 < B 3 0) :
    ¬ NP2 B := by
  obtain ⟨p0, p1, p2, p4, p5, _⟩ := coneM_pos h hne
  have e := coneM_ent h
  have e01 : B 0 1 = -B 0 0 := (e 0 1).trans rfl
  have e02 : B 0 2 = 0 := (e 0 2).trans rfl
  have e03 : B 0 3 = 0 := (e 0 3).trans rfl
  have e10 : B 1 0 = 0 := (e 1 0).trans rfl
  have e12 : B 1 2 = -B 1 1 := (e 1 2).trans rfl
  have e13 : B 1 3 = 0 := (e 1 3).trans rfl
  have e20 : B 2 0 = 0 := (e 2 0).trans rfl
  have e21 : B 2 1 = 0 := (e 2 1).trans rfl
  have e22 : B 2 2 = -B 2 3 := (e 2 2).trans rfl
  have e31 : B 3 1 = -(B 3 0 + B 3 2) := (e 3 1).trans rfl
  have e33 : B 3 3 = 0 := (e 3 3).trans rfl
  have e40 : B 4 0 = 0 := (e 4 0).trans rfl
  have e41 : B 4 1 = 0 := (e 4 1).trans rfl
  have e43 : B 4 3 = 0 := (e 4 3).trans rfl
  have e50 : B 5 0 = 0 := (e 5 0).trans rfl
  have e51 : B 5 1 = 0 := (e 5 1).trans rfl
  have e53 : B 5 3 = 0 := (e 5 3).trans rfl
  have n00 : B 0 0 ≠ 0 := p0.ne'
  have n11 : B 1 1 ≠ 0 := p1.ne'
  have n23 : B 2 3 ≠ 0 := p2.ne'
  have n30 : B 3 0 ≠ 0 := hu.ne'
  apply not_NP2_struct
  · refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro hj hk hp
    all_goals first
      | exact absurd hj (by decide)
      | exact absurd hk (by decide)
      | exact hp.1 rfl
      | exact hp.false_of_zero' 0 n00 e10
      | exact hp.false_of_zero' 0 n00 e20
      | exact hp.false_of_zero 0 e10 n00
      | exact hp.false_of_zero 0 e20 n00
      | exact hp.false_of_pos 0 p0 hu
      | exact hp.false_of_pos 0 hu p0
      | exact hp.false_of_zero' 1 n11 e21
      | exact hp.false_of_zero 1 e21 n11
      | exact hp.false_of_zero 0 e10 n30
      | exact hp.false_of_zero' 0 n30 e10
      | exact hp.false_of_zero 0 e20 n30
      | exact hp.false_of_zero' 0 n30 e20
      | exact hp.false_of_zero' 3 n23 e33
      | exact hp.false_of_zero 3 e33 n23
  · refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hj
    · rw [sum4, e01, e02, e03]; ring
    · rw [sum4, e10, e12, e13]; ring
    · rw [sum4, e20, e21, e22]; ring
    · rw [sum4, e31, e33, (e 3 2).trans (rfl : _ = B 3 2)]; ring
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · rw [sum4, e40, e41, e43]; simp only [zero_add, add_zero]; exact p4.ne'
  · rw [sum4, e50, e51, e53]; simp only [zero_add, add_zero]; exact p5.ne

theorem mixedRows_not_NP2 (t : ℝ) (ht : 0 < t) : ¬ NP2 (Mixed65.firstRows t) := by
  rw [mixed_eq_tplM]
  apply coneM_not_NP2_int (coneM_tpl 1 1 1 t 1 1 1 zero_le_one zero_le_one zero_le_one ht.le
    zero_le_one zero_le_one zero_le_one) _ ht
  apply rows_ne_of_entry
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨0, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  · exact ⟨1, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  · exact ⟨3, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  · exact ⟨2, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  · exact ⟨2, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  · exact ⟨2, show -(1 : ℝ) ≠ 0 by norm_num⟩

theorem tplSN_rows_ne (a0 a1 a2 a b c a4 a5 : ℝ) (h0 : 0 < a0) (h1 : 0 < a1) (h2 : 0 < a2)
    (ha : a ≠ 0) (h4 : 0 < a4) (h5 : 0 < a5) :
    ∀ j, tplSN a0 a1 a2 a b c a4 a5 j ≠ 0 := by
  apply rows_ne_of_entry
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨0, h0.ne'⟩
  · exact ⟨1, h1.ne'⟩
  · exact ⟨3, h2.ne'⟩
  · exact ⟨0, ha⟩
  · exact ⟨2, h4.ne'⟩
  · exact ⟨2, show -a5 ≠ 0 from neg_ne_zero.mpr h5.ne'⟩

theorem tplF_rows_ne (a0 a1 u0 u1 v0 v1 v3 a4 a5 : ℝ) (h0 : 0 < a0) (h1 : 0 < a1)
    (hu : 0 < u0 + u1) (hv3 : 0 < v3) (h4 : 0 < a4) (h5 : 0 < a5) :
    ∀ j, tplF a0 a1 u0 u1 v0 v1 v3 a4 a5 j ≠ 0 := by
  apply rows_ne_of_entry
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨0, h0.ne'⟩
  · exact ⟨1, h1.ne'⟩
  · exact ⟨3, hu.ne'⟩
  · exact ⟨3, hv3.ne'⟩
  · exact ⟨2, h4.ne'⟩
  · exact ⟨2, show -a5 ≠ 0 from neg_ne_zero.mpr h5.ne'⟩

theorem snTemplate_not_NP2 (a b c : ℝ) (ha : a ≠ 0) (habc : a + b + c = 0) :
    ¬ NP2 (StarNonroot.firstRows a b c) := by
  rw [snTemplate_eq a b c habc]
  exact coneSN_not_NP2 (coneSN_tpl 1 1 1 a b c 1 1 zero_le_one zero_le_one zero_le_one habc
    zero_le_one zero_le_one) (tplSN_rows_ne 1 1 1 a b c 1 1 one_pos one_pos one_pos ha
    one_pos one_pos)

theorem forkTemplate_not_NP2 (α β κ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hκ : max α β ≤ κ) :
    ¬ NP2 (PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ)) := by
  rw [forkTemplate_eq α β κ hαβ]
  have hακ : α ≤ κ := le_trans (le_max_left _ _) hκ
  have hβκ : β ≤ κ := le_trans (le_max_right _ _) hκ
  exact coneF_not_NP2 (coneF_tpl 1 1 α β α β κ 1 1 zero_le_one zero_le_one hα.le hβ.le hα.le
    hβ.le hακ hβκ (by ring) zero_le_one zero_le_one)
    (tplF_rows_ne 1 1 α β α β κ 1 1 one_pos one_pos (by linarith) (by linarith) one_pos one_pos)

theorem forkTemplate_colProp (α β κ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hκ : max α β ≤ κ) :
    ColProp (PhysicalExtraction.carrierRows (ForkExclusion.invariantRows α β κ)) := by
  rw [forkTemplate_eq α β κ hαβ]
  have hκ0 : 0 < κ := lt_of_lt_of_le hα (le_trans (le_max_left _ _) hκ)
  refine fin4_forall ?_ ?_ ?_ ?_
  · exact ⟨0, 2, by decide, show (1 : ℝ) ≠ 0 from one_ne_zero,
      show -α ≠ 0 from neg_ne_zero.mpr hα.ne'⟩
  · exact ⟨1, 2, by decide, show (1 : ℝ) ≠ 0 from one_ne_zero,
      show -β ≠ 0 from neg_ne_zero.mpr hβ.ne'⟩
  · exact ⟨0, 1, by decide, show -(1 : ℝ) ≠ 0 by norm_num, show -(1 : ℝ) ≠ 0 by norm_num⟩
  · exact ⟨2, 3, by decide, show α + β ≠ 0 by linarith, show κ ≠ 0 from hκ0.ne'⟩

/-! ## Form invariants -/

theorem PairedForm.np2 {net : Network 4 6 h₂} (h : PairedForm net) : NP2 net.W₁ := by
  obtain ⟨a, b, c, d, _, s, hs, p, q, hW⟩ := h
  exact NP2.of_SP ⟨s, hs, p, q, hW⟩ (pairedRows_NP2 a b c d)

theorem MixedForm.r21 {net : Network 4 6 h₂} (h : MixedForm net) : R21 net.W₁ := by
  obtain ⟨t, ht, c, hc, p, q, hW⟩ := h
  exact R21.of_SP ⟨c, hc, p, q, hW⟩ (mixedRows_R21 t ht)

theorem MixedForm.not_np2 {net : Network 4 6 h₂} (h : MixedForm net) : ¬ NP2 net.W₁ := by
  obtain ⟨t, ht, c, hc, p, q, hW⟩ := h
  intro hN
  exact mixedRows_not_NP2 t ht (NP2.of_SP (SP.symm ⟨c, hc, p, q, hW⟩) hN)

theorem MixedForm.not_colProp {net : Network 4 6 h₂} (h : MixedForm net) :
    ¬ ColProp net.W₁ := fun hC => (not_forms_of_columns net hC).2.1 h

theorem StarForm.not_np2 {net : Network 4 6 h₂} (h : StarForm net) : ¬ NP2 net.W₁ := by
  obtain ⟨r, hr, hr1, s, hs, p, q, hW⟩ := h
  intro hN
  exact starRows_not_NP2 r hr hr1 (NP2.of_SP (SP.symm ⟨s, hs, p, q, hW⟩) hN)

theorem StarForm.not_r21 {net : Network 4 6 h₂} (h : StarForm net) : ¬ R21 net.W₁ := by
  obtain ⟨r, hr, hr1, s, hs, p, q, hW⟩ := h
  intro hN
  exact starRows_not_R21 r hr hr1 (R21.of_SP (SP.symm ⟨s, hs, p, q, hW⟩) hN)

theorem SNForm.not_np2 {net : Network 4 6 h₂} (h : SNForm net) : ¬ NP2 net.W₁ := by
  obtain ⟨a, b, c, ha, _, _, habc, s, hs, p, q, hW⟩ := h
  intro hN
  exact snTemplate_not_NP2 a b c ha habc (NP2.of_SP (SP.symm ⟨s, hs, p, q, hW⟩) hN)

theorem SNForm.colProp {net : Network 4 6 h₂} (h : SNForm net) : ColProp net.W₁ := by
  obtain ⟨a, b, c, ha, hb, hc, habc, s, hs, p, q, hW⟩ := h
  exact ColProp.of_SP ⟨s, hs, p, q, hW⟩ (snRows_columns a b c ha hb hc habc)

theorem ForkForm.not_np2 {net : Network 4 6 h₂} (h : ForkForm net) : ¬ NP2 net.W₁ := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, _, s, hs, p, q, hW⟩ := h
  intro hN
  exact forkTemplate_not_NP2 α β κ hα hβ hαβ hκ (NP2.of_SP (SP.symm ⟨s, hs, p, q, hW⟩) hN)

theorem ForkForm.colProp {net : Network 4 6 h₂} (h : ForkForm net) : ColProp net.W₁ := by
  obtain ⟨α, β, κ, hα, hβ, hαβ, hκ, _, s, hs, p, q, hW⟩ := h
  exact ColProp.of_SP ⟨s, hs, p, q, hW⟩ (forkTemplate_colProp α β κ hα hβ hαβ hκ)

/-! ## The two sides -/

def InX (net : Network 4 6 h₂) : Prop := StarForm net ∨ SNForm net ∨ ForkForm net

def InPM (net : Network 4 6 h₂) : Prop := PairedForm net ∨ MixedForm net

theorem inX_inPM_disjoint (net : Network 4 6 h₂) : ¬ (InX net ∧ InPM net) := by
  rintro ⟨hX, hP | hM⟩
  · rcases hX with h | h | h
    · exact h.not_np2 hP.np2
    · exact h.not_np2 hP.np2
    · exact h.not_np2 hP.np2
  · rcases hX with h | h | h
    · exact h.not_r21 hM.r21
    · exact hM.not_colProp h.colProp
    · exact hM.not_colProp h.colProp

/-- `NP2` characterizes the paired form among exact networks. -/
theorem pairedForm_of_np2 (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (h : NP2 net.W₁) : PairedForm net := by
  rcases max4_six_first_matrix_forms net hnet with hP | hM | hS | hSN | hF
  · exact hP
  · exact absurd h hM.not_np2
  · exact absurd h hS.not_np2
  · exact absurd h hSN.not_np2
  · exact absurd h hF.not_np2

/-- An exact network that is neither paired nor mixed is in `X`. -/
theorem inX_of_not_PM (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x)
    (hP : ¬ PairedForm net) (hM : ¬ MixedForm net) : InX net := by
  rcases max4_six_first_matrix_forms net hnet with h | h | h | h | h
  · exact absurd h hP
  · exact absurd h hM
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem inX_or_inPM (net : Network 4 6 h₂) (hnet : ∀ x, net.eval x = Maximum 4 x) :
    InX net ∨ InPM net := by
  rcases max4_six_first_matrix_forms net hnet with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))

/-! ## Transfer along `SP` -/

theorem InX.of_SP {net net' : Network 4 6 h₂} (hSP : SP net.W₁ net'.W₁) (h : InX net') :
    InX net := by
  rcases h with ⟨r, hr, hr1, h⟩ | ⟨a, b, c, ha, hb, hc, habc, h⟩ |
      ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, h⟩
  · exact Or.inl ⟨r, hr, hr1, SP.trans' hSP h⟩
  · exact Or.inr (Or.inl ⟨a, b, c, ha, hb, hc, habc, SP.trans' hSP h⟩)
  · exact Or.inr (Or.inr ⟨α, β, κ, hα, hβ, hαβ, hκ, hκ1, SP.trans' hSP h⟩)

theorem InPM.of_SP {net net' : Network 4 6 h₂} (hSP : SP net.W₁ net'.W₁) (h : InPM net') :
    InPM net := by
  rcases h with ⟨a, b, c, d, hd, h⟩ | ⟨t, ht, h⟩
  · exact Or.inl ⟨a, b, c, d, hd, SP.trans' hSP h⟩
  · exact Or.inr ⟨t, ht, SP.trans' hSP h⟩

end MaxCaterpillar.Fiber.WipSep66
