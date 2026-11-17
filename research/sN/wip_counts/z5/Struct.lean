import research.sN.wip_counts.z5.Cls
import research.sN.wip_counts.normal73z2.Code

/-! # z5 / Struct: the rows read by the comparison neuron

`comparator_rows` : under `NoProp`, every row read by the comparison neuron is a multiple of
`e_r - e_s` or lies in the plane `span(e_p - e_q, ν₃)` of a zero-sum vector `ν₃` with
`ν₃_p + ν₃_q ≠ 0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Classical MaxCaterpillar MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 MaxCaterpillar.Fiber.WipNormal73z2

variable {nt : ZNet 4 7 3} (D : Z5Data nt)

/-- The data of the comparison neuron. -/
structure CompData (nt : ZNet 4 7 3) (D : Z5Data nt) (c : Fin 3) (p q r s : Fin 4) : Prop where
  hpq : p ≠ q
  hpr : p ≠ r
  hps : p ≠ s
  hqr : q ≠ r
  hqs : q ≠ s
  hrs : r ≠ s
  hdc : 0 < nt.d c
  hWa : nt.W c D.a = 0
  hWb : nt.W c D.b = 0
  hΦ : ∀ x, nt.d c * preact nt c x = max (x p) (x q) - max (x r) (x s)

/-- The rows of the identity `d_c G_c - Φ = 0`. -/
noncomputable def cRows (c : Fin 3) (p q r s : Fin 4) : Fin 7 ⊕ Fin 2 → Point 4 :=
  Sum.elim (fun j => if nt.W c j = 0 then 0 else nt.A j)
    ![unitVec p - unitVec q, unitVec r - unitVec s]

noncomputable def cWts (c : Fin 3) : Fin 7 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun j => nt.d c * nt.W c j) ![-1, 1]

lemma sum_unit_diff (i k : Fin 4) : ∑ l, (unitVec i - unitVec k : Point 4) l = 0 := by
  simp [Finset.sum_sub_distrib, unitVec]

lemma cRows_sum {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) :
    ∀ i, ∑ l, cRows (nt := nt) c p q r s i l = 0 := by
  intro i
  rcases i with j | k
  · show ∑ l, (if nt.W c j = 0 then (0 : Point 4) else nt.A j) l = 0
    by_cases hj : nt.W c j = 0
    · simp [hj]
    · simp only [hj, if_false]
      have ha : j ≠ D.a := fun e => hj (by rw [e]; exact C.hWa)
      have hb : j ≠ D.b := fun e => hj (by rw [e]; exact C.hWb)
      exact D.hz j ha hb
  · fin_cases k
    · exact sum_unit_diff p q
    · exact sum_unit_diff r s

lemma cRows_zero {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) (x : Point 4) :
    shal (cRows (nt := nt) c p q r s) (cWts (nt := nt) c) Finset.univ
      (unitVec s - unitVec q) x = 0 := by
  unfold shal
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  have e1 : ∑ j, cWts (nt := nt) c (Sum.inl j) * relu (lin (cRows (nt := nt) c p q r s
      (Sum.inl j)) x) = nt.d c * preact nt c x := by
    unfold preact
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show nt.d c * nt.W c j * relu (lin (if nt.W c j = 0 then (0 : Point 4) else nt.A j) x) =
      nt.d c * (nt.W c j * relu (lin (nt.A j) x))
    by_cases hj : nt.W c j = 0
    · rw [hj]; ring
    · rw [if_neg hj]; ring
  rw [e1, C.hΦ x]
  show lin (unitVec s - unitVec q) x + (max (x p) (x q) - max (x r) (x s) +
      ((-1 : ℝ) * relu (lin (unitVec p - unitVec q) x) +
        (1 : ℝ) * relu (lin (unitVec r - unitVec s) x))) = 0
  simp only [lin_sub_left', lin_unitVec_left]
  rw [max_eq_relu_add', max_eq_relu_add']
  ring

/-- Kink identity for one direction. -/
lemma kink_dir {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) (m : Point 4)
    (hm : ∑ i, m i = 0) (hm0 : m ≠ 0) (x : Point 4) :
    (∑ j, if (∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) = κ • m) then
        nt.d c * nt.W c j * |lin (cRows (nt := nt) c p q r s (Sum.inl j)) x| else 0) +
      ((if (∃ κ : ℝ, unitVec p - unitVec q = κ • m) then -|x p - x q| else 0) +
       (if (∃ κ : ℝ, unitVec r - unitVec s = κ • m) then |x r - x s| else 0)) = 0 := by
  have h := class_kink_zero (cRows (nt := nt) c p q r s) (cWts (nt := nt) c) Finset.univ
    (unitVec s - unitVec q) (cRows_sum D C) (cRows_zero D C) m hm hm0 x
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fin.sum_univ_two] at h
  convert h using 2
  · show _ = (if ∃ κ : ℝ, unitVec p - unitVec q = κ • m then (-1 : ℝ) *
      |lin (unitVec p - unitVec q) x| else 0) + (if ∃ κ : ℝ, unitVec r - unitVec s = κ • m then
      (1 : ℝ) * |lin (unitVec r - unitVec s) x| else 0)
    simp only [lin_sub_left', lin_unitVec_left]
    split_ifs <;> ring

lemma cRows_inl {c : Fin 3} {p q r s : Fin 4} (j : Fin 7) (hj : nt.W c j ≠ 0) :
    cRows (nt := nt) c p q r s (Sum.inl j) = nt.A j := by
  show (if nt.W c j = 0 then (0 : Point 4) else nt.A j) = nt.A j
  rw [if_neg hj]

lemma cRows_inl_zero {c : Fin 3} {p q r s : Fin 4} (j : Fin 7) (hj : nt.W c j = 0) :
    cRows (nt := nt) c p q r s (Sum.inl j) = 0 := by
  show (if nt.W c j = 0 then (0 : Point 4) else nt.A j) = 0
  rw [if_pos hj]

lemma not_par_rs_pq (p q r s : Fin 4) (hpr : p ≠ r) (hqr : q ≠ r) (hrs : r ≠ s) :
    ¬ ∃ κ : ℝ, (unitVec r - unitVec s : Point 4) = κ • (unitVec p - unitVec q) := by
  rintro ⟨κ, hκ⟩
  have := congrFun hκ r
  simp [unitVec, hpr.symm, hqr.symm, hrs] at this

lemma exists_ne_of_sum {f : Fin 7 → ℝ} (j : Fin 7) (hf : ∑ k, f k = 0) (hj : f j ≠ 0) :
    ∃ k, k ≠ j ∧ f k ≠ 0 := by
  by_contra hno
  push_neg at hno
  rw [Finset.sum_eq_single j (fun k _ hk => hno k hk) (by simp)] at hf
  exact hj hf

/-- A row of the comparison neuron along `e_p - e_q`. -/
lemma pq_row {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) :
    ∃ j, nt.W c j ≠ 0 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ nt.A j = κ • (unitVec p - unitVec q) := by
  have hm : ∑ i, (unitVec p - unitVec q : Point 4) i = 0 := sum_unit_diff p q
  have hm0 : (unitVec p - unitVec q : Point 4) ≠ 0 := by
    intro h0
    have := congrFun h0 p
    simp [unitVec, C.hpq] at this
  have e := kink_dir D C _ hm hm0 (unitVec p)
  rw [if_pos ⟨1, (one_smul ℝ _).symm⟩, if_neg (not_par_rs_pq p q r s C.hpr C.hqr C.hrs)] at e
  simp only [unitVec, if_true, if_neg C.hpq.symm] at e
  have hs : ∑ j, (if (∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) =
      κ • (unitVec p - unitVec q)) then nt.d c * nt.W c j *
      |lin (cRows (nt := nt) c p q r s (Sum.inl j)) (unitVec p)| else 0) ≠ 0 := by
    intro h0
    rw [h0] at e
    norm_num at e
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  by_cases hc : ∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) = κ • (unitVec p - unitVec q)
  · rw [if_pos hc] at hj
    have hW : nt.W c j ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at hj; exact hj rfl
    obtain ⟨κ, hκ⟩ := hc
    rw [cRows_inl j hW] at hκ
    refine ⟨j, hW, κ, ?_, hκ⟩
    intro h0
    rw [cRows_inl j hW, hκ, h0, zero_smul, lin_zero_left, abs_zero, mul_zero] at hj
    exact hj rfl
  · rw [if_neg hc] at hj
    exact absurd rfl hj

/-- A row of the comparison neuron along `e_r - e_s`. -/
lemma rs_row {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) :
    ∃ j, nt.W c j ≠ 0 ∧ ∃ κ : ℝ, κ ≠ 0 ∧ nt.A j = κ • (unitVec r - unitVec s) := by
  have hm : ∑ i, (unitVec r - unitVec s : Point 4) i = 0 := sum_unit_diff r s
  have hm0 : (unitVec r - unitVec s : Point 4) ≠ 0 := by
    intro h0
    have := congrFun h0 r
    simp [unitVec, C.hrs] at this
  have hnp : ¬ ∃ κ : ℝ, (unitVec p - unitVec q : Point 4) = κ • (unitVec r - unitVec s) := by
    rintro ⟨κ, hκ⟩
    have := congrFun hκ p
    simp [unitVec, C.hpq, C.hpr, C.hps] at this
  have e := kink_dir D C _ hm hm0 (unitVec r)
  rw [if_neg hnp, if_pos ⟨1, (one_smul ℝ _).symm⟩] at e
  simp only [unitVec, if_true, if_neg C.hrs.symm] at e
  have hs : ∑ j, (if (∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) =
      κ • (unitVec r - unitVec s)) then nt.d c * nt.W c j *
      |lin (cRows (nt := nt) c p q r s (Sum.inl j)) (unitVec r)| else 0) ≠ 0 := by
    intro h0
    rw [h0] at e
    norm_num at e
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  by_cases hc : ∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) = κ • (unitVec r - unitVec s)
  · rw [if_pos hc] at hj
    have hW : nt.W c j ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at hj; exact hj rfl
    obtain ⟨κ, hκ⟩ := hc
    rw [cRows_inl j hW] at hκ
    refine ⟨j, hW, κ, ?_, hκ⟩
    intro h0
    rw [cRows_inl j hW, hκ, h0, zero_smul, lin_zero_left, abs_zero, mul_zero] at hj
    exact hj rfl
  · rw [if_neg hc] at hj
    exact absurd rfl hj

/-- **Partners.** A row of the comparison neuron off the two roots has an opposite partner. -/
lemma partner {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) (hnp : NoProp nt)
    (j : Fin 7) (hW : nt.W c j ≠ 0)
    (hp : ¬ ∃ κ : ℝ, nt.A j = κ • (unitVec p - unitVec q))
    (hr : ¬ ∃ κ : ℝ, nt.A j = κ • (unitVec r - unitVec s)) :
    ∃ j', j' ≠ j ∧ nt.W c j' ≠ 0 ∧ ∃ κ : ℝ, κ < 0 ∧ nt.A j' = κ • nt.A j := by
  have ha : j ≠ D.a := fun e => hW (by rw [e]; exact C.hWa)
  have hb : j ≠ D.b := fun e => hW (by rw [e]; exact C.hWb)
  have hm : ∑ i, nt.A j i = 0 := D.hz j ha hb
  have hm0 : nt.A j ≠ 0 := fun h0 => hp ⟨0, by rw [h0, zero_smul]⟩
  obtain ⟨i, hi⟩ : ∃ i, nt.A j i ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hm0 (funext hno)
  have hpq' : ¬ ∃ κ : ℝ, (unitVec p - unitVec q : Point 4) = κ • nt.A j := by
    rintro ⟨κ, hκ⟩
    have hκ0 : κ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hκ
      have := congrFun hκ p
      simp [unitVec, C.hpq] at this
    exact hp ⟨κ⁻¹, by rw [hκ, smul_smul, inv_mul_cancel hκ0, one_smul]⟩
  have hrs' : ¬ ∃ κ : ℝ, (unitVec r - unitVec s : Point 4) = κ • nt.A j := by
    rintro ⟨κ, hκ⟩
    have hκ0 : κ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hκ
      have := congrFun hκ r
      simp [unitVec, C.hrs] at this
    exact hr ⟨κ⁻¹, by rw [hκ, smul_smul, inv_mul_cancel hκ0, one_smul]⟩
  have e := kink_dir D C _ hm hm0 (unitVec i)
  rw [if_neg hpq', if_neg hrs', add_zero, add_zero] at e
  have hjj : (∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) = κ • nt.A j) :=
    ⟨1, by rw [cRows_inl j hW, one_smul]⟩
  have hfj : (if (∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl j) = κ • nt.A j) then
      nt.d c * nt.W c j * |lin (cRows (nt := nt) c p q r s (Sum.inl j)) (unitVec i)|
      else 0) ≠ 0 := by
    rw [if_pos hjj, cRows_inl j hW, lin_unitVec]
    exact mul_ne_zero (mul_ne_zero C.hdc.ne' hW) (abs_pos.2 hi).ne'
  obtain ⟨k, hkj, hk⟩ := exists_ne_of_sum j e hfj
  by_cases hc : ∃ κ : ℝ, cRows (nt := nt) c p q r s (Sum.inl k) = κ • nt.A j
  · rw [if_pos hc] at hk
    have hWk : nt.W c k ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at hk; exact hk rfl
    obtain ⟨κ, hκ⟩ := hc
    rw [cRows_inl k hWk] at hκ
    have hκ0 : κ ≠ 0 := by
      intro h0
      rw [cRows_inl k hWk, hκ, h0, zero_smul, lin_zero_left, abs_zero, mul_zero] at hk
      exact hk rfl
    refine ⟨k, hkj, hWk, κ, ?_, hκ⟩
    by_contra hpos
    push_neg at hpos
    exact hnp j k (Ne.symm hkj) κ hpos (fun l => by rw [hκ]; rfl)
  · rw [if_neg hc] at hk
    exact absurd rfl hk

/-- A row of the comparison neuron off the plane `span(e_p - e_q, e_r - e_s)`. -/
lemma nu_row {c : Fin 3} {p q r s : Fin 4} (C : CompData nt D c p q r s) :
    ∃ j, nt.W c j ≠ 0 ∧ nt.A j p + nt.A j q ≠ 0 := by
  by_contra hno
  push_neg at hno
  have e := C.hΦ (unitVec p + unitVec q)
  have h0 : preact nt c (unitVec p + unitVec q) = 0 := by
    unfold preact
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : nt.W c j = 0
    · rw [hj, zero_mul]
    · rw [lin_add_right, lin_unitVec, lin_unitVec, hno j hj, relu_of_nonpos le_rfl, mul_zero]
  rw [h0, mul_zero] at e
  have e1 : max ((unitVec p + unitVec q : Point 4) p) ((unitVec p + unitVec q : Point 4) q) = 1 := by
    simp [unitVec, C.hpq, C.hpq.symm]
  have e2 : max ((unitVec p + unitVec q : Point 4) r) ((unitVec p + unitVec q : Point 4) s) = 0 := by
    simp [unitVec, C.hpr.symm, C.hqr.symm, C.hps.symm, C.hqs.symm]
  rw [e1, e2] at e
  norm_num at e

end MaxCaterpillar.Fiber.WipZ5
