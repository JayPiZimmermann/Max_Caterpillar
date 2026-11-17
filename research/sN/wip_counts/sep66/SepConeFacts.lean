import research.sN.wip_counts.sep66.SepTemplates
import research.sN.wip_counts.sep66.SepCones

/-! # Invariants of cone matrices with nonzero rows

* `ConeS`: no `NP2`, no `R21`.
* `ConeSN`: no `NP2`; `ColProp` when the fourth row has three nonzero entries; no `R21`
  when one entry of the fourth row vanishes.
* `ConeF`: no `NP2` and no `R21`.
* `ConeM`: positivity; at the paired wall `u = 0` there is `NP2`.

Entries of the cone templates are evaluated definitionally (`(congrFun …).trans rfl`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace MaxCaterpillar.Fiber.WipSep66

open BigOperators

theorem row_ne_zero_iff (v : Fin 4 → ℝ) : v ≠ 0 ↔ ∃ i, v i ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    exact h (funext hn)
  · rintro ⟨i, hi⟩ h
    exact hi (congrFun h i)

theorem sum4 (v : Fin 4 → ℝ) : ∑ i, v i = v 0 + v 1 + v 2 + v 3 := Fin.sum_univ_four v

/-! ## The star cone -/

section S
variable {B : Mat}

theorem coneS_row (h : ConeS B) (j : Fin 6) :
    B j = tplS (B 0 0) (B 1 1) (B 2 3) (B 3 0) (-B 3 2) (B 4 2) (-B 5 2) j :=
  congrFun h.2.2.2.2.2.2.2 j

theorem coneS_ent (h : ConeS B) (j : Fin 6) (i : Fin 4) :
    B j i = tplS (B 0 0) (B 1 1) (B 2 3) (B 3 0) (-B 3 2) (B 4 2) (-B 5 2) j i :=
  congrFun (coneS_row h j) i

theorem coneS_pos (h : ConeS B) (hne : ∀ j, B j ≠ 0) :
    0 < B 0 0 ∧ 0 < B 1 1 ∧ 0 < B 2 3 ∧ 0 < B 3 0 ∧ 0 < B 4 2 ∧ B 5 2 < 0 := by
  have r0 : B 0 = ![B 0 0, -B 0 0, 0, 0] := (coneS_row h 0).trans rfl
  have r1 : B 1 = ![0, B 1 1, -B 1 1, 0] := (coneS_row h 1).trans rfl
  have r2 : B 2 = ![0, 0, -B 2 3, B 2 3] := (coneS_row h 2).trans rfl
  have r3 : B 3 = ![B 3 0, -B 3 2 - B 3 0, - -B 3 2, 0] := (coneS_row h 3).trans rfl
  have r4 : B 4 = ![0, 0, B 4 2, 0] := (coneS_row h 4).trans rfl
  have r5 : B 5 = ![0, 0, - -B 5 2, 0] := (coneS_row h 5).trans rfl
  obtain ⟨h0, h1, h2, hb, hb3, h4, h5, _⟩ := h
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, ?_,
    lt_of_le_of_ne h4 ?_, ?_⟩
  · intro hz
    exact hne 0 (r0.trans (vec4_zero_of _ _ _ _ hz.symm (by rw [← hz]; ring) rfl rfl))
  · intro hz
    exact hne 1 (r1.trans (vec4_zero_of _ _ _ _ rfl hz.symm (by rw [← hz]; ring) rfl))
  · intro hz
    exact hne 2 (r2.trans (vec4_zero_of _ _ _ _ rfl rfl (by rw [← hz]; ring) hz.symm))
  · by_contra hn
    push_neg at hn
    have z0 : B 3 0 = 0 := by linarith
    have z2 : B 3 2 = 0 := by linarith
    exact hne 3 (r3.trans (vec4_zero_of _ _ _ _ z0 (by rw [z0, z2]; ring)
      (by rw [z2]; ring) rfl))
  · intro hz
    exact hne 4 (r4.trans (vec4_zero_of _ _ _ _ rfl rfl hz.symm rfl))
  · rcases lt_or_eq_of_le h5 with h5 | h5
    · linarith
    · exfalso
      exact hne 5 (r5.trans (vec4_zero_of _ _ _ _ rfl rfl (by linarith) rfl))

theorem coneS_not_NP2 (h : ConeS B) (hne : ∀ j, B j ≠ 0) : ¬ NP2 B := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := coneS_pos h hne
  have e := coneS_ent h
  have e01 : B 0 1 = -B 0 0 := (e 0 1).trans rfl
  have e02 : B 0 2 = 0 := (e 0 2).trans rfl
  have e03 : B 0 3 = 0 := (e 0 3).trans rfl
  have e10 : B 1 0 = 0 := (e 1 0).trans rfl
  have e12 : B 1 2 = -B 1 1 := (e 1 2).trans rfl
  have e13 : B 1 3 = 0 := (e 1 3).trans rfl
  have e20 : B 2 0 = 0 := (e 2 0).trans rfl
  have e21 : B 2 1 = 0 := (e 2 1).trans rfl
  have e22 : B 2 2 = -B 2 3 := (e 2 2).trans rfl
  have e31 : B 3 1 = -B 3 2 - B 3 0 := (e 3 1).trans rfl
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
  have n30 : B 3 0 ≠ 0 := p3.ne'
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
      | exact hp.false_of_pos 0 p0 p3
      | exact hp.false_of_pos 0 p3 p0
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
    · rw [sum4, e31, e33, (e 3 2).trans (rfl : _ = - -B 3 2)]; ring
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · rw [sum4, e40, e41, e43]; simp only [zero_add, add_zero]; exact p4.ne'
  · rw [sum4, e50, e51, e53]; simp only [zero_add, add_zero]; exact p5.ne

theorem coneS_not_R21 (h : ConeS B) : ¬ R21 B := by
  have e := coneS_ent h
  obtain ⟨h0, h1, h2, hb, hb3, h4, h5, _⟩ := h
  apply not_R21_of_rows
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> left
  · refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · rw [(e 0 1).trans (rfl : _ = -B 0 0)]; linarith
    · exact ((e 0 2).trans rfl).le
    · exact ((e 0 3).trans rfl).le
  · refine posCount_le_one _ _ 1 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 1 0).trans rfl).le
    · exact absurd rfl hi
    · rw [(e 1 2).trans (rfl : _ = -B 1 1)]; linarith
    · exact ((e 1 3).trans rfl).le
  · refine posCount_le_one _ _ 3 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 2 0).trans rfl).le
    · exact ((e 2 1).trans rfl).le
    · rw [(e 2 2).trans (rfl : _ = -B 2 3)]; linarith
    · exact absurd rfl hi
  · refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · rw [(e 3 1).trans (rfl : _ = -B 3 2 - B 3 0)]; linarith
    · rw [(e 3 2).trans (rfl : _ = - -B 3 2)]; linarith
    · exact ((e 3 3).trans rfl).le
  · refine posCount_le_one _ _ 2 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 4 0).trans rfl).le
    · exact ((e 4 1).trans rfl).le
    · exact absurd rfl hi
    · exact ((e 4 3).trans rfl).le
  · refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · exact ((e 5 1).trans rfl).le
    · rw [(e 5 2).trans (rfl : _ = - -B 5 2)]; linarith
    · exact ((e 5 3).trans rfl).le

end S

/-! ## The star-nonroot cone -/

section SN
variable {B : Mat}

theorem coneSN_row (h : ConeSN B) (j : Fin 6) :
    B j = tplSN (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 1) (B 3 3) (B 4 2) (-B 5 2) j :=
  congrFun h.2.2.2.2.2.2 j

theorem coneSN_ent (h : ConeSN B) (j : Fin 6) (i : Fin 4) :
    B j i = tplSN (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 1) (B 3 3) (B 4 2) (-B 5 2) j i :=
  congrFun (coneSN_row h j) i

theorem coneSN_pos (h : ConeSN B) (hne : ∀ j, B j ≠ 0) :
    0 < B 0 0 ∧ 0 < B 1 1 ∧ 0 < B 2 3 ∧ 0 < B 4 2 ∧ B 5 2 < 0 ∧
      (B 3 0 ≠ 0 ∨ B 3 1 ≠ 0 ∨ B 3 3 ≠ 0) := by
  have r0 : B 0 = ![B 0 0, 0, -B 0 0, 0] := (coneSN_row h 0).trans rfl
  have r1 : B 1 = ![0, B 1 1, -B 1 1, 0] := (coneSN_row h 1).trans rfl
  have r2 : B 2 = ![0, 0, -B 2 3, B 2 3] := (coneSN_row h 2).trans rfl
  have r3 : B 3 = ![B 3 0, B 3 1, 0, B 3 3] := (coneSN_row h 3).trans rfl
  have r4 : B 4 = ![0, 0, B 4 2, 0] := (coneSN_row h 4).trans rfl
  have r5 : B 5 = ![0, 0, - -B 5 2, 0] := (coneSN_row h 5).trans rfl
  obtain ⟨h0, h1, h2, _, h4, h5, _⟩ := h
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_,
    lt_of_le_of_ne h4 ?_, ?_, ?_⟩
  · intro hz
    exact hne 0 (r0.trans (vec4_zero_of _ _ _ _ hz.symm rfl (by rw [← hz]; ring) rfl))
  · intro hz
    exact hne 1 (r1.trans (vec4_zero_of _ _ _ _ rfl hz.symm (by rw [← hz]; ring) rfl))
  · intro hz
    exact hne 2 (r2.trans (vec4_zero_of _ _ _ _ rfl rfl (by rw [← hz]; ring) hz.symm))
  · intro hz
    exact hne 4 (r4.trans (vec4_zero_of _ _ _ _ rfl rfl hz.symm rfl))
  · rcases lt_or_eq_of_le h5 with h5 | h5
    · linarith
    · exfalso
      exact hne 5 (r5.trans (vec4_zero_of _ _ _ _ rfl rfl (by linarith) rfl))
  · by_contra hn
    push_neg at hn
    exact hne 3 (r3.trans (vec4_zero_of _ _ _ _ hn.1 hn.2.1 rfl hn.2.2))

theorem coneSN_not_NP2 (h : ConeSN B) (hne : ∀ j, B j ≠ 0) : ¬ NP2 B := by
  obtain ⟨p0, p1, p2, p4, p5, _⟩ := coneSN_pos h hne
  have e := coneSN_ent h
  have hsum3 := h.2.2.2.1
  have e01 : B 0 1 = 0 := (e 0 1).trans rfl
  have e02 : B 0 2 = -B 0 0 := (e 0 2).trans rfl
  have e03 : B 0 3 = 0 := (e 0 3).trans rfl
  have e10 : B 1 0 = 0 := (e 1 0).trans rfl
  have e12 : B 1 2 = -B 1 1 := (e 1 2).trans rfl
  have e13 : B 1 3 = 0 := (e 1 3).trans rfl
  have e20 : B 2 0 = 0 := (e 2 0).trans rfl
  have e21 : B 2 1 = 0 := (e 2 1).trans rfl
  have e22 : B 2 2 = -B 2 3 := (e 2 2).trans rfl
  have e32 : B 3 2 = 0 := (e 3 2).trans rfl
  have e40 : B 4 0 = 0 := (e 4 0).trans rfl
  have e41 : B 4 1 = 0 := (e 4 1).trans rfl
  have e43 : B 4 3 = 0 := (e 4 3).trans rfl
  have e50 : B 5 0 = 0 := (e 5 0).trans rfl
  have e51 : B 5 1 = 0 := (e 5 1).trans rfl
  have e53 : B 5 3 = 0 := (e 5 3).trans rfl
  have n00 : B 0 0 ≠ 0 := p0.ne'
  have n11 : B 1 1 ≠ 0 := p1.ne'
  have n02 : B 0 2 ≠ 0 := by rw [e02]; exact neg_ne_zero.mpr p0.ne'
  have n12 : B 1 2 ≠ 0 := by rw [e12]; exact neg_ne_zero.mpr p1.ne'
  have n22 : B 2 2 ≠ 0 := by rw [e22]; exact neg_ne_zero.mpr p2.ne'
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
      | exact hp.false_of_zero' 1 n11 e21
      | exact hp.false_of_zero 1 e21 n11
      | exact hp.false_of_zero' 2 n02 e32
      | exact hp.false_of_zero' 2 n12 e32
      | exact hp.false_of_zero' 2 n22 e32
      | exact hp.false_of_zero 2 e32 n02
      | exact hp.false_of_zero 2 e32 n12
      | exact hp.false_of_zero 2 e32 n22
  · refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hj
    · rw [sum4, e01, e02, e03]; ring
    · rw [sum4, e10, e12, e13]; ring
    · rw [sum4, e20, e21, e22]; ring
    · rw [sum4, e32]; linarith
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · rw [sum4, e40, e41, e43]; simp only [zero_add, add_zero]; exact p4.ne'
  · rw [sum4, e50, e51, e53]; simp only [zero_add, add_zero]; exact p5.ne

theorem coneSN_colProp (h : ConeSN B) (hne : ∀ j, B j ≠ 0) (ha : B 3 0 ≠ 0) (hb : B 3 1 ≠ 0)
    (hc : B 3 3 ≠ 0) : ColProp B := by
  obtain ⟨p0, p1, p2, p4, p5, _⟩ := coneSN_pos h hne
  have e := coneSN_ent h
  refine fin4_forall ?_ ?_ ?_ ?_
  · exact ⟨0, 3, by decide, p0.ne', ha⟩
  · exact ⟨1, 3, by decide, p1.ne', hb⟩
  · refine ⟨0, 1, by decide, ?_, ?_⟩
    · rw [(e 0 2).trans (rfl : _ = -B 0 0)]; exact neg_ne_zero.mpr p0.ne'
    · rw [(e 1 2).trans (rfl : _ = -B 1 1)]; exact neg_ne_zero.mpr p1.ne'
  · exact ⟨2, 3, by decide, p2.ne', hc⟩

theorem posCount_row3_le_one (v : Fin 4 → ℝ) (h2 : v 2 = 0) (hs : v 0 + v 1 + v 3 = 0)
    (hz : v 0 = 0 ∨ v 1 = 0 ∨ v 3 = 0) :
    (Finset.univ.filter fun i => 0 < v i).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  revert ha hb
  revert a b
  refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_ <;> intro ha hb
  all_goals first
    | rfl
    | (exfalso; rw [h2] at ha; exact lt_irrefl _ ha)
    | (exfalso; rw [h2] at hb; exact lt_irrefl _ hb)
    | (exfalso; rcases hz with hz | hz | hz <;> linarith)

theorem coneSN_not_R21 (h : ConeSN B) (hz : B 3 0 = 0 ∨ B 3 1 = 0 ∨ B 3 3 = 0) :
    ¬ R21 B := by
  have e := coneSN_ent h
  have hs := h.2.2.2.1
  obtain ⟨h0, h1, h2, _, h4, h5, _⟩ := h
  apply not_R21_of_rows
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> left
  · refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · exact ((e 0 1).trans rfl).le
    · rw [(e 0 2).trans (rfl : _ = -B 0 0)]; linarith
    · exact ((e 0 3).trans rfl).le
  · refine posCount_le_one _ _ 1 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 1 0).trans rfl).le
    · exact absurd rfl hi
    · rw [(e 1 2).trans (rfl : _ = -B 1 1)]; linarith
    · exact ((e 1 3).trans rfl).le
  · refine posCount_le_one _ _ 3 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 2 0).trans rfl).le
    · exact ((e 2 1).trans rfl).le
    · rw [(e 2 2).trans (rfl : _ = -B 2 3)]; linarith
    · exact absurd rfl hi
  · exact posCount_row3_le_one (B 3) ((e 3 2).trans rfl) hs hz
  · refine posCount_le_one _ _ 2 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 4 0).trans rfl).le
    · exact ((e 4 1).trans rfl).le
    · exact absurd rfl hi
    · exact ((e 4 3).trans rfl).le
  · refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · exact ((e 5 1).trans rfl).le
    · rw [(e 5 2).trans (rfl : _ = - -B 5 2)]; linarith
    · exact ((e 5 3).trans rfl).le

end SN

/-! ## The fork cone -/

section F
variable {B : Mat}

theorem coneF_row (h : ConeF B) (j : Fin 6) :
    B j = tplF (B 0 0) (B 1 1) (-B 2 0) (-B 2 1) (-B 3 0) (-B 3 1) (B 3 3) (B 4 2)
      (-B 5 2) j :=
  congrFun h.2.2.2.2.2.2.2.2.2.2.2 j

theorem coneF_ent (h : ConeF B) (j : Fin 6) (i : Fin 4) :
    B j i = tplF (B 0 0) (B 1 1) (-B 2 0) (-B 2 1) (-B 3 0) (-B 3 1) (B 3 3) (B 4 2)
      (-B 5 2) j i :=
  congrFun (coneF_row h j) i

theorem coneF_pos (h : ConeF B) (hne : ∀ j, B j ≠ 0) :
    0 < B 0 0 ∧ 0 < B 1 1 ∧ 0 < B 4 2 ∧ B 5 2 < 0 ∧ 0 < -B 2 0 + -B 2 1 ∧ 0 < B 3 3 := by
  have r0 : B 0 = ![B 0 0, 0, -B 0 0, 0] := (coneF_row h 0).trans rfl
  have r1 : B 1 = ![0, B 1 1, -B 1 1, 0] := (coneF_row h 1).trans rfl
  have r2 : B 2 = ![- -B 2 0, - -B 2 1, 0, -B 2 0 + -B 2 1] := (coneF_row h 2).trans rfl
  have r3 : B 3 = ![- -B 3 0, - -B 3 1, -B 3 0 + -B 3 1 - B 3 3, B 3 3] :=
    (coneF_row h 3).trans rfl
  have r4 : B 4 = ![0, 0, B 4 2, 0] := (coneF_row h 4).trans rfl
  have r5 : B 5 = ![0, 0, - -B 5 2, 0] := (coneF_row h 5).trans rfl
  obtain ⟨h0, h1, hu0, hu1, hv0, hv1, hv3a, hv3b, _, h4, h5, _⟩ := h
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h4 ?_, ?_, ?_, ?_⟩
  · intro hz
    exact hne 0 (r0.trans (vec4_zero_of _ _ _ _ hz.symm rfl (by rw [← hz]; ring) rfl))
  · intro hz
    exact hne 1 (r1.trans (vec4_zero_of _ _ _ _ rfl hz.symm (by rw [← hz]; ring) rfl))
  · intro hz
    exact hne 4 (r4.trans (vec4_zero_of _ _ _ _ rfl rfl hz.symm rfl))
  · rcases lt_or_eq_of_le h5 with h5 | h5
    · linarith
    · exfalso
      exact hne 5 (r5.trans (vec4_zero_of _ _ _ _ rfl rfl (by linarith) rfl))
  · by_contra hn
    push_neg at hn
    have z0 : B 2 0 = 0 := by linarith
    have z1 : B 2 1 = 0 := by linarith
    exact hne 2 (r2.trans (vec4_zero_of _ _ _ _ (by rw [z0]; ring) (by rw [z1]; ring) rfl
      (by rw [z0, z1]; ring)))
  · by_contra hn
    push_neg at hn
    have z0 : B 3 0 = 0 := by linarith
    have z1 : B 3 1 = 0 := by linarith
    have z3 : B 3 3 = 0 := by linarith
    exact hne 3 (r3.trans (vec4_zero_of _ _ _ _ (by rw [z0]; ring) (by rw [z1]; ring)
      (by rw [z0, z1, z3]; ring) z3))

theorem coneF_not_NP2 (h : ConeF B) (hne : ∀ j, B j ≠ 0) : ¬ NP2 B := by
  obtain ⟨p0, p1, p4, p5, p23, p33⟩ := coneF_pos h hne
  have e := coneF_ent h
  have e01 : B 0 1 = 0 := (e 0 1).trans rfl
  have e02 : B 0 2 = -B 0 0 := (e 0 2).trans rfl
  have e03 : B 0 3 = 0 := (e 0 3).trans rfl
  have e10 : B 1 0 = 0 := (e 1 0).trans rfl
  have e12 : B 1 2 = -B 1 1 := (e 1 2).trans rfl
  have e13 : B 1 3 = 0 := (e 1 3).trans rfl
  have e20 : B 2 0 = - -B 2 0 := (e 2 0).trans rfl
  have e21 : B 2 1 = - -B 2 1 := (e 2 1).trans rfl
  have e22 : B 2 2 = 0 := (e 2 2).trans rfl
  have e23 : B 2 3 = -B 2 0 + -B 2 1 := (e 2 3).trans rfl
  have e32 : B 3 2 = -B 3 0 + -B 3 1 - B 3 3 := (e 3 2).trans rfl
  have e40 : B 4 0 = 0 := (e 4 0).trans rfl
  have e41 : B 4 1 = 0 := (e 4 1).trans rfl
  have e43 : B 4 3 = 0 := (e 4 3).trans rfl
  have e50 : B 5 0 = 0 := (e 5 0).trans rfl
  have e51 : B 5 1 = 0 := (e 5 1).trans rfl
  have e53 : B 5 3 = 0 := (e 5 3).trans rfl
  have n00 : B 0 0 ≠ 0 := p0.ne'
  have n02 : B 0 2 ≠ 0 := by rw [e02]; exact neg_ne_zero.mpr p0.ne'
  have n12 : B 1 2 ≠ 0 := by rw [e12]; exact neg_ne_zero.mpr p1.ne'
  have n33 : B 3 3 ≠ 0 := p33.ne'
  have q23 : 0 < B 2 3 := by rw [e23]; exact p23
  apply not_NP2_struct
  · refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro hj hk hp
    all_goals first
      | exact absurd hj (by decide)
      | exact absurd hk (by decide)
      | exact hp.1 rfl
      | exact hp.false_of_zero' 0 n00 e10
      | exact hp.false_of_zero 0 e10 n00
      | exact hp.false_of_zero' 2 n02 e22
      | exact hp.false_of_zero' 2 n12 e22
      | exact hp.false_of_zero 2 e22 n02
      | exact hp.false_of_zero 2 e22 n12
      | exact hp.false_of_zero 3 e03 n33
      | exact hp.false_of_zero 3 e13 n33
      | exact hp.false_of_zero' 3 n33 e03
      | exact hp.false_of_zero' 3 n33 e13
      | exact hp.false_of_pos 3 q23 p33
      | exact hp.false_of_pos 3 p33 q23
  · refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> intro hj
    · rw [sum4, e01, e02, e03]; ring
    · rw [sum4, e10, e12, e13]; ring
    · rw [sum4, e22, e23]; ring
    · rw [sum4, e32]; ring
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · rw [sum4, e40, e41, e43]; simp only [zero_add, add_zero]; exact p4.ne'
  · rw [sum4, e50, e51, e53]; simp only [zero_add, add_zero]; exact p5.ne

theorem coneF_not_R21 (h : ConeF B) : ¬ R21 B := by
  have e := coneF_ent h
  obtain ⟨hp0, hp1, hu0, hu1, hv0, hv1, hv3a, hv3b, _, h4, h5, _⟩ := h
  apply not_R21_of_rows
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  · left
    refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · exact ((e 0 1).trans rfl).le
    · rw [(e 0 2).trans (rfl : _ = -B 0 0)]; linarith
    · exact ((e 0 3).trans rfl).le
  · left
    refine posCount_le_one _ _ 1 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 1 0).trans rfl).le
    · exact absurd rfl hi
    · rw [(e 1 2).trans (rfl : _ = -B 1 1)]; linarith
    · exact ((e 1 3).trans rfl).le
  · left
    refine posCount_le_one _ _ 3 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · rw [(e 2 0).trans (rfl : _ = - -B 2 0)]; linarith
    · rw [(e 2 1).trans (rfl : _ = - -B 2 1)]; linarith
    · exact ((e 2 2).trans rfl).le
    · exact absurd rfl hi
  · rcases lt_or_eq_of_le hv0 with hv0' | hv0'
    · rcases lt_or_eq_of_le hv1 with hv1' | hv1'
      · right
        exact two_le_negCount _ _ 0 1 (by decide)
          (by rw [(e 3 0).trans (rfl : _ = - -B 3 0)]; linarith)
          (by rw [(e 3 1).trans (rfl : _ = - -B 3 1)]; linarith)
      · left
        refine posCount_le_one _ _ 3 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
        · rw [(e 3 0).trans (rfl : _ = - -B 3 0)]; linarith
        · rw [(e 3 1).trans (rfl : _ = - -B 3 1)]; linarith
        · rw [(e 3 2).trans (rfl : _ = -B 3 0 + -B 3 1 - B 3 3)]; linarith
        · exact absurd rfl hi
    · left
      refine posCount_le_one _ _ 3 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
      · rw [(e 3 0).trans (rfl : _ = - -B 3 0)]; linarith
      · rw [(e 3 1).trans (rfl : _ = - -B 3 1)]; linarith
      · rw [(e 3 2).trans (rfl : _ = -B 3 0 + -B 3 1 - B 3 3)]; linarith
      · exact absurd rfl hi
  · left
    refine posCount_le_one _ _ 2 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact ((e 4 0).trans rfl).le
    · exact ((e 4 1).trans rfl).le
    · exact absurd rfl hi
    · exact ((e 4 3).trans rfl).le
  · left
    refine posCount_le_one _ _ 0 (fin4_forall ?_ ?_ ?_ ?_) <;> intro hi
    · exact absurd rfl hi
    · exact ((e 5 1).trans rfl).le
    · rw [(e 5 2).trans (rfl : _ = - -B 5 2)]; linarith
    · exact ((e 5 3).trans rfl).le

end F

/-! ## The mixed cone -/

section M
variable {B : Mat}

theorem coneM_row (h : ConeM B) (j : Fin 6) :
    B j = tplM (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 2) (B 4 2) (-B 5 2) j :=
  congrFun h.2.2.2.2.2.2.2 j

theorem coneM_ent (h : ConeM B) (j : Fin 6) (i : Fin 4) :
    B j i = tplM (B 0 0) (B 1 1) (B 2 3) (B 3 0) (B 3 2) (B 4 2) (-B 5 2) j i :=
  congrFun (coneM_row h j) i

theorem coneM_pos (h : ConeM B) (hne : ∀ j, B j ≠ 0) :
    0 < B 0 0 ∧ 0 < B 1 1 ∧ 0 < B 2 3 ∧ 0 < B 4 2 ∧ B 5 2 < 0 ∧ 0 < B 3 0 + B 3 2 := by
  have r0 : B 0 = ![B 0 0, -B 0 0, 0, 0] := (coneM_row h 0).trans rfl
  have r1 : B 1 = ![0, B 1 1, -B 1 1, 0] := (coneM_row h 1).trans rfl
  have r2 : B 2 = ![0, 0, -B 2 3, B 2 3] := (coneM_row h 2).trans rfl
  have r3 : B 3 = ![B 3 0, -(B 3 0 + B 3 2), B 3 2, 0] := (coneM_row h 3).trans rfl
  have r4 : B 4 = ![0, 0, B 4 2, 0] := (coneM_row h 4).trans rfl
  have r5 : B 5 = ![0, 0, - -B 5 2, 0] := (coneM_row h 5).trans rfl
  obtain ⟨h0, h1, h2, hu, hv, h4, h5, _⟩ := h
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_,
    lt_of_le_of_ne h4 ?_, ?_, ?_⟩
  · intro hz
    exact hne 0 (r0.trans (vec4_zero_of _ _ _ _ hz.symm (by rw [← hz]; ring) rfl rfl))
  · intro hz
    exact hne 1 (r1.trans (vec4_zero_of _ _ _ _ rfl hz.symm (by rw [← hz]; ring) rfl))
  · intro hz
    exact hne 2 (r2.trans (vec4_zero_of _ _ _ _ rfl rfl (by rw [← hz]; ring) hz.symm))
  · intro hz
    exact hne 4 (r4.trans (vec4_zero_of _ _ _ _ rfl rfl hz.symm rfl))
  · rcases lt_or_eq_of_le h5 with h5 | h5
    · linarith
    · exfalso
      exact hne 5 (r5.trans (vec4_zero_of _ _ _ _ rfl rfl (by linarith) rfl))
  · by_contra hn
    push_neg at hn
    have z0 : B 3 0 = 0 := by linarith
    have z2 : B 3 2 = 0 := by linarith
    exact hne 3 (r3.trans (vec4_zero_of _ _ _ _ z0 (by rw [z0, z2]; ring) z2 rfl))

/-- At the paired wall `u = 0` of the mixed cone there are two negative pairs. -/
theorem coneM_np2_of_wall (h : ConeM B) (hne : ∀ j, B j ≠ 0) (hu : B 3 0 = 0) : NP2 B := by
  obtain ⟨p0, p1, p2, p4, p5, p3⟩ := coneM_pos h hne
  have e := coneM_ent h
  have hv : 0 < B 3 2 := by linarith
  refine ⟨3, 1, 4, 5, ⟨by decide, B 3 2 / B 1 1, div_pos hv p1, ?_⟩,
    ⟨by decide, B 4 2 / (-B 5 2), div_pos p4 (by linarith), ?_⟩,
    by decide, by decide, by decide, by decide⟩
  · refine fin4_forall ?_ ?_ ?_ ?_
    · rw [(e 3 0).trans (rfl : _ = B 3 0), (e 1 0).trans (rfl : _ = (0:ℝ)), hu]; ring
    · rw [(e 3 1).trans (rfl : _ = -(B 3 0 + B 3 2)), (e 1 1).trans (rfl : _ = B 1 1), hu]
      field_simp [p1.ne']
    · rw [(e 3 2).trans (rfl : _ = B 3 2), (e 1 2).trans (rfl : _ = -B 1 1)]
      field_simp [p1.ne']
    · rw [(e 3 3).trans (rfl : _ = (0:ℝ)), (e 1 3).trans (rfl : _ = (0:ℝ))]; ring
  · have h5' : -B 5 2 ≠ 0 := by linarith
    refine fin4_forall ?_ ?_ ?_ ?_
    · rw [(e 4 0).trans (rfl : _ = (0:ℝ)), (e 5 0).trans (rfl : _ = (0:ℝ))]; ring
    · rw [(e 4 1).trans (rfl : _ = (0:ℝ)), (e 5 1).trans (rfl : _ = (0:ℝ))]; ring
    · rw [(e 4 2).trans (rfl : _ = B 4 2), (e 5 2).trans (rfl : _ = - -B 5 2)]
      field_simp [h5']
    · rw [(e 4 3).trans (rfl : _ = (0:ℝ)), (e 5 3).trans (rfl : _ = (0:ℝ))]; ring

end M

end MaxCaterpillar.Fiber.WipSep66
