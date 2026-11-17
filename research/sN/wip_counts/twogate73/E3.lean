import research.sN.wip_counts.twogate73.E2b

/-! # twogate73 / E3: case E3 of `twoGate_classify_full` is impossible

Step `b2q_E3` of lane B. In case `E3Case` the zero-sum first rows are exactly the frame rows
`x_i - x_i'`, `x_j - x_j'`, the cross root `x_i - x_j` and the oblique row
`(x_i - x_j) - ρ (x_i' - x_j')` (`ρ > 0`; labels `CrossTuple p q r s i j i' j'`), and
`d_c Gp_c = κ (A - B) + ω psiC i i' j j' ρ` with `|κ|, |κ - ρω| ≥ 1`. The free cross walls
`Wc = {x_i = x_j' ≥ ·}` (slope `κ - ρω`) and `Wd = {x_i' = x_j ≥ ·}` (slope `κ`) lie in two
opposite cells of the four zero-sum row hyperplanes (at `wc 1 1` the oblique row is `1 + ρ > 0`,
at `wd 1 1` it is `-1 - ρ < 0`). We show that this configuration is impossible, so the step
theorem `e3_comparator` holds vacuously.

Hand proof (the E2b skeleton; the step text's hinge-uniqueness / `split_minus` route is not
needed).
* Write a pure hinge sum over the four rows at a point off the row hyperplanes as
  `Σ_k X_k a_k` (`X_k` = weight times orientation of an active row, `0` for an inactive row),
  `a_1 = e_i - e_i'`, `a_2 = e_j - e_j'`, `a_3 = e_i - e_j`, `a_4 = a_3 - ρ (e_i' - e_j')`. At
  `y ∈ cell(Wc)` and `z ∈ cell(Wd)` the activity patterns are complementary, so `X_k Y_k = 0`
  for the coefficient vectors of *any two* pure hinge sums at `y` and at `z` (`phlC`, algebra
  `phlC_alg`): zero `e_i'`, `e_j` parts at `y` (`X_1 + ρX_4 = 0`, `X_2 = X_3 + X_4`) and zero
  `e_i`, `e_j'` parts at `z` (`Y_1 + Y_3 + Y_4 = 0`, `Y_2 = ρY_4`) with a nonzero `e_i'` part
  at `z` (`Y_1 + ρY_4 ≠ 0`) force a zero `e_i` part at `y` (`X_1 + X_3 + X_4 = 0`). Hence a slope
  `λ(e_i - e_j')`, `λ ≠ 0`, at `y` and a slope `μ(e_i' - e_j)`, `μ ≠ 0`, at `z` are incompatible.
* One positive-sum row: `Gp_c` is a pure hinge sum with slopes `(κ - ρω)(e_i - e_j')` at `Wc` and
  `κ(e_i' - e_j)` at `Wd`: contradiction with `phlC`.
* One negative-sum row: at each of the two wall points some gate `g ∈ {n, c}` with `β_g = 0`
  takes a kink (`E2bH.kink_gate`); both gates are pure hinge sums (`W_gQ = 0`), and `phlC` gives
  the contradiction. Neither `hβ`, WallSlope, `split_minus`, NoProp nor `¬OneGateEnd` is used.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (Gm)

namespace E3H

open E1H E2aH E2bH

variable {h₁ : ℕ}

/-! ## Row data of case E3 -/

/-- The four zero-sum rows of case E3: `t1 ∝ x_i - x_i'`, `t2 ∝ x_j - x_j'`, `t3 ∝ x_i - x_j`,
`t4 ∝ (x_i - x_j) - ρ (x_i' - x_j')`, and no other zero-sum row. -/
structure RowData4 (nt : ZNet 4 h₁ 3) (i i' j j' : Fin 4) (t1 t2 t3 t4 : Fin h₁)
    (c1 c2 c3 c4 ρ : ℝ) : Prop where
  hii' : i ≠ i'
  hij : i ≠ j
  hij' : i ≠ j'
  hi'j : i' ≠ j
  hi'j' : i' ≠ j'
  hjj' : j ≠ j'
  h12 : t1 ≠ t2
  h13 : t1 ≠ t3
  h14 : t1 ≠ t4
  h23 : t2 ≠ t3
  h24 : t2 ≠ t4
  h34 : t3 ≠ t4
  hzs : ∀ k, nt.s k = 0 ↔ (k = t1 ∨ k = t2 ∨ k = t3 ∨ k = t4)
  hc1 : c1 ≠ 0
  hc2 : c2 ≠ 0
  hc3 : c3 ≠ 0
  hc4 : c4 ≠ 0
  hρ : 0 < ρ
  hr1 : ∀ x, lin (nt.A t1) x = c1 * (x i - x i')
  hr2 : ∀ x, lin (nt.A t2) x = c2 * (x j - x j')
  hr3 : ∀ x, lin (nt.A t3) x = c3 * (x i - x j)
  hr4 : ∀ x, lin (nt.A t4) x = c4 * (x i - x j - ρ * (x i' - x j'))

lemma phs_four4 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) (w : Fin h₁ → ℝ)
    (y v : Point 4) :
    phs nt w y v =
      (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) * (v i - v i') +
      (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) * (v j - v j') +
      (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) * (v i - v j) +
      (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) * (v i - v j - ρ * (v i' - v j')) := by
  unfold phs
  rw [← Finset.sum_subset (Finset.subset_univ ({t1, t2, t3, t4} : Finset (Fin h₁)))
    (fun k _ hk => ?_)]
  · have n1 : t1 ∉ ({t2, t3, t4} : Finset (Fin h₁)) := by simp [D.h12, D.h13, D.h14]
    have n2 : t2 ∉ ({t3, t4} : Finset (Fin h₁)) := by simp [D.h23, D.h24]
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair D.h34,
      if_pos ((D.hzs t1).2 (Or.inl rfl)), if_pos ((D.hzs t2).2 (Or.inr (Or.inl rfl))),
      if_pos ((D.hzs t3).2 (Or.inr (Or.inr (Or.inl rfl)))),
      if_pos ((D.hzs t4).2 (Or.inr (Or.inr (Or.inr rfl)))), D.hr1 v, D.hr2 v, D.hr3 v, D.hr4 v]
    split_ifs <;> ring
  · have hs : nt.s k ≠ 0 := by
      intro h0
      apply hk
      rcases (D.hzs k).1 h0 with rfl | rfl | rfl | rfl <;> simp
    rw [if_neg hs]

/-! ## The four-term algebra -/

lemma phlC_alg {X1 X2 X3 X4 Y1 Y2 Y3 Y4 ρ : ℝ} (hρ : 0 < ρ) (h1 : X1 * Y1 = 0)
    (h2 : X2 * Y2 = 0) (h3 : X3 * Y3 = 0) (h4 : X4 * Y4 = 0)
    (ha : X1 + ρ * X4 = 0) (hb : X2 - X3 - X4 = 0) (hc : Y1 + Y3 + Y4 = 0)
    (hd : Y2 - ρ * Y4 = 0) (he : Y1 + ρ * Y4 ≠ 0) : X1 + X3 + X4 = 0 := by
  by_cases hX4 : X4 = 0
  · have hX1 : X1 = 0 := by linear_combination ha - ρ * hX4
    by_cases hX3 : X3 = 0
    · rw [hX1, hX3, hX4]
      ring
    · exfalso
      have hY3 : Y3 = 0 := (mul_eq_zero.1 h3).resolve_left hX3
      have hX2 : X2 ≠ 0 := fun e => hX3 (by linear_combination e - hb - hX4)
      have hY2 : Y2 = 0 := (mul_eq_zero.1 h2).resolve_left hX2
      have hY4 : Y4 = 0 := by
        have h0 : ρ * Y4 = 0 := by linear_combination hY2 - hd
        exact (mul_eq_zero.1 h0).resolve_left hρ.ne'
      have hY1 : Y1 = 0 := by linear_combination hc - hY3 - hY4
      exact he (by rw [hY1, hY4]; ring)
  · exfalso
    have hY4 : Y4 = 0 := (mul_eq_zero.1 h4).resolve_left hX4
    have hY1 : Y1 ≠ 0 := fun e => he (by rw [e, hY4]; ring)
    have hX1 : X1 = 0 := (mul_eq_zero.1 h1).resolve_right hY1
    have h0 : ρ * X4 = 0 := by linear_combination ha - hX1
    exact hX4 ((mul_eq_zero.1 h0).resolve_left hρ.ne')

/-- **Complementary activity on the cells of `Wc` and `Wd`**, for two possibly different pure
hinge sums (weights `w` at `y`, `w'` at `z`): zero `e_i'`, `e_j` slopes at `y`, zero `e_i`,
`e_j'` slopes at `z` and a nonzero `e_i'` slope at `z` force a zero `e_i` slope at `y`. -/
lemma phlC {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ)
    (w w' : Fin h₁ → ℝ) {y z : Point 4}
    (hy1 : y i' < y i) (hy2 : y j < y j') (hy3 : y j < y i)
    (hy4 : 0 < y i - y j - ρ * (y i' - y j'))
    (hz1 : z i < z i') (hz2 : z j' < z j) (hz3 : z i < z j)
    (hz4 : z i - z j - ρ * (z i' - z j') < 0)
    (ha : phs nt w y (unitVec i') = 0) (hb : phs nt w y (unitVec j) = 0)
    (hc : phs nt w' z (unitVec i) = 0) (hd : phs nt w' z (unitVec j') = 0)
    (he : phs nt w' z (unitVec i') ≠ 0) :
    phs nt w y (unitVec i) = 0 := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  rw [phs_four4 D] at ha hb hc hd he ⊢
  have m1 : (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) *
      (if 0 < lin (nt.A t1) z then w' t1 * c1 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hy1) (sub_neg.2 hz1)
      (by rw [← D.hr1]; exact p1) (by rw [← D.hr1]; exact p2)) _ _
  have m2 : (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) *
      (if 0 < lin (nt.A t2) z then w' t2 * c2 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hz2) (sub_neg.2 hy2)
      (by rw [← D.hr2]; exact p2) (by rw [← D.hr2]; exact p1)) _ _
  have m3 : (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) *
      (if 0 < lin (nt.A t3) z then w' t3 * c3 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hy3) (sub_neg.2 hz3)
      (by rw [← D.hr3]; exact p1) (by rw [← D.hr3]; exact p2)) _ _
  have m4 : (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) *
      (if 0 < lin (nt.A t4) z then w' t4 * c4 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos hy4 hz4
      (by rw [← D.hr4]; exact p1) (by rw [← D.hr4]; exact p2)) _ _
  generalize (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) = X1 at m1 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) = X2 at m2 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) = X3 at m3 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) = X4 at m4 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t1) z then w' t1 * c1 else 0) = Y1 at m1 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t2) z then w' t2 * c2 else 0) = Y2 at m2 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t3) z then w' t3 * c3 else 0) = Y3 at m3 ha hb hc hd he ⊢
  generalize (if 0 < lin (nt.A t4) z then w' t4 * c4 else 0) = Y4 at m4 ha hb hc hd he ⊢
  simp only [unitVec, if_pos rfl, if_neg hii', if_neg hii'.symm, if_neg hij, if_neg hij.symm,
    if_neg hij', if_neg hij'.symm, if_neg hi'j, if_neg hi'j.symm, if_neg hi'j',
    if_neg hi'j'.symm, if_neg hjj', if_neg hjj'.symm, ite_true] at ha hb hc hd he ⊢
  have e := phlC_alg D.hρ m1 m2 m3 m4 (by linear_combination (-1 : ℝ) * ha)
    (by linear_combination hb) (by linear_combination hc) (by linear_combination (-1 : ℝ) * hd)
    (fun h0 => he (by linear_combination (-1 : ℝ) * h0))
  linear_combination e

/-! ## Smallness of the test steps and signs of the rows -/

lemma row4c_unit_le {i i' j j' : Fin 4} (h1 : i ≠ j) (h2 : i' ≠ j') {ρ : ℝ} (hρ : 0 < ρ)
    (u : Fin 4) :
    |(unitVec u : Point 4) i - (unitVec u : Point 4) j -
      ρ * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j')| ≤ 1 + ρ := by
  have a := abs_le.1 (unit_diff_le h1 u)
  have b := abs_le.1 (unit_diff_le h2 u)
  have b1 : ρ * (-1) ≤ ρ * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j') :=
    mul_le_mul_of_nonneg_left b.1 hρ.le
  have b2 : ρ * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j') ≤ ρ * 1 :=
    mul_le_mul_of_nonneg_left b.2 hρ.le
  rw [abs_le]
  constructor <;> linarith [a.1, a.2]

lemma small_rows4 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) (y : Point 4)
    (hy1 : 1 ≤ |y i - y i'|) (hy2 : 1 ≤ |y j - y j'|) (hy3 : 1 ≤ |y i - y j|)
    (hy4 : 1 + ρ ≤ |y i - y j - ρ * (y i' - y j')|) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) y| := by
  intro k hk
  rcases (D.hzs k).1 hk with e | e | e | e <;> rw [e, lin_smul_right]
  · rw [D.hr1, D.hr1]
    exact small_row D.hc1 hy1 hδ (unit_diff_le D.hii' u)
  · rw [D.hr2, D.hr2]
    exact small_row D.hc2 hy2 hδ (unit_diff_le D.hjj' u)
  · rw [D.hr3, D.hr3]
    exact small_row D.hc3 hy3 hδ (unit_diff_le D.hij u)
  · rw [D.hr4, D.hr4]
    exact small_row' D.hc4 (by linarith [D.hρ]) hy4 hδ (row4c_unit_le D.hij D.hi'j' D.hρ u)

lemma small_wc4 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wc i i' j α β)| := by
  have q1 : ρ * 1 ≤ ρ * α := mul_le_mul_of_nonneg_left hα D.hρ.le
  refine small_rows4 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wc_i, wc_i' D.hii', show (0 : ℝ) - -α = α by ring, abs_of_pos (by linarith)]
    exact hα
  · rw [wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj', show -β - (0 : ℝ) = -β by ring, abs_neg,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i, wc_j D.hij D.hi'j, show (0 : ℝ) - -β = β by ring, abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i, wc_i' D.hii', wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj',
      show (0 : ℝ) - -β - ρ * (-α - 0) = β + ρ * α by ring, abs_of_pos (by linarith [D.hρ])]
    linarith

lemma small_wd4 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wd i i' j α β)| := by
  have q1 : ρ * 1 ≤ ρ * β := mul_le_mul_of_nonneg_left hβ D.hρ.le
  refine small_rows4 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wd_i, wd_i' D.hii', show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj', show (0 : ℝ) - -β = β by ring,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wd_i, wd_j D.hij D.hi'j, show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_i, wd_i' D.hii', wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj',
      show -α - (0 : ℝ) - ρ * (0 - -β) = -(α + ρ * β) by ring, abs_neg,
      abs_of_pos (by linarith [D.hρ])]
    linarith

lemma wc_sg4 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wc i i' j α β i' < wc i i' j α β i ∧ wc i i' j α β j < wc i i' j α β j' ∧
      wc i i' j α β j < wc i i' j α β i ∧
      0 < wc i i' j α β i - wc i i' j α β j - ρ * (wc i i' j α β i' - wc i i' j α β j') := by
  rw [wc_i, wc_i' D.hii', wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj']
  have h1 := mul_pos D.hρ hα
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma wd_sg4 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wd i i' j α β i < wd i i' j α β i' ∧ wd i i' j α β j' < wd i i' j α β j ∧
      wd i i' j α β i < wd i i' j α β j ∧
      wd i i' j α β i - wd i i' j α β j - ρ * (wd i i' j α β i' - wd i i' j α β j') < 0 := by
  rw [wd_i, wd_i' D.hii', wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj']
  have h1 := mul_pos D.hρ hβ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## The E3 formula near `Wc` and `Wd` -/

lemma form_wc4 {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω ρ : ℝ)
    (hρ : 0 ≤ ρ) (x : Point 4) (h1 : x i' < x i) (h2 : x j < x j') (h3 : x j ≤ x i)
    (h4 : x i' ≤ x j') :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiC i i' j j' ρ x =
      (κ - ρ * ω) * (x i - x j') := by
  have hA : max (x p) (x q) = x i := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h1.le
    · exact max_eq_right h1.le
  have hB : max (x r) (x s) = x j' := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h2.le
    · exact max_eq_left h2.le
  have hm : ρ * (x i' - x j') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ (by linarith)
  unfold psiC
  rw [hA, hB, relu_of_nonneg (by linarith : (0 : ℝ) ≤ x i - x j - ρ * (x i' - x j')),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ x i - x j),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ x i - x i')]
  ring

lemma form_wd4 {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω ρ : ℝ)
    (hρ : 0 ≤ ρ) (x : Point 4) (h1 : x i < x i') (h2 : x j' < x j) (h3 : x i ≤ x j)
    (h4 : x j' ≤ x i') :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiC i i' j j' ρ x =
      κ * (x i' - x j) := by
  have hA : max (x p) (x q) = x i' := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h1.le
    · exact max_eq_left h1.le
  have hB : max (x r) (x s) = x j := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h2.le
    · exact max_eq_right h2.le
  have hm : 0 ≤ ρ * (x i' - x j') := mul_nonneg hρ (by linarith)
  unfold psiC
  rw [hA, hB, relu_of_nonpos (by linarith : x i - x j - ρ * (x i' - x j') ≤ 0),
    relu_of_nonpos (by linarith : x i - x j ≤ 0),
    relu_of_nonpos (by linarith : x i - x i' ≤ 0)]
  ring

lemma hf_wc4 {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω ρ : ℝ} (hρ : 0 < ρ)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiC i i' j j' ρ x)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wc i i' j α β + t • unitVec u) =
      (κ - ρ * ω) *
        ((wc i i' j α β + t • unitVec u) i - (wc i i' j α β + t • unitVec u) j') := by
  have co : ∀ k, (wc i i' j α β + t • unitVec u) k =
      wc i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  rw [hform]
  apply form_wc4 hct κ ω ρ hρ.le <;>
    simp only [co, wc_i, wc_i' hii', wc_j hij hi'j, wc_j' hij' hi'j' hjj'] <;> linarith

lemma hf_wd4 {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω ρ : ℝ} (hρ : 0 < ρ)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiC i i' j j' ρ x)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wd i i' j α β + t • unitVec u) =
      κ * ((wd i i' j α β + t • unitVec u) i' - (wd i i' j α β + t • unitVec u) j) := by
  have co : ∀ k, (wd i i' j α β + t • unitVec u) k =
      wd i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  rw [hform]
  apply form_wd4 hct κ ω ρ hρ.le <;>
    simp only [co, wd_i, wd_i' hii', wd_j hij hi'j, wd_j' hij' hi'j' hjj'] <;> linarith

/-! ## The two branches -/

/-- **One positive-sum row**: `Gp_c` is a pure hinge sum, contradicting `phlC`. -/
lemma plus_false4 (nt : ZNet 4 h₁ 3) {c : Fin 3} (hdc : 0 < nt.d c) {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') {t1 t2 t3 t4 : Fin h₁} {c1 c2 c3 c4 ρ : ℝ}
    (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) {κ ω : ℝ} (hκ : κ ≠ 0)
    (hκρ : κ - ρ * ω ≠ 0)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiC i i' j j' ρ x)
    {P : Fin h₁} (hP : ∀ jj, 0 < nt.s jj → jj = P) (hWc : nt.W c P = 0) : False := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  have hdc' : nt.d c ≠ 0 := hdc.ne'
  have h14 : |(1 / 4 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have sy : ∀ u, nt.d c * phs nt (nt.W c) (wc i i' j 1 1) (unitVec u) =
      (κ - ρ * ω) * ((unitVec u : Point 4) i - (unitVec u : Point 4) j') := fun u => by
    rw [← gpSlope_eq_phs nt hP hWc]
    exact plus_slope_gen nt c _ u _ (by rw [wc_i, wc_j' hij' hi'j' hjj'])
      (small_wc4 D le_rfl le_rfl h14 u)
      (hf_wc4 hct hii' hij hij' hi'j hi'j' hjj' D.hρ hform le_rfl le_rfl u)
  have sz : ∀ u, nt.d c * phs nt (nt.W c) (wd i i' j 1 1) (unitVec u) =
      κ * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j) := fun u => by
    rw [← gpSlope_eq_phs nt hP hWc]
    exact plus_slope_gen nt c _ u _ (by rw [wd_i' hii', wd_j hij hi'j])
      (small_wd4 D le_rfl le_rfl h14 u)
      (hf_wd4 hct hii' hij hij' hi'j hi'j' hjj' D.hρ hform le_rfl le_rfl u)
  have yi := sy i
  have yi' := sy i'
  have yj := sy j
  have zi := sz i
  have zi' := sz i'
  have zj' := sz j'
  simp only [uv_a, uv_b hii', uv_b hii'.symm, uv_b hij, uv_b hij.symm, uv_b hij', uv_b hij'.symm,
    uv_b hi'j, uv_b hi'j.symm, uv_b hi'j', uv_b hi'j'.symm, uv_b hjj', uv_b hjj'.symm]
    at yi yi' yj zi zi' zj'
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg4 D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg4 D (α := 1) (β := 1) one_pos one_pos
  have e := phlC D (nt.W c) (nt.W c) y1 y2 y3 y4 z1 z2 z3 z4
    (zom hdc' (by linear_combination yi')) (zom hdc' (by linear_combination yj))
    (zom hdc' (by linear_combination zi)) (zom hdc' (by linear_combination zj'))
    (fun h0 => hκ (by linear_combination nt.d c * h0 - zi'))
  exact hκρ (by linear_combination nt.d c * e - yi)

/-- **One negative-sum row**: kink-taking gates at `Wc` and `Wd` contradict `phlC`. -/
lemma minus_false4 (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hβm : 0 < nt.negIn.Tp m)
    (hdn : 0 < nt.d n) (hdc : 0 < nt.d c) {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 ρ : ℝ} (D : RowData4 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 ρ) {Q : Fin h₁}
    (hQ : ∀ jj, nt.s jj < 0 → jj = Q) (hW0 : ∀ k, nt.negIn.Tp k = 0 → nt.W k Q = 0) :
    False := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  obtain ⟨g, -, hg, -, a1, a2, a3⟩ :=
    kink_gate nt h hnm hnc hmc hβm hdn hdc (wc i i' j 1 1) i i' j
      (fun δ hδ u => small_wc4 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wc_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wc_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wc_j hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
  obtain ⟨g', -, hg', -, b1, b2, b3⟩ :=
    kink_gate nt h hnm hnc hmc hβm hdn hdc (wd i i' j 1 1) i' i j'
      (fun δ hδ u => small_wd4 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wd_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wd_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wd_j' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
  simp only [slopeM_eq_phs nt hQ (hW0 g hg)] at a1 a2 a3
  simp only [slopeM_eq_phs nt hQ (hW0 g' hg')] at b1 b2 b3
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg4 D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg4 D (α := 1) (β := 1) one_pos one_pos
  exact a1 (phlC D (nt.W g) (nt.W g') y1 y2 y3 y4 z1 z2 z3 z4 a2 a3 b2 b3 b1)

/-! ## The row data of case E3 -/

lemma rowData_of_E3 {nt : ZNet 4 h₁ 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    {i j i' j' : Fin 4} {ja jb : Fin h₁} {ρ : ℝ} (hR : E3Rows nt p q r s i j i' j' ja jb ρ)
    (hcard : (Finset.univ.filter fun u => nt.s u = 0).card = 4) :
    ∃ c1 c2 c3 c4 : ℝ, RowData4 nt i i' j j' j0 k0 ja jb c1 c2 c3 c4 ρ := by
  obtain ⟨hct, ⟨hab, -, hsa, hsb, hfa, hfb⟩, hρ, ⟨lam, hlam, hla⟩, ⟨mu, hmu, hmb⟩⟩ := hR
  have hcov := WipNormal73z2.R1S73.cover4 p q r s hpq hpr hps hqr hqs hrs
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := crossTuple_facts hpq hpr hps hqr hqs hrs hcov hct
  obtain ⟨c1, hc1, hr1⟩ : ∃ c1 : ℝ, c1 ≠ 0 ∧ ∀ x, lin (nt.A j0) x = c1 * (x i - x i') := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨ca, hca.ne', fun x => by rw [lin_pairVec hj0 x, e1, e2]⟩
    · exact ⟨-ca, neg_ne_zero.2 hca.ne', fun x => by rw [lin_pairVec hj0 x, e1, e2]; ring⟩
  obtain ⟨c2, hc2, hr2⟩ : ∃ c2 : ℝ, c2 ≠ 0 ∧ ∀ x, lin (nt.A k0) x = c2 * (x j - x j') := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨cb, hcb.ne', fun x => by rw [lin_pairVec hk0 x, e1, e2]⟩
    · exact ⟨-cb, neg_ne_zero.2 hcb.ne', fun x => by rw [lin_pairVec hk0 x, e1, e2]; ring⟩
  have fm0 : FM p q r s (nt.A j0) := ⟨ca, Or.inl hj0⟩
  have fmk : FM p q r s (nt.A k0) := ⟨cb, Or.inr hk0⟩
  have h13 : j0 ≠ ja := fun e => hfa (e ▸ fm0)
  have h14 : j0 ≠ jb := fun e => hfb (e ▸ fm0)
  have h23 : k0 ≠ ja := fun e => hfa (e ▸ fmk)
  have h24 : k0 ≠ jb := fun e => hfb (e ▸ fmk)
  have hs0 : nt.s j0 = 0 := by
    have e := lin_pairVec hj0 (diag 1)
    rw [lin_diag, one_mul] at e
    rw [ZNet.s, e]
    simp [diag]
  have hsk : nt.s k0 = 0 := by
    have e := lin_pairVec hk0 (diag 1)
    rw [lin_diag, one_mul] at e
    rw [ZNet.s, e]
    simp [diag]
  have hS : ({j0, k0, ja, jb} : Finset (Fin h₁)) ⊆ Finset.univ.filter fun u => nt.s u = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hk with e | e | e | e <;> rw [e]
    exacts [hs0, hsk, hsa, hsb]
  have n1 : j0 ∉ ({k0, ja, jb} : Finset (Fin h₁)) := by simp [hjk, h13, h14]
  have n2 : k0 ∉ ({ja, jb} : Finset (Fin h₁)) := by simp [h23, h24]
  have hcS : ({j0, k0, ja, jb} : Finset (Fin h₁)).card = 4 := by
    rw [Finset.card_insert_of_not_mem n1, Finset.card_insert_of_not_mem n2,
      Finset.card_doubleton hab]
  have heq := Finset.eq_of_subset_of_card_le hS (by rw [hcard, hcS])
  refine ⟨c1, c2, lam, mu,
    { hii' := h2.symm, hij := h6, hij' := h4.symm, hi'j := h3, hi'j' := h1, hjj' := h5.symm,
      h12 := hjk, h13 := h13, h14 := h14, h23 := h23, h24 := h24, h34 := hab,
      hzs := fun k => ⟨fun hk0' => ?_, fun hk => ?_⟩,
      hc1 := hc1, hc2 := hc2, hc3 := hlam, hc4 := hmu, hρ := hρ,
      hr1 := hr1, hr2 := hr2, hr3 := hla, hr4 := hmb }⟩
  · have hmem : k ∈ Finset.univ.filter fun u => nt.s u = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0'⟩
    rw [← heq] at hmem
    simpa using hmem
  · rcases hk with e | e | e | e <;> rw [e]
    exacts [hs0, hsk, hsa, hsb]

/-! ## Case E3 is impossible -/

/-- **Case E3 is impossible** (no `hβ` needed). -/
theorem e3_false (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hE : E3Case nt m c p q r s) : False := by
  obtain ⟨hnm, hnc, hmc, hTn, -, hTc, -, hdc⟩ := hR
  obtain ⟨i, j, i', j', ja, jb, ρ, hrows, hcard, ⟨κ, ω, hform, hK1, hK2, -, -, -, -⟩, -⟩ := hE
  have hct := hrows.1
  obtain ⟨c1, c2, c3, c4, D⟩ :=
    rowData_of_E3 hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hrows hcard
  have hκ : κ ≠ 0 := fun e => by
    rw [e, abs_zero] at hK1
    linarith
  have hκρ : κ - ρ * ω ≠ 0 := fun e => by
    rw [e, abs_zero] at hK2
    linarith
  rcases pos_or_neg_unique nt hcard (exists_pos_row nt hTn) (exists_neg_row nt hβm) with
    ⟨P, hPs, hP⟩ | ⟨Q, hQs, hQ⟩
  · -- one positive-sum row
    have hWc : nt.W c P = 0 := by
      have e := Tp_single nt hPs hP c
      rw [hTc] at e
      exact (mul_eq_zero.1 e.symm).resolve_right hPs.ne'
    exact plus_false4 nt hdc hct D hκ hκρ hform hP hWc
  · -- one negative-sum row
    have hW0 : ∀ k, nt.negIn.Tp k = 0 → nt.W k Q = 0 := fun k hk => by
      rw [negTp_single nt hQs hQ k] at hk
      exact (mul_eq_zero.1 hk).resolve_right (neg_ne_zero.2 hQs.ne)
    exact minus_false4 nt h hnm hnc hmc hβm hdn hdc D hQ hW0

end E3H

/-- **Step `b2q_E3`.** Case E3 reduces to the comparator: it is in fact impossible
(`E3H.e3_false`), so the conclusion holds vacuously. -/
theorem e3_comparator (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m) (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) (hnp : WipNormal73z2.NoProp nt) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb) (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) (hid : ∀ x : Point 4, Maximum 4 x = nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x)) (hneg : ∃ x : Point 4, nt.Gp m x < 0) (hpos : ∃ x : Point 4, 0 < nt.Gp m x) (hE : E3Case nt m c p q r s) : ∃ κ : ℝ, |κ| = 1 ∧ ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) :=
  (E3H.e3_false nt h hR hdn hβm hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hE).elim

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.e3_comparator
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.E3H.e3_false
