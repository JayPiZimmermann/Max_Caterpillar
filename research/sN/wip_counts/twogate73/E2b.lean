import research.sN.wip_counts.twogate73.E2a

/-! # twogate73 / E2b: case E2b of `twoGate_classify_full` is impossible

Step `b2p_E2b` of lane B. In case `E2bCase` the zero-sum first rows are exactly the frame rows
`x_i - x_i'`, `x_j - x_j'`, the cross root `x_i - x_j` and the oblique row
`x_i' - θ x_i - (1-θ) x_j'` (`0 < θ < 1`; labels `CrossTuple p q r s i j i' j'`), and
`d_c Gp_c = κ (A - B) + ω psiB i i' j j' θ` with `|κ|, |κ + (1-θ)ω| ≥ 1`. The free cross walls
`Wc = {x_i = x_j' ≥ ·}` (slope `κ`) and `Wd = {x_i' = x_j ≥ ·}` (slope `κ + (1-θ)ω`) lie in two
opposite cells of the four zero-sum row hyperplanes. We show that this configuration is
impossible, so the step theorem `e2b_comparator` holds vacuously.

Hand proof (E1/E2a skeleton, simpler).
* Write a pure hinge sum over the four rows at a point off the row hyperplanes as
  `Σ_k X_k a_k` (`X_k` = weight times orientation of an active row, `0` for an inactive row);
  `a_1 - (1-θ) a_2 - (1-θ) a_3 + a_4 = 0` is the only relation. At `y ∈ cell(Wc)` and
  `z ∈ cell(Wd)` the activity patterns are complementary, so `X_k Y_k = 0` for the coefficient
  vectors of *any two* pure hinge sums at `y` and at `z` (`phlB`, algebra `phlB_alg`): a slope
  `λ(e_i - e_j')`, `λ ≠ 0`, at `y` and a slope `μ(e_i' - e_j)`, `μ ≠ 0`, at `z` are incompatible.
* One positive-sum row: `Gp_c` is a pure hinge sum with slopes `κ(e_i - e_j')` at `Wc` and
  `(κ + (1-θ)ω)(e_i' - e_j)` at `Wd`: contradiction with `phlB`.
* One negative-sum row: at each of the two wall points some gate `g ∈ {n, c}` with `β_g = 0`
  takes a kink: it is critical with nonzero slope along the kink direction and zero slope along
  the two flat directions (`kink_gate`: `lock_gen` if `c` contributes nothing along the kink
  direction, otherwise `crit_flat` for `c`). The two gates may differ; both are pure hinge sums
  (`W_gQ = 0`), and `phlB` gives the contradiction. Neither `hβ`, WallSlope, `split_minus`, NoProp
  nor `¬OneGateEnd` is used.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (Gm)

namespace E2bH

open E1H E2aH

variable {h₁ : ℕ}

/-! ## Row data of case E2b -/

/-- The four zero-sum rows of case E2b: `t1 ∝ x_i - x_i'`, `t2 ∝ x_j - x_j'`, `t3 ∝ x_i - x_j`,
`t4 ∝ x_i' - θ x_i - (1-θ) x_j'`, and no other zero-sum row. -/
structure RowData3 (nt : ZNet 4 h₁ 3) (i i' j j' : Fin 4) (t1 t2 t3 t4 : Fin h₁)
    (c1 c2 c3 c4 θ : ℝ) : Prop where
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
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hr1 : ∀ x, lin (nt.A t1) x = c1 * (x i - x i')
  hr2 : ∀ x, lin (nt.A t2) x = c2 * (x j - x j')
  hr3 : ∀ x, lin (nt.A t3) x = c3 * (x i - x j)
  hr4 : ∀ x, lin (nt.A t4) x = c4 * (x i' - θ * x i - (1 - θ) * x j')

lemma phs_four3 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (w : Fin h₁ → ℝ)
    (y v : Point 4) :
    phs nt w y v =
      (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) * (v i - v i') +
      (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) * (v j - v j') +
      (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) * (v i - v j) +
      (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) * (v i' - θ * v i - (1 - θ) * v j') := by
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

lemma phlB_alg {X1 X2 X3 X4 Y1 Y2 Y3 Y4 θ : ℝ} (hθ1 : θ < 1) (h1 : X1 * Y1 = 0)
    (h2 : X2 * Y2 = 0) (h3 : X3 * Y3 = 0) (h4 : X4 * Y4 = 0)
    (ha : X4 - X1 = 0) (hb : X2 - X3 = 0) (hc : Y1 + Y3 - θ * Y4 = 0)
    (hd : Y2 + (1 - θ) * Y4 = 0) (he : Y4 - Y1 ≠ 0) : X1 + X3 - θ * X4 = 0 := by
  by_cases hX1 : X1 = 0
  · have hX4 : X4 = 0 := by linear_combination ha + hX1
    by_cases hX3 : X3 = 0
    · rw [hX1, hX3, hX4]
      ring
    · exfalso
      have hY3 : Y3 = 0 := (mul_eq_zero.1 h3).resolve_left hX3
      have hX2 : X2 ≠ 0 := fun e => hX3 (by linear_combination e - hb)
      have hY2 : Y2 = 0 := (mul_eq_zero.1 h2).resolve_left hX2
      have hY4 : Y4 = 0 := by
        have h0 : (1 - θ) * Y4 = 0 := by linear_combination hd - hY2
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact absurd h0 (by linarith)
        · exact h0
      have hY1 : Y1 = 0 := by linear_combination hc - hY3 + θ * hY4
      exact he (by rw [hY1, hY4]; ring)
  · exfalso
    have hY1 : Y1 = 0 := (mul_eq_zero.1 h1).resolve_left hX1
    have hX4 : X4 ≠ 0 := fun e => hX1 (by linear_combination e - ha)
    have hY4 : Y4 = 0 := (mul_eq_zero.1 h4).resolve_left hX4
    exact he (by rw [hY1, hY4]; ring)

/-- **Complementary activity on the cells of `Wc` and `Wd`**, for two possibly different pure
hinge sums (weights `w` at `y`, `w'` at `z`): a slope `λ(e_i - e_j')` at `y` and a slope
`μ(e_i' - e_j)` with `μ ≠ 0` at `z` force `λ = 0`. -/
lemma phlB {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ)
    (w w' : Fin h₁ → ℝ) {y z : Point 4}
    (hy1 : y i' < y i) (hy2 : y j < y j') (hy3 : y j < y i)
    (hy4 : y i' - θ * y i - (1 - θ) * y j' < 0)
    (hz1 : z i < z i') (hz2 : z j' < z j) (hz3 : z i < z j)
    (hz4 : 0 < z i' - θ * z i - (1 - θ) * z j')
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
  rw [phs_four3 D] at ha hb hc hd he ⊢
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
    ite_mul_ite_zero (fun p1 p2 => not_both_pos hz4 hy4
      (by rw [← D.hr4]; exact p2) (by rw [← D.hr4]; exact p1)) _ _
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
  have e := phlB_alg D.hθ1 m1 m2 m3 m4 (by linear_combination ha) (by linear_combination hb)
    (by linear_combination hc) (by linear_combination (-1 : ℝ) * hd)
    (fun h0 => he (by linear_combination h0))
  linear_combination e

/-! ## Smallness of the test steps and signs of the rows -/

lemma row4b_unit_le {i i' j' : Fin 4} (h1 : i ≠ i') (h2 : i ≠ j') (h3 : i' ≠ j') {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (u : Fin 4) :
    |(unitVec u : Point 4) i' - θ * (unitVec u : Point 4) i -
      (1 - θ) * (unitVec u : Point 4) j'| ≤ 1 := by
  unfold unitVec
  by_cases a : i' = u
  · have hb : i ≠ u := fun e => h1 (e.trans a.symm)
    have hc : j' ≠ u := fun e => h3 (a.trans e.symm)
    rw [if_pos a, if_neg hb, if_neg hc, abs_le]
    constructor <;> linarith
  · by_cases b : i = u
    · have hc : j' ≠ u := fun e => h2 (b.trans e.symm)
      rw [if_neg a, if_pos b, if_neg hc, abs_le]
      constructor <;> linarith
    · by_cases c : j' = u
      · rw [if_neg a, if_neg b, if_pos c, abs_le]
        constructor <;> linarith
      · rw [if_neg a, if_neg b, if_neg c, abs_le]
        constructor <;> linarith

lemma small_rows3 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (y : Point 4)
    (hy1 : 1 ≤ |y i - y i'|) (hy2 : 1 ≤ |y j - y j'|) (hy3 : 1 ≤ |y i - y j|)
    (hy4 : 1 ≤ |y i' - θ * y i - (1 - θ) * y j'|) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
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
    exact small_row D.hc4 hy4 hδ (row4b_unit_le D.hii' D.hij' D.hi'j' D.hθ0 D.hθ1 u)

lemma small_wc3 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wc i i' j α β)| := by
  refine small_rows3 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wc_i, wc_i' D.hii', show (0 : ℝ) - -α = α by ring, abs_of_pos (by linarith)]
    exact hα
  · rw [wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj', show -β - (0 : ℝ) = -β by ring, abs_neg,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i, wc_j D.hij D.hi'j, show (0 : ℝ) - -β = β by ring, abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i, wc_i' D.hii', wc_j' D.hij' D.hi'j' D.hjj',
      show -α - θ * (0 : ℝ) - (1 - θ) * 0 = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα

lemma small_wd3 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wd i i' j α β)| := by
  have q1 : θ * 1 ≤ θ * α := mul_le_mul_of_nonneg_left hα D.hθ0.le
  have q2 : (1 - θ) * 1 ≤ (1 - θ) * β :=
    mul_le_mul_of_nonneg_left hβ (by linarith [D.hθ1])
  refine small_rows3 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wd_i, wd_i' D.hii', show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj', show (0 : ℝ) - -β = β by ring,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wd_i, wd_j D.hij D.hi'j, show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_i, wd_i' D.hii', wd_j' D.hij' D.hi'j' D.hjj',
      show (0 : ℝ) - θ * -α - (1 - θ) * -β = θ * α + (1 - θ) * β by ring,
      abs_of_pos (by linarith)]
    linarith

lemma wc_sg3 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wc i i' j α β i' < wc i i' j α β i ∧ wc i i' j α β j < wc i i' j α β j' ∧
      wc i i' j α β j < wc i i' j α β i ∧
      wc i i' j α β i' - θ * wc i i' j α β i - (1 - θ) * wc i i' j α β j' < 0 := by
  rw [wc_i, wc_i' D.hii', wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj']
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma wd_sg3 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wd i i' j α β i < wd i i' j α β i' ∧ wd i i' j α β j' < wd i i' j α β j ∧
      wd i i' j α β i < wd i i' j α β j ∧
      0 < wd i i' j α β i' - θ * wd i i' j α β i - (1 - θ) * wd i i' j α β j' := by
  rw [wd_i, wd_i' D.hii', wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj']
  have h1 := mul_pos D.hθ0 hα
  have h2 := mul_pos (sub_pos.2 D.hθ1) hβ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## The E2b formula near `Wc` and `Wd` -/

lemma form_wc3 {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω θ : ℝ)
    (x : Point 4) (h1 : x i' < x i) (h2 : x j < x j')
    (h4 : x i' - θ * x i - (1 - θ) * x j' ≤ 0) :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiB i i' j j' θ x = κ * (x i - x j') := by
  have hA : max (x p) (x q) = x i := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h1.le
    · exact max_eq_right h1.le
  have hB : max (x r) (x s) = x j' := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h2.le
    · exact max_eq_left h2.le
  unfold psiB
  rw [hA, hB, relu_of_nonpos h4, relu_of_nonpos (by linarith : x i' - x i ≤ 0),
    relu_of_nonpos (by linarith : x j - x j' ≤ 0)]
  ring

lemma form_wd3 {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω θ : ℝ)
    (x : Point 4) (h1 : x i < x i') (h2 : x j' < x j)
    (h4 : 0 ≤ x i' - θ * x i - (1 - θ) * x j') :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiB i i' j j' θ x =
      (κ + (1 - θ) * ω) * (x i' - x j) := by
  have hA : max (x p) (x q) = x i' := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h1.le
    · exact max_eq_left h1.le
  have hB : max (x r) (x s) = x j := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h2.le
    · exact max_eq_right h2.le
  unfold psiB
  rw [hA, hB, relu_of_nonneg h4, relu_of_nonneg (by linarith : (0 : ℝ) ≤ x i' - x i),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ x j - x j')]
  ring

lemma hf_wc3 {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiB i i' j j' θ x)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wc i i' j α β + t • unitVec u) =
      κ * ((wc i i' j α β + t • unitVec u) i - (wc i i' j α β + t • unitVec u) j') := by
  have co : ∀ k, (wc i i' j α β + t • unitVec u) k =
      wc i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  have q1 : θ * (-(1 / 2)) < θ * (t * (unitVec u : Point 4) i) :=
    mul_lt_mul_of_pos_left b1.1 hθ0
  have q2 : (1 - θ) * (-(1 / 2)) < (1 - θ) * (t * (unitVec u : Point 4) j') :=
    mul_lt_mul_of_pos_left b4.1 (by linarith)
  rw [hform]
  apply form_wc3 hct <;>
    simp only [co, wc_i, wc_i' hii', wc_j hij hi'j, wc_j' hij' hi'j' hjj'] <;> linarith

lemma hf_wd3 {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiB i i' j j' θ x)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wd i i' j α β + t • unitVec u) =
      (κ + (1 - θ) * ω) *
        ((wd i i' j α β + t • unitVec u) i' - (wd i i' j α β + t • unitVec u) j) := by
  have co : ∀ k, (wd i i' j α β + t • unitVec u) k =
      wd i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  have q1 : θ * (t * (unitVec u : Point 4) i) < θ * (1 / 2) := mul_lt_mul_of_pos_left b1.2 hθ0
  have q2 : (1 - θ) * (t * (unitVec u : Point 4) j') < (1 - θ) * (1 / 2) :=
    mul_lt_mul_of_pos_left b4.2 (by linarith)
  have q3 : θ * 1 ≤ θ * α := mul_le_mul_of_nonneg_left hα hθ0.le
  have q4 : (1 - θ) * 1 ≤ (1 - θ) * β := mul_le_mul_of_nonneg_left hβ (by linarith)
  rw [hform]
  apply form_wd3 hct <;>
    simp only [co, wd_i, wd_i' hii', wd_j hij hi'j, wd_j' hij' hi'j' hjj'] <;> linarith

/-! ## Gates at `-∞`: some gate takes a kink at a wall point -/

/-- At a wall point with kink direction `u` and flat directions `v1`, `v2`, one of the gates
`n`, `c` (with `β = 0`) is critical with nonzero slope along `u` and zero slopes along `v1`,
`v2`. -/
lemma kink_gate (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hβm : 0 < nt.negIn.Tp m)
    (hdn : 0 < nt.d n) (hdc : 0 < nt.d c) (y : Point 4) (u v1 v2 : Fin 4)
    (hsm : ∀ δ : ℝ, |δ| < 1 → ∀ w : Fin 4, ∀ k, nt.s k = 0 →
      |lin (nt.A k) (δ • unitVec w)| < |lin (nt.A k) y|)
    (hu : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec u) +
      Maximum 4 (y + (-δ) • unitVec u) - 2 * Maximum 4 y = δ)
    (hv1 : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec v1) +
      Maximum 4 (y + (-δ) • unitVec v1) - 2 * Maximum 4 y = 0)
    (hv2 : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec v2) +
      Maximum 4 (y + (-δ) • unitVec v2) - 2 * Maximum 4 y = 0) :
    ∃ g : Fin 3, (g = n ∨ g = c) ∧ nt.negIn.Tp g = 0 ∧ Gm nt g y = 0 ∧
      slopeM nt g y (unitVec u) ≠ 0 ∧ slopeM nt g y (unitVec v1) = 0 ∧
      slopeM nt g y (unitVec v2) = 0 := by
  by_cases hc0 : nt.negIn.Tp c ≠ 0 ∨ Gm nt c y ≠ 0 ∨ slopeM nt c y (unitVec u) = 0
  · obtain ⟨hs, hG, a1, a2, a3⟩ :=
      lock_gen nt h hnm hnc hmc hβm hdn hdc y u v1 v2 hsm hu hv1 hv2 hc0
    exact ⟨n, Or.inl rfl, hs, hG, a1, a2, a3⟩
  · push_neg at hc0
    obtain ⟨hbc, hG, hsl⟩ := hc0
    exact ⟨c, Or.inr rfl, hbc, hG, hsl,
      crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn y v1 hsm hv1 hbc hG,
      crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn y v2 hsm hv2 hbc hG⟩

/-! ## The two branches -/

/-- **One positive-sum row**: `Gp_c` is a pure hinge sum, contradicting `phlB`. -/
lemma plus_false3 (nt : ZNet 4 h₁ 3) {c : Fin 3} (hdc : 0 < nt.d c) {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') {t1 t2 t3 t4 : Fin h₁} {c1 c2 c3 c4 θ : ℝ}
    (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {κ ω : ℝ} (hκ : κ ≠ 0)
    (hκω : κ + (1 - θ) * ω ≠ 0)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiB i i' j j' θ x)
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
      κ * ((unitVec u : Point 4) i - (unitVec u : Point 4) j') := fun u => by
    rw [← gpSlope_eq_phs nt hP hWc]
    exact plus_slope_gen nt c _ u _ (by rw [wc_i, wc_j' hij' hi'j' hjj'])
      (small_wc3 D le_rfl le_rfl h14 u)
      (hf_wc3 hct hii' hij hij' hi'j hi'j' hjj' D.hθ0 D.hθ1 hform le_rfl le_rfl u)
  have sz : ∀ u, nt.d c * phs nt (nt.W c) (wd i i' j 1 1) (unitVec u) =
      (κ + (1 - θ) * ω) * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j) := fun u => by
    rw [← gpSlope_eq_phs nt hP hWc]
    exact plus_slope_gen nt c _ u _ (by rw [wd_i' hii', wd_j hij hi'j])
      (small_wd3 D le_rfl le_rfl h14 u)
      (hf_wd3 hct hii' hij hij' hi'j hi'j' hjj' D.hθ0 D.hθ1 hform le_rfl le_rfl u)
  have yi := sy i
  have yi' := sy i'
  have yj := sy j
  have zi := sz i
  have zi' := sz i'
  have zj' := sz j'
  simp only [uv_a, uv_b hii', uv_b hii'.symm, uv_b hij, uv_b hij.symm, uv_b hij', uv_b hij'.symm,
    uv_b hi'j, uv_b hi'j.symm, uv_b hi'j', uv_b hi'j'.symm, uv_b hjj', uv_b hjj'.symm]
    at yi yi' yj zi zi' zj'
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg3 D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg3 D (α := 1) (β := 1) one_pos one_pos
  have e := phlB D (nt.W c) (nt.W c) y1 y2 y3 y4 z1 z2 z3 z4
    (zom hdc' (by linear_combination yi')) (zom hdc' (by linear_combination yj))
    (zom hdc' (by linear_combination zi)) (zom hdc' (by linear_combination zj'))
    (fun h0 => hκω (by linear_combination nt.d c * h0 - zi'))
  exact hκ (by linear_combination nt.d c * e - yi)

/-- **One negative-sum row**: kink-taking gates at `Wc` and `Wd` contradict `phlB`. -/
lemma minus_false3 (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hβm : 0 < nt.negIn.Tp m)
    (hdn : 0 < nt.d n) (hdc : 0 < nt.d c) {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData3 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {Q : Fin h₁}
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
      (fun δ hδ u => small_wc3 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wc_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wc_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wc_j hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
  obtain ⟨g', -, hg', -, b1, b2, b3⟩ :=
    kink_gate nt h hnm hnc hmc hβm hdn hdc (wd i i' j 1 1) i' i j'
      (fun δ hδ u => small_wd3 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wd_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wd_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wd_j' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
  simp only [slopeM_eq_phs nt hQ (hW0 g hg)] at a1 a2 a3
  simp only [slopeM_eq_phs nt hQ (hW0 g' hg')] at b1 b2 b3
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg3 D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg3 D (α := 1) (β := 1) one_pos one_pos
  exact a1 (phlB D (nt.W g) (nt.W g') y1 y2 y3 y4 z1 z2 z3 z4 a2 a3 b2 b3 b1)

/-! ## The row data of case E2b -/

lemma rowData_of_E2b {nt : ZNet 4 h₁ 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    {i j i' j' : Fin 4} {ja jb : Fin h₁} {θ : ℝ} (hR : E2bRows nt p q r s i j i' j' ja jb θ)
    (hcard : (Finset.univ.filter fun u => nt.s u = 0).card = 4) :
    ∃ c1 c2 c3 c4 : ℝ, RowData3 nt i i' j j' j0 k0 ja jb c1 c2 c3 c4 θ := by
  obtain ⟨hct, ⟨hab, -, hsa, hsb, hfa, hfb⟩, hθ, hθ1, ⟨lam, hlam, hla⟩, ⟨mu, hmu, hmb⟩⟩ := hR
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
      hc1 := hc1, hc2 := hc2, hc3 := hlam, hc4 := hmu, hθ0 := hθ, hθ1 := hθ1,
      hr1 := hr1, hr2 := hr2, hr3 := hla, hr4 := hmb }⟩
  · have hmem : k ∈ Finset.univ.filter fun u => nt.s u = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0'⟩
    rw [← heq] at hmem
    simpa using hmem
  · rcases hk with e | e | e | e <;> rw [e]
    exacts [hs0, hsk, hsa, hsb]

/-! ## Case E2b is impossible -/

/-- **Case E2b is impossible** (no `hβ` needed). -/
theorem e2b_false (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hE : E2bCase nt m c p q r s) : False := by
  obtain ⟨hnm, hnc, hmc, hTn, -, hTc, -, hdc⟩ := hR
  obtain ⟨i, j, i', j', ja, jb, θ, hrows, hcard, ⟨κ, ω, hform, hK1, hK2, -, -, -⟩, -⟩ := hE
  have hct := hrows.1
  obtain ⟨c1, c2, c3, c4, D⟩ :=
    rowData_of_E2b hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hrows hcard
  have hκ : κ ≠ 0 := fun e => by
    rw [e, abs_zero] at hK1
    linarith
  have hκω : κ + (1 - θ) * ω ≠ 0 := fun e => by
    rw [e, abs_zero] at hK2
    linarith
  rcases pos_or_neg_unique nt hcard (exists_pos_row nt hTn) (exists_neg_row nt hβm) with
    ⟨P, hPs, hP⟩ | ⟨Q, hQs, hQ⟩
  · -- one positive-sum row
    have hWc : nt.W c P = 0 := by
      have e := Tp_single nt hPs hP c
      rw [hTc] at e
      exact (mul_eq_zero.1 e.symm).resolve_right hPs.ne'
    exact plus_false3 nt hdc hct D hκ hκω hform hP hWc
  · -- one negative-sum row
    have hW0 : ∀ k, nt.negIn.Tp k = 0 → nt.W k Q = 0 := fun k hk => by
      rw [negTp_single nt hQs hQ k] at hk
      exact (mul_eq_zero.1 hk).resolve_right (neg_ne_zero.2 hQs.ne)
    exact minus_false3 nt h hnm hnc hmc hβm hdn hdc D hQ hW0

end E2bH

/-- **Step `b2p_E2b`.** Case E2b reduces to the comparator: it is in fact impossible
(`E2bH.e2b_false`), so the conclusion holds vacuously. -/
theorem e2b_comparator (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m) (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) (hnp : WipNormal73z2.NoProp nt) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb) (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) (hid : ∀ x : Point 4, Maximum 4 x = nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x)) (hneg : ∃ x : Point 4, nt.Gp m x < 0) (hpos : ∃ x : Point 4, 0 < nt.Gp m x) (hE : E2bCase nt m c p q r s) : ∃ κ : ℝ, |κ| = 1 ∧ ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) :=
  (E2bH.e2b_false nt h hR hdn hβm hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hE).elim

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.e2b_comparator
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.E2bH.e2b_false
