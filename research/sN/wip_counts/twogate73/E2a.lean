import research.sN.wip_counts.twogate73.E1

/-! # twogate73 / E2a: case E2a of `twoGate_classify_full` is impossible

Step `b2o_E2a` of lane B. In case `E2aCase` the zero-sum first rows are exactly the frame rows
`x_i - x_i'`, `x_j - x_j'`, the cross root `x_i - x_j` and the oblique row
`x_i' + θ x_j - (1+θ) x_j'` (`θ > 0`; labels `CrossTuple p q r s i j i' j'`), and
`d_c Gp_c = κ (A - B) + ω psiA i' j j' θ` with `|κ|, |κ + ω| ≥ 1`. The free cross walls are
`Wa = {x_i' = x_j' ≥ ·}` (slope `κ`), `Wc = {x_i = x_j' ≥ ·}` (slope `κ`) and
`Wd = {x_i' = x_j ≥ ·}` (slope `κ + ω`). We show that this configuration is impossible, so the
step theorem `e2a_comparator` holds vacuously.

Hand proof (same skeleton as `E1H.e1_false`).
* A *pure hinge sum* over the four zero-sum rows has slope `Σ w_k [A_k·y > 0] A_k` near a point
  off the row hyperplanes (`phs`). At `y ∈ cell(Wc)` and `z ∈ cell(Wd)` the activity patterns
  are complementary, and a four-term computation (`phl2_alg`, `phl2`) gives: if the slope at `y`
  has `S_y(e_i') + S_y(e_j) = 0` and the slope at `z` has zero `e_i`, `e_j'` parts and nonzero
  `e_i'` part, then `S_y(e_i) = 0`. At `w ∈ cell(Wa)` (with `x_i > x_j`) and `z ∈ cell(Wd)` the
  first row has the same activity and the others are complementary (`phl_ad`): zero `e_i` parts
  at `w` and `z` and a nonzero `e_i'` part at `w` force a zero `e_i'` part at `z`.
* One positive-sum row: `Gp_c` is a pure hinge sum with slopes `κ(e_i - e_j')` on `Wc` and
  `(κ+ω)(e_i' - e_j)` on `Wd`: `phl2` gives `κ = 0`.
* One negative-sum row `Q`: gates at `-∞` (`β_k = 0`) are pure hinge sums. At wall points the
  `-∞` identity has second difference `δ` along the top coordinates and `0` along the others.
  Only one of `n, c` gated: that gate takes the whole kink on `Wc` and `Wd`, contradicting
  `phl2`. Both gated (`both_core`): if `c` takes a kink at the `Wd` point, `phl2` for `Gm_c`
  (whose slopes are those of `Gp_c` minus `ellD`) gives `κ = 0`; otherwise `n` takes the whole
  kink there, so (by `phl2`, `phl_ad` for `n`) `c` takes a kink at the `Wc` point and at the `Wa`
  point, which kills `ellD` and again `phl2` for `Gm_c` contradicts the kink of `c` on `Wc`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (Gm Gm_eq ellD Gp_sub_Gm)

namespace E2aH

open E1H

variable {h₁ : ℕ}

/-! ## Row data of case E2a -/

/-- The four zero-sum rows of case E2a: `t1 ∝ x_i - x_i'`, `t2 ∝ x_j - x_j'`, `t3 ∝ x_i - x_j`,
`t4 ∝ x_i' + θ x_j - (1+θ) x_j'`, and no other zero-sum row. -/
structure RowData2 (nt : ZNet 4 h₁ 3) (i i' j j' : Fin 4) (t1 t2 t3 t4 : Fin h₁)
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
  hθ : 0 < θ
  hr1 : ∀ x, lin (nt.A t1) x = c1 * (x i - x i')
  hr2 : ∀ x, lin (nt.A t2) x = c2 * (x j - x j')
  hr3 : ∀ x, lin (nt.A t3) x = c3 * (x i - x j)
  hr4 : ∀ x, lin (nt.A t4) x = c4 * (x i' + θ * x j - (1 + θ) * x j')

lemma phs_four2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (w : Fin h₁ → ℝ)
    (y v : Point 4) :
    phs nt w y v =
      (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) * (v i - v i') +
      (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) * (v j - v j') +
      (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) * (v i - v j) +
      (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) * (v i' + θ * v j - (1 + θ) * v j') := by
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

/-- The slopes of a pure hinge sum over zero-sum rows sum to zero. -/
lemma phs_sum2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (w : Fin h₁ → ℝ)
    (z : Point 4) :
    phs nt w z (unitVec i) + phs nt w z (unitVec i') + phs nt w z (unitVec j) +
      phs nt w z (unitVec j') = 0 := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  rw [phs_four2 D, phs_four2 D, phs_four2 D, phs_four2 D]
  simp only [unitVec, if_pos rfl, if_neg hii', if_neg hii'.symm, if_neg hij, if_neg hij.symm,
    if_neg hij', if_neg hij'.symm, if_neg hi'j, if_neg hi'j.symm, if_neg hi'j',
    if_neg hi'j'.symm, if_neg hjj', if_neg hjj'.symm, ite_true]
  ring

/-! ## The four-term algebra -/

lemma phl2_alg {X1 X2 X3 X4 Y1 Y2 Y3 Y4 θ : ℝ} (hθ : 0 < θ) (h1 : X1 * Y1 = 0)
    (h2 : X2 * Y2 = 0) (h3 : X3 * Y3 = 0) (h4 : X4 * Y4 = 0)
    (ha : -X1 + X2 - X3 + (1 + θ) * X4 = 0) (hb : Y1 + Y3 = 0)
    (hc : Y2 + (1 + θ) * Y4 = 0) (hd : Y4 - Y1 ≠ 0) : X1 + X3 = 0 := by
  by_cases hY1 : Y1 = 0
  · have hY4 : Y4 ≠ 0 := fun e => hd (by rw [e, hY1]; ring)
    have hX4 : X4 = 0 := (mul_eq_zero.1 h4).resolve_right hY4
    have hY2 : Y2 ≠ 0 := fun e => by
      have h0 : (1 + θ) * Y4 = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · exact hY4 h0
    have hX2 : X2 = 0 := (mul_eq_zero.1 h2).resolve_right hY2
    rw [hX4, hX2] at ha
    linarith
  · have hX1 : X1 = 0 := (mul_eq_zero.1 h1).resolve_right hY1
    have hY3 : Y3 ≠ 0 := fun e => hY1 (by linarith)
    have hX3 : X3 = 0 := (mul_eq_zero.1 h3).resolve_right hY3
    rw [hX1, hX3]
    ring

lemma phl_ad_alg {X1 X3 X4 Y1 Y3 Y4 : ℝ} (h1 : X1 = Y1) (h3 : X3 * Y3 = 0) (h4 : X4 * Y4 = 0)
    (ha : X1 + X3 = 0) (hb : X4 - X1 ≠ 0) (hc : Y1 + Y3 = 0) : Y4 - Y1 = 0 := by
  have e3 : X3 = -X1 := by linarith
  have e4 : Y3 = -X1 := by rw [← h1] at hc; linarith
  have hsq : X1 * X1 = 0 := by
    rw [e3, e4] at h3
    linear_combination h3
  have hx1 : X1 = 0 := mul_self_eq_zero.1 hsq
  have hX4 : X4 ≠ 0 := fun e => hb (by rw [e, hx1]; ring)
  have hY4 : Y4 = 0 := (mul_eq_zero.1 h4).resolve_left hX4
  rw [hY4, ← h1, hx1]
  ring

lemma same_act {c g g' : ℝ} (hg : g < 0) (hg' : g' < 0) : 0 < c * g ↔ 0 < c * g' := by
  constructor <;> intro h0
  · have hc : c < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonpos_of_nonneg_of_nonpos hc hg.le
      linarith
    exact mul_pos_of_neg_of_neg hc hg'
  · have hc : c < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonpos_of_nonneg_of_nonpos hc hg'.le
      linarith
    exact mul_pos_of_neg_of_neg hc hg

/-- **Complementary activity on the cells of `Wc` and `Wd`.** -/
lemma phl2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (w : Fin h₁ → ℝ)
    {y z : Point 4}
    (hy1 : y i' < y i) (hy2 : y j < y j') (hy3 : y j < y i)
    (hy4 : y i' + θ * y j - (1 + θ) * y j' < 0)
    (hz1 : z i < z i') (hz2 : z j' < z j) (hz3 : z i < z j)
    (hz4 : 0 < z i' + θ * z j - (1 + θ) * z j')
    (ha : phs nt w y (unitVec i') + phs nt w y (unitVec j) = 0)
    (hb : phs nt w z (unitVec i) = 0) (hc : phs nt w z (unitVec j') = 0)
    (hd : phs nt w z (unitVec i') ≠ 0) :
    phs nt w y (unitVec i) = 0 := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  rw [phs_four2 D, phs_four2 D] at ha
  rw [phs_four2 D] at hb hc hd ⊢
  have m1 : (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) *
      (if 0 < lin (nt.A t1) z then w t1 * c1 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hy1) (sub_neg.2 hz1)
      (by rw [← D.hr1]; exact p1) (by rw [← D.hr1]; exact p2)) _ _
  have m2 : (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) *
      (if 0 < lin (nt.A t2) z then w t2 * c2 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hz2) (sub_neg.2 hy2)
      (by rw [← D.hr2]; exact p2) (by rw [← D.hr2]; exact p1)) _ _
  have m3 : (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) *
      (if 0 < lin (nt.A t3) z then w t3 * c3 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hy3) (sub_neg.2 hz3)
      (by rw [← D.hr3]; exact p1) (by rw [← D.hr3]; exact p2)) _ _
  have m4 : (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) *
      (if 0 < lin (nt.A t4) z then w t4 * c4 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos hz4 hy4
      (by rw [← D.hr4]; exact p2) (by rw [← D.hr4]; exact p1)) _ _
  generalize (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) = X1 at m1 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) = X2 at m2 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) = X3 at m3 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) = X4 at m4 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t1) z then w t1 * c1 else 0) = Y1 at m1 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t2) z then w t2 * c2 else 0) = Y2 at m2 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t3) z then w t3 * c3 else 0) = Y3 at m3 ha hb hc hd ⊢
  generalize (if 0 < lin (nt.A t4) z then w t4 * c4 else 0) = Y4 at m4 ha hb hc hd ⊢
  simp only [unitVec, if_pos rfl, if_neg hii', if_neg hii'.symm, if_neg hij, if_neg hij.symm,
    if_neg hij', if_neg hij'.symm, if_neg hi'j, if_neg hi'j.symm, if_neg hi'j',
    if_neg hi'j'.symm, if_neg hjj', if_neg hjj'.symm, ite_true] at ha hb hc hd ⊢
  have e := phl2_alg D.hθ m1 m2 m3 m4 (by linear_combination ha) (by linear_combination hb)
    (by linear_combination (-1 : ℝ) * hc) (fun h0 => hd (by linear_combination h0))
  linear_combination e

/-- **Activity on the cells of `Wa` (with `x_i > x_j`) and `Wd`.** -/
lemma phl_ad {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (w : Fin h₁ → ℝ)
    {y z : Point 4}
    (hy1 : y i < y i') (hy3 : y j < y i) (hy4 : y i' + θ * y j - (1 + θ) * y j' < 0)
    (hz1 : z i < z i') (hz3 : z i < z j) (hz4 : 0 < z i' + θ * z j - (1 + θ) * z j')
    (ha : phs nt w y (unitVec i) = 0) (hb : phs nt w y (unitVec i') ≠ 0)
    (hc : phs nt w z (unitVec i) = 0) : phs nt w z (unitVec i') = 0 := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  rw [phs_four2 D] at ha hb hc ⊢
  have e1 : (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) =
      (if 0 < lin (nt.A t1) z then w t1 * c1 else 0) := by
    have hiff : 0 < lin (nt.A t1) y ↔ 0 < lin (nt.A t1) z := by
      rw [D.hr1, D.hr1]
      exact same_act (sub_neg.2 hy1) (sub_neg.2 hz1)
    by_cases hz : 0 < lin (nt.A t1) z
    · rw [if_pos (hiff.2 hz), if_pos hz]
    · rw [if_neg (fun hy => hz (hiff.1 hy)), if_neg hz]
  have m3 : (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) *
      (if 0 < lin (nt.A t3) z then w t3 * c3 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hy3) (sub_neg.2 hz3)
      (by rw [← D.hr3]; exact p1) (by rw [← D.hr3]; exact p2)) _ _
  have m4 : (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) *
      (if 0 < lin (nt.A t4) z then w t4 * c4 else 0) = 0 :=
    ite_mul_ite_zero (fun p1 p2 => not_both_pos hz4 hy4
      (by rw [← D.hr4]; exact p2) (by rw [← D.hr4]; exact p1)) _ _
  generalize (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) = X1 at e1 ha hb hc ⊢
  generalize (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) = X2 at ha hb hc ⊢
  generalize (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) = X3 at m3 ha hb hc ⊢
  generalize (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) = X4 at m4 ha hb hc ⊢
  generalize (if 0 < lin (nt.A t1) z then w t1 * c1 else 0) = Y1 at e1 ha hb hc ⊢
  generalize (if 0 < lin (nt.A t2) z then w t2 * c2 else 0) = Y2 at ha hb hc ⊢
  generalize (if 0 < lin (nt.A t3) z then w t3 * c3 else 0) = Y3 at m3 ha hb hc ⊢
  generalize (if 0 < lin (nt.A t4) z then w t4 * c4 else 0) = Y4 at m4 ha hb hc ⊢
  simp only [unitVec, if_pos rfl, if_neg hii', if_neg hii'.symm, if_neg hij, if_neg hij.symm,
    if_neg hij', if_neg hij'.symm, if_neg hi'j, if_neg hi'j.symm, if_neg hi'j',
    if_neg hi'j'.symm, if_neg hjj', if_neg hjj'.symm, ite_true] at ha hb hc ⊢
  have e := phl_ad_alg e1 m3 m4 (by linear_combination ha)
    (fun h0 => hb (by linear_combination h0)) (by linear_combination hc)
  linear_combination e

/-! ## Test points -/

/-- A point of the open wall `Wa`: `x_i' = x_j' = 0`, `x_i = -α`, `x_j = -β`. -/
def waPt (i i' j : Fin 4) (α β : ℝ) : Point 4 := WipZ5.pt i i' j (-α) 0 (-β) 0

section Points

variable {i i' j j' : Fin 4}

lemma wa_i (α β : ℝ) : waPt i i' j α β i = -α := WipZ5.pt_a i i' j _ _ _ _
lemma wa_i' (hii' : i ≠ i') (α β : ℝ) : waPt i i' j α β i' = 0 :=
  WipZ5.pt_b i i' j hii' _ _ _ _
lemma wa_j (hij : i ≠ j) (hi'j : i' ≠ j) (α β : ℝ) : waPt i i' j α β j = -β :=
  WipZ5.pt_c i i' j hij hi'j _ _ _ _
lemma wa_j' (hij' : i ≠ j') (hi'j' : i' ≠ j') (hjj' : j ≠ j') (α β : ℝ) :
    waPt i i' j α β j' = 0 := WipZ5.pt_d i i' j j' hij' hi'j' hjj' _ _ _ _

variable (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j') (hi'j : i' ≠ j) (hi'j' : i' ≠ j')
  (hjj' : j ≠ j')

lemma sd_wd_i {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wd i i' j α β + δ • unitVec i) + Maximum 4 (wd i i' j α β + (-δ) • unitVec i) -
      2 * Maximum 4 (wd i i' j α β) = 0 := by
  have e1 : ∀ t : ℝ, |t| < 1 → Maximum 4 (wd i i' j α β + t • unitVec i) = 0 := by
    intro t ht
    have ht' := abs_lt.1 ht
    unfold wd
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii', uv_b hij, uv_b hij']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e0 : Maximum 4 (wd i i' j α β) = 0 := by
    have := e1 0 (by simp)
    rwa [zero_smul, add_zero] at this
  rw [e1 δ (by rw [abs_of_pos hδ0]; exact hδ1), e1 (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1),
    e0]
  ring

lemma sd_wd_j' {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wd i i' j α β + δ • unitVec j') + Maximum 4 (wd i i' j α β + (-δ) • unitVec j') -
      2 * Maximum 4 (wd i i' j α β) = 0 := by
  have e1 : ∀ t : ℝ, |t| < 1 → Maximum 4 (wd i i' j α β + t • unitVec j') = 0 := by
    intro t ht
    have ht' := abs_lt.1 ht
    unfold wd
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hij'.symm, uv_b hi'j'.symm, uv_b hjj'.symm]
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e0 : Maximum 4 (wd i i' j α β) = 0 := by
    have := e1 0 (by simp)
    rwa [zero_smul, add_zero] at this
  rw [e1 δ (by rw [abs_of_pos hδ0]; exact hδ1), e1 (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1),
    e0]
  ring

lemma sd_wa_i' {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (waPt i i' j α β + δ • unitVec i') +
      Maximum 4 (waPt i i' j α β + (-δ) • unitVec i') - 2 * Maximum 4 (waPt i i' j α β) = δ := by
  have e1 : Maximum 4 (waPt i i' j α β + δ • unitVec i') = δ := by
    unfold waPt
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii'.symm, uv_b hi'j, uv_b hi'j']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e2 : Maximum 4 (waPt i i' j α β + (-δ) • unitVec i') = 0 := by
    unfold waPt
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii'.symm, uv_b hi'j, uv_b hi'j']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inr (Or.inr (by ring))))
  have e3 : Maximum 4 (waPt i i' j α β) = 0 := by
    unfold waPt
    rw [max_pt4 hii' hij hij' hi'j hi'j' hjj']
    exact max4_val (by linarith) le_rfl (by linarith) le_rfl (Or.inr (Or.inl rfl))
  rw [e1, e2, e3]
  ring

lemma sd_wa_i {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (waPt i i' j α β + δ • unitVec i) +
      Maximum 4 (waPt i i' j α β + (-δ) • unitVec i) - 2 * Maximum 4 (waPt i i' j α β) = 0 := by
  have e1 : ∀ t : ℝ, |t| < 1 → Maximum 4 (waPt i i' j α β + t • unitVec i) = 0 := by
    intro t ht
    have ht' := abs_lt.1 ht
    unfold waPt
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii', uv_b hij, uv_b hij']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e0 : Maximum 4 (waPt i i' j α β) = 0 := by
    have := e1 0 (by simp)
    rwa [zero_smul, add_zero] at this
  rw [e1 δ (by rw [abs_of_pos hδ0]; exact hδ1), e1 (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1),
    e0]
  ring

lemma sd_wa_j {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (waPt i i' j α β + δ • unitVec j) +
      Maximum 4 (waPt i i' j α β + (-δ) • unitVec j) - 2 * Maximum 4 (waPt i i' j α β) = 0 := by
  have e1 : ∀ t : ℝ, |t| < 1 → Maximum 4 (waPt i i' j α β + t • unitVec j) = 0 := by
    intro t ht
    have ht' := abs_lt.1 ht
    unfold waPt
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hij.symm, uv_b hi'j.symm, uv_b hjj']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e0 : Maximum 4 (waPt i i' j α β) = 0 := by
    have := e1 0 (by simp)
    rwa [zero_smul, add_zero] at this
  rw [e1 δ (by rw [abs_of_pos hδ0]; exact hδ1), e1 (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1),
    e0]
  ring

end Points

/-! ## Smallness of the test steps -/

lemma small_row' {c g δ e B : ℝ} (hc : c ≠ 0) (hB : 0 < B) (hg : B ≤ |g|) (hδ : |δ| < 1)
    (he : |e| ≤ B) : |δ * (c * e)| < |c * g| := by
  rw [abs_mul, abs_mul, abs_mul]
  have hc' : 0 < |c| := abs_pos.2 hc
  have h1 : |c| * |e| ≤ |c| * B := mul_le_mul_of_nonneg_left he hc'.le
  have h2 : |δ| * (|c| * |e|) ≤ |δ| * (|c| * B) := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
  have h3 : |δ| * (|c| * B) < 1 * (|c| * B) := mul_lt_mul_of_pos_right hδ (mul_pos hc' hB)
  have h4 : |c| * B ≤ |c| * |g| := mul_le_mul_of_nonneg_left hg hc'.le
  linarith

lemma row4_unit_le {i' j j' : Fin 4} (h1 : i' ≠ j) (h2 : i' ≠ j') (h3 : j ≠ j') {θ : ℝ}
    (hθ : 0 < θ) (u : Fin 4) :
    |(unitVec u : Point 4) i' + θ * (unitVec u : Point 4) j - (1 + θ) * (unitVec u : Point 4) j'|
      ≤ 1 + θ := by
  unfold unitVec
  by_cases a : i' = u
  · have hb : j ≠ u := fun e => h1 (a.trans e.symm)
    have hc : j' ≠ u := fun e => h2 (a.trans e.symm)
    rw [if_pos a, if_neg hb, if_neg hc, abs_le]
    constructor <;> linarith
  · by_cases b : j = u
    · have hc : j' ≠ u := fun e => h3 (b.trans e.symm)
      rw [if_neg a, if_pos b, if_neg hc, abs_le]
      constructor <;> linarith
    · by_cases c : j' = u
      · rw [if_neg a, if_neg b, if_pos c, abs_le]
        constructor <;> linarith
      · rw [if_neg a, if_neg b, if_neg c, abs_le]
        constructor <;> linarith

lemma small_rows2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) (y : Point 4)
    (hy1 : 1 ≤ |y i - y i'|) (hy2 : 1 ≤ |y j - y j'|) (hy3 : 1 ≤ |y i - y j|)
    (hy4 : 1 + θ ≤ |y i' + θ * y j - (1 + θ) * y j'|) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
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
    exact small_row' D.hc4 (by linarith [D.hθ]) hy4 hδ (row4_unit_le D.hi'j D.hi'j' D.hjj' D.hθ u)

lemma small_wc2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wc i i' j α β)| := by
  have hθ := D.hθ
  have hθβ : θ * 1 ≤ θ * β := mul_le_mul_of_nonneg_left hβ D.hθ.le
  refine small_rows2 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wc_i, wc_i' D.hii', show (0 : ℝ) - -α = α by ring, abs_of_pos (by linarith)]
    exact hα
  · rw [wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj', show -β - (0 : ℝ) = -β by ring, abs_neg,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i, wc_j D.hij D.hi'j, show (0 : ℝ) - -β = β by ring, abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i' D.hii', wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj',
      show -α + θ * -β - (1 + θ) * (0 : ℝ) = -(α + θ * β) by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith

lemma small_wd2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wd i i' j α β)| := by
  have hθ := D.hθ
  have hθβ : (1 + θ) * 1 ≤ (1 + θ) * β := mul_le_mul_of_nonneg_left hβ (by linarith [D.hθ])
  refine small_rows2 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wd_i, wd_i' D.hii', show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj', show (0 : ℝ) - -β = β by ring,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wd_i, wd_j D.hij D.hi'j, show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_i' D.hii', wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj',
      show (0 : ℝ) + θ * 0 - (1 + θ) * -β = (1 + θ) * β by ring,
      abs_of_pos (by linarith)]
    linarith

lemma small_wa2 {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 1 ≤ α) (hαβ : α + 1 ≤ β) (hθβ : 1 + θ ≤ θ * β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (waPt i i' j α β)| := by
  have hθ := D.hθ
  refine small_rows2 D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wa_i, wa_i' D.hii', show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wa_j D.hij D.hi'j, wa_j' D.hij' D.hi'j' D.hjj', show -β - (0 : ℝ) = -β by ring, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  · rw [wa_i, wa_j D.hij D.hi'j, show -α - -β = β - α by ring, abs_of_pos (by linarith)]
    linarith
  · rw [wa_i' D.hii', wa_j D.hij D.hi'j, wa_j' D.hij' D.hi'j' D.hjj',
      show (0 : ℝ) + θ * -β - (1 + θ) * 0 = -(θ * β) by ring, abs_neg,
      abs_of_pos (by linarith)]
    exact hθβ

/-! ## Signs of the rows at the test points -/

lemma wc_sg {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wc i i' j α β i' < wc i i' j α β i ∧ wc i i' j α β j < wc i i' j α β j' ∧
      wc i i' j α β j < wc i i' j α β i ∧
      wc i i' j α β i' + θ * wc i i' j α β j - (1 + θ) * wc i i' j α β j' < 0 := by
  rw [wc_i, wc_i' D.hii', wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj']
  have := mul_pos D.hθ hβ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma wd_sg {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wd i i' j α β i < wd i i' j α β i' ∧ wd i i' j α β j' < wd i i' j α β j ∧
      wd i i' j α β i < wd i i' j α β j ∧
      0 < wd i i' j α β i' + θ * wd i i' j α β j - (1 + θ) * wd i i' j α β j' := by
  rw [wd_i, wd_i' D.hii', wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj']
  have := mul_pos (by linarith [D.hθ] : (0 : ℝ) < 1 + θ) hβ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma wa_sg {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) :
    waPt i i' j α β i < waPt i i' j α β i' ∧ waPt i i' j α β j < waPt i i' j α β i ∧
      waPt i i' j α β i' + θ * waPt i i' j α β j - (1 + θ) * waPt i i' j α β j' < 0 := by
  rw [wa_i, wa_i' D.hii', wa_j D.hij D.hi'j, wa_j' D.hij' D.hi'j' D.hjj']
  have := mul_pos D.hθ (by linarith : (0 : ℝ) < β)
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## The E2a formula near the three free walls -/

lemma form_wc {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω θ : ℝ)
    (x : Point 4) (h1 : x i' < x i) (h2 : x j < x j')
    (h4 : x i' + θ * x j - (1 + θ) * x j' ≤ 0) :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiA i' j j' θ x = κ * (x i - x j') := by
  have hA : max (x p) (x q) = x i := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h1.le
    · exact max_eq_right h1.le
  have hB : max (x r) (x s) = x j' := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h2.le
    · exact max_eq_left h2.le
  unfold psiA
  rw [hA, hB, relu_of_nonpos h4, relu_of_nonpos (by linarith : x j - x j' ≤ 0)]
  ring

lemma form_wd {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω θ : ℝ)
    (x : Point 4) (h1 : x i < x i') (h2 : x j' < x j)
    (h4 : 0 ≤ x i' + θ * x j - (1 + θ) * x j') :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiA i' j j' θ x =
      (κ + ω) * (x i' - x j) := by
  have hA : max (x p) (x q) = x i' := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h1.le
    · exact max_eq_left h1.le
  have hB : max (x r) (x s) = x j := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h2.le
    · exact max_eq_right h2.le
  unfold psiA
  rw [hA, hB, relu_of_nonneg h4, relu_of_nonneg (by linarith : (0 : ℝ) ≤ x j - x j')]
  ring

lemma form_wa {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω θ : ℝ)
    (x : Point 4) (h1 : x i < x i') (h2 : x j < x j')
    (h4 : x i' + θ * x j - (1 + θ) * x j' ≤ 0) :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω * psiA i' j j' θ x = κ * (x i' - x j') := by
  have hA : max (x p) (x q) = x i' := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h1.le
    · exact max_eq_left h1.le
  have hB : max (x r) (x s) = x j' := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h2.le
    · exact max_eq_left h2.le
  unfold psiA
  rw [hA, hB, relu_of_nonpos h4, relu_of_nonpos (by linarith : x j - x j' ≤ 0)]
  ring

section Forms

variable {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
  (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
  (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω θ : ℝ} (hθ : 0 < θ)
  (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
    ω * psiA i' j j' θ x)

lemma hf_wc2 {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wc i i' j α β + t • unitVec u) =
      κ * ((wc i i' j α β + t • unitVec u) i - (wc i i' j α β + t • unitVec u) j') := by
  have co : ∀ k, (wc i i' j α β + t • unitVec u) k =
      wc i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  have q1 : θ * (t * (unitVec u : Point 4) j) < θ * (1 / 2) := mul_lt_mul_of_pos_left b3.2 hθ
  have q2 : (1 + θ) * (-(1 / 2)) < (1 + θ) * (t * (unitVec u : Point 4) j') :=
    mul_lt_mul_of_pos_left b4.1 (by linarith)
  have q3 : θ * 1 ≤ θ * β := mul_le_mul_of_nonneg_left hβ hθ.le
  rw [hform]
  apply form_wc hct <;>
    simp only [co, wc_i, wc_i' hii', wc_j hij hi'j, wc_j' hij' hi'j' hjj'] <;> linarith

lemma hf_wd2 {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wd i i' j α β + t • unitVec u) =
      (κ + ω) * ((wd i i' j α β + t • unitVec u) i' - (wd i i' j α β + t • unitVec u) j) := by
  have co : ∀ k, (wd i i' j α β + t • unitVec u) k =
      wd i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  have q1 : θ * (-(1 / 2)) < θ * (t * (unitVec u : Point 4) j) := mul_lt_mul_of_pos_left b3.1 hθ
  have q2 : (1 + θ) * (t * (unitVec u : Point 4) j') < (1 + θ) * (1 / 2) :=
    mul_lt_mul_of_pos_left b4.2 (by linarith)
  have q3 : (1 + θ) * 1 ≤ (1 + θ) * β := mul_le_mul_of_nonneg_left hβ (by linarith)
  rw [hform]
  apply form_wd hct <;>
    simp only [co, wd_i, wd_i' hii', wd_j hij hi'j, wd_j' hij' hi'j' hjj'] <;> linarith

lemma hf_wa2 {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hθβ : 1 + θ ≤ θ * β) (u : Fin 4) (t : ℝ)
    (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (waPt i i' j α β + t • unitVec u) =
      κ * ((waPt i i' j α β + t • unitVec u) i' - (waPt i i' j α β + t • unitVec u) j') := by
  have co : ∀ k, (waPt i i' j α β + t • unitVec u) k =
      waPt i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  have q1 : θ * (t * (unitVec u : Point 4) j) < θ * (1 / 2) := mul_lt_mul_of_pos_left b3.2 hθ
  have q2 : (1 + θ) * (-(1 / 2)) < (1 + θ) * (t * (unitVec u : Point 4) j') :=
    mul_lt_mul_of_pos_left b4.1 (by linarith)
  rw [hform]
  apply form_wa hct <;>
    simp only [co, wa_i, wa_i' hii', wa_j hij hi'j, wa_j' hij' hi'j' hjj'] <;> linarith

end Forms

/-! ## Gates at `-∞`: locking and flatness at a wall point -/

/-- If the gate `o` contributes nothing along the kink direction `u`, the gate `g` takes the
whole kink: it is critical, has nonzero slope along `u` and zero slope along `v1`, `v2`. -/
lemma lock_gen (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) (y : Point 4) (u v1 v2 : Fin 4)
    (hsm : ∀ δ : ℝ, |δ| < 1 → ∀ w : Fin 4, ∀ k, nt.s k = 0 →
      |lin (nt.A k) (δ • unitVec w)| < |lin (nt.A k) y|)
    (hu : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec u) +
      Maximum 4 (y + (-δ) • unitVec u) - 2 * Maximum 4 y = δ)
    (hv1 : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec v1) +
      Maximum 4 (y + (-δ) • unitVec v1) - 2 * Maximum 4 y = 0)
    (hv2 : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec v2) +
      Maximum 4 (y + (-δ) • unitVec v2) - 2 * Maximum 4 y = 0)
    (hnc : nt.negIn.Tp o ≠ 0 ∨ Gm nt o y ≠ 0 ∨ slopeM nt o y (unitVec u) = 0) :
    nt.negIn.Tp g = 0 ∧ Gm nt g y = 0 ∧ slopeM nt g y (unitVec u) ≠ 0 ∧
      slopeM nt g y (unitVec v1) = 0 ∧ slopeM nt g y (unitVec v2) = 0 := by
  have ev := ((((((ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g y)
        (nt.d g * slopeM nt g y (unitVec u))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o y) (nt.d o * slopeM nt o y (unitVec u)))).and
      (ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g y) (nt.d g * slopeM nt g y (unitVec v1)))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o y) (nt.d o * slopeM nt o y (unitVec v1)))).and
      (ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g y) (nt.d g * slopeM nt g y (unitVec v2)))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o y) (nt.d o * slopeM nt o y (unitVec v2)))).and
      (ev_lt (1 / 2) (by norm_num))
  obtain ⟨δ, ⟨⟨⟨⟨⟨Hgu, Hou⟩, Hg1⟩, Ho1⟩, Hg2⟩, Ho2⟩, hδ0, hδ1⟩ := ev.exists
  have hδa : |δ| < 1 := by
    rw [abs_of_pos hδ0]
    linarith
  have Eu := minus_sd nt h hgm hgo hmo hβm hdg hdo y (unitVec u) δ (hsm δ hδa u)
  have E1 := minus_sd nt h hgm hgo hmo hβm hdg hdo y (unitVec v1) δ (hsm δ hδa v1)
  have E2 := minus_sd nt h hgm hgo hmo hβm hdg hdo y (unitVec v2) δ (hsm δ hδa v2)
  rw [hu δ hδ0 hδ1] at Eu
  rw [hv1 δ hδ0 hδ1] at E1
  rw [hv2 δ hδ0 hδ1] at E2
  obtain ⟨hs, hv, ha⟩ := lock_one Hgu Hou hδ0 Eu (nc_of hdo hnc)
  refine ⟨hs, (mul_eq_zero.1 hv).resolve_left hdg.ne', fun h0 => ?_, ?_, ?_⟩
  · rw [h0, mul_zero, abs_zero] at ha
    norm_num at ha
  · exact (mul_eq_zero.1 (lock_zero Hg1 Ho1 hδ0 E1 hs hv)).resolve_left hdg.ne'
  · exact (mul_eq_zero.1 (lock_zero Hg2 Ho2 hδ0 E2 hs hv)).resolve_left hdg.ne'

/-- A critical gate has zero slope along a direction in which `max` has no kink. -/
lemma crit_flat (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) (y : Point 4) (v : Fin 4)
    (hsm : ∀ δ : ℝ, |δ| < 1 → ∀ w : Fin 4, ∀ k, nt.s k = 0 →
      |lin (nt.A k) (δ • unitVec w)| < |lin (nt.A k) y|)
    (hv : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → Maximum 4 (y + δ • unitVec v) +
      Maximum 4 (y + (-δ) • unitVec v) - 2 * Maximum 4 y = 0)
    (hs : nt.negIn.Tp g = 0) (hG : Gm nt g y = 0) : slopeM nt g y (unitVec v) = 0 := by
  have ev := ((ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g y)
        (nt.d g * slopeM nt g y (unitVec v))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o y) (nt.d o * slopeM nt o y (unitVec v)))).and
      (ev_lt (1 / 2) (by norm_num))
  obtain ⟨δ, ⟨Hg, Ho⟩, hδ0, hδ1⟩ := ev.exists
  have hδa : |δ| < 1 := by
    rw [abs_of_pos hδ0]
    linarith
  have E := minus_sd nt h hgm hgo hmo hβm hdg hdo y (unitVec v) δ (hsm δ hδa v)
  rw [hv δ hδ0 hδ1] at E
  exact (mul_eq_zero.1 (lock_zero Hg Ho hδ0 E hs (by rw [hG, mul_zero]))).resolve_left hdg.ne'

/-! ## Both `n` and `c` gated at `-∞`: the logical core -/

lemma zom {d x : ℝ} (hd : d ≠ 0) (h : d * x = 0) : x = 0 := (mul_eq_zero.1 h).resolve_left hd

/-- Abstract form of the case in which both `n` and `c` are gated at `-∞`. The variables are the
values of `Gm_c` (`G`), the slopes of `Gm_c` (`c..`) and `Gm_n` (`n..`) at the test points
`y ∈ Wc`, `z ∈ Wd`, `w ∈ Wa`, and the coordinates `L` of `ellD c`. -/
lemma both_core (d κ ω Li Li' Lj Lj' : ℝ) (hd : d ≠ 0) (hκ : κ ≠ 0) (hκω : κ + ω ≠ 0)
    {Gy Gz Gw cyi cyi' cyj cyj' czi czi' czj czj' cwi cwi' cwj nyi nyi' nyj nzi nzi' nzj' nwi
      nwi' : ℝ}
    (Lny : (Gy ≠ 0 ∨ cyi = 0) → nyi ≠ 0 ∧ nyi' = 0 ∧ nyj = 0)
    (Lnz : (Gz ≠ 0 ∨ czi' = 0) → nzi' ≠ 0 ∧ nzi = 0 ∧ nzj' = 0)
    (Lnw : (Gw ≠ 0 ∨ cwi' = 0) → nwi' ≠ 0 ∧ nwi = 0)
    (Fy : Gy = 0 → cyi' = 0 ∧ cyj = 0)
    (Fz : Gz = 0 → czi = 0 ∧ czj' = 0)
    (Fw : Gw = 0 → cwi = 0 ∧ cwj = 0)
    (my_i : d * cyi = κ - d * Li) (my_i' : d * cyi' = -(d * Li')) (my_j : d * cyj = -(d * Lj))
    (my_j' : d * cyj' = -κ - d * Lj')
    (mz_i : d * czi = -(d * Li)) (mz_i' : d * czi' = κ + ω - d * Li')
    (mz_j : d * czj = -(κ + ω) - d * Lj) (mz_j' : d * czj' = -(d * Lj'))
    (mw_i : d * cwi = -(d * Li))
    (sum_y : cyi + cyi' + cyj + cyj' = 0) (sum_z : czi + czi' + czj + czj' = 0)
    (P2c : cyi' + cyj = 0 → czi = 0 → czj' = 0 → czi' ≠ 0 → cyi = 0)
    (P2n : nyi' + nyj = 0 → nzi = 0 → nzj' = 0 → nzi' ≠ 0 → nyi = 0)
    (PADn : nwi = 0 → nwi' ≠ 0 → nzi = 0 → nzi' = 0) : False := by
  by_cases hA : Gz = 0 ∧ czi' ≠ 0
  · -- `c` takes a kink at the `Wd` point
    obtain ⟨hzi, hzj'⟩ := Fz hA.1
    have hyy : cyi' + cyj = 0 := zom hd (by
      linear_combination d * sum_y - my_i - my_j' + mz_i + mz_j' - d * hzi - d * hzj')
    have hy0 := P2c hyy hzi hzj' hA.2
    exact hκ (by linear_combination -my_i + mz_i + d * hy0 - d * hzi)
  · -- `n` takes the whole kink at the `Wd` point
    have hnz := Lnz (by
      by_cases hg : Gz = 0
      · exact Or.inr (by by_contra hc; exact hA ⟨hg, hc⟩)
      · exact Or.inl hg)
    by_cases hB : Gy = 0 ∧ cyi ≠ 0
    · obtain ⟨hyi', hyj⟩ := Fy hB.1
      by_cases hC : Gw = 0 ∧ cwi' ≠ 0
      · obtain ⟨hwi, -⟩ := Fw hC.1
        have hzi : czi = 0 := zom hd (by linear_combination mz_i - mw_i + d * hwi)
        have hzi' : czi' ≠ 0 := fun h0 => hκω (by
          linear_combination d * h0 - mz_i' + my_i' - d * hyi')
        have hzj' : czj' = 0 := zom hd (by
          linear_combination d * sum_z - d * hzi - mz_i' - mz_j + my_i' + my_j - d * hyi' -
            d * hyj)
        exact hB.2 (P2c (by rw [hyi', hyj]; ring) hzi hzj' hzi')
      · have hnw := Lnw (by
          by_cases hg : Gw = 0
          · exact Or.inr (by by_contra hc; exact hC ⟨hg, hc⟩)
          · exact Or.inl hg)
        exact hnz.1 (PADn hnw.2 hnw.1 hnz.2.1)
    · have hny := Lny (by
        by_cases hg : Gy = 0
        · exact Or.inr (by by_contra hc; exact hB ⟨hg, hc⟩)
        · exact Or.inl hg)
      exact hny.1 (P2n (by rw [hny.2.1, hny.2.2]; ring) hnz.2.1 hnz.2.2 hnz.1)

/-! ## The three branches -/

/-- **A single gate cannot take the whole kink at both `Wc` and `Wd`** (`phl2`). -/
lemma gate_false2 (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 θ : ℝ} (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {Q : Fin h₁}
    (hQ : ∀ jj, nt.s jj < 0 → jj = Q) (hWg : nt.W g Q = 0)
    (hy : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wc i i' j 1 1) ≠ 0 ∨
      slopeM nt o (wc i i' j 1 1) (unitVec i) = 0)
    (hz : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wd i i' j 1 1) ≠ 0 ∨
      slopeM nt o (wd i i' j 1 1) (unitVec i') = 0) : False := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  obtain ⟨-, -, a1, a2, a3⟩ := lock_gen nt h hgm hgo hmo hβm hdg hdo (wc i i' j 1 1) i i' j
    (fun δ hδ u => small_wc2 D le_rfl le_rfl hδ u)
    (fun δ h0 h1 => sd_wc_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
    (fun δ h0 h1 => sd_wc_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
    (fun δ h0 h1 => sd_wc_j hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith)) hy
  obtain ⟨-, -, b1, b2, b3⟩ := lock_gen nt h hgm hgo hmo hβm hdg hdo (wd i i' j 1 1) i' i j'
    (fun δ hδ u => small_wd2 D le_rfl le_rfl hδ u)
    (fun δ h0 h1 => sd_wd_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
    (fun δ h0 h1 => sd_wd_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
    (fun δ h0 h1 => sd_wd_j' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith)) hz
  simp only [slopeM_eq_phs nt hQ hWg] at a1 a2 a3 b1 b2 b3
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg D (α := 1) (β := 1) one_pos one_pos
  exact a1 (phl2 D (nt.W g) y1 y2 y3 y4 z1 z2 z3 z4 (by rw [a2, a3]; ring) b2 b3 b1)

/-- **One positive-sum row**: `Gp_c` is a pure hinge sum, contradicting `phl2`. -/
lemma plus_false (nt : ZNet 4 h₁ 3) {c : Fin 3} (hdc : 0 < nt.d c) {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') {t1 t2 t3 t4 : Fin h₁} {c1 c2 c3 c4 θ : ℝ}
    (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {κ ω : ℝ} (hκ : κ ≠ 0)
    (hκω : κ + ω ≠ 0)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiA i' j j' θ x)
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
      (small_wc2 D le_rfl le_rfl h14 u)
      (hf_wc2 hct hii' hij hij' hi'j hi'j' hjj' D.hθ hform le_rfl le_rfl u)
  have sz : ∀ u, nt.d c * phs nt (nt.W c) (wd i i' j 1 1) (unitVec u) =
      (κ + ω) * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j) := fun u => by
    rw [← gpSlope_eq_phs nt hP hWc]
    exact plus_slope_gen nt c _ u _ (by rw [wd_i' hii', wd_j hij hi'j])
      (small_wd2 D le_rfl le_rfl h14 u)
      (hf_wd2 hct hii' hij hij' hi'j hi'j' hjj' D.hθ hform le_rfl le_rfl u)
  have yi := sy i
  have yi' := sy i'
  have yj := sy j
  have zi := sz i
  have zi' := sz i'
  have zj' := sz j'
  simp only [uv_a, uv_b hii', uv_b hii'.symm, uv_b hij, uv_b hij.symm, uv_b hij', uv_b hij'.symm,
    uv_b hi'j, uv_b hi'j.symm, uv_b hi'j', uv_b hi'j'.symm, uv_b hjj', uv_b hjj'.symm]
    at yi yi' yj zi zi' zj'
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg D (α := 1) (β := 1) one_pos one_pos
  have e := phl2 D (nt.W c) y1 y2 y3 y4 z1 z2 z3 z4
    (zom hdc' (by linear_combination yi' + yj)) (zom hdc' (by linear_combination zi))
    (zom hdc' (by linear_combination zj'))
    (fun h0 => hκω (by linear_combination nt.d c * h0 - zi'))
  exact hκ (by linear_combination nt.d c * e - yi)

/-- **One negative-sum row, both `n` and `c` gated at `-∞`** (`both_core`). -/
lemma both_false (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hβm : 0 < nt.negIn.Tp m)
    (hdn : 0 < nt.d n) (hdc : 0 < nt.d c) {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') {t1 t2 t3 t4 : Fin h₁} {c1 c2 c3 c4 θ : ℝ}
    (D : RowData2 nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4 θ) {κ ω : ℝ} (hκ : κ ≠ 0)
    (hκω : κ + ω ≠ 0)
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω * psiA i' j j' θ x)
    {Q : Fin h₁} (hQ : ∀ jj, nt.s jj < 0 → jj = Q) (hbc : nt.negIn.Tp c = 0)
    (hWn : nt.W n Q = 0) (hWc : nt.W c Q = 0) : False := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  have hθ := D.hθ
  have hdc' : nt.d c ≠ 0 := hdc.ne'
  have h14 : |(1 / 4 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have hb0 : θ * (2 + θ⁻¹) = 2 * θ + 1 := by
    rw [mul_add, mul_inv_cancel hθ.ne']
    ring
  have hb1 : (1 : ℝ) + 1 ≤ 2 + θ⁻¹ := by
    have := inv_pos.2 hθ
    linarith
  have hb2 : 1 + θ ≤ θ * (2 + θ⁻¹) := by
    rw [hb0]
    linarith
  have hb3 : (1 : ℝ) ≤ 2 + θ⁻¹ := by linarith
  have hb4 : (1 : ℝ) < 2 + θ⁻¹ := by linarith
  -- `n` takes the whole kink where `c` contributes nothing
  have Lny : (Gm nt c (wc i i' j 1 1) ≠ 0 ∨ slopeM nt c (wc i i' j 1 1) (unitVec i) = 0) →
      slopeM nt n (wc i i' j 1 1) (unitVec i) ≠ 0 ∧
        slopeM nt n (wc i i' j 1 1) (unitVec i') = 0 ∧
        slopeM nt n (wc i i' j 1 1) (unitVec j) = 0 := fun hc0 => by
    obtain ⟨-, -, a1, a2, a3⟩ := lock_gen nt h hnm hnc hmc hβm hdn hdc (wc i i' j 1 1) i i' j
      (fun δ hδ u => small_wc2 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wc_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wc_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wc_j hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (Or.inr hc0)
    exact ⟨a1, a2, a3⟩
  have Lnz : (Gm nt c (wd i i' j 1 1) ≠ 0 ∨ slopeM nt c (wd i i' j 1 1) (unitVec i') = 0) →
      slopeM nt n (wd i i' j 1 1) (unitVec i') ≠ 0 ∧
        slopeM nt n (wd i i' j 1 1) (unitVec i) = 0 ∧
        slopeM nt n (wd i i' j 1 1) (unitVec j') = 0 := fun hc0 => by
    obtain ⟨-, -, a1, a2, a3⟩ := lock_gen nt h hnm hnc hmc hβm hdn hdc (wd i i' j 1 1) i' i j'
      (fun δ hδ u => small_wd2 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wd_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wd_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (fun δ h0 h1 => sd_wd_j' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      (Or.inr hc0)
    exact ⟨a1, a2, a3⟩
  have Lnw : (Gm nt c (waPt i i' j 1 (2 + θ⁻¹)) ≠ 0 ∨
      slopeM nt c (waPt i i' j 1 (2 + θ⁻¹)) (unitVec i') = 0) →
      slopeM nt n (waPt i i' j 1 (2 + θ⁻¹)) (unitVec i') ≠ 0 ∧
        slopeM nt n (waPt i i' j 1 (2 + θ⁻¹)) (unitVec i) = 0 := fun hc0 => by
    obtain ⟨-, -, a1, a2, -⟩ := lock_gen nt h hnm hnc hmc hβm hdn hdc
      (waPt i i' j 1 (2 + θ⁻¹)) i' i j
      (fun δ hδ u => small_wa2 D le_rfl hb1 hb2 hδ u)
      (fun δ h0 h1 => sd_wa_i' hii' hij hij' hi'j hi'j' hjj' le_rfl hb3 h0 (by linarith))
      (fun δ h0 h1 => sd_wa_i hii' hij hij' hi'j hi'j' hjj' le_rfl hb3 h0 (by linarith))
      (fun δ h0 h1 => sd_wa_j hii' hij hij' hi'j hi'j' hjj' le_rfl hb3 h0 (by linarith))
      (Or.inr hc0)
    exact ⟨a1, a2⟩
  -- a critical `c` is flat along the directions without kink
  have Fy : Gm nt c (wc i i' j 1 1) = 0 → slopeM nt c (wc i i' j 1 1) (unitVec i') = 0 ∧
      slopeM nt c (wc i i' j 1 1) (unitVec j) = 0 := fun hG =>
    ⟨crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn (wc i i' j 1 1) i'
      (fun δ hδ u => small_wc2 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wc_i' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      hbc hG,
     crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn (wc i i' j 1 1) j
      (fun δ hδ u => small_wc2 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wc_j hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      hbc hG⟩
  have Fz : Gm nt c (wd i i' j 1 1) = 0 → slopeM nt c (wd i i' j 1 1) (unitVec i) = 0 ∧
      slopeM nt c (wd i i' j 1 1) (unitVec j') = 0 := fun hG =>
    ⟨crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn (wd i i' j 1 1) i
      (fun δ hδ u => small_wd2 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wd_i hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      hbc hG,
     crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn (wd i i' j 1 1) j'
      (fun δ hδ u => small_wd2 D le_rfl le_rfl hδ u)
      (fun δ h0 h1 => sd_wd_j' hii' hij hij' hi'j hi'j' hjj' le_rfl le_rfl h0 (by linarith))
      hbc hG⟩
  have Fw : Gm nt c (waPt i i' j 1 (2 + θ⁻¹)) = 0 →
      slopeM nt c (waPt i i' j 1 (2 + θ⁻¹)) (unitVec i) = 0 ∧
      slopeM nt c (waPt i i' j 1 (2 + θ⁻¹)) (unitVec j) = 0 := fun hG =>
    ⟨crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn (waPt i i' j 1 (2 + θ⁻¹)) i
      (fun δ hδ u => small_wa2 D le_rfl hb1 hb2 hδ u)
      (fun δ h0 h1 => sd_wa_i hii' hij hij' hi'j hi'j' hjj' le_rfl hb3 h0 (by linarith))
      hbc hG,
     crit_flat nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn (waPt i i' j 1 (2 + θ⁻¹)) j
      (fun δ hδ u => small_wa2 D le_rfl hb1 hb2 hδ u)
      (fun δ h0 h1 => sd_wa_j hii' hij hij' hi'j hi'j' hjj' le_rfl hb3 h0 (by linarith))
      hbc hG⟩
  -- slopes of `Gm_c = Gp_c - ellD c` at the three test points
  have my := fun u => (minus_slope_gen nt c (wc i i' j 1 1) u κ
    (by rw [wc_i, wc_j' hij' hi'j' hjj']) (small_wc2 D le_rfl le_rfl h14 u)
    (hf_wc2 hct hii' hij hij' hi'j hi'j' hjj' hθ hform le_rfl le_rfl u)).1
  have mz := fun u => (minus_slope_gen nt c (wd i i' j 1 1) u (κ + ω)
    (by rw [wd_i' hii', wd_j hij hi'j]) (small_wd2 D le_rfl le_rfl h14 u)
    (hf_wd2 hct hii' hij hij' hi'j hi'j' hjj' hθ hform le_rfl le_rfl u)).1
  have mw := fun u => (minus_slope_gen nt c (waPt i i' j 1 (2 + θ⁻¹)) u κ
    (by rw [wa_i' hii', wa_j' hij' hi'j' hjj']) (small_wa2 D le_rfl hb1 hb2 h14 u)
    (hf_wa2 hct hii' hij hij' hi'j hi'j' hjj' hθ hform le_rfl hb3 hb2 u)).1
  have my_i := my i
  have my_i' := my i'
  have my_j := my j
  have my_j' := my j'
  have mz_i := mz i
  have mz_i' := mz i'
  have mz_j := mz j
  have mz_j' := mz j'
  have mw_i := mw i
  simp only [uv_a, uv_b hii', uv_b hii'.symm, uv_b hij, uv_b hij.symm, uv_b hij', uv_b hij'.symm,
    uv_b hi'j, uv_b hi'j.symm, uv_b hi'j', uv_b hi'j'.symm, uv_b hjj', uv_b hjj'.symm]
    at my_i my_i' my_j my_j' mz_i mz_i' mz_j mz_j' mw_i
  -- pure hinge sums at `-∞`
  have sum_y : slopeM nt c (wc i i' j 1 1) (unitVec i) + slopeM nt c (wc i i' j 1 1) (unitVec i') +
      slopeM nt c (wc i i' j 1 1) (unitVec j) + slopeM nt c (wc i i' j 1 1) (unitVec j') = 0 := by
    simp only [slopeM_eq_phs nt hQ hWc]
    exact phs_sum2 D (nt.W c) _
  have sum_z : slopeM nt c (wd i i' j 1 1) (unitVec i) + slopeM nt c (wd i i' j 1 1) (unitVec i') +
      slopeM nt c (wd i i' j 1 1) (unitVec j) + slopeM nt c (wd i i' j 1 1) (unitVec j') = 0 := by
    simp only [slopeM_eq_phs nt hQ hWc]
    exact phs_sum2 D (nt.W c) _
  obtain ⟨y1, y2, y3, y4⟩ := wc_sg D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨z1, z2, z3, z4⟩ := wd_sg D (α := 1) (β := 1) one_pos one_pos
  obtain ⟨w1, w3, w4⟩ := wa_sg D (α := 1) (β := 2 + θ⁻¹) one_pos hb4
  have P2c : slopeM nt c (wc i i' j 1 1) (unitVec i') + slopeM nt c (wc i i' j 1 1) (unitVec j) = 0 →
      slopeM nt c (wd i i' j 1 1) (unitVec i) = 0 → slopeM nt c (wd i i' j 1 1) (unitVec j') = 0 →
      slopeM nt c (wd i i' j 1 1) (unitVec i') ≠ 0 →
      slopeM nt c (wc i i' j 1 1) (unitVec i) = 0 := fun a b c' d' => by
    simp only [slopeM_eq_phs nt hQ hWc] at a b c' d' ⊢
    exact phl2 D (nt.W c) y1 y2 y3 y4 z1 z2 z3 z4 a b c' d'
  have P2n : slopeM nt n (wc i i' j 1 1) (unitVec i') + slopeM nt n (wc i i' j 1 1) (unitVec j) = 0 →
      slopeM nt n (wd i i' j 1 1) (unitVec i) = 0 → slopeM nt n (wd i i' j 1 1) (unitVec j') = 0 →
      slopeM nt n (wd i i' j 1 1) (unitVec i') ≠ 0 →
      slopeM nt n (wc i i' j 1 1) (unitVec i) = 0 := fun a b c' d' => by
    simp only [slopeM_eq_phs nt hQ hWn] at a b c' d' ⊢
    exact phl2 D (nt.W n) y1 y2 y3 y4 z1 z2 z3 z4 a b c' d'
  have PADn : slopeM nt n (waPt i i' j 1 (2 + θ⁻¹)) (unitVec i) = 0 →
      slopeM nt n (waPt i i' j 1 (2 + θ⁻¹)) (unitVec i') ≠ 0 →
      slopeM nt n (wd i i' j 1 1) (unitVec i) = 0 →
      slopeM nt n (wd i i' j 1 1) (unitVec i') = 0 := fun a b c' => by
    simp only [slopeM_eq_phs nt hQ hWn] at a b c' ⊢
    exact phl_ad D (nt.W n) w1 w3 w4 z1 z3 z4 a b c'
  exact both_core (nt.d c) κ ω (ellD nt c i) (ellD nt c i') (ellD nt c j) (ellD nt c j') hdc' hκ
    hκω Lny Lnz Lnw Fy Fz Fw (by linear_combination my_i) (by linear_combination my_i')
    (by linear_combination my_j) (by linear_combination my_j') (by linear_combination mz_i)
    (by linear_combination mz_i') (by linear_combination mz_j) (by linear_combination mz_j')
    (by linear_combination mw_i) sum_y sum_z P2c P2n PADn

/-! ## The row data of case E2a -/

lemma rowData_of_E2a {nt : ZNet 4 h₁ 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    {i j i' j' : Fin 4} {ja jb : Fin h₁} {θ : ℝ} (hR : E2aRows nt p q r s i j i' j' ja jb θ)
    (hcard : (Finset.univ.filter fun u => nt.s u = 0).card = 4) :
    ∃ c1 c2 c3 c4 : ℝ, RowData2 nt i i' j j' j0 k0 ja jb c1 c2 c3 c4 θ := by
  obtain ⟨hct, ⟨hab, -, hsa, hsb, hfa, hfb⟩, hθ, ⟨lam, hlam, hla⟩, ⟨mu, hmu, hmb⟩⟩ := hR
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
      hc1 := hc1, hc2 := hc2, hc3 := hlam, hc4 := hmu, hθ := hθ,
      hr1 := hr1, hr2 := hr2, hr3 := hla, hr4 := hmb }⟩
  · have hmem : k ∈ Finset.univ.filter fun u => nt.s u = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0'⟩
    rw [← heq] at hmem
    simpa using hmem
  · rcases hk with e | e | e | e <;> rw [e]
    exacts [hs0, hsk, hsa, hsb]

/-! ## Case E2a is impossible -/

theorem e2a_false (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m)
    (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ}
    (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hE : E2aCase nt m c p q r s) : False := by
  obtain ⟨hnm, hnc, hmc, hTn, -, hTc, -, hdc⟩ := hR
  obtain ⟨i, j, i', j', ja, jb, θ, hrows, hcard, ⟨κ, ω, hform, hK1, hK2, -, -, -⟩, -⟩ := hE
  have hct := hrows.1
  obtain ⟨c1, c2, c3, c4, D⟩ :=
    rowData_of_E2a hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hrows hcard
  have hκ : κ ≠ 0 := fun e => by
    rw [e, abs_zero] at hK1
    linarith
  have hκω : κ + ω ≠ 0 := fun e => by
    rw [e, abs_zero] at hK2
    linarith
  rcases pos_or_neg_unique nt hcard (exists_pos_row nt hTn) (exists_neg_row nt hβm) with
    ⟨P, hPs, hP⟩ | ⟨Q, hQs, hQ⟩
  · -- one positive-sum row
    have hWc : nt.W c P = 0 := by
      have e := Tp_single nt hPs hP c
      rw [hTc] at e
      exact (mul_eq_zero.1 e.symm).resolve_right hPs.ne'
    exact plus_false nt hdc hct D hκ hκω hform hP hWc
  · -- one negative-sum row
    have hW0 : ∀ k, nt.negIn.Tp k = 0 → nt.W k Q = 0 := fun k hk => by
      rw [negTp_single nt hQs hQ k] at hk
      exact (mul_eq_zero.1 hk).resolve_right (neg_ne_zero.2 hQs.ne)
    by_cases hbn : nt.negIn.Tp n = 0
    · by_cases hbc : nt.negIn.Tp c = 0
      · exact both_false nt h hnm hnc hmc hβm hdn hdc hct D hκ hκω hform hQ hbc (hW0 n hbn)
          (hW0 c hbc)
      · exact gate_false2 nt h hnm hnc hmc hβm hdn hdc D hQ (hW0 n hbn) (Or.inl hbc)
          (Or.inl hbc)
    · have hbc : nt.negIn.Tp c = 0 := hβ.resolve_right hbn
      exact gate_false2 nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn D hQ (hW0 c hbc)
        (Or.inl hbn) (Or.inl hbn)

end E2aH

/-- **Step `b2o_E2a`.** Case E2a reduces to the comparator: it is in fact impossible
(`E2aH.e2a_false`), so the conclusion holds vacuously. -/
theorem e2a_comparator (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m) (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) (hnp : WipNormal73z2.NoProp nt) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb) (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) (hid : ∀ x : Point 4, Maximum 4 x = nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x)) (hneg : ∃ x : Point 4, nt.Gp m x < 0) (hpos : ∃ x : Point 4, 0 < nt.Gp m x) (hE : E2aCase nt m c p q r s) : ∃ κ : ℝ, |κ| = 1 ∧ ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) :=
  (E2aH.e2a_false nt h hR hdn hβm hβ hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hE).elim

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.e2a_comparator
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.E2aH.e2a_false
