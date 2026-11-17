import research.sN.wip_counts.twogate73.TRoles
import research.sN.wip_counts.twogate73.SplitMinus
import research.sN.wip_counts.twogate73.C2Main

/-! # twogate73 / E1: case E1 of `twoGate_classify_full` is impossible

Step `b2n_E1` of lane B. In case `E1Case` the zero-sum first rows are exactly the frame rows
`x_i - x_i'`, `x_j - x_j'` and the two cross roots `x_i - x_j`, `x_i' - x_j'` (a four-cycle; labels
`CrossTuple p q r s i j i' j'`), and `d_c Gp_c = κ (A - B) + ω₁ hook i j j' + ω₂ hook i' j' j` with
`|κ + ω₁|, |κ + ω₂| ≥ 1`. The free cross walls are `Wc = {x_i = x_j' ≥ x_i', x_j}` and
`Wd = {x_i' = x_j ≥ x_i, x_j'}`. We show that this configuration is impossible, so the step
theorem `e1_comparator` holds vacuously.

Hand proof.
* A *pure hinge sum* `G = Σ_{s_j = 0} w_j σ(A_j·x)` over the four zero-sum rows is linear near a
  point off the four row hyperplanes, with slope `Σ w_j [A_j·y > 0] A_j` (`phs`). At points of the
  two cells containing `Wc` and `Wd` the activity patterns of the four rows are complementary, and
  a four-term computation (`phl_alg`, `phl`) shows: if the slope of `G` at `y` (cell of `Wc`) has
  zero `x_i'`- and `x_j`-components, and the slope at `z` (cell of `Wd`) has nonzero `x_i'`- and
  `x_j`-components, then the slope at `y` has zero `x_i`-component.
* One positive-sum row `P`: `τ_c = W_cP s_P = 0`, so `Gp_c` is a pure hinge sum, with slopes
  `(κ + ω₁)(e_i - e_j')` on `Wc` and `(κ + ω₂)(e_i' - e_j)` on `Wd` (E1 formula), contradicting `phl`.
* One negative-sum row `Q` (the remaining case, three nonzero-sum rows): `β_k = W_kQ |s_Q|`, so a gate
  at `-∞` (`β_k = 0`) is a pure hinge sum. At a generic point of `Wc` (resp. `Wd`) the `-∞` identity
  (`max_eq_minus`) has second difference `δ` along `e_i` (resp. `e_i'`, `e_j`) and `0` along `e_i'`,
  `e_j` (`minus_sd`, `sd_gate`). If one gate takes the whole kink at both walls (`lock_wc`,
  `lock_wd`), `phl` gives a contradiction. Cases of `hβ`: only `c` gated (`β_n ≠ 0`), only `n` gated,
  or both gated; in the last case the gate `c` does not contribute at a suitable wall point: either
  `Gm_c ≠ 0` there (`Gm_c = Gp_c - ℓ` and `Gp_c = 0` on the walls), or `ℓ` vanishes on the wall
  directions and then `phl` applied to `Gm_c` itself kills its slope.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (Gm Gm_eq ellD Gp_sub_Gm)

namespace E1H

variable {h₁ : ℕ}

/-! ## The four-term algebra -/

lemma phl_alg {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} (h1 : x1 * y1 = 0) (h2 : x2 * y2 = 0)
    (h3 : x3 * y3 = 0) (h4 : x4 * y4 = 0) (hb : x4 = x1) (hc : x2 = x3)
    (hb' : y4 - y1 ≠ 0) (hc' : y2 - y3 ≠ 0) : x1 + x3 = 0 := by
  have ha1 : x1 = 0 := by
    by_contra hx
    have hy1 : y1 = 0 := (mul_eq_zero.1 h1).resolve_left hx
    have hy4 : y4 = 0 := (mul_eq_zero.1 h4).resolve_left (by rw [hb]; exact hx)
    exact hb' (by rw [hy1, hy4]; ring)
  have ha3 : x3 = 0 := by
    by_contra hx
    have hy3 : y3 = 0 := (mul_eq_zero.1 h3).resolve_left hx
    have hy2 : y2 = 0 := (mul_eq_zero.1 h2).resolve_left (by rw [hc]; exact hx)
    exact hc' (by rw [hy2, hy3]; ring)
  rw [ha1, ha3]
  ring

lemma not_both_pos {c g g' : ℝ} (hg : 0 < g) (hg' : g' < 0) (h1 : 0 < c * g)
    (h2 : 0 < c * g') : False := by
  nlinarith [mul_pos h1 (neg_pos.2 hg'), mul_pos h2 hg]

lemma ite_mul_ite_zero {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P → Q → False)
    (a b : ℝ) : (if P then a else 0) * (if Q then b else 0) = 0 := by
  by_cases hp : P
  · by_cases hq : Q
    · exact (hPQ hp hq).elim
    · simp [hq]
  · simp [hp]

/-! ## Row data of case E1 -/

/-- The four zero-sum rows of case E1: `t1 ∝ x_i - x_i'`, `t2 ∝ x_j - x_j'`, `t3 ∝ x_i - x_j`,
`t4 ∝ x_i' - x_j'`, and no other zero-sum row. -/
structure RowData (nt : ZNet 4 h₁ 3) (i i' j j' : Fin 4) (t1 t2 t3 t4 : Fin h₁)
    (c1 c2 c3 c4 : ℝ) : Prop where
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
  hr1 : ∀ x, lin (nt.A t1) x = c1 * (x i - x i')
  hr2 : ∀ x, lin (nt.A t2) x = c2 * (x j - x j')
  hr3 : ∀ x, lin (nt.A t3) x = c3 * (x i - x j)
  hr4 : ∀ x, lin (nt.A t4) x = c4 * (x i' - x j')

/-- Relabelling `(i, i', j, j') ↦ (i', i, j', j)` (exchanges the two free walls). -/
lemma RowData.swap {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) :
    RowData nt i' i j' j t1 t2 t4 t3 (-c1) (-c2) c4 c3 where
  hii' := D.hii'.symm
  hij := D.hi'j'
  hij' := D.hi'j
  hi'j := D.hij'
  hi'j' := D.hij
  hjj' := D.hjj'.symm
  h12 := D.h12
  h13 := D.h14
  h14 := D.h13
  h23 := D.h24
  h24 := D.h23
  h34 := D.h34.symm
  hzs := fun k => by rw [D.hzs k]; tauto
  hc1 := neg_ne_zero.2 D.hc1
  hc2 := neg_ne_zero.2 D.hc2
  hc3 := D.hc4
  hc4 := D.hc3
  hr1 := fun x => by rw [D.hr1 x]; ring
  hr2 := fun x => by rw [D.hr2 x]; ring
  hr3 := D.hr4
  hr4 := D.hr3

/-! ## Pure hinge sums: slopes -/

/-- The slope at `y`, in direction `v`, of the pure hinge sum `Σ_{s_j = 0} w_j σ(A_j·x)`. -/
noncomputable def phs (nt : ZNet 4 h₁ 3) (w : Fin h₁ → ℝ) (y v : Point 4) : ℝ :=
  ∑ j, if nt.s j = 0 then w j * (if 0 < lin (nt.A j) y then lin (nt.A j) v else 0) else 0

lemma phs_four {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) (w : Fin h₁ → ℝ)
    (y v : Point 4) :
    phs nt w y v =
      (if 0 < lin (nt.A t1) y then w t1 * c1 else 0) * (v i - v i') +
      (if 0 < lin (nt.A t2) y then w t2 * c2 else 0) * (v j - v j') +
      (if 0 < lin (nt.A t3) y then w t3 * c3 else 0) * (v i - v j) +
      (if 0 < lin (nt.A t4) y then w t4 * c4 else 0) * (v i' - v j') := by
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

/-- **Complementary activity.** Slope data of a pure hinge sum at a point `y` of the cell of
`Wc` and a point `z` of the cell of `Wd`. -/
lemma phl {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) (w : Fin h₁ → ℝ)
    {y z : Point 4}
    (hy1 : y i' < y i) (hy2 : y j < y j') (hy3 : y j < y i) (hy4 : y i' < y j')
    (hz1 : z i < z i') (hz2 : z j' < z j) (hz3 : z i < z j) (hz4 : z j' < z i')
    (ha : phs nt w y (unitVec i') = 0) (hb : phs nt w y (unitVec j) = 0)
    (hc : phs nt w z (unitVec i') ≠ 0) (hd : phs nt w z (unitVec j) ≠ 0) :
    phs nt w y (unitVec i) = 0 := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  rw [phs_four D] at ha hb hc hd ⊢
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
    ite_mul_ite_zero (fun p1 p2 => not_both_pos (sub_pos.2 hz4) (sub_neg.2 hy4)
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
  have e := phl_alg m1 m2 m3 m4 (by linarith) (by linarith) (fun h0 => hc (by linarith))
    (fun h0 => hd (by linarith))
  linarith

/-! ## Far fields at `-∞`: local slopes -/

/-- The slope of `Gm k` at `y` in direction `v` (valid off the zero-sum hyperplanes). -/
noncomputable def slopeM (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4) : ℝ :=
  ∑ j, nt.W k j * pick (-nt.s j) (lin (nt.A j) v)
    (if 0 < lin (nt.A j) y then lin (nt.A j) v else 0)

lemma pick_smul (s t a b : ℝ) : pick s (t * a) (t * b) = t * pick s a b := by
  unfold pick
  split_ifs <;> ring

lemma slopeM_smul (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4) (t : ℝ) :
    slopeM nt k y (t • v) = t * slopeM nt k y v := by
  unfold slopeM
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_smul_right]
  have e : (if 0 < lin (nt.A j) y then t * lin (nt.A j) v else 0) =
      t * (if 0 < lin (nt.A j) y then lin (nt.A j) v else 0) := by
    split_ifs <;> ring
  rw [e, pick_smul]
  ring

lemma Gm_near (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4)
    (hv : ∀ j, nt.s j = 0 → |lin (nt.A j) v| < |lin (nt.A j) y|) :
    Gm nt k (y + v) = Gm nt k y + slopeM nt k y v := by
  rw [Gm_eq, Gm_eq]
  unfold slopeM
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · have h' : 0 < -nt.s j := neg_pos.2 hs
    simp only [WipNormal73z2.R1S73.pick_pos h']
    ring
  · have h' : -nt.s j = 0 := by rw [hs, neg_zero]
    simp only [WipNormal73z2.R1S73.pick_zero h']
    have h1 := hv j hs
    have hy0 : lin (nt.A j) y ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h1
      exact absurd h1 (not_lt.2 (abs_nonneg _))
    by_cases hp : 0 < lin (nt.A j) y
    · rw [if_pos hp]
      rw [abs_of_pos hp] at h1
      have h2 := (abs_lt.1 h1).1
      rw [relu_of_nonneg (by linarith), relu_of_nonneg hp.le]
      ring
    · rw [if_neg hp]
      have hlt : lin (nt.A j) y < 0 := lt_of_le_of_ne (not_lt.1 hp) hy0
      rw [abs_of_neg hlt] at h1
      have h2 := (abs_lt.1 h1).2
      rw [relu_of_nonpos (by linarith), relu_of_nonpos hlt.le]
      ring
  · have h' : -nt.s j < 0 := neg_neg_of_pos hs
    simp only [WipNormal73z2.R1S73.pick_neg h']
    ring

/-- **Second differences of the `-∞` identity** at `y` along `u` (step `δ`), for the two
neurons `g, o` other than the always-active `m`. -/
lemma minus_sd (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) (y u : Point 4) (δ : ℝ)
    (hv : ∀ j, nt.s j = 0 → |lin (nt.A j) (δ • u)| < |lin (nt.A j) y|) :
    Maximum 4 (y + δ • u) + Maximum 4 (y + (-δ) • u) - 2 * Maximum 4 y =
      mgsd (nt.negIn.Tp g) (nt.d g * Gm nt g y) (nt.d g * slopeM nt g y u)
        (nt.d g * slopeM nt g y u) δ +
      mgsd (nt.negIn.Tp o) (nt.d o * Gm nt o y) (nt.d o * slopeM nt o y u)
        (nt.d o * slopeM nt o y u) δ := by
  have hv' : ∀ j, nt.s j = 0 → |lin (nt.A j) ((-δ) • u)| < |lin (nt.A j) y| := by
    intro j hj
    have := hv j hj
    rw [lin_smul_right] at this ⊢
    rwa [neg_mul, abs_neg]
  have g1 : ∀ k, Gm nt k (y + δ • u) = Gm nt k y + δ * slopeM nt k y u := fun k => by
    rw [Gm_near nt k y _ hv, slopeM_smul]
  have g2 : ∀ k, Gm nt k (y + (-δ) • u) = Gm nt k y + (-δ) * slopeM nt k y u := fun k => by
    rw [Gm_near nt k y _ hv', slopeM_smul]
  have e1 := WipNormal73z2.R1S73.max_eq_minus nt h hgm hgo hmo hβm (y + δ • u)
  have e2 := WipNormal73z2.R1S73.max_eq_minus nt h hgm hgo hmo hβm (y + (-δ) • u)
  have e3 := WipNormal73z2.R1S73.max_eq_minus nt h hgm hgo hmo hβm y
  rw [mpick_scale hdg, mpick_scale hdo] at e1 e2 e3
  rw [g1, g1, g1] at e1
  rw [g2, g2, g2] at e2
  unfold mgsd
  rw [show nt.d g * (Gm nt g y + δ * slopeM nt g y u) =
      nt.d g * Gm nt g y + nt.d g * slopeM nt g y u * δ by ring,
    show nt.d o * (Gm nt o y + δ * slopeM nt o y u) =
      nt.d o * Gm nt o y + nt.d o * slopeM nt o y u * δ by ring] at e1
  rw [show nt.d g * (Gm nt g y + -δ * slopeM nt g y u) =
      nt.d g * Gm nt g y - nt.d g * slopeM nt g y u * δ by ring,
    show nt.d o * (Gm nt o y + -δ * slopeM nt o y u) =
      nt.d o * Gm nt o y - nt.d o * slopeM nt o y u * δ by ring] at e2
  rw [e1, e2, e3]
  ring

lemma msd_dich {s v a δ : ℝ} (H : MSD s v a a δ) :
    mgsd s v a a δ = 0 ∨ (s = 0 ∧ v = 0 ∧ mgsd s v a a δ = |a| * δ) := by
  rcases H with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hs, hv, h⟩
  · left
    rw [h]
    ring
  · left
    exact h
  · right
    refine ⟨hs, hv, ?_⟩
    rw [h, relu_add_relu_neg']

lemma msd_nc {s v a δ : ℝ} (H : MSD s v a a δ) (hnc : s ≠ 0 ∨ v ≠ 0 ∨ a = 0) :
    mgsd s v a a δ = 0 := by
  rcases msd_dich H with h | ⟨hs, hv, h⟩
  · exact h
  · rcases hnc with h1 | h1 | h1
    · exact absurd hs h1
    · exact absurd hv h1
    · rw [h, h1, abs_zero, zero_mul]

lemma ev_of_sd {P : ℝ → Prop} (h : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 → P δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), P δ := by
  obtain ⟨δ0, hδ0, hP⟩ := h
  have h1 : Set.Ioo (0 : ℝ) δ0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsWithin_Ioi' hδ0
  filter_upwards [h1] with δ hδ
  exact hP δ hδ.1 hδ.2

lemma ev_msd (s v a : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), MSD s v a a δ :=
  ev_of_sd (sd_gate s v a a)

lemma ev_lt (b : ℝ) (hb : 0 < b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < b :=
  ev_of_sd ⟨b, hb, fun _ h1 h2 => ⟨h1, h2⟩⟩


/-! ## Test points on the two free walls -/

/-- A point of the open wall `Wc`: `x_i = x_j' = 0`, `x_i' = -α`, `x_j = -β`. -/
def wc (i i' j : Fin 4) (α β : ℝ) : Point 4 := WipZ5.pt i i' j 0 (-α) (-β) 0

/-- A point of the open wall `Wd`: `x_i' = x_j = 0`, `x_i = -α`, `x_j' = -β`. -/
def wd (i i' j : Fin 4) (α β : ℝ) : Point 4 := WipZ5.pt i i' j (-α) 0 0 (-β)

section Points

variable {i i' j j' : Fin 4}

lemma pt_shift (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j') (hi'j : i' ≠ j) (hi'j' : i' ≠ j')
    (hjj' : j ≠ j') (a b c d t : ℝ) (u : Fin 4) :
    WipZ5.pt i i' j a b c d + t • unitVec u =
      WipZ5.pt i i' j (a + t * unitVec u i) (b + t * unitVec u i') (c + t * unitVec u j)
        (d + t * unitVec u j') := by
  funext k
  rcases WipZ5.cover4 i i' j j' hii' hij hij' hi'j hi'j' hjj' k with rfl | rfl | rfl | rfl
  · simp [WipZ5.pt]
  · simp [WipZ5.pt, hii'.symm]
  · simp [WipZ5.pt, hij.symm, hi'j.symm]
  · simp [WipZ5.pt, hij'.symm, hi'j'.symm, hjj'.symm]

lemma max_pt4 (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j') (hi'j : i' ≠ j) (hi'j' : i' ≠ j')
    (hjj' : j ≠ j') (a b c d : ℝ) :
    Maximum 4 (WipZ5.pt i i' j a b c d) = max (max a b) (max c d) := by
  rw [WipZ5.max4_pqrs i i' j j' hii' hij hij' hi'j hi'j' hjj', WipZ5.pt_a,
    WipZ5.pt_b i i' j hii', WipZ5.pt_c i i' j hij hi'j, WipZ5.pt_d i i' j j' hij' hi'j' hjj']

lemma max4_val {a b c d m : ℝ} (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (h : a = m ∨ b = m ∨ c = m ∨ d = m) : max (max a b) (max c d) = m := by
  refine le_antisymm (max_le (max_le ha hb) (max_le hc hd)) ?_
  rcases h with h | h | h | h <;> rw [← h]
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

lemma wc_i (α β : ℝ) : wc i i' j α β i = 0 := WipZ5.pt_a i i' j _ _ _ _
lemma wc_i' (hii' : i ≠ i') (α β : ℝ) : wc i i' j α β i' = -α := WipZ5.pt_b i i' j hii' _ _ _ _
lemma wc_j (hij : i ≠ j) (hi'j : i' ≠ j) (α β : ℝ) : wc i i' j α β j = -β :=
  WipZ5.pt_c i i' j hij hi'j _ _ _ _
lemma wc_j' (hij' : i ≠ j') (hi'j' : i' ≠ j') (hjj' : j ≠ j') (α β : ℝ) :
    wc i i' j α β j' = 0 := WipZ5.pt_d i i' j j' hij' hi'j' hjj' _ _ _ _
lemma wd_i (α β : ℝ) : wd i i' j α β i = -α := WipZ5.pt_a i i' j _ _ _ _
lemma wd_i' (hii' : i ≠ i') (α β : ℝ) : wd i i' j α β i' = 0 := WipZ5.pt_b i i' j hii' _ _ _ _
lemma wd_j (hij : i ≠ j) (hi'j : i' ≠ j) (α β : ℝ) : wd i i' j α β j = 0 :=
  WipZ5.pt_c i i' j hij hi'j _ _ _ _
lemma wd_j' (hij' : i ≠ j') (hi'j' : i' ≠ j') (hjj' : j ≠ j') (α β : ℝ) :
    wd i i' j α β j' = -β := WipZ5.pt_d i i' j j' hij' hi'j' hjj' _ _ _ _

variable (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j') (hi'j : i' ≠ j) (hi'j' : i' ≠ j')
  (hjj' : j ≠ j')

lemma sd_wc_i {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wc i i' j α β + δ • unitVec i) + Maximum 4 (wc i i' j α β + (-δ) • unitVec i) -
      2 * Maximum 4 (wc i i' j α β) = δ := by
  have e1 : Maximum 4 (wc i i' j α β + δ • unitVec i) = δ := by
    unfold wc
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii', uv_b hij, uv_b hij']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by ring))
  have e2 : Maximum 4 (wc i i' j α β + (-δ) • unitVec i) = 0 := by
    unfold wc
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii', uv_b hij, uv_b hij']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inr (Or.inr (by ring))))
  have e3 : Maximum 4 (wc i i' j α β) = 0 := by
    unfold wc
    rw [max_pt4 hii' hij hij' hi'j hi'j' hjj']
    exact max4_val le_rfl (by linarith) (by linarith) le_rfl (Or.inl rfl)
  rw [e1, e2, e3]
  ring

lemma sd_wc_i' {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wc i i' j α β + δ • unitVec i') + Maximum 4 (wc i i' j α β + (-δ) • unitVec i') -
      2 * Maximum 4 (wc i i' j α β) = 0 := by
  have e1 : ∀ t : ℝ, |t| < 1 → Maximum 4 (wc i i' j α β + t • unitVec i') = 0 := by
    intro t ht
    have ht' := abs_lt.1 ht
    unfold wc
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii'.symm, uv_b hi'j, uv_b hi'j']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by ring))
  have e0 : Maximum 4 (wc i i' j α β) = 0 := by
    have := e1 0 (by simp)
    rwa [zero_smul, add_zero] at this
  rw [e1 δ (by rw [abs_of_pos hδ0]; exact hδ1), e1 (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1),
    e0]
  ring

lemma sd_wc_j {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wc i i' j α β + δ • unitVec j) + Maximum 4 (wc i i' j α β + (-δ) • unitVec j) -
      2 * Maximum 4 (wc i i' j α β) = 0 := by
  have e1 : ∀ t : ℝ, |t| < 1 → Maximum 4 (wc i i' j α β + t • unitVec j) = 0 := by
    intro t ht
    have ht' := abs_lt.1 ht
    unfold wc
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hij.symm, uv_b hi'j.symm, uv_b hjj']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by ring))
  have e0 : Maximum 4 (wc i i' j α β) = 0 := by
    have := e1 0 (by simp)
    rwa [zero_smul, add_zero] at this
  rw [e1 δ (by rw [abs_of_pos hδ0]; exact hδ1), e1 (-δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1),
    e0]
  ring

lemma sd_wd_i' {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wd i i' j α β + δ • unitVec i') + Maximum 4 (wd i i' j α β + (-δ) • unitVec i') -
      2 * Maximum 4 (wd i i' j α β) = δ := by
  have e1 : Maximum 4 (wd i i' j α β + δ • unitVec i') = δ := by
    unfold wd
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii'.symm, uv_b hi'j, uv_b hi'j']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e2 : Maximum 4 (wd i i' j α β + (-δ) • unitVec i') = 0 := by
    unfold wd
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hii'.symm, uv_b hi'j, uv_b hi'j']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inr (Or.inl (by ring))))
  have e3 : Maximum 4 (wd i i' j α β) = 0 := by
    unfold wd
    rw [max_pt4 hii' hij hij' hi'j hi'j' hjj']
    exact max4_val (by linarith) le_rfl le_rfl (by linarith) (Or.inr (Or.inl rfl))
  rw [e1, e2, e3]
  ring

lemma sd_wd_j {α β δ : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Maximum 4 (wd i i' j α β + δ • unitVec j) + Maximum 4 (wd i i' j α β + (-δ) • unitVec j) -
      2 * Maximum 4 (wd i i' j α β) = δ := by
  have e1 : Maximum 4 (wd i i' j α β + δ • unitVec j) = δ := by
    unfold wd
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hij.symm, uv_b hi'j.symm, uv_b hjj']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inr (Or.inl (by ring))))
  have e2 : Maximum 4 (wd i i' j α β + (-δ) • unitVec j) = 0 := by
    unfold wd
    rw [pt_shift hii' hij hij' hi'j hi'j' hjj', max_pt4 hii' hij hij' hi'j hi'j' hjj', uv_a,
      uv_b hij.symm, uv_b hi'j.symm, uv_b hjj']
    exact max4_val (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr (Or.inl (by ring)))
  have e3 : Maximum 4 (wd i i' j α β) = 0 := by
    unfold wd
    rw [max_pt4 hii' hij hij' hi'j hi'j' hjj']
    exact max4_val (by linarith) le_rfl le_rfl (by linarith) (Or.inr (Or.inl rfl))
  rw [e1, e2, e3]
  ring

end Points

/-! ## Smallness of the test steps -/

lemma uv_abs_le (u k : Fin 4) : |(unitVec u : Point 4) k| ≤ 1 := by
  unfold unitVec
  split_ifs <;> norm_num

lemma unit_diff_le {a b : Fin 4} (hab : a ≠ b) (u : Fin 4) :
    |(unitVec u : Point 4) a - (unitVec u : Point 4) b| ≤ 1 := by
  unfold unitVec
  by_cases ha : a = u
  · have hb : b ≠ u := fun hb => hab (ha.trans hb.symm)
    rw [if_pos ha, if_neg hb]
    norm_num
  · by_cases hb : b = u
    · rw [if_neg ha, if_pos hb]
      norm_num
    · rw [if_neg ha, if_neg hb]
      norm_num

lemma small_row {c g δ e : ℝ} (hc : c ≠ 0) (hg : 1 ≤ |g|) (hδ : |δ| < 1) (he : |e| ≤ 1) :
    |δ * (c * e)| < |c * g| := by
  rw [abs_mul, abs_mul, abs_mul]
  have hc' : 0 < |c| := abs_pos.2 hc
  have h1 : |c| * |e| ≤ |c| * 1 := mul_le_mul_of_nonneg_left he hc'.le
  have h2 : |δ| * (|c| * |e|) ≤ |δ| * (|c| * 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
  have h3 : |δ| * |c| < 1 * |c| := mul_lt_mul_of_pos_right hδ hc'
  have h4 : |c| * 1 ≤ |c| * |g| := mul_le_mul_of_nonneg_left hg hc'.le
  nlinarith

lemma small_rows {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) (y : Point 4)
    (hy1 : 1 ≤ |y i - y i'|) (hy2 : 1 ≤ |y j - y j'|) (hy3 : 1 ≤ |y i - y j|)
    (hy4 : 1 ≤ |y i' - y j'|) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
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
    exact small_row D.hc4 hy4 hδ (unit_diff_le D.hi'j' u)

lemma small_wc {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wc i i' j α β)| := by
  refine small_rows D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wc_i, wc_i' D.hii', show (0 : ℝ) - -α = α by ring, abs_of_pos (by linarith)]
    exact hα
  · rw [wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj', show -β - (0 : ℝ) = -β by ring, abs_neg,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i, wc_j D.hij D.hi'j, show (0 : ℝ) - -β = β by ring, abs_of_pos (by linarith)]
    exact hβ
  · rw [wc_i' D.hii', wc_j' D.hij' D.hi'j' D.hjj', show -α - (0 : ℝ) = -α by ring, abs_neg,
      abs_of_pos (by linarith)]
    exact hα

lemma small_wd {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) {δ : ℝ} (hδ : |δ| < 1) (u : Fin 4) :
    ∀ k, nt.s k = 0 → |lin (nt.A k) (δ • unitVec u)| < |lin (nt.A k) (wd i i' j α β)| := by
  refine small_rows D _ ?_ ?_ ?_ ?_ hδ u
  · rw [wd_i, wd_i' D.hii', show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj', show (0 : ℝ) - -β = β by ring,
      abs_of_pos (by linarith)]
    exact hβ
  · rw [wd_i, wd_j D.hij D.hi'j, show -α - (0 : ℝ) = -α by ring, abs_neg, abs_of_pos (by linarith)]
    exact hα
  · rw [wd_i' D.hii', wd_j' D.hij' D.hi'j' D.hjj', show (0 : ℝ) - -β = β by ring,
      abs_of_pos (by linarith)]
    exact hβ

lemma wc_signs {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wc i i' j α β i' < wc i i' j α β i ∧ wc i i' j α β j < wc i i' j α β j' ∧
      wc i i' j α β j < wc i i' j α β i ∧ wc i i' j α β i' < wc i i' j α β j' := by
  rw [wc_i, wc_i' D.hii', wc_j D.hij D.hi'j, wc_j' D.hij' D.hi'j' D.hjj']
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma wd_signs {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    wd i i' j α β i < wd i i' j α β i' ∧ wd i i' j α β j' < wd i i' j α β j ∧
      wd i i' j α β i < wd i i' j α β j ∧ wd i i' j α β j' < wd i i' j α β i' := by
  rw [wd_i, wd_i' D.hii', wd_j D.hij D.hi'j, wd_j' D.hij' D.hi'j' D.hjj']
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## The E1 formula on the two cells of the free walls -/

lemma e1_c6 {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω1 ω2 : ℝ)
    (x : Point 4) (h1 : x i' < x i) (h2 : x j < x j') (h3 : x j < x i) (h4 : x i' < x j') :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω1 * hook i j j' x + ω2 * hook i' j' j x =
      (κ + ω1) * (x i - x j') := by
  have hA : max (x p) (x q) = x i := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h1.le
    · exact max_eq_right h1.le
  have hB : max (x r) (x s) = x j' := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h2.le
    · exact max_eq_left h2.le
  unfold hook
  rw [hA, hB, relu_of_nonneg (by linarith : (0 : ℝ) ≤ x i - x j),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ x j' - x j),
    relu_of_nonpos (by linarith : x i' - x j' ≤ 0), relu_of_nonpos (by linarith : x j - x j' ≤ 0)]
  ring

lemma e1_c11 {p q r s i j i' j' : Fin 4} (hct : CrossTuple p q r s i j i' j') (κ ω1 ω2 : ℝ)
    (x : Point 4) (h1 : x i < x i') (h2 : x j' < x j) (h3 : x i < x j) (h4 : x j' < x i') :
    κ * (max (x p) (x q) - max (x r) (x s)) + ω1 * hook i j j' x + ω2 * hook i' j' j x =
      (κ + ω2) * (x i' - x j) := by
  have hA : max (x p) (x q) = x i' := by
    rcases hct.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_right h1.le
    · exact max_eq_left h1.le
  have hB : max (x r) (x s) = x j := by
    rcases hct.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
    · exact max_eq_left h2.le
    · exact max_eq_right h2.le
  unfold hook
  rw [hA, hB, relu_of_nonpos (by linarith : x i - x j ≤ 0),
    relu_of_nonpos (by linarith : x j' - x j ≤ 0),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ x i' - x j'),
    relu_of_nonneg (by linarith : (0 : ℝ) ≤ x j - x j')]
  ring

lemma small_t {t : ℝ} (ht : |t| < 1 / 2) (u k : Fin 4) :
    -(1 / 2) < t * (unitVec u : Point 4) k ∧ t * (unitVec u : Point 4) k < 1 / 2 := by
  have h1 : |t * (unitVec u : Point 4) k| < 1 / 2 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (uv_abs_le u k) (abs_nonneg t)
    linarith
  exact abs_lt.1 h1

lemma hf_wc {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω1 ω2 : ℝ}
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω1 * hook i j j' x + ω2 * hook i' j' j x) {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4)
    (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wc i i' j α β + t • unitVec u) =
      (κ + ω1) * ((wc i i' j α β + t • unitVec u) i - (wc i i' j α β + t • unitVec u) j') := by
  have co : ∀ k, (wc i i' j α β + t • unitVec u) k =
      wc i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  rw [hform]
  apply e1_c6 hct <;>
    simp only [co, wc_i, wc_i' hii', wc_j hij hi'j, wc_j' hij' hi'j' hjj'] <;> linarith

lemma hf_wd {nt : ZNet 4 h₁ 3} {c : Fin 3} {p q r s i j i' j' : Fin 4}
    (hct : CrossTuple p q r s i j i' j') (hii' : i ≠ i') (hij : i ≠ j) (hij' : i ≠ j')
    (hi'j : i' ≠ j) (hi'j' : i' ≠ j') (hjj' : j ≠ j') {κ ω1 ω2 : ℝ}
    (hform : ∀ x, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) +
      ω1 * hook i j j' x + ω2 * hook i' j' j x) {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4)
    (t : ℝ) (ht : |t| < 1 / 2) :
    nt.d c * nt.Gp c (wd i i' j α β + t • unitVec u) =
      (κ + ω2) * ((wd i i' j α β + t • unitVec u) i' - (wd i i' j α β + t • unitVec u) j) := by
  have co : ∀ k, (wd i i' j α β + t • unitVec u) k =
      wd i i' j α β k + t * (unitVec u : Point 4) k := fun k => rfl
  have b1 := small_t ht u i
  have b2 := small_t ht u i'
  have b3 := small_t ht u j
  have b4 := small_t ht u j'
  rw [hform]
  apply e1_c11 hct <;>
    simp only [co, wd_i, wd_i' hii', wd_j hij hi'j, wd_j' hij' hi'j' hjj'] <;> linarith

/-! ## Slopes from a local formula -/

lemma plus_slope_gen (nt : ZNet 4 h₁ 3) (k : Fin 3) (y : Point 4) (u : Fin 4) (K : ℝ)
    {a b : Fin 4} (hy : y a = y b)
    (hsm : ∀ jj, nt.s jj = 0 → |lin (nt.A jj) ((1 / 4 : ℝ) • unitVec u)| < |lin (nt.A jj) y|)
    (hf : ∀ t : ℝ, |t| < 1 / 2 → nt.d k * nt.Gp k (y + t • unitVec u) =
      K * ((y + t • unitVec u) a - (y + t • unitVec u) b)) :
    nt.d k * lin (gpSlope nt k y) (unitVec u) =
      K * ((unitVec u : Point 4) a - (unitVec u : Point 4) b) := by
  have h0 := hf 0 (by norm_num)
  rw [zero_smul, add_zero, hy, sub_self, mul_zero] at h0
  have h1 := hf (1 / 4) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num)
  rw [Gp_near nt k y _ hsm, lin_smul_right] at h1
  have co : ∀ kk, (y + (1 / 4 : ℝ) • unitVec u) kk = y kk + 1 / 4 * (unitVec u : Point 4) kk :=
    fun kk => rfl
  rw [co, co, hy] at h1
  linear_combination 4 * h1 - 4 * h0

lemma minus_slope_gen (nt : ZNet 4 h₁ 3) (k : Fin 3) (y : Point 4) (u : Fin 4) (K : ℝ)
    {a b : Fin 4} (hy : y a = y b)
    (hsm : ∀ jj, nt.s jj = 0 → |lin (nt.A jj) ((1 / 4 : ℝ) • unitVec u)| < |lin (nt.A jj) y|)
    (hf : ∀ t : ℝ, |t| < 1 / 2 → nt.d k * nt.Gp k (y + t • unitVec u) =
      K * ((y + t • unitVec u) a - (y + t • unitVec u) b)) :
    nt.d k * slopeM nt k y (unitVec u) =
        K * ((unitVec u : Point 4) a - (unitVec u : Point 4) b) - nt.d k * ellD nt k u ∧
      nt.d k * Gm nt k y = -(nt.d k * lin (ellD nt k) y) := by
  have h0 := hf 0 (by norm_num)
  rw [zero_smul, add_zero, hy, sub_self, mul_zero] at h0
  have h1 := hf (1 / 4) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num)
  have co : ∀ kk, (y + (1 / 4 : ℝ) • unitVec u) kk = y kk + 1 / 4 * (unitVec u : Point 4) kk :=
    fun kk => rfl
  rw [co, co, hy] at h1
  have g1 := Gm_near nt k y _ hsm
  rw [slopeM_smul] at g1
  have d1 := Gp_sub_Gm nt k (y + (1 / 4 : ℝ) • unitVec u)
  rw [lin_add_right, lin_smul_right, lin_unitVec] at d1
  have d0 := Gp_sub_Gm nt k y
  constructor
  · linear_combination 4 * h1 - 4 * h0 - 4 * nt.d k * g1 - 4 * nt.d k * d1 + 4 * nt.d k * d0
  · linear_combination h0 - nt.d k * d0

/-! ## Single positive or negative row -/

lemma slopeM_eq_phs (nt : ZNet 4 h₁ 3) {k : Fin 3} {Q : Fin h₁}
    (hQ : ∀ jj, nt.s jj < 0 → jj = Q) (hW : nt.W k Q = 0) (y v : Point 4) :
    slopeM nt k y v = phs nt (nt.W k) y v := by
  unfold slopeM phs
  refine Finset.sum_congr rfl fun jj _ => ?_
  rcases lt_trichotomy (nt.s jj) 0 with hs | hs | hs
  · have e := hQ jj hs
    subst e
    rw [hW, zero_mul, if_neg hs.ne]
  · rw [WipNormal73z2.R1S73.pick_zero (by rw [hs, neg_zero]), if_pos hs]
  · rw [WipNormal73z2.R1S73.pick_neg (neg_neg_of_pos hs), if_neg hs.ne', mul_zero]

lemma gpSlope_eq_phs (nt : ZNet 4 h₁ 3) {k : Fin 3} {P : Fin h₁}
    (hP : ∀ jj, 0 < nt.s jj → jj = P) (hW : nt.W k P = 0) (y v : Point 4) :
    lin (gpSlope nt k y) v = phs nt (nt.W k) y v := by
  rw [lin_gpSlope]
  unfold phs theta
  refine Finset.sum_congr rfl fun jj _ => ?_
  rcases lt_trichotomy (nt.s jj) 0 with hs | hs | hs
  · rw [WipNormal73z2.R1S73.pick_neg hs, if_neg hs.ne]
    ring
  · rw [WipNormal73z2.R1S73.pick_zero hs, if_pos hs]
    split_ifs <;> ring
  · have e := hP jj hs
    subst e
    rw [hW, if_neg hs.ne']
    ring

lemma Tp_single (nt : ZNet 4 h₁ 3) {P : Fin h₁} (hPs : 0 < nt.s P)
    (hP : ∀ jj, 0 < nt.s jj → jj = P) (k : Fin 3) : nt.Tp k = nt.W k P * nt.s P := by
  unfold ZNet.Tp
  rw [Finset.sum_eq_single P]
  · rw [WipNormal73z2.R1S73.pick_pos hPs]
  · intro jj _ hne
    have hle : nt.s jj ≤ 0 := by
      by_contra hlt
      push_neg at hlt
      exact hne (hP jj hlt)
    rcases hle.lt_or_eq with h | h
    · rw [WipNormal73z2.R1S73.pick_neg h, mul_zero]
    · rw [WipNormal73z2.R1S73.pick_zero h, mul_zero]
  · intro hP'
    exact absurd (Finset.mem_univ P) hP'

lemma negTp_single (nt : ZNet 4 h₁ 3) {Q : Fin h₁} (hQs : nt.s Q < 0)
    (hQ : ∀ jj, nt.s jj < 0 → jj = Q) (k : Fin 3) : nt.negIn.Tp k = nt.W k Q * (-nt.s Q) := by
  unfold ZNet.Tp
  rw [Finset.sum_eq_single Q]
  · show nt.W k Q * pick (nt.negIn.s Q) (nt.negIn.s Q) 0 = _
    rw [nt.negIn_s, WipNormal73z2.R1S73.pick_pos (neg_pos.2 hQs)]
  · intro jj _ hne
    have hnn : 0 ≤ nt.s jj := by
      by_contra hlt
      push_neg at hlt
      exact hne (hQ jj hlt)
    show nt.W k jj * pick (nt.negIn.s jj) (nt.negIn.s jj) 0 = 0
    rw [nt.negIn_s]
    rcases hnn.lt_or_eq with h | h
    · rw [WipNormal73z2.R1S73.pick_neg (neg_neg_of_pos h), mul_zero]
    · rw [WipNormal73z2.R1S73.pick_zero (by rw [← h, neg_zero]), mul_zero]
  · intro hQ'
    exact absurd (Finset.mem_univ Q) hQ'

lemma exists_pos_row (nt : ZNet 4 h₁ 3) {k : Fin 3} (h : 0 < nt.Tp k) : ∃ j, 0 < nt.s j := by
  by_contra hno
  push_neg at hno
  have h0 : nt.Tp k = 0 := by
    unfold ZNet.Tp
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases (hno j).lt_or_eq with hl | he
    · rw [WipNormal73z2.R1S73.pick_neg hl, mul_zero]
    · rw [WipNormal73z2.R1S73.pick_zero he, mul_zero]
  linarith

lemma exists_neg_row (nt : ZNet 4 h₁ 3) {k : Fin 3} (h : 0 < nt.negIn.Tp k) :
    ∃ j, nt.s j < 0 := by
  by_contra hno
  push_neg at hno
  have h0 : nt.negIn.Tp k = 0 := by
    unfold ZNet.Tp
    refine Finset.sum_eq_zero fun j _ => ?_
    show nt.W k j * pick (nt.negIn.s j) (nt.negIn.s j) 0 = 0
    rw [nt.negIn_s]
    rcases (hno j).lt_or_eq with hl | he
    · rw [WipNormal73z2.R1S73.pick_neg (neg_neg_of_pos hl), mul_zero]
    · rw [WipNormal73z2.R1S73.pick_zero (by rw [← he, neg_zero]), mul_zero]
  linarith

/-- With four zero-sum rows among seven, one sign class of the other three rows is a singleton. -/
lemma pos_or_neg_unique (nt : ZNet 4 7 3)
    (hz : (Finset.univ.filter fun j => nt.s j = 0).card = 4) (hp : ∃ j, 0 < nt.s j)
    (hn : ∃ j, nt.s j < 0) :
    (∃ P, 0 < nt.s P ∧ ∀ j, 0 < nt.s j → j = P) ∨
      (∃ Q, nt.s Q < 0 ∧ ∀ j, nt.s j < 0 → j = Q) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hP, hQ⟩ := hcon
  obtain ⟨P1, hP1⟩ := hp
  obtain ⟨P2, hP2, hP12⟩ := hP P1 hP1
  obtain ⟨Q1, hQ1⟩ := hn
  obtain ⟨Q2, hQ2, hQ12⟩ := hQ Q1 hQ1
  have hne : ∀ a b : Fin 7, 0 < nt.s a → nt.s b < 0 → a ≠ b := fun a b ha hb e => by
    rw [e] at ha
    linarith
  have n1 : P1 ∉ ({P2, Q1, Q2} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hP12.symm, hne P1 Q1 hP1 hQ1, hne P1 Q2 hP1 hQ2⟩
  have n2 : P2 ∉ ({Q1, Q2} : Finset (Fin 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne P2 Q1 hP2 hQ1, hne P2 Q2 hP2 hQ2⟩
  have hS : ({P1, P2, Q1, Q2} : Finset (Fin 7)).card = 4 := by
    rw [Finset.card_insert_of_not_mem n1, Finset.card_insert_of_not_mem n2,
      Finset.card_doubleton hQ12.symm]
  have hdisj : Disjoint ({P1, P2, Q1, Q2} : Finset (Fin 7))
      (Finset.univ.filter fun j => nt.s j = 0) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with e | e | e | e <;> rw [e] at hb <;> linarith [hb.2]
  have hle := Finset.card_le_univ (({P1, P2, Q1, Q2} : Finset (Fin 7)) ∪
    Finset.univ.filter fun j => nt.s j = 0)
  rw [Finset.card_union_eq hdisj, hS, hz, Fintype.card_fin] at hle
  norm_num at hle

/-! ## A gate taking the whole kink at both free walls -/

lemma nc_of {d G S T : ℝ} (hd : 0 < d) (h : T ≠ 0 ∨ G ≠ 0 ∨ S = 0) :
    T ≠ 0 ∨ d * G ≠ 0 ∨ d * S = 0 := by
  rcases h with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (mul_ne_zero hd.ne' h1))
  · exact Or.inr (Or.inr (by rw [h1, mul_zero]))

lemma lock_one {sg vg ag so vo ao δ : ℝ} (Hg : MSD sg vg ag ag δ) (Ho : MSD so vo ao ao δ)
    (hδ0 : 0 < δ) (hE : δ = mgsd sg vg ag ag δ + mgsd so vo ao ao δ)
    (hnc : so ≠ 0 ∨ vo ≠ 0 ∨ ao = 0) : sg = 0 ∧ vg = 0 ∧ |ag| = 1 := by
  rw [msd_nc Ho hnc, add_zero] at hE
  rcases msd_dich Hg with h0 | ⟨hs, hv, hval⟩
  · rw [h0] at hE
    linarith
  · rw [hval] at hE
    exact ⟨hs, hv, mul_right_cancel₀ hδ0.ne' (hE.symm.trans (one_mul δ).symm)⟩

lemma lock_zero {sg vg ag so vo ao δ : ℝ} (Hg : MSD sg vg ag ag δ) (Ho : MSD so vo ao ao δ)
    (hδ0 : 0 < δ) (hE : 0 = mgsd sg vg ag ag δ + mgsd so vo ao ao δ) (hs : sg = 0)
    (hv : vg = 0) : ag = 0 := by
  have n1 := MSD.sym_nonneg Hg hδ0
  have n2 := MSD.sym_nonneg Ho hδ0
  have z1 : mgsd sg vg ag ag δ = 0 := by linarith
  rw [MSD.crit Hg hs hv, relu_add_relu_neg'] at z1
  exact abs_mul_nonpos_zero hδ0 z1.le

lemma lock_wc (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hnc : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wc i i' j α β) ≠ 0 ∨
      slopeM nt o (wc i i' j α β) (unitVec i) = 0) :
    slopeM nt g (wc i i' j α β) (unitVec i) ≠ 0 ∧
      slopeM nt g (wc i i' j α β) (unitVec i') = 0 ∧
      slopeM nt g (wc i i' j α β) (unitVec j) = 0 := by
  have ev := ((((((ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g (wc i i' j α β))
        (nt.d g * slopeM nt g (wc i i' j α β) (unitVec i))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o (wc i i' j α β))
        (nt.d o * slopeM nt o (wc i i' j α β) (unitVec i)))).and
      (ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g (wc i i' j α β))
        (nt.d g * slopeM nt g (wc i i' j α β) (unitVec i')))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o (wc i i' j α β))
        (nt.d o * slopeM nt o (wc i i' j α β) (unitVec i')))).and
      (ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g (wc i i' j α β))
        (nt.d g * slopeM nt g (wc i i' j α β) (unitVec j)))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o (wc i i' j α β))
        (nt.d o * slopeM nt o (wc i i' j α β) (unitVec j)))).and (ev_lt (1 / 2) (by norm_num))
  obtain ⟨δ, ⟨⟨⟨⟨⟨Hgi, Hoi⟩, Hgi'⟩, Hoi'⟩, Hgj⟩, Hoj⟩, hδ0, hδ1⟩ := ev.exists
  have hδa : |δ| < 1 := by
    rw [abs_of_pos hδ0]
    linarith
  have Ei := minus_sd nt h hgm hgo hmo hβm hdg hdo (wc i i' j α β) (unitVec i) δ
    (small_wc D hα hβ hδa i)
  have Ei' := minus_sd nt h hgm hgo hmo hβm hdg hdo (wc i i' j α β) (unitVec i') δ
    (small_wc D hα hβ hδa i')
  have Ej := minus_sd nt h hgm hgo hmo hβm hdg hdo (wc i i' j α β) (unitVec j) δ
    (small_wc D hα hβ hδa j)
  rw [sd_wc_i D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hα hβ hδ0 (by linarith)] at Ei
  rw [sd_wc_i' D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hα hβ hδ0 (by linarith)] at Ei'
  rw [sd_wc_j D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hα hβ hδ0 (by linarith)] at Ej
  obtain ⟨hs, hv, ha⟩ := lock_one Hgi Hoi hδ0 Ei (nc_of hdo hnc)
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · rw [h0, mul_zero, abs_zero] at ha
    norm_num at ha
  · exact (mul_eq_zero.1 (lock_zero Hgi' Hoi' hδ0 Ei' hs hv)).resolve_left hdg.ne'
  · exact (mul_eq_zero.1 (lock_zero Hgj Hoj hδ0 Ej hs hv)).resolve_left hdg.ne'

lemma lock_wd (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {α β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hnc1 : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wd i i' j α β) ≠ 0 ∨
      slopeM nt o (wd i i' j α β) (unitVec i') = 0)
    (hnc2 : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wd i i' j α β) ≠ 0 ∨
      slopeM nt o (wd i i' j α β) (unitVec j) = 0) :
    slopeM nt g (wd i i' j α β) (unitVec i') ≠ 0 ∧
      slopeM nt g (wd i i' j α β) (unitVec j) ≠ 0 := by
  have ev := ((((ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g (wd i i' j α β))
        (nt.d g * slopeM nt g (wd i i' j α β) (unitVec i'))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o (wd i i' j α β))
        (nt.d o * slopeM nt o (wd i i' j α β) (unitVec i')))).and
      (ev_msd (nt.negIn.Tp g) (nt.d g * Gm nt g (wd i i' j α β))
        (nt.d g * slopeM nt g (wd i i' j α β) (unitVec j)))).and
      (ev_msd (nt.negIn.Tp o) (nt.d o * Gm nt o (wd i i' j α β))
        (nt.d o * slopeM nt o (wd i i' j α β) (unitVec j)))).and (ev_lt (1 / 2) (by norm_num))
  obtain ⟨δ, ⟨⟨⟨Hgi', Hoi'⟩, Hgj⟩, Hoj⟩, hδ0, hδ1⟩ := ev.exists
  have hδa : |δ| < 1 := by
    rw [abs_of_pos hδ0]
    linarith
  have Ei' := minus_sd nt h hgm hgo hmo hβm hdg hdo (wd i i' j α β) (unitVec i') δ
    (small_wd D hα hβ hδa i')
  have Ej := minus_sd nt h hgm hgo hmo hβm hdg hdo (wd i i' j α β) (unitVec j) δ
    (small_wd D hα hβ hδa j)
  rw [sd_wd_i' D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hα hβ hδ0 (by linarith)] at Ei'
  rw [sd_wd_j D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hα hβ hδ0 (by linarith)] at Ej
  obtain ⟨-, -, ha1⟩ := lock_one Hgi' Hoi' hδ0 Ei' (nc_of hdo hnc1)
  obtain ⟨-, -, ha2⟩ := lock_one Hgj Hoj hδ0 Ej (nc_of hdo hnc2)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0, mul_zero, abs_zero] at ha1
    norm_num at ha1
  · rw [h0, mul_zero, abs_zero] at ha2
    norm_num at ha2

/-- **The gate `g` cannot take the whole kink at both free walls** (`phl`). -/
lemma gate_false (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {g m o : Fin 3}
    (hgm : g ≠ m) (hgo : g ≠ o) (hmo : m ≠ o) (hβm : 0 < nt.negIn.Tp m)
    (hdg : 0 < nt.d g) (hdo : 0 < nt.d o) {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) {Q : Fin h₁}
    (hQ : ∀ jj, nt.s jj < 0 → jj = Q) (hWg : nt.W g Q = 0) {α β α' β' : ℝ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hα' : 1 ≤ α') (hβ' : 1 ≤ β')
    (hy : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wc i i' j α β) ≠ 0 ∨
      slopeM nt o (wc i i' j α β) (unitVec i) = 0)
    (hz1 : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wd i i' j α' β') ≠ 0 ∨
      slopeM nt o (wd i i' j α' β') (unitVec i') = 0)
    (hz2 : nt.negIn.Tp o ≠ 0 ∨ Gm nt o (wd i i' j α' β') ≠ 0 ∨
      slopeM nt o (wd i i' j α' β') (unitVec j) = 0) : False := by
  obtain ⟨a1, a2, a3⟩ := lock_wc nt h hgm hgo hmo hβm hdg hdo D hα hβ hy
  obtain ⟨b1, b2⟩ := lock_wd nt h hgm hgo hmo hβm hdg hdo D hα' hβ' hz1 hz2
  simp only [slopeM_eq_phs nt hQ hWg] at a1 a2 a3 b1 b2
  obtain ⟨y1, y2, y3, y4⟩ := wc_signs D (by linarith : (0 : ℝ) < α) (by linarith : (0 : ℝ) < β)
  obtain ⟨z1, z2, z3, z4⟩ := wd_signs D (by linarith : (0 : ℝ) < α') (by linarith : (0 : ℝ) < β')
  exact a1 (phl D (nt.W g) y1 y2 y3 y4 z1 z2 z3 z4 a2 a3 b1 b2)

lemma phs_sum {nt : ZNet 4 h₁ 3} {i i' j j' : Fin 4} {t1 t2 t3 t4 : Fin h₁}
    {c1 c2 c3 c4 : ℝ} (D : RowData nt i i' j j' t1 t2 t3 t4 c1 c2 c3 c4) (w : Fin h₁ → ℝ)
    (z : Point 4) :
    phs nt w z (unitVec i) + phs nt w z (unitVec i') + phs nt w z (unitVec j) +
      phs nt w z (unitVec j') = 0 := by
  have hii' := D.hii'
  have hij := D.hij
  have hij' := D.hij'
  have hi'j := D.hi'j
  have hi'j' := D.hi'j'
  have hjj' := D.hjj'
  rw [phs_four D, phs_four D, phs_four D, phs_four D]
  simp only [unitVec, if_pos rfl, if_neg hii', if_neg hii'.symm, if_neg hij, if_neg hij.symm,
    if_neg hij', if_neg hij'.symm, if_neg hi'j, if_neg hi'j.symm, if_neg hi'j',
    if_neg hi'j'.symm, if_neg hjj', if_neg hjj'.symm, ite_true]
  ring

/-! ## The row data of case E1 -/

lemma rowData_of_E1 {nt : ZNet 4 h₁ 3} {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin h₁} {ca cb : ℝ}
    (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    {i j i' j' : Fin 4} {ja jb : Fin h₁} (hR : E1Rows nt p q r s i j i' j' ja jb)
    (hcard : (Finset.univ.filter fun u => nt.s u = 0).card = 4) :
    ∃ c1 c2 c3 c4 : ℝ, RowData nt i i' j j' j0 k0 ja jb c1 c2 c3 c4 := by
  obtain ⟨hct, ⟨hab, -, hsa, hsb, hfa, hfb⟩, ⟨lam, hlam, hla⟩, ⟨mu, hmu, hmb⟩⟩ := hR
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
      hc1 := hc1, hc2 := hc2, hc3 := hlam, hc4 := hmu,
      hr1 := hr1, hr2 := hr2, hr3 := hla, hr4 := hmb }⟩
  · have hmem : k ∈ Finset.univ.filter fun u => nt.s u = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0'⟩
    rw [← heq] at hmem
    simpa using hmem
  · rcases hk with e | e | e | e <;> rw [e]
    exacts [hs0, hsk, hsa, hsb]

/-! ## Case E1 is impossible -/

theorem e1_false (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m)
    (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ}
    (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb)
    (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0))
    (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0))
    (hE : E1Case nt m c p q r s) : False := by
  obtain ⟨hnm, hnc, hmc, hTn, -, hTc, -, hdc⟩ := hR
  obtain ⟨i, j, i', j', ja, jb, hrows, hcard, ⟨κ, ω1, ω2, hform, hK1, hK2, -, -⟩, -⟩ := hE
  have hct := hrows.1
  obtain ⟨c1, c2, c3, c4, D⟩ :=
    rowData_of_E1 hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hrows hcard
  have hK1' : κ + ω1 ≠ 0 := fun e => by
    rw [e, abs_zero] at hK1
    linarith
  have hK2' : κ + ω2 ≠ 0 := fun e => by
    rw [e, abs_zero] at hK2
    linarith
  have hdc' : nt.d c ≠ 0 := hdc.ne'
  have h14 : |(1 / 4 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have hfc := fun (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) =>
    hf_wc hct D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hform hα hβ u
  have hfd := fun (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) =>
    hf_wd hct D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj' hform hα hβ u
  have ywc : ∀ α β : ℝ, wc i i' j α β i = wc i i' j α β j' := fun α β => by
    rw [wc_i, wc_j' D.hij' D.hi'j' D.hjj']
  have ywd : ∀ α β : ℝ, wd i i' j α β i' = wd i i' j α β j := fun α β => by
    rw [wd_i' D.hii', wd_j D.hij D.hi'j]
  rcases pos_or_neg_unique nt hcard (exists_pos_row nt hTn) (exists_neg_row nt hβm) with
    ⟨P, hPs, hP⟩ | ⟨Q, hQs, hQ⟩
  · -- one positive-sum row: `Gp_c` is a pure hinge sum
    have hWc : nt.W c P = 0 := by
      have e := Tp_single nt hPs hP c
      rw [hTc] at e
      exact (mul_eq_zero.1 e.symm).resolve_right hPs.ne'
    have sy : ∀ u, nt.d c * phs nt (nt.W c) (wc i i' j 1 1) (unitVec u) =
        (κ + ω1) * ((unitVec u : Point 4) i - (unitVec u : Point 4) j') := fun u => by
      rw [← gpSlope_eq_phs nt hP hWc]
      exact plus_slope_gen nt c _ u _ (ywc 1 1) (small_wc D le_rfl le_rfl h14 u)
        (hfc 1 1 le_rfl le_rfl u)
    have sz : ∀ u, nt.d c * phs nt (nt.W c) (wd i i' j 1 1) (unitVec u) =
        (κ + ω2) * ((unitVec u : Point 4) i' - (unitVec u : Point 4) j) := fun u => by
      rw [← gpSlope_eq_phs nt hP hWc]
      exact plus_slope_gen nt c _ u _ (ywd 1 1) (small_wd D le_rfl le_rfl h14 u)
        (hfd 1 1 le_rfl le_rfl u)
    obtain ⟨y1, y2, y3, y4⟩ := wc_signs D (α := 1) (β := 1) one_pos one_pos
    obtain ⟨z1, z2, z3, z4⟩ := wd_signs D (α := 1) (β := 1) one_pos one_pos
    have ha : phs nt (nt.W c) (wc i i' j 1 1) (unitVec i') = 0 := by
      have e := sy i'
      simp only [uv_b D.hii'.symm, uv_b D.hi'j', sub_self, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left hdc'
    have hb : phs nt (nt.W c) (wc i i' j 1 1) (unitVec j) = 0 := by
      have e := sy j
      simp only [uv_b D.hij.symm, uv_b D.hjj', sub_self, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left hdc'
    have hc : phs nt (nt.W c) (wd i i' j 1 1) (unitVec i') ≠ 0 := by
      intro h0
      have e := sz i'
      simp only [h0, mul_zero, uv_a, uv_b D.hi'j, sub_zero, mul_one] at e
      exact hK2' e.symm
    have hd : phs nt (nt.W c) (wd i i' j 1 1) (unitVec j) ≠ 0 := by
      intro h0
      have e := sz j
      simp only [h0, mul_zero, uv_a, uv_b D.hi'j.symm, zero_sub, mul_neg, mul_one] at e
      exact hK2' (neg_eq_zero.1 e.symm)
    have e := sy i
    simp only [phl D (nt.W c) y1 y2 y3 y4 z1 z2 z3 z4 ha hb hc hd, mul_zero, uv_a, uv_b D.hij',
      sub_zero, mul_one] at e
    exact hK1' e.symm
  · -- one negative-sum row: the gates at `-∞` are pure hinge sums
    have hW0 : ∀ k, nt.negIn.Tp k = 0 → nt.W k Q = 0 := fun k hk => by
      rw [negTp_single nt hQs hQ k] at hk
      exact (mul_eq_zero.1 hk).resolve_right (neg_ne_zero.2 hQs.ne)
    by_cases hbn : nt.negIn.Tp n = 0
    · by_cases hbc : nt.negIn.Tp c = 0
      · -- both `n` and `c` gated at `-∞`
        have hWc := hW0 c hbc
        have hWn := hW0 n hbn
        have my := fun (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) =>
          minus_slope_gen nt c (wc i i' j α β) u (κ + ω1) (ywc α β) (small_wc D hα hβ h14 u)
            (hfc α β hα hβ u)
        have mz := fun (α β : ℝ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (u : Fin 4) =>
          minus_slope_gen nt c (wd i i' j α β) u (κ + ω2) (ywd α β) (small_wd D hα hβ h14 u)
            (hfd α β hα hβ u)
        have hGm : ∀ y : Point 4, nt.d c * Gm nt c y = -(nt.d c * lin (ellD nt c) y) →
            lin (ellD nt c) y ≠ 0 → Gm nt c y ≠ 0 := fun y e hl h0 => by
          rw [h0, mul_zero] at e
          exact hl ((mul_eq_zero.1 (neg_eq_zero.1 e.symm)).resolve_left hdc')
        obtain ⟨α, β, hα, hβ, hy⟩ : ∃ α β : ℝ, 1 ≤ α ∧ 1 ≤ β ∧
            (nt.negIn.Tp c ≠ 0 ∨ Gm nt c (wc i i' j α β) ≠ 0 ∨
              slopeM nt c (wc i i' j α β) (unitVec i) = 0) := by
          by_cases h1 : lin (ellD nt c) (wc i i' j 1 2) = 0
          · by_cases h2 : lin (ellD nt c) (wc i i' j 2 1) = 0
            · have hl : ellD nt c i' = 0 ∧ ellD nt c j = 0 := by
                unfold wc at h1 h2
                rw [WipZ5.lin_pt i i' j j' D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj'] at h1 h2
                constructor <;> linarith
              refine ⟨1, 2, le_rfl, by norm_num, Or.inr (Or.inr ?_)⟩
              obtain ⟨y1, y2, y3, y4⟩ := wc_signs D (α := 1) (β := 2) one_pos two_pos
              obtain ⟨z1, z2, z3, z4⟩ := wd_signs D (α := 1) (β := 2) one_pos two_pos
              rw [slopeM_eq_phs nt hQ hWc]
              refine phl D (nt.W c) y1 y2 y3 y4 z1 z2 z3 z4 ?_ ?_ ?_ ?_
              · rw [← slopeM_eq_phs nt hQ hWc]
                have e := (my 1 2 le_rfl (by norm_num) i').1
                simp only [uv_b D.hii'.symm, uv_b D.hi'j', hl.1, sub_self, mul_zero,
                  sub_zero] at e
                exact (mul_eq_zero.1 e).resolve_left hdc'
              · rw [← slopeM_eq_phs nt hQ hWc]
                have e := (my 1 2 le_rfl (by norm_num) j).1
                simp only [uv_b D.hij.symm, uv_b D.hjj', hl.2, sub_self, mul_zero,
                  sub_zero] at e
                exact (mul_eq_zero.1 e).resolve_left hdc'
              · rw [← slopeM_eq_phs nt hQ hWc]
                intro h0
                have e := (mz 1 2 le_rfl (by norm_num) i').1
                simp only [h0, mul_zero, uv_a, uv_b D.hi'j, hl.1, sub_zero, mul_one] at e
                exact hK2' e.symm
              · rw [← slopeM_eq_phs nt hQ hWc]
                intro h0
                have e := (mz 1 2 le_rfl (by norm_num) j).1
                simp only [h0, mul_zero, uv_a, uv_b D.hi'j.symm, hl.2, zero_sub, mul_neg,
                  mul_one, sub_zero] at e
                exact hK2' (neg_eq_zero.1 e.symm)
            · exact ⟨2, 1, by norm_num, le_rfl,
                Or.inr (Or.inl (hGm _ (my 2 1 (by norm_num) le_rfl i).2 h2))⟩
          · exact ⟨1, 2, le_rfl, by norm_num,
              Or.inr (Or.inl (hGm _ (my 1 2 le_rfl (by norm_num) i).2 h1))⟩
        obtain ⟨α', β', hα', hβ', hz1, hz2⟩ : ∃ α β : ℝ, 1 ≤ α ∧ 1 ≤ β ∧
            (nt.negIn.Tp c ≠ 0 ∨ Gm nt c (wd i i' j α β) ≠ 0 ∨
              slopeM nt c (wd i i' j α β) (unitVec i') = 0) ∧
            (nt.negIn.Tp c ≠ 0 ∨ Gm nt c (wd i i' j α β) ≠ 0 ∨
              slopeM nt c (wd i i' j α β) (unitVec j) = 0) := by
          by_cases h1 : lin (ellD nt c) (wd i i' j 1 2) = 0
          · by_cases h2 : lin (ellD nt c) (wd i i' j 2 1) = 0
            · have hl : ellD nt c i = 0 ∧ ellD nt c j' = 0 := by
                unfold wd at h1 h2
                rw [WipZ5.lin_pt i i' j j' D.hii' D.hij D.hij' D.hi'j D.hi'j' D.hjj'] at h1 h2
                constructor <;> linarith
              obtain ⟨y1, y2, y3, y4⟩ := wd_signs D (α := 1) (β := 2) one_pos two_pos
              obtain ⟨z1, z2, z3, z4⟩ := wc_signs D (α := 1) (β := 2) one_pos two_pos
              have zi : phs nt (nt.W c) (wd i i' j 1 2) (unitVec i) = 0 := by
                rw [← slopeM_eq_phs nt hQ hWc]
                have e := (mz 1 2 le_rfl (by norm_num) i).1
                simp only [uv_b D.hii', uv_b D.hij, hl.1, sub_self, mul_zero, sub_zero] at e
                exact (mul_eq_zero.1 e).resolve_left hdc'
              have zj' : phs nt (nt.W c) (wd i i' j 1 2) (unitVec j') = 0 := by
                rw [← slopeM_eq_phs nt hQ hWc]
                have e := (mz 1 2 le_rfl (by norm_num) j').1
                simp only [uv_b D.hi'j'.symm, uv_b D.hjj'.symm, hl.2, sub_self, mul_zero,
                  sub_zero] at e
                exact (mul_eq_zero.1 e).resolve_left hdc'
              have yi : phs nt (nt.W c) (wc i i' j 1 2) (unitVec i) ≠ 0 := by
                rw [← slopeM_eq_phs nt hQ hWc]
                intro h0
                have e := (my 1 2 le_rfl (by norm_num) i).1
                simp only [h0, mul_zero, uv_a, uv_b D.hij', hl.1, sub_zero, mul_one] at e
                exact hK1' e.symm
              have yj' : phs nt (nt.W c) (wc i i' j 1 2) (unitVec j') ≠ 0 := by
                rw [← slopeM_eq_phs nt hQ hWc]
                intro h0
                have e := (my 1 2 le_rfl (by norm_num) j').1
                simp only [h0, mul_zero, uv_a, uv_b D.hij'.symm, hl.2, zero_sub, mul_neg,
                  mul_one, sub_zero] at e
                exact hK1' (neg_eq_zero.1 e.symm)
              have zi' := phl D.swap (nt.W c) y1 y2 y4 y3 z1 z2 z4 z3 zi zj' yi yj'
              have zj : phs nt (nt.W c) (wd i i' j 1 2) (unitVec j) = 0 := by
                have := phs_sum D (nt.W c) (wd i i' j 1 2)
                linarith
              refine ⟨1, 2, le_rfl, by norm_num, Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
              · rw [slopeM_eq_phs nt hQ hWc]
                exact zi'
              · rw [slopeM_eq_phs nt hQ hWc]
                exact zj
            · have hg := hGm _ (mz 2 1 (by norm_num) le_rfl i).2 h2
              exact ⟨2, 1, by norm_num, le_rfl, Or.inr (Or.inl hg), Or.inr (Or.inl hg)⟩
          · have hg := hGm _ (mz 1 2 le_rfl (by norm_num) i).2 h1
            exact ⟨1, 2, le_rfl, by norm_num, Or.inr (Or.inl hg), Or.inr (Or.inl hg)⟩
        exact gate_false nt h hnm hnc hmc hβm hdn hdc D hQ hWn hα hβ hα' hβ' hy hz1 hz2
      · exact gate_false nt h hnm hnc hmc hβm hdn hdc D hQ (hW0 n hbn) le_rfl le_rfl le_rfl
          le_rfl (Or.inl hbc) (Or.inl hbc) (Or.inl hbc)
    · have hbc : nt.negIn.Tp c = 0 := hβ.resolve_right hbn
      exact gate_false nt h hmc.symm hnc.symm hnm.symm hβm hdc hdn D hQ (hW0 c hbc) le_rfl
        le_rfl le_rfl le_rfl (Or.inl hbn) (Or.inl hbn) (Or.inl hbn)

end E1H

open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)

/-- **Step `b2n_E1`.** Case E1 reduces to the comparator: it is in fact impossible
(`E1H.e1_false`), so the conclusion holds vacuously. -/
theorem e1_comparator (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3} (hR : Roles nt n m c) (hdn : 0 < nt.d n) (hβm : 0 < nt.negIn.Tp m) (hβ : nt.negIn.Tp c = 0 ∨ nt.negIn.Tp n = 0) (hnp : WipNormal73z2.NoProp nt) {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {j0 k0 : Fin 7} {ca cb : ℝ} (hjk : j0 ≠ k0) (hca : 0 < ca) (hcb : 0 < cb) (hj0 : ∀ i, nt.A j0 i = ca * (if i = p then 1 else 0) - ca * (if i = q then 1 else 0)) (hk0 : ∀ i, nt.A k0 i = cb * (if i = r then 1 else 0) - cb * (if i = s then 1 else 0)) (hid : ∀ x : Point 4, Maximum 4 x = nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) + nt.d c * relu (nt.Gp c x)) (hneg : ∃ x : Point 4, nt.Gp m x < 0) (hpos : ∃ x : Point 4, 0 < nt.Gp m x) (hE : E1Case nt m c p q r s) : ∃ κ : ℝ, |κ| = 1 ∧ ∀ x : Point 4, nt.d c * nt.Gp c x = κ * (max (x p) (x q) - max (x r) (x s)) :=
  (E1H.e1_false nt h hR hdn hβm hβ hpq hpr hps hqr hqs hrs hjk hca hcb hj0 hk0 hE).elim

end MaxCaterpillar.Fiber.WipTwoGate73

#print axioms MaxCaterpillar.Fiber.WipTwoGate73.e1_comparator
#print axioms MaxCaterpillar.Fiber.WipTwoGate73.E1H.e1_false
