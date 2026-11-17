import research.sN.wip_counts.relay73.StarInv142

/-! # relay73 / StarInv241: star roots in the stratum `(2,4,1)` do not occur (step `a6b`)

Fix a role tuple `Roles73 net n m c p q r s` of an exact `(7,3)` network with `z = 4` zero-sum
rows, star roots `(z, z', w1, w2) = (p, q, r, s)` or `(r, s, p, q)` (the cross pairs `(z, w1)`,
`(z, w2)` are not free) and exactly two positive-sum rows (stratum `(2,4,1)`).

As in the stratum `(1,4,2)` (`star142_false`), the hand route of the step text (families Q1, Q2',
Q3, facet balances, locks) is not needed: the hypotheses are inconsistent. The argument uses only
the `-∞` end (`max_eq_minus`).

* The four zero-sum rows are the frame rows `F1` (support `{z, z'}`), `F2` (`{w1, w2}`) and the
  root rows `J1` (`{z, w1}`), `J2` (`{z, w2}`); there is exactly one negative-sum row `N`.
  Hence `Gm_k = W_kN (A_N·x) + Σ_{F1,F2,J1,J2} W_kj σ(A_j·x)` and `β_k = W_kN |s_N|`: a neuron with
  `β_k = 0` has a pure hinge sum `Gm_k` over the four star rows.
* At `-∞`: `max = d_n pick(β_n) Gm_n + d_m Gm_m + d_c pick(β_c) Gm_c` (`β_m > 0`). On the tie
  wall `x_z' = x_v1 > x_z, x_v2` (`{v1, v2} = {w1, w2}`; the pair `(z', v1)` carries no zero-sum
  row) take `y(ε) = (z: -a, z': ε, v1: -ε, v2: -b)`. Every `Gm_k` is affine in `ε` near `0`
  (`gm_line241`), while `max y(ε) = |ε|` has second difference `2|ε|`. So the kink must come from
  a gated neuron (`β_k = 0`) whose `Gm_k` vanishes at `y(0)` with nonzero slope (`sd_core241`).
* `c` never supplies the kink: the even part of the comparator gives `W_c,J1 = W_c,J2 = 0` and
  `d_c W_c,F1 |κ1| = ε = -d_c W_c,F2 |κ2|`, so `Gm_c(y(0)) ≠ 0` or its slope is `0` (`c_tent241`).
* Hence `β_n = 0` and `Gm_n(y(0)) = 0` for all `a ≠ b` (`wall_core241`). Four values of `(a, b)`
  (`four_pts241`) give, on the wall `(z', w1)`, `W_n,J2 = 0` and then `W_n,J1 ≠ 0` (nonzero
  slope); on the wall `(z', w2)` they give `W_n,J1 = 0`. Contradiction (`star241_false`).

Step theorems: `star_inv241` (from `star241_false`), `star_inv` (`z4_strata` splits `z = 4` into
`(1,4,2)`, closed by `star_inv142`, and `(2,4,1)`). `NoProp` and `StarInv` are not used.
Corollaries: `star_false` (star roots never occur at `z = 4`), `star4_false` (`¬ Star4` at `z = 4`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

/-! ## Real second differences -/

lemma relu_pm241 (t : ℝ) : relu t + relu (-t) = |t| := by
  rcases le_total 0 t with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith), abs_of_nonneg h]
    ring
  · rw [relu_of_nonpos h, relu_of_nonneg (by linarith), abs_of_nonpos h]
    ring

/-- `pick β (g + εD) (σ(g + εD))`: a far-field term along a line. -/
noncomputable def pk241 (β g D ε : ℝ) : ℝ := pick β (g + ε * D) (relu (g + ε * D))

/-- The second difference of `pk241` vanishes near `0` unless the gate is open (`β = 0`) at a
kink (`g = 0`, `D ≠ 0`). -/
lemma pk_sd_near (β g D : ℝ) (h : β = 0 → g ≠ 0 ∨ D = 0) :
    ∃ δ > 0, ∀ ε, |ε| < δ → pk241 β g D ε + pk241 β g D (-ε) - 2 * pk241 β g D 0 = 0 := by
  rcases lt_trichotomy β 0 with hb | hb | hb
  · refine ⟨1, one_pos, fun ε _ => ?_⟩
    simp [pk241, pick_neg hb]
  · rcases h hb with hg | hD
    · have hD1 : 0 < |D| + 1 := by positivity
      refine ⟨|g| / (|D| + 1), div_pos (abs_pos.2 hg) hD1, fun ε hε => ?_⟩
      simp only [pk241, pick_zero hb, zero_mul, add_zero, neg_mul]
      have h1 : |ε * D| < |g| := by
        rw [abs_mul]
        have := (lt_div_iff hD1).1 hε
        nlinarith [abs_nonneg ε, abs_nonneg D]
      obtain ⟨l1, u1⟩ := abs_lt.1 h1
      rcases lt_or_gt_of_ne hg with hn | hp
      · rw [abs_of_neg hn] at l1 u1
        rw [relu_of_nonpos (show g + ε * D ≤ 0 by linarith),
          relu_of_nonpos (show g + -(ε * D) ≤ 0 by linarith), relu_of_nonpos hn.le]
        ring
      · rw [abs_of_pos hp] at l1 u1
        rw [relu_of_nonneg (show 0 ≤ g + ε * D by linarith),
          relu_of_nonneg (show 0 ≤ g + -(ε * D) by linarith), relu_of_nonneg hp.le]
        ring
    · refine ⟨1, one_pos, fun ε _ => ?_⟩
      simp only [pk241, hD, mul_zero, add_zero]
      ring
  · refine ⟨1, one_pos, fun ε _ => ?_⟩
    simp only [pk241, pick_pos hb]
    ring

/-- **Second-difference core.** If `2|ε|` is the sum of the second differences of two gated
far-field terms near `0`, and the second one never kinks, then the first one is open
(`βn = 0`) at a kink (`gn = 0`, `Dn ≠ 0`). -/
lemma sd_core241 {dn dc gn Dn gc Dc βn βc δ : ℝ} (hδ : 0 < δ) (hc : βc = 0 → gc ≠ 0 ∨ Dc = 0)
    (h : ∀ ε, |ε| < δ → 2 * |ε| =
      dn * (pk241 βn gn Dn ε + pk241 βn gn Dn (-ε) - 2 * pk241 βn gn Dn 0) +
      dc * (pk241 βc gc Dc ε + pk241 βc gc Dc (-ε) - 2 * pk241 βc gc Dc 0)) :
    βn = 0 ∧ gn = 0 ∧ Dn ≠ 0 := by
  obtain ⟨δc, hδc, hC⟩ := pk_sd_near βc gc Dc hc
  by_contra hne
  have hn : βn = 0 → gn ≠ 0 ∨ Dn = 0 := by
    intro hb
    by_contra h'
    push_neg at h'
    exact hne ⟨hb, h'.1, h'.2⟩
  obtain ⟨δn, hδn, hN⟩ := pk_sd_near βn gn Dn hn
  have hm : 0 < min δ (min δc δn) := lt_min hδ (lt_min hδc hδn)
  have hpos : 0 < min δ (min δc δn) / 2 := half_pos hm
  have hlt : min δ (min δc δn) / 2 < min δ (min δc δn) := half_lt_self hm
  have habs : |min δ (min δc δn) / 2| = min δ (min δc δn) / 2 := abs_of_pos hpos
  have h1 : |min δ (min δc δn) / 2| < δ := by
    rw [habs]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : |min δ (min δc δn) / 2| < δc := by
    rw [habs]
    exact lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3 : |min δ (min δc δn) / 2| < δn := by
    rw [habs]
    exact lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
  have e := h _ h1
  rw [hC _ h2, hN _ h3, habs] at e
  linarith

/-! ## The test line on a tie wall -/

/-- A point of `ℝ⁴` with prescribed coordinates at four distinct indices. -/
def starPt (z z' v1 _v2 : Fin 4) (A B C D : ℝ) : Point 4 :=
  fun i => if i = z then A else if i = z' then B else if i = v1 then C else D

section StarPt

variable {z z' v1 v2 : Fin 4} {A B C D : ℝ}

lemma starPt_z : starPt z z' v1 v2 A B C D z = A := by
  unfold starPt
  rw [if_pos rfl]

lemma starPt_z' (hzz' : z ≠ z') : starPt z z' v1 v2 A B C D z' = B := by
  unfold starPt
  rw [if_neg hzz'.symm, if_pos rfl]

lemma starPt_v1 (hzv1 : z ≠ v1) (hz'v1 : z' ≠ v1) : starPt z z' v1 v2 A B C D v1 = C := by
  unfold starPt
  rw [if_neg hzv1.symm, if_neg hz'v1.symm, if_pos rfl]

lemma starPt_v2 (hzv2 : z ≠ v2) (hz'v2 : z' ≠ v2) (hv12 : v1 ≠ v2) :
    starPt z z' v1 v2 A B C D v2 = D := by
  unfold starPt
  rw [if_neg hzv2.symm, if_neg hz'v2.symm, if_neg hv12.symm]

lemma starPt_le {M : ℝ} (hA : A ≤ M) (hB : B ≤ M) (hC : C ≤ M) (hD : D ≤ M) :
    ∀ i, starPt z z' v1 v2 A B C D i ≤ M := by
  intro i
  unfold starPt
  split_ifs
  · exact hA
  · exact hB
  · exact hC
  · exact hD

end StarPt

/-- On the line `y(ε) = (z: -a, z': ε, v1: -ε, v2: -b)` the maximum is `|ε|`. -/
lemma max_starPt {z z' v1 v2 : Fin 4} (hzz' : z ≠ z') (hzv1 : z ≠ v1) (hz'v1 : z' ≠ v1)
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Maximum 4 (starPt z z' v1 v2 (-a) ε (-ε) (-b)) = |ε| := by
  have h1 := abs_le.1 (le_refl |ε|)
  have hle : ∀ i, starPt z z' v1 v2 (-a) ε (-ε) (-b) i ≤ |ε| :=
    starPt_le (by linarith) h1.2 (by linarith) (by linarith)
  rcases le_total 0 ε with h | h
  · exact Maximum_eq_of _ _ z' (by rw [starPt_z' hzz', abs_of_nonneg h]) hle
  · exact Maximum_eq_of _ _ v1 (by rw [starPt_v1 hzv1 hz'v1, abs_of_nonpos h]) hle

/-- The value of `Gm_k` at `y(0)` (with the negative-sum row `N`). -/
noncomputable def gLine (nt : ZNet 4 7 3) (z v1 v2 : Fin 4) (j1 j2 j3 j4 N : Fin 7) (a b : ℝ)
    (k : Fin 3) : ℝ :=
  nt.W k N * (-(a * nt.A N z) - b * nt.A N v2) + nt.W k j1 * a * relu (-nt.A j1 z) +
    nt.W k j2 * b * relu (nt.A j2 v1) + nt.W k j3 * a * relu (-nt.A j3 z) +
    nt.W k j4 * relu (nt.A j4 z * (b - a))

/-- The slope of `Gm_k` along `y(ε)` near `ε = 0`. -/
noncomputable def dLine (nt : ZNet 4 7 3) (z z' v1 : Fin 4) (j1 j2 j3 N : Fin 7) (k : Fin 3) :
    ℝ :=
  nt.W k N * (nt.A N z' - nt.A N v1) + nt.W k j1 * relu (-nt.A j1 z) -
    nt.W k j2 * relu (nt.A j2 v1) - nt.W k j3 * relu (-nt.A j3 z)

/-- **`Gm_k` is affine along the test line** for `|ε| < min a b`. -/
lemma gm_line241 {nt : ZNet 4 7 3} {z z' v1 v2 : Fin 4} (hzz' : z ≠ z') (hzv1 : z ≠ v1)
    (hzv2 : z ≠ v2) (hz'v1 : z' ≠ v1) (hz'v2 : z' ≠ v2) (hv12 : v1 ≠ v2)
    {j1 j2 j3 j4 N : Fin 7} (hj1 : RootRow nt z z' j1) (hj2 : RootRow nt v1 v2 j2)
    (hj3 : RootRow nt z v1 j3) (hj4 : RootRow nt z v2 j4) {k : Fin 3}
    (hGm : ∀ x, Gm nt k x = nt.W k N * lin (nt.A N) x + nt.W k j1 * relu (lin (nt.A j1) x) +
      nt.W k j2 * relu (lin (nt.A j2) x) + nt.W k j3 * relu (lin (nt.A j3) x) +
      nt.W k j4 * relu (lin (nt.A j4) x))
    {a b ε : ℝ} (hε : |ε| < min a b) :
    Gm nt k (starPt z z' v1 v2 (-a) ε (-ε) (-b)) =
      gLine nt z v1 v2 j1 j2 j3 j4 N a b k + ε * dLine nt z z' v1 j1 j2 j3 N k := by
  have ha := abs_lt.1 (lt_of_lt_of_le hε (min_le_left a b))
  have hb := abs_lt.1 (lt_of_lt_of_le hε (min_le_right a b))
  have eN : lin (nt.A N) (starPt z z' v1 v2 (-a) ε (-ε) (-b)) =
      -(a * nt.A N z) + ε * nt.A N z' - ε * nt.A N v1 - b * nt.A N v2 := by
    unfold lin
    rw [sum4 z z' v1 v2 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12]
    simp only [starPt_z, starPt_z' hzz', starPt_v1 hzv1 hz'v1, starPt_v2 hzv2 hz'v2 hv12]
    ring
  rw [hGm, eN, lin_rootRow hzz' hj1, lin_rootRow hv12 hj2, lin_rootRow hzv1 hj3,
    lin_rootRow hzv2 hj4]
  simp only [starPt_z, starPt_z' hzz', starPt_v1 hzv1 hz'v1, starPt_v2 hzv2 hz'v2 hv12]
  rw [show nt.A j1 z * (-a - ε) = (a + ε) * (-nt.A j1 z) by ring,
    relu_mul_pos (show (0 : ℝ) < a + ε by linarith),
    show nt.A j2 v1 * (-ε - -b) = (b - ε) * nt.A j2 v1 by ring,
    relu_mul_pos (show (0 : ℝ) < b - ε by linarith),
    show nt.A j3 z * (-a - -ε) = (a - ε) * (-nt.A j3 z) by ring,
    relu_mul_pos (show (0 : ℝ) < a - ε by linarith),
    show nt.A j4 z * (-a - -b) = nt.A j4 z * (b - a) by ring]
  unfold gLine dLine
  ring

/-- **`c` never kinks on the test line**: with `d_c W_1 |κ1| = e = -d_c W_2 |κ2|`, the value
`a W_1 σ(-κ1) + b W_2 σ(κ2)` is nonzero or the slope `W_1 σ(-κ1) - W_2 σ(κ2)` is zero. -/
lemma c_tent241 {dc W1 W2 κ1 κ2 e a b : ℝ} (hκ1 : κ1 ≠ 0) (hκ2 : κ2 ≠ 0) (he : e ≠ 0)
    (h1 : dc * (W1 * |κ1|) = e) (h2 : dc * (W2 * |κ2|) = -e) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    W1 * a * relu (-κ1) + W2 * b * relu κ2 ≠ 0 ∨ W1 * relu (-κ1) - W2 * relu κ2 = 0 := by
  rcases lt_or_gt_of_ne hκ1 with k1 | k1 <;> rcases lt_or_gt_of_ne hκ2 with k2 | k2
  · left
    rw [relu_of_nonneg (by linarith : (0 : ℝ) ≤ -κ1), relu_of_nonpos k2.le]
    rw [abs_of_neg k1] at h1
    have key : dc * (W1 * a * -κ1 + W2 * b * 0) = a * e := by linear_combination a * h1
    intro h0
    rw [h0, mul_zero] at key
    exact mul_ne_zero ha.ne' he key.symm
  · left
    rw [relu_of_nonneg (by linarith : (0 : ℝ) ≤ -κ1), relu_of_nonneg k2.le]
    rw [abs_of_neg k1] at h1
    rw [abs_of_pos k2] at h2
    have key : dc * (W1 * a * -κ1 + W2 * b * κ2) = (a - b) * e := by
      linear_combination a * h1 + b * h2
    intro h0
    rw [h0, mul_zero] at key
    exact mul_ne_zero (sub_ne_zero.2 hab) he key.symm
  · right
    rw [relu_of_nonpos (by linarith : -κ1 ≤ 0), relu_of_nonpos k2.le]
    ring
  · left
    rw [relu_of_nonpos (by linarith : -κ1 ≤ 0), relu_of_nonneg k2.le]
    rw [abs_of_pos k2] at h2
    have key : dc * (W1 * a * 0 + W2 * b * κ2) = -(b * e) := by linear_combination b * h2
    intro h0
    rw [h0, mul_zero] at key
    exact (neg_ne_zero.2 (mul_ne_zero hb.ne' he)) key.symm

/-- **Four values of `(a, b)`** determine a function `P a + Q b + W σ(β (b - a))` that vanishes:
`W = P = Q = 0` when `β ≠ 0`. -/
lemma four_pts241 {P Q W β : ℝ} (hβ : β ≠ 0)
    (h12 : P * 1 + Q * 2 + W * relu (β * (2 - 1)) = 0)
    (h13 : P * 1 + Q * 3 + W * relu (β * (3 - 1)) = 0)
    (h21 : P * 2 + Q * 1 + W * relu (β * (1 - 2)) = 0)
    (h31 : P * 3 + Q * 1 + W * relu (β * (1 - 3)) = 0) : W = 0 ∧ P = 0 ∧ Q = 0 := by
  have r1 : relu (β * (2 - 1)) = relu β := by
    rw [show β * (2 - 1) = β by ring]
  have r2 : relu (β * (3 - 1)) = 2 * relu β := by
    rw [show β * (3 - 1) = 2 * β by ring, relu_mul_pos two_pos]
  have r3 : relu (β * (1 - 2)) = relu (-β) := by
    rw [show β * (1 - 2) = -β by ring]
  have r4 : relu (β * (1 - 3)) = 2 * relu (-β) := by
    rw [show β * (1 - 3) = 2 * (-β) by ring, relu_mul_pos two_pos]
  rw [r1] at h12
  rw [r2] at h13
  rw [r3] at h21
  rw [r4] at h31
  have hpos : 0 < relu β + relu (-β) := by
    rw [relu_pm241]
    exact abs_pos.2 hβ
  have hW : W * (relu β + relu (-β)) = 0 := by
    linear_combination 2 * h13 - 3 * h12 + h31 - h21
  have hW0 : W = 0 := (mul_eq_zero.1 hW).resolve_right hpos.ne'
  rw [hW0, zero_mul, add_zero] at h12 h13 h21 h31
  refine ⟨hW0, ?_, ?_⟩ <;> linarith

/-! ## One tie wall -/

/-- **One tie wall.** With the five-row form of `Gm` (star rows plus the negative-sum row `N`),
the `-∞` identity on the line `y(ε)` through the tie wall `x_z' = x_v1 > x_z, x_v2` forces the
neuron `n` to be gated (`β_n = 0`), to vanish at `y(0)` and to have nonzero slope there. -/
theorem wall_core241 {nt : ZNet 4 7 3} (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hTm : 0 < nt.negIn.Tp m)
    {z z' v1 v2 : Fin 4} (hzz' : z ≠ z') (hzv1 : z ≠ v1) (hzv2 : z ≠ v2) (hz'v1 : z' ≠ v1)
    (hz'v2 : z' ≠ v2) (hv12 : v1 ≠ v2)
    {j1 j2 j3 j4 N : Fin 7} (hj1 : RootRow nt z z' j1) (hj2 : RootRow nt v1 v2 j2)
    (hj3 : RootRow nt z v1 j3) (hj4 : RootRow nt z v2 j4)
    (hGm : ∀ k x, Gm nt k x = nt.W k N * lin (nt.A N) x + nt.W k j1 * relu (lin (nt.A j1) x) +
      nt.W k j2 * relu (lin (nt.A j2) x) + nt.W k j3 * relu (lin (nt.A j3) x) +
      nt.W k j4 * relu (lin (nt.A j4) x))
    (hβ : ∀ k, nt.negIn.Tp k = 0 → nt.W k N = 0)
    (hc3 : nt.W c j3 = 0) (hc4 : nt.W c j4 = 0) {e : ℝ} (he : e ≠ 0)
    (hc1 : nt.d c * (nt.W c j1 * |nt.A j1 z|) = e)
    (hc2 : nt.d c * (nt.W c j2 * |nt.A j2 v1|) = -e)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    nt.negIn.Tp n = 0 ∧
      (nt.W n j1 * relu (-nt.A j1 z) + nt.W n j3 * relu (-nt.A j3 z)) * a +
        nt.W n j2 * relu (nt.A j2 v1) * b + nt.W n j4 * relu (nt.A j4 z * (b - a)) = 0 ∧
      nt.W n j1 * relu (-nt.A j1 z) - nt.W n j2 * relu (nt.A j2 v1) -
        nt.W n j3 * relu (-nt.A j3 z) ≠ 0 := by
  have hline : ∀ k ε, |ε| < min a b → Gm nt k (starPt z z' v1 v2 (-a) ε (-ε) (-b)) =
      gLine nt z v1 v2 j1 j2 j3 j4 N a b k + ε * dLine nt z z' v1 j1 j2 j3 N k :=
    fun k ε hε => gm_line241 hzz' hzv1 hzv2 hz'v1 hz'v2 hv12 hj1 hj2 hj3 hj4 (hGm k) hε
  have hid : ∀ ε, |ε| < min a b → |ε| =
      nt.d n * pk241 (nt.negIn.Tp n) (gLine nt z v1 v2 j1 j2 j3 j4 N a b n)
        (dLine nt z z' v1 j1 j2 j3 N n) ε +
      nt.d m * (gLine nt z v1 v2 j1 j2 j3 j4 N a b m + ε * dLine nt z z' v1 j1 j2 j3 N m) +
      nt.d c * pk241 (nt.negIn.Tp c) (gLine nt z v1 v2 j1 j2 j3 j4 N a b c)
        (dLine nt z z' v1 j1 j2 j3 N c) ε := by
    intro ε hε
    have e := max_eq_minus nt h hnm hnc hmc hTm (starPt z z' v1 v2 (-a) ε (-ε) (-b))
    rw [max_starPt hzz' hzv1 hz'v1 ha hb, hline n ε hε, hline m ε hε, hline c ε hε] at e
    exact e
  have hc : nt.negIn.Tp c = 0 → gLine nt z v1 v2 j1 j2 j3 j4 N a b c ≠ 0 ∨
      dLine nt z z' v1 j1 j2 j3 N c = 0 := by
    intro hb0
    have hWN := hβ c hb0
    have eg : gLine nt z v1 v2 j1 j2 j3 j4 N a b c =
        nt.W c j1 * a * relu (-nt.A j1 z) + nt.W c j2 * b * relu (nt.A j2 v1) := by
      unfold gLine
      rw [hWN, hc3, hc4]
      ring
    have ed : dLine nt z z' v1 j1 j2 j3 N c =
        nt.W c j1 * relu (-nt.A j1 z) - nt.W c j2 * relu (nt.A j2 v1) := by
      unfold dLine
      rw [hWN, hc3]
      ring
    rw [eg, ed]
    exact c_tent241 hj1.2.1 hj2.2.1 he hc1 hc2 ha hb hab
  have hsdh : ∀ ε, |ε| < min a b → 2 * |ε| =
      nt.d n * (pk241 (nt.negIn.Tp n) (gLine nt z v1 v2 j1 j2 j3 j4 N a b n)
          (dLine nt z z' v1 j1 j2 j3 N n) ε +
        pk241 (nt.negIn.Tp n) (gLine nt z v1 v2 j1 j2 j3 j4 N a b n)
          (dLine nt z z' v1 j1 j2 j3 N n) (-ε) -
        2 * pk241 (nt.negIn.Tp n) (gLine nt z v1 v2 j1 j2 j3 j4 N a b n)
          (dLine nt z z' v1 j1 j2 j3 N n) 0) +
      nt.d c * (pk241 (nt.negIn.Tp c) (gLine nt z v1 v2 j1 j2 j3 j4 N a b c)
          (dLine nt z z' v1 j1 j2 j3 N c) ε +
        pk241 (nt.negIn.Tp c) (gLine nt z v1 v2 j1 j2 j3 j4 N a b c)
          (dLine nt z z' v1 j1 j2 j3 N c) (-ε) -
        2 * pk241 (nt.negIn.Tp c) (gLine nt z v1 v2 j1 j2 j3 j4 N a b c)
          (dLine nt z z' v1 j1 j2 j3 N c) 0) := by
    intro ε hε
    have e1 := hid ε hε
    have e2 := hid (-ε) (by rwa [abs_neg])
    have e0 := hid 0 (by rw [abs_zero]; exact lt_min ha hb)
    rw [abs_neg] at e2
    rw [abs_zero] at e0
    linear_combination e1 + e2 - 2 * e0
  have hsd := sd_core241 (lt_min ha hb) hc hsdh
  obtain ⟨hβn, hg, hD⟩ := hsd
  have hWN := hβ n hβn
  refine ⟨hβn, ?_, ?_⟩
  · unfold gLine at hg
    rw [hWN] at hg
    linear_combination hg
  · unfold dLine at hD
    rw [hWN] at hD
    intro h0
    apply hD
    linear_combination h0

/-! ## Assembly -/

/-- A sum over `Fin 7` supported on five rows. -/
lemma sum_five241 {f : Fin 7 → ℝ} {a b c d e : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) (hf : ∀ j, j ≠ a → j ≠ b → j ≠ c → j ≠ d → j ≠ e → f j = 0) :
    ∑ j, f j = f a + f b + f c + f d + f e := by
  have h := Finset.sum_subset (Finset.subset_univ ({a, b, c, d, e} : Finset (Fin 7))) (f := f)
    (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2)
  rw [← h, Finset.sum_insert (by simp [hab, hac, had, hae]),
    Finset.sum_insert (by simp [hbc, hbd, hbe]), Finset.sum_insert (by simp [hcd, hce]),
    Finset.sum_pair hde]
  ring

/-- The two nonzero coordinates of a root row are opposite. -/
lemma rootRow_neg241 {nt : ZNet 4 7 3} {a b : Fin 4} {j : Fin 7} (hab : a ≠ b)
    (hj : RootRow nt a b j) : nt.A j b = -nt.A j a := by
  have e := lin_rootRow hab hj (unitVec b)
  rw [lin_unitVec] at e
  have h1 : (unitVec b : Point 4) a = 0 := by simp [unitVec, hab]
  have h2 : (unitVec b : Point 4) b = 1 := by simp [unitVec]
  rw [h1, h2] at e
  linarith

/-- **Star roots do not occur in the stratum `(2,4,1)`.** A role tuple with four zero-sum rows,
star roots at `z` and exactly two positive-sum rows is impossible. -/
theorem star241_false (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧
      ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1)
    (hP : (Finset.univ.filter fun j => 0 < net.val.toZ.s j).card = 2) : False := by
  have hR' := hR
  obtain ⟨hnm, hnc, hmc, -, -, hTm, -, -, hdc, -, hpq, hpr, hps, hqr, hqs, hrs, hcomp, -⟩ := hR'
  have hd : z ≠ z' ∧ z ≠ w1 ∧ z ≠ w2 ∧ z' ≠ w1 ∧ z' ≠ w2 ∧ w1 ≠ w2 := by
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
    · exact ⟨hrs, hpr.symm, hqr.symm, hps.symm, hqs.symm, hpq⟩
  obtain ⟨hzz', hzw1, hzw2, hz'w1, hz'w2, hw12⟩ := hd
  -- the four zero-sum rows
  obtain ⟨j1, j2, hj1, hj2⟩ : ∃ j1 j2, RootRow net.val.toZ z z' j1 ∧
      RootRow net.val.toZ w1 w2 j2 := by
    obtain ⟨j1, j2, hj1, hj2⟩ := frame_roots hR
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4]
    · exact ⟨j1, j2, hj1, hj2⟩
    · exact ⟨j2, j1, hj2, hj1⟩
  obtain ⟨j3, hj3⟩ := rootRow_of_not_freePair hzw1 hzz' hzw2 hz'w1.symm hw12 hz'w2 hst.1
  obtain ⟨j4, hj4⟩ := rootRow_of_not_freePair hzw2 hzz' hzw1 hz'w2.symm hw12.symm hz'w1 hst.2
  have hz' : (Finset.univ.filter fun j => net.val.toZ.s j = 0).card = 4 := hz
  have h12 : j1 ≠ j2 := hj1.ne hj2 w1 hzw1.symm hz'w1.symm (Or.inl rfl)
  have h13 : j1 ≠ j3 := hj1.ne hj3 w1 hzw1.symm hz'w1.symm (Or.inr rfl)
  have h14 : j1 ≠ j4 := hj1.ne hj4 w2 hzw2.symm hz'w2.symm (Or.inr rfl)
  have h23 : j2 ≠ j3 := hj2.ne hj3 z hzw1 hzw2 (Or.inl rfl)
  have h24 : j2 ≠ j4 := hj2.ne hj4 z hzw1 hzw2 (Or.inl rfl)
  have h34 : j3 ≠ j4 := hj3.ne hj4 w2 hzw2.symm hw12.symm (Or.inr rfl)
  have hzero : ∀ j, net.val.toZ.s j = 0 → j = j1 ∨ j = j2 ∨ j = j3 ∨ j = j4 := by
    intro j hj
    by_contra hne
    push_neg at hne
    have h5 := five_le_card hj1.1 hj2.1 hj3.1 hj4.1 hj h12 h13 h14 hne.1.symm h23 h24
      hne.2.1.symm h34 hne.2.2.1.symm hne.2.2.2.symm
    rw [hz'] at h5
    norm_num at h5
  -- the unique negative-sum row
  obtain ⟨N, hNset⟩ : ∃ N, (Finset.univ.filter fun j : Fin 7 => net.val.toZ.s j < 0) = {N} := by
    rcases z4_strata net hz with ⟨hp, -⟩ | ⟨-, hn⟩
    · have hP' : (Finset.univ.filter fun j : Fin 7 => 0 < ∑ i, net.val.W₁ j i).card = 2 := hP
      rw [hp] at hP'
      norm_num at hP'
    · exact Finset.card_eq_one.1 hn
  have hNneg : net.val.toZ.s N < 0 := by
    have hmem : N ∈ Finset.univ.filter fun j : Fin 7 => net.val.toZ.s j < 0 := by
      rw [hNset]
      exact Finset.mem_singleton_self N
    exact (Finset.mem_filter.1 hmem).2
  have honlyN : ∀ j, net.val.toZ.s j < 0 → j = N := by
    intro j hj
    have hmem : j ∈ Finset.univ.filter fun j : Fin 7 => net.val.toZ.s j < 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    rw [hNset] at hmem
    exact Finset.mem_singleton.1 hmem
  have hN1 : N ≠ j1 := fun h' => by rw [h', hj1.1] at hNneg; exact lt_irrefl _ hNneg
  have hN2 : N ≠ j2 := fun h' => by rw [h', hj2.1] at hNneg; exact lt_irrefl _ hNneg
  have hN3 : N ≠ j3 := fun h' => by rw [h', hj3.1] at hNneg; exact lt_irrefl _ hNneg
  have hN4 : N ≠ j4 := fun h' => by rw [h', hj4.1] at hNneg; exact lt_irrefl _ hNneg
  -- the `-∞` intercepts: the four star hinges and the linear term of `N`
  have hGm : ∀ k x, Gm net.val.toZ k x = net.val.toZ.W k N * lin (net.val.toZ.A N) x +
      net.val.toZ.W k j1 * relu (lin (net.val.toZ.A j1) x) +
      net.val.toZ.W k j2 * relu (lin (net.val.toZ.A j2) x) +
      net.val.toZ.W k j3 * relu (lin (net.val.toZ.A j3) x) +
      net.val.toZ.W k j4 * relu (lin (net.val.toZ.A j4) x) := by
    intro k x
    rw [Gm_eq, sum_five241 hN1 hN2 hN3 hN4 h12 h13 h14 h23 h24 h34]
    · rw [pick_pos (neg_pos.2 hNneg), pick_zero (neg_eq_zero.2 hj1.1),
        pick_zero (neg_eq_zero.2 hj2.1), pick_zero (neg_eq_zero.2 hj3.1),
        pick_zero (neg_eq_zero.2 hj4.1)]
    · intro j hjN hj1' hj2' hj3' hj4'
      have hs0 : net.val.toZ.s j ≠ 0 := by
        intro h0
        rcases hzero j h0 with h | h | h | h
        · exact hj1' h
        · exact hj2' h
        · exact hj3' h
        · exact hj4' h
      have hsn : ¬ net.val.toZ.s j < 0 := fun h' => hjN (honlyN j h')
      have hsp : 0 < net.val.toZ.s j := lt_of_le_of_ne (not_lt.1 hsn) (Ne.symm hs0)
      rw [pick_neg (neg_neg_of_pos hsp), mul_zero]
  -- `β_k = W_kN |s_N|`
  have hβ : ∀ k, net.val.toZ.negIn.Tp k = 0 → net.val.toZ.W k N = 0 := by
    intro k hk
    have hT : net.val.toZ.negIn.Tp k = net.val.toZ.W k N * (-net.val.toZ.s N) := by
      unfold ZNet.Tp
      rw [Finset.sum_eq_single N]
      · rw [ZNet.negIn_s, pick_pos (neg_pos.2 hNneg)]
        rfl
      · intro j _ hjN
        rw [ZNet.negIn_s]
        have hsn : ¬ net.val.toZ.s j < 0 := fun h' => hjN (honlyN j h')
        rcases (not_lt.1 hsn).lt_or_eq with h' | h'
        · rw [pick_neg (neg_neg_of_pos h'), mul_zero]
        · rw [pick_zero (show -net.val.toZ.s j = 0 by rw [← h', neg_zero]), mul_zero]
      · intro h'
        exact absurd (Finset.mem_univ N) h'
    rw [hT] at hk
    exact (mul_eq_zero.1 hk).resolve_right (neg_ne_zero.2 hNneg.ne)
  -- the comparator in star coordinates
  obtain ⟨e, he, hcomp'⟩ : ∃ e : ℝ, e ≠ 0 ∧ ∀ x : Point 4,
      net.val.w₃ c * net.val.toZ.Gp c x = e * (max (x z) (x z') - max (x w1) (x w2)) := by
    rcases hzz with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine ⟨1, one_ne_zero, fun x => ?_⟩
      rw [hcomp x, h1, h2, h3, h4, one_mul]
    · refine ⟨-1, by norm_num, fun x => ?_⟩
      rw [hcomp x, h1, h2, h3, h4]
      ring
  -- the even part of `Gp_c` is the hinge sum of the absolute values
  have hev : ∀ x, net.val.toZ.Gp c x + net.val.toZ.Gp c (-x) =
      net.val.toZ.W c j1 * |lin (net.val.toZ.A j1) x| +
      net.val.toZ.W c j2 * |lin (net.val.toZ.A j2) x| +
      net.val.toZ.W c j3 * |lin (net.val.toZ.A j3) x| +
      net.val.toZ.W c j4 * |lin (net.val.toZ.A j4) x| := by
    intro x
    unfold ZNet.Gp
    rw [← Finset.sum_add_distrib, sum_four142 h12 h13 h14 h23 h24 h34]
    · simp only [pick_zero hj1.1, pick_zero hj2.1, pick_zero hj3.1, pick_zero hj4.1,
        lin_neg_right]
      rw [← relu_pm241 (lin (net.val.toZ.A j1) x), ← relu_pm241 (lin (net.val.toZ.A j2) x),
        ← relu_pm241 (lin (net.val.toZ.A j3) x), ← relu_pm241 (lin (net.val.toZ.A j4) x)]
      ring
    · intro j hj1' hj2' hj3' hj4'
      have hs0 : net.val.toZ.s j ≠ 0 := by
        intro h0
        rcases hzero j h0 with h | h | h | h
        · exact hj1' h
        · exact hj2' h
        · exact hj3' h
        · exact hj4' h
      rcases lt_or_gt_of_ne hs0 with h' | h'
      · rw [pick_neg h', pick_neg h']
        ring
      · rw [pick_pos h', pick_pos h', lin_neg_right]
        ring
  have key : ∀ A B C D : ℝ, net.val.w₃ c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z * (A - B)| +
      net.val.toZ.W c j2 * |net.val.toZ.A j2 w1 * (C - D)| +
      net.val.toZ.W c j3 * |net.val.toZ.A j3 z * (A - C)| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z * (A - D)|) =
      e * (max A B - max C D) + e * (max (-A) (-B) - max (-C) (-D)) := by
    intro A B C D
    have k1 := hcomp' (starPt z z' w1 w2 A B C D)
    have k2 := hcomp' (-(starPt z z' w1 w2 A B C D))
    have k3 := hev (starPt z z' w1 w2 A B C D)
    rw [lin_rootRow hzz' hj1, lin_rootRow hw12 hj2, lin_rootRow hzw1 hj3,
      lin_rootRow hzw2 hj4] at k3
    simp only [Pi.neg_apply, starPt_z, starPt_z' hzz', starPt_v1 hzw1 hz'w1,
      starPt_v2 hzw2 hz'w2 hw12] at k1 k2 k3
    rw [← k3]
    linear_combination k1 + k2
  have hm01 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have hm10 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have hm_10 : max (-1 : ℝ) 0 = 0 := max_eq_right (by norm_num)
  have hm0_1 : max (0 : ℝ) (-1) = 0 := max_eq_left (by norm_num)
  have E1 : net.val.w₃ c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z|) = e := by
    have h := key 0 1 0 0
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have E2 : net.val.w₃ c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1| +
      net.val.toZ.W c j3 * |net.val.toZ.A j3 z|) = -e := by
    have h := key 0 0 1 0
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have E3 : net.val.w₃ c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z|) = -e := by
    have h := key 0 0 0 1
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have E4 : net.val.w₃ c * (net.val.toZ.W c j3 * |net.val.toZ.A j3 z| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z|) = 0 := by
    have h := key 0 0 1 1
    simp only [sub_self, mul_zero, abs_zero, zero_sub, sub_zero, mul_neg, mul_one, abs_neg,
      neg_zero, max_self, hm01, hm10, hm_10, hm0_1] at h
    linear_combination h
  have hdc0 : net.val.w₃ c ≠ 0 := hdc.ne'
  have hα : 0 < |net.val.toZ.A j3 z| := abs_pos.2 hj3.2.1
  have hβ4 : 0 < |net.val.toZ.A j4 z| := abs_pos.2 hj4.2.1
  have e34 : net.val.toZ.W c j3 * |net.val.toZ.A j3 z| +
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z| = 0 :=
    (mul_eq_zero.1 E4).resolve_left hdc0
  have e3m4 : net.val.toZ.W c j3 * |net.val.toZ.A j3 z| -
      net.val.toZ.W c j4 * |net.val.toZ.A j4 z| = 0 := by
    rcases mul_eq_zero.1 (show net.val.w₃ c * (net.val.toZ.W c j3 * |net.val.toZ.A j3 z| -
        net.val.toZ.W c j4 * |net.val.toZ.A j4 z|) = 0 by linear_combination E2 - E3) with h0 | h0
    · exact absurd h0 hdc0
    · exact h0
  have hc3 : net.val.toZ.W c j3 = 0 := by
    have : net.val.toZ.W c j3 * |net.val.toZ.A j3 z| = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hα.ne'
  have hc4 : net.val.toZ.W c j4 = 0 := by
    have : net.val.toZ.W c j4 * |net.val.toZ.A j4 z| = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hβ4.ne'
  have hc1 : net.val.toZ.d c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z|) = e := by
    show net.val.w₃ c * (net.val.toZ.W c j1 * |net.val.toZ.A j1 z|) = e
    linear_combination E1
  have hc2 : net.val.toZ.d c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1|) = -e := by
    show net.val.w₃ c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w1|) = -e
    rw [hc3] at E2
    linear_combination E2
  have hc2' : net.val.toZ.d c * (net.val.toZ.W c j2 * |net.val.toZ.A j2 w2|) = -e := by
    rw [rootRow_neg241 hw12 hj2, abs_neg]
    exact hc2
  have hzn : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  -- the wall `(z', w1)`
  have W1 := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) =>
    wall_core241 hzn hnm hnc hmc hTm hzz' hzw1 hzw2 hz'w1 hz'w2 hw12 hj1 hj2 hj3 hj4 hGm hβ
      hc3 hc4 he hc1 hc2 ha hb hab
  -- the wall `(z', w2)`
  have hGm' : ∀ k x, Gm net.val.toZ k x = net.val.toZ.W k N * lin (net.val.toZ.A N) x +
      net.val.toZ.W k j1 * relu (lin (net.val.toZ.A j1) x) +
      net.val.toZ.W k j2 * relu (lin (net.val.toZ.A j2) x) +
      net.val.toZ.W k j4 * relu (lin (net.val.toZ.A j4) x) +
      net.val.toZ.W k j3 * relu (lin (net.val.toZ.A j3) x) := by
    intro k x
    rw [hGm k x]
    ring
  have W2 := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) =>
    wall_core241 hzn hnm hnc hmc hTm hzz' hzw2 hzw1 hz'w2 hz'w1 hw12.symm hj1 (rootRow_swap hj2)
      hj4 hj3 hGm' hβ hc4 hc3 he hc1 hc2' ha hb hab
  obtain ⟨-, g12, hDn⟩ := W1 1 2 one_pos two_pos (by norm_num)
  obtain ⟨-, g13, -⟩ := W1 1 3 one_pos (by norm_num) (by norm_num)
  obtain ⟨-, g21, -⟩ := W1 2 1 two_pos one_pos (by norm_num)
  obtain ⟨-, g31, -⟩ := W1 3 1 (by norm_num) one_pos (by norm_num)
  obtain ⟨-, hPa, hQa⟩ := four_pts241 hj4.2.1 g12 g13 g21 g31
  have hW3 : net.val.toZ.W n j3 ≠ 0 := by
    intro h0
    apply hDn
    rw [h0] at hPa ⊢
    linarith
  obtain ⟨-, g12', -⟩ := W2 1 2 one_pos two_pos (by norm_num)
  obtain ⟨-, g13', -⟩ := W2 1 3 one_pos (by norm_num) (by norm_num)
  obtain ⟨-, g21', -⟩ := W2 2 1 two_pos one_pos (by norm_num)
  obtain ⟨-, g31', -⟩ := W2 3 1 (by norm_num) one_pos (by norm_num)
  obtain ⟨hW3', -, -⟩ := four_pts241 hj3.2.1 g12' g13' g21' g31'
  exact hW3 hW3'

/-- **Step theorem `a6b`, stratum `(2,4,1)`** (statement as in the step text). The hypotheses are
inconsistent (`star241_false`); `hnp` and `hinv` are not used. -/
theorem star_inv241 (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧ ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1)
    (hP : (Finset.univ.filter fun j => 0 < net.val.toZ.s j).card = 2) (hinv : StarInv net c z') : CorrZero73 net c :=
  (star241_false net hR hz hzz hst hP).elim

/-- **Star roots do not occur at `z = 4`**: both strata `(1,4,2)` and `(2,4,1)` are
inconsistent. -/
theorem star_false (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧
      ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1) : False := by
  rcases z4_strata net hz with ⟨hp, -⟩ | ⟨hp, -⟩
  · exact star142_false net hR hz hzz hst hp
  · exact star241_false net hR hz hzz hst hp

/-- **No star at `z = 4`**: for a role tuple with four zero-sum rows, `Star4` fails (each of its
four disjuncts is a star of `star_false`, after `roles73_swap` and the symmetries of
`FreePair`). -/
theorem star4_false (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) :
    ¬ Star4 net.val.toZ p q r s := by
  have sw : ∀ {a b c' d' : Fin 4}, ¬ WipNormal73z2.C73.FreePair net.val.toZ a b c' d' →
      ¬ WipNormal73z2.C73.FreePair net.val.toZ b a d' c' :=
    fun h h' => h (freePair_swap12.1 (freePair_swap34.1 h'))
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact star_false net hR hz (z := p) (z' := q) (w1 := r) (w2 := s)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ⟨h1, h2⟩
  · exact star_false net (roles73_swap hR).1 hz (z := q) (z' := p) (w1 := r) (w2 := s)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ⟨h1, h2⟩
  · exact star_false net hR hz (z := r) (z' := s) (w1 := p) (w2 := q)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ⟨sw h1, sw h2⟩
  · exact star_false net (roles73_swap hR).2 hz (z := s) (z' := r) (w1 := p) (w2 := q)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ⟨sw h1, sw h2⟩

/-- **Step theorem `a6b`, combined** (statement as in the step text): `z4_strata` splits `z = 4`
into `(1,4,2)` (`star_inv142`) and `(2,4,1)` (`star_inv241`). -/
theorem star_inv (net : ExactFiber 4 7 3) {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hz : (Finset.univ.filter fun j => (∑ i, net.val.W₁ j i) = 0).card = 4) {z z' w1 w2 : Fin 4}
    (hzz : (z = p ∧ z' = q ∧ w1 = r ∧ w2 = s) ∨ (z = r ∧ z' = s ∧ w1 = p ∧ w2 = q))
    (hst : ¬ WipNormal73z2.C73.FreePair net.val.toZ z w1 z' w2 ∧ ¬ WipNormal73z2.C73.FreePair net.val.toZ z w2 z' w1)
    (hinv : StarInv net c z') : CorrZero73 net c := by
  rcases z4_strata net hz with ⟨hp, -⟩ | ⟨hp, -⟩
  · exact star_inv142 net hR hnp hz hzz hst hp hinv
  · exact star_inv241 net hR hnp hz hzz hst hp hinv

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.star241_false
#print axioms MaxCaterpillar.Fiber.WipRelay73.star_false
#print axioms MaxCaterpillar.Fiber.WipRelay73.star4_false
#print axioms MaxCaterpillar.Fiber.WipRelay73.star_inv241
#print axioms MaxCaterpillar.Fiber.WipRelay73.star_inv
