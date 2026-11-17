import research.sN.wip_counts.twogate73.Defs

/-! # twogate73 / Setup: what a genuine two-gate `+∞` end forces

Bias-free exact network `nt : ZNet 4 h₁ 3` with the roles `n` (`Tp n > 0`), `m` (`d m < 0`),
`c` (`Tp c = 0`, `d c > 0`) and a two-gate `+∞` end `Tp m = 0`, so that
`max = d_n Gp_n + d_m σ(Gp_m) + d_c σ(Gp_c)` (far-field identity).

* `Gp_add_diag`, `Gp_smul`, `Gp_zero` : the far-field intercept is translation covariant and
  positively homogeneous.
* `gate_zero_closed_wedge` : (port of the archived `wedge_zero`, via
  `normal73z2/arch/FarField.lean` `gate_zero_wedge`) for a free pair `{a,b}` the intercept
  `Gp_c` vanishes on the whole closed wedge `x_a = x_b ≥ x_c', x_d'`.
* `wall_model` : at a point `y` of the open wall `y_a = y_b > y_c', y_d'` at which no
  zero-sum first row vanishes, the one-sided directional derivatives of the far-field
  identity give the exact positively homogeneous model
  `v_b + σ(v_a - v_b) = d_n S_n·v + d_m ρ(Gp_m(y), S_m·v) + d_c ρ(Gp_c(y), S_c·v)`
  for every direction `v` (`S_k = gpSlope`, `ρ = rstep` the one-sided slope of `σ`).
* `wall_locked` : at such a point `Gp_c(y) = 0`, near `y` `Gp_c = k (x_a - x_b)`, and either
  `Gp_m(y) ≠ 0` and `d_c |k| = 1`, or near `y` `Gp_m = k' (x_a - x_b)` and
  `d_c |k| + d_m |k'| = 1` (the locked form when `k' ≠ 0`; with `d_c = 1`, `d_m = -1` it is
  `|k| = 1 + |k'|`).
* `twoGate_setup` : the package for `net : ExactFiber 4 7 3` with `¬ OneGateEnd net`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (pick_pos pick_zero pick_neg)

variable {h₁ : ℕ}

/-! ## Translation and homogeneity of the far field -/

lemma Gp_add_diag (nt : ZNet 4 h₁ 3) (k : Fin 3) (x : Point 4) (t : ℝ) :
    nt.Gp k (x + diag t) = nt.Gp k x + t * nt.Tp k := by
  unfold ZNet.Gp ZNet.Tp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nt.lin_add_diag]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · simp only [pick_neg hs]
    ring
  · simp only [pick_zero hs]
    simp only [hs, mul_zero, add_zero]
  · simp only [pick_pos hs]
    ring

lemma Gp_smul (nt : ZNet 4 h₁ 3) (k : Fin 3) {t : ℝ} (ht : 0 ≤ t) (x : Point 4) :
    nt.Gp k (t • x) = t * nt.Gp k x := by
  unfold ZNet.Gp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_smul_right]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · simp only [pick_neg hs]
    ring
  · simp only [pick_zero hs]
    rw [WipPP73.rmn ht]
    ring
  · simp only [pick_pos hs]
    ring

lemma Gp_zero (nt : ZNet 4 h₁ 3) (k : Fin 3) : nt.Gp k 0 = 0 := by
  have := Gp_smul nt k (le_refl (0 : ℝ)) 0
  rw [zero_smul, zero_mul] at this
  exact this

/-! ## The closed free wedge (port of `wedge_zero`) -/

lemma wpt_scale (y : Point 4) {a b c' d' : Fin 4} (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d')
    (ha : y a = 0) (hb : y b = 0) (hd : y d' ≠ 0) :
    y = (-y d') • WipNormal73z2.R1S73.wpt c' d' (y c' / y d') := by
  have e : y d' * (y c' / y d') = y c' := by
    field_simp
    ring
  funext i
  show y i = (-y d') * ((-(y c' / y d')) * (unitVec c' : Point 4) i +
    (-1) * (unitVec d' : Point 4) i)
  rw [unitVec_apply, unitVec_apply]
  rcases hcov i with rfl | rfl | rfl | rfl
  · rw [if_neg hac, if_neg had, ha]
    ring
  · rw [if_neg hbc, if_neg hbd, hb]
    ring
  · rw [if_pos rfl, if_neg hcd]
    linear_combination -e
  · rw [if_neg hcd.symm, if_pos rfl]
    ring

/-- **`Gp_c` vanishes on the closed wedge of a free pair.** -/
theorem gate_zero_closed_wedge (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x)
    {c : Fin 3} (hTc : nt.Tp c = 0) (hk0 : ∀ k, k ≠ c → nt.Tp k = 0 → nt.d k ≤ 0)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : FreePair nt a b c' d')
    (x : Point 4) (hx : x a = x b) (hxc : x c' ≤ x a) (hxd : x d' ≤ x a) :
    nt.Gp c x = 0 := by
  have hcov := WipNormal73z2.R1S73.cover4 a b c' d' hab hac had hbc hbd hcd
  have hcov' := WipNormal73z2.R1S73.cover4 a b d' c' hab had hac hbd hbc hcd.symm
  have hfree' : FreePair nt a b d' c' := fun j hs h1 h2 => hfree j hs h2 h1
  have hr := WipNormal73z2.R1S73.rest_plus nt h
  have hW := WipNormal73z2.R1S73.gate_zero_wedge nt 1 (by norm_num) hr a b c' d' hab hac had
    hbc hbd hcd hcov hfree c hk0
  have hW' := WipNormal73z2.R1S73.gate_zero_wedge nt 1 (by norm_num) hr a b d' c' hab had hac
    hbd hbc hcd.symm hcov' hfree' c hk0
  have key : ∀ y : Point 4, y a = 0 → y b = 0 → y c' ≤ 0 → y d' ≤ 0 → nt.Gp c y = 0 := by
    intro y ha hb hc hd
    rcases lt_or_eq_of_le hd with hd' | hd'
    · have hlam : 0 ≤ y c' / y d' := div_nonneg_of_nonpos hc hd'.le
      rw [wpt_scale y hac had hbc hbd hcd hcov ha hb hd'.ne, Gp_smul nt c (by linarith)]
      have := hW (y c' / y d') hlam
      rw [one_smul] at this
      rw [this, mul_zero]
    · rcases lt_or_eq_of_le hc with hc' | hc'
      · have hlam : 0 ≤ y d' / y c' := div_nonneg_of_nonpos hd hc'.le
        rw [wpt_scale y had hac hbd hbc hcd.symm hcov' ha hb hc'.ne, Gp_smul nt c (by linarith)]
        have := hW' (y d' / y c') hlam
        rw [one_smul] at this
        rw [this, mul_zero]
      · have e : y = 0 := by
          funext i
          rcases hcov i with rfl | rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc'
          · exact hd'
        rw [e, Gp_zero]
  have hxy : x = (fun i => x i - x a) + diag (x a) := by
    funext i
    simp only [Pi.add_apply, diag]
    ring
  rw [hxy, Gp_add_diag, hTc, mul_zero, add_zero]
  refine key _ ?_ ?_ ?_ ?_
  · show x a - x a = 0
    ring
  · show x b - x a = 0
    rw [hx]
    ring
  · show x c' - x a ≤ 0
    linarith
  · show x d' - x a ≤ 0
    linarith

/-! ## The local model at a generic wall point -/

/-- The diagonal weight of row `j` in the slope of the far field at `y`. -/
noncomputable def theta (nt : ZNet 4 h₁ 3) (y : Point 4) (j : Fin h₁) : ℝ :=
  pick (nt.s j) 1 (if 0 < lin (nt.A j) y then 1 else 0)

/-- The slope vector of the far-field intercept `Gp k` near `y`. -/
noncomputable def gpSlope (nt : ZNet 4 h₁ 3) (k : Fin 3) (y : Point 4) : Point 4 :=
  fun i => ∑ j, nt.W k j * theta nt y j * nt.A j i

lemma lin_gpSlope (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4) :
    lin (gpSlope nt k y) v = ∑ j, nt.W k j * theta nt y j * lin (nt.A j) v := by
  unfold lin gpSlope
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Near a point at which no zero-sum row vanishes, the far-field intercept is affine. -/
lemma Gp_near (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4)
    (hv : ∀ j, nt.s j = 0 → |lin (nt.A j) v| < |lin (nt.A j) y|) :
    nt.Gp k (y + v) = nt.Gp k y + lin (gpSlope nt k y) v := by
  rw [lin_gpSlope]
  unfold ZNet.Gp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right]
  unfold theta
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · simp only [pick_neg hs]
    ring
  · simp only [pick_zero hs]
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
  · simp only [pick_pos hs]
    ring

/-- The one-sided slope of `relu` at `g` in direction `s`. -/
noncomputable def rstep (g s : ℝ) : ℝ := if 0 < g then s else if g = 0 then relu s else 0

lemma relu_add_rstep {g s t : ℝ} (ht : 0 < t) (hsm : g ≠ 0 → |t * s| < |g|) :
    relu (g + t * s) = relu g + t * rstep g s := by
  unfold rstep
  rcases lt_trichotomy g 0 with hg | hg | hg
  · have h1 := hsm hg.ne
    rw [abs_of_neg hg] at h1
    have h2 := (abs_lt.1 h1).2
    rw [relu_of_nonpos (by linarith), relu_of_nonpos hg.le, if_neg (by linarith),
      if_neg hg.ne]
    ring
  · subst hg
    rw [zero_add, relu_mul_pos ht, if_neg (lt_irrefl 0), if_pos rfl]
    simp [relu]
  · have h1 := hsm hg.ne'
    rw [abs_of_pos hg] at h1
    have h2 := (abs_lt.1 h1).1
    rw [relu_of_nonneg (by linarith), relu_of_nonneg hg.le, if_pos hg]

lemma rstep_zero (s : ℝ) : rstep 0 s = relu s := by
  simp [rstep]

lemma rstep_add_neg_of_ne {g : ℝ} (hg : g ≠ 0) (s : ℝ) : rstep g s + rstep g (-s) = 0 := by
  unfold rstep
  rcases lt_or_gt_of_ne hg with h | h
  · rw [if_neg (not_lt.2 h.le), if_neg hg, if_neg (not_lt.2 h.le), if_neg hg]
    ring
  · rw [if_pos h, if_pos h]
    ring

lemma rstep_add_neg_nonneg (g s : ℝ) : 0 ≤ rstep g s + rstep g (-s) := by
  by_cases hg : g = 0
  · subst hg
    rw [rstep_zero, rstep_zero]
    exact add_nonneg (relu_nonneg _) (relu_nonneg _)
  · exact le_of_eq (rstep_add_neg_of_ne hg s).symm

/-- The maximum along a ray from a point of the open wall `y_a = y_b > y_c', y_d'`. -/
lemma max_wall_ray (a b c' d' : Fin 4)
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a) (v : Point 4) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Maximum 4 (y + t • v) = y a + t * (v b + relu (v a - v b)) := by
  filter_upwards [eventually_small (v c' - v a) (sub_pos.2 hc),
    eventually_small (v d' - v a) (sub_pos.2 hd),
    eventually_small (v c' - v b) (sub_pos.2 hc), eventually_small (v d' - v b) (sub_pos.2 hd),
    self_mem_nhdsWithin] with t h1 h2 h3 h4 ht
  have ht' : (0 : ℝ) < t := ht
  have h1' := (abs_lt.1 h1).2
  have h2' := (abs_lt.1 h2).2
  have h3' := (abs_lt.1 h3).2
  have h4' := (abs_lt.1 h4).2
  have co : ∀ i, (y + t • v) i = y i + t * v i := fun i => rfl
  rcases le_total (v a) (v b) with hv | hv
  · rw [relu_of_nonpos (sub_nonpos.2 hv), add_zero]
    have hm := mul_le_mul_of_nonneg_left hv ht'.le
    refine Maximum_eq_of _ _ b (by rw [co, hy]) (fun k => ?_)
    rw [co]
    rcases hcov k with hk | hk | hk | hk <;> rw [hk] <;>
      linarith [mul_sub t (v c') (v b), mul_sub t (v d') (v b)]
  · rw [relu_of_nonneg (sub_nonneg.2 hv), show v b + (v a - v b) = v a by ring]
    have hm := mul_le_mul_of_nonneg_left hv ht'.le
    refine Maximum_eq_of _ _ a (by rw [co]) (fun k => ?_)
    rw [co]
    rcases hcov k with hk | hk | hk | hk <;> rw [hk] <;>
      linarith [mul_sub t (v c') (v a), mul_sub t (v d') (v a)]

/-- **The local model at a generic wall point.** -/
theorem wall_model (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTn : 0 < nt.Tp n) (hTm : nt.Tp m = 0) (hTc : nt.Tp c = 0)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a)
    (hgen : ∀ j, nt.s j = 0 → lin (nt.A j) y ≠ 0) (v : Point 4) :
    v b + relu (v a - v b) = nt.d n * lin (gpSlope nt n y) v +
      nt.d m * rstep (nt.Gp m y) (lin (gpSlope nt m y) v) +
      nt.d c * rstep (nt.Gp c y) (lin (gpSlope nt c y) v) := by
  have hcov := WipNormal73z2.R1S73.cover4 a b c' d' hab hac had hbc hbd hcd
  have hF : ∀ x, Maximum 4 x = nt.d n * nt.Gp n x + nt.d m * relu (nt.Gp m x) +
      nt.d c * relu (nt.Gp c x) := by
    intro x
    rw [WipNormal73z2.R1S73.max_eq_plus nt h hnm hnc hmc hTn hTc x, pick_zero hTm]
  have hrows : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, nt.s j = 0 →
      |t * lin (nt.A j) v| < |lin (nt.A j) y| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hs : nt.s j = 0
    · exact (eventually_small _ (abs_pos.2 (hgen j hs))).mono fun t ht _ => ht
    · exact Filter.eventually_of_forall fun t h0 => absurd h0 hs
  have hsm : ∀ k : Fin 3, ∀ᶠ t in 𝓝[>] (0 : ℝ), nt.Gp k y ≠ 0 →
      |t * lin (gpSlope nt k y) v| < |nt.Gp k y| := by
    intro k
    by_cases hk : nt.Gp k y = 0
    · exact Filter.eventually_of_forall fun t h0 => absurd hk h0
    · exact (eventually_small _ (abs_pos.2 hk)).mono fun t ht _ => ht
  obtain ⟨t, ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, ht⟩ :=
    ((((hrows.and (hsm m)).and (hsm c)).and
      (max_wall_ray a b c' d' hcov y hy hc hd v)).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  have hG : ∀ k, nt.Gp k (y + t • v) = nt.Gp k y + t * lin (gpSlope nt k y) v := by
    intro k
    rw [Gp_near nt k y (t • v) (fun j hs => by rw [lin_smul_right]; exact h1 j hs),
      lin_smul_right]
  have hM0 : Maximum 4 y = y a := by
    refine Maximum_eq_of _ _ a rfl (fun k => ?_)
    rcases hcov k with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact hy.symm.le
    · exact hc.le
    · exact hd.le
  have e0 := hF y
  have e1 := hF (y + t • v)
  rw [hM0] at e0
  rw [h5, hG n, hG m, hG c, relu_add_rstep ht0 h3, relu_add_rstep ht0 h4] at e1
  have key : t * (v b + relu (v a - v b)) = t * (nt.d n * lin (gpSlope nt n y) v +
      nt.d m * rstep (nt.Gp m y) (lin (gpSlope nt m y) v) +
      nt.d c * rstep (nt.Gp c y) (lin (gpSlope nt c y) v)) := by
    linear_combination e1 - e0
  exact mul_left_cancel₀ ht0.ne' key

/-- A linear form vanishing on the hyperplane `v_a = v_b` is a multiple of `v_a - v_b`. -/
lemma lin_eq_of_vanish {a b : Fin 4} (hab : a ≠ b) (L : Point 4)
    (hL : ∀ v : Point 4, v a = v b → lin L v = 0) (v : Point 4) :
    lin L v = L a * (v a - v b) := by
  have h0 := hL (v - (v a - v b) • unitVec a) (by simp [unitVec, hab.symm])
  rw [lin_sub_right, lin_smul_right, lin_unitVec] at h0
  linear_combination h0

lemma near_eventually (nt : ZNet 4 h₁ 3) (y : Point 4)
    (hgen : ∀ j, nt.s j = 0 → lin (nt.A j) y ≠ 0) :
    ∀ᶠ x in 𝓝 y, ∀ j, nt.s j = 0 → |lin (nt.A j) (x - y)| < |lin (nt.A j) y| := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hs : nt.s j = 0
  · have hc : Continuous fun x : Point 4 => |lin (nt.A j) (x - y)| :=
      ((WipNormal73z2.R1S73.continuous_lin (nt.A j)).comp
        (continuous_id.sub continuous_const)).abs
    have ht := hc.tendsto y
    simp only [sub_self, lin_zero_right, abs_zero] at ht
    exact (ht.eventually (gt_mem_nhds (abs_pos.2 (hgen j hs)))).mono fun x hx _ => hx
  · exact Filter.eventually_of_forall fun x h0 => absurd h0 hs

lemma uv_a (a : Fin 4) : (unitVec a : Point 4) a = 1 := by
  simp [unitVec]

lemma uv_b {a b : Fin 4} (hab : a ≠ b) : (unitVec a : Point 4) b = 0 := by
  simp [unitVec, hab.symm]

/-- **The locked form at a generic wall point.** -/
theorem wall_locked (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x)
    {n m c : Fin 3} (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTn : 0 < nt.Tp n) (hTm : nt.Tp m = 0) (hTc : nt.Tp c = 0)
    (hdm : nt.d m < 0) (hdc : 0 < nt.d c)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a)
    (hgen : ∀ j, nt.s j = 0 → lin (nt.A j) y ≠ 0) :
    nt.Gp c y = 0 ∧ ∃ k : ℝ, (∀ᶠ x in 𝓝 y, nt.Gp c x = k * (x a - x b)) ∧
      ((nt.Gp m y ≠ 0 ∧ nt.d c * |k| = 1) ∨
        ∃ k' : ℝ, (∀ᶠ x in 𝓝 y, nt.Gp m x = k' * (x a - x b)) ∧
          nt.d c * |k| + nt.d m * |k'| = 1) := by
  have hM := wall_model nt h hnm hnc hmc hTn hTm hTc a b c' d' hab hac had hbc hbd hcd y hy
    hc hd hgen
  -- the model at `v` plus the model at `-v`
  have hsum : ∀ v : Point 4, relu (v a - v b) + relu (v b - v a) =
      nt.d m * (rstep (nt.Gp m y) (lin (gpSlope nt m y) v) +
        rstep (nt.Gp m y) (-lin (gpSlope nt m y) v)) +
      nt.d c * (rstep (nt.Gp c y) (lin (gpSlope nt c y) v) +
        rstep (nt.Gp c y) (-lin (gpSlope nt c y) v)) := by
    intro v
    have e1 := hM v
    have e2 := hM (-v)
    rw [show (-v) a - (-v) b = v b - v a by simp only [Pi.neg_apply]; ring] at e2
    simp only [Pi.neg_apply, lin_neg_right] at e2
    linear_combination e1 + e2
  -- `Gp_c` vanishes at `y`
  have hgc : nt.Gp c y = 0 := by
    by_contra hne
    have e := hsum (unitVec a - unitVec b)
    have ha1 : (unitVec a - unitVec b : Point 4) a = 1 := by
      rw [Pi.sub_apply, uv_a, uv_b hab.symm]
      ring
    have hb1 : (unitVec a - unitVec b : Point 4) b = -1 := by
      rw [Pi.sub_apply, uv_a, uv_b hab]
      ring
    rw [ha1, hb1, rstep_add_neg_of_ne hne] at e
    have hr := mul_nonpos_of_nonpos_of_nonneg hdm.le
      (rstep_add_neg_nonneg (nt.Gp m y) (lin (gpSlope nt m y) (unitVec a - unitVec b)))
    rw [relu_of_nonneg (by norm_num), relu_of_nonpos (by norm_num)] at e
    linarith
  -- the slopes vanish on the hyperplane `v_a = v_b`
  have hV0 : ∀ v : Point 4, v a = v b →
      lin (gpSlope nt c y) v = 0 ∧ (nt.Gp m y = 0 → lin (gpSlope nt m y) v = 0) := by
    intro v hv
    have e := hsum v
    rw [hv, sub_self, WipNormal73z2.R1S73.relu_zero', hgc, rstep_zero, rstep_zero,
      WipPP73.relu_abs'] at e
    by_cases hgm : nt.Gp m y = 0
    · rw [hgm, rstep_zero, rstep_zero, WipPP73.relu_abs'] at e
      have hSc : lin (gpSlope nt c y) v = 0 := by
        by_contra hne
        have hSm : lin (gpSlope nt m y) v ≠ 0 := by
          intro h0
          simp only [h0, abs_zero, mul_zero, zero_add] at e
          have := mul_pos hdc (abs_pos.2 hne)
          linarith
        obtain ⟨t, ⟨h1, h2⟩, ht⟩ :=
          (((eventually_small (lin (gpSlope nt m y) (unitVec a)) (abs_pos.2 hSm)).and
            (eventually_small (lin (gpSlope nt c y) (unitVec a)) (abs_pos.2 hne))).and
              self_mem_nhdsWithin).exists
        have ht0 : (0 : ℝ) < t := ht
        have ep := hM (v + t • unitVec a)
        have em := hM (v + (-t) • unitVec a)
        have e0 := hM v
        have ca : ∀ s : ℝ, (v + s • unitVec a) a = v a + s := by
          intro s
          show v a + s * unitVec a a = v a + s
          rw [uv_a, mul_one]
        have cb : ∀ s : ℝ, (v + s • unitVec a) b = v b := by
          intro s
          show v b + s * unitVec a b = v b
          rw [uv_b hab, mul_zero, add_zero]
        rw [ca, cb, lin_add_right, lin_add_right, lin_add_right, lin_smul_right,
          lin_smul_right, lin_smul_right, hgm, hgc, rstep_zero, rstep_zero] at ep em
        rw [hgm, hgc, rstep_zero, rstep_zero] at e0
        have f1 : relu (v a + t - v b) = t := by
          rw [hv, show v b + t - v b = t by ring, relu_of_nonneg ht0.le]
        have f2 : relu (v a + -t - v b) = 0 := by
          rw [hv, show v b + -t - v b = -t by ring, relu_of_nonpos (by linarith)]
        have f0 : relu (v a - v b) = 0 := by
          rw [hv, sub_self, WipNormal73z2.R1S73.relu_zero']
        rw [f1] at ep
        rw [f2] at em
        rw [f0] at e0
        have zm : relu (lin (gpSlope nt m y) v + t * lin (gpSlope nt m y) (unitVec a)) +
            relu (lin (gpSlope nt m y) v + -t * lin (gpSlope nt m y) (unitVec a)) =
            2 * relu (lin (gpSlope nt m y) v) := by
          rw [neg_mul, ← sub_eq_add_neg]
          exact WipNormal73z2.C73.relu_second_diff_zero (Or.inl h1)
        have zc : relu (lin (gpSlope nt c y) v + t * lin (gpSlope nt c y) (unitVec a)) +
            relu (lin (gpSlope nt c y) v + -t * lin (gpSlope nt c y) (unitVec a)) =
            2 * relu (lin (gpSlope nt c y) v) := by
          rw [neg_mul, ← sub_eq_add_neg]
          exact WipNormal73z2.C73.relu_second_diff_zero (Or.inl h2)
        have : t = 0 := by
          linear_combination ep + em - 2 * e0 + nt.d m * zm + nt.d c * zc
        linarith
      refine ⟨hSc, fun _ => ?_⟩
      simp only [hSc, abs_zero, mul_zero, add_zero] at e
      have h0 : |lin (gpSlope nt m y) v| = 0 := by
        rcases mul_eq_zero.1 (show nt.d m * |lin (gpSlope nt m y) v| = 0 by linarith) with h' | h'
        · exact absurd h' hdm.ne
        · exact h'
      exact abs_eq_zero.1 h0
    · simp only [rstep_add_neg_of_ne hgm, mul_zero, zero_add] at e
      refine ⟨?_, fun h' => absurd h' hgm⟩
      rcases mul_eq_zero.1 (show nt.d c * |lin (gpSlope nt c y) v| = 0 by linarith) with h' | h'
      · exact absurd h' hdc.ne'
      · exact abs_eq_zero.1 h'
  -- the evaluation of the model at `±e_a`
  have hea := hsum (unitVec a)
  rw [uv_a, uv_b hab, show (1 : ℝ) - 0 = 1 by norm_num, show (0 : ℝ) - 1 = -1 by norm_num,
    WipNormal73z2.R1S73.relu_one', WipNormal73z2.R1S73.relu_neg_one', hgc] at hea
  simp only [rstep_zero, WipPP73.relu_abs', lin_unitVec] at hea
  have hxy : ∀ x : Point 4, y + (x - y) = x := fun x => by abel
  refine ⟨hgc, gpSlope nt c y a, ?_, ?_⟩
  · filter_upwards [near_eventually nt y hgen] with x hx
    have e := Gp_near nt c y (x - y) hx
    rw [hxy, hgc, zero_add, lin_eq_of_vanish hab _ (fun v hv => (hV0 v hv).1)] at e
    rw [e]
    simp only [Pi.sub_apply]
    rw [hy]
    ring
  · by_cases hgm : nt.Gp m y = 0
    · right
      refine ⟨gpSlope nt m y a, ?_, ?_⟩
      · filter_upwards [near_eventually nt y hgen] with x hx
        have e := Gp_near nt m y (x - y) hx
        rw [hxy, hgm, zero_add, lin_eq_of_vanish hab _ (fun v hv => (hV0 v hv).2 hgm)] at e
        rw [e]
        simp only [Pi.sub_apply]
        rw [hy]
        ring
      · rw [hgm] at hea
        simp only [rstep_zero, WipPP73.relu_abs', lin_unitVec] at hea
        linarith
    · left
      refine ⟨hgm, ?_⟩
      rw [rstep_add_neg_of_ne hgm] at hea
      linarith

/-! ## The package for exact `(7,3)` networks with a genuine two-gate `+∞` end -/

/-- **What a genuine two-gate `+∞` end forces.** For an exact `(7,3)` network (biases
allowed; all quantities refer to the network `net.val.toZ` with its biases dropped) with
`¬ OneGateEnd net`, the three roles `n`, `m`, `c` satisfy: `Tp m = 0`, `Gp_m` takes both
signs, the far-field identity `max = d_n Gp_n + d_m σ(Gp_m) + d_c σ(Gp_c)` holds, `Gp_c`
vanishes on the closed wedge of every free pair, and at every point of an open wall
`y_a = y_b > y_c', y_d'` at which no zero-sum first row vanishes, `Gp_c(y) = 0`, near `y`
`Gp_c = k (x_a - x_b)`, and either `Gp_m(y) ≠ 0` with `d_c |k| = 1`, or near `y`
`Gp_m = k' (x_a - x_b)` with `d_c |k| + d_m |k'| = 1` (locked form if `k' ≠ 0`). -/
theorem twoGate_setup (net : ExactFiber 4 7 3) (h2 : ¬ OneGateEnd net) :
    ∃ n m c : Fin 3, n ≠ m ∧ n ≠ c ∧ m ≠ c ∧
      0 < net.val.toZ.Tp n ∧ 0 < net.val.w₃ n ∧
      0 < net.val.toZ.negIn.Tp m ∧ net.val.w₃ m < 0 ∧
      net.val.toZ.Tp c = 0 ∧ 0 < net.val.w₃ c ∧
      net.val.toZ.Tp m = 0 ∧ (∃ x : Point 4, net.val.toZ.Gp m x < 0) ∧
      (∃ x : Point 4, 0 < net.val.toZ.Gp m x) ∧
      (∀ x : Point 4, Maximum 4 x = net.val.w₃ n * net.val.toZ.Gp n x +
        net.val.w₃ m * relu (net.val.toZ.Gp m x) + net.val.w₃ c * relu (net.val.toZ.Gp c x)) ∧
      (∀ a b c' d' : Fin 4, a ≠ b → a ≠ c' → a ≠ d' → b ≠ c' → b ≠ d' → c' ≠ d' →
        FreePair net.val.toZ a b c' d' → ∀ x : Point 4, x a = x b → x c' ≤ x a →
        x d' ≤ x a → net.val.toZ.Gp c x = 0) ∧
      (∀ a b c' d' : Fin 4, a ≠ b → a ≠ c' → a ≠ d' → b ≠ c' → b ≠ d' → c' ≠ d' →
        ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a →
        (∀ j, net.val.toZ.s j = 0 → lin (net.val.toZ.A j) y ≠ 0) →
        net.val.toZ.Gp c y = 0 ∧ ∃ k : ℝ, (∀ᶠ x in 𝓝 y, net.val.toZ.Gp c x = k * (x a - x b)) ∧
          ((net.val.toZ.Gp m y ≠ 0 ∧ net.val.w₃ c * |k| = 1) ∨
            ∃ k' : ℝ, (∀ᶠ x in 𝓝 y, net.val.toZ.Gp m x = k' * (x a - x b)) ∧
              net.val.w₃ c * |k| + net.val.w₃ m * |k'| = 1)) := by
  have hz := net.val.toZ_eval_of_max (exactFiber_eval net)
  obtain ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm', hdm, hTc, hdc, -⟩ :=
    WipNormal73z2.C73.max4_7_3_roles net.val (exactFiber_eval net)
  obtain ⟨m', hm', hTm, hneg, hpos⟩ := (not_oneGateEnd_iff net).1 h2
  have e := neg_neuron_unique net hm' hdm
  rw [e] at hTm hneg hpos
  have hk0 : ∀ k, k ≠ c → net.val.toZ.Tp k = 0 → net.val.toZ.d k ≤ 0 := by
    intro k hk hT
    rcases WipNormal73z2.C73.fin3_cases n m c k hnm hnc hmc with e' | e' | e'
    · rw [e'] at hT
      linarith
    · rw [e']
      exact hdm.le
    · exact absurd e' hk
  refine ⟨n, m, c, hnm, hnc, hmc, hTn, hdn, hTm', hdm, hTc, hdc, hTm, hneg, hpos, ?_, ?_, ?_⟩
  · intro x
    show Maximum 4 x = net.val.toZ.d n * net.val.toZ.Gp n x +
      net.val.toZ.d m * relu (net.val.toZ.Gp m x) + net.val.toZ.d c * relu (net.val.toZ.Gp c x)
    rw [WipNormal73z2.R1S73.max_eq_plus _ hz hnm hnc hmc hTn hTc x, pick_zero hTm]
  · intro a b c' d' hab hac had hbc hbd hcd hfree x hx hxc hxd
    exact gate_zero_closed_wedge _ hz hTc hk0 a b c' d' hab hac had hbc hbd hcd hfree x hx hxc hxd
  · intro a b c' d' hab hac had hbc hbd hcd y hy hc hd hgen
    exact wall_locked _ hz hnm hnc hmc hTn hTm hTc hdm hdc a b c' d' hab hac had hbc hbd hcd
      y hy hc hd hgen

end MaxCaterpillar.Fiber.WipTwoGate73
