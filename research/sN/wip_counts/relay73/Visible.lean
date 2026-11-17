import research.sN.wip_counts.relay73.Frame

/-! # relay73 / Visible: fiber sums of `Ω_c` vanish on free cross cones (step `a4c`)

Fix a role tuple `Roles73 net n m c p q r s` (so `d_c Gp_c = A - B` with `A = max(x_p,x_q)`,
`B = max(x_r,x_s)`) and a cross pair `(a, b)`, `a ∈ {p,q}`, `b ∈ {r,s}`, with complementary pair
`{c', d'}`, which is free (`FreePair a b c' d'`: no nonzero zero-sum row is supported on `{a,b}`).

* `gate_zero_cross'`: `gate_zero_cross` (`normal73z2/Cone.lean`) with the genericity hypothesis
  required only at the given point `y` (the proof uses it only there: along `(1-t) y + t·1` a
  zero-sum row equals `(1-t) A_j·y`).
* `zero_row_dir`: with `NoProp` (no zero rows) and `FreePair`, every zero-sum row is nonzero on
  the direction `wpt c' d' λ = -λ e_c' - e_d'` for `λ` off a finite set.
* `preact_zero_cone`: `preact c = 0` on the whole open cross cone
  `{y_a = y_b > y_c', y_d', y_a > 0}` (`gate_zero_cross'` at the points `y + ε w`, all but finitely
  many `ε > 0` are generic; continuity of `preact c` at `ε = 0`).
* `corr_zero_cone73`: `corr c = 0` there (`A - B = 0` on the cone, so `Gp_c = 0`).
* `visible73` (step theorem): `fiber_cancel` gives `Σ_{InFib v c' d'} W_cj |s_j| = 0` for every
  `v` with `v_c' < 0`.
* `visible_kill` (step theorem): if the fiber of `fhat j0` at `(c', d')` is the class of `j0`
  alone (`hsing`) and `fhat j0` is negative at `c'` or at `d'`, then `Ω_c(fhat j0) = 0`.
* `nolink73` (step theorem): with a free cover and no linked classes, `CorrZero73 net c`.

Test (`ex4_visible_test`): for `ex4` with the role tuple `0 1 2 | 0 1 2 3` (`ex4_roles73`) and
`NoProp` (`ex4v_noProp`), `visible_kill` kills the class `-e₃ = fhat 4` through the free pair
`(0,2)` (complement `{1,3}`) and the class `-e₀ = fhat 6` through the free pair `(1,2)`
(complement `{0,3}`); all hypotheses are discharged.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipRelay73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2 MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

/-! ## `gate_zero_cross` with pointwise genericity -/

/-- **The comparison neuron vanishes at a generic point of an open cross tie cone.** Same as
`WipNormal73z2.gate_zero_cross`, with the genericity of the zero-sum rows required only at `y`. -/
theorem gate_zero_cross' (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m < 0)
    (hTn : 0 < nt.Tp n) (hTc : nt.Tp c = 0)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a) (hpos : 0 < y a)
    (hfr : ∀ j, nt.s j = 0 → lin (nt.A j) y ≠ 0) :
    preact nt c y = 0 := by
  classical
  set γ : ℝ → Point 4 := fun t => y + t • (diag 1 - y) with hγ
  have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have coord : ∀ t (i : Fin 4), γ t i = y i + t * (1 - y i) := by
    intro t i
    simp [hγ, diag]
  have hlin : ∀ t j, lin (nt.A j) (γ t) = lin (nt.A j) y + t * (nt.s j - lin (nt.A j) y) := by
    intro t j
    simp only [hγ]
    rw [lin_add_right, lin_smul_right, lin_sub_right, lin_diag, one_mul]
    rfl
  -- the cone along the segment
  have cone : ∀ t, t < 1 → γ t a = γ t b ∧ γ t c' < γ t a ∧ γ t d' < γ t a := by
    intro t ht
    rw [coord, coord, coord, coord, hy]
    refine ⟨rfl, ?_, ?_⟩
    · nlinarith
    · nlinarith
  have hMax : ∀ t, 0 ≤ t → t ≤ 1 → Maximum 4 (γ t) = γ t a := by
    intro t _h0 h1
    refine Maximum_eq_of _ _ a rfl (fun k => ?_)
    rw [coord, coord]
    rcases hcov k with rfl | rfl | rfl | rfl
    · exact le_rfl
    · rw [hy]
    · nlinarith
    · nlinarith
  have hMpos : ∀ t, 0 ≤ t → t ≤ 1 → 0 < Maximum 4 (γ t) := by
    intro t h0 h1
    rw [hMax t h0 h1, coord]
    rcases le_total (y a) 1 with hy1 | hy1
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hy1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy1)]
  -- the finitely many parameters where a row vanishes
  set E : Finset ℝ := Finset.univ.image
    (fun j => lin (nt.A j) y / (lin (nt.A j) y - nt.s j)) with hE
  have rows_ne : ∀ t, t < 1 → t ∉ E → ∀ j, lin (nt.A j) (γ t) ≠ 0 := by
    intro t ht htE j hz
    rw [hlin] at hz
    by_cases hs : nt.s j = 0
    · have hl : lin (nt.A j) y ≠ 0 := hfr j hs
      rw [hs] at hz
      have : (1 - t) * lin (nt.A j) y = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · exact hl h'
    · by_cases hls : lin (nt.A j) y - nt.s j = 0
      · have : nt.s j = 0 := by nlinarith
        exact hs this
      · apply htE
        rw [hE, Finset.mem_image]
        refine ⟨j, Finset.mem_univ _, ?_⟩
        field_simp
        linarith
  -- one of the two vanishes at generic parameters
  have generic : ∀ t, 0 ≤ t → t < 1 → t ∉ E →
      preact nt n (γ t) = 0 ∨ preact nt c (γ t) = 0 := by
    intro t _h0 h1 htE
    obtain ⟨e1, e2, e3⟩ := cone t h1
    exact crease_or nt h hnm hnc hmc hdm (γ t) (unitVec a - unitVec b) (rows_ne t h1 htE)
      (max_crease a b c' d' hab hac had hbc hbd hcd hcov (γ t) e1 e2 e3)
  set φ : ℝ → ℝ := fun t => preact nt n (γ t) * preact nt c (γ t) with hφ
  have hφc : Continuous φ :=
    ((continuous_preact nt n).comp hγc).mul ((continuous_preact nt c).comp hγc)
  have prod0 : ∀ t, 0 ≤ t → t ≤ 1 → φ t = 0 := by
    intro t0 h0 h1
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hφc.continuousAt.eventually_ne hne)
    have hpick : ∃ t, 0 ≤ t ∧ t < 1 ∧ t ∉ E ∧ dist t t0 < δ := by
      rcases lt_or_eq_of_le h1 with h1' | h1'
      · obtain ⟨t, htI, htE⟩ := (Set.Ioo_infinite (show t0 < min (t0 + δ) 1 by
          exact lt_min (by linarith) h1')).exists_not_mem_finset E
        refine ⟨t, by linarith [htI.1], lt_of_lt_of_le htI.2 (min_le_right _ _), htE, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [htI.1, htI.2, min_le_left (t0 + δ) 1]
      · obtain ⟨t, htI, htE⟩ := (Set.Ioo_infinite (show max (t0 - δ) 0 < t0 by
          rw [h1']; exact max_lt (by linarith) one_pos)).exists_not_mem_finset E
        refine ⟨t, le_trans (le_max_right _ _) htI.1.le, by rw [← h1']; exact htI.2, htE, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [htI.1, htI.2, le_max_left (t0 - δ) 0]
    obtain ⟨t, ht0, ht1, htE, hdist⟩ := hpick
    apply hball hdist
    show preact nt n (γ t) * preact nt c (γ t) = 0
    rcases generic t ht0 ht1 htE with e | e <;> rw [e] <;> ring
  -- never both zero
  have not_both : ∀ t, 0 ≤ t → t ≤ 1 → ¬ (preact nt n (γ t) = 0 ∧ preact nt c (γ t) = 0) := by
    rintro t h0 h1 ⟨e1, e2⟩
    have hv := h (γ t)
    rw [eval_eq_preact, sum3 _ hnm hnc hmc, e1, e2, relu_of_nonpos le_rfl] at hv
    have : nt.d m * relu (preact nt m (γ t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdm.le (le_max_left _ _)
    have := hMpos t h0 h1
    linarith
  set g : ℝ → ℝ := fun t => |preact nt c (γ t)| - |preact nt n (γ t)| with hg
  have hgc : Continuous g :=
    (((continuous_preact nt c).comp hγc).abs).sub (((continuous_preact nt n).comp hγc).abs)
  have g_ne : ∀ t, 0 ≤ t → t ≤ 1 → g t ≠ 0 := by
    intro t h0 h1 hz
    apply not_both t h0 h1
    have hp := prod0 t h0 h1
    have habs : |preact nt c (γ t)| = |preact nt n (γ t)| := by
      have : g t = 0 := hz
      simp only [hg] at this
      linarith
    rcases mul_eq_zero.1 hp with e | e
    · refine ⟨e, ?_⟩
      rw [e, abs_zero] at habs
      exact abs_eq_zero.1 habs
    · refine ⟨?_, e⟩
      rw [e, abs_zero] at habs
      exact abs_eq_zero.1 habs.symm
  have hγ1 : γ 1 = diag 1 := by
    funext i
    rw [coord]
    simp [diag]
  have g1 : g 1 < 0 := by
    show |preact nt c (γ 1)| - |preact nt n (γ 1)| < 0
    rw [hγ1, preact_diag_one, preact_diag_one, hTc, abs_zero, abs_of_pos hTn]
    linarith
  have g0 : g 0 < 0 := by
    rcases lt_or_gt_of_ne (g_ne 0 le_rfl zero_le_one) with h' | h'
    · exact h'
    · exfalso
      have hsub := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hgc.continuousOn
      obtain ⟨t, ⟨ht0, ht1⟩, hz⟩ := hsub ⟨g1.le, h'.le⟩
      exact g_ne t ht0 ht1 hz
  have hγ0 : γ 0 = y := by
    funext i
    rw [coord]
    ring
  have hp := prod0 0 le_rfl zero_le_one
  simp only [hφ, hγ0] at hp
  have g0' : |preact nt c y| < |preact nt n y| := by
    have : g 0 < 0 := g0
    simp only [hg, hγ0] at this
    linarith
  rcases mul_eq_zero.1 hp with e | e
  · rw [e, abs_zero] at g0'
    exact absurd g0' (not_lt.2 (abs_nonneg _))
  · exact e

/-! ## Density of generic points on a free cross cone -/

lemma wpt73_c (c' d' : Fin 4) (hcd : c' ≠ d') (lam : ℝ) : wpt c' d' lam c' = -lam := by
  show (-lam) * (unitVec c' : Point 4) c' + (-1) * (unitVec d' : Point 4) c' = -lam
  rw [unitVec_apply, unitVec_apply, if_pos rfl, if_neg hcd]
  ring

lemma wpt73_d (c' d' : Fin 4) (hcd : c' ≠ d') (lam : ℝ) : wpt c' d' lam d' = -1 := by
  show (-lam) * (unitVec c' : Point 4) d' + (-1) * (unitVec d' : Point 4) d' = -1
  rw [unitVec_apply, unitVec_apply, if_neg hcd.symm, if_pos rfl]
  ring

/-- **Generic direction.** With `NoProp` (no zero rows) and a free pair `(a, b)`, every zero-sum
row is nonzero on `wpt c' d' λ = -λ e_c' - e_d'` for `λ` off a finite set. -/
lemma zero_row_dir (nt : ZNet 4 7 3) (hnp : NoProp nt) {a b c' d' : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : C73.FreePair nt a b c' d') {lam : ℝ}
    (hlam : lam ∉ Finset.univ.image (fun j : Fin 7 => -nt.A j d' / nt.A j c')) :
    ∀ j, nt.s j = 0 → lin (nt.A j) (wpt c' d' lam) ≠ 0 := by
  intro j hs h0
  rw [lin_wpt73] at h0
  obtain ⟨hc0, hd0⟩ := generic_of_not_mem nt c' d' lam hlam j (by linarith)
  have hab' := hfree j hs hc0 hd0
  have h4 := sum4 a b c' d' hab hac had hbc hbd hcd (nt.A j)
  have hs' : ∑ i, nt.A j i = 0 := hs
  have ha0 : nt.A j a = 0 := by linarith
  have hb0 : nt.A j b = 0 := by linarith
  have hcov := cover4 a b c' d' hab hac had hbc hbd hcd
  obtain ⟨j', hj'⟩ : ∃ j' : Fin 7, j' ≠ j := by
    by_cases hj : j = 0
    · exact ⟨1, by rw [hj]; decide⟩
    · exact ⟨0, Ne.symm hj⟩
  apply hnp j' j hj' 0 le_rfl
  intro i
  rw [zero_mul]
  rcases hcov i with h | h | h | h <;> rw [h]
  · exact ha0
  · exact hb0
  · exact hc0
  · exact hd0

/-- **`preact c` vanishes on a free open cross cone.** -/
theorem preact_zero_cone {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c')
    (hbd : b ≠ d') (hcd : c' ≠ d') (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a) (hpos : 0 < y a) :
    preact net.val.toZ c y = 0 := by
  obtain ⟨hnm, hnc, hmc, hTn, -, -, hdm, hTc, -⟩ := hR
  have hz : ∀ x, net.val.toZ.eval x = Maximum 4 x := net.val.toZ_eval_of_max net.property
  have hcov := cover4 a b c' d' hab hac had hbc hbd hcd
  obtain ⟨lam, hlam0, hlam⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_not_mem_finset
    (Finset.univ.image (fun j : Fin 7 => -net.val.toZ.A j d' / net.val.toZ.A j c'))
  have hlam0' : (0 : ℝ) < lam := hlam0
  obtain ⟨w, hw⟩ : ∃ w : Point 4, w = wpt c' d' lam := ⟨_, rfl⟩
  have hdir : ∀ j, net.val.toZ.s j = 0 → lin (net.val.toZ.A j) w ≠ 0 := by
    rw [hw]
    exact zero_row_dir net.val.toZ hnp hab hac had hbc hbd hcd hfree hlam
  set E : Finset ℝ := Finset.univ.image
    (fun j : Fin 7 => -lin (net.val.toZ.A j) y / lin (net.val.toZ.A j) w) with hE
  have wa : w a = 0 := by rw [hw]; exact wpt73_other hac had lam
  have wb : w b = 0 := by rw [hw]; exact wpt73_other hbc hbd lam
  have wc : w c' = -lam := by rw [hw]; exact wpt73_c c' d' hcd lam
  have wd : w d' = -1 := by rw [hw]; exact wpt73_d c' d' hcd lam
  have good : ∀ ε : ℝ, 0 < ε → ε ∉ E → preact net.val.toZ c (y + ε • w) = 0 := by
    intro ε hε hεE
    have e : ∀ i, (y + ε • w) i = y i + ε * w i := fun i => rfl
    refine gate_zero_cross' net.val.toZ hz hnm hnc hmc hdm hTn hTc a b c' d' hab hac had hbc hbd
      hcd hcov (y + ε • w) ?_ ?_ ?_ ?_ ?_
    · rw [e, e, wa, wb, hy]
    · rw [e, e, wa, wc]
      nlinarith [mul_pos hε hlam0']
    · rw [e, e, wa, wd]
      linarith
    · rw [e, wa]
      linarith
    · intro j hs h0
      rw [lin_add_right, lin_smul_right] at h0
      apply hεE
      rw [hE, Finset.mem_image]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [div_eq_iff (hdir j hs)]
      linarith
  by_contra hne
  have hf : Continuous fun ε : ℝ => preact net.val.toZ c (y + ε • w) :=
    (continuous_preact net.val.toZ c).comp (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (fun ε : ℝ => preact net.val.toZ c (y + ε • w)) 0 ≠ 0 := by
    simpa using hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_ne h0)
  obtain ⟨ε, ⟨hε0, hεδ⟩, hεE⟩ := (Set.Ioo_infinite hδ).exists_not_mem_finset E
  apply hball (show dist ε 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ)
  exact good ε hε0 hεE

/-- **`corr c` vanishes on a free open cross cone.** On the cone `A = B = y_a`, so `Gp_c = 0`. -/
theorem corr_zero_cone73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4}
    (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c')
    (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') :
    ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a → 0 < y a → corr net.val.toZ c y = 0 := by
  intro y hy hc hd hpos
  have hpre := preact_zero_cone hR hnp hab hac had hbc hbd hcd hfree y hy hc hd hpos
  obtain ⟨-, -, -, -, -, -, -, -, hdc, -, -, -, -, -, -, -, hcomp, -⟩ := hR
  have hcov := cover4 a b c' d' hab hac had hbc hbd hcd
  have hle : ∀ i, y i ≤ y a := by
    intro i
    rcases hcov i with h | h | h | h
    · exact le_of_eq (congrArg y h)
    · exact le_of_eq ((congrArg y h).trans hy.symm)
    · exact (congrArg y h).le.trans hc.le
    · exact (congrArg y h).le.trans hd.le
  have e1 : max (y p) (y q) = y a := by
    refine le_antisymm (max_le (hle p) (hle q)) ?_
    rcases ha with h | h
    · exact (congrArg y h).le.trans (le_max_left _ _)
    · exact (congrArg y h).le.trans (le_max_right _ _)
  have e2 : max (y r) (y s) = y a := by
    refine le_antisymm (max_le (hle r) (hle s)) ?_
    rcases hb with h | h
    · exact (hy.trans (congrArg y h)).le.trans (le_max_left _ _)
    · exact (hy.trans (congrArg y h)).le.trans (le_max_right _ _)
  have hG : net.val.toZ.Gp c y = 0 := by
    have h3 := hcomp y
    rw [e1, e2, sub_self] at h3
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hdc.ne'
    · exact h
  have h5 := preact_eq_Gp_corr net.val.toZ c y
  rw [hpre, hG, zero_add] at h5
  exact h5.symm

/-! ## The step theorems -/

open Classical in
/-- **Visibility** (step `a4c`). On a free cross cone, the fiber sums of the `c`-weights vanish:
for every `v` with `v_c' < 0`, the rows whose classes agree with `v` at `c'` and `d'` have total
weight `Σ W_cj |s_j| = 0`. -/
theorem visible73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') (v : Point 4) (hv : v c' < 0) :
    ∑ j in Finset.univ.filter (WipNormal73z2.InFib net.val.toZ v c' d'), net.val.toZ.W c j * |net.val.toZ.s j| = 0 :=
  fiber_cancel net.val.toZ c a b c' d' hab hac had hbc hbd hcd
    (corr_zero_cone73 hR hnp ha hb hab hac had hbc hbd hcd hfree) v hv

/-- **Killing a class** (step `a4c`). If the fiber of `fhat j0` at `(c', d')` is the class of `j0`
alone and `fhat j0` is negative at `c'` or at `d'`, then `Ω_c(fhat j0) = 0`. -/
theorem visible_kill {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    {a b c' d' : Fin 4} (ha : a = p ∨ a = q) (hb : b = r ∨ b = s) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d') (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hfree : WipNormal73z2.C73.FreePair net.val.toZ a b c' d') {j0 : Fin 7} (hs0 : net.val.toZ.s j0 ≠ 0)
    (hv : fhat net.val.toZ j0 c' < 0 ∨ fhat net.val.toZ j0 d' < 0)
    (hsing : ∀ j, net.val.toZ.s j ≠ 0 → fhat net.val.toZ j c' = fhat net.val.toZ j0 c' → fhat net.val.toZ j d' = fhat net.val.toZ j0 d' → fhat net.val.toZ j = fhat net.val.toZ j0) :
    Omega net.val.toZ c (fhat net.val.toZ j0) = 0 := by
  classical
  have key : ∀ c'' d'' : Fin 4, (∀ j, net.val.toZ.s j ≠ 0 →
      fhat net.val.toZ j c'' = fhat net.val.toZ j0 c'' →
      fhat net.val.toZ j d'' = fhat net.val.toZ j0 d'' → fhat net.val.toZ j = fhat net.val.toZ j0) →
      ∑ j in Finset.univ.filter (WipNormal73z2.InFib net.val.toZ (fhat net.val.toZ j0) c'' d''),
        net.val.toZ.W c j * |net.val.toZ.s j| = Omega net.val.toZ c (fhat net.val.toZ j0) := by
    intro c'' d'' hs'
    rw [Finset.sum_filter]
    unfold Omega
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : WipNormal73z2.InFib net.val.toZ (fhat net.val.toZ j0) c'' d'' j
    · rw [if_pos h, if_pos ⟨h.1, hs' j h.1 h.2.1 h.2.2⟩]
    · have h' : ¬ (net.val.toZ.s j ≠ 0 ∧ fhat net.val.toZ j = fhat net.val.toZ j0) :=
        fun ⟨h1, h2⟩ => h ⟨h1, congrFun h2 c'', congrFun h2 d''⟩
      rw [if_neg h, if_neg h', mul_zero]
  rcases hv with hv | hv
  · rw [← key c' d' hsing]
    exact visible73 hR hnp ha hb hab hac had hbc hbd hcd hfree (fhat net.val.toZ j0) hv
  · rw [← key d' c' (fun j hs h1 h2 => hsing j hs h2 h1)]
    exact visible73 hR hnp ha hb hab had hac hbd hbc hcd.symm (freePair_swap34.1 hfree)
      (fhat net.val.toZ j0) hv

/-- **No linked classes** (step `a4c`). With a free cover, if any two classes that agree at the
complement `{c', d'}` of a free cross pair are equal, then `Ω_c` vanishes on every class. -/
theorem nolink73 {net : ExactFiber 4 7 3} {n m c : Fin 3} {p q r s : Fin 4} (hR : Roles73 net n m c p q r s) (hnp : WipNormal73z2.NoProp net.val.toZ)
    (hcov : FreeCover net.val.toZ p q r s)
    (hlink : ∀ (a b c' d' : Fin 4) (j k : Fin 7), (a = p ∨ a = q) → (b = r ∨ b = s) → a ≠ b → a ≠ c' → a ≠ d' → b ≠ c' → b ≠ d' → c' ≠ d' →
      WipNormal73z2.C73.FreePair net.val.toZ a b c' d' → net.val.toZ.s j ≠ 0 → net.val.toZ.s k ≠ 0 →
      fhat net.val.toZ j c' = fhat net.val.toZ k c' → fhat net.val.toZ j d' = fhat net.val.toZ k d' → fhat net.val.toZ j = fhat net.val.toZ k) :
    CorrZero73 net c := by
  intro j0 hs0
  obtain ⟨i, hi⟩ : ∃ i, fhat net.val.toZ j0 i < 0 := by
    by_contra hno
    push_neg at hno
    have h1 := sum_fhat net.val.toZ j0 hs0
    have h2 : 0 ≤ ∑ i, fhat net.val.toZ j0 i := Finset.sum_nonneg fun i _ => hno i
    linarith
  obtain ⟨a, b, c', d', ha, hb, hab, hac, had, hbc, hbd, hcd, hfree, hic⟩ := hcov i
  refine visible_kill hR hnp ha hb hab hac had hbc hbd hcd hfree hs0 ?_
    (fun j hs h1 h2 => hlink a b c' d' j j0 ha hb hab hac had hbc hbd hcd hfree hs hs0 h1 h2)
  rcases hic with h | h
  · rw [h] at hi
    exact Or.inl hi
  · rw [h] at hi
    exact Or.inr hi

/-! ## Test: `ex4` with the role tuple `0 1 2 | 0 1 2 3` -/

lemma ex4v_pick0 (u v : ℝ) : pick 0 u v = v := by simp [pick]
lemma ex4v_pick1 (u v : ℝ) : pick 1 u v = u := by simp [pick]

lemma ex4v_s1 : ex4.toZ.s 1 = 0 := ex4_sums.2.1
lemma ex4v_s4 : ex4.toZ.s 4 = 1 := ex4_sums.2.2.2.2.1
lemma ex4v_s5 : ex4.toZ.s 5 = -1 := ex4_sums.2.2.2.2.2.1
lemma ex4v_s6 : ex4.toZ.s 6 = 1 := ex4_sums.2.2.2.2.2.2

lemma ex4v_lin (j : Fin 7) (x : Point 4) : lin (ex4.toZ.A j) x =
    ex4.W₁ j 0 * x 0 + ex4.W₁ j 1 * x 1 + ex4.W₁ j 2 * x 2 + ex4.W₁ j 3 * x 3 := by
  simp only [lin, Fin.sum_univ_four]
  rfl

lemma ex4v_Tp0 : ex4.toZ.Tp 0 = 1 := by
  unfold ZNet.Tp
  rw [Fin.sum_univ_seven]
  show (0:ℝ) * pick (ex4.toZ.s 0) (ex4.toZ.s 0) 0 + 1 * pick (ex4.toZ.s 1) (ex4.toZ.s 1) 0 +
    0 * pick (ex4.toZ.s 2) (ex4.toZ.s 2) 0 + 0 * pick (ex4.toZ.s 3) (ex4.toZ.s 3) 0 +
    1 * pick (ex4.toZ.s 4) (ex4.toZ.s 4) 0 + 0 * pick (ex4.toZ.s 5) (ex4.toZ.s 5) 0 +
    0 * pick (ex4.toZ.s 6) (ex4.toZ.s 6) 0 = 1
  rw [ex4v_s1, ex4v_s4, ex4v_pick0, ex4v_pick1]
  ring

lemma ex4v_Tp2 : ex4.toZ.Tp 2 = 0 := by
  unfold ZNet.Tp
  rw [Fin.sum_univ_seven]
  show (1:ℝ) * pick (ex4.toZ.s 0) (ex4.toZ.s 0) 0 + (-1) * pick (ex4.toZ.s 1) (ex4.toZ.s 1) 0 +
    1 * pick (ex4.toZ.s 2) (ex4.toZ.s 2) 0 + (-1) * pick (ex4.toZ.s 3) (ex4.toZ.s 3) 0 +
    0 * pick (ex4.toZ.s 4) (ex4.toZ.s 4) 0 + 0 * pick (ex4.toZ.s 5) (ex4.toZ.s 5) 0 +
    0 * pick (ex4.toZ.s 6) (ex4.toZ.s 6) 0 = 0
  rw [show ex4.toZ.s 0 = 0 from ex4_sums.1, ex4v_s1, show ex4.toZ.s 2 = 0 from ex4_sums.2.2.1,
    show ex4.toZ.s 3 = 0 from ex4_sums.2.2.2.1]
  simp only [ex4v_pick0]
  ring

lemma ex4v_negTp1 : ex4.toZ.negIn.Tp 1 = 1 := by
  have hs5 : ex4.toZ.negIn.s 5 = 1 := by
    show (∑ i, -(ex4.W₁ 5 i)) = 1
    rw [Finset.sum_neg_distrib, ex4_sums.2.2.2.2.2.1]
    norm_num
  unfold ZNet.Tp
  rw [Fin.sum_univ_seven]
  show (0:ℝ) * pick (ex4.toZ.negIn.s 0) (ex4.toZ.negIn.s 0) 0 +
    0 * pick (ex4.toZ.negIn.s 1) (ex4.toZ.negIn.s 1) 0 +
    0 * pick (ex4.toZ.negIn.s 2) (ex4.toZ.negIn.s 2) 0 +
    0 * pick (ex4.toZ.negIn.s 3) (ex4.toZ.negIn.s 3) 0 +
    0 * pick (ex4.toZ.negIn.s 4) (ex4.toZ.negIn.s 4) 0 +
    1 * pick (ex4.toZ.negIn.s 5) (ex4.toZ.negIn.s 5) 0 +
    0 * pick (ex4.toZ.negIn.s 6) (ex4.toZ.negIn.s 6) 0 = 1
  rw [hs5, ex4v_pick1]
  ring

/-- `Gp_n = max(x₂, x₃)` for `ex4` (`n = 0` reads `x₂ - x₃` and `x₃`). -/
lemma ex4v_Gp0 (x : Point 4) : ex4.toZ.Gp 0 x = max (x 2) (x 3) := by
  have l1 : lin (ex4.toZ.A 1) x = x 2 - x 3 := by
    rw [ex4v_lin]
    show (0:ℝ) * x 0 + 0 * x 1 + 1 * x 2 + (-1) * x 3 = _
    ring
  have l4 : lin (ex4.toZ.A 4) x = x 3 := by
    rw [ex4v_lin]
    show (0:ℝ) * x 0 + 0 * x 1 + 0 * x 2 + 1 * x 3 = _
    ring
  unfold ZNet.Gp
  rw [Fin.sum_univ_seven]
  show (0:ℝ) * pick (ex4.toZ.s 0) (lin (ex4.toZ.A 0) x) (relu (lin (ex4.toZ.A 0) x)) +
    1 * pick (ex4.toZ.s 1) (lin (ex4.toZ.A 1) x) (relu (lin (ex4.toZ.A 1) x)) +
    0 * pick (ex4.toZ.s 2) (lin (ex4.toZ.A 2) x) (relu (lin (ex4.toZ.A 2) x)) +
    0 * pick (ex4.toZ.s 3) (lin (ex4.toZ.A 3) x) (relu (lin (ex4.toZ.A 3) x)) +
    1 * pick (ex4.toZ.s 4) (lin (ex4.toZ.A 4) x) (relu (lin (ex4.toZ.A 4) x)) +
    0 * pick (ex4.toZ.s 5) (lin (ex4.toZ.A 5) x) (relu (lin (ex4.toZ.A 5) x)) +
    0 * pick (ex4.toZ.s 6) (lin (ex4.toZ.A 6) x) (relu (lin (ex4.toZ.A 6) x)) = _
  rw [ex4v_s1, ex4v_s4, ex4v_pick0, ex4v_pick1, l1, l4, max_rel']
  ring

/-- `Gp_c = A - B` for `ex4`. -/
lemma ex4v_Gp2 (x : Point 4) : ex4.toZ.Gp 2 x = max (x 0) (x 1) - max (x 2) (x 3) := by
  rw [← ex4_cid x]
  have l0 : lin (ex4.toZ.A 0) x = x 0 - x 1 := by
    rw [ex4v_lin]
    show (1:ℝ) * x 0 + (-1) * x 1 + 0 * x 2 + 0 * x 3 = _
    ring
  have l1 : lin (ex4.toZ.A 1) x = x 2 - x 3 := by
    rw [ex4v_lin]
    show (0:ℝ) * x 0 + 0 * x 1 + 1 * x 2 + (-1) * x 3 = _
    ring
  have l2 : lin (ex4.toZ.A 2) x = x 1 - x 3 := by
    rw [ex4v_lin]
    show (0:ℝ) * x 0 + 1 * x 1 + 0 * x 2 + (-1) * x 3 = _
    ring
  have l3 : lin (ex4.toZ.A 3) x = x 3 - x 1 := by
    rw [ex4v_lin]
    show (0:ℝ) * x 0 + (-1) * x 1 + 0 * x 2 + 1 * x 3 = _
    ring
  unfold ZNet.Gp
  rw [Fin.sum_univ_seven]
  show (1:ℝ) * pick (ex4.toZ.s 0) (lin (ex4.toZ.A 0) x) (relu (lin (ex4.toZ.A 0) x)) +
    (-1) * pick (ex4.toZ.s 1) (lin (ex4.toZ.A 1) x) (relu (lin (ex4.toZ.A 1) x)) +
    1 * pick (ex4.toZ.s 2) (lin (ex4.toZ.A 2) x) (relu (lin (ex4.toZ.A 2) x)) +
    (-1) * pick (ex4.toZ.s 3) (lin (ex4.toZ.A 3) x) (relu (lin (ex4.toZ.A 3) x)) +
    0 * pick (ex4.toZ.s 4) (lin (ex4.toZ.A 4) x) (relu (lin (ex4.toZ.A 4) x)) +
    0 * pick (ex4.toZ.s 5) (lin (ex4.toZ.A 5) x) (relu (lin (ex4.toZ.A 5) x)) +
    0 * pick (ex4.toZ.s 6) (lin (ex4.toZ.A 6) x) (relu (lin (ex4.toZ.A 6) x)) = _
  rw [show ex4.toZ.s 0 = 0 from ex4_sums.1, ex4v_s1, show ex4.toZ.s 2 = 0 from ex4_sums.2.2.1,
    show ex4.toZ.s 3 = 0 from ex4_sums.2.2.2.1]
  simp only [ex4v_pick0]
  rw [l0, l1, l2, l3]
  ring

/-- **A concrete role tuple of `ex4`**: `n = 0`, `m = 1`, `c = 2`, matching `{0,1} | {2,3}`. -/
theorem ex4_roles73 : Roles73 ex4Fiber 0 1 2 0 1 2 3 := by
  obtain ⟨hT1, hG1⟩ := dead_plus ex4.toZ 1 ex4_dead
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ex4v_Tp2, ?_,
    oneGateAt_of_dead _ 1 ex4_dead, by decide, by decide, by decide, by decide, by decide,
    by decide, fun x => ?_, fun x => ?_⟩
  · show 0 < ex4.toZ.Tp 0
    rw [ex4v_Tp0]
    norm_num
  · show (0 : ℝ) < 1
    norm_num
  · show 0 < ex4.toZ.negIn.Tp 1
    rw [ex4v_negTp1]
    norm_num
  · show (-1 : ℝ) < 0
    norm_num
  · show (0 : ℝ) < 1
    norm_num
  · show (1 : ℝ) * ex4.toZ.Gp 2 x = _
    rw [one_mul, ex4v_Gp2]
  · show (1 : ℝ) * ex4.toZ.Gp 0 x +
      (-1) * pick (ex4.toZ.Tp 1) (ex4.toZ.Gp 1 x) (relu (ex4.toZ.Gp 1 x)) = _
    rw [hT1, hG1, ex4v_pick0, relu_of_nonpos le_rfl, ex4v_Gp0]
    ring

/-- `ex4` has no proportional pair of first rows (`NoProp`). -/
theorem ex4v_noProp : WipNormal73z2.NoProp ex4Fiber.val.toZ := by
  intro j j' hne t ht h
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  fin_cases j <;> fin_cases j' <;>
    first
    | exact (hne rfl).elim
    | (norm_num [ex4Fiber, ex4, Network.toZ, Matrix.cons_val_succ', Matrix.cons_val_zero']
        at h0 h1 h2 h3 <;> linarith)

lemma ex4v_nz (j : Fin 7) (hs : ex4.toZ.s j ≠ 0) : j = 4 ∨ j = 5 ∨ j = 6 := by
  fin_cases j
  · exact (hs ex4_sums.1).elim
  · exact (hs ex4_sums.2.1).elim
  · exact (hs ex4_sums.2.2.1).elim
  · exact (hs ex4_sums.2.2.2.1).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The rows `x₃` and `-x₃` have the same class `-e₃`. -/
lemma ex4v_fhat54 : fhat ex4.toZ 5 = fhat ex4.toZ 4 := by
  funext i
  fin_cases i
  · show -(0:ℝ) / ex4.toZ.s 5 = -(0:ℝ) / ex4.toZ.s 4
    rw [ex4v_s4, ex4v_s5]
    norm_num
  · show -(0:ℝ) / ex4.toZ.s 5 = -(0:ℝ) / ex4.toZ.s 4
    rw [ex4v_s4, ex4v_s5]
    norm_num
  · show -(0:ℝ) / ex4.toZ.s 5 = -(0:ℝ) / ex4.toZ.s 4
    rw [ex4v_s4, ex4v_s5]
    norm_num
  · show -(-1:ℝ) / ex4.toZ.s 5 = -(1:ℝ) / ex4.toZ.s 4
    rw [ex4v_s4, ex4v_s5]
    norm_num

lemma ex4v_fhat40 : fhat ex4.toZ 4 0 = 0 := by
  show -(0:ℝ) / ex4.toZ.s 4 = 0
  rw [ex4v_s4]
  norm_num

lemma ex4v_fhat43 : fhat ex4.toZ 4 3 = -1 := by
  show -(1:ℝ) / ex4.toZ.s 4 = -1
  rw [ex4v_s4]
  norm_num

lemma ex4v_fhat60 : fhat ex4.toZ 6 0 = -1 := by
  show -(1:ℝ) / ex4.toZ.s 6 = -1
  rw [ex4v_s6]
  norm_num

lemma ex4v_fhat63 : fhat ex4.toZ 6 3 = 0 := by
  show -(0:ℝ) / ex4.toZ.s 6 = 0
  rw [ex4v_s6]
  norm_num

/-- **Test.** On `ex4` with the role tuple `ex4_roles73` and `NoProp`, `visible_kill` kills the
class `-e₃ = fhat 4` through the free cross pair `(0, 2)` (complement `{1, 3}`, negative at `3`)
and the class `-e₀ = fhat 6` through the free cross pair `(1, 2)` (complement `{0, 3}`,
negative at `0`); all hypotheses of `visible_kill` are discharged. -/
theorem ex4_visible_test :
    Roles73 ex4Fiber 0 1 2 0 1 2 3 ∧ WipNormal73z2.NoProp ex4Fiber.val.toZ ∧
      Omega ex4.toZ 2 (fhat ex4.toZ 4) = 0 ∧ Omega ex4.toZ 2 (fhat ex4.toZ 6) = 0 := by
  have hR := ex4_roles73
  have hnp := ex4v_noProp
  refine ⟨hR, hnp, ?_, ?_⟩
  · refine visible_kill (a := 0) (b := 2) (c' := 1) (d' := 3) hR hnp (Or.inl rfl) (Or.inl rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ex4_free_0213
      (j0 := 4) (by show ex4.toZ.s 4 ≠ 0; rw [ex4v_s4]; norm_num)
      (Or.inr (by show fhat ex4.toZ 4 3 < 0; rw [ex4v_fhat43]; norm_num)) ?_
    intro j hs _ h3
    change ex4.toZ.s j ≠ 0 at hs
    change fhat ex4.toZ j 3 = fhat ex4.toZ 4 3 at h3
    change fhat ex4.toZ j = fhat ex4.toZ 4
    rcases ex4v_nz j hs with rfl | rfl | rfl
    · rfl
    · exact ex4v_fhat54
    · rw [ex4v_fhat63, ex4v_fhat43] at h3
      norm_num at h3
  · refine visible_kill (a := 1) (b := 2) (c' := 0) (d' := 3) hR hnp (Or.inr rfl) (Or.inl rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ex4_free_1203
      (j0 := 6) (by show ex4.toZ.s 6 ≠ 0; rw [ex4v_s6]; norm_num)
      (Or.inl (by show fhat ex4.toZ 6 0 < 0; rw [ex4v_fhat60]; norm_num)) ?_
    intro j hs h0 _
    change ex4.toZ.s j ≠ 0 at hs
    change fhat ex4.toZ j 0 = fhat ex4.toZ 6 0 at h0
    change fhat ex4.toZ j = fhat ex4.toZ 6
    rcases ex4v_nz j hs with rfl | rfl | rfl
    · rw [ex4v_fhat40, ex4v_fhat60] at h0
      norm_num at h0
    · rw [ex4v_fhat54, ex4v_fhat40, ex4v_fhat60] at h0
      norm_num at h0
    · rfl

end MaxCaterpillar.Fiber.WipRelay73

#print axioms MaxCaterpillar.Fiber.WipRelay73.gate_zero_cross'
#print axioms MaxCaterpillar.Fiber.WipRelay73.preact_zero_cone
#print axioms MaxCaterpillar.Fiber.WipRelay73.corr_zero_cone73
#print axioms MaxCaterpillar.Fiber.WipRelay73.visible73
#print axioms MaxCaterpillar.Fiber.WipRelay73.visible_kill
#print axioms MaxCaterpillar.Fiber.WipRelay73.nolink73
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_roles73
#print axioms MaxCaterpillar.Fiber.WipRelay73.ex4_visible_test
