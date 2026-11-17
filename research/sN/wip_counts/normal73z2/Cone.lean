import research.sN.wip_counts.normal73z2.arch.Z2

/-! # The comparison neuron vanishes on the cross tie cones of positive maximum

Bias-free exact network with three second-hidden-layer neurons `n`, `m`, `c`, where only `m`
has a negative output weight, `Tp n > 0` and `Tp c = 0`.

* `crease_or` : at a point of a tie cone where no first-layer row vanishes and the maximum has
  a strict convex crease, the preactivation of `n` or of `c` vanishes.
* `gate_zero_cross` : on an open cross tie cone `x_a = x_b > x_c', x_d'` with positive maximum,
  on which every zero-sum row is nonzero, the preactivation of `c` vanishes. Proof: along the
  segment to the diagonal point `1`, `n` and `c` never vanish together (the maximum is
  positive), at all but finitely many points one of them vanishes, and at `1` only `c`
  vanishes; the intermediate value theorem for `|G_c| - |G_n|` gives `G_c = 0`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Filter Topology MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

variable {h₁ : ℕ}

lemma continuous_preact (nt : ZNet 4 h₁ 3) (k : Fin 3) : Continuous (preact nt k) := by
  unfold preact relu
  exact continuous_finset_sum _ fun j _ => continuous_const.mul
    (continuous_const.max (continuous_lin (nt.A j)))

/-- The slope of a preactivation along `v` at `y` (rows keep their sign). -/
noncomputable def slopeAt (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4) : ℝ :=
  ∑ j, nt.W k j * (if 0 < lin (nt.A j) y then lin (nt.A j) v else 0)

lemma preact_line (nt : ZNet 4 h₁ 3) (k : Fin 3) (y v : Point 4) (t : ℝ)
    (ht : ∀ j, |t * lin (nt.A j) v| < |lin (nt.A j) y|) :
    preact nt k (y + t • v) = preact nt k y + t * slopeAt nt k y v := by
  unfold preact slopeAt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_add_right, lin_smul_right]
  have hj := ht j
  rcases lt_trichotomy (lin (nt.A j) y) 0 with hl | hl | hl
  · rw [abs_of_neg hl] at hj
    have := (abs_lt.1 hj).2
    rw [relu_of_nonpos (by linarith), relu_of_nonpos hl.le, if_neg (by linarith)]
    ring
  · rw [hl, abs_zero] at hj
    exact absurd hj (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hl] at hj
    have := (abs_lt.1 hj).1
    rw [relu_of_nonneg (by linarith), relu_of_nonneg hl.le, if_pos hl]
    ring

lemma relu_second_diff_nonneg (α β : ℝ) : 2 * relu α ≤ relu (α + β) + relu (α - β) := by
  have h1 : α + β ≤ relu (α + β) := le_max_right _ _
  have h2 : α - β ≤ relu (α - β) := le_max_right _ _
  have h3 : 0 ≤ relu (α + β) := le_max_left _ _
  have h4 : 0 ≤ relu (α - β) := le_max_left _ _
  rcases le_total α 0 with ha | ha
  · rw [relu_of_nonpos ha]; linarith
  · rw [relu_of_nonneg ha]; linarith

/-- **Crease lemma.** -/
theorem crease_or (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m < 0)
    (y v : Point 4) (hrow : ∀ j, lin (nt.A j) y ≠ 0)
    (hmax : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 * Maximum 4 y < Maximum 4 (y + ε • v) + Maximum 4 (y + (-ε) • v)) :
    preact nt n y = 0 ∨ preact nt c y = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨hn, hc⟩ := hne
  have hrows : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, |ε * lin (nt.A j) v| < |lin (nt.A j) y| :=
    Filter.eventually_all.2 fun j => eventually_small _ (abs_pos.2 (hrow j))
  have hsn := eventually_small (slopeAt nt n y v) (abs_pos.2 hn)
  have hsc := eventually_small (slopeAt nt c y v) (abs_pos.2 hc)
  obtain ⟨ε, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hεpos⟩ :=
    ((((hrows.and hsn).and hsc).and hmax).and self_mem_nhdsWithin).exists
  have hε : (0 : ℝ) < ε := hεpos
  have h1' : ∀ j, |(-ε) * lin (nt.A j) v| < |lin (nt.A j) y| := by
    intro j
    rw [neg_mul, abs_neg]
    exact h1 j
  have key : ∀ k, (preact nt k (y + ε • v) = preact nt k y + ε * slopeAt nt k y v) ∧
      preact nt k (y + (-ε) • v) = preact nt k y - ε * slopeAt nt k y v := by
    intro k
    refine ⟨preact_line nt k y v ε h1, ?_⟩
    rw [preact_line nt k y v (-ε) h1']
    ring
  have e0 := h y
  have ep := h (y + ε • v)
  have em := h (y + (-ε) • v)
  rw [eval_eq_preact, sum3 _ hnm hnc hmc] at e0 ep em
  rw [(key n).1, (key m).1, (key c).1] at ep
  rw [(key n).2, (key m).2, (key c).2] at em
  have zn := C73.relu_second_diff_zero (Or.inl h2)
  have zc := C73.relu_second_diff_zero (Or.inl h3)
  have zn' : nt.d n * (relu (preact nt n y + ε * slopeAt nt n y v) +
      relu (preact nt n y - ε * slopeAt nt n y v)) = nt.d n * (2 * relu (preact nt n y)) := by
    rw [zn]
  have zc' : nt.d c * (relu (preact nt c y + ε * slopeAt nt c y v) +
      relu (preact nt c y - ε * slopeAt nt c y v)) = nt.d c * (2 * relu (preact nt c y)) := by
    rw [zc]
  have zm := relu_second_diff_nonneg (preact nt m y) (ε * slopeAt nt m y v)
  have : nt.d m * (relu (preact nt m y + ε * slopeAt nt m y v) +
      relu (preact nt m y - ε * slopeAt nt m y v)) ≤ nt.d m * (2 * relu (preact nt m y)) :=
    mul_le_mul_of_nonpos_left zm hdm.le
  linarith [zn', zc', this, h4, ep, em, e0]

/-- At a point of the open tie cone `x_a = x_b > x_c', x_d'` the maximum has a strict convex
crease along `e_a - e_b`. -/
lemma max_crease (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d')
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * Maximum 4 y <
      Maximum 4 (y + ε • (unitVec a - unitVec b)) +
        Maximum 4 (y + (-ε) • (unitVec a - unitVec b)) := by
  have hgap : 0 < y a - max (y c') (y d') := sub_pos.2 (max_lt hc hd)
  filter_upwards [Ioo_mem_nhdsWithin_Ioi' hgap] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hm1 := max_lt_iff.1 (show max (y c') (y d') < y a - ε by linarith)
  have hM0 : Maximum 4 y = y a := by
    refine Maximum_eq_of _ _ a rfl (fun k => ?_)
    rcases hcov k with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact hy.symm.le
    · exact hc.le
    · exact hd.le
  have coord : ∀ (t : ℝ) (k : Fin 4), (y + t • (unitVec a - unitVec b)) k =
      y k + t * ((if k = a then 1 else 0) - (if k = b then 1 else 0)) := by
    intro t k
    simp [unitVec]
  have hM1 : Maximum 4 (y + ε • (unitVec a - unitVec b)) = y a + ε := by
    refine Maximum_eq_of _ _ a (by rw [coord]; simp [hab]) (fun k => ?_)
    rw [coord]
    rcases hcov k with rfl | rfl | rfl | rfl
    · simp [hab]
    · simp [hab.symm]; linarith
    · simp [hac.symm, hbc.symm]; linarith
    · simp [had.symm, hbd.symm]; linarith
  have hM2 : Maximum 4 (y + (-ε) • (unitVec a - unitVec b)) = y a + ε := by
    refine Maximum_eq_of _ _ b (by rw [coord]; simp [hab.symm, hy]) (fun k => ?_)
    rw [coord]
    rcases hcov k with rfl | rfl | rfl | rfl
    · simp [hab]; linarith
    · simp [hab.symm, hy]
    · simp [hac.symm, hbc.symm]; linarith
    · simp [had.symm, hbd.symm]; linarith
  rw [hM0, hM1, hM2]
  linarith

lemma preact_diag_one (nt : ZNet 4 h₁ 3) (k : Fin 3) : preact nt k (diag 1) = nt.Tp k := by
  unfold preact ZNet.Tp
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_diag, one_mul]
  change nt.W k j * relu (nt.s j) = nt.W k j * pick (nt.s j) (nt.s j) 0
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, relu_of_nonpos hs.le]
  · rw [pick_zero hs, hs, relu_of_nonpos le_rfl]
  · rw [pick_pos hs, relu_of_nonneg hs.le]

/-- **The comparison neuron vanishes on the open cross tie cones of positive maximum.** -/
theorem gate_zero_cross (nt : ZNet 4 h₁ 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m < 0)
    (hTn : 0 < nt.Tp n) (hTc : nt.Tp c = 0)
    (a b c' d' : Fin 4) (hab : a ≠ b) (hac : a ≠ c') (had : a ≠ d')
    (hbc : b ≠ c') (hbd : b ≠ d') (hcd : c' ≠ d')
    (hcov : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c' ∨ i = d')
    (hfr : ∀ j, nt.s j = 0 → ∀ y : Point 4, y a = y b → y c' < y a → y d' < y a →
      lin (nt.A j) y ≠ 0)
    (y : Point 4) (hy : y a = y b) (hc : y c' < y a) (hd : y d' < y a) (hpos : 0 < y a) :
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
    intro t h0 h1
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
    · have hl : lin (nt.A j) y ≠ 0 := hfr j hs y hy hc hd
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
    intro t h0 h1 htE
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
    have pick : ∃ t, 0 ≤ t ∧ t < 1 ∧ t ∉ E ∧ dist t t0 < δ := by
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
    obtain ⟨t, ht0, ht1, htE, hdist⟩ := pick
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

end MaxCaterpillar.Fiber.WipNormal73z2
