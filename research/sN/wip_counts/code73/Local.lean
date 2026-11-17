import research.sN.wip_counts.code73.Defs

/-! # Local real analysis for the code-plane argument

* `sum_relu_local` : near `s = 0`, `Σ c_j σ(a_j + s w_j)` is `const + A s + K σ(s)` with the
  kink `K = Σ_{a_j = 0} c_j |w_j|`.
* `vertex` : a one-dimensional identity `σ(g(s)) - σ(h(s)) = B` with `g, h` of this local
  form forces the values at the vertex.
* `generic_ext` : a continuous function of `(y,z)` vanishing off finitely many lines vanishes.
* `odd_contra` : the odd part of a base preactivation along a linear plane is linear.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipCode73

open MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber BigOperators Filter Topology

/-! ## Local form of a sum of ReLUs along a line -/

lemma relu_line_zero (w s : ℝ) : relu (0 + s * w) = |w| * relu s - relu (-w) * s := by
  rw [zero_add]
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw, relu_of_nonpos (by linarith : -w ≤ 0)]
    rcases le_total 0 s with hs | hs
    · rw [relu_of_nonneg (mul_nonneg hs hw), relu_of_nonneg hs]; ring
    · rw [relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs hw), relu_of_nonpos hs]; ring
  · rw [abs_of_nonpos hw, relu_of_nonneg (by linarith : 0 ≤ -w)]
    rcases le_total 0 s with hs | hs
    · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hw), relu_of_nonneg hs]; ring
    · rw [relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hs hw), relu_of_nonpos hs]; ring

lemma relu_line_ev (a w : ℝ) (ha : a ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), relu (a + s * w) = relu a + (if 0 < a then w else 0) * s := by
  have hc : Continuous (fun s : ℝ => a + s * w) := continuous_const.add (continuous_id.mul continuous_const)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hev : ∀ᶠ s in 𝓝 (0 : ℝ), a + s * w < 0 := by
      have := (hc.tendsto 0).eventually (gt_mem_nhds (show a + 0 * w < 0 by simpa using hneg))
      exact this
    filter_upwards [hev] with s hs
    rw [relu_of_nonpos hs.le, relu_of_nonpos hneg.le, if_neg (not_lt.mpr hneg.le)]
    ring
  · have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < a + s * w := by
      have := (hc.tendsto 0).eventually (lt_mem_nhds (show 0 < a + 0 * w by simpa using hpos))
      exact this
    filter_upwards [hev] with s hs
    rw [relu_of_nonneg hs.le, relu_of_nonneg hpos.le, if_pos hpos]
    ring

/-- Local form of a finite sum of ReLUs along a line. -/
theorem sum_relu_local {ι : Type*} [Fintype ι] (c a w : ι → ℝ) :
    ∃ A : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), (∑ j, c j * relu (a j + s * w j)) =
      (∑ j, c j * relu (a j)) + A * s +
        (∑ j, if a j = 0 then c j * |w j| else 0) * relu s := by
  classical
  let Aj : ι → ℝ := fun j => if a j = 0 then -(c j * relu (-w j)) else
    c j * (if 0 < a j then w j else 0)
  refine ⟨∑ j, Aj j, ?_⟩
  have hj : ∀ j, ∀ᶠ s in 𝓝 (0 : ℝ), c j * relu (a j + s * w j) =
      c j * relu (a j) + Aj j * s + (if a j = 0 then c j * |w j| else 0) * relu s := by
    intro j
    by_cases h0 : a j = 0
    · refine Filter.eventually_of_forall (fun s => ?_)
      simp only [Aj, if_pos h0]
      rw [h0, relu_line_zero, relu_of_nonpos (le_refl (0 : ℝ))]
      ring
    · filter_upwards [relu_line_ev (a j) (w j) h0] with s hs
      simp only [Aj, if_neg h0]
      rw [hs]
      ring
  have hall := Filter.eventually_all.2 hj
  filter_upwards [hall] with s hs
  rw [Finset.sum_congr rfl (fun j _ => hs j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]

/-! ## Linearity of the first-layer preactivations -/

lemma pre1_line (U : Code) (r p v : Point 4) (s : ℝ) (j : Fin 7) :
    pre1 U r (p + s • v) j = pre1 U r p j + s * pre1 U r v j := by
  have hl : lin r (p + s • v) = lin r p + s * lin r v := by
    rw [lin_add_right, lin_smul_right]
  fin_cases j
  · show (p 0 + s * v 0) - (p 1 + s * v 1) = (p 0 - p 1) + s * (v 0 - v 1)
    ring
  · show (p 2 + s * v 2) - (p 3 + s * v 3) = (p 2 - p 3) + s * (v 2 - v 3)
    ring
  · show U 0 0 * (p 1 + s * v 1) + U 0 1 * (p 3 + s * v 3) =
      (U 0 0 * p 1 + U 0 1 * p 3) + s * (U 0 0 * v 1 + U 0 1 * v 3)
    ring
  · show -(U 0 0 * (p 1 + s * v 1) + U 0 1 * (p 3 + s * v 3)) =
      -(U 0 0 * p 1 + U 0 1 * p 3) + s * -(U 0 0 * v 1 + U 0 1 * v 3)
    ring
  · show U 1 0 * (p 1 + s * v 1) + U 1 1 * (p 3 + s * v 3) =
      (U 1 0 * p 1 + U 1 1 * p 3) + s * (U 1 0 * v 1 + U 1 1 * v 3)
    ring
  · show -(U 1 0 * (p 1 + s * v 1) + U 1 1 * (p 3 + s * v 3)) =
      -(U 1 0 * p 1 + U 1 1 * p 3) + s * -(U 1 0 * v 1 + U 1 1 * v 3)
    ring
  · exact hl

lemma pre1_add (U : Code) (r x x' : Point 4) (j : Fin 7) :
    pre1 U r (x + x') j = pre1 U r x j + pre1 U r x' j := by
  have h := pre1_line U r x x' 1 j
  rw [one_smul, one_mul] at h
  exact h

lemma pre1_neg (U : Code) (r x : Point 4) (j : Fin 7) : pre1 U r (-x) j = -pre1 U r x j := by
  have h := pre1_line U r 0 x (-1) j
  have h0 : pre1 U r 0 j = 0 := by
    fin_cases j <;> simp [pre1, cl, lin_zero_right]
  rw [h0, zero_add, neg_one_smul, zero_add] at h
  rw [h]
  ring

/-- Local form of a base preactivation along a line. -/
theorem bf_local (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (p v : Point 4) :
    ∃ A : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ), bf U r g (p + s • v) = bf U r g p + A * s +
      (∑ j, if pre1 U r p j = 0 then g j * |pre1 U r v j| else 0) * relu s := by
  obtain ⟨A, hA⟩ := sum_relu_local g (pre1 U r p) (pre1 U r v)
  refine ⟨A, ?_⟩
  filter_upwards [hA] with s hs
  unfold bf
  simp only [pre1_line]
  exact hs

lemma continuous_bf (U : Code) (r : Point 4) (g : Fin 7 → ℝ) : Continuous (bf U r g) := by
  unfold bf
  refine continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_relu.comp ?_))
  fin_cases j
  · exact (continuous_apply 0).sub (continuous_apply 1)
  · exact (continuous_apply 2).sub (continuous_apply 3)
  · exact (continuous_const.mul (continuous_apply 1)).add (continuous_const.mul (continuous_apply 3))
  · exact ((continuous_const.mul (continuous_apply 1)).add
      (continuous_const.mul (continuous_apply 3))).neg
  · exact (continuous_const.mul (continuous_apply 1)).add (continuous_const.mul (continuous_apply 3))
  · exact ((continuous_const.mul (continuous_apply 1)).add
      (continuous_const.mul (continuous_apply 3))).neg
  · show Continuous (fun x : Point 4 => lin r x)
    unfold lin
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))

/-! ## The one-dimensional vertex lemma -/

lemma exists_pos_of_ev {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℝ), P s) : ∃ s, 0 < s ∧ P s := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), P s := nhdsWithin_le_nhds h
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨s, hs, hs'⟩ := (h1.and h2).exists
  exact ⟨s, hs', hs⟩

lemma exists_neg_of_ev {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℝ), P s) : ∃ s, s < 0 ∧ P s := by
  have h1 : ∀ᶠ s in 𝓝[<] (0 : ℝ), P s := nhdsWithin_le_nhds h
  have h2 : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Set.Iio (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨s, hs, hs'⟩ := (h1.and h2).exists
  exact ⟨s, hs', hs⟩

/-- A function `A s + C σ(s)` vanishing near `0` has `A = C = 0`. -/
lemma coeff_zero {A C : ℝ} (h : ∀ᶠ s in 𝓝 (0 : ℝ), A * s + C * relu s = 0) : A = 0 ∧ C = 0 := by
  obtain ⟨s, hs, hP⟩ := exists_pos_of_ev h
  obtain ⟨s', hs', hP'⟩ := exists_neg_of_ev h
  rw [relu_of_nonneg hs.le] at hP
  rw [relu_of_nonpos hs'.le] at hP'
  have hA : A = 0 := by
    have : A * s' = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 hs'.ne
  refine ⟨hA, ?_⟩
  rw [hA] at hP
  have : C * s = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact h1
  · exact absurd h1 hs.ne'

lemma ev_pos_line {u A C : ℝ} (hu : 0 < u) : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < u + A * s + C * relu s := by
  have hc : Continuous (fun s : ℝ => u + A * s + C * relu s) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul continuous_relu)
  have h0 : 0 < u + A * 0 + C * relu 0 := by
    rw [relu_of_nonpos (le_refl (0 : ℝ))]; linarith
  exact (hc.tendsto 0).eventually (lt_mem_nhds h0)

lemma ev_neg_line {u A C : ℝ} (hu : u < 0) : ∀ᶠ s in 𝓝 (0 : ℝ), u + A * s + C * relu s < 0 := by
  have hc : Continuous (fun s : ℝ => u + A * s + C * relu s) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul continuous_relu)
  have h0 : u + A * 0 + C * relu 0 < 0 := by
    rw [relu_of_nonpos (le_refl (0 : ℝ))]; linarith
  exact (hc.tendsto 0).eventually (gt_mem_nhds h0)

/-- **Vertex lemma.** -/
theorem vertex {g0 h0 A A' C D B : ℝ} (hB : B ≠ 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ),
      relu (g0 + A * s + C * relu s) - relu (h0 + A' * s + D * relu s) = B) :
    (C ≠ D → D ≠ 0 → g0 = relu B) ∧ (C ≠ D → C ≠ 0 → h0 = relu (-B)) ∧
      (C ≠ 0 → D ≠ 0 → g0 - h0 = B) := by
  have h00 := h.self_of_nhds
  simp only [mul_zero, add_zero, relu_of_nonpos (le_refl (0 : ℝ))] at h00
  rcases lt_or_le 0 g0 with hg | hg <;> rcases lt_or_le 0 h0 with hh | hh
  · -- both active at the vertex
    rw [relu_of_nonneg hg.le, relu_of_nonneg hh.le] at h00
    have hCD : C = D := by
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (A - A') * s + (C - D) * relu s = 0 := by
        filter_upwards [h, ev_pos_line (A := A) (C := C) hg, ev_pos_line (A := A') (C := D) hh]
          with s hs h1 h2
        rw [relu_of_nonneg h1.le, relu_of_nonneg h2.le] at hs
        linarith
      have := (coeff_zero hev).2
      linarith
    refine ⟨fun hne => absurd hCD hne, fun hne => absurd hCD hne, fun _ _ => h00⟩
  · -- G active, H inactive
    rw [relu_of_nonneg hg.le, relu_of_nonpos hh] at h00
    have hgB : g0 = B := by linarith
    have hB' : 0 < B := by linarith
    have hh0 : C ≠ 0 → h0 = 0 := by
      intro hC
      by_contra hne
      have hneg : h0 < 0 := lt_of_le_of_ne hh hne
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), A * s + C * relu s = 0 := by
        filter_upwards [h, ev_pos_line (A := A) (C := C) hg, ev_neg_line (A := A') (C := D) hneg]
          with s hs h1 h2
        rw [relu_of_nonneg h1.le, relu_of_nonpos h2.le] at hs
        linarith
      exact hC (coeff_zero hev).2
    refine ⟨fun _ _ => by rw [relu_of_nonneg hB'.le]; exact hgB, fun _ hC => ?_,
      fun hC _ => by rw [hh0 hC]; linarith⟩
    rw [hh0 hC, relu_of_nonpos (by linarith : -B ≤ 0)]
  · -- G inactive, H active
    rw [relu_of_nonpos hg, relu_of_nonneg hh.le] at h00
    have hhB : h0 = -B := by linarith
    have hB' : B < 0 := by linarith
    have hg0 : D ≠ 0 → g0 = 0 := by
      intro hD
      by_contra hne
      have hneg : g0 < 0 := lt_of_le_of_ne hg hne
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), A' * s + D * relu s = 0 := by
        filter_upwards [h, ev_neg_line (A := A) (C := C) hneg, ev_pos_line (A := A') (C := D) hh]
          with s hs h1 h2
        rw [relu_of_nonpos h1.le, relu_of_nonneg h2.le] at hs
        linarith
      exact hD (coeff_zero hev).2
    refine ⟨fun _ hD => ?_, fun _ _ => by rw [relu_of_nonneg (by linarith : 0 ≤ -B)]; exact hhB,
      fun _ hD => by rw [hg0 hD]; linarith⟩
    rw [hg0 hD, relu_of_nonpos hB'.le]
  · -- both inactive: impossible
    rw [relu_of_nonpos hg, relu_of_nonpos hh] at h00
    exact absurd h00.symm (by simpa using hB)

/-! ## Vanishing off finitely many lines -/

lemma ev_ne_affine (c d : ℝ) (hd : c = 0 → d ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c + t * d ≠ 0 := by
  by_cases hc : c = 0
  · have hd' := hd hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hc, zero_add]
    exact mul_ne_zero (ne_of_gt ht) hd'
  · have hcont : Continuous (fun t : ℝ => c + t * d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have h0 : c + 0 * d ≠ 0 := by simpa using hc
    exact nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (isOpen_ne.mem_nhds h0))

lemma form_zero {a b w w' : ℝ} (hw : w ≠ w') (h : a * w + b = 0) (h' : a * w' + b = 0)
    (hab : a ≠ 0 ∨ b ≠ 0) : False := by
  have ha : a = 0 := by
    have : a * (w - w') = 0 := by linear_combination h - h'
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.mp h1) hw
  have hb : b = 0 := by rw [ha] at h; linarith
  rcases hab with h1 | h1
  · exact h1 ha
  · exact h1 hb

theorem generic_ext (F : ℝ → ℝ → ℝ) (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (a1 b1 a2 b2 : ℝ) (h1 : a1 ≠ 0 ∨ b1 ≠ 0) (h2 : a2 ≠ 0 ∨ b2 ≠ 0)
    (h : ∀ y z, z ≠ 0 → max y z ≠ 0 → a1 * y + b1 * z ≠ 0 → a2 * y + b2 * z ≠ 0 → F y z = 0)
    (y z : ℝ) : F y z = 0 := by
  -- choose a direction `(w, 1)` with `w ∈ {1, 2, 3}` on which both forms are nonzero
  have hw : ∃ w : ℝ, 1 ≤ w ∧ a1 * w + b1 ≠ 0 ∧ a2 * w + b2 ≠ 0 := by
    by_contra hno
    push_neg at hno
    have k1 := hno 1 le_rfl
    have k2 := hno 2 (by norm_num)
    have k3 := hno 3 (by norm_num)
    by_cases e1 : a1 * 1 + b1 = 0
    · by_cases e2 : a1 * 2 + b1 = 0
      · exact form_zero (by norm_num) e1 e2 h1
      · have f2 := k2 e2
        by_cases e3 : a1 * 3 + b1 = 0
        · exact form_zero (by norm_num) e1 e3 h1
        · exact form_zero (by norm_num) f2 (k3 e3) h2
    · have f1 := k1 e1
      by_cases e2 : a1 * 2 + b1 = 0
      · by_cases e3 : a1 * 3 + b1 = 0
        · exact form_zero (by norm_num) e2 e3 h1
        · exact form_zero (by norm_num) f1 (k3 e3) h2
      · exact form_zero (by norm_num) f1 (k2 e2) h2
  obtain ⟨w, hw1, hwa, hwb⟩ := hw
  have hc : Continuous (fun t : ℝ => F (y + w * t) (z + t)) :=
    hF.comp ((continuous_const.add (continuous_const.mul continuous_id)).prod_mk
      (continuous_const.add continuous_id))
  have hlim : Tendsto (fun t : ℝ => F (y + w * t) (z + t)) (𝓝[>] 0) (𝓝 (F y z)) := by
    have := hc.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t ≠ 0 := by
    have := ev_ne_affine z 1 (fun _ => one_ne_zero)
    filter_upwards [this] with t ht
    simpa using ht
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), max (y + w * t) (z + t) ≠ 0 := by
    rcases lt_or_le (max y z) 0 with hm | hm
    · have hcont : Continuous (fun t : ℝ => max (y + w * t) (z + t)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).max
          (continuous_const.add continuous_id)
      have h0 : max (y + w * 0) (z + 0) < 0 := by simpa using hm
      exact nhdsWithin_le_nhds (((hcont.tendsto 0).eventually (gt_mem_nhds h0)).mono
        fun t ht => ht.ne)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      apply ne_of_gt
      rcases le_total z y with hzy | hzy
      · rw [max_eq_left hzy] at hm
        have : y + w * t ≤ max (y + w * t) (z + t) := le_max_left _ _
        nlinarith
      · rw [max_eq_right hzy] at hm
        have : z + t ≤ max (y + w * t) (z + t) := le_max_right _ _
        linarith
  have ev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a1 * (y + w * t) + b1 * (z + t) ≠ 0 := by
    have := ev_ne_affine (a1 * y + b1 * z) (a1 * w + b1) (fun _ => hwa)
    filter_upwards [this] with t ht
    have e : a1 * (y + w * t) + b1 * (z + t) = a1 * y + b1 * z + t * (a1 * w + b1) := by ring
    rw [e]; exact ht
  have ev4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a2 * (y + w * t) + b2 * (z + t) ≠ 0 := by
    have := ev_ne_affine (a2 * y + b2 * z) (a2 * w + b2) (fun _ => hwb)
    filter_upwards [this] with t ht
    have e : a2 * (y + w * t) + b2 * (z + t) = a2 * y + b2 * z + t * (a2 * w + b2) := by ring
    rw [e]; exact ht
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (y + w * t) (z + t) = 0 := by
    filter_upwards [ev1, ev2, ev3, ev4] with t e1 e2 e3 e4
    exact h _ _ e1 e2 e3 e4
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm))

/-! ## The odd part along a linear plane -/

lemma bf_sub_neg (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (x : Point 4) :
    bf U r g x - bf U r g (-x) = ∑ j, g j * pre1 U r x j := by
  unfold bf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pre1_neg, ← mul_sub, relu_sub_relu_neg]

theorem odd_contra (U : Code) (r : Point 4) (g : Fin 7 → ℝ) (xP : ℝ → ℝ → Point 4)
    (hadd : ∀ y z y' z', xP (y + y') (z + z') = xP y z + xP y' z')
    (hneg : ∀ y z, xP (-y) (-z) = -xP y z) (F : ℝ → ℝ → ℝ)
    (hF : F 3 (-1) - F (-3) 1 + (F (-1) 2 - F 1 (-2)) ≠ F 2 1 - F (-2) (-1))
    (h : ∀ y z, bf U r g (xP y z) = F y z) : False := by
  have hodd : ∀ y z y' z', y' = -y → z' = -z →
      F y z - F y' z' = ∑ j, g j * pre1 U r (xP y z) j := by
    intro y z y' z' hy hz
    rw [← h, ← h, hy, hz, hneg, bf_sub_neg]
  have o1 := hodd 3 (-1) (-3) 1 (by norm_num) (by norm_num)
  have o2 := hodd (-1) 2 1 (-2) (by norm_num) (by norm_num)
  have o3 := hodd 2 1 (-2) (-1) (by norm_num) (by norm_num)
  have e : xP 2 1 = xP 3 (-1) + xP (-1) 2 := by
    rw [← hadd]; norm_num
  have hs : (∑ j, g j * pre1 U r (xP 2 1) j) =
      (∑ j, g j * pre1 U r (xP 3 (-1)) j) + ∑ j, g j * pre1 U r (xP (-1) 2) j := by
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pre1_add]
    ring
  apply hF
  rw [o1, o2, o3, hs]

lemma odd_relu_max :
    relu (max 3 (-1)) - relu (max (-3) 1) + (relu (max (-1) 2) - relu (max 1 (-2))) ≠
      relu (max 2 1) - relu (max (-2) (-1)) := by
  norm_num [relu]

lemma odd_relu_neg_max :
    relu (-max 3 (-1)) - relu (-max (-3) 1) + (relu (-max (-1) 2) - relu (-max 1 (-2))) ≠
      relu (-max 2 1) - relu (-max (-2) (-1)) := by
  norm_num [relu]

end MaxCaterpillar.Fiber.WipCode73
