import research.sN.tr_two_layers.Defs
import research.sN.tr_two_layers.S_Basics
import research.sN.tr_two_layers.T_LaplaceFd
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Lane T, step T2: Lemma 5 and Proposition 6 (the transform of a source)

Lemma 5: if `j ∈ J` and `u_{j+1} ≥ 0`, then `G_J(u) = 0` (pair `S` with `S ∪ {j}`).

Proposition 6: for `(w, z)` polarized by `J` (eq. (3.2)),
`∫ e^{w u₀ + ∑ z_j u_{j+1}} G_J(u) du = w^{m-2} / ∏_j z_j (w − z_j)`.

Route.  By Lemma 5 the integrand equals `∑_{S ⊆ J} (−1)^|S| g_S`, where
`g_S = 1[u_{j+1} < 0 ∀ j ∈ J] · e^{⟨ξ,u⟩} · relu(−u₀ − A_S(u)) ≥ 0`.  Each `g_S` is handled with
Tonelli: integrate `u₀` first (eq. (3.4), `T2_lintegral_exp_mul_relu`), then the remaining
integrand is a product of one-variable functions `T2_phi` whose integrals are
`1/(z_j − w)` (`j ∈ S`), `1/z_j` (`j ∈ J \ S`) and `w/(z_j(w − z_j))` (`j ∉ J`).  The alternating
sum over `S` factorizes (`Finset.prod_add`) to `w^{m-2} / ∏_j z_j (w − z_j)`.
-/

open BigOperators MeasureTheory Set Filter Topology

namespace MaxCaterpillar.TR

theorem T2_continuous_relu : Continuous relu := continuous_const.max continuous_id

theorem T2_relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht

theorem T2_relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht

/-! ### Lemma 5 -/

theorem source_eq_zero_of_nonneg (m : ℕ) (J : Finset (Fin m)) (u : Fin (m + 1) → ℝ)
    (j : Fin m) (hj : j ∈ J) (hu : 0 ≤ u (Fin.succ j)) : source m J u = 0 := by
  unfold source
  rw [← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.not_mem_erase j J),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun S hS => ?_)
  have hjS : j ∉ S := fun h => Finset.not_mem_erase j J (Finset.mem_powerset.1 hS h)
  have h2 : relu (u (Fin.succ j)) = u (Fin.succ j) := T2_relu_of_nonneg hu
  have h1 : ∑ k in Finset.univ \ S, relu (u (Fin.succ k)) =
      u (Fin.succ j) + ∑ k in Finset.univ \ insert j S, relu (u (Fin.succ k)) := by
    have hj' : j ∉ Finset.univ \ insert j S :=
      fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self j S)
    rw [← h2, ← Finset.sum_insert (f := fun k => relu (u (Fin.succ k))) hj']
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk
      simp [hjS]
    · simp [hk]
  rw [Finset.card_insert_of_not_mem hjS, Finset.sum_insert hjS, h1]
  have h3 : -u 0 - (u (Fin.succ j) + ∑ k in S, u (Fin.succ k)) -
        ∑ k in Finset.univ \ insert j S, relu (u (Fin.succ k)) =
      -u 0 - ∑ k in S, u (Fin.succ k) -
        (u (Fin.succ j) + ∑ k in Finset.univ \ insert j S, relu (u (Fin.succ k))) := by ring
  rw [h3]
  ring

/-! ### One-variable integrals -/

/-- `∫_{s > A} (s − A) e^{−ws} ds = e^{−wA}/w²`. -/
theorem T2_integral_sub_mul_exp (w : ℝ) (hw : 0 < w) (A : ℝ) :
    IntegrableOn (fun s => (s - A) * Real.exp (-(w * s))) (Ioi A) ∧
      ∫ s in Ioi A, (s - A) * Real.exp (-(w * s)) = Real.exp (-(w * A)) / w ^ 2 := by
  have hw' : w ≠ 0 := hw.ne'
  have hderiv : ∀ s ∈ Ici A,
      HasDerivAt (fun s => -(((s - A) / w + 1 / w ^ 2) * Real.exp (-(w * s))))
        ((s - A) * Real.exp (-(w * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -(w * s)) (-w) s := by
      simpa using ((hasDerivAt_id s).const_mul w).neg
    have h2 : HasDerivAt (fun s => (s - A) / w + 1 / w ^ 2) (1 / w) s :=
      (((hasDerivAt_id' s).sub_const A).div_const w).add_const _
    convert (h2.mul h1.exp).neg using 1
    field_simp
    ring
  have hlim : Tendsto (fun s => -(((s - A) / w + 1 / w ^ 2) * Real.exp (-(w * s))))
      atTop (𝓝 0) := by
    have he : Tendsto (fun s => Real.exp (-(w * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hw tendsto_id))
    have hse : Tendsto (fun s => s * Real.exp (-(w * s))) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_0 1 w hw).congr' ?_
      filter_upwards with s
      rw [Real.rpow_one, neg_mul]
    have h := ((hse.const_mul (1 / w)).add (he.const_mul (1 / w ^ 2 - A / w))).neg
    rw [mul_zero, mul_zero, add_zero, neg_zero] at h
    refine h.congr (fun s => ?_)
    ring
  have hpos : ∀ s ∈ Ioi A, 0 ≤ (s - A) * Real.exp (-(w * s)) :=
    fun s hs => mul_nonneg (sub_nonneg.2 (le_of_lt hs)) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  ring

/-- Eq. (3.4): `∫ e^{w t} relu(−t − A) dt = e^{−wA}/w²` for `w > 0`. -/
theorem T2_lintegral_exp_mul_relu (w : ℝ) (hw : 0 < w) (A : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (w * t) * relu (-t - A)) =
      ENNReal.ofReal (Real.exp (-(w * A)) / w ^ 2) := by
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (w * t) * relu (-t - A))) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (T2_continuous_relu.comp (continuous_neg.sub continuous_const))
  obtain ⟨hint, hval⟩ := T2_integral_sub_mul_exp w hw A
  calc ∫⁻ t, ENNReal.ofReal (Real.exp (w * t) * relu (-t - A))
      = ∫⁻ t, ENNReal.ofReal (Real.exp (w * -t) * relu (-(-t) - A)) :=
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hmeas).symm
    _ = ∫⁻ t, (Ioi A).indicator
          (fun s => ENNReal.ofReal ((s - A) * Real.exp (-(w * s)))) t := by
        congr 1
        funext t
        by_cases h : A < t
        · rw [Set.indicator_of_mem (show t ∈ Ioi A from h), neg_neg,
            T2_relu_of_nonneg (show (0 : ℝ) ≤ t - A by linarith), mul_neg]
          congr 1
          ring
        · rw [Set.indicator_of_not_mem (show t ∉ Ioi A from h), neg_neg,
            T2_relu_of_nonpos (show t - A ≤ 0 by linarith), mul_zero, ENNReal.ofReal_zero]
    _ = ∫⁻ s in Ioi A, ENNReal.ofReal ((s - A) * Real.exp (-(w * s))) :=
        lintegral_indicator _ measurableSet_Ioi
    _ = _ := by
        rw [← hval]
        refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.eventually_of_forall
          fun s hs => mul_nonneg (sub_nonneg.2 (le_of_lt hs)) (Real.exp_pos _).le)

/-! ### The coordinate factors -/

/-- The support factor of a tail coordinate: `1[t < 0]` if `j ∈ J`, else `1`. -/
noncomputable def T2_chi {m : ℕ} (J : Finset (Fin m)) (j : Fin m) (t : ℝ) : ℝ :=
  if j ∈ J then (if t < 0 then 1 else 0) else 1

theorem T2_chi_nonneg {m : ℕ} (J : Finset (Fin m)) (j : Fin m) (t : ℝ) : 0 ≤ T2_chi J j t := by
  unfold T2_chi
  split_ifs <;> norm_num

theorem T2_measurable_chi {m : ℕ} (J : Finset (Fin m)) (j : Fin m) :
    Measurable (T2_chi J j) := by
  show Measurable (fun t => T2_chi J j t)
  by_cases hj : j ∈ J
  · simp only [T2_chi, if_pos hj]
    exact Measurable.ite (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))
      measurable_const measurable_const
  · simp only [T2_chi, if_neg hj]
    exact measurable_const

theorem T2_continuous_sel {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    Continuous (fun t : ℝ => if j ∈ S then t else relu t) := by
  by_cases hj : j ∈ S
  · simp only [if_pos hj]
    exact continuous_id
  · simp only [if_neg hj]
    exact T2_continuous_relu

/-- The one-variable factor of coordinate `j` after integrating out the root. -/
noncomputable def T2_phi {m : ℕ} (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) (j : Fin m)
    (t : ℝ) : ℝ :=
  T2_chi J j t * Real.exp (z j * t - w * (if j ∈ S then t else relu t))

theorem T2_phi_nonneg {m : ℕ} (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) (j : Fin m)
    (t : ℝ) : 0 ≤ T2_phi J S w z j t :=
  mul_nonneg (T2_chi_nonneg J j t) (Real.exp_pos _).le

theorem T2_measurable_phi {m : ℕ} (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) (j : Fin m) :
    Measurable (T2_phi J S w z j) :=
  (T2_measurable_chi J j).mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
    (continuous_const.mul (T2_continuous_sel S j)))).measurable

/-- The value of the integral of `T2_phi`. -/
noncomputable def T2_c {m : ℕ} (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) (j : Fin m) : ℝ :=
  if j ∈ S then 1 / (z j - w) else if j ∈ J then 1 / z j else w / (z j * (w - z j))

theorem T2_c_pos {m : ℕ} {J S : Finset (Fin m)} (hS : S ⊆ J) {w : ℝ} {z : Fin m → ℝ}
    (h : Polarized J w z) (j : Fin m) : 0 < T2_c J S w z j := by
  obtain ⟨hw, hJ, hnJ⟩ := h
  unfold T2_c
  split_ifs with h1 h2
  · exact one_div_pos.2 (sub_pos.2 (hJ j (hS h1)))
  · exact one_div_pos.2 (hw.trans (hJ j h2))
  · obtain ⟨hz0, hzw⟩ := hnJ j h2
    exact div_pos hw (mul_pos hz0 (sub_pos.2 hzw))

theorem T2_lintegral_phi {m : ℕ} (J S : Finset (Fin m)) (hS : S ⊆ J) (w : ℝ) (z : Fin m → ℝ)
    (h : Polarized J w z) (j : Fin m) :
    ∫⁻ t, ENNReal.ofReal (T2_phi J S w z j t) = ENNReal.ofReal (T2_c J S w z j) := by
  obtain ⟨hw, hJ, hnJ⟩ := h
  by_cases hjS : j ∈ S
  · have hjJ : j ∈ J := hS hjS
    have hzw : 0 < z j - w := sub_pos.2 (hJ j hjJ)
    have hpt : ∀ t, ENNReal.ofReal (T2_phi J S w z j t) = T1_factor (z j - w) 0 t := by
      intro t
      unfold T2_phi T2_chi T1_factor
      rw [if_pos hjJ, if_pos hjS, neg_zero]
      by_cases ht : t < 0
      · rw [if_pos ht, if_pos ht, one_mul]
        congr 2
        ring
      · rw [if_neg ht, if_neg ht, zero_mul, ENNReal.ofReal_zero]
    rw [lintegral_congr hpt, T1_lintegral_factor _ hzw, T2_c, if_pos hjS, mul_zero, neg_zero,
      Real.exp_zero]
  · by_cases hjJ : j ∈ J
    · have hz : 0 < z j := hw.trans (hJ j hjJ)
      have hpt : ∀ t, ENNReal.ofReal (T2_phi J S w z j t) = T1_factor (z j) 0 t := by
        intro t
        unfold T2_phi T2_chi T1_factor
        rw [if_pos hjJ, if_neg hjS, neg_zero]
        by_cases ht : t < 0
        · rw [if_pos ht, if_pos ht, one_mul, T2_relu_of_nonpos ht.le, mul_zero, sub_zero]
        · rw [if_neg ht, if_neg ht, zero_mul, ENNReal.ofReal_zero]
      rw [lintegral_congr hpt, T1_lintegral_factor _ hz, T2_c, if_neg hjS, if_pos hjJ, mul_zero,
        neg_zero, Real.exp_zero]
    · obtain ⟨hz, hzw⟩ := hnJ j hjJ
      have hwz : 0 < w - z j := sub_pos.2 hzw
      have hpt : ∀ t, ENNReal.ofReal (T2_phi J S w z j t) = T1_factor (z j) 0 t +
          (Ici 0).indicator (fun t => ENNReal.ofReal (Real.exp (-((w - z j) * t)))) t := by
        intro t
        unfold T2_phi T2_chi T1_factor
        rw [if_neg hjJ, if_neg hjS, one_mul, neg_zero]
        by_cases ht : t < 0
        · rw [if_pos ht, Set.indicator_of_not_mem
            (show t ∉ Ici (0 : ℝ) from fun h' => absurd (mem_Ici.1 h') (not_le.2 ht)), add_zero,
            T2_relu_of_nonpos ht.le, mul_zero, sub_zero]
        · rw [if_neg ht, Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from mem_Ici.2 (not_lt.1 ht)),
            zero_add, T2_relu_of_nonneg (not_lt.1 ht)]
          congr 2
          ring
      rw [lintegral_congr hpt, lintegral_add_left (T1_measurable_factor _ _),
        T1_lintegral_factor _ hz, lintegral_indicator _ measurableSet_Ici,
        ← set_lintegral_congr Ioi_ae_eq_Ici, (T1_lintegral_exp_neg_mul_Ioi _ hwz 0),
        ← ENNReal.ofReal_add (div_nonneg (Real.exp_pos _).le hz.le)
          (div_nonneg (Real.exp_pos _).le hwz.le), T2_c, if_neg hjS, if_neg hjJ]
      congr 1
      have hz' : z j ≠ 0 := hz.ne'
      have hwz' : w - z j ≠ 0 := hwz.ne'
      simp only [mul_zero, neg_zero, Real.exp_zero]
      field_simp

/-! ### Tonelli in the root coordinate -/

theorem T2_lintegral_cons {m : ℕ} (F : (Fin (m + 1) → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ u, F u = ∫⁻ v : Fin m → ℝ, ∫⁻ t : ℝ, F (Fin.cons t v) := by
  have hm : Measurable (fun p : ℝ × (Fin m → ℝ) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p)) :=
    hF.comp (MeasurableEquiv.measurable _)
  rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod,
    lintegral_prod_symm _ hm.aemeasurable]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero']

/-! ### The nonnegative pieces `g_S` -/

/-- `g_S(u) = 1[u_{j+1} < 0 ∀ j ∈ J] · e^{⟨(w,z),u⟩} · relu(−u₀ − ∑_{S} u − ∑_{∉S} relu u)`. -/
noncomputable def T2_g (m : ℕ) (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ)
    (u : Fin (m + 1) → ℝ) : ℝ :=
  (∏ j, T2_chi J j (u (Fin.succ j))) *
    (Real.exp (∑ i, (Fin.cons w z : Fin (m + 1) → ℝ) i * u i) *
      relu (-(u 0) - ∑ j in S, u (Fin.succ j) - ∑ j in Finset.univ \ S, relu (u (Fin.succ j))))

theorem T2_g_nonneg (m : ℕ) (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ)
    (u : Fin (m + 1) → ℝ) : 0 ≤ T2_g m J S w z u :=
  mul_nonneg (Finset.prod_nonneg (fun j _ => T2_chi_nonneg J j _))
    (mul_nonneg (Real.exp_pos _).le (le_max_left _ _))

theorem T2_measurable_g (m : ℕ) (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) :
    Measurable (T2_g m J S w z) := by
  have h1 : Measurable (fun u : Fin (m + 1) → ℝ => ∏ j, T2_chi J j (u (Fin.succ j))) :=
    Finset.measurable_prod _ (fun j _ => (T2_measurable_chi J j).comp (measurable_pi_apply _))
  have h2 : Continuous (fun u : Fin (m + 1) → ℝ =>
      Real.exp (∑ i, (Fin.cons w z : Fin (m + 1) → ℝ) i * u i) *
        relu (-(u 0) - ∑ j in S, u (Fin.succ j) -
          ∑ j in Finset.univ \ S, relu (u (Fin.succ j)))) := by
    refine (Real.continuous_exp.comp (continuous_finset_sum _
      (fun i _ => continuous_const.mul (continuous_apply i)))).mul
      (T2_continuous_relu.comp ?_)
    refine ((continuous_apply 0).neg.sub ?_).sub ?_
    · exact continuous_finset_sum _ (fun j _ => continuous_apply _)
    · exact continuous_finset_sum _ (fun j _ => T2_continuous_relu.comp (continuous_apply _))
  exact h1.mul h2.measurable

/-- The integrand of the transform of a source is the signed sum of the `g_S` (Lemma 5). -/
theorem T2_integrand_eq (m : ℕ) (J : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ)
    (u : Fin (m + 1) → ℝ) :
    Real.exp (∑ i, (Fin.cons w z : Fin (m + 1) → ℝ) i * u i) * source m J u =
      ∑ S in J.powerset, (-1 : ℝ) ^ S.card * T2_g m J S w z u := by
  by_cases h : ∀ j ∈ J, u (Fin.succ j) < 0
  · have hchi : ∏ j, T2_chi J j (u (Fin.succ j)) = 1 := by
      refine Finset.prod_eq_one (fun j _ => ?_)
      unfold T2_chi
      by_cases hj : j ∈ J
      · rw [if_pos hj, if_pos (h j hj)]
      · rw [if_neg hj]
    unfold T2_g source
    rw [hchi, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  · push_neg at h
    obtain ⟨j, hj, hu⟩ := h
    rw [source_eq_zero_of_nonneg m J u j hj hu, mul_zero]
    symm
    refine Finset.sum_eq_zero (fun S _ => ?_)
    have h0 : ∏ k, T2_chi J k (u (Fin.succ k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j)
        (by unfold T2_chi; rw [if_pos hj, if_neg (not_lt.2 hu)])
    unfold T2_g
    rw [h0, zero_mul, mul_zero]

theorem T2_g_cons {m : ℕ} (J S : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ) (t : ℝ)
    (v : Fin m → ℝ) :
    T2_g m J S w z (Fin.cons t v) =
      ((∏ j, T2_chi J j (v j)) * Real.exp (∑ j, z j * v j)) *
        (Real.exp (w * t) *
          relu (-t - (∑ j in S, v j + ∑ j in Finset.univ \ S, relu (v j)))) := by
  unfold T2_g
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [sub_sub, Real.exp_add]
  ring

theorem T2_A_eq {m : ℕ} (S : Finset (Fin m)) (v : Fin m → ℝ) :
    ∑ j in S, v j + ∑ j in Finset.univ \ S, relu (v j) =
      ∑ j, (if j ∈ S then v j else relu (v j)) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm (∑ j in S, v j)]
  congr 1
  · exact Finset.sum_congr rfl (fun j hj => (if_neg (Finset.mem_sdiff.1 hj).2).symm)
  · exact Finset.sum_congr rfl (fun j hj => (if_pos hj).symm)

theorem T2_factor_eq {m : ℕ} (J S : Finset (Fin m)) (w : ℝ) (z v : Fin m → ℝ) :
    (∏ j, T2_chi J j (v j)) * Real.exp (∑ j, z j * v j) *
        Real.exp (-(w * (∑ j in S, v j + ∑ j in Finset.univ \ S, relu (v j)))) =
      ∏ j, T2_phi J S w z j (v j) := by
  rw [T2_A_eq, mul_assoc, ← Real.exp_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  unfold T2_phi
  congr 2

theorem T2_lintegral_g (m : ℕ) (J S : Finset (Fin m)) (hS : S ⊆ J) (w : ℝ) (z : Fin m → ℝ)
    (h : Polarized J w z) :
    ∫⁻ u, ENNReal.ofReal (T2_g m J S w z u) =
      ENNReal.ofReal ((∏ j, T2_c J S w z j) * (1 / w ^ 2)) := by
  have hw := h.1
  rw [T2_lintegral_cons (fun u => ENNReal.ofReal (T2_g m J S w z u))
    (ENNReal.measurable_ofReal.comp (T2_measurable_g m J S w z))]
  have inner : ∀ v : Fin m → ℝ, ∫⁻ t, ENNReal.ofReal (T2_g m J S w z (Fin.cons t v)) =
      (∏ j, ENNReal.ofReal (T2_phi J S w z j (v j))) * ENNReal.ofReal (1 / w ^ 2) := by
    intro v
    have hP : 0 ≤ (∏ j, T2_chi J j (v j)) * Real.exp (∑ j, z j * v j) :=
      mul_nonneg (Finset.prod_nonneg (fun j _ => T2_chi_nonneg J j (v j))) (Real.exp_pos _).le
    simp_rw [T2_g_cons, ENNReal.ofReal_mul hP]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, T2_lintegral_exp_mul_relu w hw,
      ← ENNReal.ofReal_mul hP,
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ => T2_phi_nonneg J S w z j (v j)),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => T2_phi_nonneg J S w z j (v j))),
      ← T2_factor_eq]
    congr 1
    ring
  rw [lintegral_congr inner, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hprod := T1_lintegral_fin_prod_eq_prod (fun j t => ENNReal.ofReal (T2_phi J S w z j t))
    (fun j => ENNReal.measurable_ofReal.comp (T2_measurable_phi J S w z j))
  simp only [] at hprod
  rw [hprod, Finset.prod_congr rfl (fun j _ => T2_lintegral_phi J S hS w z h j),
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (T2_c_pos hS h j).le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => (T2_c_pos hS h j).le))]

theorem T2_integral_g (m : ℕ) (J S : Finset (Fin m)) (hS : S ⊆ J) (w : ℝ) (z : Fin m → ℝ)
    (h : Polarized J w z) :
    Integrable (T2_g m J S w z) ∧
      ∫ u, T2_g m J S w z u = (∏ j, T2_c J S w z j) * (1 / w ^ 2) := by
  have hnn : 0 ≤ᵐ[volume] T2_g m J S w z :=
    Filter.eventually_of_forall (fun u => T2_g_nonneg m J S w z u)
  have hmeas : AEStronglyMeasurable (T2_g m J S w z) volume :=
    (T2_measurable_g m J S w z).aestronglyMeasurable
  have hl := T2_lintegral_g m J S hS w z h
  have hc : 0 ≤ (∏ j, T2_c J S w z j) * (1 / w ^ 2) :=
    mul_nonneg (Finset.prod_nonneg (fun j _ => (T2_c_pos hS h j).le))
      (one_div_nonneg.2 (sq_nonneg w))
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hl]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl, ENNReal.toReal_ofReal hc]

/-! ### The alternating sum -/

theorem T2_alt_sum {m : ℕ} (J : Finset (Fin m)) (a b : Fin m → ℝ) :
    ∑ S in J.powerset, (-1 : ℝ) ^ S.card * ((∏ j in S, a j) * ∏ j in J \ S, b j) =
      ∏ j in J, (b j - a j) := by
  rw [show (∏ j in J, (b j - a j)) = ∏ j in J, (-a j + b j) from
    Finset.prod_congr rfl (fun j _ => by ring), Finset.prod_add]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hneg : (∏ j in S, -a j) = (-1 : ℝ) ^ S.card * ∏ j in S, a j := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => by ring)
  rw [hneg]
  ring

theorem T2_prod_c {m : ℕ} (J S : Finset (Fin m)) (hS : S ⊆ J) (w : ℝ) (z : Fin m → ℝ) :
    ∏ j, T2_c J S w z j =
      (∏ j in Finset.univ \ J, w / (z j * (w - z j))) *
        ((∏ j in J \ S, 1 / z j) * ∏ j in S, 1 / (z j - w)) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ J), ← Finset.prod_sdiff hS]
  congr 1
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    have hjJ := (Finset.mem_sdiff.1 hj).2
    rw [T2_c, if_neg (fun h' => hjJ (hS h')), if_neg hjJ]
  · congr 1
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [T2_c, if_neg (Finset.mem_sdiff.1 hj).2, if_pos (Finset.mem_sdiff.1 hj).1]
    · exact Finset.prod_congr rfl (fun j hj => if_pos hj)

theorem T2_final_algebra {m : ℕ} (J : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ)
    (h : Polarized J w z) :
    ∑ S in J.powerset, (-1 : ℝ) ^ S.card * ((∏ j, T2_c J S w z j) * (1 / w ^ 2)) =
      chainFactor m w z := by
  obtain ⟨hw, hJ, -⟩ := h
  have step1 : ∀ S ∈ J.powerset,
      (-1 : ℝ) ^ S.card * ((∏ j, T2_c J S w z j) * (1 / w ^ 2)) =
        ((∏ j in Finset.univ \ J, w / (z j * (w - z j))) * (1 / w ^ 2)) *
          ((-1) ^ S.card * ((∏ j in S, 1 / (z j - w)) * ∏ j in J \ S, 1 / z j)) := by
    intro S hS
    rw [T2_prod_c J S (Finset.mem_powerset.1 hS)]
    ring
  rw [Finset.sum_congr rfl step1, ← Finset.mul_sum, T2_alt_sum]
  have hJ' : ∀ j ∈ J, 1 / z j - 1 / (z j - w) = w / (z j * (w - z j)) := by
    intro j hj
    have h1 : z j ≠ 0 := (hw.trans (hJ j hj)).ne'
    have h2 : z j - w ≠ 0 := (sub_pos.2 (hJ j hj)).ne'
    have h3 : w - z j ≠ 0 := by
      intro h'
      apply h2
      linarith
    field_simp
    ring
  rw [Finset.prod_congr rfl hJ']
  have hall : (∏ j in Finset.univ \ J, w / (z j * (w - z j))) *
      ∏ j in J, w / (z j * (w - z j)) = w ^ m / ∏ j, (z j * (w - z j)) := by
    rw [Finset.prod_sdiff (Finset.subset_univ J), Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hzp : w ^ ((m : ℤ) - 2) = w ^ m / w ^ 2 := by
    rw [zpow_sub₀ hw.ne', zpow_ofNat, zpow_two, sq]
  unfold chainFactor
  rw [hzp]
  calc (∏ j in Finset.univ \ J, w / (z j * (w - z j))) * (1 / w ^ 2) *
        ∏ j in J, w / (z j * (w - z j))
      = ((∏ j in Finset.univ \ J, w / (z j * (w - z j))) *
          ∏ j in J, w / (z j * (w - z j))) * (1 / w ^ 2) := by ring
    _ = (w ^ m / ∏ j, (z j * (w - z j))) * (1 / w ^ 2) := by rw [hall]
    _ = w ^ m / w ^ 2 / ∏ j, (z j * (w - z j)) := by ring

/-! ### Proposition 6 -/

theorem laplace_source (m : ℕ) (J : Finset (Fin m)) (w : ℝ) (z : Fin m → ℝ)
    (h : Polarized J w z) :
    LaplaceIntegrable (source m J) (Fin.cons w z) ∧
      laplace (source m J) (Fin.cons w z) = chainFactor m w z := by
  have hfun : (fun u => Real.exp (∑ i, (Fin.cons w z : Fin (m + 1) → ℝ) i * u i) *
      source m J u) = fun u => ∑ S in J.powerset, (-1 : ℝ) ^ S.card * T2_g m J S w z u :=
    funext (T2_integrand_eq m J w z)
  have hint : ∀ S ∈ J.powerset,
      Integrable (fun u => (-1 : ℝ) ^ S.card * T2_g m J S w z u) :=
    fun S hS => (T2_integral_g m J S (Finset.mem_powerset.1 hS) w z h).1.const_mul _
  refine ⟨?_, ?_⟩
  · unfold LaplaceIntegrable
    rw [hfun]
    exact integrable_finset_sum _ hint
  · unfold laplace
    rw [hfun, integral_finset_sum _ hint, ← T2_final_algebra J w z h]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [integral_mul_left, (T2_integral_g m J S (Finset.mem_powerset.1 hS) w z h).2]

/-! ### Sanity checks at `m = 1` -/

/-- `J = {0}`, `(w, z) = (1, 2)`: the transform is `1^{-1} / (2 · (1 − 2)) = −1/2`. -/
example : laplace (source 1 {0}) (Fin.cons 1 ![2]) = -1 / 2 := by
  have hpol : Polarized ({0} : Finset (Fin 1)) 1 ![2] := by
    refine ⟨by norm_num, fun j _ => ?_, fun j hj => absurd (Finset.mem_singleton.2 (Subsingleton.elim j 0)) hj⟩
    fin_cases j
    norm_num
  rw [(laplace_source 1 {0} 1 ![2] hpol).2]
  unfold chainFactor
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero]
  norm_num

/-- `J = ∅`, `(w, z) = (2, 1)`: the transform is `2^{-1} / (1 · (2 − 1)) = 1/2`. -/
example : laplace (source 1 ∅) (Fin.cons 2 ![1]) = 1 / 2 := by
  have hpol : Polarized (∅ : Finset (Fin 1)) 2 ![1] := by
    refine ⟨by norm_num, fun j hj => absurd hj (Finset.not_mem_empty j), fun j _ => ?_⟩
    fin_cases j
    norm_num
  rw [(laplace_source 1 ∅ 2 ![1] hpol).2]
  unfold chainFactor
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero]
  norm_num

/-- Lemma 5 at `m = 1`: `G₁(u, v) = 0` for `v ≥ 0`. -/
example (a b : ℝ) (hb : 0 ≤ b) : source 1 {0} ![a, b] = 0 :=
  source_eq_zero_of_nonneg 1 {0} ![a, b] 0 (Finset.mem_singleton_self 0) hb

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.source_eq_zero_of_nonneg
#print axioms MaxCaterpillar.TR.laplace_source
