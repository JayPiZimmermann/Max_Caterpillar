import research.sN.tr_two_layers.Defs
import research.sN.tr_two_layers.S_Basics
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Lane T, step T1: the transform of `Fd` (Lemma 4)

For `ξ` with positive coordinates,
`∫ e^{⟨ξ,x⟩} Fd(x) dx = 1 / ((∑ ξ) ∏ ξ)`.

Route (layer cake + Tonelli): for `s ≥ 0`, `s < Fd x ↔ ∀ i, x i < -s`, so
`ofReal (e^{⟨ξ,x⟩} Fd x) = ∫⁻_{s > 0} ∏ᵢ 1[xᵢ < -s] e^{ξᵢ xᵢ} ds`; swap the integrals
(`lintegral_lintegral_swap`), factor the inner integral over the pi space
(`T1_lintegral_fin_prod_eq_prod`, a `lintegral` version of `integral_fin_nat_prod_eq_prod`),
and evaluate `∫ 1[t < -s] e^{b t} dt = e^{-b s}/b` and `∫_{s>0} e^{-c s} ds = 1/c`.
-/

open BigOperators MeasureTheory Set Filter Topology

namespace MaxCaterpillar.TR

/-! ### Elementary facts about `Fd` -/

theorem T1_Fd_nonneg (m : ℕ) (x : Fin (m + 1) → ℝ) : 0 ≤ Fd m x := le_max_left _ _

theorem T1_Maximum_lt_iff (m : ℕ) (x : Fin (m + 1) → ℝ) (a : ℝ) :
    Maximum (m + 1) x < a ↔ ∀ i, x i < a := by
  unfold Maximum
  rw [Finset.sup'_lt_iff]
  simp

/-- For `s ≥ 0`: `s < Fd x` iff every coordinate is below `-s`. -/
theorem T1_lt_Fd_iff (m : ℕ) (x : Fin (m + 1) → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    s < Fd m x ↔ ∀ i, x i < -s := by
  rw [← T1_Maximum_lt_iff]
  show s < max 0 (-(Maximum (m + 1) x)) ↔ _
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (not_lt.mpr hs)
    · linarith
  · intro h
    right
    linarith

/-- `Fd` vanishes unless all coordinates are negative. -/
theorem Fd_eq_zero_of_nonneg (m : ℕ) (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (hi : 0 ≤ x i) :
    Fd m x = 0 := by
  refine le_antisymm ?_ (T1_Fd_nonneg m x)
  by_contra h
  push_neg at h
  have := (T1_lt_Fd_iff m x le_rfl).1 h i
  linarith

/-- On the negative orthant, `Fd x = min_i (-x_i)`. -/
theorem Fd_eq_min (m : ℕ) (x : Fin (m + 1) → ℝ) (hx : ∀ i, x i < 0) :
    Fd m x = Finset.univ.inf' Finset.univ_nonempty (fun i => -x i) := by
  have hM : Maximum (m + 1) x < 0 := (T1_Maximum_lt_iff m x 0).2 hx
  have h1 : Fd m x = -(Maximum (m + 1) x) := by
    show max 0 (-(Maximum (m + 1) x)) = _
    exact max_eq_right (by linarith)
  rw [h1]
  apply le_antisymm
  · refine Finset.le_inf' _ _ (fun i _ => ?_)
    have : x i ≤ Maximum (m + 1) x := Finset.le_sup' x (Finset.mem_univ i)
    linarith
  · have : Maximum (m + 1) x ≤ -(Finset.univ.inf' Finset.univ_nonempty (fun i => -x i)) := by
      refine Finset.sup'_le _ _ (fun i _ => ?_)
      have := Finset.inf'_le (fun i => -x i) (Finset.mem_univ i)
      linarith
    linarith

theorem T1_measurable_Fd (m : ℕ) : Measurable (Fd m) := (continuous_Fd m).measurable

/-! ### One-variable integrals -/

theorem T1_integral_exp_neg_mul_Ioi (c : ℝ) (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun y => Real.exp (-(c * y))) (Ioi a) ∧
      ∫ y in Ioi a, Real.exp (-(c * y)) = Real.exp (-(c * a)) / c := by
  have hc' : c ≠ 0 := hc.ne'
  have hderiv : ∀ y ∈ Ici a,
      HasDerivAt (fun y => -(Real.exp (-(c * y)) / c)) (Real.exp (-(c * y))) y := by
    intro y _
    have h1 : HasDerivAt (fun y => -(c * y)) (-c) y := by
      simpa using ((hasDerivAt_id y).const_mul c).neg
    have h2 := (h1.exp.div_const c).neg
    convert h2 using 1
    field_simp
  have hlim : Tendsto (fun y => -(Real.exp (-(c * y)) / c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y => -(c * y)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_id)
    have h2 : Tendsto (fun y => Real.exp (-(c * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.div_const c).neg
  have hpos : ∀ y ∈ Ioi a, 0 ≤ Real.exp (-(c * y)) := fun y _ => (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  ring

theorem T1_lintegral_exp_neg_mul_Ioi (c : ℝ) (hc : 0 < c) (a : ℝ) :
    ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-(c * y))) =
      ENNReal.ofReal (Real.exp (-(c * a)) / c) := by
  obtain ⟨hint, hval⟩ := T1_integral_exp_neg_mul_Ioi c hc a
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.eventually_of_forall fun y => (Real.exp_pos _).le)).symm

/-- The one-variable factor `1[t < -s] e^{b t}`. -/
noncomputable def T1_factor (b s t : ℝ) : ENNReal :=
  if t < -s then ENNReal.ofReal (Real.exp (b * t)) else 0

theorem T1_measurable_factor (b s : ℝ) : Measurable (T1_factor b s) := by
  unfold T1_factor
  refine Measurable.ite (measurableSet_Iio : MeasurableSet (Iio (-s))) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))

theorem T1_lintegral_factor (b : ℝ) (hb : 0 < b) (s : ℝ) :
    ∫⁻ t, T1_factor b s t = ENNReal.ofReal (Real.exp (-(b * s)) / b) := by
  calc ∫⁻ t, T1_factor b s t = ∫⁻ t, T1_factor b s (-t) :=
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
          (T1_measurable_factor b s)).symm
    _ = ∫⁻ t, (Ioi s).indicator (fun y => ENNReal.ofReal (Real.exp (-(b * y)))) t := by
        congr 1
        funext t
        unfold T1_factor
        by_cases h : s < t
        · rw [Set.indicator_of_mem (show t ∈ Ioi s from h), if_pos (neg_lt_neg h), mul_neg]
        · rw [Set.indicator_of_not_mem (show t ∉ Ioi s from h),
            if_neg (fun h' => h (neg_lt_neg_iff.1 h'))]
    _ = ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-(b * t))) :=
        lintegral_indicator _ measurableSet_Ioi
    _ = _ := T1_lintegral_exp_neg_mul_Ioi b hb s

/-! ### Tonelli for products over `Fin n → ℝ` -/

theorem T1_lintegral_fin_prod_eq_prod {n : ℕ} (f : Fin n → ℝ → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ t, f i t := by
  induction n with
  | zero =>
    simp [volume_pi]
  | succ n ih =>
    calc ∫⁻ x : Fin (n + 1) → ℝ, ∏ i, f i (x i)
        = ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i) := by
          rw [volume_pi, ← ((measurePreserving_piFinSuccAbove
            (fun _ => (volume : Measure ℝ)) 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ,
            Fin.insertNth_zero, Fin.cons_succ]
          rfl
      _ = (∫⁻ t, f 0 t) * ∏ i : Fin n, ∫⁻ t, f (Fin.succ i) t := by
          rw [← ih (fun i => f (Fin.succ i)) (fun i => hf _), ← lintegral_prod_mul]
          · rfl
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _
              (fun i _ => (hf (Fin.succ i)).comp (measurable_pi_apply i))).aemeasurable
      _ = ∏ i, ∫⁻ t, f i t := by rw [Fin.prod_univ_succ]

/-! ### The layer-cake representation -/

/-- The layer-cake integrand `∏ᵢ 1[xᵢ < -s] e^{ξᵢ xᵢ}`. -/
noncomputable def T1_layer (m : ℕ) (ξ x : Fin (m + 1) → ℝ) (s : ℝ) : ENNReal :=
  ∏ i, T1_factor (ξ i) s (x i)

theorem T1_layer_eq (m : ℕ) (ξ x : Fin (m + 1) → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    T1_layer m ξ x s =
      (Iio (Fd m x)).indicator (fun _ => ∏ i, ENNReal.ofReal (Real.exp (ξ i * x i))) s := by
  unfold T1_layer T1_factor
  by_cases h : ∀ i, x i < -s
  · rw [Set.indicator_of_mem (show s ∈ Iio (Fd m x) from (T1_lt_Fd_iff m x hs).2 h)]
    exact Finset.prod_congr rfl (fun i _ => if_pos (h i))
  · rw [Set.indicator_of_not_mem
      (show s ∉ Iio (Fd m x) from fun h' => h ((T1_lt_Fd_iff m x hs).1 h'))]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_lt.2 hi))

theorem T1_ofReal_exp_mul_Fd (m : ℕ) (ξ x : Fin (m + 1) → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i, ξ i * x i) * Fd m x) = ∫⁻ s in Ioi 0, T1_layer m ξ x s := by
  rw [set_lintegral_congr_fun measurableSet_Ioi
    (Filter.eventually_of_forall fun s hs => T1_layer_eq m ξ x (le_of_lt hs))]
  rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]

theorem T1_measurable_layer (m : ℕ) (ξ : Fin (m + 1) → ℝ) :
    Measurable (Function.uncurry (T1_layer m ξ)) := by
  show Measurable (fun p : (Fin (m + 1) → ℝ) × ℝ =>
    ∏ i, if p.1 i < -p.2 then ENNReal.ofReal (Real.exp (ξ i * p.1 i)) else 0)
  refine Finset.measurable_prod _ (fun i _ => ?_)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt
      (measurable_fst.eval : Measurable fun a : (Fin (m + 1) → ℝ) × ℝ => a.1 i)
      measurable_snd.neg
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)))

theorem T1_lintegral_layer (m : ℕ) (ξ : Fin (m + 1) → ℝ) (hξ : ∀ i, 0 < ξ i) (s : ℝ) :
    ∫⁻ x, T1_layer m ξ x s =
      ENNReal.ofReal (Real.exp (-((∑ i, ξ i) * s))) * ENNReal.ofReal (∏ i, ξ i)⁻¹ := by
  have hprod := T1_lintegral_fin_prod_eq_prod (fun i t => T1_factor (ξ i) s t)
    (fun i => T1_measurable_factor (ξ i) s)
  simp only [] at hprod
  rw [show ∫⁻ x, T1_layer m ξ x s = ∫⁻ x : Fin (m + 1) → ℝ, ∏ i, T1_factor (ξ i) s (x i) from rfl,
    hprod, Finset.prod_congr rfl (fun i _ => T1_lintegral_factor (ξ i) (hξ i) s),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (Real.exp_pos _).le (hξ i).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [Finset.prod_div_distrib, ← Real.exp_sum, div_eq_mul_inv]
  congr 2
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]

theorem T1_lintegral_ofReal_exp_mul_Fd (m : ℕ) (ξ : Fin (m + 1) → ℝ) (hξ : ∀ i, 0 < ξ i) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (∑ i, ξ i * x i) * Fd m x) =
      ENNReal.ofReal (1 / ((∑ i, ξ i) * ∏ i, ξ i)) := by
  have hc : 0 < ∑ i, ξ i := Finset.sum_pos (fun i _ => hξ i) Finset.univ_nonempty
  have hP : 0 < ∏ i, ξ i := Finset.prod_pos (fun i _ => hξ i)
  simp_rw [T1_ofReal_exp_mul_Fd]
  rw [lintegral_lintegral_swap (T1_measurable_layer m ξ).aemeasurable]
  simp_rw [T1_lintegral_layer m ξ hξ]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, T1_lintegral_exp_neg_mul_Ioi _ hc 0,
    ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hc.le)]
  congr 1
  rw [mul_zero, neg_zero, Real.exp_zero]
  field_simp

/-! ### Lemma 4 -/

theorem laplace_Fd (m : ℕ) (ξ : Fin (m + 1) → ℝ) (hξ : ∀ i, 0 < ξ i) :
    LaplaceIntegrable (Fd m) ξ ∧ laplace (Fd m) ξ = 1 / ((∑ i, ξ i) * ∏ i, ξ i) := by
  have hnn : 0 ≤ᵐ[volume] (fun x : Fin (m + 1) → ℝ => Real.exp (∑ i, ξ i * x i) * Fd m x) :=
    Filter.eventually_of_forall fun x => mul_nonneg (Real.exp_pos _).le (T1_Fd_nonneg m x)
  have hmeas : AEStronglyMeasurable
      (fun x : Fin (m + 1) → ℝ => Real.exp (∑ i, ξ i * x i) * Fd m x) volume := by
    refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (T1_measurable_Fd m))
    exact Real.measurable_exp.comp
      (Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i)))
  have hl := T1_lintegral_ofReal_exp_mul_Fd m ξ hξ
  have hc : 0 < ∑ i, ξ i := Finset.sum_pos (fun i _ => hξ i) Finset.univ_nonempty
  have hP : 0 < ∏ i, ξ i := Finset.prod_pos (fun i _ => hξ i)
  refine ⟨?_, ?_⟩
  · unfold LaplaceIntegrable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hl]
    exact ENNReal.ofReal_lt_top
  · unfold laplace
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl,
      ENNReal.toReal_ofReal (one_div_nonneg.2 (mul_pos hc hP).le)]

/-! ### Sanity check at `m = 1` (`ξ = (1, 2)`: `1/((1+2)·2) = 1/6`) -/

example : laplace (Fd 1) ![1, 2] = 1 / 6 := by
  rw [(laplace_Fd 1 ![1, 2] (by intro i; fin_cases i <;> norm_num)).2]
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
  norm_num

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.laplace_Fd
#print axioms MaxCaterpillar.TR.Fd_eq_zero_of_nonneg
#print axioms MaxCaterpillar.TR.Fd_eq_min
