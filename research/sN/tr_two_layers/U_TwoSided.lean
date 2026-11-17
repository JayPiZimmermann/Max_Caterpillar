import research.sN.tr_two_layers.U_Weierstrass
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-! # Lane U, step U2: two-sided uniqueness of the Laplace transform in one variable

If `e^{s x} f(x)` is integrable and `∫ e^{s x} f(x) dx = 0` for every `s` in an open interval
`(a, b)`, then `f = 0` almost everywhere.

Proof.  Fix `a < a' < b' < b`.  The one-sided transforms
`Φ₋(z) = ∫_{x<0} e^{z x} f(x) dx` and `Φ₊(z) = ∫_{x>0} e^{z x} f(x) dx` (the latter written as
`Ψ_g(-z)` with `g(x) = f(-x)`) are holomorphic on `{a' < re z}` and on `{re z < b'}`, bounded
there, and `Φ₋ + Φ₊` vanishes on the real segment `(a', b')`, hence on the strip (identity
theorem).  So `Φ₋` and `-Φ₊` glue to a bounded entire function, which is constant by Liouville;
since `Φ₋(s) → 0` as `s → +∞` the constant is `0`.  Now all exponential moments of `f` on
`(-∞, 0)` and of `g` on `(-∞, 0)` vanish, and U1 (`ae_zero_Iio_of_moments`) gives `f = 0` a.e.
on `(-∞, 0)` and on `(0, ∞)`.
-/

open BigOperators MeasureTheory Set Filter Topology

namespace MaxCaterpillar.TR

/-- The one-sided complex transform `Ψ_h(z) = ∫_{x<0} e^{z x} h(x) dx`. -/
noncomputable def U2_leftTransform (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Iio (0 : ℝ), Complex.exp (z * x) * (h x : ℂ)

theorem U2_norm_exp_mul (z : ℂ) (x r : ℝ) :
    ‖Complex.exp (z * x) * (r : ℂ)‖ = Real.exp (z.re * x) * |r| := by
  rw [norm_mul, Complex.norm_eq_abs, Complex.abs_exp, Complex.norm_eq_abs, Complex.abs_ofReal]
  congr 2
  simp [Complex.mul_re]

theorem U2_abs_mul_exp_le {ε x : ℝ} (hε : 0 < ε) (hx : x < 0) :
    |x| * Real.exp (ε * x) ≤ ε⁻¹ := by
  rw [abs_of_neg hx]
  have h1 : ε * -x + 1 ≤ Real.exp (ε * -x) := Real.add_one_le_exp _
  have h2 : Real.exp (ε * x) * Real.exp (ε * -x) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (ε * x) := Real.exp_pos _
  have h4 : ε * (-x * Real.exp (ε * x)) ≤ 1 := by
    calc ε * (-x * Real.exp (ε * x)) = (ε * -x) * Real.exp (ε * x) := by ring
    _ ≤ Real.exp (ε * -x) * Real.exp (ε * x) := mul_le_mul_of_nonneg_right (by linarith) h3.le
    _ = 1 := by rw [mul_comm, h2]
  calc -x * Real.exp (ε * x) = ε⁻¹ * (ε * (-x * Real.exp (ε * x))) := by
        rw [← mul_assoc, inv_mul_cancel hε.ne', one_mul]
  _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hε.le)
  _ = ε⁻¹ := mul_one _

/-- Measurability of `h` from integrability of `e^{c x} h(x)`. -/
theorem U2_aesm_of_integrable {h : ℝ → ℝ} {c : ℝ} {μ : Measure ℝ}
    (hi : Integrable (fun x => Real.exp (c * x) * h x) μ) : AEStronglyMeasurable h μ := by
  have hc : Continuous fun x : ℝ => Real.exp (-(c * x)) := by continuity
  refine (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
    (eventually_of_forall fun x => ?_)
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Real.exp_add, neg_add_self, Real.exp_zero, one_mul]

/-- Holomorphy of the one-sided transform on the half plane `{c < re z}`. -/
theorem U2_hasDerivAt_left (h : ℝ → ℝ) (c : ℝ)
    (hi : IntegrableOn (fun x => Real.exp (c * x) * h x) (Iio 0)) {z₀ : ℂ} (hz₀ : c < z₀.re) :
    HasDerivAt (U2_leftTransform h)
      (∫ x in Iio (0 : ℝ), (x : ℂ) * Complex.exp (z₀ * x) * (h x : ℂ)) z₀ := by
  set ε : ℝ := (z₀.re - c) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hi' : Integrable (fun x => Real.exp (c * x) * h x) (volume.restrict (Iio (0 : ℝ))) := hi
  have hhm : AEStronglyMeasurable h (volume.restrict (Iio (0 : ℝ))) := U2_aesm_of_integrable hi'
  have hhc : AEStronglyMeasurable (fun x => (h x : ℂ)) (volume.restrict (Iio (0 : ℝ))) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hhm
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => Complex.exp (z * x) * (h x : ℂ))
      (volume.restrict (Iio (0 : ℝ))) := by
    intro z
    have hcont : Continuous fun x : ℝ => Complex.exp (z * x) := by continuity
    exact hcont.aestronglyMeasurable.mul hhc
  have hmeas' : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) * Complex.exp (z₀ * x) * (h x : ℂ))
      (volume.restrict (Iio (0 : ℝ))) := by
    have hcont : Continuous fun x : ℝ => (x : ℂ) * Complex.exp (z₀ * x) := by continuity
    exact hcont.aestronglyMeasurable.mul hhc
  have hint : Integrable (fun x : ℝ => Complex.exp (z₀ * x) * (h x : ℂ))
      (volume.restrict (Iio (0 : ℝ))) := by
    refine Integrable.mono' hi'.norm (hmeas z₀) ?_
    refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx => ?_)
    have hx' : x < 0 := hx
    rw [U2_norm_exp_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hz₀.le hx'.le)) (abs_nonneg _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Iio (0 : ℝ)))
    (F := fun (z : ℂ) (x : ℝ) => Complex.exp (z * x) * (h x : ℂ))
    (F' := fun (z : ℂ) (x : ℝ) => (x : ℂ) * Complex.exp (z * x) * (h x : ℂ))
    (x₀ := z₀) (bound := fun x => ε⁻¹ * ‖Real.exp (c * x) * h x‖) hε
    (eventually_of_forall hmeas) hint hmeas' ?_ (hi'.norm.const_mul ε⁻¹) ?_
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx z hz => ?_)
    have hx' : x < 0 := hx
    show ‖(x : ℂ) * Complex.exp (z * x) * (h x : ℂ)‖ ≤ ε⁻¹ * ‖Real.exp (c * x) * h x‖
    have hre : c + ε < z.re := by
      have h1 : |z.re - z₀.re| < ε := by
        have hz' : dist z z₀ < ε := Metric.mem_ball.1 hz
        rw [Complex.dist_eq] at hz'
        calc |z.re - z₀.re| = |(z - z₀).re| := by rw [Complex.sub_re]
        _ ≤ Complex.abs (z - z₀) := Complex.abs_re_le_abs _
        _ < ε := hz'
      linarith [neg_abs_le_self (z.re - z₀.re)]
    have e1 : ‖(x : ℂ) * Complex.exp (z * x) * (h x : ℂ)‖ =
        |x| * (Real.exp (z.re * x) * |h x|) := by
      rw [mul_assoc, norm_mul, U2_norm_exp_mul, Complex.norm_eq_abs, Complex.abs_ofReal]
    have e2 : ‖Real.exp (c * x) * h x‖ = Real.exp (c * x) * |h x| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    rw [e1, e2]
    have h2 : Real.exp (z.re * x) ≤ Real.exp (ε * x) * Real.exp (c * x) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have h3 := U2_abs_mul_exp_le hε hx'
    have h4 : 0 ≤ Real.exp (c * x) * |h x| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    calc |x| * (Real.exp (z.re * x) * |h x|)
        ≤ |x| * (Real.exp (ε * x) * Real.exp (c * x) * |h x|) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg x)
          exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = (|x| * Real.exp (ε * x)) * (Real.exp (c * x) * |h x|) := by ring
    _ ≤ ε⁻¹ * (Real.exp (c * x) * |h x|) := mul_le_mul_of_nonneg_right h3 h4
  · refine eventually_of_forall fun x z _ => ?_
    show HasDerivAt (fun y : ℂ => Complex.exp (y * x) * (h x : ℂ))
      ((x : ℂ) * Complex.exp (z * x) * (h x : ℂ)) z
    have hd := (((hasDerivAt_id' z).mul_const (x : ℂ)).cexp).mul_const (h x : ℂ)
    convert hd using 1
    ring

theorem U2_differentiableAt_left (h : ℝ → ℝ) (c : ℝ)
    (hi : IntegrableOn (fun x => Real.exp (c * x) * h x) (Iio 0)) {z : ℂ} (hz : c < z.re) :
    DifferentiableAt ℂ (U2_leftTransform h) z :=
  (U2_hasDerivAt_left h c hi hz).differentiableAt

/-- The one-sided transform is bounded on the closed half plane `{c ≤ re z}`. -/
theorem U2_norm_left_le (h : ℝ → ℝ) (c : ℝ)
    (hi : IntegrableOn (fun x => Real.exp (c * x) * h x) (Iio 0)) {z : ℂ} (hz : c ≤ z.re) :
    ‖U2_leftTransform h z‖ ≤ ∫ x in Iio (0 : ℝ), ‖Real.exp (c * x) * h x‖ := by
  have hi' : Integrable (fun x => Real.exp (c * x) * h x) (volume.restrict (Iio (0 : ℝ))) := hi
  rw [U2_leftTransform]
  refine norm_integral_le_of_norm_le hi'.norm ?_
  refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx => ?_)
  have hx' : x < 0 := hx
  rw [U2_norm_exp_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hz hx'.le)) (abs_nonneg _)

/-- On the real axis the one-sided transform is the real one-sided integral. -/
theorem U2_left_ofReal (h : ℝ → ℝ) (s : ℝ) :
    U2_leftTransform h s = ((∫ x in Iio (0 : ℝ), Real.exp (s * x) * h x : ℝ) : ℂ) := by
  have e : ∀ r : ℝ, Complex.ofReal' r = @IsROrC.ofReal ℂ _ r := fun r => rfl
  rw [U2_leftTransform]
  conv_rhs => rw [e, ← _root_.integral_ofReal]
  refine integral_congr_ae (eventually_of_forall fun x => ?_)
  show Complex.exp (s * x) * (h x : ℂ) = ((Real.exp (s * x) * h x : ℝ) : ℂ)
  push_cast
  ring

/-- The real one-sided transform tends to `0` as `s → +∞`. -/
theorem U2_tendsto_left (h : ℝ → ℝ) (c : ℝ)
    (hi : IntegrableOn (fun x => Real.exp (c * x) * h x) (Iio 0)) :
    Tendsto (fun s : ℝ => ∫ x in Iio (0 : ℝ), Real.exp (s * x) * h x) atTop (𝓝 0) := by
  have hi' : Integrable (fun x => Real.exp (c * x) * h x) (volume.restrict (Iio (0 : ℝ))) := hi
  have hhm : AEStronglyMeasurable h (volume.restrict (Iio (0 : ℝ))) := U2_aesm_of_integrable hi'
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Iio (0 : ℝ))) (l := atTop)
    (F := fun (s : ℝ) (x : ℝ) => Real.exp (s * x) * h x) (f := fun _ => (0 : ℝ))
    (fun x => ‖Real.exp (c * x) * h x‖) ?_ ?_ hi'.norm ?_
  · simpa only [integral_zero] using hlim
  · refine eventually_of_forall fun s => ?_
    have hcont : Continuous fun x : ℝ => Real.exp (s * x) := by continuity
    exact hcont.aestronglyMeasurable.mul hhm
  · refine (eventually_ge_atTop c).mono fun s hs => ?_
    refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx => ?_)
    have hx' : x < 0 := hx
    show ‖Real.exp (s * x) * h x‖ ≤ ‖Real.exp (c * x) * h x‖
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hs hx'.le)) (abs_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx => ?_)
    have hx' : x < 0 := hx
    show Tendsto (fun s : ℝ => Real.exp (s * x) * h x) atTop (𝓝 0)
    have h1 : Tendsto (fun s : ℝ => s * x) atTop atBot := tendsto_id.atTop_mul_neg_const hx'
    have h2 : Tendsto (fun s : ℝ => Real.exp (s * x) * h x) atTop (𝓝 (0 * h x)) :=
      (Real.tendsto_exp_atBot.comp h1).mul_const (h x)
    rwa [zero_mul] at h2

/-- **U2** (two-sided uniqueness in one variable). -/
theorem ae_zero_of_laplace_eq_zero_Ioo (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume)
    {a b : ℝ} (hab : a < b)
    (hi : ∀ s ∈ Set.Ioo a b, Integrable (fun x => Real.exp (s * x) * f x))
    (h0 : ∀ s ∈ Set.Ioo a b, ∫ x, Real.exp (s * x) * f x = 0) : f =ᵐ[volume] 0 := by
  -- two interior points `a < a' < b' < b`
  obtain ⟨a', ha'_def⟩ : ∃ a' : ℝ, a' = (2 * a + b) / 3 := ⟨_, rfl⟩
  obtain ⟨b', hb'_def⟩ : ∃ b' : ℝ, b' = (a + 2 * b) / 3 := ⟨_, rfl⟩
  have ha' : a' ∈ Ioo a b := ⟨by rw [ha'_def]; linarith, by rw [ha'_def]; linarith⟩
  have hb' : b' ∈ Ioo a b := ⟨by rw [hb'_def]; linarith, by rw [hb'_def]; linarith⟩
  have hab' : a' < b' := by rw [ha'_def, hb'_def]; linarith
  -- the mirror image `x ↦ f (-x)`
  have hneg : ∀ s ∈ Ioo a b, Integrable (fun x => Real.exp (-s * x) * f (-x)) := by
    intro s hs
    have h1 := (hi s hs).comp_neg
    have e : (fun x => Real.exp (-s * x) * f (-x)) = fun x => Real.exp (s * -x) * f (-x) := by
      funext x; rw [neg_mul, mul_neg]
    rw [e]
    exact h1
  have hgm : AEStronglyMeasurable (fun x => f (-x)) volume :=
    U2_aesm_of_integrable (hneg a' ha')
  have hiL : IntegrableOn (fun x => Real.exp (a' * x) * f x) (Iio (0 : ℝ)) :=
    Integrable.integrableOn (hi a' ha')
  have hiR : IntegrableOn (fun x => Real.exp (-b' * x) * f (-x)) (Iio (0 : ℝ)) :=
    Integrable.integrableOn (hneg b' hb')
  -- the two one-sided transforms
  obtain ⟨ΦL, hΦL⟩ : ∃ Φ : ℂ → ℂ, Φ = U2_leftTransform f := ⟨_, rfl⟩
  obtain ⟨ΦR, hΦR⟩ : ∃ Φ : ℂ → ℂ, Φ = fun z => U2_leftTransform (fun x => f (-x)) (-z) :=
    ⟨_, rfl⟩
  have hdL : ∀ z : ℂ, a' < z.re → DifferentiableAt ℂ ΦL z := by
    intro z hz
    rw [hΦL]
    exact U2_differentiableAt_left f a' hiL hz
  have hdR : ∀ z : ℂ, z.re < b' → DifferentiableAt ℂ ΦR z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (U2_leftTransform (fun x => f (-x))) (-z) :=
      U2_differentiableAt_left _ (-b') hiR (by rw [Complex.neg_re]; linarith)
    rw [hΦR]
    exact h1.comp z (differentiable_neg z)
  have hbL : ∀ z : ℂ, a' ≤ z.re → ‖ΦL z‖ ≤ ∫ x in Iio (0 : ℝ), ‖Real.exp (a' * x) * f x‖ := by
    intro z hz
    rw [hΦL]
    exact U2_norm_left_le f a' hiL hz
  have hbR : ∀ z : ℂ, z.re ≤ b' →
      ‖ΦR z‖ ≤ ∫ x in Iio (0 : ℝ), ‖Real.exp (-b' * x) * f (-x)‖ := by
    intro z hz
    rw [hΦR]
    exact U2_norm_left_le _ (-b') hiR (by rw [Complex.neg_re]; linarith)
  have hL_real : ∀ s : ℝ, ΦL s = ((∫ x in Iio (0 : ℝ), Real.exp (s * x) * f x : ℝ) : ℂ) := by
    intro s
    rw [hΦL, U2_left_ofReal]
  have hR_real : ∀ s : ℝ,
      ΦR s = ((∫ x in Iio (0 : ℝ), Real.exp (-s * x) * f (-x) : ℝ) : ℂ) := by
    intro s
    rw [hΦR]
    show U2_leftTransform (fun x => f (-x)) (-(s : ℂ)) = _
    rw [← Complex.ofReal_neg, U2_left_ofReal]
  have hcov : ∀ s : ℝ, ∫ x in Iio (0 : ℝ), Real.exp (-s * x) * f (-x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (s * x) * f x := by
    intro s
    rw [← integral_Iic_eq_integral_Iio]
    have h1 := integral_comp_neg_Iic (0 : ℝ) (fun x => Real.exp (s * x) * f x)
    simp only [neg_zero, mul_neg, neg_mul] at h1 ⊢
    exact h1
  -- `Φ₋ + Φ₊` vanishes on the real segment
  have hreal_sum : ∀ s ∈ Ioo a b, ΦL s + ΦR s = 0 := by
    intro s hs
    have hsplit := integral_add_compl (μ := volume) (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))
      (hi s hs)
    rw [compl_Iio, integral_Ici_eq_integral_Ioi] at hsplit
    rw [hL_real s, hR_real s, hcov s, ← Complex.ofReal_add, hsplit, h0 s hs, Complex.ofReal_zero]
  -- identity theorem on the strip
  have hSo : IsOpen ({z : ℂ | a' < z.re} ∩ {z : ℂ | z.re < b'}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hSc : IsPreconnected ({z : ℂ | a' < z.re} ∩ {z : ℂ | z.re < b'}) :=
    ((convex_halfspace_re_gt a').inter (convex_halfspace_re_lt b')).isPreconnected
  have hFan : AnalyticOn ℂ (fun z => ΦL z + ΦR z) ({z : ℂ | a' < z.re} ∩ {z : ℂ | z.re < b'}) := by
    refine DifferentiableOn.analyticOn (fun z hz => ?_) hSo
    exact ((hdL z hz.1).add (hdR z hz.2)).differentiableWithinAt
  obtain ⟨t₀, ht₀_def⟩ : ∃ t₀ : ℝ, t₀ = (a' + b') / 2 := ⟨_, rfl⟩
  have ht₀ : (t₀ : ℂ) ∈ ({z : ℂ | a' < z.re} ∩ {z : ℂ | z.re < b'}) := by
    refine ⟨?_, ?_⟩
    · show a' < (t₀ : ℂ).re
      rw [Complex.ofReal_re, ht₀_def]; linarith
    · show (t₀ : ℂ).re < b'
      rw [Complex.ofReal_re, ht₀_def]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ), (fun z => ΦL z + ΦR z) z = 0 := by
    have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds, ?_⟩
      refine eventually_nhdsWithin_of_forall fun t ht => ?_
      simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
      exact_mod_cast ht
    have hnhds : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo a' b' :=
      Ioo_mem_nhds (by rw [ht₀_def]; linarith) (by rw [ht₀_def]; linarith)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] t₀, (fun z => ΦL z + ΦR z) (t : ℂ) = 0 :=
      (hnhds.filter_mono nhdsWithin_le_nhds).mono fun t ht =>
        hreal_sum t ⟨ha'.1.trans ht.1, ht.2.trans hb'.2⟩
    exact htend.frequently hev.frequently
  have hstrip := hFan.eqOn_zero_of_preconnected_of_frequently_eq_zero hSc ht₀ hfreq
  -- the glued entire function
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun z => if a' < z.re then ΦL z else -ΦR z := ⟨_, rfl⟩
  have hEL : ∀ z : ℂ, a' < z.re → E z = ΦL z := by
    intro z hz
    rw [hE]
    simp only [if_pos hz]
  have hER : ∀ z : ℂ, z.re < b' → E z = -ΦR z := by
    intro z hz
    rw [hE]
    by_cases h : a' < z.re
    · simp only [if_pos h]
      have h2 : ΦL z + ΦR z = 0 := hstrip ⟨h, hz⟩
      linear_combination h2
    · simp only [if_neg h]
  have hEd : Differentiable ℂ E := by
    intro z
    by_cases h : a' < z.re
    · have hev : E =ᶠ[𝓝 z] ΦL := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with w hw
        exact hEL w hw
      exact (hdL z h).congr_of_eventuallyEq hev
    · have hz : z.re < b' := lt_of_le_of_lt (not_lt.1 h) hab'
      have hev : E =ᶠ[𝓝 z] fun w => -ΦR w := by
        filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
        exact hER w hw
      exact (hdR z hz).neg.congr_of_eventuallyEq hev
  have hEb : Bornology.IsBounded (range E) := by
    refine isBounded_iff_forall_norm_le.2
      ⟨max (∫ x in Iio (0 : ℝ), ‖Real.exp (a' * x) * f x‖)
        (∫ x in Iio (0 : ℝ), ‖Real.exp (-b' * x) * f (-x)‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases h : a' < z.re
    · rw [hEL z h]
      exact (hbL z h.le).trans (le_max_left _ _)
    · have hz : z.re ≤ b' := (not_lt.1 h).trans hab'.le
      rw [hER z (lt_of_le_of_lt (not_lt.1 h) hab'), norm_neg]
      exact (hbR z hz).trans (le_max_right _ _)
  have hconst : ∀ z, E z = E 0 := fun z => hEd.apply_eq_apply_of_bounded hEb z 0
  -- the constant is `0`: limit along the real axis
  have hlim : Tendsto (fun s : ℝ => E s) atTop (𝓝 0) := by
    have h1 := U2_tendsto_left f a' hiL
    have h2 : Tendsto (fun s : ℝ => ((∫ x in Iio (0 : ℝ), Real.exp (s * x) * f x : ℝ) : ℂ))
        atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    refine Tendsto.congr' ?_ h2
    filter_upwards [eventually_gt_atTop a'] with s hs
    rw [hEL s (by rw [Complex.ofReal_re]; exact hs), hL_real]
  have hE0 : E 0 = 0 := by
    have hfun : (fun s : ℝ => E s) = fun _ => E 0 := funext fun s => hconst s
    have h1 : Tendsto (fun s : ℝ => E s) atTop (𝓝 (E 0)) := by
      rw [hfun]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 hlim
  have hEz : ∀ z, E z = 0 := fun z => (hconst z).trans hE0
  -- U1 on the left half line
  have hleft : ∀ᵐ x, x < 0 → f x = 0 := by
    refine ae_zero_Iio_of_moments f hf b' (Integrable.integrableOn (hi b' hb')) fun n => ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ΦL ((b' + n : ℝ) : ℂ) = 0 := by
      rw [← hEL _ (by rw [Complex.ofReal_re]; linarith), hEz]
    rw [hL_real, Complex.ofReal_eq_zero] at h1
    exact h1
  -- U1 for the mirror image
  have hright' : ∀ᵐ x, x < 0 → f (-x) = 0 := by
    refine ae_zero_Iio_of_moments (fun x => f (-x)) hgm (-a') (Integrable.integrableOn (hneg a' ha'))
      fun n => ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ΦR ((a' - n : ℝ) : ℂ) = 0 := by
      have h2 := hER ((a' - n : ℝ) : ℂ) (by rw [Complex.ofReal_re]; linarith)
      rw [hEz] at h2
      exact neg_eq_zero.1 h2.symm
    rw [hR_real, Complex.ofReal_eq_zero] at h1
    have e : ∀ x : ℝ, -(a' - n) * x = (-a' + n) * x := fun x => by ring
    simp only [e] at h1
    exact h1
  have hright : ∀ᵐ x, 0 < x → f x = 0 := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      hright'
    filter_upwards [h1] with x hx hpos
    have h2 := hx (neg_lt_zero.2 hpos)
    rwa [neg_neg] at h2
  filter_upwards [hleft, hright, compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with x h1 h2 h3
  show f x = 0
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact h1 hx
  · exact (h3 hx).elim
  · exact h2 hx

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.ae_zero_of_laplace_eq_zero_Ioo
