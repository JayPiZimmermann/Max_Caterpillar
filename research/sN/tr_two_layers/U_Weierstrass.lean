import research.sN.tr_two_layers.Defs
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousFunction.Weierstrass
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Lane U, step U1: one-sided uniqueness from exponential moments

If `e^{s₀ x} f(x)` is integrable on `(-∞, 0)` and all its moments
`∫_{x<0} e^{(s₀+n) x} f(x) dx` (`n : ℕ`) vanish, then `f = 0` a.e. on `(-∞, 0)`.

Proof: with `g = e^{s₀ x} f`, the moment conditions say `∫_{x<0} p(e^x) g(x) dx = 0` for every
polynomial `p`.  Weierstrass approximation on `[0,1]` (which contains `e^x` for `x < 0`) extends
this to `∫_{x<0} φ(e^x) g(x) dx = 0` for every continuous `φ`.  For a smooth `ψ` compactly
supported in `(-∞, 0)`, `φ = ψ ∘ log` is continuous and `φ(e^x) = ψ(x)`, so `g` integrates to zero
against all such test functions, hence vanishes a.e. on `(-∞,0)`
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
-/

open BigOperators MeasureTheory Set Filter Topology

namespace MaxCaterpillar.TR

/-- For `g` integrable on `(-∞,0)` and `φ` continuous, `φ (exp x) * g x` is integrable on
`(-∞,0)` (since `exp x ∈ [0,1]` there). -/
theorem U1_integrableOn_comp_exp_mul {g : ℝ → ℝ} (hg : IntegrableOn g (Iio 0))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun x => φ (Real.exp x) * g x) (Iio 0) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hφ.continuousOn
  unfold IntegrableOn at hg ⊢
  refine Integrable.bdd_mul' (c := C) hg ?_ ?_
  · exact (hφ.comp Real.continuous_exp).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx => ?_)
    exact hC _ ⟨(Real.exp_pos x).le, Real.exp_le_one_iff.2 (le_of_lt hx)⟩

/-- Vanishing moments give vanishing integrals against polynomials in `exp x`. -/
theorem U1_integral_poly_eq_zero (g : ℝ → ℝ) (hg : IntegrableOn g (Iio 0))
    (hm : ∀ n : ℕ, ∫ x in Iio 0, Real.exp x ^ n * g x = 0) (p : Polynomial ℝ) :
    ∫ x in Iio 0, p.eval (Real.exp x) * g x = 0 := by
  have hrw : (fun x => p.eval (Real.exp x) * g x) =
      fun x => ∑ i in Finset.range (p.natDegree + 1), p.coeff i * (Real.exp x ^ i * g x) := by
    funext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hrw, integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_left, hm i, mul_zero]
  · intro i _
    exact Integrable.const_mul (U1_integrableOn_comp_exp_mul hg (continuous_pow i)) _

/-- Weierstrass: vanishing moments give vanishing integrals against `φ (exp x)` for every
continuous `φ`. -/
theorem U1_integral_cont_eq_zero (g : ℝ → ℝ) (hg : IntegrableOn g (Iio 0))
    (hm : ∀ n : ℕ, ∫ x in Iio 0, Real.exp x ^ n * g x = 0) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ x in Iio 0, φ (Real.exp x) * g x = 0 := by
  have hK0 : 0 ≤ ∫ x in Iio 0, |g x| := integral_nonneg fun x => abs_nonneg _
  have key : ∀ ε : ℝ, 0 < ε →
      |∫ x in Iio 0, φ (Real.exp x) * g x| ≤ ε * ∫ x in Iio 0, |g x| := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ.continuousOn ε hε
    have hdiff : ∫ x in Iio 0, φ (Real.exp x) * g x =
        ∫ x in Iio 0, (φ (Real.exp x) - p.eval (Real.exp x)) * g x := by
      simp_rw [sub_mul]
      rw [integral_sub (U1_integrableOn_comp_exp_mul hg hφ)
        (U1_integrableOn_comp_exp_mul hg (Polynomial.continuous p)),
        U1_integral_poly_eq_zero g hg hm p, sub_zero]
    rw [hdiff, ← Real.norm_eq_abs, ← integral_mul_left]
    refine norm_integral_le_of_norm_le (Integrable.const_mul (Integrable.abs hg) ε) ?_
    refine (ae_restrict_iff' measurableSet_Iio).2 (eventually_of_forall fun x hx => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hx' : Real.exp x ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos x).le, Real.exp_le_one_iff.2 (le_of_lt hx)⟩
    have h1 := hp _ hx'
    rw [abs_sub_comm] at h1
    exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  generalize (∫ x in Iio 0, φ (Real.exp x) * g x) = I at key ⊢
  generalize (∫ x in Iio 0, |g x|) = K at key hK0
  by_contra hne
  have hpos : 0 < |I| := abs_pos.2 hne
  have h1 := key (|I| / (2 * (K + 1))) (by positivity)
  have h2 : |I| / (2 * (K + 1)) * K < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff (by positivity)]
    nlinarith [mul_nonneg hpos.le hK0]
  linarith

/-- A function integrable on `(-∞,0)` all of whose moments against `(exp x)^n` vanish is zero
a.e. on `(-∞,0)`. -/
theorem U1_ae_zero_of_exp_moments (g : ℝ → ℝ) (hg : IntegrableOn g (Iio 0))
    (hm : ∀ n : ℕ, ∫ x in Iio 0, Real.exp x ^ n * g x = 0) : ∀ᵐ x, x < 0 → g x = 0 := by
  have hmain := isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hg.locallyIntegrableOn ?_
  · simpa only [mem_Iio] using hmain
  intro ψ hψ hψc hψU
  have hcont : Continuous fun y => ψ (Real.log y) := by
    obtain ⟨a, ha⟩ := hψc.isCompact.bddBelow
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      have hev : (fun y => ψ (Real.log y)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        have hball : Metric.ball (0 : ℝ) (Real.exp a) ∈ 𝓝 (0 : ℝ) :=
          Metric.ball_mem_nhds _ (Real.exp_pos a)
        filter_upwards [hball] with z hz
        apply image_eq_zero_of_nmem_tsupport
        intro hmem
        by_cases hz0 : z = 0
        · subst hz0
          rw [Real.log_zero] at hmem
          exact lt_irrefl (0 : ℝ) (mem_Iio.1 (hψU hmem))
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
          have h1 : Real.log z < a := by
            rw [← Real.log_abs, Real.log_lt_iff_lt_exp (abs_pos.2 hz0)]
            exact hz
          exact absurd (ha hmem) (not_le.2 h1)
      exact continuousAt_const.congr hev.symm
    · exact hψ.continuous.continuousAt.comp (Real.continuousAt_log hy)
  have hC := U1_integral_cont_eq_zero g hg hm _ hcont
  simp only [Real.log_exp] at hC
  rw [← set_integral_eq_integral_of_forall_compl_eq_zero (s := Iio 0)]
  · simpa only [smul_eq_mul] using hC
  · intro x hx
    rw [image_eq_zero_of_nmem_tsupport (fun h => hx (hψU h)), zero_smul]

/-- **U1** (one-sided uniqueness by Weierstrass). -/
theorem ae_zero_Iio_of_moments (f : ℝ → ℝ) (hf : AEStronglyMeasurable f volume) (s₀ : ℝ)
    (hi : IntegrableOn (fun x => Real.exp (s₀ * x) * f x) (Set.Iio 0))
    (h0 : ∀ n : ℕ, ∫ x in Set.Iio 0, Real.exp ((s₀ + n) * x) * f x = 0) :
    ∀ᵐ x, x < 0 → f x = 0 := by
  have hterm : ∀ n : ℕ, ∀ x : ℝ,
      Real.exp x ^ n * (Real.exp (s₀ * x) * f x) = Real.exp ((s₀ + n) * x) * f x := by
    intro n x
    rw [add_mul, Real.exp_add, ← Real.exp_nat_mul]
    ring
  have hm : ∀ n : ℕ, ∫ x in Set.Iio 0, Real.exp x ^ n * (Real.exp (s₀ * x) * f x) = 0 := by
    intro n
    simp_rw [hterm]
    exact h0 n
  filter_upwards [U1_ae_zero_of_exp_moments _ hi hm] with x hx hx0
  rcases mul_eq_zero.1 (hx hx0) with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · exact h

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.ae_zero_Iio_of_moments
