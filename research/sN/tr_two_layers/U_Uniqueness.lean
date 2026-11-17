import research.sN.tr_two_layers.Defs
import research.sN.tr_two_layers.U_TwoSided
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.Topology.Bases

/-! # Lane U, step U3: uniqueness of the Laplace transform on `ℝ^d`

If `g : ℝ^d → ℝ` is continuous, and `e^{⟨ξ,x⟩} g(x)` is integrable with integral `0` for every
`ξ` in a nonempty open set `U`, then `g = 0`.

Proof.  First the a.e. version for an arbitrary `g` with the hypotheses on a sup-norm ball
`B(c, ε)` (`U3_ae_zero_ball`), by induction on `d`.  For `d = 0` the space is a point.  For
`d + 1` split `x = (t, y) ∈ ℝ × ℝ^d` (`MeasurableEquiv.piFinSuccAbove` at `0`) and
`ξ = (s, η)`.  For `η ∈ B(c', ε)`, Fubini turns the hypotheses into
`∫ e^{s t} G_η(t) dt = 0` for `|s − c₀| < ε`, with `G_η(t) = ∫ e^{⟨η,y⟩} g(t,y) dy`, and the
one-variable theorem U2 gives `G_η = 0` a.e.  With `δ = ε/2`, for a.e. `t` the slice
`g(t,·)` is integrable against the `2^d` corner exponentials of the box `B̄(c', δ)` (Fubini at
the corners), which dominate `e^{⟨η,y⟩}` for every `η ∈ B̄(c', δ)`; so `η ↦ G_η(t)` is
continuous on `B(c', δ)` (dominated convergence), and it vanishes on a countable dense subset,
hence on all of `B(c', δ)`.  The induction hypothesis gives `g(t,·) = 0` a.e. for a.e. `t`, so
`g = 0` a.e.  Finally a continuous function that vanishes a.e. for the (open-positive) Lebesgue
measure vanishes everywhere.
-/

open BigOperators MeasureTheory Set Filter Topology

namespace MaxCaterpillar.TR

theorem U3_sum_cons {d : ℕ} (s t : ℝ) (η y : Fin d → ℝ) :
    ∑ i, (Fin.cons s η : Fin (d + 1) → ℝ) i * (Fin.cons t y : Fin (d + 1) → ℝ) i =
      s * t + ∑ i, η i * y i := by
  simp [Fin.sum_univ_succ]

theorem U3_continuous_lin {d : ℕ} (η : Fin d → ℝ) :
    Continuous fun y : Fin d → ℝ => ∑ i, η i * y i :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Measurability of `k` from integrability of `e^{φ} k` with `φ` continuous. -/
theorem U3_aesm_of_integrable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {k φ : α → ℝ} (hφ : Continuous φ)
    (hi : Integrable (fun y => Real.exp (φ y) * k y) μ) : AEStronglyMeasurable k μ := by
  have hc : Continuous fun y => Real.exp (-(φ y)) := Real.continuous_exp.comp hφ.neg
  refine (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
    (eventually_of_forall fun y => ?_)
  show Real.exp (-(φ y)) * (Real.exp (φ y) * k y) = k y
  rw [← mul_assoc, ← Real.exp_add, add_left_neg, Real.exp_zero, one_mul]

/-- The corner of the box `∏ᵢ [cᵢ − δ, cᵢ + δ]` selected by `σ`. -/
noncomputable def U3_corner {d : ℕ} (c : Fin d → ℝ) (δ : ℝ) (σ : Fin d → Bool) : Fin d → ℝ :=
  fun i => if σ i then c i + δ else c i - δ

theorem U3_exp_le_two {a b e y : ℝ} (ha : a ≤ e) (hb : e ≤ b) :
    Real.exp (e * y) ≤ Real.exp (b * y) + Real.exp (a * y) := by
  rcases le_total 0 y with hy | hy
  · have : Real.exp (e * y) ≤ Real.exp (b * y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb hy)
    linarith [Real.exp_pos (a * y)]
  · have : Real.exp (e * y) ≤ Real.exp (a * y) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right ha hy)
    linarith [Real.exp_pos (b * y)]

/-- The corner exponentials dominate `e^{⟨η,y⟩}` on the closed box. -/
theorem U3_exp_le_corners {d : ℕ} (c η : Fin d → ℝ) {δ : ℝ} (hη : ∀ i, |η i - c i| ≤ δ)
    (y : Fin d → ℝ) :
    Real.exp (∑ i, η i * y i) ≤
      ∑ σ : Fin d → Bool, Real.exp (∑ i, U3_corner c δ σ i * y i) := by
  have key : ∀ i, Real.exp (η i * y i) ≤
      ∑ b : Bool, Real.exp ((if b then c i + δ else c i - δ) * y i) := by
    intro i
    rw [Fintype.sum_bool]
    simp only [ite_true, ite_false]
    have := abs_le.1 (hη i)
    exact U3_exp_le_two (by linarith) (by linarith)
  calc Real.exp (∑ i, η i * y i) = ∏ i, Real.exp (η i * y i) := Real.exp_sum _ _
  _ ≤ ∏ i, ∑ b : Bool, Real.exp ((if b then c i + δ else c i - δ) * y i) :=
      Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => key i)
  _ = ∑ σ : Fin d → Bool, ∏ i, Real.exp ((if σ i then c i + δ else c i - δ) * y i) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  _ = ∑ σ : Fin d → Bool, Real.exp (∑ i, U3_corner c δ σ i * y i) := by
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Real.exp_sum]
      rfl

theorem U3_cons_mem_ball {d : ℕ} {c : Fin (d + 1) → ℝ} {ε : ℝ} (hε : 0 < ε) {s : ℝ}
    {η : Fin d → ℝ} (hs : |s - c 0| < ε) (hη : η ∈ Metric.ball (fun i => c (Fin.succ i)) ε) :
    (Fin.cons s η : Fin (d + 1) → ℝ) ∈ Metric.ball c ε := by
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  rw [Metric.mem_ball, dist_pi_lt_iff hε] at hη
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [Real.dist_eq] using hs
  · simpa using hη j

theorem U3_abs_le_of_mem_ball {d : ℕ} {c η : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hη : η ∈ Metric.ball c δ) (i : Fin d) : |η i - c i| ≤ δ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hη
  have := hη i
  rw [Real.dist_eq] at this
  exact this.le

theorem U3_corner_mem_ball {d : ℕ} (c : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) (σ : Fin d → Bool) :
    U3_corner c (ε / 2) σ ∈ Metric.ball c ε := by
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have hδ : 0 < ε / 2 := half_pos hε
  simp only [U3_corner, Real.dist_eq]
  split_ifs
  · rw [add_sub_cancel', abs_of_pos hδ]; linarith
  · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith

/-- The slice transform `G_η(t) = ∫ e^{⟨η,y⟩} h(t,y) dy`. -/
noncomputable def U3_slice {d : ℕ} (h : ℝ × (Fin d → ℝ) → ℝ) (η : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∫ y, Real.exp (∑ i, η i * y i) * h (t, y)

/-- The corner bound `∑_σ |e^{⟨corner σ, y⟩} k(y)|`. -/
noncomputable def U3_bound {d : ℕ} (c : Fin d → ℝ) (δ : ℝ) (k : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  ∑ σ : Fin d → Bool, ‖Real.exp (∑ i, U3_corner c δ σ i * y i) * k y‖

/-- The a.e. version of the uniqueness theorem, on a sup-norm ball. -/
theorem U3_ae_zero_ball (d : ℕ) : ∀ (g : (Fin d → ℝ) → ℝ) (c : Fin d → ℝ) (ε : ℝ), 0 < ε →
    (∀ ξ ∈ Metric.ball c ε, LaplaceIntegrable g ξ) →
    (∀ ξ ∈ Metric.ball c ε, laplace g ξ = 0) → g =ᵐ[volume] 0 := by
  induction d with
  | zero =>
    intro g c ε hε _ h0
    have h1 := h0 c (Metric.mem_ball_self hε)
    unfold laplace at h1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, one_mul] at h1
    have hconst : ∀ x : Fin 0 → ℝ, g x = g c := fun x => by rw [Subsingleton.elim x c]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    rw [show (fun x => g x) = fun _ => g c from funext hconst, integral_const, smul_eq_mul,
      hvol] at h1
    simp only [ENNReal.one_toReal, one_mul] at h1
    exact eventually_of_forall fun x => by rw [hconst x, h1]; rfl
  | succ d ih =>
    intro g c ε hε hi h0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0 with he_def
    have he : MeasurePreserving e volume
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hes : MeasurePreserving e.symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) volume := he.symm
    have hcons : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
      simp [he_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero']
    set h : ℝ × (Fin d → ℝ) → ℝ := fun p => g (e.symm p) with h_def
    set c' : Fin d → ℝ := fun i => c (Fin.succ i)
    have hc0 : |c 0 - c 0| < ε := by rw [sub_self, abs_zero]; exact hε
    -- Step 1: the hypotheses in product coordinates.
    have hF : ∀ s : ℝ, |s - c 0| < ε → ∀ η ∈ Metric.ball c' ε,
        Integrable (fun p : ℝ × (Fin d → ℝ) =>
            Real.exp (s * p.1) * (Real.exp (∑ i, η i * p.2 i) * h p))
          ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) ∧
        ∫ p, Real.exp (s * p.1) * (Real.exp (∑ i, η i * p.2 i) * h p)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) = 0 := by
      intro s hs η hη
      have hmem := U3_cons_mem_ball hε hs hη
      set F : (Fin (d + 1) → ℝ) → ℝ := fun x =>
        Real.exp (∑ i, (Fin.cons s η : Fin (d + 1) → ℝ) i * x i) * g x with hF_def
      have hfun : (fun p : ℝ × (Fin d → ℝ) =>
          Real.exp (s * p.1) * (Real.exp (∑ i, η i * p.2 i) * h p)) = F ∘ e.symm := by
        funext p
        simp only [Function.comp_apply, hF_def, h_def]
        rw [hcons p, U3_sum_cons, Real.exp_add]
        ring
      rw [hfun]
      refine ⟨(hes.integrable_comp_emb e.symm.measurableEmbedding).2 (hi _ hmem), ?_⟩
      exact (hes.integral_comp e.symm.measurableEmbedding F).trans (h0 _ hmem)
    -- Step 2: Fubini, the one-variable transforms of `G η`.
    have hF3 : ∀ s : ℝ, |s - c 0| < ε → ∀ η ∈ Metric.ball c' ε,
        Integrable (fun t => Real.exp (s * t) * U3_slice h η t) ∧
          ∫ t, Real.exp (s * t) * U3_slice h η t = 0 := by
      intro s hs η hη
      obtain ⟨hI, hZ⟩ := hF s hs η hη
      have hinner : ∀ t : ℝ, ∫ y : Fin d → ℝ, Real.exp (s * (t, y).1) *
          (Real.exp (∑ i, η i * (t, y).2 i) * h (t, y)) = Real.exp (s * t) * U3_slice h η t := by
        intro t
        rw [U3_slice, ← integral_mul_left]
      refine ⟨hI.integral_prod_left.congr (eventually_of_forall hinner), ?_⟩
      exact (integral_congr_ae (eventually_of_forall fun t => (hinner t).symm)).trans
        ((integral_prod _ hI).symm.trans hZ)
    -- Step 3: U2 gives `G η = 0` a.e. for each `η`.
    have hF4 : ∀ η ∈ Metric.ball c' ε, U3_slice h η =ᵐ[volume] 0 := by
      intro η hη
      have hab : c 0 - ε < c 0 + ε := by linarith
      have hmem : ∀ s ∈ Ioo (c 0 - ε) (c 0 + ε), |s - c 0| < ε := fun s hs => by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hs.1, hs.2]
      have hmeas : AEStronglyMeasurable (U3_slice h η) volume :=
        U2_aesm_of_integrable (c := c 0) (hF3 (c 0) hc0 η hη).1
      exact ae_zero_of_laplace_eq_zero_Ioo (U3_slice h η) hmeas hab
        (fun s hs => (hF3 s (hmem s hs) η hη).1) (fun s hs => (hF3 s (hmem s hs) η hη).2)
    -- Step 4: integrability of a.e. slice against the corner exponentials.
    have hδ : 0 < ε / 2 := half_pos hε
    have hF5 : ∀ᵐ t ∂(volume : Measure ℝ), ∀ σ : Fin d → Bool,
        Integrable (fun y => Real.exp (∑ i, U3_corner c' (ε / 2) σ i * y i) * h (t, y)) := by
      rw [ae_all_iff]
      intro σ
      have hI := (hF (c 0) hc0 _ (U3_corner_mem_ball c' hε σ)).1
      filter_upwards [hI.prod_right_ae] with t ht
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (Real.exp_pos (c 0 * t)).ne') _).1 ht
    -- Step 5: vanishing on a countable dense set of `η`, for a.e. `t`.
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℝ)
    have hF6 : ∀ᵐ t ∂(volume : Measure ℝ), ∀ η ∈ Metric.ball c' (ε / 2) ∩ D,
        U3_slice h η t = 0 := by
      rw [ae_ball_iff (hDc.mono (inter_subset_right _ _))]
      intro η hη
      exact hF4 η (Metric.ball_subset_ball (by linarith) hη.1)
    -- Step 6: the induction hypothesis on a.e. slice.
    have hF8 : ∀ᵐ t ∂(volume : Measure ℝ), (fun y => h (t, y)) =ᵐ[volume] 0 := by
      filter_upwards [hF5, hF6] with t h5 h6
      have hkm : AEStronglyMeasurable (fun y => h (t, y)) volume :=
        U3_aesm_of_integrable (U3_continuous_lin _) (h5 (fun _ => true))
      have hbint : Integrable (U3_bound c' (ε / 2) (fun y => h (t, y))) :=
        integrable_finset_sum _ (fun σ _ => (h5 σ).norm)
      have hle : ∀ η ∈ Metric.ball c' (ε / 2), ∀ y,
          ‖Real.exp (∑ i, η i * y i) * h (t, y)‖ ≤ U3_bound c' (ε / 2) (fun y => h (t, y)) y := by
        intro η hη y
        have hη' : ∀ i, |η i - c' i| ≤ ε / 2 := U3_abs_le_of_mem_ball hδ hη
        simp only [U3_bound, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (U3_exp_le_corners c' η hη' y) (abs_nonneg _)
      have hint : ∀ η ∈ Metric.ball c' (ε / 2),
          Integrable (fun y => Real.exp (∑ i, η i * y i) * h (t, y)) := by
        intro η hη
        exact Integrable.mono' hbint
          ((U3_continuous_lin η).exp.aestronglyMeasurable.mul hkm)
          (eventually_of_forall (hle η hη))
      have hcont : ContinuousOn (fun η => U3_slice h η t) (Metric.ball c' (ε / 2)) := by
        refine continuousOn_of_dominated (fun η hη => (hint η hη).aestronglyMeasurable)
          (fun η hη => eventually_of_forall (hle η hη)) hbint (eventually_of_forall fun y => ?_)
        exact ((continuous_finset_sum _ fun i _ =>
          (continuous_apply i).mul continuous_const).exp.mul continuous_const).continuousOn
      have h6' : EqOn (fun η => U3_slice h η t) (fun _ => (0 : ℝ))
          (Metric.ball c' (ε / 2) ∩ D) := fun η hη => h6 η hη
      have hzero : EqOn (fun η => U3_slice h η t) (fun _ => (0 : ℝ)) (Metric.ball c' (ε / 2)) :=
        Set.EqOn.of_subset_closure h6' hcont continuousOn_const (inter_subset_left _ _)
          (hDd.open_subset_closure_inter Metric.isOpen_ball)
      exact ih (fun y => h (t, y)) c' (ε / 2) hδ hint (fun η hη => hzero hη)
    -- Step 7: back to the product, then to `ℝ^{d+1}`.
    have hgm : AEStronglyMeasurable g volume :=
      U3_aesm_of_integrable (U3_continuous_lin c) (hi c (Metric.mem_ball_self hε))
    have hhm : AEStronglyMeasurable h
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
      hgm.comp_measurePreserving hes
    have hF9 : h =ᵐ[(volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))] 0 := by
      have hmk := hhm.ae_eq_mk
      have hs : MeasurableSet {p : ℝ × (Fin d → ℝ) | hhm.mk h p = 0} :=
        hhm.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
      have h1 := Measure.ae_ae_of_ae_prod hmk
      have h2 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))),
          p ∈ {p : ℝ × (Fin d → ℝ) | hhm.mk h p = 0} := by
        refine (Measure.ae_prod_mem_iff_ae_ae_mem hs).2 ?_
        filter_upwards [h1, hF8] with t ht1 ht8
        filter_upwards [ht1, ht8] with y hy1 hy8
        show hhm.mk h (t, y) = 0
        rw [← hy1]
        exact hy8
      filter_upwards [hmk, h2] with p hp1 hp2
      rw [hp1]
      exact hp2
    have hfinal := he.quasiMeasurePreserving.ae_eq_comp hF9
    filter_upwards [hfinal] with x hx
    have hx' : g (e.symm (e x)) = 0 := hx
    rwa [MeasurableEquiv.symm_apply_apply] at hx'

/-- **Uniqueness of the Laplace transform** (lane U, final target). -/
theorem laplace_uniqueness {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hi : ∀ ξ ∈ U, LaplaceIntegrable g ξ) (h0 : ∀ ξ ∈ U, laplace g ξ = 0) : ∀ x, g x = 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
  have hae := U3_ae_zero_ball d g ξ₀ ε hε (fun ξ hξ => hi ξ (hball hξ))
    (fun ξ hξ => h0 ξ (hball hξ))
  have := (hg.ae_eq_iff_eq volume continuous_const).1 hae
  intro x
  exact congrFun this x

/-- Exact-type receipt for the SPEC statement. -/
example {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hi : ∀ ξ ∈ U, LaplaceIntegrable g ξ) (h0 : ∀ ξ ∈ U, laplace g ξ = 0) : ∀ x, g x = 0 :=
  laplace_uniqueness g hg hU hne hi h0

/-- Nonvacuity check: the statement applies to `g = 0` on `ℝ²` with `U = ℝ²`. -/
example : ∀ x : Fin 2 → ℝ, (fun _ => (0 : ℝ)) x = 0 :=
  laplace_uniqueness _ continuous_const isOpen_univ univ_nonempty
    (fun ξ _ => by simp [LaplaceIntegrable]) (fun ξ _ => by simp [laplace])

end MaxCaterpillar.TR

#print axioms MaxCaterpillar.TR.U3_ae_zero_ball
#print axioms MaxCaterpillar.TR.laplace_uniqueness
