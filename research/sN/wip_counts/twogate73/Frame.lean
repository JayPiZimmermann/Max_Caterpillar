import research.sN.wip_counts.twogate73.Setup

/-! # twogate73 / Frame: far-field intercepts in frame form

Fix a perfect matching `{p,q}, {r,s}` of the inputs ("frame"); `A = max(x_p,x_q)`,
`B = max(x_r,x_s)`. The four cross walls are the closed cones `x_a' = x_b' ≥ x_c, x_d` with
`c, a' ∈ {p,q}`, `d, b' ∈ {r,s}` (`CrossTuple`), parametrised by `wpt c d t = -t e_c - e_d`.

* `crease_on_wall` : if a far-field intercept `Gp k` vanishes on the open ray `wpt c d t`,
  `t > 0`, then at every `t0 > 0` the weighted crease of the zero-sum rows vanishing at
  `wpt c d t0` is zero (second difference along the ray).
* `FrameForm p q r s Φ` : `Φ = lin v + b₁ σ(x_p - x_q) + b₂ σ(x_r - x_s)`.
* `frame_basis`, `frame_expansion` : for a translation-invariant intercept in frame form,
  `Gp_k = κ (A - B) + Σ_y Gp_k(-e_y) φ_y` with `φ_q = σ(x_p-x_q)`, `φ_p = σ(x_q-x_p)`,
  `φ_s = σ(x_r-x_s)`, `φ_r = σ(x_s-x_r)`.
* `FM` (row proportional to `e_p - e_q` or `e_r - e_s`), `HasFreeCross`, `HasSepCross`,
  `MainRows` : the row hypotheses of the main case.
* `frameForm_of_main` : with at most four zero-sum rows, two of them frame rows, under
  `MainRows`, an intercept with `Tp k = 0` that vanishes on the free cross walls is in frame
  form.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipTwoGate73

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier MaxCaterpillar.Fiber
open MaxCaterpillar.Fiber.WipNormal73z2.C73 (FreePair)
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73 (pick_pos pick_zero pick_neg wpt)

variable {h₁ h₂ : ℕ}

/-! ## Scalar facts -/

lemma relu_add_relu_neg_abs (u : ℝ) : relu u + relu (-u) = |u| := by
  rcases le_total 0 u with h | h
  · rw [relu_of_nonneg h, relu_of_nonpos (by linarith), abs_of_nonneg h]
    ring
  · rw [relu_of_nonpos h, relu_of_nonneg (by linarith), abs_of_nonpos h]
    ring

lemma relu_one' : relu (1 : ℝ) = 1 := relu_of_nonneg zero_le_one
lemma relu_zero' : relu (0 : ℝ) = 0 := relu_of_nonpos le_rfl
lemma relu_neg_one' : relu (-1 : ℝ) = 0 := relu_of_nonpos (by norm_num)

lemma relu_mul_eq (lam u : ℝ) : relu (lam * u) = |lam| * relu u + min lam 0 * u := by
  rcases lt_trichotomy lam 0 with h | h | h
  · rw [abs_of_neg h, min_eq_left h.le]
    have e : lam * u = (-lam) * (-u) := by ring
    rw [e, relu_mul_pos (by linarith) (-u)]
    have := relu_sub_relu_neg u
    linear_combination lam * this
  · subst h
    simp only [abs_zero, min_self, zero_mul, add_zero]
    exact relu_zero'
  · rw [abs_of_pos h, min_eq_right h.le, zero_mul, add_zero]
    exact relu_mul_pos h u

lemma lin_wpt (a : Point 4) (c d : Fin 4) (t : ℝ) : lin a (wpt c d t) = -(t * a c) - a d := by
  unfold wpt
  rw [lin_add_right, lin_smul_right, lin_smul_right, lin_unitVec, lin_unitVec]
  ring

/-- The sum over `Fin 4` through a labelling `p, q, r, s`. -/
lemma sum_four {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (f : Fin 4 → ℝ) : ∑ i, f i = f p + f q + f r + f s := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {p, q, r, s} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcov i
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hrs]
  · ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hqr, hqs⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpq, hpr, hps⟩

/-! ## The crease of an intercept along a wall ray -/

lemma pick_second_diff (sj ac ad t0 δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : sj = 0 → -(t0 * ac) - ad ≠ 0 → |δ * ac| < |-(t0 * ac) - ad|) :
    pick sj (-((t0 + δ) * ac) - ad) (relu (-((t0 + δ) * ac) - ad)) +
      pick sj (-((t0 - δ) * ac) - ad) (relu (-((t0 - δ) * ac) - ad)) -
      2 * pick sj (-(t0 * ac) - ad) (relu (-(t0 * ac) - ad)) =
    if sj = 0 ∧ -(t0 * ac) - ad = 0 then δ * |ac| else 0 := by
  rcases lt_trichotomy sj 0 with hs | hs | hs
  · rw [pick_neg hs, pick_neg hs, pick_neg hs, if_neg (fun h => hs.ne h.1)]
    ring
  · rw [pick_zero hs, pick_zero hs, pick_zero hs]
    by_cases h0 : -(t0 * ac) - ad = 0
    · rw [if_pos ⟨hs, h0⟩, h0]
      have e1 : -((t0 + δ) * ac) - ad = -(δ * ac) := by linarith
      have e2 : -((t0 - δ) * ac) - ad = δ * ac := by linarith
      rw [e1, e2, relu_zero']
      have h1 := relu_add_relu_neg_abs (δ * ac)
      rw [abs_mul, abs_of_nonneg hδ] at h1
      linarith
    · rw [if_neg (fun h => h0 h.2)]
      have hb : |-(δ * ac)| < |-(t0 * ac) - ad| := by
        rw [abs_neg]
        exact hsmall hs h0
      have key := WipNormal73z2.C73.relu_second_diff_zero (Or.inl hb)
      have e1 : -((t0 + δ) * ac) - ad = (-(t0 * ac) - ad) + -(δ * ac) := by ring
      have e2 : -((t0 - δ) * ac) - ad = (-(t0 * ac) - ad) - -(δ * ac) := by ring
      rw [e1, e2, key]
      ring
  · rw [pick_pos hs, pick_pos hs, pick_pos hs, if_neg (fun h => hs.ne' h.1)]
    ring

/-- **Crease along a wall ray.** If `Gp k` vanishes on the open ray `wpt c d t` (`t > 0`), then
at every `t0 > 0` the zero-sum rows vanishing at `wpt c d t0` have zero weighted crease. -/
theorem crease_on_wall (nt : ZNet 4 h₁ h₂) (k : Fin h₂) (c d : Fin 4) {t0 : ℝ} (ht0 : 0 < t0)
    (hvan : ∀ t, 0 < t → nt.Gp k (wpt c d t) = 0) :
    ∑ j, nt.W k j * (if nt.s j = 0 ∧ -(t0 * nt.A j c) - nt.A j d = 0 then |nt.A j c| else 0)
      = 0 := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j, nt.s j = 0 → -(t0 * nt.A j c) - nt.A j d ≠ 0 →
      |δ * nt.A j c| < |-(t0 * nt.A j c) - nt.A j d| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h0 : -(t0 * nt.A j c) - nt.A j d = 0
    · exact Filter.eventually_of_forall fun δ _ h => absurd h0 h
    · have hc : ContinuousAt (fun δ : ℝ => |δ * nt.A j c|) 0 :=
        ((continuous_id.mul continuous_const).abs).continuousAt
      have hlt : (fun δ : ℝ => |δ * nt.A j c|) 0 <
          (fun _ : ℝ => |-(t0 * nt.A j c) - nt.A j d|) 0 := by
        simp only [zero_mul, abs_zero]
        exact abs_pos.2 h0
      exact (hc.eventually_lt continuousAt_const hlt).mono fun δ hδ _ _ => hδ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ0 : 0 < min (ε / 2) (t0 / 2) := lt_min (by linarith) (by linarith)
  have hδε : dist (min (ε / 2) (t0 / 2)) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδt : min (ε / 2) (t0 / 2) ≤ t0 / 2 := min_le_right _ _
  set δ := min (ε / 2) (t0 / 2)
  have hsm := hball hδε
  have h1 := hvan (t0 + δ) (by linarith)
  have h2 := hvan (t0 - δ) (by linarith)
  have h3 := hvan t0 ht0
  unfold ZNet.Gp at h1 h2 h3
  simp only [lin_wpt] at h1 h2 h3
  have key : ∑ j, nt.W k j *
      (if nt.s j = 0 ∧ -(t0 * nt.A j c) - nt.A j d = 0 then δ * |nt.A j c| else 0) = 0 := by
    have e : ∀ j, nt.W k j *
        (if nt.s j = 0 ∧ -(t0 * nt.A j c) - nt.A j d = 0 then δ * |nt.A j c| else 0) =
        nt.W k j * pick (nt.s j) (-((t0 + δ) * nt.A j c) - nt.A j d)
            (relu (-((t0 + δ) * nt.A j c) - nt.A j d)) +
          nt.W k j * pick (nt.s j) (-((t0 - δ) * nt.A j c) - nt.A j d)
            (relu (-((t0 - δ) * nt.A j c) - nt.A j d)) -
          2 * (nt.W k j * pick (nt.s j) (-(t0 * nt.A j c) - nt.A j d)
            (relu (-(t0 * nt.A j c) - nt.A j d))) := by
      intro j
      rw [← pick_second_diff (nt.s j) (nt.A j c) (nt.A j d) t0 δ hδ0.le (hsm j)]
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, h2, h3]
    ring
  have e2 : ∀ j, nt.W k j *
      (if nt.s j = 0 ∧ -(t0 * nt.A j c) - nt.A j d = 0 then δ * |nt.A j c| else 0) =
      δ * (nt.W k j * (if nt.s j = 0 ∧ -(t0 * nt.A j c) - nt.A j d = 0 then |nt.A j c| else 0)) := by
    intro j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => e2 j, ← Finset.mul_sum] at key
  exact (mul_eq_zero.1 key).resolve_left hδ0.ne'

/-! ## Frame form -/

/-- `Φ = lin v + b₁ σ(x_p - x_q) + b₂ σ(x_r - x_s)`. -/
def FrameForm (p q r s : Fin 4) (Φ : Point 4 → ℝ) : Prop :=
  ∃ (v : Point 4) (b1 b2 : ℝ), ∀ x, Φ x = lin v x + b1 * relu (x p - x q) + b2 * relu (x r - x s)

lemma FrameForm.add {p q r s : Fin 4} {Φ Ψ : Point 4 → ℝ} (h1 : FrameForm p q r s Φ)
    (h2 : FrameForm p q r s Ψ) : FrameForm p q r s (fun x => Φ x + Ψ x) := by
  obtain ⟨v, b1, b2, hv⟩ := h1
  obtain ⟨w, c1, c2, hw⟩ := h2
  exact ⟨v + w, b1 + c1, b2 + c2, fun x => by show Φ x + Ψ x = _; rw [hv, hw, lin_add_left]; ring⟩

lemma FrameForm.of_lin {p q r s : Fin 4} (v : Point 4) : FrameForm p q r s (fun x => lin v x) :=
  ⟨v, 0, 0, fun x => by show lin v x = _; ring⟩

lemma FrameForm.zero {p q r s : Fin 4} : FrameForm p q r s (fun _ => 0) :=
  ⟨0, 0, 0, fun x => by show (0:ℝ) = _; rw [lin_zero_left]; ring⟩

lemma FrameForm.congr {p q r s : Fin 4} {Φ Ψ : Point 4 → ℝ} (h : FrameForm p q r s Φ)
    (e : ∀ x, Ψ x = Φ x) : FrameForm p q r s Ψ := by
  obtain ⟨v, b1, b2, hv⟩ := h
  exact ⟨v, b1, b2, fun x => by rw [e, hv]⟩

lemma FrameForm.sum {p q r s : Fin 4} {ι : Type*} (S : Finset ι) (f : ι → Point 4 → ℝ)
    (h : ∀ i ∈ S, FrameForm p q r s (f i)) : FrameForm p q r s (fun x => ∑ i in S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact FrameForm.zero.congr fun x => Finset.sum_empty
  | @insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x => Finset.sum_insert ha

/-- A row proportional to `e_p - e_q` or to `e_r - e_s` (possibly zero). -/
def FM (p q r s : Fin 4) (a : Point 4) : Prop :=
  ∃ lam : ℝ, (∀ i, a i = lam * (if i = p then 1 else 0) - lam * (if i = q then 1 else 0)) ∨
    (∀ i, a i = lam * (if i = r then 1 else 0) - lam * (if i = s then 1 else 0))

lemma lin_pairVec {a : Point 4} {lam : ℝ} {p q : Fin 4}
    (ha : ∀ i, a i = lam * (if i = p then 1 else 0) - lam * (if i = q then 1 else 0))
    (x : Point 4) : lin a x = lam * (x p - x q) := by
  unfold lin
  simp only [ha, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma frameForm_FM_term {p q r s : Fin 4} {a : Point 4} (ha : FM p q r s a) (W : ℝ) :
    FrameForm p q r s (fun x => W * relu (lin a x)) := by
  obtain ⟨lam, h | h⟩ := ha
  · refine ⟨fun i => (W * min lam 0) * (if i = p then 1 else 0) -
      (W * min lam 0) * (if i = q then 1 else 0), W * |lam|, 0, fun x => ?_⟩
    have hv' : lin (fun i => (W * min lam 0) * (if i = p then (1:ℝ) else 0) -
        (W * min lam 0) * (if i = q then 1 else 0)) x = (W * min lam 0) * (x p - x q) :=
      lin_pairVec (fun i => rfl) x
    show W * relu (lin a x) = _
    rw [lin_pairVec h, relu_mul_eq, hv']
    ring
  · refine ⟨fun i => (W * min lam 0) * (if i = r then 1 else 0) -
      (W * min lam 0) * (if i = s then 1 else 0), 0, W * |lam|, fun x => ?_⟩
    have hv' : lin (fun i => (W * min lam 0) * (if i = r then (1:ℝ) else 0) -
        (W * min lam 0) * (if i = s then 1 else 0)) x = (W * min lam 0) * (x r - x s) :=
      lin_pairVec (fun i => rfl) x
    show W * relu (lin a x) = _
    rw [lin_pairVec h, relu_mul_eq, hv']
    ring

/-- **Basis change.** For `Σ v = 0`, a frame-form function is
`κ (A - B) + Σ_y γ_y φ_y` with `κ = v_p + v_q`. -/
theorem frame_basis {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (v : Point 4) (hv : ∑ i, v i = 0) (b1 b2 : ℝ) (x : Point 4) :
    lin v x + b1 * relu (x p - x q) + b2 * relu (x r - x s) =
      (v p + v q) * (max (x p) (x q) - max (x r) (x s)) + (b1 - v q) * relu (x p - x q) +
        (-v p) * relu (x q - x p) + (b2 - v s) * relu (x r - x s) +
        (-v r) * relu (x s - x r) := by
  have hl : lin v x = v p * x p + v q * x q + v r * x r + v s * x s := by
    unfold lin
    rw [sum_four hpq hpr hps hqr hqs hrs hcov (fun i => v i * x i)]
  have hsum : v p + v q + v r + v s = 0 := by
    rw [← sum_four hpq hpr hps hqr hqs hrs hcov v]
    exact hv
  have hA : max (x p) (x q) = relu (x p - x q) + x q := by
    rw [relu_sub_add]
    exact max_comm _ _
  have hB : max (x r) (x s) = relu (x r - x s) + x s := by
    rw [relu_sub_add]
    exact max_comm _ _
  have h1 : relu (x q - x p) = relu (x p - x q) - (x p - x q) := by
    have := relu_sub_relu_neg (x p - x q)
    rw [neg_sub] at this
    linarith
  have h2 : relu (x s - x r) = relu (x r - x s) - (x r - x s) := by
    have := relu_sub_relu_neg (x r - x s)
    rw [neg_sub] at this
    linarith
  rw [hl, hA, hB, h1, h2]
  linear_combination (relu (x r - x s) + x s) * hsum

lemma unitVec_self (i : Fin 4) : (unitVec i : Point 4) i = 1 := by
  rw [unitVec_apply, if_pos rfl]

lemma unitVec_ne {i j : Fin 4} (h : j ≠ i) : (unitVec i : Point 4) j = 0 := by
  rw [unitVec_apply, if_neg h]

/-- **Frame expansion** of a translation-invariant intercept in frame form. -/
theorem frame_expansion (nt : ZNet 4 h₁ 3) (k : Fin 3) (hTk : nt.Tp k = 0)
    {p q r s : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (hcov : ∀ i : Fin 4, i = p ∨ i = q ∨ i = r ∨ i = s)
    (hF : FrameForm p q r s (nt.Gp k)) :
    ∃ κ : ℝ, ∀ x, nt.Gp k x = κ * (max (x p) (x q) - max (x r) (x s)) +
      nt.Gp k (-unitVec q) * relu (x p - x q) + nt.Gp k (-unitVec p) * relu (x q - x p) +
      nt.Gp k (-unitVec s) * relu (x r - x s) + nt.Gp k (-unitVec r) * relu (x s - x r) := by
  obtain ⟨v, b1, b2, hv⟩ := hF
  have hsv : ∑ i, v i = 0 := by
    have e1 := Gp_add_diag nt k 0 1
    rw [hTk, mul_zero, add_zero, Gp_zero, zero_add, hv] at e1
    rw [lin_diag] at e1
    simp only [diag, sub_self, relu_zero', mul_zero, add_zero, one_mul] at e1
    exact e1
  have gq : nt.Gp k (-unitVec q) = b1 - v q := by
    rw [hv, lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hpq, unitVec_ne hrs.symm, unitVec_ne hqr.symm,
      unitVec_ne hqs.symm]
    rw [show (-0 : ℝ) - -1 = 1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_one',
      relu_zero']
    ring
  have gp : nt.Gp k (-unitVec p) = -v p := by
    rw [hv, lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hpq.symm, unitVec_ne hpr.symm,
      unitVec_ne hps.symm]
    rw [show (-1 : ℝ) - -0 = -1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_neg_one',
      relu_zero']
    ring
  have gs : nt.Gp k (-unitVec s) = b2 - v s := by
    rw [hv, lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hps, unitVec_ne hqs, unitVec_ne hrs]
    rw [show (-0 : ℝ) - -1 = 1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_one',
      relu_zero']
    ring
  have gr : nt.Gp k (-unitVec r) = -v r := by
    rw [hv, lin_neg_right, lin_unitVec]
    simp only [Pi.neg_apply, unitVec_self, unitVec_ne hpr, unitVec_ne hqr, unitVec_ne hrs.symm]
    rw [show (-1 : ℝ) - -0 = -1 by norm_num, show (-0 : ℝ) - -0 = 0 by norm_num, relu_neg_one',
      relu_zero']
    ring
  refine ⟨v p + v q, fun x => ?_⟩
  rw [gq, gp, gs, gr, hv, frame_basis hpq hpr hps hqr hqs hrs hcov v hsv]

/-! ## The intercept as linear part plus zero-sum hinges -/

lemma Gp_decomp (nt : ZNet 4 h₁ h₂) (k : Fin h₂) (x : Point 4) :
    nt.Gp k x = lin (∑ j, (nt.W k j * pick (nt.s j) 1 0) • nt.A j) x +
      ∑ j in Finset.univ.filter (fun j => nt.s j = 0), nt.W k j * relu (lin (nt.A j) x) := by
  rw [lin_sum_left, Finset.sum_filter, ← Finset.sum_add_distrib]
  unfold ZNet.Gp
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_smul_left]
  rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
  · rw [pick_neg hs, pick_neg hs, if_neg hs.ne]
    ring
  · rw [pick_zero hs, pick_zero hs, if_pos hs]
    ring
  · rw [pick_pos hs, pick_pos hs, if_neg hs.ne']
    ring

end MaxCaterpillar.Fiber.WipTwoGate73
