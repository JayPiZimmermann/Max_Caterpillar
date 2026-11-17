import research.sN.wip_counts.branch66.Reduce
import research.sN.wip_counts.sep66.MixedRays
import MaxCaterpillar.Fiber.Mixed65.PhysicalMinimalExtraction

/-! # The chart dichotomy for exact networks over the normalized mixed first layer

For an exact `Network 4 6 6` with first-hidden-layer weights `Mixed65.firstRows t` (any biases),
the three
residual systems (translation zero, positive tail, negative tail) satisfy `Wide6`, so exactly one
of the cleared chart conditions `PAg t 1` and `PBg t 1` holds for the second-hidden-layer weights
(`net_dichotomy`).

`PAg α β M w` and `PBg α β M w` are polynomial in `(α, β, M, w)` (consumer: closedness in
`Label.lean`); with `α = t`, `β = 1` they are the neuron forms `TypeAn`, `TypeBn` of the ray values
`mx₁ = -(U + tT)/W`, `mx₂ = -(U + tV)/W`, `mx₃ = -tV/W`, `mx₆ = -tT/W` of the gates
`U σ(q) + V σ(b) + W σ(c) + T σ(tq - b)`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipBranch66

open BigOperators MaxCaterpillar.Frontier MaxCaterpillar.Fiber.Mixed65
open MaxCaterpillar.Fiber.WipSep66 (mx₁ mx₂ mx₃ mx₆ mwt mixed_class1 mixed_class2 mixed_class6
  mixed_rel gate_e₁ gate_e₂ gate_e₃ gate_e₆ relu_zero')

/-! ## The cleared chart conditions -/

/-- Chart A, cleared: `α/β` plays the role of `t`. -/
def PAg (α β : ℝ) (M : Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℝ) : Prop :=
  ∃ i₁ i₂ i₃ : Fin 6,
    (β * M i₁ 0 + α * M i₁ 3 = -(β * M i₁ 2) ∧
      β * M i₁ 0 + α * M i₁ 1 = -((β + α) * M i₁ 2) ∧ M i₁ 3 = M i₁ 2 ∧
      1 / 6 ≤ w i₁ * |M i₁ 2|) ∧
    (β * M i₂ 0 + α * M i₂ 1 = -((β + α) * M i₂ 2) ∧ M i₂ 1 = 0 ∧
      0 ≤ (β * M i₂ 0 + α * M i₂ 3) * M i₂ 2 ∧ w i₂ * |M i₂ 2| ≤ -(1 / 6)) ∧
    (β * M i₃ 0 + α * M i₃ 1 = -((β + α) * M i₃ 2) ∧ M i₃ 1 = -M i₃ 2 ∧
      (β * M i₃ 0 + α * M i₃ 3) * M i₂ 2 = (β * M i₂ 0 + α * M i₂ 3) * M i₃ 2 ∧
      1 / 6 ≤ w i₃ * |M i₃ 2|)

/-- Chart B, cleared. -/
def PBg (α β : ℝ) (M : Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℝ) : Prop :=
  ∃ j₁ j₂ j₃ : Fin 6,
    (M j₁ 3 = M j₁ 2 ∧ β * M j₁ 0 + α * M j₁ 3 = -(β * M j₁ 2) ∧
      0 ≤ (β * M j₁ 0 + α * M j₁ 1) * M j₁ 2 ∧ 1 / 6 ≤ w j₁ * |M j₁ 2|) ∧
    (M j₂ 3 = 0 ∧ β * M j₂ 0 + α * M j₂ 3 = -(β * M j₂ 2) ∧
      (β * M j₂ 0 + α * M j₂ 1) * M j₁ 2 = (β * M j₁ 0 + α * M j₁ 1) * M j₂ 2 ∧
      w j₂ * |M j₂ 2| ≤ -(1 / 6)) ∧
    (β * M j₃ 0 + α * M j₃ 3 = -(β * M j₃ 2) ∧
      β * M j₃ 0 + α * M j₃ 1 = -((β + α) * M j₃ 2) ∧ M j₃ 3 = 0 ∧
      1 / 6 ≤ w j₃ * |M j₃ 2|)

/-! ## Ray values of the gates -/

noncomputable def rm1 (t : ℝ) (M : Fin 6 → Fin 6 → ℝ) (i : Fin 6) : ℝ := -(M i 0 + t * M i 3) / M i 2
noncomputable def rm2 (t : ℝ) (M : Fin 6 → Fin 6 → ℝ) (i : Fin 6) : ℝ := -(M i 0 + t * M i 1) / M i 2
noncomputable def rm3 (t : ℝ) (M : Fin 6 → Fin 6 → ℝ) (i : Fin 6) : ℝ := -(t * M i 1) / M i 2
noncomputable def rm6 (t : ℝ) (M : Fin 6 → Fin 6 → ℝ) (i : Fin 6) : ℝ := -(t * M i 3) / M i 2

theorem ne_of_wpos {w c : ℝ} (h : 1 / 6 ≤ w * |c|) : c ≠ 0 := by
  intro hc
  rw [hc, abs_zero, mul_zero] at h
  norm_num at h

theorem ne_of_wneg {w c : ℝ} (h : w * |c| ≤ -(1 / 6)) : c ≠ 0 := by
  intro hc
  rw [hc, abs_zero, mul_zero] at h
  norm_num at h

theorem ndiv_eq {a c k : ℝ} (hc : c ≠ 0) : -a / c = k ↔ a = -(k * c) := by
  rw [div_eq_iff hc]
  constructor <;> intro h <;> linarith

theorem ndiv_nonpos {a c : ℝ} (hc : c ≠ 0) : -a / c ≤ 0 ↔ 0 ≤ a * c := by
  rw [neg_div, neg_nonpos, div_nonneg_iff, mul_nonneg_iff]

theorem ndiv_eq_ndiv {a c a' c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) :
    -a / c = -a' / c' ↔ a * c' = a' * c := by
  rw [div_eq_div_iff hc hc']
  constructor <;> intro h <;> linarith

theorem tmul_eq {t b c : ℝ} (ht : t ≠ 0) : t * b = -(-t * c) ↔ b = c := by
  constructor
  · intro h
    apply mul_left_cancel₀ ht
    linarith
  · intro h
    rw [h]
    ring

theorem tmul_eq_zero {t b c : ℝ} (ht : t ≠ 0) : t * b = -(0 * c) ↔ b = 0 := by
  constructor
  · intro h
    have : t * b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  · intro h
    rw [h]
    ring

theorem tmul_eq_neg {t b c : ℝ} (ht : t ≠ 0) : t * b = -(t * c) ↔ b = -c := by
  constructor
  · intro h
    apply mul_left_cancel₀ ht
    linarith
  · intro h
    rw [h]
    ring

theorem typeAn_iff {t : ℝ} (ht : 0 < t) (M : Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℝ) :
    TypeAn t (rm1 t M) (rm2 t M) (rm3 t M) (rm6 t M) (fun i => w i * |M i 2|) ↔
      PAg t 1 M w := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  unfold TypeAn PAg rm1 rm2 rm3 rm6
  simp only [one_mul]
  constructor
  · rintro ⟨i₁, i₂, i₃, ⟨a1, a2, a6, aw⟩, ⟨b2, b3, b1, bw⟩, ⟨c2, c3, c1, cw⟩⟩
    have h1 := ne_of_wpos aw
    have h2 := ne_of_wneg bw
    have h3 := ne_of_wpos cw
    rw [ndiv_eq h1, one_mul] at a1
    rw [ndiv_eq h1] at a2
    rw [ndiv_eq h1, tmul_eq ht0] at a6
    rw [ndiv_eq h2] at b2
    rw [ndiv_eq h2, tmul_eq_zero ht0] at b3
    rw [ndiv_nonpos h2] at b1
    rw [ndiv_eq h3] at c2
    rw [ndiv_eq h3, tmul_eq_neg ht0] at c3
    rw [ndiv_eq_ndiv h3 h2] at c1
    exact ⟨i₁, i₂, i₃, ⟨a1, a2, a6, aw⟩, ⟨b2, b3, b1, bw⟩, ⟨c2, c3, c1, cw⟩⟩
  · rintro ⟨i₁, i₂, i₃, ⟨a1, a2, a6, aw⟩, ⟨b2, b3, b1, bw⟩, ⟨c2, c3, c1, cw⟩⟩
    have h1 := ne_of_wpos aw
    have h2 := ne_of_wneg bw
    have h3 := ne_of_wpos cw
    refine ⟨i₁, i₂, i₃, ⟨?_, ?_, ?_, aw⟩, ⟨?_, ?_, ?_, bw⟩, ⟨?_, ?_, ?_, cw⟩⟩
    · rw [ndiv_eq h1, one_mul]; exact a1
    · rw [ndiv_eq h1]; exact a2
    · rw [ndiv_eq h1, tmul_eq ht0]; exact a6
    · rw [ndiv_eq h2]; exact b2
    · rw [ndiv_eq h2, tmul_eq_zero ht0]; exact b3
    · rw [ndiv_nonpos h2]; exact b1
    · rw [ndiv_eq h3]; exact c2
    · rw [ndiv_eq h3, tmul_eq_neg ht0]; exact c3
    · rw [ndiv_eq_ndiv h3 h2]; exact c1

theorem typeBn_iff {t : ℝ} (ht : 0 < t) (M : Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℝ) :
    TypeBn t (rm1 t M) (rm2 t M) (rm3 t M) (rm6 t M) (fun i => w i * |M i 2|) ↔
      PBg t 1 M w := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  unfold TypeBn PBg rm1 rm2 rm6
  simp only [one_mul]
  constructor
  · rintro ⟨j₁, j₂, j₃, ⟨d6, d1, d2, dw⟩, ⟨e6, e1, e2, ew⟩, ⟨f1, f2, f6, fw⟩⟩
    have h1 := ne_of_wpos dw
    have h2 := ne_of_wneg ew
    have h3 := ne_of_wpos fw
    rw [ndiv_eq h1, tmul_eq ht0] at d6
    rw [ndiv_eq h1, one_mul] at d1
    rw [ndiv_nonpos h1] at d2
    rw [ndiv_eq h2, tmul_eq_zero ht0] at e6
    rw [ndiv_eq h2, one_mul] at e1
    rw [ndiv_eq_ndiv h2 h1] at e2
    rw [ndiv_eq h3, one_mul] at f1
    rw [ndiv_eq h3] at f2
    rw [ndiv_eq h3, tmul_eq_zero ht0] at f6
    exact ⟨j₁, j₂, j₃, ⟨d6, d1, d2, dw⟩, ⟨e6, e1, e2, ew⟩, ⟨f1, f2, f6, fw⟩⟩
  · rintro ⟨j₁, j₂, j₃, ⟨d6, d1, d2, dw⟩, ⟨e6, e1, e2, ew⟩, ⟨f1, f2, f6, fw⟩⟩
    have h1 := ne_of_wpos dw
    have h2 := ne_of_wneg ew
    have h3 := ne_of_wpos fw
    refine ⟨j₁, j₂, j₃, ⟨?_, ?_, ?_, dw⟩, ⟨?_, ?_, ?_, ew⟩, ⟨?_, ?_, ?_, fw⟩⟩
    · rw [ndiv_eq h1, tmul_eq ht0]; exact d6
    · rw [ndiv_eq h1, one_mul]; exact d1
    · rw [ndiv_nonpos h1]; exact d2
    · rw [ndiv_eq h2, tmul_eq_zero ht0]; exact e6
    · rw [ndiv_eq h2, one_mul]; exact e1
    · rw [ndiv_eq_ndiv h2 h1]; exact e2
    · rw [ndiv_eq h3, one_mul]; exact f1
    · rw [ndiv_eq h3]; exact f2
    · rw [ndiv_eq h3, tmul_eq_zero ht0]; exact f6

/-! ## Residual systems indexed by all six second-hidden-layer neurons -/

/-- Gates `M j 0 σ(q) + M j 1 σ(b) + M j 2 σ(c) + M j 3 σ(tq-b)`, output weights `o`,
feature-linear remainder with coefficients `a b c d`. -/
noncomputable def gateSys (M : Fin 6 → Fin 6 → ℝ) (o : Fin 6 → ℝ) (a b c d : ℝ) :
    ResidualSystem (Fin 6) where
  lU := a
  lV := b
  lW := c
  lT := d
  out := o
  U := fun j => M j 0
  V := fun j => M j 1
  W := fun j => M j 2
  T := fun j => M j 3

theorem gs_mx₁ (M : Fin 6 → Fin 6 → ℝ) (o : Fin 6 → ℝ) (a b c d t : ℝ) (ht : 0 < t) (i : Fin 6) :
    mx₁ (gateSys M o a b c d) t i = rm1 t M i := by
  unfold mx₁
  rw [gate_e₁ _ t ht]
  rfl

theorem gs_mx₂ (M : Fin 6 → Fin 6 → ℝ) (o : Fin 6 → ℝ) (a b c d t : ℝ) (ht : 0 < t) (i : Fin 6) :
    mx₂ (gateSys M o a b c d) t i = rm2 t M i := by
  unfold mx₂
  rw [gate_e₂ _ t ht]
  rfl

theorem gs_mx₃ (M : Fin 6 → Fin 6 → ℝ) (o : Fin 6 → ℝ) (a b c d t : ℝ) (ht : 0 < t) (i : Fin 6) :
    mx₃ (gateSys M o a b c d) t i = rm3 t M i := by
  unfold mx₃
  rw [gate_e₃ _ t ht]
  rfl

theorem gs_mx₆ (M : Fin 6 → Fin 6 → ℝ) (o : Fin 6 → ℝ) (a b c d t : ℝ) (ht : 0 < t) (i : Fin 6) :
    mx₆ (gateSys M o a b c d) t i = rm6 t M i := by
  unfold mx₆
  rw [gate_e₆ _ t ht]
  rfl

theorem gs_mwt (M : Fin 6 → Fin 6 → ℝ) (o : Fin 6 → ℝ) (a b c d : ℝ) (i : Fin 6) :
    mwt (gateSys M o a b c d) i = o i * |M i 2| := rfl

theorem sum_ite_filter (Q R : Fin 6 → Prop) [DecidablePred Q] [DecidablePred R]
    (f g : Fin 6 → ℝ) :
    (∑ i in Finset.univ.filter Q, (if R i then f i else 0) * g i) =
      ∑ i in (Finset.univ.filter R).filter Q, f i * g i := by
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hQ : Q i <;> by_cases hR : R i <;> simp [hQ, hR]

/-- The class conditions of a represented gate system, as a `Classes` record over the neurons
whose output weight is not switched off. -/
theorem classes_of_rep (M : Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℝ) (R : Fin 6 → Prop)
    [DecidablePred R] (a b c d t : ℝ) (ht : 0 < t)
    (hrep : (gateSys M (fun i => if R i then w i else 0) a b c d).Represents t) :
    Classes t (rm1 t M) (rm2 t M) (rm3 t M) (rm6 t M) (fun i => w i * |M i 2|)
      (Finset.univ.filter R) where
  c1 u v huv := by
    have h := mixed_class1 _ t ht hrep u v huv
    simp only [gs_mx₁ _ _ _ _ _ _ t ht, gs_mx₂ _ _ _ _ _ _ t ht, gs_mwt] at h
    rw [sum_ite_filter] at h
    exact h
  c2 u v huv := by
    have h := mixed_class2 _ t ht hrep u v huv
    simp only [gs_mx₂ _ _ _ _ _ _ t ht, gs_mx₃ _ _ _ _ _ _ t ht, gs_mwt] at h
    rw [sum_ite_filter] at h
    exact h
  c6 u v huv := by
    have h := mixed_class6 _ t ht hrep u v huv
    simp only [gs_mx₆ _ _ _ _ _ _ t ht, gs_mx₁ _ _ _ _ _ _ t ht, gs_mwt] at h
    rw [sum_ite_filter] at h
    exact h

/-! ## The three representations of an exact network -/

theorem form_lin (t q b c : ℝ) (l : Fin 6 → ℝ) (M : Fin 6 → Fin 6 → ℝ) :
    form t (∑ j, l j * M j 0) (∑ j, l j * M j 1) (∑ j, l j * M j 2) (∑ j, l j * M j 3) q b c =
      ∑ j, l j * form t (M j 0) (M j 1) (M j 2) (M j 3) q b c := by
  simp only [form, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rep_tail (net : Network 4 6 6) (t : ℝ) (hW : net.W₁ = firstRows t)
    (hmax : ∀ y, net.eval y = Maximum 4 y) (k : Fin 6)
    (hk : ∀ x : InvariantState, invariantTarget x =
      (∑ j in Finset.univ.filter (fun j => 0 < net.W₂ j k),
        net.w₃ j * physicalInvariantPart net t j x) +
      ∑ j in Finset.univ.filter (fun j => net.W₂ j k = 0),
        net.w₃ j * relu (physicalInvariantPart net t j x)) :
    (gateSys net.W₂ (fun i => if net.W₂ i k = 0 then net.w₃ i else 0)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 0)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 1)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 2)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 3)).Represents t := by
  intro q b c
  have h := hk (q, b, c)
  show max (max (q + b) b) (relu c) =
    form t (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 0)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 1)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 2)
      (∑ j, (if 0 < net.W₂ j k then net.w₃ j else 0) * net.W₂ j 3) q b c +
    ∑ i, (if net.W₂ i k = 0 then net.w₃ i else 0) *
      relu (form t (net.W₂ i 0) (net.W₂ i 1) (net.W₂ i 2) (net.W₂ i 3) q b c)
  rw [form_lin]
  change max (max (q + b) b) (relu c) = _ at h
  rw [h]
  congr 1
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [physicalInvariantPart, readout]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [physicalInvariantPart, readout]

theorem rep_zero (net : Network 4 6 6) (t : ℝ) (hW : net.W₁ = firstRows t)
    (hmax : ∀ y, net.eval y = Maximum 4 y) :
    (gateSys net.W₂ (fun i => if True then net.w₃ i else 0) 0 0 0 0).Represents t := by
  intro q b c
  have h := physical_recession_signed_carrier_identity net t hW hmax (q, b, c) 0
  simp only [relu_zero', neg_zero, mul_zero, zero_add] at h
  change max (max (q + b) b) (relu c) = form t 0 0 0 0 q b c +
    ∑ i, (if True then net.w₃ i else 0) *
      relu (form t (net.W₂ i 0) (net.W₂ i 1) (net.W₂ i 2) (net.W₂ i 3) q b c)
  have hb : form t 0 0 0 0 q b c = 0 := by simp [form]
  rw [hb, zero_add]
  change _ = max (max (q + b) b) (relu c) at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  simp [physicalInvariantPart, readout]

/-! ## The dichotomy for exact networks over the normalized mixed first layer -/

theorem net_wide6 (net : Network 4 6 6) (t : ℝ) (ht : 0 < t) (hW : net.W₁ = firstRows t)
    (hmax : ∀ y, net.eval y = Maximum 4 y) :
    Wide6 t (rm1 t net.W₂) (rm2 t net.W₂) (rm3 t net.W₂) (rm6 t net.W₂)
      (fun i => net.w₃ i * |net.W₂ i 2|)
      (Finset.univ.filter (fun j => net.W₂ j 4 = 0))
      (Finset.univ.filter (fun j => net.W₂ j 5 = 0)) := by
  obtain ⟨hs4, hs5, hrem⟩ := physical_recession_diagonal_extraction net t hW hmax
  have hrepP := rep_tail net t hW hmax 4 (fun x => (hrem x).1)
  have hrepM := rep_tail net t hW hmax 5 (fun x => (hrem x).2)
  have hrep0 := rep_zero net t hW hmax
  have hall := classes_of_rep net.W₂ net.w₃ (fun _ => True) 0 0 0 0 t ht hrep0
  rw [Finset.filter_True] at hall
  refine ⟨ht, ?_, hall, classes_of_rep _ _ _ _ _ _ _ t ht hrepP,
    classes_of_rep _ _ _ _ _ _ _ t ht hrepM, ?_, ?_, ?_⟩
  · intro i
    have h := mixed_rel (gateSys net.W₂ net.w₃ 0 0 0 0) t ht i
    rw [gs_mx₁ _ _ _ _ _ _ t ht, gs_mx₂ _ _ _ _ _ _ t ht, gs_mx₃ _ _ _ _ _ _ t ht,
      gs_mx₆ _ _ _ _ _ _ t ht] at h
    exact h
  · apply physical_residual_card_ge_three net t ht _
      (fun j => if 0 < net.W₂ j 4 then net.w₃ j else 0)
    intro x
    rw [(hrem x).1]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · apply physical_residual_card_ge_three net t ht _
      (fun j => if 0 < net.W₂ j 5 then net.w₃ j else 0)
    intro x
    rw [(hrem x).2]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  · -- a positive head on the positive tail and a negative head on the negative tail
    have ha : ∃ a, 0 < net.W₂ a 4 ∧ 0 < net.w₃ a := by
      by_contra hne
      push_neg at hne
      have : (∑ j in Finset.univ.filter (fun j => 0 < net.W₂ j 4), net.w₃ j * net.W₂ j 4) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        have h4 := (Finset.mem_filter.mp hj).2
        exact mul_nonpos_of_nonpos_of_nonneg (hne j h4) h4.le
      linarith
    have hb : ∃ b, 0 < net.W₂ b 5 ∧ net.w₃ b < 0 := by
      by_contra hne
      push_neg at hne
      have : 0 ≤ (∑ j in Finset.univ.filter (fun j => 0 < net.W₂ j 5), net.w₃ j * net.W₂ j 5) := by
        apply Finset.sum_nonneg
        intro j hj
        have h5 := (Finset.mem_filter.mp hj).2
        exact mul_nonneg (hne j h5) h5.le
      linarith
    obtain ⟨a, ha4, haw⟩ := ha
    obtain ⟨b, hb5, hbw⟩ := hb
    refine ⟨a, ?_, b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_of_gt ha4
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_of_gt hb5
    · intro e
      subst e
      linarith

/-- **Chart dichotomy at second width six.** -/
theorem net_dichotomy (net : Network 4 6 6) (t : ℝ) (ht : 0 < t) (hW : net.W₁ = firstRows t)
    (hmax : ∀ y, net.eval y = Maximum 4 y) :
    (PAg t 1 net.W₂ net.w₃ ∨ PBg t 1 net.W₂ net.w₃) ∧
      ¬ (PAg t 1 net.W₂ net.w₃ ∧ PBg t 1 net.W₂ net.w₃) := by
  have h := wide6_dichotomy (net_wide6 net t ht hW hmax)
  rw [typeAn_iff ht, typeBn_iff ht] at h
  exact h

end MaxCaterpillar.Fiber.WipBranch66
