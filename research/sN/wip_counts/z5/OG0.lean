import MaxCaterpillar.Frontier.Constructions

/-! # z5 / OG0: one-gate identities for `max₄`, first facts

A one-gate identity is `max₄ x = c₀·x + Σⱼ Vⱼ σ(Aⱼ·x) + σ(H x)` with the hinge sum
`H x = Σⱼ Wⱼ σ(Aⱼ·x)`.

* `hs_neg` : `H (-x) = H x - L·x` with the odd-part vector `L = Σⱼ Wⱼ Aⱼ` (`ov`).
* `odd_identity` : the odd part of a one-gate identity.
* `hs_vertex` : the gate vanishes at every three-way top tie `-eᵢ` (local odd linearity).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier

variable {h : ℕ}

/-- The hinge sum `x ↦ Σⱼ Wⱼ σ(Aⱼ·x)`. -/
noncomputable def hs (A : Fin h → Point 4) (W : Fin h → ℝ) (x : Point 4) : ℝ :=
  ∑ j, W j * relu (lin (A j) x)

/-- The odd-part vector `Σⱼ Wⱼ Aⱼ` of a hinge sum. -/
noncomputable def ov (A : Fin h → Point 4) (W : Fin h → ℝ) : Point 4 :=
  fun i => ∑ j, W j * A j i

lemma continuous_lin4 (c : Point 4) : Continuous (lin c) := by
  unfold lin
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma lin_ov (A : Fin h → Point 4) (W : Fin h → ℝ) (x : Point 4) :
    lin (ov A W) x = ∑ j, W j * lin (A j) x := by
  unfold lin ov
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma hs_neg (A : Fin h → Point 4) (W : Fin h → ℝ) (x : Point 4) :
    hs A W (-x) = hs A W x - lin (ov A W) x := by
  unfold hs
  rw [lin_ov, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_neg_right]
  have := relu_sub_relu_neg (lin (A j) x)
  linear_combination (-(W j)) * this

lemma continuous_hs (A : Fin h → Point 4) (W : Fin h → ℝ) : Continuous (hs A W) := by
  unfold hs
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul (continuous_relu.comp (continuous_lin4 _))

lemma hs_locOddLin (A : Fin h → Point 4) (W : Fin h → ℝ) (q : Point 4) :
    LocOddLin (hs A W) q :=
  (LocOddLin.sum (Finset.univ) (f := fun j x => W j * relu (lin (A j) x)) (q := q)
    (fun j _ => ((locAff_lin (A j) q).relu_locOddLin).const_mul (W j))).congr fun _ => rfl

lemma tendsto_line (f : Point 4 → ℝ) (hc : Continuous f) (q v : Point 4) (s : ℝ) :
    Tendsto (fun ε : ℝ => f (q + (s * ε) • v)) (𝓝[>] 0) (𝓝 (f q)) := by
  have h1 : Continuous (fun ε : ℝ => f (q + (s * ε) • v)) :=
    hc.comp (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))
  have h2 := h1.tendsto 0
  simp only [mul_zero, zero_smul, add_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma relu_locOddLin_of_ne {f : Point 4 → ℝ} {q : Point 4} (hf : LocOddLin f q)
    (hc : Continuous f) (h0 : f q ≠ 0) : LocOddLin (fun x => relu (f x)) q := by
  obtain ⟨c, hcv⟩ := hf
  have e1 : ∀ v : Point 4, ∀ ε : ℝ, q + (1 * ε) • v = q + ε • v := fun v ε => by rw [one_mul]
  have e2 : ∀ v : Point 4, ∀ ε : ℝ, q + (-1 * ε) • v = q - ε • v := fun v ε => by
    rw [neg_one_mul, neg_smul, sub_eq_add_neg]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨0, fun v => ?_⟩
    have t1 := (tendsto_line f hc q v 1).eventually (gt_mem_nhds hneg)
    have t2 := (tendsto_line f hc q v (-1)).eventually (gt_mem_nhds hneg)
    filter_upwards [t1, t2] with ε h1 h2
    rw [e1] at h1
    rw [e2] at h2
    show relu (f (q + ε • v)) - relu (f (q - ε • v)) = ε * lin 0 v
    rw [relu_of_nonpos h1.le, relu_of_nonpos h2.le, lin_zero_left]
    ring
  · refine ⟨c, fun v => ?_⟩
    have t1 := (tendsto_line f hc q v 1).eventually (lt_mem_nhds hpos)
    have t2 := (tendsto_line f hc q v (-1)).eventually (lt_mem_nhds hpos)
    filter_upwards [hcv v, t1, t2] with ε e h1 h2
    rw [e1] at h1
    rw [e2] at h2
    show relu (f (q + ε • v)) - relu (f (q - ε • v)) = ε * lin c v
    rw [relu_of_nonneg h1.le, relu_of_nonneg h2.le]
    exact e

/-- The predicate of a one-gate identity. -/
def OneGate (A : Fin h → Point 4) (W V : Fin h → ℝ) (c0 : Point 4) : Prop :=
  ∀ x, Maximum 4 x = lin c0 x + hs A V x + relu (hs A W x)

/-- **The gate vanishes at the three-way top ties.** -/
theorem hs_vertex {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (i : Fin 4) : hs A W (-unitVec i) = 0 := by
  by_contra hne
  have hS : LocOddLin (fun x => lin c0 x + hs A V x + relu (hs A W x)) (-unitVec i) :=
    (((locAff_lin c0 _).locOddLin).add (hs_locOddLin A V _)).add
      (relu_locOddLin_of_ne (hs_locOddLin A W _) (continuous_hs A W) hne)
  have hM : LocOddLin (Maximum 4) (-unitVec i) := hS.congr fun x => (hid x).symm
  refine not_locOddLin_max (-unitVec i) (Finset.univ.erase i) ?_ ?_ ?_ hM
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · intro k hk
    simp [unitVec, Finset.ne_of_mem_erase hk]
  · intro k hk
    have : k = i := by simpa using hk
    subst this
    simp [unitVec]

/-- The odd-part vector of the shallow part. -/
noncomputable def mv (A : Fin h → Point 4) (V : Fin h → ℝ) (c0 : Point 4) : Point 4 :=
  (2 : ℝ) • c0 + ov A V

/-- **The odd part of a one-gate identity.** -/
theorem odd_identity {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (x : Point 4) :
    Maximum 4 x - Maximum 4 (-x) = lin (mv A V c0) x + relu (hs A W x) -
      relu (hs A W x - lin (ov A W) x) := by
  rw [hid x, hid (-x), hs_neg, hs_neg, lin_neg_right, mv, lin_add_left, lin_smul_left]
  ring

/-- On the kernel of the odd-part vector, `max x - max (-x)` is linear. -/
theorem kernel_identity {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (x : Point 4) (hx : lin (ov A W) x = 0) :
    Maximum 4 x - Maximum 4 (-x) = lin (mv A V c0) x := by
  rw [odd_identity hid x, hx, sub_zero]
  ring

/-- The gate at `eᵢ` equals the `i`-th entry of the odd-part vector. -/
theorem hs_unit {A : Fin h → Point 4} {W V : Fin h → ℝ} {c0 : Point 4}
    (hid : OneGate A W V c0) (i : Fin 4) : hs A W (unitVec i) = ov A W i := by
  have e := hs_neg A W (unitVec i)
  rw [hs_vertex hid i, lin_unitVec] at e
  linarith

end MaxCaterpillar.Fiber.WipZ5
