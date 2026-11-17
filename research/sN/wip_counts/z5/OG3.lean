import research.sN.wip_counts.z5.OG1

/-! # z5 / OG3: unique continuation for hinge sums of zero-sum rows

A function `x ↦ μ·x + Σ_{j∈S} cⱼ σ(nⱼ·x)` with zero-sum rows `nⱼ` that vanishes on the chambers
with top in `{p,q}` and bottom in `{r,s}` and on the chambers with top in `{r,s}` and bottom in
`{p,q}` vanishes identically (`shal_zero`).

Proof: a row direction `m` that is not a multiple of `ν = e_p + e_q - e_r - e_s` meets the first
set at a point where no other row direction vanishes (one of five explicit two-parameter
families, `fam_exists`); the second difference there shows that the rows parallel to `m` add up
to a linear function. Induction removes all such directions; the rows parallel to `ν` are
handled directly.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier

/-- Top coordinate in `{p,q}`, bottom coordinate in `{r,s}`. -/
def Uplus (p q r s : Fin 4) (x : Point 4) : Prop :=
  max (x r) (x s) < max (x p) (x q) ∧ min (x r) (x s) < min (x p) (x q)

/-- Top coordinate in `{r,s}`, bottom coordinate in `{p,q}`. -/
def Uminus (p q r s : Fin 4) (x : Point 4) : Prop :=
  max (x p) (x q) < max (x r) (x s) ∧ min (x p) (x q) < min (x r) (x s)

/-- A shallow function over the rows `n j`, `j ∈ S`. -/
noncomputable def shal {ι : Type*} (n : ι → Point 4) (c : ι → ℝ) (S : Finset ι)
    (μ x : Point 4) : ℝ :=
  lin μ x + ∑ j in S, c j * relu (lin (n j) x)

/-- A two-parameter family inside `Uplus` through which `m` is detected. -/
structure Fam (p q r s : Fin 4) (m : Point 4) where
  X0 : Point 4
  E1 : Point 4
  E2 : Point 4
  R : ℝ
  hR : 0 < R
  hU : ∀ α β : ℝ, |α| < R → |β| < R → Uplus p q r s (X0 + α • E1 + β • E2)
  hbasis : ∀ z : Point 4, lin z X0 = 0 → lin z E1 = 0 → lin z E2 = 0 → ∑ i, z i = 0 → z = 0
  hcond : |lin m X0| < R * (|lin m E1| + |lin m E2|)

lemma relu_eq_half (t : ℝ) : relu t = (t + |t|) / 2 := by
  rcases le_total 0 t with ht | ht
  · rw [relu_of_nonneg ht, abs_of_nonneg ht]; ring
  · rw [relu_of_nonpos ht, abs_of_nonpos ht]; ring

lemma relu_sd_zero {α β : ℝ} (h : |β| < |α|) : relu (α + β) + relu (α - β) = 2 * relu α := by
  rcases lt_or_ge α 0 with ha | ha
  · rw [abs_of_neg ha] at h
    have hb := abs_lt.1 h
    rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith), relu_of_nonpos ha.le]
    ring
  · rw [abs_of_nonneg ha] at h
    have hb := abs_lt.1 h
    rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith), relu_of_nonneg ha]
    ring

section Generic

variable {p q r s : Fin 4} {m : Point 4}

/-- The spanning property of a family point. -/
lemma fam_span (F : Fam p q r s m) (κ0 κ1 κ2 α0 β0 : ℝ) (h0 : lin m F.X0 = κ0)
    (h1 : lin m F.E1 = κ1) (h2 : lin m F.E2 = κ2) (hD : κ1 ≠ 0 ∨ κ2 ≠ 0)
    (hm : ∑ i, m i = 0) (hu : κ0 + α0 * κ1 + β0 * κ2 = 0)
    (v : Point 4) (hv : ∑ i, v i = 0)
    (hvu : lin v F.X0 + α0 * lin v F.E1 + β0 * lin v F.E2 = 0)
    (hvw : -κ2 * lin v F.E1 + κ1 * lin v F.E2 = 0) : ∃ κ : ℝ, v = κ • m := by
  have key : ∀ κ : ℝ, κ * κ1 = lin v F.E1 → κ * κ2 = lin v F.E2 → v = κ • m := by
    intro κ e1 e2
    have hz := F.hbasis (v - κ • m) ?_ ?_ ?_ ?_
    · exact sub_eq_zero.1 hz
    · rw [show v - κ • m = v + (-κ) • m by rw [neg_smul, sub_eq_add_neg], lin_add_left,
        lin_smul_left, h0]
      have hk : κ0 = -(α0 * κ1 + β0 * κ2) := by linarith
      have : lin v F.X0 = κ * κ0 := by
        rw [hk]
        linear_combination hvu - α0 * e1.symm - β0 * e2.symm
      linarith
    · rw [show v - κ • m = v + (-κ) • m by rw [neg_smul, sub_eq_add_neg], lin_add_left,
        lin_smul_left, h1]
      linarith
    · rw [show v - κ • m = v + (-κ) • m by rw [neg_smul, sub_eq_add_neg], lin_add_left,
        lin_smul_left, h2]
      linarith
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hv, hm, mul_zero, sub_zero]
  rcases hD with h1' | h2'
  · refine ⟨lin v F.E1 / κ1, key _ (by field_simp) ?_⟩
    field_simp
    linarith
  · refine ⟨lin v F.E2 / κ2, key _ ?_ (by field_simp)⟩
    field_simp
    linarith

/-- **A generic detection point of a family.** -/
theorem fam_generic (F : Fam p q r s m) (hm : ∑ i, m i = 0) {ι : Type*} (n : ι → Point 4)
    (hn : ∀ j, ∑ i, n j i = 0) (S : Finset ι) :
    ∃ u w : Point 4, ∃ ε0 : ℝ, 0 < ε0 ∧ lin m u = 0 ∧ lin m w ≠ 0 ∧
      (∀ ε : ℝ, |ε| < ε0 → Uplus p q r s (u + ε • w)) ∧
      ∀ j ∈ S, lin (n j) u = 0 → ∃ κ : ℝ, n j = κ • m := by
  classical
  obtain ⟨κ0, hk0⟩ : ∃ κ0, lin m F.X0 = κ0 := ⟨_, rfl⟩
  obtain ⟨κ1, hk1⟩ : ∃ κ1, lin m F.E1 = κ1 := ⟨_, rfl⟩
  obtain ⟨κ2, hk2⟩ : ∃ κ2, lin m F.E2 = κ2 := ⟨_, rfl⟩
  have hcond := F.hcond
  rw [hk0, hk1, hk2] at hcond
  have hR := F.hR
  obtain ⟨D, hDdef⟩ : ∃ D, |κ1| + |κ2| = D := ⟨_, rfl⟩
  rw [hDdef] at hcond
  have hD : 0 < D := by
    by_contra hD0
    push_neg at hD0
    have : F.R * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR.le hD0
    linarith [abs_nonneg κ0]
  have hD' : κ1 ≠ 0 ∨ κ2 ≠ 0 := by
    by_contra hno
    push_neg at hno
    rw [hno.1, hno.2, abs_zero, add_zero] at hDdef
    rw [← hDdef] at hD
    exact lt_irrefl 0 hD
  obtain ⟨s1, es1, as1⟩ : ∃ s1 : ℝ, s1 * κ1 = |κ1| ∧ |s1| = 1 := by
    rcases le_or_lt 0 κ1 with hh | hh
    · exact ⟨1, by rw [abs_of_nonneg hh]; ring, by norm_num⟩
    · exact ⟨-1, by rw [abs_of_neg hh]; ring, by norm_num⟩
  obtain ⟨s2, es2, as2⟩ : ∃ s2 : ℝ, s2 * κ2 = |κ2| ∧ |s2| = 1 := by
    rcases le_or_lt 0 κ2 with hh | hh
    · exact ⟨1, by rw [abs_of_nonneg hh]; ring, by norm_num⟩
    · exact ⟨-1, by rw [abs_of_neg hh]; ring, by norm_num⟩
  obtain ⟨α0, hα0⟩ : ∃ α0 : ℝ, α0 = -κ0 * s1 / D := ⟨_, rfl⟩
  obtain ⟨β0, hβ0⟩ : ∃ β0 : ℝ, β0 = -κ0 * s2 / D := ⟨_, rfl⟩
  have hu0 : κ0 + α0 * κ1 + β0 * κ2 = 0 := by
    have e : α0 * κ1 + β0 * κ2 = -κ0 * (s1 * κ1 + s2 * κ2) / D := by rw [hα0, hβ0]; ring
    rw [es1, es2, hDdef, mul_div_assoc, div_self hD.ne', mul_one] at e
    linarith
  have habs1 : |α0| = |κ0| / D := by
    rw [hα0, abs_div, abs_mul, abs_neg, as1, mul_one, abs_of_pos hD]
  have habs2 : |β0| = |κ0| / D := by
    rw [hβ0, abs_div, abs_mul, abs_neg, as2, mul_one, abs_of_pos hD]
  have hlt : |κ0| / D < F.R := by rw [div_lt_iff hD]; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = F.R - |κ0| / D := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ρ / (2 * (D + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos hρ0 (by linarith)
  have hδD : δ * D < ρ / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff (by linarith) (by norm_num)]
    nlinarith
  have lu0 : ∀ v : Point 4, lin v (F.X0 + α0 • F.E1 + β0 • F.E2) =
      lin v F.X0 + α0 * lin v F.E1 + β0 * lin v F.E2 := by
    intro v; rw [lin_add_right, lin_add_right, lin_smul_right, lin_smul_right]
  have lw0 : ∀ v : Point 4, lin v ((-κ2) • F.E1 + κ1 • F.E2) =
      -κ2 * lin v F.E1 + κ1 * lin v F.E2 := by
    intro v; rw [lin_add_right, lin_smul_right, lin_smul_right]
  have lw : ∀ v : Point 4, lin v (κ1 • F.E1 + κ2 • F.E2) =
      κ1 * lin v F.E1 + κ2 * lin v F.E2 := by
    intro v; rw [lin_add_right, lin_smul_right, lin_smul_right]
  -- the bad parameters
  let E : Finset ℝ := S.image (fun j => -lin (n j) (F.X0 + α0 • F.E1 + β0 • F.E2) /
    lin (n j) ((-κ2) • F.E1 + κ1 • F.E2))
  obtain ⟨t, ht, htE⟩ := (Set.Ioo_infinite hδ0).exists_not_mem_finset E
  obtain ⟨ht0, htδ⟩ := ht
  refine ⟨F.X0 + α0 • F.E1 + β0 • F.E2 + t • ((-κ2) • F.E1 + κ1 • F.E2),
    κ1 • F.E1 + κ2 • F.E2, δ, hδ0, ?_, ?_, ?_, ?_⟩
  · rw [lin_add_right, lin_smul_right, lu0, lw0, hk0, hk1, hk2]
    linear_combination hu0
  · rw [lw, hk1, hk2]
    intro h0
    rcases hD' with h' | h'
    · have : 0 < κ1 * κ1 := mul_self_pos.2 h'
      nlinarith [mul_self_nonneg κ2]
    · have : 0 < κ2 * κ2 := mul_self_pos.2 h'
      nlinarith [mul_self_nonneg κ1]
  · intro ε hε
    have e : F.X0 + α0 • F.E1 + β0 • F.E2 + t • ((-κ2) • F.E1 + κ1 • F.E2) +
        ε • (κ1 • F.E1 + κ2 • F.E2) =
        F.X0 + (α0 + (t * (-κ2) + ε * κ1)) • F.E1 + (β0 + (t * κ1 + ε * κ2)) • F.E2 := by
      simp only [add_smul, smul_add, mul_smul]
      abel
    rw [e]
    have ht' : |t| < δ := by rw [abs_of_pos ht0]; exact htδ
    have b1 : |t * (-κ2) + ε * κ1| ≤ δ * D := by
      have := abs_add (t * (-κ2)) (ε * κ1)
      rw [abs_mul, abs_mul, abs_neg] at this
      have i1 : |t| * |κ2| ≤ δ * |κ2| := mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _)
      have i2 : |ε| * |κ1| ≤ δ * |κ1| := mul_le_mul_of_nonneg_right hε.le (abs_nonneg _)
      rw [← hDdef]; linarith
    have b2 : |t * κ1 + ε * κ2| ≤ δ * D := by
      have := abs_add (t * κ1) (ε * κ2)
      rw [abs_mul, abs_mul] at this
      have i1 : |t| * |κ1| ≤ δ * |κ1| := mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _)
      have i2 : |ε| * |κ2| ≤ δ * |κ2| := mul_le_mul_of_nonneg_right hε.le (abs_nonneg _)
      rw [← hDdef]; linarith
    refine F.hU _ _ ?_ ?_
    · have := abs_add α0 (t * (-κ2) + ε * κ1)
      rw [habs1] at this
      linarith
    · have := abs_add β0 (t * κ1 + ε * κ2)
      rw [habs2] at this
      linarith
  · intro j hj h0
    rw [lin_add_right, lin_smul_right] at h0
    by_cases hw : lin (n j) ((-κ2) • F.E1 + κ1 • F.E2) = 0
    · rw [hw, mul_zero, add_zero] at h0
      refine fam_span F κ0 κ1 κ2 α0 β0 hk0 hk1 hk2 hD' hm hu0 (n j) (hn j) ?_ ?_
      · rw [← lu0]; exact h0
      · rw [← lw0]; exact hw
    · exfalso
      apply htE
      rw [Finset.mem_image]
      refine ⟨j, hj, ?_⟩
      rw [div_eq_iff hw]
      linarith

end Generic

/-! ## The five families -/

section Families

variable (p q r s : Fin 4)

/-- The family `e_t - e_b + α e_o + β e_o'` (top `t`, bottom `b`, middle `o, o'`). -/
noncomputable def famQ (t o b o' : Fin 4) (m : Point 4)
    (hto : t ≠ o) (htb : t ≠ b) (hto' : t ≠ o') (hob : o ≠ b) (hoo : o ≠ o') (hbo : b ≠ o')
    (hU : ∀ α β : ℝ, -1 < α → α < 1 → -1 < β → β < 1 →
      Uplus p q r s (unitVec t - unitVec b + α • unitVec o + β • unitVec o'))
    (hc : |m t - m b| < |m o| + |m o'|) : Fam p q r s m where
  X0 := unitVec t - unitVec b
  E1 := unitVec o
  E2 := unitVec o'
  R := 1
  hR := one_pos
  hU := by
    intro α β ha hb
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    exact hU α β ha1 ha2 hb1 hb2
  hbasis := by
    intro z h0 h1 h2 hz
    rw [lin_sub_right, lin_unitVec, lin_unitVec] at h0
    rw [lin_unitVec] at h1 h2
    rw [sum4' t o b o' hto htb hto' hob hoo hbo] at hz
    have zt : z t = 0 := by linarith
    have zb : z b = 0 := by linarith
    funext k
    rcases cover4 t o b o' hto htb hto' hob hoo hbo k with rfl | rfl | rfl | rfl
    · exact zt
    · exact h1
    · exact zb
    · exact h2
  hcond := by
    rw [lin_sub_right, lin_unitVec, lin_unitVec, lin_unitVec, lin_unitVec, one_mul]
    exact hc

/-- The family `(1+α) e_p + (1-α) e_q + β e_r - β e_s`. -/
noncomputable def famV (m : Point 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s)
    (hc : |m p + m q| < (1 / 2) * (|m p - m q| + |m r - m s|)) : Fam p q r s m where
  X0 := unitVec p + unitVec q
  E1 := unitVec p - unitVec q
  E2 := unitVec r - unitVec s
  R := 1 / 2
  hR := by norm_num
  hU := by
    intro α β ha hb
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    have cp : (unitVec p + unitVec q + α • (unitVec p - unitVec q) +
        β • (unitVec r - unitVec s) : Point 4) p = 1 + α := by
      simp [unitVec, hpq, hpr, hps]
    have cq : (unitVec p + unitVec q + α • (unitVec p - unitVec q) +
        β • (unitVec r - unitVec s) : Point 4) q = 1 - α := by
      simp [unitVec, hpq.symm, hqr, hqs]; ring
    have cr : (unitVec p + unitVec q + α • (unitVec p - unitVec q) +
        β • (unitVec r - unitVec s) : Point 4) r = β := by
      simp [unitVec, hpr.symm, hqr.symm, hrs]
    have cs : (unitVec p + unitVec q + α • (unitVec p - unitVec q) +
        β • (unitVec r - unitVec s) : Point 4) s = -β := by
      simp [unitVec, hps.symm, hqs.symm, hrs.symm]
    unfold Uplus
    rw [cp, cq, cr, cs]
    constructor
    · rw [max_def, max_def]
      split_ifs <;> linarith
    · rw [min_def, min_def]
      split_ifs <;> linarith
  hbasis := by
    intro z h0 h1 h2 hz
    rw [lin_add_right, lin_unitVec, lin_unitVec] at h0
    rw [lin_sub_right, lin_unitVec, lin_unitVec] at h1 h2
    rw [sum4' p q r s hpq hpr hps hqr hqs hrs] at hz
    have zp : z p = 0 := by linarith
    have zq : z q = 0 := by linarith
    have zr : z r = 0 := by linarith
    have zs : z s = 0 := by linarith
    funext k
    rcases cover4 p q r s hpq hpr hps hqr hqs hrs k with rfl | rfl | rfl | rfl
    · exact zp
    · exact zq
    · exact zr
    · exact zs
  hcond := by
    simp only [lin_add_right, lin_sub_right, lin_unitVec]
    exact hc

end Families

lemma abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at this

lemma mul_nonpos_of_abs_eq {a b : ℝ} (h : |a - b| = |a| + |b|) : a * b ≤ 0 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h
    rcases le_total 0 (a - b) with hd | hd
    · rw [abs_of_nonneg hd] at h
      have : b = 0 := by linarith
      rw [this, mul_zero]
    · rw [abs_of_nonpos hd] at h
      have : a = 0 := by linarith
      rw [this, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos ha hb
  · exact mul_nonpos_of_nonpos_of_nonneg ha hb
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h
    rcases le_total 0 (a - b) with hd | hd
    · rw [abs_of_nonneg hd] at h
      have : a = 0 := by linarith
      rw [this, zero_mul]
    · rw [abs_of_nonpos hd] at h
      have : b = 0 := by linarith
      rw [this, mul_zero]

/-- If no family detects `m`, then `m` is a multiple of `e_p + e_q - e_r - e_s`. -/
theorem nu_of_no_family (P Q R S : ℝ) (hsum : P + Q + R + S = 0)
    (h1 : |Q| + |S| ≤ |P - R|) (h2 : |Q| + |R| ≤ |P - S|) (h3 : |P| + |S| ≤ |Q - R|)
    (h4 : |P| + |R| ≤ |Q - S|) (h5 : (1 / 2) * (|P - Q| + |R - S|) ≤ |P + Q|) :
    Q = P ∧ R = -P ∧ S = -P := by
  have t1 := abs_sub_le' P R
  have t2 := abs_sub_le' P S
  have t3 := abs_sub_le' Q R
  have t4 := abs_sub_le' Q S
  have e1 : |P - R| = |P| + |R| := by linarith
  have e2 : |P - S| = |P| + |S| := by linarith
  have e3 : |Q - R| = |Q| + |R| := by linarith
  have e4 : |Q - S| = |Q| + |S| := by linarith
  have aRS : |R| = |S| := by linarith
  have aPQ : |P| = |Q| := by linarith
  have sPR := mul_nonpos_of_abs_eq e1
  have sPS := mul_nonpos_of_abs_eq e2
  have sQR := mul_nonpos_of_abs_eq e3
  have sQS := mul_nonpos_of_abs_eq e4
  rcases lt_trichotomy P 0 with hP | hP | hP
  · have hR : 0 ≤ R := by
      by_contra hR; push_neg at hR; have := mul_pos_of_neg_of_neg hP hR; linarith
    have hS : 0 ≤ S := by
      by_contra hS; push_neg at hS; have := mul_pos_of_neg_of_neg hP hS; linarith
    rw [abs_of_nonneg hR, abs_of_nonneg hS] at aRS
    rcases le_total 0 Q with hQ | hQ
    · rw [abs_of_neg hP, abs_of_nonneg hQ] at aPQ
      have hRS0 : R + S = 0 := by linarith
      have hR0 : R = 0 := by linarith
      have hS0 : S = 0 := by linarith
      rw [hR0, hS0, sub_zero, abs_zero, add_zero] at h5
      rw [show P + Q = 0 by linarith, abs_zero] at h5
      have : |P - Q| = 0 := by linarith [abs_nonneg (P - Q)]
      have : P - Q = 0 := abs_eq_zero.1 this
      exact absurd hP (by linarith)
    · rw [abs_of_neg hP, abs_of_nonpos hQ] at aPQ
      exact ⟨by linarith, by linarith, by linarith⟩
  · subst hP
    rw [abs_zero] at aPQ
    have hQ : Q = 0 := abs_eq_zero.1 aPQ.symm
    subst hQ
    simp only [sub_self, abs_zero, zero_add, add_zero] at h5
    have hRS0 : |R - S| ≤ 0 := by linarith
    have hRS1 : R - S = 0 := abs_nonpos_iff.1 hRS0
    have hR : R = 0 := by linarith
    have hS : S = 0 := by linarith
    exact ⟨rfl, by rw [hR]; ring, by rw [hS]; ring⟩
  · have hR : R ≤ 0 := by
      by_contra hR; push_neg at hR; have := mul_pos hP hR; linarith
    have hS : S ≤ 0 := by
      by_contra hS; push_neg at hS; have := mul_pos hP hS; linarith
    rw [abs_of_nonpos hR, abs_of_nonpos hS] at aRS
    rcases le_total 0 Q with hQ | hQ
    · rw [abs_of_pos hP, abs_of_nonneg hQ] at aPQ
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [abs_of_pos hP, abs_of_nonpos hQ] at aPQ
      have hR0 : R = 0 := by linarith
      have hS0 : S = 0 := by linarith
      rw [hR0, hS0, sub_zero, abs_zero, add_zero] at h5
      rw [show P + Q = 0 by linarith, abs_zero] at h5
      have : |P - Q| = 0 := by linarith [abs_nonneg (P - Q)]
      have : P - Q = 0 := abs_eq_zero.1 this
      exact absurd hP (by linarith)

end MaxCaterpillar.Fiber.WipZ5
