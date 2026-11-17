import research.sN.wip_counts.z5.OG2
import research.sN.wip_counts.z5.OG3

/-! # z5 / OG4: unique continuation and the classification of one-gate identities

* `fam_exists` : every zero-sum direction that is not a multiple of `e_p + e_q - e_r - e_s`
  has a detecting family.
* `shal_zero` : a hinge sum of zero-sum rows vanishing on `Uplus ∪ Uminus` vanishes.
* `one_gate_comparator` : **the gate of a one-gate identity for `max₄` whose gate rows have
  zero sum is `max(x_p,x_q) - max(x_r,x_s)` for a perfect matching `{p,q},{r,s}`.**
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open BigOperators Filter Topology MaxCaterpillar MaxCaterpillar.Frontier

lemma lin_sub_left' (c c' x : Point 4) : lin (c - c') x = lin c x - lin c' x := by
  rw [sub_eq_add_neg, lin_add_left, lin_neg_left]; ring

lemma lin_unitVec_left (i : Fin 4) (x : Point 4) : lin (unitVec i) x = x i := by
  unfold lin unitVec
  simp

lemma uplus_of (x : Point 4) (p q r s : Fin 4) (a1 a2 b1 b2 : ℝ) (hp : x p = a1) (hq : x q = a2)
    (hr : x r = b1) (hs : x s = b2) (h1 : max b1 b2 < max a1 a2) (h2 : min b1 b2 < min a1 a2) :
    Uplus p q r s x := by
  unfold Uplus
  rw [hp, hq, hr, hs]
  exact ⟨h1, h2⟩

lemma coordQ (t o b o' : Fin 4) (hto : t ≠ o) (htb : t ≠ b) (hto' : t ≠ o') (hob : o ≠ b)
    (hoo : o ≠ o') (hbo : b ≠ o') (α β : ℝ) :
    (unitVec t - unitVec b + α • unitVec o + β • unitVec o' : Point 4) t = 1 ∧
    (unitVec t - unitVec b + α • unitVec o + β • unitVec o' : Point 4) o = α ∧
    (unitVec t - unitVec b + α • unitVec o + β • unitVec o' : Point 4) b = -1 ∧
    (unitVec t - unitVec b + α • unitVec o + β • unitVec o' : Point 4) o' = β := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [unitVec, htb, hto, hto']
  · simp [unitVec, hto.symm, hob, hoo]
  · simp [unitVec, htb.symm, hob.symm, hbo]
  · simp [unitVec, hto'.symm, hbo.symm, hoo.symm]

lemma mm_aux1 (α β : ℝ) (ha1 : -1 < α) (ha2 : α < 1) (hb1 : -1 < β) (hb2 : β < 1) :
    max (-1) β < max 1 α ∧ min (-1) β < min 1 α := by
  constructor
  · rw [max_def, max_def]; split_ifs <;> linarith
  · rw [min_def, min_def]; split_ifs <;> linarith

lemma mm_aux2 (α β : ℝ) (ha1 : -1 < α) (ha2 : α < 1) (hb1 : -1 < β) (hb2 : β < 1) :
    max β (-1) < max 1 α ∧ min β (-1) < min 1 α := by
  constructor
  · rw [max_def, max_def]; split_ifs <;> linarith
  · rw [min_def, min_def]; split_ifs <;> linarith

lemma mm_aux3 (α β : ℝ) (ha1 : -1 < α) (ha2 : α < 1) (hb1 : -1 < β) (hb2 : β < 1) :
    max (-1) β < max α 1 ∧ min (-1) β < min α 1 := by
  constructor
  · rw [max_def, max_def]; split_ifs <;> linarith
  · rw [min_def, min_def]; split_ifs <;> linarith

lemma mm_aux4 (α β : ℝ) (ha1 : -1 < α) (ha2 : α < 1) (hb1 : -1 < β) (hb2 : β < 1) :
    max β (-1) < max α 1 ∧ min β (-1) < min α 1 := by
  constructor
  · rw [max_def, max_def]; split_ifs <;> linarith
  · rw [min_def, min_def]; split_ifs <;> linarith

/-- **Every direction off `ν` has a detecting family.** -/
theorem fam_exists (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) (m : Point 4) (hm : ∑ i, m i = 0)
    (hnot : ¬ (m q = m p ∧ m r = -m p ∧ m s = -m p)) : Nonempty (Fam p q r s m) := by
  by_cases c1 : |m p - m r| < |m q| + |m s|
  · refine ⟨famQ p q r s p q r s m hpq hpr hps hqr hqs hrs (fun α β ha1 ha2 hb1 hb2 => ?_) c1⟩
    obtain ⟨e1, e2, e3, e4⟩ := coordQ p q r s hpq hpr hps hqr hqs hrs α β
    obtain ⟨g1, g2⟩ := mm_aux1 α β ha1 ha2 hb1 hb2
    exact uplus_of _ p q r s _ _ _ _ e1 e2 e3 e4 g1 g2
  by_cases c2 : |m p - m s| < |m q| + |m r|
  · refine ⟨famQ p q r s p q s r m hpq hps hpr hqs hqr hrs.symm
      (fun α β ha1 ha2 hb1 hb2 => ?_) c2⟩
    obtain ⟨e1, e2, e3, e4⟩ := coordQ p q s r hpq hps hpr hqs hqr hrs.symm α β
    obtain ⟨g1, g2⟩ := mm_aux2 α β ha1 ha2 hb1 hb2
    exact uplus_of _ p q r s _ _ _ _ e1 e2 e4 e3 g1 g2
  by_cases c3 : |m q - m r| < |m p| + |m s|
  · refine ⟨famQ p q r s q p r s m hpq.symm hqr hqs hpr hps hrs
      (fun α β ha1 ha2 hb1 hb2 => ?_) c3⟩
    obtain ⟨e1, e2, e3, e4⟩ := coordQ q p r s hpq.symm hqr hqs hpr hps hrs α β
    obtain ⟨g1, g2⟩ := mm_aux3 α β ha1 ha2 hb1 hb2
    exact uplus_of _ p q r s _ _ _ _ e2 e1 e3 e4 g1 g2
  by_cases c4 : |m q - m s| < |m p| + |m r|
  · refine ⟨famQ p q r s q p s r m hpq.symm hqs hqr hps hpr hrs.symm
      (fun α β ha1 ha2 hb1 hb2 => ?_) c4⟩
    obtain ⟨e1, e2, e3, e4⟩ := coordQ q p s r hpq.symm hqs hqr hps hpr hrs.symm α β
    obtain ⟨g1, g2⟩ := mm_aux4 α β ha1 ha2 hb1 hb2
    exact uplus_of _ p q r s _ _ _ _ e2 e1 e4 e3 g1 g2
  by_cases c5 : |m p + m q| < (1 / 2) * (|m p - m q| + |m r - m s|)
  · exact ⟨famV p q r s m hpq hpr hps hqr hqs hrs c5⟩
  exfalso
  push_neg at c1 c2 c3 c4 c5
  have hsum := sum4' p q r s hpq hpr hps hqr hqs hrs m
  rw [hm] at hsum
  exact hnot (nu_of_no_family (m p) (m q) (m r) (m s) (by linarith) c1 c2 c3 c4 c5)

lemma lin_fsum {ι : Type*} (T : Finset ι) (v : ι → Point 4) (x : Point 4) :
    lin (∑ j in T, v j) x = ∑ j in T, lin (v j) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [lin_zero_left]
  | insert hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, lin_add_left, ih]

lemma relu_add_relu_neg' (t : ℝ) : relu t + relu (-t) = |t| := by
  rcases le_total 0 t with ht | ht
  · rw [relu_of_nonneg ht, relu_of_nonpos (by linarith), abs_of_nonneg ht]; ring
  · rw [relu_of_nonpos ht, relu_of_nonneg (by linarith), abs_of_nonpos ht]; ring

lemma relu_mul_decomp' (κ t : ℝ) : relu (κ * t) = relu κ * relu t + relu (-κ) * relu (-t) := by
  rcases le_total 0 t with ht | ht <;> rcases le_total 0 κ with hk | hk
  · rw [relu_of_nonneg (mul_nonneg hk ht), relu_of_nonneg ht, relu_of_nonneg hk,
      relu_of_nonpos (by linarith : -t ≤ 0)]; ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hk ht), relu_of_nonneg ht,
      relu_of_nonpos hk, relu_of_nonpos (by linarith : -t ≤ 0)]; ring
  · rw [relu_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk ht), relu_of_nonpos ht,
      relu_of_nonpos (by linarith : -κ ≤ 0)]; ring
  · rw [relu_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hk ht), relu_of_nonpos ht,
      relu_of_nonpos hk, relu_of_nonneg (by linarith : 0 ≤ -κ),
      relu_of_nonneg (by linarith : 0 ≤ -t)]; ring

/-- A linear form vanishing at `X0` and at `X0 + eᵢ/2` for all `i` is zero. -/
lemma lin_eq_zero_of (lam X0 : Point 4)
    (h : ∀ i, lin lam (X0 + (1 / 2 : ℝ) • unitVec i) = 0) (h0 : lin lam X0 = 0) :
    ∀ x, lin lam x = 0 := by
  have hi : ∀ i, lam i = 0 := by
    intro i
    have := h i
    rw [lin_add_right, lin_smul_right, lin_unitVec, h0] at this
    linarith
  intro x
  unfold lin
  simp [hi]

/-- **Unique continuation for hinge sums of zero-sum rows.** -/
theorem shal_zero (p q r s : Fin 4) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hrs : r ≠ s) {ι : Type*} [DecidableEq ι] (n : ι → Point 4) (c : ι → ℝ)
    (hn : ∀ j, ∑ i, n j i = 0) (S : Finset ι) :
    ∀ μ : Point 4, (∀ x, Uplus p q r s x → shal n c S μ x = 0) →
      (∀ x, Uminus p q r s x → shal n c S μ x = 0) → ∀ x, shal n c S μ x = 0 := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro μ hplus hminus
    by_cases hex : ∃ j ∈ S, ¬ (n j q = n j p ∧ n j r = -n j p ∧ n j s = -n j p)
    · obtain ⟨j0, hj0, hnot⟩ := hex
      obtain ⟨F⟩ := fam_exists p q r s hpq hpr hps hqr hqs hrs (n j0) (hn j0) hnot
      obtain ⟨u, w, ε0, hε0, hmu, hmw, hU, hgen⟩ := fam_generic F (hn j0) n hn S
      let P : ι → Prop := fun j => ∃ κ : ℝ, n j = κ • n j0
      -- choose a small step
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ S, lin (n j) u ≠ 0 →
          |ε * lin (n j) w| < |lin (n j) u| := by
        refine (Filter.eventually_all_finset S).2 fun j _ => ?_
        by_cases hj : lin (n j) u = 0
        · exact Filter.eventually_of_forall fun ε hne => absurd hj hne
        · exact (eventually_small (lin (n j) w) (abs_pos.2 hj)).mono fun ε hε _ => hε
      obtain ⟨ε, hsm, hεpos, hεlt⟩ := (hev.and (Ioo_mem_nhdsWithin_Ioi' hε0)).exists
      have z0 : shal n c S μ u = 0 := by
        have := hplus (u + (0 : ℝ) • w) (hU 0 (by rw [abs_zero]; exact hε0))
        rwa [zero_smul, add_zero] at this
      have z1 := hplus (u + ε • w) (hU ε (by rw [abs_of_pos hεpos]; exact hεlt))
      have z2 := hplus (u + (-ε) • w) (hU (-ε) (by rw [abs_neg, abs_of_pos hεpos]; exact hεlt))
      unfold shal at z0 z1 z2
      simp only [lin_add_right, lin_smul_right, neg_mul] at z0 z1 z2
      -- the second difference
      have hsd : ∑ j in S, c j * (relu (lin (n j) u + ε * lin (n j) w) +
          relu (lin (n j) u + -(ε * lin (n j) w)) - 2 * relu (lin (n j) u)) = 0 := by
        have e : ∑ j in S, c j * (relu (lin (n j) u + ε * lin (n j) w) +
            relu (lin (n j) u + -(ε * lin (n j) w)) - 2 * relu (lin (n j) u)) =
            (∑ j in S, c j * relu (lin (n j) u + ε * lin (n j) w)) +
            (∑ j in S, c j * relu (lin (n j) u + -(ε * lin (n j) w))) -
            2 * ∑ j in S, c j * relu (lin (n j) u) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e]
        linarith
      have hsd2 : ∑ j in S, c j * (relu (lin (n j) u + ε * lin (n j) w) +
          relu (lin (n j) u + -(ε * lin (n j) w)) - 2 * relu (lin (n j) u)) =
          ε * ∑ j in S.filter P, c j * |lin (n j) w| := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        split_ifs with hP
        · obtain ⟨κ, hκ⟩ := hP
          have hu0 : lin (n j) u = 0 := by rw [hκ, lin_smul_left, hmu, mul_zero]
          rw [hu0, zero_add, zero_add, relu_of_nonpos le_rfl, mul_zero, sub_zero,
            relu_add_relu_neg', abs_mul, abs_of_pos hεpos]
          ring
        · have hu0 : lin (n j) u ≠ 0 := fun h0 => hP (hgen j hj h0)
          have hs := hsm j hj hu0
          have e1 := relu_sd_zero hs
          rw [← sub_eq_add_neg, e1, sub_self, mul_zero]
      have hcls : ∑ j in S.filter P, c j * |lin (n j) w| = 0 := by
        rw [hsd2] at hsd
        rcases mul_eq_zero.1 hsd with h0 | h0
        · exact absurd h0 hεpos.ne'
        · exact h0
      -- the class has no kink
      have habs : ∀ x, ∑ j in S.filter P, c j * |lin (n j) x| = 0 := by
        intro x
        have key : (∑ j in S.filter P, c j * |lin (n j) x|) * |lin (n j0) w| =
            (∑ j in S.filter P, c j * |lin (n j) w|) * |lin (n j0) x| := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨κ, hκ⟩ := (Finset.mem_filter.1 hj).2
          rw [hκ, lin_smul_left, lin_smul_left, abs_mul, abs_mul]
          ring
        rw [hcls, zero_mul] at key
        rcases mul_eq_zero.1 key with h0 | h0
        · exact h0
        · exact absurd (abs_eq_zero.1 h0) hmw
      -- the class is linear
      have hlin : ∀ x, ∑ j in S.filter P, c j * relu (lin (n j) x) =
          lin (∑ j in S.filter P, (c j / 2) • n j) x := by
        intro x
        rw [lin_fsum]
        have e : ∑ j in S.filter P, c j * relu (lin (n j) x) =
            ∑ j in S.filter P, lin ((c j / 2) • n j) x +
              (1 / 2) * ∑ j in S.filter P, c j * |lin (n j) x| := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lin_smul_left, relu_eq_half]
          ring
        rw [e, habs x, mul_zero, add_zero]
      have hsplit : ∀ x, shal n c S μ x =
          shal n c (S.filter fun j => ¬ P j) (μ + ∑ j in S.filter P, (c j / 2) • n j) x := by
        intro x
        unfold shal
        rw [← Finset.sum_filter_add_sum_filter_not S P, hlin x, lin_add_left]
        ring
      have hsub : (S.filter fun j => ¬ P j) ⊂ S := by
        refine Finset.filter_ssubset.2 ⟨j0, hj0, ?_⟩
        push_neg
        exact ⟨1, (one_smul ℝ _).symm⟩
      intro x
      rw [hsplit x]
      exact ih _ hsub _ (fun y hy => by rw [← hsplit y]; exact hplus y hy)
        (fun y hy => by rw [← hsplit y]; exact hminus y hy) x
    · push_neg at hex
      -- all rows are multiples of `ν`
      have hrow : ∀ j ∈ S, ∀ x : Point 4,
          lin (n j) x = n j p * (x p + x q - x r - x s) := by
        intro j hj x
        obtain ⟨e1, e2, e3⟩ := hex j hj
        unfold lin
        rw [sum4' p q r s hpq hpr hps hqr hqs hrs, e1, e2, e3]
        ring
      obtain ⟨Ap, hAp⟩ : ∃ Ap, Ap = ∑ j in S, c j * relu (n j p) := ⟨_, rfl⟩
      obtain ⟨Am, hAm⟩ : ∃ Am, Am = ∑ j in S, c j * relu (-n j p) := ⟨_, rfl⟩
      have hform : ∀ x, shal n c S μ x = lin μ x + Ap * relu (x p + x q - x r - x s) +
          Am * relu (-(x p + x q - x r - x s)) := by
        intro x
        unfold shal
        rw [hAp, hAm, Finset.sum_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hrow j hj, relu_mul_decomp']
        ring
      -- the two linear forms
      obtain ⟨ν, hν⟩ : ∃ ν : Point 4, ν = unitVec p + unitVec q - unitVec r - unitVec s :=
        ⟨_, rfl⟩
      have lν : ∀ x : Point 4, lin ν x = x p + x q - x r - x s := by
        intro x
        rw [hν, lin_sub_left', lin_sub_left', lin_add_left, lin_unitVec_left, lin_unitVec_left,
          lin_unitVec_left, lin_unitVec_left]
      have hplus' : ∀ x, Uplus p q r s x → lin (μ + Ap • ν) x = 0 := by
        intro x hx
        have e := hplus x hx
        have hpos : 0 < x p + x q - x r - x s := by
          obtain ⟨h1, h2⟩ := hx
          have := max_add_min' (x p) (x q)
          have := max_add_min' (x r) (x s)
          linarith
        rw [hform, relu_of_nonneg hpos.le, relu_of_nonpos (by linarith), mul_zero,
          add_zero] at e
        rw [lin_add_left, lin_smul_left, lν]
        linarith
      have hminus' : ∀ x, Uminus p q r s x → lin (μ - Am • ν) x = 0 := by
        intro x hx
        have e := hminus x hx
        have hneg : x p + x q - x r - x s < 0 := by
          obtain ⟨h1, h2⟩ := hx
          have := max_add_min' (x p) (x q)
          have := max_add_min' (x r) (x s)
          linarith
        rw [hform, relu_of_nonpos hneg.le, relu_of_nonneg (by linarith), mul_zero,
          add_zero] at e
        rw [sub_eq_add_neg, lin_add_left, lin_neg_left, lin_smul_left, lν]
        linarith
      -- evaluation points
      have cX : ∀ (a b : ℝ) (i k : Fin 4),
          ((a • (unitVec p + unitVec q) + b • (unitVec r + unitVec s) +
            (1 / 2 : ℝ) • unitVec i : Point 4) k) =
          a * ((if k = p then 1 else 0) + (if k = q then 1 else 0)) +
            b * ((if k = r then 1 else 0) + (if k = s then 1 else 0)) +
            1 / 2 * (if k = i then 1 else 0) := by
        intro a b i k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec]
      have upl : ∀ i, Uplus p q r s ((2 : ℝ) • (unitVec p + unitVec q) +
          (0 : ℝ) • (unitVec r + unitVec s) + (1 / 2 : ℝ) • unitVec i) := by
        intro i
        refine uplus_of _ p q r s _ _ _ _ (cX 2 0 i p) (cX 2 0 i q) (cX 2 0 i r) (cX 2 0 i s)
          ?_ ?_
        all_goals
          simp only [if_true, hpq, hpr, hps, hqr, hqs, hrs, hpq.symm, hpr.symm, hps.symm,
            hqr.symm, hqs.symm, hrs.symm, if_false]
          split_ifs <;> norm_num
      have umi : ∀ i, Uminus p q r s ((0 : ℝ) • (unitVec p + unitVec q) +
          (2 : ℝ) • (unitVec r + unitVec s) + (1 / 2 : ℝ) • unitVec i) := by
        intro i
        unfold Uminus
        rw [cX 0 2 i p, cX 0 2 i q, cX 0 2 i r, cX 0 2 i s]
        simp only [if_true, hpq, hpr, hps, hqr, hqs, hrs, hpq.symm, hpr.symm, hps.symm,
          hqr.symm, hqs.symm, hrs.symm, if_false]
        constructor <;> split_ifs <;> norm_num
      have upl0 : Uplus p q r s ((2 : ℝ) • (unitVec p + unitVec q) +
          (0 : ℝ) • (unitVec r + unitVec s)) := by
        have := upl p
        refine uplus_of _ p q r s 2 2 0 0 ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
        all_goals simp [unitVec, hpq, hpr, hps, hqr, hqs, hrs, hpq.symm, hpr.symm, hps.symm,
          hqr.symm, hqs.symm, hrs.symm]
      have umi0 : Uminus p q r s ((0 : ℝ) • (unitVec p + unitVec q) +
          (2 : ℝ) • (unitVec r + unitVec s)) := by
        unfold Uminus
        simp [unitVec, hpq, hpr, hps, hqr, hqs, hrs, hpq.symm, hpr.symm, hps.symm,
          hqr.symm, hqs.symm, hrs.symm]
      have l1 := lin_eq_zero_of (μ + Ap • ν) _ (fun i => hplus' _ (upl i)) (hplus' _ upl0)
      have l2 := lin_eq_zero_of (μ - Am • ν) _ (fun i => hminus' _ (umi i)) (hminus' _ umi0)
      intro x
      have e1 := l1 x
      have e3 := l1 (unitVec p)
      have e4 := l2 (unitVec p)
      rw [lin_add_left, lin_smul_left, lν] at e1 e3
      rw [sub_eq_add_neg, lin_add_left, lin_neg_left, lin_smul_left, lν] at e4
      have hℓp : (unitVec p : Point 4) p + unitVec p q - unitVec p r - unitVec p s = 1 := by
        simp [unitVec, hpq.symm, hpr.symm, hps.symm]
      rw [hℓp] at e3 e4
      have hApm : Am = -Ap := by linarith
      rw [hform, hApm]
      have hr := relu_sub_relu_neg (x p + x q - x r - x s)
      have hl : lin μ x = -(Ap * (x p + x q - x r - x s)) := by linarith
      rw [hl]
      linear_combination Ap * hr

end MaxCaterpillar.Fiber.WipZ5
