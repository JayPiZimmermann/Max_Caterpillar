import research.sN.wip_counts.normal73z2.Vanish

/-! # Consequences of the vanishing correction term

* `corr_vanish` : the correction term of the comparison neuron vanishes identically and all
  its class weights vanish;
* `nTp_zero`, `Gm_eq_Gp` : then the comparison neuron is stationary at `-∞` with the same far
  field;
* `side_identity` : the two rows supported on the anchors `q, s` carry the linear part
  `μ (x_q - x_s)` of the comparison neuron; `side_weight_ne` : both weights are nonzero.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Classical MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

lemma inFib_comm (nt : ZNet 4 7 3) (v : Point 4) (c' d' : Fin 4) :
    Finset.univ.filter (InFib nt v c' d') = Finset.univ.filter (InFib nt v d' c') := by
  refine Finset.filter_congr fun j _ => ?_
  unfold InFib
  tauto

/-- **The correction term of the comparison neuron vanishes.** -/
theorem corr_vanish (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c) (hdm : nt.d m < 0)
    (hTn : 0 < nt.Tp n) (hTc : nt.Tp c = 0)
    {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ} (F : FrameData nt p q r s j0 k0 ca cb)
    {μ : ℝ} (hGp : ∀ x, nt.Gp c x = μ * (max (x p) (x q) - max (x r) (x s)))
    (a b : Fin 7) (hab : a ≠ b) (hsa : nt.s a ≠ 0) (hsb : nt.s b ≠ 0)
    (hia : nt.A a p = 0 ∧ nt.A a r = 0) (hib : nt.A b p = 0 ∧ nt.A b r = 0) :
    (∀ j, nt.s j ≠ 0 → cw nt c (fhat nt j) = 0) ∧ ∀ x, corr nt c x = 0 := by
  have hpq := F.hpq
  have hpr := F.hpr
  have hps := F.hps
  have hqr := F.hqr
  have hqs := F.hqs
  have hrs := F.hrs
  have C : ∀ (a' b' c' d' : Fin 4), ((a' = p ∨ a' = q) ∧ (b' = r ∨ b' = s)) →
      ((c' = p ∨ c' = q) ∧ (d' = r ∨ d' = s)) → a' ≠ c' → b' ≠ d' →
      ∀ y : Point 4, y a' = y b' → y c' < y a' → y d' < y a' → 0 < y a' → corr nt c y = 0 :=
    fun a' b' c' d' hpair hcd hac hbd =>
      corr_zero_cone nt h hnm hnc hmc hdm hTn hTc F hGp a' b' c' d' hpair hcd hac hbd
  -- the four pairs, each in both orientations
  have Fpr : ∀ v : Point 4, (v p < 0 ∨ v r < 0) →
      ∑ j in Finset.univ.filter (InFib nt v p r), nt.W c j * |nt.s j| = 0 := by
    intro v hv
    rcases hv with hv | hv
    · exact fiber_cancel nt c q s p r hqs hpq.symm hqr hps.symm hrs.symm hpr
        (C q s p r ⟨Or.inr rfl, Or.inr rfl⟩ ⟨Or.inl rfl, Or.inl rfl⟩ hpq.symm hrs.symm) v hv
    · rw [inFib_comm]
      exact fiber_cancel nt c q s r p hqs hqr hpq.symm hrs.symm hps.symm hpr.symm
        (fun y h1 h2 h3 h4 => C q s p r ⟨Or.inr rfl, Or.inr rfl⟩ ⟨Or.inl rfl, Or.inl rfl⟩
          hpq.symm hrs.symm y h1 h3 h2 h4) v hv
  have Fps : ∀ v : Point 4, (v p < 0 ∨ v s < 0) →
      ∑ j in Finset.univ.filter (InFib nt v p s), nt.W c j * |nt.s j| = 0 := by
    intro v hv
    rcases hv with hv | hv
    · exact fiber_cancel nt c q r p s hqr hpq.symm hqs hpr.symm hrs hps
        (C q r p s ⟨Or.inr rfl, Or.inl rfl⟩ ⟨Or.inl rfl, Or.inr rfl⟩ hpq.symm hrs) v hv
    · rw [inFib_comm]
      exact fiber_cancel nt c q r s p hqr hqs hpq.symm hrs hpr.symm hps.symm
        (fun y h1 h2 h3 h4 => C q r p s ⟨Or.inr rfl, Or.inl rfl⟩ ⟨Or.inl rfl, Or.inr rfl⟩
          hpq.symm hrs y h1 h3 h2 h4) v hv
  have Fqr : ∀ v : Point 4, (v q < 0 ∨ v r < 0) →
      ∑ j in Finset.univ.filter (InFib nt v q r), nt.W c j * |nt.s j| = 0 := by
    intro v hv
    rcases hv with hv | hv
    · exact fiber_cancel nt c p s q r hps hpq hpr hqs.symm hrs.symm hqr
        (C p s q r ⟨Or.inl rfl, Or.inr rfl⟩ ⟨Or.inr rfl, Or.inl rfl⟩ hpq hrs.symm) v hv
    · rw [inFib_comm]
      exact fiber_cancel nt c p s r q hps hpr hpq hrs.symm hqs.symm hqr.symm
        (fun y h1 h2 h3 h4 => C p s q r ⟨Or.inl rfl, Or.inr rfl⟩ ⟨Or.inr rfl, Or.inl rfl⟩
          hpq hrs.symm y h1 h3 h2 h4) v hv
  have Fqs : ∀ v : Point 4, (v q < 0 ∨ v s < 0) →
      ∑ j in Finset.univ.filter (InFib nt v q s), nt.W c j * |nt.s j| = 0 := by
    intro v hv
    rcases hv with hv | hv
    · exact fiber_cancel nt c p r q s hpr hpq hps hqr.symm hrs hqs
        (C p r q s ⟨Or.inl rfl, Or.inl rfl⟩ ⟨Or.inr rfl, Or.inr rfl⟩ hpq hrs) v hv
    · rw [inFib_comm]
      exact fiber_cancel nt c p r s q hpr hps hpq hrs hqr.symm hqs.symm
        (fun y h1 h2 h3 h4 => C p r q s ⟨Or.inl rfl, Or.inl rfl⟩ ⟨Or.inr rfl, Or.inr rfl⟩
          hpq hrs y h1 h3 h2 h4) v hv
  have hcw := classes_vanish nt c p q r s hpq hpr hps hqr hqs hrs Fpr Fps Fqr Fqs F.card_ne
    a b hab hsa hsb hia hib
  exact ⟨hcw, corr_eq_classes nt c hcw⟩

/-- With the correction term zero, the comparison neuron is stationary at `-∞`. -/
lemma nTp_zero (nt : ZNet 4 7 3) (c : Fin 3) (hTc : nt.Tp c = 0)
    (hcorr : ∀ x, corr nt c x = 0) : nt.negIn.Tp c = 0 := by
  have e := hcorr (diag (-1))
  unfold corr tauf at e
  unfold ZNet.Tp at hTc ⊢
  have e2 : ∀ j, nt.W c j * (pick (nt.s j) (relu (-lin (nt.A j) (diag (-1)))) 0 +
      pick (-nt.s j) (relu (lin (nt.A j) (diag (-1)))) 0) =
      nt.W c j * pick (nt.s j) (nt.s j) 0 +
        nt.negIn.W c j * pick (nt.negIn.s j) (nt.negIn.s j) 0 := by
    intro j
    rw [nt.negIn_s, lin_diag]
    change nt.W c j * (pick (nt.s j) (relu (-(-1 * nt.s j))) 0 +
      pick (-nt.s j) (relu (-1 * nt.s j)) 0) =
      nt.W c j * pick (nt.s j) (nt.s j) 0 + nt.W c j * pick (-nt.s j) (-nt.s j) 0
    rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
    · rw [pick_neg hs, pick_neg hs, pick_pos (neg_pos.2 hs), pick_pos (neg_pos.2 hs),
        relu_of_nonneg (by linarith)]
      ring
    · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
      rw [pick_zero hs, pick_zero hs, pick_zero hs', pick_zero hs']
      ring
    · rw [pick_pos hs, pick_pos hs, pick_neg (neg_neg_of_pos hs), pick_neg (neg_neg_of_pos hs),
        relu_of_nonneg (by linarith)]
      ring
  rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_add_distrib, hTc, zero_add] at e
  exact e

/-- With the correction term zero, the far fields at both ends agree. -/
lemma Gm_eq_Gp (nt : ZNet 4 7 3) (c : Fin 3) (hcorr : ∀ x, corr nt c x = 0) (x : Point 4) :
    Gm nt c x = nt.Gp c x := by
  have hd := Gp_sub_Gm nt c x
  have hl : lin (ellD nt c) x = corr nt c (-x) - corr nt c x := by
    unfold corr tauf
    rw [← Finset.sum_sub_distrib]
    have hr : lin (ellD nt c) x = ∑ j, nt.W c j * (sgnSel (nt.s j) * lin (nt.A j) x) := by
      unfold lin ellD
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lin_neg_right, neg_neg]
    have hu := relu_sub_relu_neg (lin (nt.A j) x)
    rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
    · rw [sgnSel, pick_neg hs, pick_neg hs, pick_pos (neg_pos.2 hs), pick_pos (neg_pos.2 hs),
        pick_neg hs, pick_pos (neg_pos.2 hs)]
      linear_combination nt.W c j * hu
    · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
      rw [sgnSel, pick_zero hs, pick_zero hs, pick_zero hs', pick_zero hs', pick_zero hs,
        pick_zero hs']
      ring
    · rw [sgnSel, pick_pos hs, pick_pos hs, pick_neg (neg_neg_of_pos hs),
        pick_neg (neg_neg_of_pos hs), pick_pos hs, pick_neg (neg_neg_of_pos hs)]
      linear_combination (-nt.W c j) * hu
  rw [hl, hcorr, hcorr, sub_zero] at hd
  linarith

lemma unit_coord (i k : Fin 4) : (unitVec i : Point 4) k = if k = i then 1 else 0 :=
  unitVec_apply i k

/-- **The anchor rows carry the linear part of the comparison neuron.** -/
theorem side_identity (nt : ZNet 4 7 3) {c : Fin 3}
    {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ} (F : FrameData nt p q r s j0 k0 ca cb)
    {μ : ℝ} (hGp : ∀ x, nt.Gp c x = μ * (max (x p) (x q) - max (x r) (x s)))
    (hGm : ∀ x, Gm nt c x = nt.Gp c x)
    (a b : Fin 7) (hab : a ≠ b)
    (hside : (∀ j, 0 < nt.s j ↔ j = a ∨ j = b) ∨ (∀ j, nt.s j < 0 ↔ j = a ∨ j = b)) :
    nt.W c a * nt.A a q + nt.W c b * nt.A b q = μ ∧
      nt.W c a * nt.A a s + nt.W c b * nt.A b s = -μ := by
  have hpq := F.hpq
  have hpr := F.hpr
  have hps := F.hps
  have hqr := F.hqr
  have hqs := F.hqs
  have hrs := F.hrs
  -- coordinates of `e_q` and `e_s`
  have q1 : (unitVec q : Point 4) p = 0 := by simp [unit_coord, hpq]
  have q2 : (unitVec q : Point 4) q = 1 := by simp [unit_coord]
  have q3 : (unitVec q : Point 4) r = 0 := by simp [unit_coord, hqr.symm]
  have q4 : (unitVec q : Point 4) s = 0 := by simp [unit_coord, hqs.symm]
  have s1 : (unitVec s : Point 4) p = 0 := by simp [unit_coord, hps]
  have s2 : (unitVec s : Point 4) q = 0 := by simp [unit_coord, hqs]
  have s3 : (unitVec s : Point 4) r = 0 := by simp [unit_coord, hrs]
  have s4 : (unitVec s : Point 4) s = 1 := by simp [unit_coord]
  -- frame rows vanish under relu at `e_q` and `e_s`
  have fq : ∀ j, nt.s j = 0 → relu (lin (nt.A j) (unitVec q)) = 0 := by
    intro j hs
    rcases (F.hzero j).1 hs with rfl | rfl
    · rw [F.hA0, q1, q2]
      exact relu_of_nonpos (by nlinarith [F.hca])
    · rw [F.hB0, q3, q4, sub_self, mul_zero]
      exact relu_of_nonpos le_rfl
  have fs : ∀ j, nt.s j = 0 → relu (lin (nt.A j) (unitVec s)) = 0 := by
    intro j hs
    rcases (F.hzero j).1 hs with rfl | rfl
    · rw [F.hA0, s1, s2, sub_self, mul_zero]
      exact relu_of_nonpos le_rfl
    · rw [F.hB0, s3, s4]
      exact relu_of_nonpos (by nlinarith [F.hcb])
  have vq : nt.Gp c (unitVec q) = μ := by
    rw [hGp, q1, q2, q3, q4, max_eq_right zero_le_one, max_self]
    ring
  have vs : nt.Gp c (unitVec s) = -μ := by
    rw [hGp, s1, s2, s3, s4, max_self, max_eq_right zero_le_one]
    ring
  rcases hside with hpos | hneg
  · have key : ∀ x : Point 4, (∀ j, nt.s j = 0 → relu (lin (nt.A j) x) = 0) →
        nt.Gp c x = nt.W c a * lin (nt.A a) x + nt.W c b * lin (nt.A b) x := by
      intro x hx
      unfold ZNet.Gp
      rw [Fintype.sum_eq_add a b hab]
      · rw [pick_pos ((hpos a).2 (Or.inl rfl)), pick_pos ((hpos b).2 (Or.inr rfl))]
      · rintro j ⟨hja, hjb⟩
        rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
        · rw [pick_neg hs, mul_zero]
        · rw [pick_zero hs, hx j hs, mul_zero]
        · rcases (hpos j).1 hs with e | e
          · exact absurd e hja
          · exact absurd e hjb
    have e1 := key (unitVec q) fq
    have e2 := key (unitVec s) fs
    rw [vq, lin_unitVec, lin_unitVec] at e1
    rw [vs, lin_unitVec, lin_unitVec] at e2
    exact ⟨e1.symm, e2.symm⟩
  · have key : ∀ x : Point 4, (∀ j, nt.s j = 0 → relu (lin (nt.A j) x) = 0) →
        Gm nt c x = nt.W c a * lin (nt.A a) x + nt.W c b * lin (nt.A b) x := by
      intro x hx
      rw [Gm_eq]
      rw [Fintype.sum_eq_add a b hab]
      · rw [pick_pos (neg_pos.2 ((hneg a).2 (Or.inl rfl))),
          pick_pos (neg_pos.2 ((hneg b).2 (Or.inr rfl)))]
      · rintro j ⟨hja, hjb⟩
        rcases lt_trichotomy (nt.s j) 0 with hs | hs | hs
        · rcases (hneg j).1 hs with e | e
          · exact absurd e hja
          · exact absurd e hjb
        · have hs' : -nt.s j = 0 := by rw [hs, neg_zero]
          rw [pick_zero hs', hx j hs, mul_zero]
        · rw [pick_neg (neg_neg_of_pos hs), mul_zero]
    have e1 := key (unitVec q) fq
    have e2 := key (unitVec s) fs
    rw [hGm, vq, lin_unitVec, lin_unitVec] at e1
    rw [hGm, vs, lin_unitVec, lin_unitVec] at e2
    exact ⟨e1.symm, e2.symm⟩

/-- Both anchor rows carry a nonzero weight. -/
lemma side_weight_ne (nt : ZNet 4 7 3) {c : Fin 3} {p q r s : Fin 4} (hpq : p ≠ q)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) {μ : ℝ}
    (hμ : μ ≠ 0) (a b : Fin 7) (hsa : nt.s a ≠ 0) (hsb : nt.s b ≠ 0)
    (hia : nt.A a p = 0 ∧ nt.A a r = 0) (hib : nt.A b p = 0 ∧ nt.A b r = 0)
    (h1 : nt.W c a * nt.A a q + nt.W c b * nt.A b q = μ)
    (h2 : nt.W c a * nt.A a s + nt.W c b * nt.A b s = -μ) :
    nt.W c a ≠ 0 ∧ nt.W c b ≠ 0 := by
  have sa : nt.s a = nt.A a q + nt.A a s := by
    unfold ZNet.s
    rw [sum4 p q r s hpq hpr hps hqr hqs hrs, hia.1, hia.2]
    ring
  have sb : nt.s b = nt.A b q + nt.A b s := by
    unfold ZNet.s
    rw [sum4 p q r s hpq hpr hps hqr hqs hrs, hib.1, hib.2]
    ring
  constructor
  · intro h0
    rw [h0] at h1 h2
    have : nt.W c b * nt.s b = 0 := by rw [sb]; linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at h1; exact hμ (by linarith)
    · exact hsb e
  · intro h0
    rw [h0] at h1 h2
    have : nt.W c a * nt.s a = 0 := by rw [sa]; linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at h1; exact hμ (by linarith)
    · exact hsa e

end MaxCaterpillar.Fiber.WipNormal73z2
