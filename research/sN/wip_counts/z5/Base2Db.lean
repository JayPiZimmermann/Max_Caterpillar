import research.sN.wip_counts.z5.Base2D

/-! # z5 / Base2Db: the planar rotation `pp2d`

`pp2d` : if `σ∘G - σ∘H = M` for `M = mvb c μ` with `c < 1`, `μ > 0`, there are `G₂, H₂` with
vanishing `W` values such that every point of the segment from `(G,H)` to `(G₂,H₂)` at time
`t` solves the identity for `mvb ((1-t)c) μ`.

Solutions are classified by the axis identities and the quadrant conditions (`good_of_ok`);
each class has an explicit segment (`good_anti`, `good_fam1`, `good_fam2`, `good_fam2'`,
`good_b`, `good_3`, `good_c0b`).
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipZ5

open MaxCaterpillar MaxCaterpillar.Frontier

lemma ax4_eq {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (⟨a, b, c, d⟩ : Ax4) = ⟨a', b', c', d'⟩ := by
  subst h1 h2 h3 h4; rfl

lemma good_congr {G H M G' H' M' : Ax4} (hG : G = G') (hH : H = H') (hM : M = M')
    (h : Good G' H' M') : Good G H M := by
  subst hG hH hM; exact h

lemma relu_mul_nn {t u : ℝ} (ht : 0 ≤ t) : relu (t * u) = t * relu u := by
  rcases lt_or_eq_of_le ht with h | h
  · exact relu_mul_pos h u
  · rw [← h, zero_mul, zero_mul, relu_of_nonpos le_rfl]

lemma nn_of_mul {a b : ℝ} (h : 0 ≤ a * b) (hb : 0 < b) : 0 ≤ a := by
  by_contra ha
  push_neg at ha
  linarith [mul_neg_of_neg_of_pos ha hb]

lemma nn_of_mul' {a b : ℝ} (h : 0 ≤ a * b) (ha : 0 < a) : 0 ≤ b :=
  nn_of_mul (by rwa [mul_comm]) ha

lemma np_of_mul {a b : ℝ} (h : 0 ≤ a * b) (hb : b < 0) : a ≤ 0 := by
  by_contra ha
  push_neg at ha
  linarith [mul_neg_of_pos_of_neg ha hb]

lemma np_of_mul' {a b : ℝ} (h : 0 ≤ a * b) (ha : a < 0) : b ≤ 0 :=
  np_of_mul (by rwa [mul_comm]) ha

lemma aok_pos {g h m : ℝ} (hm : 0 < m) (e : relu g - relu h = m) : g = m + relu h ∧ 0 < g := by
  have e' : relu g = m + relu h := by linarith
  have hg : 0 < g := by
    by_contra hg
    push_neg at hg
    rw [relu_of_nonpos hg] at e'
    linarith [relu_nonneg h]
  exact ⟨by rw [← e', relu_of_nonneg hg.le], hg⟩

lemma aok_neg {g h m : ℝ} (hm : m < 0) (e : relu g - relu h = m) : h = -m + relu g ∧ 0 < h := by
  have e' : relu h = -m + relu g := by linarith
  have hh : 0 < h := by
    by_contra hh
    push_neg at hh
    rw [relu_of_nonpos hh] at e'
    linarith [relu_nonneg g]
  exact ⟨by rw [← e', relu_of_nonneg hh.le], hh⟩

lemma aok_zero {g h : ℝ} (e : relu g - relu h = 0) : (0 < g ∧ h = g) ∨ (g ≤ 0 ∧ h ≤ 0) := by
  by_cases hg : 0 < g
  · left
    refine ⟨hg, ?_⟩
    have e' : relu h = g := by rw [← relu_of_nonneg hg.le]; linarith
    have hh : 0 < h := by
      by_contra hh
      push_neg at hh
      rw [relu_of_nonpos hh] at e'
      linarith
    rw [← e', relu_of_nonneg hh.le]
  · right
    push_neg at hg
    refine ⟨hg, ?_⟩
    rw [relu_of_nonpos hg] at e
    by_contra hh
    push_neg at hh
    rw [relu_of_nonneg hh.le] at e
    linarith

/-! ## The classes -/

lemma good_anti (G : Ax4) : Good G ⟨-G.E, -G.N, -G.W, -G.S⟩ G :=
  ⟨relu_sub_relu_neg _, relu_sub_relu_neg _, relu_sub_relu_neg _, relu_sub_relu_neg _,
    Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

lemma rneg (m : ℝ) : relu (-m) - relu m = -m := by
  have := relu_sub_relu_neg (-m)
  rwa [neg_neg] at this

section Classes

variable {c μ : ℝ} (hμ : 0 < μ)

lemma good_fam1 {n : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hn : n ≤ 0) :
    Good (mvb c μ) ⟨-(1 - c), n, -c, μ⟩ (mvb c μ) := by
  dsimp only [Good, QOK, mvb]
  refine ⟨relu_sub_relu_neg _, ?_, relu_sub_relu_neg _, ?_, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩,
    Or.inr ⟨rfl, (neg_neg μ).symm⟩, Or.inr ⟨(neg_neg μ).symm, rfl⟩⟩
  · show relu μ - relu n = μ
    rw [relu_of_nonneg hμ.le, relu_of_nonpos hn]; ring
  · exact rneg μ
  · exact mul_nonneg (by linarith) hμ.le
  · show 0 ≤ -(1 - c) * n
    nlinarith
  · exact mul_nonneg hμ.le c0
  · show 0 ≤ n * -c
    nlinarith

lemma good_fam2 {e n w s : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hs : 0 ≤ s) (hen : 0 ≤ e * n) (hnw : 0 ≤ n * w) :
    Good ⟨1 - c + e, μ + relu n, c + w, s⟩ ⟨e, n, w, μ + s⟩ (mvb c μ) := by
  dsimp only [Good, QOK, mvb]
  have hr := relu_nonneg n
  refine ⟨?_, ?_, ?_, ?_, Or.inl ⟨?_, hen⟩, Or.inl ⟨?_, hnw⟩, Or.inl ⟨?_, ?_⟩,
    Or.inl ⟨?_, ?_⟩⟩
  · show relu (1 - c + e) - relu e = 1 - c
    rw [relu_of_nonneg (by linarith), relu_of_nonneg he]; ring
  · show relu (μ + relu n) - relu n = μ
    rw [relu_of_nonneg (by linarith)]; ring
  · show relu (c + w) - relu w = c
    rw [relu_of_nonneg (by linarith), relu_of_nonneg hw]; ring
  · show relu s - relu (μ + s) = -μ
    rw [relu_of_nonneg hs, relu_of_nonneg (by linarith)]; ring
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) hs
  · exact mul_nonneg hw (by linarith)
  · exact mul_nonneg hs (by linarith)
  · exact mul_nonneg (by linarith) he

lemma good_fam2' {e n w s : ℝ} (c0 : c ≤ 0) (he : 0 ≤ e) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hs : 0 ≤ s) :
    Good ⟨1 - c + e, μ + n, w, s⟩ ⟨e, n, -c + w, μ + s⟩ (mvb c μ) := by
  dsimp only [Good, QOK, mvb]
  refine ⟨?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩,
    Or.inl ⟨?_, ?_⟩⟩
  · show relu (1 - c + e) - relu e = 1 - c
    rw [relu_of_nonneg (by linarith), relu_of_nonneg he]; ring
  · show relu (μ + n) - relu n = μ
    rw [relu_of_nonneg (by linarith), relu_of_nonneg hn]; ring
  · show relu w - relu (-c + w) = c
    rw [relu_of_nonneg hw, relu_of_nonneg (by linarith)]; ring
  · show relu s - relu (μ + s) = -μ
    rw [relu_of_nonneg hs, relu_of_nonneg (by linarith)]; ring
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg he hn
  · exact mul_nonneg (by linarith) hw
  · exact mul_nonneg hn (by linarith)
  · exact mul_nonneg hw hs
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg hs (by linarith)
  · exact mul_nonneg (by linarith) he

lemma good_b (c0 : c ≤ 0) : Good ⟨1 - c, μ, 0, -μ⟩ ⟨-(1 - c), 0, -c, μ⟩ (mvb c μ) := by
  dsimp only [Good, QOK, mvb]
  refine ⟨relu_sub_relu_neg _, ?_, ?_, rneg μ, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩,
    Or.inl ⟨?_, ?_⟩, Or.inr ⟨(neg_neg μ).symm, rfl⟩⟩
  · show relu μ - relu 0 = μ
    rw [relu_of_nonneg hμ.le, r0]; ring
  · show relu 0 - relu (-c) = c
    rw [r0, relu_of_nonneg (by linarith)]; ring
  · exact mul_nonneg (by linarith) hμ.le
  · show 0 ≤ -(1 - c) * 0
    rw [mul_zero]
  · show 0 ≤ μ * 0
    rw [mul_zero]
  · show 0 ≤ 0 * -c
    rw [zero_mul]
  · show 0 ≤ 0 * -μ
    rw [zero_mul]
  · exact mul_nonneg (by linarith) hμ.le

lemma good_3 (c0 : c ≤ 0) : Good ⟨1 - c, μ, c, 0⟩ ⟨0, -μ, -c, μ⟩ (mvb c μ) := by
  dsimp only [Good, QOK, mvb]
  refine ⟨?_, relu_sub_relu_neg _, relu_sub_relu_neg _, ?_, Or.inl ⟨?_, ?_⟩,
    Or.inr ⟨rfl, rfl⟩, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
  · show relu (1 - c) - relu 0 = 1 - c
    rw [relu_of_nonneg (by linarith), r0]; ring
  · show relu 0 - relu μ = -μ
    rw [r0, relu_of_nonneg hμ.le]; ring
  · exact mul_nonneg (by linarith) hμ.le
  · show 0 ≤ 0 * -μ
    rw [zero_mul]
  · show 0 ≤ c * 0
    rw [mul_zero]
  · exact mul_nonneg (by linarith) hμ.le
  · show 0 ≤ 0 * (1 - c)
    rw [zero_mul]
  · show 0 ≤ μ * 0
    rw [mul_zero]

end Classes

lemma good_c0b {μ gE gN gS hE hN hS ω ω' : ℝ}
    (h : Good ⟨gE, gN, ω, gS⟩ ⟨hE, hN, ω, hS⟩ (mvb 0 μ)) (hω' : 0 ≤ ω') (pgN : 0 ≤ gN)
    (phN : 0 ≤ hN) (pgS : 0 ≤ gS) (phS : 0 ≤ hS) :
    Good ⟨gE, gN, ω', gS⟩ ⟨hE, hN, ω', hS⟩ (mvb 0 μ) := by
  obtain ⟨aE, aN, -, aS, qEN, -, -, qSE⟩ := h
  refine ⟨aE, aN, ?_, aS, qEN, Or.inl ⟨mul_nonneg pgN hω', mul_nonneg phN hω'⟩,
    Or.inl ⟨mul_nonneg hω' pgS, mul_nonneg hω' phS⟩, qSE⟩
  show relu ω' - relu ω' = 0
  ring

/-! ## The planar rotation -/

lemma lerp_c_nonpos {c t : ℝ} (hc : c ≤ 0) (t1 : t ≤ 1) : (1 - t) * c ≤ 0 :=
  mul_nonpos_iff.2 (Or.inl ⟨by linarith, hc⟩)

lemma lerp_c_le_one {c t : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) (t0 : 0 ≤ t) : (1 - t) * c ≤ 1 := by
  have := mul_le_of_le_one_left hc0 (by linarith : 1 - t ≤ 1)
  linarith

lemma lerp_n_nonpos {n μ t : ℝ} (hn : n ≤ 0) (hμ : 0 ≤ μ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * n - t * μ ≤ 0 := by
  have h1 := mul_nonpos_iff.2 (Or.inl ⟨(by linarith : (0:ℝ) ≤ 1 - t), hn⟩)
  have h2 := mul_nonneg t0 hμ
  linarith

set_option maxHeartbeats 800000 in
theorem pp2d (c μ : ℝ) (hμ : 0 < μ) (hc : c < 1) (G H : Ax4) (h : Ok G H (mvb c μ)) :
    ∃ G2 H2 : Ax4, (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Ok (lerp4 G G2 t) (lerp4 H H2 t) (mvb ((1 - t) * c) μ)) ∧ G2.W = 0 ∧ H2.W = 0 := by
  have hg := good_of_ok (M := mvb c μ) hμ.ne' (neg_ne_zero.2 hμ.ne') h
  obtain ⟨gE, gN, gW, gS⟩ := G
  obtain ⟨hE, hN, hW, hS⟩ := H
  obtain ⟨aE, aN, aW, aS, qEN, qNW, qWS, qSE⟩ := hg
  change relu gE - relu hE = 1 - c at aE
  change relu gN - relu hN = μ at aN
  change relu gW - relu hW = c at aW
  change relu gS - relu hS = -μ at aS
  change QOK gE gN hE hN at qEN
  change QOK gN gW hN hW at qNW
  change QOK gW gS hW hS at qWS
  change QOK gS gE hS hE at qSE
  obtain ⟨vE, pE⟩ := aok_pos (by linarith) aE
  obtain ⟨vN, pN⟩ := aok_pos hμ aN
  obtain ⟨vS, pS⟩ := aok_neg (by linarith) aS
  rw [neg_neg] at vS
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · -- `c < 0`
    obtain ⟨vW, pW⟩ := aok_neg hc0 aW
    rcases qSE with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · have gSn : 0 ≤ gS := nn_of_mul s1 pE
      have hEn : 0 ≤ hE := nn_of_mul' s2 pS
      rcases qNW with ⟨n1, n2⟩ | ⟨n1, n2⟩
      · -- the split class
        have gWn : 0 ≤ gW := nn_of_mul' n1 pN
        have hNn : 0 ≤ hN := nn_of_mul n2 pW
        rw [relu_of_nonneg hEn] at vE
        rw [relu_of_nonneg hNn] at vN
        rw [relu_of_nonneg gWn] at vW
        rw [relu_of_nonneg gSn] at vS
        refine ⟨⟨1, μ, 0, 0⟩, ⟨0, 0, 0, μ⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
        refine good_congr ?_ ?_ rfl (good_fam2' hμ (c := (1 - t) * c)
          (e := (1 - t) * hE) (n := (1 - t) * hN) (w := (1 - t) * gW) (s := (1 - t) * gS)
          (lerp_c_nonpos hc0.le t1) (mul_nonneg (by linarith) hEn)
          (mul_nonneg (by linarith) hNn) (mul_nonneg (by linarith) gWn)
          (mul_nonneg (by linarith) gSn))
        · exact ax4_eq (by linear_combination (1 - t) * vE) (by linear_combination (1 - t) * vN)
            (by ring) (by ring)
        · exact ax4_eq (by ring) (by ring) (by linear_combination (1 - t) * vW)
            (by linear_combination (1 - t) * vS)
      · -- the class `P₃`
        have hNneg : hN < 0 := by linarith
        have gWneg : gW < 0 := by linarith
        rw [relu_of_nonpos hNneg.le, add_zero] at vN
        rw [relu_of_nonpos gWneg.le, add_zero] at vW
        have gS0 : gS = 0 := by
          rcases qWS with ⟨w1, -⟩ | ⟨-, w2⟩
          · exact le_antisymm (np_of_mul' w1 gWneg) gSn
          · exfalso; linarith
        have hE0 : hE = 0 := by
          rcases qEN with ⟨-, e2⟩ | ⟨e1, -⟩
          · exact le_antisymm (np_of_mul e2 hNneg) hEn
          · exfalso; linarith
        rw [hE0, r0, add_zero] at vE
        rw [gS0, r0, add_zero] at vS
        have eW : gW = c := by linarith
        have fN : hN = -μ := by linarith
        refine ⟨⟨1, μ, 0, 0⟩, ⟨0, -μ, 0, μ⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
        refine good_congr ?_ ?_ rfl (good_3 hμ (c := (1 - t) * c) (lerp_c_nonpos hc0.le t1))
        · exact ax4_eq (by linear_combination (1 - t) * vE) (by linear_combination (1 - t) * vN)
            (by linear_combination (1 - t) * eW) (by linear_combination (1 - t) * gS0)
        · exact ax4_eq (by linear_combination (1 - t) * hE0) (by linear_combination (1 - t) * fN)
            (by linear_combination (1 - t) * vW) (by linear_combination (1 - t) * vS)
    · have gSneg : gS < 0 := by linarith
      have hEneg : hE < 0 := by linarith
      rw [relu_of_nonpos gSneg.le, add_zero] at vS
      rw [relu_of_nonpos hEneg.le, add_zero] at vE
      have eS : gS = -μ := by linarith
      have fE : hE = -(1 - c) := by linarith
      rcases qNW with ⟨n1, n2⟩ | ⟨n1, n2⟩
      · -- the class `P_b`
        have gWn : 0 ≤ gW := nn_of_mul' n1 pN
        have hNn : 0 ≤ hN := nn_of_mul n2 pW
        have gW0 : gW = 0 := by
          rcases qWS with ⟨w1, -⟩ | ⟨w1, -⟩
          · exact le_antisymm (np_of_mul w1 gSneg) gWn
          · exfalso; linarith
        have hN0 : hN = 0 := by
          rcases qEN with ⟨-, e2⟩ | ⟨-, e2⟩
          · exact le_antisymm (np_of_mul' e2 hEneg) hNn
          · exfalso; linarith
        rw [hN0, r0, add_zero] at vN
        rw [gW0, r0, add_zero] at vW
        refine ⟨⟨1, μ, 0, -μ⟩, ⟨-1, 0, 0, μ⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
        refine good_congr ?_ ?_ rfl (good_b hμ (c := (1 - t) * c) (lerp_c_nonpos hc0.le t1))
        · exact ax4_eq (by linear_combination (1 - t) * vE) (by linear_combination (1 - t) * vN)
            (by linear_combination (1 - t) * gW0) (by linear_combination (1 - t) * eS)
        · exact ax4_eq (by linear_combination (1 - t) * fE) (by linear_combination (1 - t) * hN0)
            (by linear_combination (1 - t) * vW) (by linear_combination (1 - t) * vS)
      · -- the antisymmetric class
        have hNneg : hN < 0 := by linarith
        have gWneg : gW < 0 := by linarith
        rw [relu_of_nonpos hNneg.le, add_zero] at vN
        rw [relu_of_nonpos gWneg.le, add_zero] at vW
        have eW : gW = c := by linarith
        have fN : hN = -μ := by linarith
        refine ⟨⟨1, μ, 0, -μ⟩, ⟨-1, -μ, 0, μ⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
        refine good_congr ?_ ?_ rfl (good_anti ⟨1 - (1 - t) * c, μ, (1 - t) * c, -μ⟩)
        · exact ax4_eq (by linear_combination (1 - t) * vE) (by linear_combination (1 - t) * vN)
            (by linear_combination (1 - t) * eW) (by linear_combination (1 - t) * eS)
        · exact ax4_eq (by linear_combination (1 - t) * fE) (by linear_combination (1 - t) * fN)
            (by linear_combination (1 - t) * vW) (by linear_combination (1 - t) * vS)
  · -- `c = 0`
    subst hc0
    rcases aok_zero aW with ⟨gWp, hWe⟩ | ⟨gWn, hWn⟩
    · have hNn : 0 ≤ hN := by
        rcases qNW with ⟨-, n2⟩ | ⟨-, n2⟩
        · exact nn_of_mul n2 (by linarith)
        · exfalso; linarith
      have gSn : 0 ≤ gS := by
        rcases qWS with ⟨w1, -⟩ | ⟨w1, -⟩
        · exact nn_of_mul' w1 gWp
        · exfalso; linarith
      have hG0 : Good ⟨gE, gN, gW, gS⟩ ⟨hE, hN, gW, hS⟩ (mvb 0 μ) := by
        have h0 : Good ⟨gE, gN, gW, gS⟩ ⟨hE, hN, hW, hS⟩ (mvb 0 μ) :=
          ⟨aE, aN, aW, aS, qEN, qNW, qWS, qSE⟩
        rwa [hWe] at h0
      refine ⟨⟨gE, gN, 0, gS⟩, ⟨hE, hN, 0, hS⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
      refine good_congr ?_ ?_ (by rw [mul_zero]) (good_c0b hG0 (ω' := (1 - t) * gW)
        (mul_nonneg (by linarith) gWp.le) pN.le hNn gSn pS.le)
      · exact ax4_eq (by ring) (by ring) (by ring) (by ring)
      · exact ax4_eq (by ring) (by ring) (by linear_combination (1 - t) * hWe) (by ring)
    · have gW0 : gW = 0 := by
        rcases qNW with ⟨n1, -⟩ | ⟨-, n2⟩
        · exact le_antisymm gWn (nn_of_mul' n1 pN)
        · linarith
      have hW0 : hW = 0 := by
        rcases qWS with ⟨-, w2⟩ | ⟨w1, -⟩
        · exact le_antisymm hWn (nn_of_mul w2 pS)
        · rw [w1, gW0, neg_zero]
      refine ⟨⟨gE, gN, gW, gS⟩, ⟨hE, hN, hW, hS⟩, fun t t0 t1 => ?_, gW0, hW0⟩
      have e1 : lerp4 ⟨gE, gN, gW, gS⟩ ⟨gE, gN, gW, gS⟩ t = ⟨gE, gN, gW, gS⟩ :=
        ax4_eq (by ring) (by ring) (by ring) (by ring)
      have e2 : lerp4 ⟨hE, hN, hW, hS⟩ ⟨hE, hN, hW, hS⟩ t = ⟨hE, hN, hW, hS⟩ :=
        ax4_eq (by ring) (by ring) (by ring) (by ring)
      rw [e1, e2, mul_zero]
      exact h
  · -- `0 < c < 1`
    obtain ⟨vW, pW⟩ := aok_pos hc0 aW
    by_cases gSn : 0 ≤ gS
    · -- the split class
      have hWn : 0 ≤ hW := by
        rcases qWS with ⟨-, w2⟩ | ⟨-, w2⟩
        · exact nn_of_mul w2 pS
        · exfalso; linarith
      have hEn : 0 ≤ hE := by
        rcases qSE with ⟨-, s2⟩ | ⟨s1, -⟩
        · exact nn_of_mul' s2 pS
        · exfalso; linarith
      have pEN : 0 ≤ hE * hN := by
        rcases qEN with ⟨-, e2⟩ | ⟨e1, -⟩
        · exact e2
        · exfalso; linarith
      have pNW : 0 ≤ hN * hW := by
        rcases qNW with ⟨-, n2⟩ | ⟨-, n2⟩
        · exact n2
        · exfalso; linarith
      rw [relu_of_nonneg hEn] at vE
      rw [relu_of_nonneg hWn] at vW
      rw [relu_of_nonneg gSn] at vS
      refine ⟨⟨1, μ, 0, 0⟩, ⟨0, 0, 0, μ⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
      refine good_congr ?_ ?_ rfl (good_fam2 hμ (c := (1 - t) * c)
        (e := (1 - t) * hE) (n := (1 - t) * hN) (w := (1 - t) * hW) (s := (1 - t) * gS)
        (mul_nonneg (by linarith) hc0.le) (lerp_c_le_one hc0.le hc t0)
        (mul_nonneg (by linarith) hEn) (mul_nonneg (by linarith) hWn)
        (mul_nonneg (by linarith) gSn)
        (by rw [show (1 - t) * hE * ((1 - t) * hN) = ((1 - t) * (1 - t)) * (hE * hN) by ring]
            exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) pEN)
        (by rw [show (1 - t) * hN * ((1 - t) * hW) = ((1 - t) * (1 - t)) * (hN * hW) by ring]
            exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) pNW))
      · exact ax4_eq (by linear_combination (1 - t) * vE)
          (by rw [relu_mul_nn (by linarith : (0:ℝ) ≤ 1 - t)]; linear_combination (1 - t) * vN)
          (by linear_combination (1 - t) * vW) (by ring)
      · exact ax4_eq (by ring) (by ring) (by ring) (by linear_combination (1 - t) * vS)
    · -- the class with free `N` value
      push_neg at gSn
      have r1 : hW = -gW ∧ hS = -gS := by
        rcases qWS with ⟨w1, -⟩ | hw
        · exfalso; linarith [np_of_mul w1 gSn]
        · exact hw
      have hWneg : hW < 0 := by linarith
      rw [relu_of_nonpos hWneg.le, add_zero] at vW
      rw [relu_of_nonpos gSn.le, add_zero] at vS
      have r2 : hE = -gE := by
        rcases qSE with ⟨s1, -⟩ | ⟨-, s2⟩
        · exfalso; linarith [nn_of_mul s1 pE]
        · exact s2
      have hEneg : hE < 0 := by linarith
      rw [relu_of_nonpos hEneg.le, add_zero] at vE
      have hNn : hN ≤ 0 := by
        rcases qEN with ⟨-, e2⟩ | ⟨-, e2⟩
        · exact np_of_mul' e2 hEneg
        · linarith
      rw [relu_of_nonpos hNn, add_zero] at vN
      have eS : gS = -μ := by linarith
      have fE : hE = -(1 - c) := by linarith
      have fW : hW = -c := by linarith
      refine ⟨⟨1, μ, 0, -μ⟩, ⟨-1, -μ, 0, μ⟩, fun t t0 t1 => ok_of_good ?_, rfl, rfl⟩
      refine good_congr ?_ ?_ rfl (good_fam1 hμ (c := (1 - t) * c) (n := (1 - t) * hN - t * μ)
        (mul_nonneg (by linarith) hc0.le) (lerp_c_le_one hc0.le hc t0)
        (lerp_n_nonpos hNn hμ.le t0 t1))
      · exact ax4_eq (by linear_combination (1 - t) * vE) (by linear_combination (1 - t) * vN)
          (by linear_combination (1 - t) * vW) (by linear_combination (1 - t) * eS)
      · exact ax4_eq (by linear_combination (1 - t) * fE) (by ring)
          (by linear_combination (1 - t) * fW) (by linear_combination (1 - t) * vS)

end MaxCaterpillar.Fiber.WipZ5
