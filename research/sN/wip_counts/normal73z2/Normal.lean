import research.sN.wip_counts.normal73z2.Code

/-! # Normal form of a bias-free exact `(7,3)` network with two zero-sum rows

`znet_normal` : under the frame and role data, and without positively proportional rows, the
seven rows are the frame rows `j0, k0`, the anchor rows `a, b`, their negative multiples
`a' = -c₁ a`, `b' = -c₂ b` and one free row `j7`; the comparison neuron has weights
`μ/ca, -μ/cb` on the frame rows, cancelling weights on each code pair, zero weight on `j7`,
the dual identity on the anchors, and `d_c |μ| = 1`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.Fiber.WipNormal73z2

open BigOperators Classical MaxCaterpillar.Frontier
open MaxCaterpillar.Fiber.WipNormal73z2.R1S73

lemma inj7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 : α) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2)
    (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5) (h06 : x0 ≠ x6) (h12 : x1 ≠ x2)
    (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h23 : x2 ≠ x3)
    (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5)
    (h36 : x3 ≠ x6) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6) :
    Function.Injective ![x0, x1, x2, x3, x4, x5, x6] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Normal form at the level of weights.** -/
theorem znet_normal (nt : ZNet 4 7 3) (h : ∀ x, nt.eval x = Maximum 4 x) {n m c : Fin 3}
    (hnm : n ≠ m) (hnc : n ≠ c) (hmc : m ≠ c)
    (hTn : 0 < nt.Tp n) (hdn : 0 < nt.d n) (hTm : 0 < nt.negIn.Tp m) (hdm : nt.d m < 0)
    (hTc : nt.Tp c = 0)
    {p q r s : Fin 4} {j0 k0 : Fin 7} {ca cb : ℝ} (F : FrameData nt p q r s j0 k0 ca cb)
    {μ : ℝ} (hμ : μ ≠ 0) (hGp : ∀ x, nt.Gp c x = μ * (max (x p) (x q) - max (x r) (x s)))
    (a b : Fin 7) (hab : a ≠ b)
    (hia : nt.A a p = 0 ∧ nt.A a r = 0) (hib : nt.A b p = 0 ∧ nt.A b r = 0)
    (hdet : nt.A a q * nt.A b s - nt.A a s * nt.A b q ≠ 0)
    (hside : (∀ j, 0 < nt.s j ↔ j = a ∨ j = b) ∨ (∀ j, nt.s j < 0 ↔ j = a ∨ j = b))
    (hnp : NoProp nt) :
    ∃ a' b' j7 : Fin 7, ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
      (∀ i, nt.A a' i = -c1 * nt.A a i) ∧ (∀ i, nt.A b' i = -c2 * nt.A b i) ∧
      Function.Injective ![j0, k0, a, a', b, b', j7] ∧
      nt.W c j0 * ca = μ ∧ nt.W c k0 * cb = -μ ∧
      nt.W c a + c1 * nt.W c a' = 0 ∧ nt.W c b + c2 * nt.W c b' = 0 ∧ nt.W c j7 = 0 ∧
      nt.W c a * nt.A a q + nt.W c b * nt.A b q = μ ∧
      nt.W c a * nt.A a s + nt.W c b * nt.A b s = -μ ∧
      nt.d c * |μ| = 1 := by
  have hpq := F.hpq
  have hpr := F.hpr
  have hps := F.hps
  have hqr := F.hqr
  have hqs := F.hqs
  have hrs := F.hrs
  have hsa : nt.s a ≠ 0 := by
    rcases hside with hs | hs
    · exact ((hs a).2 (Or.inl rfl)).ne'
    · exact ((hs a).2 (Or.inl rfl)).ne
  have hsb : nt.s b ≠ 0 := by
    rcases hside with hs | hs
    · exact ((hs b).2 (Or.inr rfl)).ne'
    · exact ((hs b).2 (Or.inr rfl)).ne
  obtain ⟨hcw, hcorr⟩ := corr_vanish nt h hnm hnc hmc hdm hTn hTc F hGp a b hab hsa hsb hia hib
  have hGm := Gm_eq_Gp nt c hcorr
  obtain ⟨si1, si2⟩ := side_identity nt F hGp hGm a b hab hside
  obtain ⟨hKa, hKb⟩ := side_weight_ne nt hpq hpr hps hqr hqs hrs hμ a b hsa hsb hia hib si1 si2
  obtain ⟨a', ha'a, hsa', hfa', c1, hc1, hA', hW', hcla⟩ :=
    code_partner nt hnp c a hsa hKa (hcw a hsa)
  obtain ⟨b', hb'b, hsb', hfb', c2, hc2, hB', hWb', hclb⟩ :=
    code_partner nt hnp c b hsb hKb (hcw b hsb)
  -- distinctness
  have hfab : fhat nt b ≠ fhat nt a := by
    intro e
    apply hdet
    have h1 := fhat_eq_imp nt a b hsa hsb e q
    have h2 := fhat_eq_imp nt a b hsa hsb e s
    rw [h1, h2]
    ring
  have z0 : nt.s j0 = 0 := (F.hzero j0).2 (Or.inl rfl)
  have z1 : nt.s k0 = 0 := (F.hzero k0).2 (Or.inr rfl)
  have ne_of_s : ∀ i j : Fin 7, nt.s i = 0 → nt.s j ≠ 0 → i ≠ j := by
    rintro i j hi hj rfl
    exact hj hi
  have d1 : a' ≠ b := fun e => hfab (by rw [← e, hfa'])
  have d2 : b' ≠ a := fun e => hfab (by rw [← hfb', e])
  have d3 : a' ≠ b' := fun e => hfab (by rw [← hfb', ← e, hfa'])
  -- the seventh row
  obtain ⟨j7, hj7⟩ : ∃ j7 : Fin 7, j7 ∉ ({j0, k0, a, a', b, b'} : Finset (Fin 7)) := by
    by_contra hno
    push_neg at hno
    have hsub : (Finset.univ : Finset (Fin 7)) ⊆ {j0, k0, a, a', b, b'} := fun j _ => hno j
    have h1 := Finset.card_le_of_subset hsub
    have h2 : ({j0, k0, a, a', b, b'} : Finset (Fin 7)).card ≤ 6 := by
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (Finset.card_singleton _).le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    linarith
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj7
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hj7
  have hs7 : nt.s j7 ≠ 0 := by
    intro hz
    rcases (F.hzero j7).1 hz with e | e
    · exact e0 e
    · exact e1 e
  have hinj : Function.Injective ![j0, k0, a, a', b, b', j7] :=
    inj7 j0 k0 a a' b b' j7 F.hjk (ne_of_s _ _ z0 hsa) (ne_of_s _ _ z0 hsa')
      (ne_of_s _ _ z0 hsb) (ne_of_s _ _ z0 hsb') (Ne.symm e0) (ne_of_s _ _ z1 hsa)
      (ne_of_s _ _ z1 hsa') (ne_of_s _ _ z1 hsb) (ne_of_s _ _ z1 hsb') (Ne.symm e1)
      ha'a.symm hab (Ne.symm d2) (Ne.symm e2) d1 d3 (Ne.symm e3) hb'b.symm (Ne.symm e4)
      (Ne.symm e5)
  have hsurj := (Finite.injective_iff_surjective.1 hinj)
  have cover : ∀ j : Fin 7, j = j0 ∨ j = k0 ∨ j = a ∨ j = a' ∨ j = b ∨ j = b' ∨ j = j7 := by
    intro j
    obtain ⟨i, rfl⟩ := hsurj j
    fin_cases i <;> simp
  -- zero comparison weight on the seventh row
  have hW7 : nt.W c j7 = 0 := by
    have hset : Finset.univ.filter (fun j => nt.s j ≠ 0 ∧ fhat nt j = fhat nt j7) = {j7} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hs, he⟩
        rcases cover j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd z0 hs
        · exact absurd z1 hs
        · rcases hcla j7 hs7 he.symm with e | e
          · exact absurd e e2
          · exact absurd e e3
        · rcases hcla j7 hs7 (by rw [← he, hfa']) with e | e
          · exact absurd e e2
          · exact absurd e e3
        · rcases hclb j7 hs7 he.symm with e | e
          · exact absurd e e4
          · exact absurd e e5
        · rcases hclb j7 hs7 (by rw [← he, hfb']) with e | e
          · exact absurd e e4
          · exact absurd e e5
        · rfl
      · rintro rfl
        exact ⟨Finset.mem_univ _, hs7, rfl⟩
    have := hcw j7 hs7
    unfold cw at this
    rw [hset, Finset.sum_singleton] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (abs_eq_zero.1 h0) hs7
  -- frame weights
  have hpre : ∀ x, preact nt c x = μ * (max (x p) (x q) - max (x r) (x s)) := by
    intro x
    rw [preact_eq_Gp_corr, hcorr, add_zero, hGp]
  have reindex : ∀ f : Fin 7 → ℝ, ∑ j, f j = f j0 + f k0 + f a + f a' + f b + f b' + f j7 := by
    intro f
    rw [← Equiv.sum_comp (Equiv.ofBijective _ ⟨hinj, hsurj⟩) f, Fin.sum_univ_seven]
    rfl
  have coordA : ∀ i, nt.A j0 i = ca * ((if p = i then 1 else 0) - (if q = i then 1 else 0)) := by
    intro i
    rw [← lin_unitVec (nt.A j0) i, F.hA0]
    simp [unit_coord]
  have coordB : ∀ i, nt.A k0 i = cb * ((if r = i then 1 else 0) - (if s = i then 1 else 0)) := by
    intro i
    rw [← lin_unitVec (nt.A k0) i, F.hB0]
    simp [unit_coord]
  have m10 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
  have wj0 : nt.W c j0 * ca = μ := by
    have e := hpre (unitVec p)
    unfold preact at e
    rw [reindex] at e
    simp only [lin_unitVec, coordA, coordB, hA', hB', hia.1, hib.1, hW7] at e
    simp [unit_coord, hpq, hpq.symm, hpr.symm, hps.symm, hpr, hps, relu_of_nonneg F.hca.le,
      relu_zero', m10] at e
    linarith
  have wk0 : nt.W c k0 * cb = -μ := by
    have e := hpre (unitVec r)
    unfold preact at e
    rw [reindex] at e
    simp only [lin_unitVec, coordA, coordB, hA', hB', hia.2, hib.2, hW7] at e
    simp [unit_coord, hpr, hqr, hrs, hrs.symm, hpr.symm, hqr.symm, relu_of_nonneg F.hcb.le,
      relu_zero', m10] at e
    linarith
  -- the crease normalization
  have hfr := F.twoFrame
  have hge := (crease_ge nt h p q r s hpq hpr hps hqr hqs hrs hfr hnm hnc hmc hTn hTc hdm hGp).1
  have hle := crease_le nt h p q r s hpq hpr hps hqr hqs hrs hfr hnm hnc hmc hTm hdn
    (nTp_zero nt c hTc hcorr) (fun x => (hGm x).trans (hGp x))
  exact ⟨a', b', j7, c1, c2, hc1, hc2, hA', hB', hinj, wj0, wk0, hW', hWb', hW7, si1, si2,
    le_antisymm hle hge⟩

end MaxCaterpillar.Fiber.WipNormal73z2
